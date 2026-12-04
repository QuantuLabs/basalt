"""Network identities used by the wallet and the relay."""

from dataclasses import dataclass, replace
import base64
import hashlib
import os
import re

from solders.pubkey import Pubkey

from keep import DEMO_DOMAIN, DEMO_PROGRAM


@dataclass(frozen=True)
class Profile:
    name: str
    domain: bytes
    program: bytes
    payer_env: str
    genesis: str | None = None
    endpoint: str | None = None


LOCAL = Profile('local', DEMO_DOMAIN, DEMO_PROGRAM, 'PQS_LOCAL_FEE_PAYER')
DEVNET_GENESIS = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG'
PROGRAM = bytes(Pubkey.from_string('ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u'))
DEVNET = Profile(
    'devnet', bytes(Pubkey.from_string(DEVNET_GENESIS)), PROGRAM,
    'BASALT_DEVNET_FEE_PAYER', DEVNET_GENESIS,
    'https://api.devnet.solana.com',
)
MAINNET_GENESIS = '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d'
MAINNET_PROGRAM = bytes(Pubkey.from_string('BASALLukwuXwv7d2iNsg1DeC6wmooo5GuoUfLzuRdQrz'))
MAINNET = Profile(
    'mainnet', bytes(Pubkey.from_string(MAINNET_GENESIS)), MAINNET_PROGRAM,
    'BASALT_MAINNET_FEE_PAYER', MAINNET_GENESIS,
    'https://api.mainnet.solana.com',
)
ACCEPTED = (('1ff4557ff6b1942ae4fe881c431d87863ef8179eab9399dc61a838e4b676cca8', 35_712),)
MAINNET_ABSENT = "Basalt is not on mainnet yet. Use basalt --network devnet for test SOL."
MAINNET_OTHER = "The Basalt program on mainnet is not the one this version knows. Update Basalt before sending."
ENDPOINT_REFUSED = "Use an https:// endpoint (http:// only for 127.0.0.1 or localhost)."
UPGRADEABLE_LOADER = 'BPFLoaderUpgradeab1e11111111111111111111111'


def endpoint_parts(url):
    """TLS on, host, port and path of an endpoint URL; refused with a text that never repeats the URL."""
    if url.startswith("https://"):
        tls, rest = True, url[8:]
    elif url.startswith("http://"):
        tls, rest = False, url[7:]
    else:
        raise ValueError(ENDPOINT_REFUSED)
    cut = min([i for i in (rest.find("/"), rest.find("?")) if i >= 0], default=len(rest))
    authority, path = rest[:cut], rest[cut:]
    path = "/" if not path else "/" + path if path.startswith("?") else path
    host, colon, port = authority.rpartition(":")
    if not colon:
        host, port = authority, 443 if tls else 80
    elif not port.isascii() or not port.isdigit() or not 0 < int(port) < 65536:
        raise ValueError(ENDPOINT_REFUSED)
    if (not re.fullmatch(r"[A-Za-z0-9.-]+", host) or re.search(r"[\s\x00-\x1f\x7f]", path)
            or (not tls and host not in ("127.0.0.1", "localhost"))):
        raise ValueError(ENDPOINT_REFUSED)
    return tls, host.lower(), int(port), path


def with_endpoint(profile, url):
    endpoint_parts(url)
    return replace(profile, endpoint=url)


def not_this_network(profile):
    if profile.genesis:
        return f"This endpoint is not {profile.name}."
    return "Connected to a different network than expected. Check --local or --devnet."


def accepted(program):
    return any(len(program) >= size and not any(program[size:])
               and hashlib.sha256(program[:size]).hexdigest() == digest for digest, size in ACCEPTED)


PROGRAM_DATA = {
    "mainnet": "DCrcnVQtEHboVGU6EL6NKCXuxMcas47w7Jkt1sZeg4wZ",
    "devnet": "Akw4cpLz19jFuBLtfDMtGeEr7q7QtymXS4FiTtcv351a",
}


def _raw_account(rpc, address):
    account = rpc("getAccountInfo", [address, {"commitment": "confirmed", "encoding": "base64"}])["value"]
    if account is None:
        return None
    data = account["data"]
    if not isinstance(account["executable"], bool) or len(data) != 2 or data[1] != "base64":
        raise ValueError("invalid account data")
    return account["owner"], account["executable"], base64.b64decode(data[0], validate=True)


def program_check(rpc, profile):
    """On mainnet, refuse a send unless the program exists with accepted bytes."""
    if profile.name != "mainnet":
        return
    pinned = PROGRAM_DATA[profile.name]
    program = _raw_account(rpc, str(Pubkey.from_bytes(profile.program)))
    if (program is None or program[:2] != (UPGRADEABLE_LOADER, True) or len(program[2]) != 36
            or program[2][:4] != b"\x02\0\0\0" or program[2][4:36] != bytes(Pubkey.from_string(pinned))):
        raise ValueError(MAINNET_ABSENT)
    data = _raw_account(rpc, pinned)
    if data is None or data[:2] != (UPGRADEABLE_LOADER, False) or len(data[2]) < 45 or data[2][:4] != b"\x03\0\0\0":
        raise ValueError(MAINNET_ABSENT)
    if not accepted(data[2][45:]):
        raise ValueError(MAINNET_OTHER)


def verify_genesis(rpc, profile):
    genesis = profile.genesis or os.environ.get("PQS_LOCAL_GENESIS")
    if not genesis:
        raise ValueError("Set PQS_LOCAL_GENESIS to your local validator's genesis hash.")
    if rpc("getGenesisHash", []) != genesis:
        raise ValueError(not_this_network(profile))


def verify(rpc, profile):
    """Check the cluster and executable identities before signing."""
    verify_genesis(rpc, profile)
    if profile.name == "mainnet":
        return
    address = str(Pubkey.from_bytes(profile.program))
    config = {"commitment": "confirmed", "encoding": "base64", "dataSlice": {"offset": 0, "length": 0}}
    result = rpc("getAccountInfo", [address, config])
    account = result.get("value") if isinstance(result, dict) else None
    if (not isinstance(account, dict) or account.get("executable") is not True
            or account.get("owner") != UPGRADEABLE_LOADER):
        raise ValueError(f"Basalt is unavailable at {address} on this network. Check the deployment.")
