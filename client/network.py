"""Network identities used by the wallet and the relay."""

from dataclasses import dataclass
import os

from solders.pubkey import Pubkey

from keep import DEMO_DOMAIN, DEMO_PROGRAM


@dataclass(frozen=True)
class Profile:
    domain: bytes
    program: bytes
    payer_env: str
    genesis: str | None = None
    endpoint: str | None = None


LOCAL = Profile(DEMO_DOMAIN, DEMO_PROGRAM, 'PQS_LOCAL_FEE_PAYER')
DEVNET_GENESIS = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG'
DEVNET = Profile(
    bytes(Pubkey.from_string(DEVNET_GENESIS)),
    bytes(Pubkey.from_string('ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u')),
    'BASALT_DEVNET_FEE_PAYER', DEVNET_GENESIS,
    'https://api.devnet.solana.com',
)
UPGRADEABLE_LOADER = 'BPFLoaderUpgradeab1e11111111111111111111111'


def verify_genesis(rpc, profile):
    genesis = profile.genesis or os.environ.get("PQS_LOCAL_GENESIS")
    if not genesis:
        raise ValueError("Set PQS_LOCAL_GENESIS to your local validator's genesis hash.")
    if rpc("getGenesisHash", []) != genesis:
        raise ValueError("Connected to a different network than expected. Check --local or --devnet.")


def verify(rpc, profile):
    """Check the cluster and executable identities before signing."""
    verify_genesis(rpc, profile)
    address = str(Pubkey.from_bytes(profile.program))
    config = {"commitment": "confirmed", "encoding": "base64", "dataSlice": {"offset": 0, "length": 0}}
    result = rpc("getAccountInfo", [address, config])
    account = result.get("value") if isinstance(result, dict) else None
    if (not isinstance(account, dict) or account.get("executable") is not True
            or account.get("owner") != UPGRADEABLE_LOADER):
        raise ValueError(f"Basalt is unavailable at {address} on this network. Check the deployment.")
