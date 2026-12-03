"""Network identities used by the wallet and the relay."""

from dataclasses import dataclass
from solders.pubkey import Pubkey


@dataclass(frozen=True)
class Profile:
    domain: bytes
    wallet: bytes
    verifier: bytes
    stager: bytes
    payer_env: str
    genesis: str | None = None
    endpoint: str | None = None


LOCAL = Profile(b'\x42' * 32, b'\x60' * 32, b'\x50' * 32, b'\x52' * 32,
                'PQS_LOCAL_FEE_PAYER')
DEVNET_GENESIS = 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG'
DEVNET = Profile(
    bytes(Pubkey.from_string(DEVNET_GENESIS)),
    bytes(Pubkey.from_string('ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u')),
    bytes(Pubkey.from_string('FsuSikrPfP8LvTmGJTGQaakZJq8DB9iRTPFqS2jyqitp')),
    bytes(Pubkey.from_string('Gkad5YgnBWaxmsrxvbUjqGRJ1oNkWHd3s3vmnKogF45o')),
    'BASALT_DEVNET_FEE_PAYER', DEVNET_GENESIS,
    'https://api.devnet.solana.com',
)
UPGRADEABLE_LOADER = 'BPFLoaderUpgradeab1e11111111111111111111111'


def verify(rpc, profile):
    """Check cluster and executable identities before the sponsor signs."""
    if profile.genesis is None:
        return
    if rpc('getGenesisHash', []) != profile.genesis:
        raise ValueError('network genesis mismatch; refusing to sign')
    addresses = [str(Pubkey.from_bytes(key)) for key in (profile.wallet, profile.verifier, profile.stager)]
    config = {"commitment": "confirmed", "encoding": "base64", "dataSlice": {"offset": 0, "length": 0}}
    accounts = rpc("getMultipleAccounts", [addresses, config]).get("value")
    if not isinstance(accounts, list) or len(accounts) != len(addresses):
        raise ValueError("unexpected devnet program account list")
    for address, account in zip(addresses, accounts):
        if (not isinstance(account, dict) or account.get("executable") is not True
                or account.get("owner") != UPGRADEABLE_LOADER):
            raise ValueError(f"{address} is not an executable program of the expected loader")
