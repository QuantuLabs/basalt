"""Validated SPL token and Metaplex Core transfer instructions."""

import re
import struct

from solders.instruction import AccountMeta, Instruction
from solders.pubkey import Pubkey

TOKEN = Pubkey.from_string('TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA')
TOKEN_2022 = Pubkey.from_string('TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb')
ASSOCIATED_TOKEN = Pubkey.from_string('ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL')
MPL_CORE = Pubkey.from_string('CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d')
SYSTEM = Pubkey.default()


def associated_address(owner, mint, token_program):
    if token_program not in (TOKEN, TOKEN_2022):
        raise ValueError('unsupported token program')
    return Pubkey.find_program_address(
        [bytes(owner), bytes(token_program), bytes(mint)], ASSOCIATED_TOKEN)[0]


def create_ata(sponsor, owner, mint, token_program):
    return Instruction(ASSOCIATED_TOKEN, b'\x01', [
        AccountMeta(sponsor, True, True),
        AccountMeta(associated_address(owner, mint, token_program), False, True),
        AccountMeta(owner, False, False), AccountMeta(mint, False, False),
        AccountMeta(SYSTEM, False, False), AccountMeta(token_program, False, False),
    ])


# Cached spl-token-2022 6.0.0 extension/mod.rs: (base account type, payload bytes).
# TokenMetadata is variable-length; it does not add recipient extensions.
_EXTENSIONS = {
    1: (1, 108), 2: (2, 8), 3: (1, 32), 4: (1, 65), 5: (2, 295),
    6: (1, 1), 7: (2, 0), 8: (2, 1), 9: (1, 0), 10: (1, 52),
    11: (2, 1), 12: (1, 32), 13: (2, 0), 14: (1, 64), 15: (2, 1),
    16: (1, 129), 17: (2, 64), 18: (1, 64), 19: (1, None),
    20: (1, 64), 21: (1, 80), 22: (1, 64), 23: (1, 72), 24: (1, 132),
}


def _layout(raw, program, base, account_type):
    if len(raw) < base:
        raise ValueError('truncated token account layout')
    if program == TOKEN:
        if len(raw) != base:
            raise ValueError('invalid legacy token account length')
        return {}
    if len(raw) == base:
        return {}
    if len(raw) == 355 or len(raw) < 166 or any(raw[base:165]) or raw[165] != account_type:
        raise ValueError('invalid Token-2022 account type or padding')
    pos = 166
    extensions = {}
    while pos < len(raw):
        if not any(raw[pos:]):
            break
        if len(raw) - pos < 4:
            raise ValueError('truncated Token-2022 extension header')
        kind, size = struct.unpack_from('<HH', raw, pos)
        pos += 4
        if kind == 0 or kind in extensions or pos + size > len(raw):
            raise ValueError('invalid Token-2022 extension layout')
        if kind == 14:
            raise ValueError('This token needs an extra approval to transfer. Choose another token.')
        spec = _EXTENSIONS.get(kind)
        if spec is None or spec[0] != account_type:
            raise ValueError(f'unknown or misplaced Token-2022 extension {kind}')
        if (spec[1] is not None and size != spec[1]) or (kind == 19 and size < 80):
            raise ValueError(f'invalid Token-2022 extension {kind} size')
        extensions[kind] = raw[pos:pos + size]
        pos += size
    return extensions


def _token_account(account, program, mint, owner, amount=0, frozen=False):
    if account is None or account[0] != str(program):
        raise ValueError('No token account holds this token at that address. Check the mint with ./basalt assets.')
    raw = account[1]
    extensions = _layout(raw, program, 165, 2)
    if raw[:32] != bytes(mint) or raw[32:64] != bytes(owner):
        raise ValueError('token account mint or wallet owner mismatch')
    if any(int.from_bytes(raw[offset:offset + 4], 'little') not in (0, 1)
           for offset in (72, 109, 129)):
        raise ValueError('invalid token account option tag')
    if raw[108] == 2 and not frozen:
        raise ValueError('This token account is frozen, so its token cannot be sent.')
    if raw[108] not in (1, 2):
        raise ValueError('token account must be initialized')
    if int.from_bytes(raw[64:72], 'little') < amount:
        raise ValueError('insufficient token balance')
    return extensions


def mint_details(rpc, read_account, mint):
    account = read_account(rpc, mint)
    if account is None or account[0] not in (str(TOKEN), str(TOKEN_2022)):
        raise ValueError('mint missing or not owned by a supported token program')
    program = Pubkey.from_string(account[0])
    raw = account[1]
    extensions = _layout(raw, program, 82, 1)
    if raw[45] != 1 or int.from_bytes(raw[:4], 'little') not in (0, 1) or int.from_bytes(raw[46:50], 'little') not in (0, 1):
        raise ValueError('invalid or uninitialized mint')
    if ((16 in extensions) != (1 in extensions and 4 in extensions)
            or (24 in extensions and 4 not in extensions)):
        raise ValueError('invalid Token-2022 mint extension combination')
    # ATA adds ImmutableOwner (7); required account extensions are deduplicated.
    # extension/mod.rs: get_required_init_account_extensions and
    # try_calculate_account_len; ATA processor.rs: get_account_len.
    required = {7} if program == TOKEN_2022 else set()
    if 1 in extensions:
        required.add(2)  # TransferFeeAmount
    if 9 in extensions:
        required.update((13, 7))  # NonTransferableAccount, ImmutableOwner
    space = 166 + sum(4 + _EXTENSIONS[kind][1] for kind in required) if required else 165
    if space == 355:
        space += 2  # Avoid the multisig layout collision, as in Rust.
    return program, raw[44], space, extensions


def prepare_token(rpc, read_account, vault, sponsor, mint, recipient, amount, details):
    if type(amount) is not int or not 0 < amount < 2**64:
        raise ValueError('token amount must be a positive u64 in base units')
    program, decimals, _, mint_extensions = details
    if 10 in mint_extensions:
        raise ValueError('This token has a changing display amount. Choose a token with fixed units.')
    source = associated_address(vault, mint, program)
    destination = associated_address(recipient, mint, program)
    if source == destination:
        raise ValueError('recipient must differ from vault')
    source_account = read_account(rpc, source)
    if source_account is None:
        _held_elsewhere(rpc, vault, mint)
    source_extensions = _token_account(source_account, program, mint, vault, amount)
    if 13 in source_extensions:
        raise ValueError('Token-2022 nontransferable tokens cannot be transferred')
    if 15 in source_extensions:
        raise ValueError('This token needs an extra approval to transfer. Choose another token.')
    if any(source_extensions.get(11, b'')):
        raise ValueError('Token-2022 CPI Guard blocks vault-authorized transfers')
    existing = read_account(rpc, destination)
    missing = existing is None or (existing[0] == str(SYSTEM) and existing[1] == b'')
    if missing and mint_extensions.get(6, b'\x01') != b'\x01':
        raise ValueError('This token opens locked accounts. Ask the recipient for an active account.')
    if not missing:
        destination_extensions = _token_account(existing, program, mint, recipient)
        if any(destination_extensions.get(8, b'')):
            raise ValueError('Token-2022 destination requires a memo; unsupported by this transfer API')
        if 5 in destination_extensions and not destination_extensions[5][262]:
            raise ValueError('Token-2022 destination disables non-confidential transfers')
        if any(kind in destination_extensions for kind in (13, 15)):
            raise ValueError('This recipient cannot accept a regular transfer of this token.')
    fee = 0
    data = struct.pack('<BQB', 12, amount, decimals)
    if 1 in mint_extensions:
        epoch = rpc('getEpochInfo', [{'commitment': 'confirmed'}])['epoch']
        if type(epoch) is not int or not 0 <= epoch < 2**64:
            raise ValueError('Could not read the token fee schedule. Try again.')
        fee_config = mint_extensions[1]
        newer_epoch, = struct.unpack_from('<Q', fee_config, 90)
        _, maximum, basis_points = struct.unpack_from('<QQH', fee_config, 90 if epoch >= newer_epoch else 72)
        if basis_points > 10_000:
            raise ValueError('This token has an invalid fee schedule.')
        fee = min(maximum, (amount * basis_points + 9999) // 10_000)
        data = struct.pack('<BBQBQ', 26, 1, amount, decimals, fee)
    transfer = Instruction(program, data, [
        AccountMeta(source, False, True), AccountMeta(mint, False, False),
        AccountMeta(destination, False, True), AccountMeta(vault, True, False),
    ])
    return create_ata(sponsor, recipient, mint, program), transfer, fee, missing


def _held_elsewhere(rpc, vault, mint):
    for token in list_tokens(rpc, vault):
        if token['mint'] == str(mint) and not token['associated']:
            raise ValueError(f"This token is held in a token account that this command does not send from: {token['address']}.")
    raise ValueError('No token account holds this token at that address. Check the mint with ./basalt assets.')


def prepare_close(rpc, read_account, vault, mint):
    refusal = None
    for program in (TOKEN, TOKEN_2022):
        address = associated_address(vault, mint, program)
        account = read_account(rpc, address)
        if account is not None and account[0] == str(program):
            try:
                return (*_close_account(account, address, program, mint, vault),
                        int.from_bytes(account[1][109:113], 'little') != 0)
            except ValueError as error:
                refusal = refusal or error
    if refusal:
        raise refusal
    _held_elsewhere(rpc, vault, mint)


def _close_account(account, address, program, mint, vault):
    extensions = _token_account(account, program, mint, vault, frozen=True)
    raw = account[1]
    if int.from_bytes(raw[109:113], 'little') == 0 and int.from_bytes(raw[64:72], 'little') != 0:
        raise ValueError('only an empty token account can be closed')
    if int.from_bytes(raw[129:133], 'little') and raw[133:165] != bytes(vault):
        raise ValueError('token account close authority must match vault')
    if any(extensions.get(2, b'')) or any(extensions.get(17, b'')):
        raise ValueError('token account has withheld fees; harvest them before closing')
    if 5 in extensions and any(extensions[5][33:225]):
        raise ValueError('token account has confidential balances; empty them before closing')
    lamports = account[2]
    if type(lamports) is not int or not 0 <= lamports < 2**64:
        raise ValueError('invalid token account lamport balance')
    # Repeated vault metas use identical privileges for Basalt execute's ABI.
    return Instruction(program, b'\x09', [
        AccountMeta(address, False, True), AccountMeta(vault, True, True),
        AccountMeta(vault, True, True),
    ]), address, lamports


def prepare_core(rpc, read_account, vault, sponsor, asset, recipient, collection):
    account = read_account(rpc, asset)
    if account is None or account[0] != str(MPL_CORE):
        raise ValueError('Core asset missing or wrong program owner')
    raw = account[1]
    if len(raw) < 34 or raw[0] != 1 or raw[1:33] != bytes(vault):
        raise ValueError('expected Core AssetV1 owned by vault')
    authority = raw[33]
    if authority not in (0, 1, 2):
        raise ValueError('invalid Core update authority')
    pos = 34 + (32 if authority else 0)
    if len(raw) < pos:
        raise ValueError('truncated Core update authority')
    expected = Pubkey.from_bytes(raw[34:66]) if authority == 2 else None
    if collection is None:
        collection = expected
    elif collection != expected:
        raise ValueError('This asset is not in that collection. Leave --collection out.')
    # Validate the variable-length base fields before accepting the asset type.
    for _ in range(2):
        if len(raw) < pos + 4:
            raise ValueError('truncated Core asset string')
        size = int.from_bytes(raw[pos:pos + 4], 'little')
        pos += 4
        if len(raw) < pos + size:
            raise ValueError('truncated Core asset string')
        try:
            raw[pos:pos + size].decode('utf-8')
        except UnicodeDecodeError as exc:
            raise ValueError('invalid Core asset string') from exc
        pos += size
    if len(raw) <= pos or raw[pos] not in (0, 1) or len(raw) < pos + 1 + 8 * raw[pos]:
        raise ValueError('invalid Core asset sequence')
    if collection is not None:
        group = read_account(rpc, collection)
        if group is None or group[0] != str(MPL_CORE) or not group[1] or group[1][0] != 5:
            raise ValueError('invalid Core collection account')
    if recipient in (vault, sponsor, asset, SYSTEM, MPL_CORE) or sponsor in (vault, asset):
        raise ValueError('Core transfer accounts must not have conflicting roles')
    return Instruction(MPL_CORE, b'\x0e\x00', [
        AccountMeta(asset, False, True), AccountMeta(collection or MPL_CORE, False, False),
        AccountMeta(sponsor, True, True), AccountMeta(vault, True, False),
        AccountMeta(recipient, False, False), AccountMeta(SYSTEM, False, False),
        AccountMeta(MPL_CORE, False, False),
    ])


def list_tokens(rpc, vault):
    result = []
    seen = set()
    for program in (TOKEN, TOKEN_2022):
        response = rpc('getTokenAccountsByOwner', [str(vault), {'programId': str(program)},
                       {'encoding': 'jsonParsed', 'commitment': 'confirmed'}])
        if not isinstance(response, dict) or not isinstance(response.get('value'), list):
            raise ValueError('invalid token account listing response')
        for entry in response['value']:
            try:
                address = str(Pubkey.from_string(entry['pubkey']))
                account = entry['account']
                data = account['data']
                parsed = data['parsed']
                info = parsed['info']
                mint = str(Pubkey.from_string(info['mint']))
                balance = info['tokenAmount']
                amount = balance['amount']
                decimals = balance['decimals']
                ui = balance.get('uiAmountString')
                if (account['owner'] != str(program) or account['executable'] is not False
                        or data['program'] != ('spl-token' if program == TOKEN else 'spl-token-2022')
                        or parsed['type'] != 'account' or info['owner'] != str(vault)
                        or info['state'] not in ('initialized', 'frozen')
                        or not isinstance(amount, str) or not amount.isascii() or not amount.isdecimal()
                        or not 0 <= int(amount) < 2**64
                        or not isinstance(ui, str) or len(ui) > 1024 or not re.fullmatch(r'[0-9]+(\.[0-9]+)?', ui)
                        or type(decimals) is not int or not 0 <= decimals <= 255 or address in seen):
                    raise ValueError('invalid parsed token account fields')
            except (KeyError, TypeError, ValueError) as exc:
                raise ValueError('invalid parsed token account listing') from exc
            seen.add(address)
            associated = address == str(associated_address(vault, Pubkey.from_string(mint), program))
            result.append(dict(address=address, token_program=str(program), mint=mint, associated=associated,
                               amount=int(amount), decimals=decimals, ui_amount=ui))
    return result
