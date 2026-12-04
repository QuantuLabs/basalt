"""Run client/assets.py on recorded accounts and write tests/vectors/assets.json."""

import hashlib
import json
import pathlib
import struct

from solders.pubkey import Pubkey

import assets
from assets import MPL_CORE, SYSTEM, TOKEN, TOKEN_2022


def key(name):
    return Pubkey(hashlib.sha256(name.encode()).digest())


VAULT, SPONSOR, RECIPIENT, OTHER = key('vault'), key('sponsor'), key('recipient'), key('other')
MINT, HOOK = key('mint'), key('hook-program')


def tlv(base, account_type, exts):
    if not exts:
        return base
    raw = base + bytes(165 - len(base)) + bytes([account_type])
    for kind, payload in exts:
        raw += struct.pack('<HH', kind, len(payload)) + payload
    return raw


def mint(exts=(), decimals=6, initialized=1, legacy_length=False):
    raw = struct.pack('<I', 1) + bytes(key('mint-authority')) + struct.pack('<QBB', 10**12, decimals, initialized)
    raw += struct.pack('<I', 0) + bytes(32)
    return tlv(raw, 1, list(exts))


def token(mint_key, owner, amount, state=1, delegate=None, native=None, close=None, exts=()):
    raw = bytes(mint_key) + bytes(owner) + struct.pack('<Q', amount)
    raw += struct.pack('<I', delegate is not None) + bytes(delegate or bytes(32))
    raw += bytes([state]) + struct.pack('<IQ', native is not None, native or 0)
    raw += struct.pack('<Q', 5 if delegate else 0)
    raw += struct.pack('<I', close is not None) + bytes(close or bytes(32))
    return tlv(raw, 2, list(exts))


def fee_config(older_bp, newer_bp, newer_epoch, maximum=10**9):
    older = struct.pack('<QQH', 0, maximum, older_bp)
    newer = struct.pack('<QQH', newer_epoch, maximum, newer_bp)
    return bytes(64) + struct.pack('<Q', 0) + older + newer


def hook(program):
    return bytes(32) + bytes(program or bytes(32))


def core_asset(owner, authority=0, target=None, frozen_plugin=False, name=b'Stone', uri=b'https://example.org/a.json'):
    raw = bytes([1]) + bytes(owner) + bytes([authority]) + (bytes(target) if authority else b'')
    raw += struct.pack('<I', len(name)) + name + struct.pack('<I', len(uri)) + uri + b'\x00'
    if frozen_plugin:
        header_end = len(raw) + 9
        plugin = bytes([5, 1])
        registry = bytes([4]) + struct.pack('<I', 1) + bytes([5, 1]) + struct.pack('<Q', header_end) + struct.pack('<I', 0)
        raw += bytes([3]) + struct.pack('<Q', header_end + len(plugin)) + plugin + registry
    return raw


def ix(instruction):
    return {'program': str(instruction.program_id), 'data': bytes(instruction.data).hex(),
            'accounts': [[str(m.pubkey), m.is_signer, m.is_writable] for m in instruction.accounts]}


class World:
    def __init__(self, accounts=None, rpc=None):
        self.accounts = {str(k): v for k, v in (accounts or {}).items()}
        self.responses = rpc or {}
        self.calls = []

    def read(self, _rpc, address):
        found = self.accounts.get(str(address))
        return None if found is None else (str(found[0]), found[1], found[2])

    def rpc(self, method, params):
        result = self.responses[method] if method != 'getTokenAccountsByOwner' else self.responses[method][params[1]['programId']]
        self.calls.append({'method': method, 'params': params, 'result': result})
        return result

    def record(self):
        return {'accounts': {k: [str(v[0]), v[1].hex(), v[2]] for k, v in self.accounts.items()}}


CASES = []


def case(name, fn, args, world, call):
    entry = {'name': name, 'fn': fn, 'args': args, **world.record()}
    try:
        entry['ok'] = call()
    except ValueError as error:
        entry['err'] = str(error)
    entry['rpc'] = world.calls
    CASES.append(entry)


def ata(owner, program=TOKEN, mint_key=MINT):
    return assets.associated_address(owner, mint_key, program)


def send(name, mint_raw, program, accounts, amount=1000, recipient=RECIPIENT, rpc=None):
    world = World({MINT: (program, mint_raw, 1461600), **accounts}, rpc)

    def call():
        details = assets.mint_details(None, world.read, MINT)
        program_, decimals, space, extensions = details
        result = {'details': [str(program_), decimals, space, sorted(extensions)]}
        setup, transfer, fee, missing = assets.prepare_token(world.rpc, world.read, VAULT, SPONSOR, MINT,
                                                             recipient, amount, details)
        return {**result, 'setup': ix(setup), 'transfer': ix(transfer), 'fee': fee, 'missing': missing}
    case(name, 'send_token', {'vault': str(VAULT), 'sponsor': str(SPONSOR), 'mint': str(MINT),
                              'recipient': str(recipient), 'amount': amount}, world, call)


def listing(*entries):
    return {'context': {'slot': 1}, 'value': list(entries)}


def parsed(address, program, mint_key, owner, amount='1000', decimals=6, ui='0.001', state='initialized'):
    return {'pubkey': str(address), 'account': {
        'owner': str(program), 'executable': False, 'lamports': 2039280, 'space': 165,
        'data': {'program': 'spl-token' if program == TOKEN else 'spl-token-2022', 'parsed': {
            'type': 'account', 'info': {'mint': str(mint_key), 'owner': str(owner), 'state': state,
                                        'tokenAmount': {'amount': amount, 'decimals': decimals,
                                                        'uiAmountString': ui}}}}}}


def main():
    for owner, program in ((VAULT, TOKEN), (RECIPIENT, TOKEN_2022), (OTHER, MPL_CORE)):
        world = World()
        case(f'ata {program}', 'associated_address', {'owner': str(owner), 'mint': str(MINT), 'program': str(program)},
             world, lambda: str(assets.associated_address(owner, MINT, program)))
    world = World()
    case('create ata', 'create_ata', {'sponsor': str(SPONSOR), 'owner': str(RECIPIENT), 'mint': str(MINT),
                                      'program': str(TOKEN_2022)}, world,
         lambda: ix(assets.create_ata(SPONSOR, RECIPIENT, MINT, TOKEN_2022)))

    src = {ata(VAULT): (TOKEN, token(MINT, VAULT, 5000), 2039280)}
    dst = {ata(RECIPIENT): (TOKEN, token(MINT, RECIPIENT, 0), 2039280)}
    send('token to existing account', mint(), TOKEN, {**src, **dst})
    send('token to new account', mint(), TOKEN, src)
    send('token whole balance', mint(), TOKEN, src, amount=5000)
    send('insufficient balance', mint(), TOKEN, src, amount=5001)
    send('zero amount', mint(), TOKEN, src, amount=0)
    send('amount too large', mint(), TOKEN, src, amount=2**64)
    send('recipient is vault', mint(), TOKEN, src, recipient=VAULT)
    send('destination system account without data', mint(), TOKEN, {**src, ata(RECIPIENT): (SYSTEM, b'', 5000)})
    send('destination wrong mint', mint(), TOKEN, {**src, ata(RECIPIENT): (TOKEN, token(OTHER, RECIPIENT, 0), 1)})
    send('destination frozen', mint(), TOKEN, {**src, ata(RECIPIENT): (TOKEN, token(MINT, RECIPIENT, 0, state=2), 1)})
    send('frozen source refused', mint(), TOKEN, {ata(VAULT): (TOKEN, token(MINT, VAULT, 5000, state=2), 1)})
    send('uninitialized source', mint(), TOKEN, {ata(VAULT): (TOKEN, token(MINT, VAULT, 5000, state=0), 1)})
    send('source with delegate', mint(), TOKEN, {ata(VAULT): (TOKEN, token(MINT, VAULT, 5000, delegate=OTHER), 1)})
    send('source bad option tag', mint(), TOKEN,
         {ata(VAULT): (TOKEN, token(MINT, VAULT, 5000)[:72] + b'\x02' + token(MINT, VAULT, 5000)[73:], 1)})
    send('source owned by other program', mint(), TOKEN, {ata(VAULT): (TOKEN_2022, token(MINT, VAULT, 5000), 1)})
    send('legacy source too long', mint(), TOKEN, {ata(VAULT): (TOKEN, token(MINT, VAULT, 5000) + b'\x00', 1)})
    send('source missing, nothing listed', mint(), TOKEN, {},
         rpc={'getTokenAccountsByOwner': {str(TOKEN): listing(), str(TOKEN_2022): listing()}})
    elsewhere = key('aux-account')
    send('source missing, held elsewhere', mint(), TOKEN, {},
         rpc={'getTokenAccountsByOwner': {str(TOKEN): listing(parsed(elsewhere, TOKEN, MINT, VAULT)),
                                          str(TOKEN_2022): listing()}})
    send('uninitialized mint', mint(initialized=0), TOKEN, src)
    send('mint truncated', mint()[:81], TOKEN, src)
    send('mint missing', b'', SYSTEM, src)

    t22 = TOKEN_2022
    s22 = {ata(VAULT, t22): (t22, token(MINT, VAULT, 5000, exts=[(7, b'')]), 2074080)}
    d22 = {ata(RECIPIENT, t22): (t22, token(MINT, RECIPIENT, 0, exts=[(7, b'')]), 2074080)}
    send('token-2022 plain to new account', mint(), t22, s22)
    send('token-2022 to existing account', mint(), t22, {**s22, **d22})
    for epoch in (4, 5):
        send(f'transfer fee at epoch {epoch}', mint([(1, fee_config(100, 250, 5)), ]), t22,
             {ata(VAULT, t22): (t22, token(MINT, VAULT, 5000, exts=[(7, b''), (2, bytes(8))]), 1)},
             amount=4001, rpc={'getEpochInfo': {'epoch': epoch, 'slotIndex': 0}})
    send('transfer fee capped', mint([(1, fee_config(100, 100, 0, maximum=3))]), t22,
         {ata(VAULT, t22): (t22, token(MINT, VAULT, 5000, exts=[(2, bytes(8))]), 1)},
         rpc={'getEpochInfo': {'epoch': 1}})
    send('transfer fee invalid basis points', mint([(1, fee_config(10001, 10001, 0))]), t22, s22,
         rpc={'getEpochInfo': {'epoch': 1}})
    send('transfer fee bad epoch', mint([(1, fee_config(1, 1, 0))]), t22, s22, rpc={'getEpochInfo': {'epoch': -1}})
    send('nft hook without program sent', mint([(14, hook(None))], decimals=0), t22,
         {ata(VAULT, t22): (t22, token(MINT, VAULT, 1, exts=[(7, b''), (15, b'\x00')]), 1)}, amount=1)
    send('active hook refused', mint([(14, hook(HOOK))], decimals=0), t22, s22, amount=1)
    send('changing display amount refused', mint([(10, bytes(52))]), t22, s22)
    send('non-transferable mint', mint([(9, b'')]), t22,
         {ata(VAULT, t22): (t22, token(MINT, VAULT, 5000, exts=[(7, b''), (13, b'')]), 1)})
    send('cpi guard on', mint(), t22, {ata(VAULT, t22): (t22, token(MINT, VAULT, 5000, exts=[(11, b'\x01')]), 1)})
    send('cpi guard off', mint(), t22, {ata(VAULT, t22): (t22, token(MINT, VAULT, 5000, exts=[(11, b'\x00')]), 1)})
    send('default state frozen new account', mint([(6, b'\x02')]), t22, s22)
    send('default state initialized new account', mint([(6, b'\x01')]), t22, s22)
    send('destination memo required', mint(), t22,
         {**s22, ata(RECIPIENT, t22): (t22, token(MINT, RECIPIENT, 0, exts=[(8, b'\x01')]), 1)})
    for allow in (0, 1):
        conf = bytearray(295)
        conf[262] = allow
        send(f'destination confidential allow={allow}', mint(), t22,
             {**s22, ata(RECIPIENT, t22): (t22, token(MINT, RECIPIENT, 0, exts=[(5, bytes(conf))]), 1)})
    send('destination non-transferable account', mint(), t22,
         {**s22, ata(RECIPIENT, t22): (t22, token(MINT, RECIPIENT, 0, exts=[(13, b'')]), 1)})
    send('mint length 355', mint() + bytes(355 - len(mint())), t22, s22)
    send('mint bad account type', tlv(mint()[:82], 2, [(6, b'\x01')]), t22, s22)
    send('mint unknown extension', mint([(99, b'')]), t22, s22)
    send('mint misplaced extension', mint([(2, bytes(8))]), t22, s22)
    send('mint duplicate extension', mint([(6, b'\x01'), (6, b'\x01')]), t22, s22)
    send('mint wrong extension size', mint([(6, b'\x01\x01')]), t22, s22)
    send('mint extension overruns', mint([(6, b'\x01')])[:-1], t22, s22)
    send('mint truncated header', mint([(6, b'\x01')]) + b'\x01\x00', t22, s22)
    send('mint trailing zeros', mint([(6, b'\x01')]) + bytes(7), t22, s22)
    send('mint metadata short', mint([(19, bytes(79))]), t22, s22)
    send('mint metadata', mint([(18, bytes(64)), (19, bytes(90))]), t22, s22)
    send('mint confidential without fee config', mint([(16, bytes(129))]), t22, s22)
    send('mint pausable without confidential', mint([(24, bytes(132))]), t22, s22)
    send('mint nontransferable and fee', mint([(1, fee_config(0, 0, 0)), (9, b'')]), t22,
         {ata(VAULT, t22): (t22, token(MINT, VAULT, 5000, exts=[(2, bytes(8)), (13, b'')]), 1)},
         rpc={'getEpochInfo': {'epoch': 1}})

    def close(name, accounts, mint_key=MINT, rpc=None):
        world = World(accounts, rpc)

        def call():
            instruction, address, lamports, native = assets.prepare_close(world.rpc, world.read, VAULT, mint_key)
            return {'instruction': ix(instruction), 'address': str(address), 'lamports': lamports, 'native': native}
        case(name, 'prepare_close', {'vault': str(VAULT), 'mint': str(mint_key)}, world, call)

    close('close empty account', {ata(VAULT): (TOKEN, token(MINT, VAULT, 0), 2039280)})
    close('close frozen empty account', {ata(VAULT): (TOKEN, token(MINT, VAULT, 0, state=2), 2039280)})
    close('close non-empty refused', {ata(VAULT): (TOKEN, token(MINT, VAULT, 1), 2039280)})
    close('close native account', {ata(VAULT): (TOKEN, token(MINT, VAULT, 7, native=2039280), 2039287)})
    close('close authority mismatch', {ata(VAULT): (TOKEN, token(MINT, VAULT, 0, close=OTHER), 1)})
    close('close authority vault', {ata(VAULT): (TOKEN, token(MINT, VAULT, 0, close=VAULT), 1)})
    close('close token-2022', {ata(VAULT, t22): (t22, token(MINT, VAULT, 0, exts=[(7, b'')]), 2074080)})
    close('close withheld fees', {ata(VAULT, t22): (t22, token(MINT, VAULT, 0, exts=[(2, b'\x01' + bytes(7))]), 1)})
    conf = bytearray(295)
    conf[40] = 1
    close('close confidential balance', {ata(VAULT, t22): (t22, token(MINT, VAULT, 0, exts=[(5, bytes(conf))]), 1)})
    close('close first refusal kept', {ata(VAULT): (TOKEN, token(MINT, VAULT, 1), 1),
                                       ata(VAULT, t22): (t22, token(MINT, VAULT, 0), 1)})
    close('close legacy refused, 2022 ok', {ata(VAULT): (TOKEN, token(OTHER, VAULT, 0), 1),
                                           ata(VAULT, t22): (t22, token(MINT, VAULT, 0, exts=[(7, b'')]), 1)})
    close('close nothing', {}, rpc={'getTokenAccountsByOwner': {str(TOKEN): listing(), str(TOKEN_2022): listing()}})
    close('close held elsewhere', {}, rpc={'getTokenAccountsByOwner': {
        str(TOKEN): listing(), str(TOKEN_2022): listing(parsed(elsewhere, t22, MINT, VAULT))}})

    asset, group = key('asset'), key('collection')
    group_account = (MPL_CORE, bytes([5]) + bytes(100), 1)

    def core(name, raw, collection=None, recipient=RECIPIENT, sponsor=SPONSOR, owner=MPL_CORE, extra=None):
        world = World({asset: (owner, raw, 3000000), **(extra or {})})
        case(name, 'prepare_core', {'vault': str(VAULT), 'sponsor': str(sponsor), 'asset': str(asset),
                                    'recipient': str(recipient), 'collection': collection and str(collection)}, world,
             lambda: ix(assets.prepare_core(None, world.read, VAULT, sponsor, asset, recipient, collection)))

    core('core asset send', core_asset(VAULT))
    core('core asset with address authority', core_asset(VAULT, 1, OTHER))
    core('core asset in collection', core_asset(VAULT, 2, group), extra={group: group_account})
    core('core asset in named collection', core_asset(VAULT, 2, group), collection=group, extra={group: group_account})
    core('core asset wrong collection', core_asset(VAULT, 2, group), collection=OTHER)
    core('core asset collection without one', core_asset(VAULT), collection=group)
    core('core collection account invalid', core_asset(VAULT, 2, group), extra={group: (MPL_CORE, bytes([1]), 1)})
    core('core collection missing', core_asset(VAULT, 2, group))
    core('frozen core asset', core_asset(VAULT, frozen_plugin=True))
    core('core asset not owned by vault', core_asset(OTHER))
    core('core asset wrong program', core_asset(VAULT), owner=TOKEN)
    core('core bad authority', core_asset(VAULT)[:33] + b'\x03' + core_asset(VAULT)[34:])
    core('core truncated authority', core_asset(VAULT, 2, group)[:50])
    core('core truncated string', core_asset(VAULT)[:40])
    core('core bad utf-8', core_asset(VAULT, name=b'\xff'))
    core('core bad sequence', core_asset(VAULT)[:-1] + b'\x02')
    core('core sequence truncated', core_asset(VAULT)[:-1] + b'\x01' + bytes(7))
    core('core sequence present', core_asset(VAULT)[:-1] + b'\x01' + bytes(8))
    core('core recipient is vault', core_asset(VAULT), recipient=VAULT)
    core('core recipient is system', core_asset(VAULT), recipient=SYSTEM)
    core('core sponsor is asset', core_asset(VAULT), sponsor=asset)

    def tokens(name, legacy, t2022):
        world = World(rpc={'getTokenAccountsByOwner': {str(TOKEN): legacy, str(TOKEN_2022): t2022}})
        case(name, 'list_tokens', {'vault': str(VAULT)}, world, lambda: assets.list_tokens(world.rpc, VAULT))

    good = parsed(ata(VAULT), TOKEN, MINT, VAULT)
    tokens('list tokens', listing(good, parsed(elsewhere, TOKEN, OTHER, VAULT, '0', 0, '0', 'frozen')),
           listing(parsed(ata(VAULT, t22), t22, MINT, VAULT, '18446744073709551615', 9, '18446744073.709551615')))
    tokens('list tokens empty', listing(), listing())
    tokens('list tokens bad response', {'value': None}, listing())
    tokens('list tokens duplicate', listing(good, good), listing())
    bad = [('owner', lambda e: e['account'].update(owner=str(t22))),
           ('executable', lambda e: e['account'].update(executable=0)),
           ('program', lambda e: e['account']['data'].update(program='spl-token-2022')),
           ('type', lambda e: e['account']['data']['parsed'].update(type='mint')),
           ('info owner', lambda e: e['account']['data']['parsed']['info'].update(owner=str(OTHER))),
           ('state', lambda e: e['account']['data']['parsed']['info'].update(state='uninitialized')),
           ('amount sign', lambda e: e['account']['data']['parsed']['info']['tokenAmount'].update(amount='-1')),
           ('amount number', lambda e: e['account']['data']['parsed']['info']['tokenAmount'].update(amount=1)),
           ('amount too big', lambda e: e['account']['data']['parsed']['info']['tokenAmount'].update(amount=str(2**64))),
           ('amount empty', lambda e: e['account']['data']['parsed']['info']['tokenAmount'].update(amount='')),
           ('ui missing', lambda e: e['account']['data']['parsed']['info']['tokenAmount'].pop('uiAmountString')),
           ('ui format', lambda e: e['account']['data']['parsed']['info']['tokenAmount'].update(uiAmountString='1.')),
           ('decimals float', lambda e: e['account']['data']['parsed']['info']['tokenAmount'].update(decimals=6.0)),
           ('decimals bool', lambda e: e['account']['data']['parsed']['info']['tokenAmount'].update(decimals=True)),
           ('decimals range', lambda e: e['account']['data']['parsed']['info']['tokenAmount'].update(decimals=256)),
           ('mint', lambda e: e['account']['data']['parsed']['info'].update(mint='xyz')),
           ('pubkey', lambda e: e.update(pubkey=5)),
           ('missing data', lambda e: e['account'].pop('data'))]
    for label, edit in bad:
        entry = json.loads(json.dumps(good))
        edit(entry)
        tokens(f'list tokens bad {label}', listing(entry), listing())

    out = pathlib.Path(__file__).parent / 'vectors' / 'assets.json'
    out.write_text(json.dumps(CASES, indent=1) + '\n')
    print(len(CASES), 'cases', sum('err' in c for c in CASES), 'refusals')


main()
