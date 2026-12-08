"""Offline ABI and command-line checks."""

import argparse
import base64
import hashlib
import io
import os
from unittest.mock import patch

from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.system_program import decode_allocate_with_seed, decode_assign_with_seed, decode_create_account_with_seed, decode_transfer

import wallet
from wallet import execute_message, pay_message, plan_message, positive_amount, recipient_address, withdraw_message
from localnet import RECEIPT_LEN, _receipt_setup, receipt_address


if __name__ == "__main__":
    scope, sponsor, recipient, head = bytes(range(128)), b"s" * 32, b"r" * 32, b"h" * 32
    amount, nonce, expiry = (n.to_bytes(8, "little") for n in (6, 7, 8))
    assert withdraw_message(scope, sponsor, recipient, 6, 7, 8) == (
        b"Basalt/withdraw/3" + scope + sponsor + recipient + amount + nonce + expiry)
    assert pay_message(scope, recipient, 6, 7, 8, head) == b"Basalt/pay/2" + scope + recipient + amount + nonce + expiry + head
    assert plan_message(scope, sponsor, 7, 8, head) == b"Basalt/plan/3" + scope + sponsor + nonce + expiry + head
    assert execute_message(scope, sponsor, 7, 8, recipient, [(head, False, True)], b"ix") == (
        b"Basalt/execute/3" + scope + sponsor + nonce + expiry + recipient + b"\x01" + head + b"\x02ix"
    )
    payer, vault, program = Keypair.from_seed(bytes(range(32))), Pubkey.from_bytes(head), Pubkey.from_bytes(recipient)
    seed, address = receipt_address(payer, vault, 7, program)
    assert seed == hashlib.sha256(bytes(range(32)) + head + nonce).hexdigest()[:16]
    expected = hashlib.sha256(bytes(payer.pubkey()) + seed.encode("ascii") + recipient).digest()
    create, = _receipt_setup(program, payer.pubkey(), address, seed, 0, 100)
    assert bytes(decode_create_account_with_seed(create)["to_pubkey"]) == expected
    assert decode_create_account_with_seed(create)["space"] == RECEIPT_LEN == 93
    top_up, allocate, assign = _receipt_setup(program, payer.pubkey(), address, seed, 1, 99)
    assert decode_transfer(top_up)["lamports"] == 99 and decode_allocate_with_seed(allocate)["space"] == 93
    assert decode_assign_with_seed(assign)["owner"] == program

    domain, key = wallet.DEMO_DOMAIN, b"k" * 32
    derived = bytes(wallet.vault_address(key, domain, bytes(program)))
    scope = domain + bytes(program) + derived + key
    request = withdraw_message(scope, sponsor, bytes(vault), 6, 7, 8)
    assert wallet.request_digest(key, request) == hashlib.sha256(request).digest()
    assert wallet.request_digest(key, plan_message(scope, sponsor, 7, 8, head))
    assert wallet.request_digest(key, execute_message(scope, sponsor, 7, 8, bytes(payer.pubkey()), [(derived, False, True)], b"ix"))
    with patch.object(wallet, "openssl", side_effect=AssertionError("signed an incomplete request")):
        for invalid in (bytes(32), request[:-1], pay_message(scope, bytes(vault), 6, 7, 8, head)):
            try:
                wallet.sign_request(b"", key, invalid)
            except ValueError:
                continue
            raise AssertionError("accepted an incomplete request")
    assert wallet.send_amount("0.25", 9, False) == 250_000_000
    assert wallet.send_amount("2.50", 2, False) == 250
    assert wallet.display_amount(250, 2) == "2.5"
    token = {"amount": 100, "decimals": 2}
    assert [wallet.token_units({**token, "scaled": scaled}) for scaled in (True, False)] == ["1 (unscaled)", "1"]
    default = os.path.expanduser("~/.basalt/fees.json")
    given = argparse.Namespace(local=False, fees=default)
    assert wallet.command_text(given, "reclaim", key=False) == f"./basalt --network mainnet reclaim --fees {default}"
    os.environ["BASALT_FEES"] = default
    assert wallet.command_text(argparse.Namespace(local=False), "reclaim", key=False) == f"./basalt --network mainnet reclaim --fees {default}"
    del os.environ["BASALT_FEES"]
    assert positive_amount("18446744073709551615") == (1 << 64) - 1
    assert recipient_address(str(vault)) == bytes(vault)
    for parse, value in [(positive_amount, x) for x in ("0", "-1", "18446744073709551616")] + [(recipient_address, "?")]:
        try:
            parse(value)
        except argparse.ArgumentTypeError:
            continue
        raise AssertionError(f"accepted invalid argument {value!r}")
    from solders.instruction import AccountMeta, Instruction
    from localnet import _execute_instruction
    sponsor, receipt, target = payer.pubkey(), Pubkey.from_bytes(b"c" * 32), Pubkey.from_bytes(b"t" * 32)

    def call(count):
        metas = [AccountMeta(target, False, False)] + [
            AccountMeta(Pubkey.from_bytes(i.to_bytes(32, "little")), False, True) for i in range(1, count)]
        return Instruction(target, b"ix", metas)

    assert len(_execute_instruction(program, vault, receipt, sponsor, call(60), 7, 8).accounts) == 63
    for bad, text in ((call(61), "This call needs 65 accounts in one transaction; the limit is 64."),
                      (Instruction(target, b"", [AccountMeta(target, False, True), AccountMeta(target, False, False)]),
                       "The same account appears twice with different signer or writable flags.")):
        try:
            _execute_instruction(program, vault, receipt, sponsor, bad, 7, 8)
        except ValueError as error:
            assert str(error).startswith(text), error
            continue
        raise AssertionError("accepted an invalid call")
    import localnet
    for name in ("key", "fees"):
        try:
            wallet.key_paths(argparse.Namespace(command="assets", wallet=None, **{name: ""}), None)
            raise AssertionError(name)
        except ValueError as error:
            assert str(error) == f"Give a file after --{name}.", error
    import tempfile
    with tempfile.TemporaryDirectory() as root:
        home, link = os.path.join(root, "home"), os.path.join(root, "link")
        os.makedirs(os.path.join(home, ".basalt", "wallets"))
        os.symlink(home, link)
        with patch.dict(os.environ, {"HOME": home}):
            plain = wallet.state_folder(os.path.join(home, ".basalt", "wallets", "wallet-1.pem"))
            assert plain == os.path.join(home, ".basalt")
            assert wallet.state_folder(os.path.join(link, ".basalt", "wallets", "wallet-1.pem")) == plain
        for name in ("wallet-1.PEM", "a.pem", "c.txt"):
            open(os.path.join(home, name), "w").close()
        assert [os.path.basename(p) for p in wallet.wallet_list(home)] == ["wallet-1.PEM", "a.pem"]
    from assets import TOKEN, MPL_CORE, _mint_kinds, describe
    good, shut = bytes(44) + bytes([6, 1]) + bytes(36), bytes(44) + bytes([6, 0]) + bytes(36)
    mint_at = lambda raw, owner=TOKEN: {"data": [base64.b64encode(raw).decode(), "base64"],
                                         "executable": False, "owner": str(owner)}
    one = lambda value: lambda method, params: {"value": [value]}
    fresh = lambda: [{"mint": str(Pubkey.from_bytes(b"m" * 32)), "token_program": str(TOKEN), "amount": 1}]
    for value in (None, mint_at(good[:81]), mint_at(shut), {"data": ["!", "base64"], "executable": False,
                                                             "owner": str(TOKEN)}, mint_at(good, MPL_CORE)):
        tokens = fresh()
        try:
            describe(one(value), tokens)
            raise AssertionError(value)
        except ValueError:
            pass
        tokens = fresh()
        describe(one(value), tokens, listing=True)
        assert tokens[0].get("unread"), value
    from assets import over_limit_text
    assert over_limit_text(20001).endswith("Send by mint address: ./basalt send RECIPIENT AMOUNT --token MINT.")
    tokens = fresh()
    describe(one(mint_at(good)), tokens, listing=True)
    assert not tokens[0].get("unread") and tokens[0]["decimals"] == 6
    cut = bytes(166) + bytes([10, 0, 8, 0]) + bytes(8) + bytes([25, 0, 40, 0, 1, 2])
    assert _mint_kinds(cut) == [10] and _mint_kinds(cut[:170]) == []
    built = localnet.Vault(None, bytes(32), bytes(32), 9, 4, 81)
    assert [localnet._behind(localnet.Vault(None, b"", b"", 0, n, z), built)
            for n, z in ((3, 81), (0, 0), (4, 81), (5, 81))] == [True, True, False, False]

    def busy(refusals, retry):
        answers = [(429, b"", retry)] * refusals + [(200, b'{"jsonrpc": "2.0", "id": 1, "result": 7}', None)]
        slept = []
        with patch.object(localnet, "_exchange", side_effect=answers), patch.object(localnet.time, "sleep", slept.append):
            try:
                return localnet._rpc_once(localnet.LOCAL, "getSlot", [], 60), slept
            except ValueError as error:
                return str(error), slept

    assert busy(1, 2.0) == (7, [2.0])
    assert busy(3, 30.0) == (7, [10.0, 10.0, 10.0])
    assert busy(3, None) == (7, [10.0, 10.0, 10.0])
    assert busy(4, 1.0) == ("Solana RPC getSlot: HTTP 429", [1.0, 1.0, 1.0])
    endpoint = argparse.Namespace(local=False, network="devnet", rpc="https://rpc.example")
    assert wallet.command_text(endpoint, "claim", key=False) == "./basalt --network devnet claim"
    assert wallet.rpc_note(endpoint) == " Use the same --rpc."
    import localnet
    assert [localnet.reply_limit(m) for m in ("getMultipleAccounts", "getTokenAccountsByOwner", "getSlot", "getAccountInfo")] == [
        8 << 20, 8 << 20, 65536, 16 << 20]
    from network import DEVNET, LOCAL, MAINNET
    for public in (MAINNET, DEVNET):
        scoped = argparse.Namespace(domain=public.domain, program=public.program, vault=None, expires=9)
        try:
            wallet.offline(scoped, None, bytes(32), LOCAL)
            raise AssertionError("signed a public scope under --local")
        except ValueError as error:
            assert str(error) == f"This wallet program is the one of {public.name}. Use --network {public.name}."
    for command in ("sign", "plan"):
        unnamed = argparse.Namespace(command=command, domain=None, program=None, vault=None, expires=9, request=1,
                                     sponsor=None, pay=None)
        try:
            wallet.offline(unnamed, None, b"k" * 32, LOCAL)
            raise AssertionError("signed without a sponsor")
        except ValueError as error:
            assert str(error) == "Set --sponsor to the fee address that will send the request."
    for empty in (dict(network=""), dict(rpc="")):
        try:
            wallet.choose_profile(argparse.Namespace(local=False, **empty))
            raise AssertionError("accepted an empty choice")
        except ValueError:
            pass
    import assets
    from solders.pubkey import Pubkey as Key
    mint, system = Key(bytes([7] * 32)), str(Key(bytes(32)))

    def refusing(method, params):
        raise localnet.RPCError(method, "Invalid param: could not find mint")

    def text(call):
        try:
            call()
        except (ValueError, argparse.ArgumentTypeError) as error:
            return str(error)
        raise AssertionError("accepted a mistake")
    named = argparse.Namespace(profile=MAINNET)
    owned = lambda rpc, address: (system, b"", 1)
    others = [Key(bytes([n] * 32)) for n in (1, 2, 3)]
    for actual, expected in [
        (text(lambda: wallet.send_amount("0", 9, False)), "Enter a positive amount, such as 0.25."),
        (text(lambda: wallet.recipient_address("notanaddress")), "notanaddress is not a Solana address."),
        (text(lambda: wallet.recipient_address("a\x1b[2Jb")), "a?[2Jb is not a Solana address."),
        (text(lambda: wallet.recipient_address("x" * 5000)), "x" * 61 + "... is not a Solana address."),
        (text(lambda: wallet.on_network(lambda: assets.mint_details(refusing, owned, mint), named)),
         f"{mint} is not a token mint on mainnet. Check the mint with ./basalt assets."),
        (text(lambda: wallet.on_network(lambda: assets.prepare_close(refusing, owned, others[0], mint), named)),
         f"{mint} is not a token mint on mainnet. Check the mint with ./basalt assets."),
        (text(lambda: wallet.on_network(lambda: assets.prepare_core(refusing, owned, others[0], others[1], mint, others[2], None), named)),
         f"{mint} is not a Metaplex Core asset on mainnet."),
    ]:
        assert actual == expected, (actual, expected)
    import tempfile
    from localnet import read_fee_key
    with tempfile.TemporaryDirectory() as folder:
        fees, pem = os.path.join(folder, "fees.json"), os.path.join(folder, "key.pem")
        with open(fees, "w") as file:
            file.write(str(list(bytes(payer))).replace(" ", ""))
        with open(pem, "wb") as file:
            file.write(b"x" * 4097)
        os.chmod(fees, 0o640)
        assert text(lambda: read_fee_key(fees)) == (
            f"The key file {fees} must be closed to other users. Fix it with: chmod 600 {fees}")
        os.chmod(fees, 0o600)
        assert read_fee_key(fees).pubkey() == payer.pubkey()
        os.chmod(pem, 0o600)
        assert text(lambda: wallet.read_key(pem)) == wallet.NOT_A_KEY
        made = os.path.join(folder, "made.pem")
        with patch.object(wallet, "sign_digest", lambda pem, digest: bytes(wallet.SIGNATURE_BYTES)):
            assert "did not produce a valid signature" in text(lambda: wallet.create_key(made))
        assert not os.path.lexists(made)
        assert len(wallet.create_key(made)) == 32
        import localnet
        pending = os.path.join(folder, "pending-W")
        assert localnet.read_pending(pending) is None
        localnet._write_pending(pending, "W", 7, 1150, 2000)
        assert os.stat(pending).st_mode & 0o777 == 0o600
        assert localnet.read_pending(pending) == {"wallet": "W", "network": "", "request": 7, "last_slot": 1150,
                                                  "last_block_height": 2000}
        localnet._drop_pending(pending, 7, 1151)
        localnet._drop_pending(pending, 8)
        assert os.path.lexists(pending)
        localnet._drop_pending(pending, 7, 1150)
        assert not os.path.lexists(pending)
        refused = (f"{pending} is not a pending send file, so it is left as it is. "
                   "If no send of this wallet is in flight, remove it and run the command again.")
        line = "wallet=W\nnetwork=local\nrequest=1\nlast_slot=2\n"
        for shape in ("", line, line + "last_block_height=9223372036854775809\n", line + "last_block_height=\u0661\n",
                      line + "last_block_height=3\nextra=1\n", "x" * 5000, "not a pending send\n"):
            with open(pending, "w") as file:
                file.write(shape)
            os.chmod(pending, 0o600)
            assert text(lambda: localnet.read_pending(pending)) == refused, shape
        assert text(lambda: localnet._write_pending(pending, "W", 7, 1150, 2000)) == refused
        assert text(lambda: localnet._drop_pending(pending, 7)) == refused
        os.unlink(pending)
        for slot, height in ((localnet.PENDING_LIMIT + 1, 2000), (1150, (1 << 64) - 1)):
            assert text(lambda: localnet._write_pending(pending, "W", 7, slot, height)) == localnet.UNSOUND
            assert not os.path.exists(pending)
        os.chmod(folder, 0o500)
        try:
            closed = text(lambda: localnet._pending_writable(pending))
        finally:
            os.chmod(folder, 0o700)
        assert closed == (f"Could not write in the key folder {folder}: a send keeps its pending file there. "
                          "Make the folder writable and run the command again.") or os.getuid() == 0
        os.symlink(fees, pending)
        assert text(lambda: localnet.read_pending(pending)) == refused
        os.unlink(pending)
        answers = []

        def stub(method, params, *rest):
            if method == "getSignatureStatuses":
                return {"value": [{"confirmationStatus": "confirmed", "slot": 400001, "err": None}]}
            return answers.pop(0)
        account = {"owner": str(payer.pubkey()), "lamports": 1, "data": ["", "base64"], "executable": False}
        with patch.object(localnet, "BEHIND_PAUSE", 0):
            localnet._wait(stub, ["S"])
            answers[:] = [{"context": {"slot": 400000}, "value": None}, {"context": {"slot": 400001}, "value": account}]
            assert localnet.read_account(stub, payer.pubkey())[2] == 1 and not answers
            answers[:] = [{"context": {"slot": 400000}, "value": None}] * (localnet.BEHIND_READS + 1)
            assert text(lambda: localnet.read_account(stub, payer.pubkey())) == localnet.BEHIND and not answers
        localnet._FLOORS.clear()

        def holder(owner, executable=False, data=b""):
            value = None if owner is None else {"owner": owner, "lamports": 1,
                                                "data": [base64.b64encode(data).decode(), "base64"],
                                                "executable": executable}
            return lambda method, params, *rest: {"context": {"slot": 1}, "value": value}
        import assets
        other, target = "11111111111111111111111111111111", Pubkey.from_bytes(b"t" * 32)
        program = Pubkey.from_bytes(b"p" * 32)
        record = lambda size: b"QKEEPV01" + bytes(size - 8)
        check = lambda rpc, to, core: text(lambda: wallet.asset_recipient(rpc, program, to, (vault,), core))
        for to in (vault, localnet.SYSTEM, assets.TOKEN_2022, assets.MPL_CORE):
            assert check(holder(None), to, False) == "Choose a different recipient address."
        assert check(holder(other, True), target, False) == (
            "This address is a program account: the network marks it executable. "
            "Only that program's authority could move tokens sent there. Choose another recipient.")
        assert check(holder(str(assets.TOKEN)), target, True) == (
            "This address is a token account or a mint, not a wallet address. Use the address of the wallet that owns it.")
        for owner, data in ((str(assets.MPL_CORE), b""), (wallet.SYSVAR, b""), (wallet.LOADERS[2], b""),
                            (str(program), bytes(93)), (str(program), record(93)),
                            ("ARX4VqgT14JSTQjYJpdYudbknxWKteAUXBUamUUvvr9u", b""), (other, b"x")):
            assert check(holder(owner, data=data), target, False) == "This address cannot receive tokens. Choose another recipient."
        assert check(holder(wallet.SYSVAR), target, True) == "This address cannot receive this asset. Choose another recipient."
        for owner, data in ((None, b""), (other, b""), (str(program), record(81)), (str(program), record(121))):
            assert wallet.asset_recipient(holder(owner, data=data), program, target, (vault,), False) is None
        pay = lambda owner, data=b"": text(lambda: wallet.payee_cost(holder(owner, data=data), vault, program, target, 1))
        for owner in (assets.TOKEN, assets.TOKEN_2022):
            assert pay(str(owner)) == ("This address is a token account or a mint, not a wallet address. "
                                       "Use the address of the wallet that owns it.")
        for owner, data in ((str(assets.MPL_CORE), b""), (wallet.LOADERS[2], b""), (wallet.SYSVAR, b""),
                            (str(program), bytes(93)), (str(program), record(93))):
            assert pay(owner, data) == "This address cannot receive SOL. Choose another recipient."
        for owner, data in ((other, b""), (other, b"x"), (str(Pubkey.from_bytes(b"q" * 32)), b"x"),
                            (str(program), record(81)), (str(program), record(121))):
            assert wallet.payee_cost(holder(owner, data=data), vault, program, target, 1) == 0
    vector_key = bytes.fromhex("1010a04fbdbbe331ef54e52b4e58bcb00a7334ac5998af386cd155d989d6246c"
                               "50db57e8f03f02b7c670e4611f07c8cf3c91e93cd3e8586312337465d64b2056")
    plain = wallet._private_pem(vector_key)
    sealed = lambda text: wallet.SEALED_BEGIN + b"\n" + text.encode() + wallet.SEALED_END + b"\n"
    v1 = sealed("QkFTQUxUS0YBAQAAAAECAwQFBgcICQoLDA0ODxAREhMUFRYXGBkaGxwdHh9Q21fo\n"
                "8D8Ct8Zw5GEfB8jPPJHpPNPoWGMSM3Rl1ksgVr3xDfTkj2Nxz6QaDSFMaK29UCtE\n"
                "qdY/mZeHdYHk98arO6c0Z9FF5SGRElFMwCgHpVFjgTzi2G/tNPi5TerxOc5CTebr\n90GiEyv/o69n7Gl0\n")
    v2 = sealed("QkFTQUxUS0YBAQAAICEiIyQlJicoKSorLC0uLzAxMjM0NTY3ODk6Ozw9Pj9Q21fo\n"
                "8D8Ct8Zw5GEfB8jPPJHpPNPoWGMSM3Rl1ksgVqsYUNsl0U/F6XEfW2cO8mb7b+LW\n"
                "qnZ0mK3oZ42ELpIaxxiE2bVH1/s5KU2RKKRVhQYubEaqnF3KJZ5oppARh9XwrRmK\nOgQ6HEblXaCuFaok\n")
    p2 = bytes.fromhex("20436166c3a92077616c6c657420766563746f722120")
    assert wallet.encrypt_key(plain, b"Basalt vector only!", bytes(range(32))) == v1
    assert wallet.encrypt_key(plain, p2, bytes(range(32, 64))) == v2
    assert wallet.decrypt_key(v1, b"Basalt vector only!") == plain == wallet.decrypt_key(v2, p2)
    assert wallet.is_encrypted(v2) and not wallet.is_encrypted(plain)
    assert wallet.public_key(v2) == wallet.public_key(plain)

    def encoded(body, fix=True):
        if fix:
            body = body[:140] + hashlib.sha256(body[:140]).digest()[:16]
        text = base64.b64encode(body).rstrip(b"=").decode()
        return sealed("".join(text[i:i + 64] + "\n" for i in range(0, len(text), 64)))

    def refused(call):
        try:
            call()
        except ValueError as error:
            return str(error)
        raise AssertionError("accepted a damaged key file")

    body = wallet.sealed_body(v2)
    flipped = body[:76] + bytes([body[76] ^ 1]) + body[77:]
    with patch.object(wallet.hashlib, "scrypt", side_effect=AssertionError("derived without need")):
        assert refused(lambda: wallet.decrypt_key(encoded(flipped, False), p2)) == wallet.DAMAGED
        assert refused(lambda: wallet.decrypt_key(encoded(body[:9] + b"\x02" + body[10:]), p2)) == wallet.NEWER
        assert refused(lambda: wallet.decrypt_key(encoded(body[:9] + b"\x02" + body[10:], False), p2)) == wallet.NEWER
        assert refused(lambda: wallet.decrypt_key(encoded(b"BASALTKF\x02\x01\x00\x00" + bytes(88), False), p2)) == wallet.NEWER
    assert refused(lambda: wallet.decrypt_key(encoded(flipped), p2)) == wallet.WRONG_PASSWORD
    assert refused(lambda: wallet.decrypt_key(v2, p2.replace(b"\xc3\xa9", b"e\xcc\x81"))) == wallet.WRONG_PASSWORD
    assert refused(lambda: wallet.decrypt_key(v2, b"wrong")) == wallet.WRONG_PASSWORD
    bad_root = wallet._private_pem(vector_key[:-1] + b"\x57")
    with patch.object(wallet, "public_key", return_value=b""):
        bad = wallet.encrypt_key(bad_root, p2)
    assert refused(lambda: wallet.decrypt_key(bad, p2)) == wallet.DAMAGED
    key = wallet.public_key(v2)
    assert wallet.public_key(v2.replace(b"\n", b"\r\n")) == key == wallet.public_key(v2[:-1])
    for damaged in (v2 + v2, v2 + b"x", v2[:50] + b" " + v2[51:], v2.replace(b"Faok\n", b"Fao=\n"), v2.ljust(513, b"\n")):
        assert refused(lambda: wallet.public_key(damaged)) == wallet.DAMAGED
    wrapped = base64.b64encode(body).rstrip(b"=").decode()
    wrapped = sealed("".join(wrapped[a:b] + "\n" for a, b in ((0, 60), (60, 124), (124, 188), (188, 208))))
    for damaged in (encoded(body[:44] + bytes(32) + body[76:]), encoded(b"C" + body[1:]), wrapped,
                    v2.replace(b"\n", b"\r", 2)):
        assert refused(lambda: wallet.public_key(damaged)) == wallet.DAMAGED
    stdin_args = type("Args", (), {"password_stdin": True})()
    for typed, problem in (("Short1!", "Use 8 characters or more."), ("nocapital1!", "A password needs a capital letter, "
                           "a digit and a symbol."), ("x" * 1025, "This password is too long.")):
        with patch.object(wallet, "read_password", return_value=typed.encode()):
            assert refused(lambda: wallet.new_password(stdin_args)) == problem
    with patch.object(wallet, "read_password", return_value=b"kQ7#vX2m!R"):
        assert wallet.new_password(stdin_args) == b"kQ7#vX2m!R"
    for line in (b"\xff\xfe1Aa!\n", b"a\x07Bc1!xyz\n", b"A1!" + b"x" * 1022 + b"\n"):
        piped = type("Stdin", (), {"buffer": io.BytesIO(line), "isatty": lambda self: False})()
        with patch.object(wallet.sys, "stdin", piped):
            assert refused(lambda: wallet.read_password(stdin_args, "")) == "This password cannot be used."
    piped = type("Stdin", (), {"buffer": io.BytesIO(b" Caf\xc3\xa9 1!\r\n"), "isatty": lambda self: False})()
    with patch.object(wallet.sys, "stdin", piped):
        assert wallet.read_password(stdin_args, "") == b" Caf\xc3\xa9 1!"
    fresh = wallet.encrypt_key(plain, b"pw")
    assert fresh != wallet.encrypt_key(plain, b"pw") and wallet.decrypt_key(fresh, b"pw") == plain
    assert refused(lambda: wallet.encrypt_key(plain, b"pw", bytes(31))) == "expected a 32-byte salt"
    import tempfile
    with tempfile.TemporaryDirectory() as folder:
        path = os.path.join(folder, "crlf.pem")
        with open(os.open(path, os.O_WRONLY | os.O_CREAT, 0o600), "wb") as file:
            file.write(plain.replace(b"\n", b"\r\n").rstrip())
        profile = type("Profile", (), {"domain": wallet.DEMO_DOMAIN, "program": wallet.DEMO_PROGRAM})()
        with patch.object(wallet, "read_password", return_value=b"kQ7#vX2m!R"), patch("builtins.print"):
            wallet.encrypt_command(stdin_args, profile, path)
            wallet.decrypt_command(stdin_args, profile, path)
        assert wallet.read_key(path) == plain
        with patch.object(wallet, "read_password", return_value=b"kQ7#vX2m!R"), patch("builtins.print"):
            wallet.encrypt_command(stdin_args, profile, path)
        with patch.object(wallet, "read_password", return_value=b"Wrong!pass1"), patch("builtins.print"):
            assert refused(lambda: wallet.decrypt_command(stdin_args, profile, path)) == "Wrong password. Nothing was changed."
            assert refused(lambda: wallet.decrypt_command(stdin_args, profile, path)) == "Wrong password. Nothing was changed."
        with patch.object(wallet, "read_password", return_value=b"A1!" + b"x" * 1022), patch("builtins.print"), \
                patch.object(wallet, "decrypt_key", side_effect=AssertionError("scrypt ran")):
            assert refused(lambda: wallet.decrypt_command(stdin_args, profile, path)) == "Wrong password. Nothing was changed."
        no_scrypt = patch.object(wallet.hashlib, "scrypt", side_effect=AssertionError("derived without need"))
        for data, command, problem in ((encoded(flipped, False)[:-1] + b"x\n", wallet.encrypt_command, wallet.DAMAGED),
                                       (encoded(flipped, False)[:-1] + b"x\n", wallet.decrypt_command, wallet.DAMAGED),
                                       (b"[1,2,3]", wallet.decrypt_command, wallet.NOT_A_KEY),
                                       (plain, wallet.decrypt_command, "This wallet key is not encrypted.")):
            os.unlink(path)
            with open(os.open(path, os.O_WRONLY | os.O_CREAT, 0o600), "wb") as file:
                file.write(data)
            with no_scrypt, patch("builtins.print"):
                assert refused(lambda: command(stdin_args, profile, path)) == problem
        os.link(path, path + ".copy")
        with no_scrypt, patch("builtins.print"):
            assert refused(lambda: wallet.encrypt_command(stdin_args, profile, path)) == (
                "This wallet key file has a second name. Remove the copy you do not need, then encrypt.")
        for argv, problem in (([], "--password-stdin needs --encrypt with new."), (["--password-stdin=s3cret!"],
                              "--password-stdin takes no value: the password is read from standard input.")):
            errors = io.StringIO()
            argv = ["--local", "new", "--key", os.path.join(folder, "new.pem"), "--password-stdin"] + argv
            with patch.object(wallet.sys, "stderr", errors):
                try:
                    wallet.main(argv)
                except SystemExit:
                    pass
                else:
                    raise AssertionError("accepted --password-stdin misuse")
            assert problem in errors.getvalue() and "s3cret" not in errors.getvalue()
            assert not os.path.lexists(os.path.join(folder, "new.pem"))
    executable = os.environ.get("BASALT_SELFTEST_CLIENT")
    if executable:
        if not os.access(executable, os.X_OK):
            raise AssertionError(f"BASALT_SELFTEST_CLIENT names no executable: {executable}")
        import subprocess
        import tempfile
        with tempfile.TemporaryDirectory() as home:
            addresses = []
            for name, data in (("plain.pem", plain), ("sealed.pem", fresh)):
                path = os.path.join(home, name)
                with open(os.open(path, os.O_WRONLY | os.O_CREAT, 0o600), "wb") as file:
                    file.write(data)
                addresses.append(subprocess.run([executable, "--local", "address", "--key", path], env={**os.environ, "HOME": home},
                                                capture_output=True, check=True).stdout)
            assert addresses[0] == addresses[1]
            sealed_path = os.path.join(home, "sealed.pem")
            subprocess.run([executable, "--local", "decrypt", "--key", sealed_path, "--password-stdin"], input=b"pw\n",
                           env={**os.environ, "HOME": home}, capture_output=True, check=True)
            assert wallet.read_key(sealed_path) == plain
            subprocess.run([executable, "--local", "encrypt", "--key", sealed_path, "--password-stdin"],
                           input=b"kQ7#vX2m!R\n", env={**os.environ, "HOME": home}, capture_output=True, check=True)
            assert wallet.decrypt_key(wallet.read_key(sealed_path), b"kQ7#vX2m!R") == plain
    else:
        print("BASALT_SELFTEST_CLIENT is not set: skipped the check against the basalt executable")
    print("Basalt client self-test passed")
