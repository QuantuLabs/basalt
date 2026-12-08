#!/usr/bin/env bash
# The journey of an encrypted wallet key on a local validator, checked against the chain with the Solana CLI.
# Usage: journey_encrypted.sh BASALT_BINARY WORK_DIR   (WORK_DIR must not exist yet)
# Needs a validator started as docs/LOCALNET.md shows, with PQS_LOCAL_PORT, PQS_LOCAL_FEE_PAYER and
# PQS_LOCAL_GENESIS exported, and solana and solana-keygen on PATH.
set -euo pipefail

BASALT=$1
WORK=$2
: "${PQS_LOCAL_PORT:?}" "${PQS_LOCAL_FEE_PAYER:?}" "${PQS_LOCAL_GENESIS:?}"
RPC="http://127.0.0.1:$PQS_LOCAL_PORT"
[ ! -e "$WORK" ] || { echo "$WORK already exists. Give a folder that does not exist yet." >&2; exit 2; }
mkdir -p "$WORK/home" "$WORK/other" "$WORK/backup"
WORK=$(cd "$WORK" && pwd)
chmod 700 "$WORK/backup"
PASSWORD='Journey#Test9'
sol() { solana --config /dev/null --url "$RPC" --keypair "$PQS_LOCAL_FEE_PAYER" --commitment confirmed "$@"; }
lamports() { sol balance --lamports "$1" | cut -d' ' -f1; }
fail() { echo "FAILED: $*" >&2; exit 1; }
basalt() { HOME="$WORK/home" "$BASALT" --local "$@"; }
with_password() { printf '%s\n' "$1" | basalt "${@:2}" --password-stdin; }
KEY="$WORK/home/.basalt/wallets/wallet-1.pem"
encrypted() { head -n 1 "$KEY" | grep -q 'BEGIN BASALT ENCRYPTED WALLET'; }

solana-keygen new --config /dev/null --no-bip39-passphrase --silent --force --outfile "$WORK/recipient.json" >/dev/null
RECIPIENT=$(solana-keygen pubkey "$WORK/recipient.json")
sent() { [ "$(sol balance --lamports "$RECIPIENT" 2>/dev/null | cut -d' ' -f1 || echo 0)" = "$1" ] || fail "$2"; }

with_password "$PASSWORD" new --encrypt >/dev/null
encrypted || fail "new --encrypt left an unencrypted key"
echo "ok   new --encrypt"
WALLET=$(basalt address </dev/null 2>/dev/null)
sol transfer "$WALLET" 0.05 --allow-unfunded-recipient >/dev/null
basalt assets </dev/null >/dev/null
echo "ok   receive $WALLET"

with_password "$PASSWORD" send "$RECIPIENT" 0.002 --yes >/dev/null
sent 2000000 "send with the password"
echo "ok   send with the password"

BEFORE=$(lamports "$WALLET")
if with_password 'Wrong#Pass1' send "$RECIPIENT" 0.002 --yes >"$WORK/wrong.out" 2>&1; then
  fail "a wrong password sent"
fi
grep -q 'Wrong password.' "$WORK/wrong.out" || fail "wrong password message"
sent 2000000 "a wrong password moved funds"
[ "$(lamports "$WALLET")" = "$BEFORE" ] || fail "a wrong password changed the wallet"
echo "ok   wrong password refused, nothing sent"

with_password "$PASSWORD" decrypt >/dev/null
encrypted && fail "decrypt left the key encrypted"
basalt send "$RECIPIENT" 0.002 --yes </dev/null >/dev/null
sent 4000000 "send without a password"
echo "ok   decrypt, send without a password"

with_password "$PASSWORD" encrypt >/dev/null
encrypted || fail "encrypt again"
echo "ok   encrypt again"

cp -p "$KEY" "$WORK/backup/key.pem"
printf '%s\n' "$PASSWORD" | HOME="$WORK/other" "$BASALT" --local import "$WORK/backup/key.pem" --password-stdin >/dev/null
cmp -s "$WORK/backup/key.pem" "$WORK/other/.basalt/wallets/wallet-1.pem" || fail "import changed the bytes"
printf '%s\n' "$PASSWORD" | HOME="$WORK/other" "$BASALT" --local send "$RECIPIENT" 0.002 --yes --password-stdin >/dev/null
sent 6000000 "send from the imported key"
echo "ok   import the encrypted backup into an empty folder and send"
echo "journey passed"
