#!/usr/bin/env bash
# A user journey on a local validator with the basalt executable, checked against the chain with the Solana CLI.
# Usage: journey.sh BASALT_BINARY WORK_DIR
# Needs a validator started as docs/LOCALNET.md shows, with PQS_LOCAL_PORT, PQS_LOCAL_FEE_PAYER and
# PQS_LOCAL_GENESIS exported, and solana, solana-keygen, spl-token and curl on PATH.
set -euo pipefail

BASALT=$1
WORK=$2
: "${PQS_LOCAL_PORT:?}" "${PQS_LOCAL_FEE_PAYER:?}" "${PQS_LOCAL_GENESIS:?}"
RPC="http://127.0.0.1:$PQS_LOCAL_PORT"
rm -rf "$WORK"
mkdir -p "$WORK/home"
export HOME="$WORK/home"
FP=$PQS_LOCAL_FEE_PAYER
mkdir -p "$HOME/.config/solana"
ln -s "$FP" "$HOME/.config/solana/id.json"
sol() { solana --config /dev/null --url "$RPC" --keypair "$FP" --commitment confirmed "$@"; }
spl() { spl-token --url "$RPC" --fee-payer "$FP" "$@"; }
FEE=$(solana-keygen pubkey "$PQS_LOCAL_FEE_PAYER")
TOKEN_2022=TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb
ROWS=""

now() { if [ -n "${EPOCHREALTIME:-}" ]; then echo "$EPOCHREALTIME"; else date +%s; fi; }
fail() { echo "FAILED: $*" >&2; exit 1; }
lamports() { sol balance --lamports "$1" | cut -d' ' -f1; }
token_amount() { spl balance --address "$1" 2>/dev/null || echo 0; }
history() { sol transaction-history "$FEE" | grep -E '^[1-9A-HJ-NP-Za-km-z]{64,88}$' | sort || true; }
meta() { curl -s "$RPC" -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"getTransaction","params":["'"$1"'",{"encoding":"base64","commitment":"confirmed","maxSupportedTransactionVersion":1}]}'; }
field() { echo "$1" | grep -o "\"$2\":[0-9]*" | head -n 1 | cut -d: -f2; }
# logged NAME TEXT: one of the step's transactions logged TEXT.
logged() { local sig; for sig in $(cat "$WORK/$1.sigs"); do meta "$sig" | grep -q "$2" && return 0; done; return 1; }
fresh() { solana-keygen new --config /dev/null --no-bip39-passphrase --silent --force --outfile "$WORK/$1.json" >/dev/null
          solana-keygen pubkey "$WORK/$1.json"; }

# step NAME EXPECTED_EXIT COMMAND...: runs the client, then counts the fee address's new transactions,
# their compute units and fees.
step() {
  local name=$1 expected=$2 start end code=0 sigs count=0 units=0 fees=0 sig detail
  shift 2
  history > "$WORK/before.txt"
  start=$(now)
  "$@" > "$WORK/$name.out" 2>&1 || code=$?
  end=$(now)
  [ "$code" = "$expected" ] || { cat "$WORK/$name.out" >&2; fail "$name exited $code, expected $expected"; }
  history > "$WORK/after.txt"
  sigs=$(comm -13 "$WORK/before.txt" "$WORK/after.txt")
  echo "$sigs" | sed '/^$/d' > "$WORK/$name.sigs"
  for sig in $sigs; do
    detail=$(meta "$sig")
    count=$((count + 1))
    units=$((units + $(field "$detail" computeUnitsConsumed)))
    fees=$((fees + $(field "$detail" fee)))
  done
  ROWS="$ROWS$(printf '%-28s %4s %10s %8s %8s' "$name" "$count" "$units" "$fees" \
    "$(awk -v a="$start" -v b="$end" 'BEGIN { printf "%.1f", b - a }')")
"
  echo "ok $name"
}

# Guided start creates the wallet; the answer comes from stdin.
step guided-start 0 sh -c "echo y | '$BASALT' --local"
[ -f "$HOME/.basalt/key.pem" ] || fail "no wallet key"
VAULT=$("$BASALT" --local address)

sol transfer "$VAULT" 1 --allow-unfunded-recipient >/dev/null
[ "$(lamports "$VAULT")" = 1000000000 ] || fail "funding"
step address 0 "$BASALT" --local address
step assets 0 "$BASALT" --local assets

R1=$(fresh r1)
step send-sol-first 0 "$BASALT" --local send "$R1" 0.01 --yes
[ "$(lamports "$R1")" = 10000000 ] || fail "first send"
R2=$(fresh r2)
step send-sol-second 0 "$BASALT" --local send 0.01 SOL "$R2" --yes
[ "$(lamports "$R2")" = 10000000 ] || fail "second send"

# An SPL token arrives in the wallet, then part of it leaves.
MINT=$(spl create-token --mint-authority "$FEE" --decimals 6 | sed -n 's/^Address: *//p')
spl create-account "$MINT" --owner "$FP" >/dev/null
spl mint "$MINT" 100 --mint-authority "$FP" >/dev/null
spl transfer --owner "$FP" "$MINT" 100 "$VAULT" --fund-recipient --allow-unfunded-recipient \
  --allow-non-system-account-recipient >/dev/null
SOURCE=$(spl address --token "$MINT" --owner "$VAULT" --verbose | sed -n 's/^Associated token address: *//p')
[ "$(token_amount "$SOURCE")" = 100 ] || fail "token received"
R3=$(fresh r3)
step send-spl 0 "$BASALT" --local send "$R3" 100 --token "$MINT" --yes
[ "$(token_amount "$SOURCE")" = 0 ] || fail "token sent"
DEST=$(spl address --token "$MINT" --owner "$R3" --verbose | sed -n 's/^Associated token address: *//p')
[ "$(token_amount "$DEST")" = 100 ] || fail "token received by recipient"

# A Token-2022 token to a recipient without a token account.
MINT22=$(spl create-token --program-id "$TOKEN_2022" --mint-authority "$FEE" --decimals 2 | sed -n 's/^Address: *//p')
spl create-account "$MINT22" --owner "$FP" >/dev/null
spl mint "$MINT22" 50 --mint-authority "$FP" >/dev/null
spl transfer --owner "$FP" "$MINT22" 50 "$VAULT" --fund-recipient --allow-unfunded-recipient \
  --allow-non-system-account-recipient >/dev/null
R4=$(fresh r4)
step send-token-2022-new 0 "$BASALT" --local send "$R4" 20 --token "$MINT22" --yes
DEST22=$(spl address --program-id "$TOKEN_2022" --token "$MINT22" --owner "$R4" --verbose |
  sed -n 's/^Associated token address: *//p')
[ "$(token_amount "$DEST22")" = 20 ] || fail "token-2022 received"
logged send-token-2022-new 'Instruction: TransferCheckedWithFee' || fail "token-2022 send without the fee-checked transfer"

# A Token-2022 token with a 1% transfer fee: the recipient gets the amount less the fee, as the confirmation said.
MINTF=$(spl create-token --program-id "$TOKEN_2022" --mint-authority "$FEE" --decimals 2 \
  --transfer-fee-basis-points 100 --transfer-fee-maximum-fee 1000 | sed -n 's/^Address: *//p')
spl create-account "$MINTF" --owner "$FP" >/dev/null
spl mint "$MINTF" 100 --mint-authority "$FP" >/dev/null
spl transfer --owner "$FP" "$MINTF" 100 "$VAULT" --fund-recipient --allow-unfunded-recipient \
  --allow-non-system-account-recipient >/dev/null
R5=$(fresh r5)
step send-token-2022-fee 0 "$BASALT" --local send "$R5" 10 --token "$MINTF" --yes
grep -q 'The recipient gets 9.9 (990 base units)' "$WORK/send-token-2022-fee.out" || fail "fee not shown"
DESTF=$(spl address --program-id "$TOKEN_2022" --token "$MINTF" --owner "$R5" --verbose |
  sed -n 's/^Associated token address: *//p')
[ "$(token_amount "$DESTF")" = 9.9 ] || fail "token-2022 with fee: recipient did not get 9.9"
logged send-token-2022-fee 'Instruction: TransferCheckedWithFee' || fail "fee send without the fee-checked transfer"

# A plan of two payments, then both claims.
P1=$(fresh p1)
P2=$(fresh p2)
step plan 0 "$BASALT" --local plan --yes --pay "$P1:2000000" --pay "$P2:3000000"
CLAIMS=$(grep -E ' claim [1-9A-HJ-NP-Za-km-z]+ [0-9]+ --request' "$WORK/plan.out" | sed 's/.* claim //' || true)
[ "$(echo "$CLAIMS" | wc -l | tr -d ' ')" = 2 ] || fail "plan printed no claims"
FIRST=$(echo "$CLAIMS" | sed -n 1p)
SECOND=$(echo "$CLAIMS" | sed -n 2p)
step claim-1 0 "$BASALT" --local claim $FIRST --yes
step claim-2 0 "$BASALT" --local claim $SECOND --yes
[ "$(lamports "$P1")" = 2000000 ] && [ "$(lamports "$P2")" = 3000000 ] || fail "claims"

step close-token 0 "$BASALT" --local close-token "$MINT" --yes
spl account-info --address "$SOURCE" >/dev/null 2>&1 && fail "token account still open"

# Not enough SOL: refused, nothing sent.
BEFORE=$(lamports "$FEE")
step send-refused 2 "$BASALT" --local send "$R1" 1000 --yes
[ "$(lamports "$FEE")" = "$BEFORE" ] || fail "refused send paid something"

# A send stopped after its first transaction; the guided start only reports the deposit, reclaim returns it.
BEFORE=$(lamports "$FEE")
start=$(now)
"$BASALT" --local send "$R1" 0.001 --yes --priority-fee 1 > "$WORK/interrupted.out" 2>&1 &
PID=$!
while kill -0 "$PID" 2>/dev/null && ! grep -q '^2/3' "$WORK/interrupted.out"; do sleep 0.05; done
kill -9 "$PID" 2>/dev/null || true
wait "$PID" 2>/dev/null || true
grep -q '^2/3' "$WORK/interrupted.out" || fail "the send finished before it could be stopped"
# A step sent just before the stop can still land: wait until the fee address history stops changing.
history > "$WORK/settled.txt"
for _ in 1 2 3 4 5 6 7 8 9 10; do
  sleep 2
  history > "$WORK/settling.txt"
  cmp -s "$WORK/settled.txt" "$WORK/settling.txt" && break
  mv "$WORK/settling.txt" "$WORK/settled.txt"
done
HELD=$((BEFORE - $(lamports "$FEE")))
ROWS="$ROWS$(printf '%-28s %4s %10s %8s %8s' send-stopped '-' '-' '-' \
  "$(awk -v a="$start" -v b="$(now)" 'BEGIN { printf "%.1f", b - a }')")
"
echo "ok send-stopped (fee address holds $HELD lamports less)"
step guided-shows-deposit 0 sh -c "'$BASALT' --local < /dev/null"
grep -q 'Run basalt --local reclaim to return it.' "$WORK/guided-shows-deposit.out" || fail "waiting deposit not shown"
[ ! -s "$WORK/guided-shows-deposit.sigs" ] || fail "the guided start sent a transaction"
step reclaim 0 "$BASALT" --local reclaim --yes
grep -q '^Returned ' "$WORK/reclaim.out" || fail "no deposit returned"
AFTER=$(lamports "$FEE")
echo "fee address: $BEFORE before the stopped send, $AFTER after the return"

# Final balances, read at finalized commitment.
finalized() { curl -s "$RPC" -H 'content-type: application/json' -d '{"jsonrpc":"2.0","id":1,"method":"'"$1"'","params":["'"$2"'",{"commitment":"finalized"}]}'; }
# final KIND ADDRESS EXPECTED: waits up to 60 s for the finalized SOL or token balance.
final() {
  local got=""
  for _ in $(seq 1 60); do
    if [ "$1" = sol ]; then got=$(field "$(finalized getBalance "$2")" value)
    else got=$(finalized getTokenAccountBalance "$2" | grep -o '"uiAmountString":"[^"]*"' | cut -d'"' -f4); fi
    [ "$got" = "$3" ] && { FINAL="$FINAL$(printf '%-6s %-44s %s' "$1" "$2" "$got")
"; return 0; }
    sleep 1
  done
  fail "finalized $1 balance of $2 is $got, expected $3"
}
FINAL=""
final sol "$R1" 10000000
final sol "$R2" 10000000
final sol "$P1" 2000000
final sol "$P2" 3000000
final token "$DEST" 100
final token "$DEST22" 20
final token "$DESTF" 9.9
final sol "$FEE" "$AFTER"
finalized getAccountInfo "$SOURCE" | grep -q '"value":null' || fail "closed token account still open at finalized"

printf '\nbinary sha256 %s\n' "$(shasum -a 256 "$BASALT" | cut -d' ' -f1)"
printf '%-28s %4s %10s %8s %8s\n' step txs CU fees seconds
printf '%s' "$ROWS"
printf '\nfinalized balances\n%s' "$FINAL"
