#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$repo"
export NO_DNA=1

payer=${PQS_LOCAL_FEE_PAYER:?Set PQS_LOCAL_FEE_PAYER to a saved expendable local keypair JSON}
[[ $payer = /* ]] || payer="$repo/$payer"
port=${PQS_LOCAL_PORT:-8899}
ledger=.work/local-ledger
[[ -f "$payer" ]] || { printf 'Expected a local keypair file at %s\n' "$payer" >&2; exit 1; }
[[ $port =~ ^[1-9][0-9]{0,4}$ ]] && (( port <= 65471 )) ||
  { printf 'PQS_LOCAL_PORT must be between 1 and 65471\n' >&2; exit 1; }
version=$(solana-test-validator --version)
[[ $version == 'solana-test-validator 4.2.1 '* ]] ||
  { printf 'Expected Agave 4.2.1, found %s\n' "$version" >&2; exit 1; }

wallet=target/wallet/basalt.so
verifier=pqs/target/deploy/pqs_svm.so
stager=target/stager/pqs_bench_transport.so
for artifact in "$wallet" "$verifier" "$stager"; do
  [[ -f "$artifact" ]] || { printf 'Missing %s. Run bash scripts/build.sh.\n' "$artifact" >&2; exit 1; }
done
mint=$(solana-keygen pubkey --config /dev/null -- "$payer")
mkdir -p .work

exec solana-test-validator --config /dev/null --bind-address 127.0.0.1 \
  --url "http://127.0.0.1:$port" --rpc-port "$port" --faucet-port "$((port + 2))" \
  --gossip-port "$((port + 3))" --dynamic-port-range "$((port + 4))-$((port + 64))" \
  --ledger "$ledger" --mint "$mint" --log \
  --bpf-program 7VDNjuhymdWkPh1isgKCw36ESFCKf6uieAyzbVJWiyxs "$wallet" \
  --bpf-program 6QWeT6FpJrm8AF1btu6WH2k2Xhq6t5vbheKVfQavmeoZ "$verifier" \
  --bpf-program 6YMEjhBqVTMaSRWcmVkLrnHZ22FWEDJEpTeonAg8GKSy "$stager"
