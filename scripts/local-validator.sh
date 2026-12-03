#!/usr/bin/env bash
set -euo pipefail

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$repo"
export NO_DNA=1

payer=${PQS_LOCAL_FEE_PAYER:?Set PQS_LOCAL_FEE_PAYER to a saved expendable local keypair JSON}
[[ $payer = /* ]] || payer="$repo/$payer"
port=${PQS_LOCAL_PORT:-8899}
ledger=${BASALT_LOCAL_LEDGER:-.work/local-ledger}
[[ -f "$payer" ]] || { printf 'Expected a local keypair file at %s\n' "$payer" >&2; exit 1; }
[[ $port =~ ^[1-9][0-9]{0,4}$ ]] && (( port <= 65471 )) ||
  { printf 'PQS_LOCAL_PORT must be between 1 and 65471\n' >&2; exit 1; }
version=$(solana-test-validator --version)
[[ $version == 'solana-test-validator 4.2.1 '* ]] ||
  { printf 'Expected Agave 4.2.1, found %s\n' "$version" >&2; exit 1; }

wallet=${BASALT_LOCAL_ELF:-target/wallet/basalt.so}
[[ -f "$wallet" ]] || { printf 'Missing Basalt ELF at %s\n' "$wallet" >&2; exit 1; }
programs=(--bpf-program 7VDNjuhymdWkPh1isgKCw36ESFCKf6uieAyzbVJWiyxs "$wallet")
if [[ -n ${BASALT_MPL_CORE_ELF:-} ]]; then
  [[ -f $BASALT_MPL_CORE_ELF ]] || { printf 'Missing Core ELF at %s\n' "$BASALT_MPL_CORE_ELF" >&2; exit 1; }
  programs+=(--bpf-program CoREENxT6tW1HoK8ypY1SxRMZTcVPm7R94rH4PZNhX7d "$BASALT_MPL_CORE_ELF")
fi
if [[ -n ${BASALT_MPL_TOKEN_METADATA_ELF:-} ]]; then
  [[ -f $BASALT_MPL_TOKEN_METADATA_ELF ]] ||
    { printf 'Missing Token Metadata ELF at %s\n' "$BASALT_MPL_TOKEN_METADATA_ELF" >&2; exit 1; }
  programs+=(--bpf-program metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s "$BASALT_MPL_TOKEN_METADATA_ELF")
fi
if [[ -n ${BASALT_LOCAL_PREFUND:-} ]]; then
  [[ -f $BASALT_LOCAL_PREFUND && ! -e $ledger ]] ||
    { printf 'A prefunded account requires a fixture file and a new ledger\n' >&2; exit 1; }
  programs+=(--account - "$BASALT_LOCAL_PREFUND")
fi
mint=$(solana-keygen pubkey --config /dev/null -- "$payer")
mkdir -p "$(dirname -- "$ledger")"

exec solana-test-validator --config /dev/null --bind-address 127.0.0.1 \
  --url "http://127.0.0.1:$port" --rpc-port "$port" --faucet-port "$((port + 2))" \
  --gossip-port "$((port + 3))" --dynamic-port-range "$((port + 4))-$((port + 64))" \
  --ledger "$ledger" --mint "$mint" --quiet "${programs[@]}" "$@"
