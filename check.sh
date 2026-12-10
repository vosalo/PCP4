#!/usr/bin/env bash
set -euo pipefail

usage() {
  cat <<'HELP'
Usage: bash check.sh [--core | PCP5_DIR]

By default, check the entire theorem using an already built copy of
Halava's published Lean companion (DOI 10.5281/zenodo.24778217).
Set PCP5_DIR to the companion directory or pass that directory as the
sole argument. Use Lean/Lake 4.35.0. In the companion checkout, run:

    lake exe cache get
    lake build Pcp5Lean.PCP5Unconditional Pcp5Lean.PCP5PaddingComputable \
      Pcp5Lean.EndToEnd

Then run this script. It does not install dependencies or use the network
on its own. --core checks through the cyclic-to-tag and tag-to-PCP proofs
without Mathlib, but does not check the Turing-machine undecidability result.

Environment: LEAN_BIN (default lean), LAKE_BIN (default lake),
             PCP5_DIR (if omitted on the command line),
             PCP5_LEAN_PATH (override Lake’s library path for manual builds),
             LEAN_JOBS (Lean worker threads, default 1),
             LEAN_TRUST_ZERO=1 (also check every transitive import during
                                the final axiom audit; slower with Mathlib).
HELP
}

case "$#" in
  0) mode=full; upstream="${PCP5_DIR:-}" ;;
  1)
    case "$1" in
      --core) mode=core; upstream='' ;;
      --help|-h) usage; exit 0 ;;
      --*) usage >&2; exit 2 ;;
      *) mode=full; upstream="$1" ;;
    esac
    ;;
  *) usage >&2; exit 2 ;;
esac

lean_bin="$(command -v "${LEAN_BIN:-lean}")" || {
  echo 'Lean not found. Install Lean 4.35.0 or set LEAN_BIN.' >&2
  exit 2
}
case "$lean_bin" in /*) ;; *) lean_bin="$PWD/$lean_bin" ;; esac
lean_version="$("$lean_bin" --version)"
case "$lean_version" in
  'Lean (version 4.35.0,'*) ;;
  *) echo 'This project requires Lean 4.35.0.' >&2; exit 2 ;;
esac
export PATH="$(dirname "$lean_bin"):$PATH"

upstream_search=''
if [[ "$mode" == full ]]; then
  if [[ -z "$upstream" || ! -d "$upstream" ]]; then
    echo 'Supply PCP5_DIR or run with --core.' >&2
    usage >&2
    exit 2
  fi
  upstream="$(cd "$upstream" && pwd -P)"
  if [[ -n "${PCP5_LEAN_PATH:-}" ]]; then
    upstream_search="$PCP5_LEAN_PATH"
  else
    if [[ ! -f "$upstream/.lake/build/lib/lean/Pcp5Lean/PCP5Unconditional.olean" ||
          ! -f "$upstream/.lake/build/lib/lean/Pcp5Lean/PCP5PaddingComputable.olean" ||
          ! -f "$upstream/.lake/build/lib/lean/Pcp5Lean/EndToEnd.olean" ]]; then
      echo 'The companion dependencies must be built before running this check.' >&2
      usage >&2
      exit 2
    fi
    lake_bin="$(command -v "${LAKE_BIN:-lake}")" || {
      echo 'Lake not found. Set LAKE_BIN to the matching Lean 4.35.0 Lake.' >&2
      exit 2
    }
    case "$lake_bin" in /*) ;; *) lake_bin="$PWD/$lake_bin" ;; esac
    upstream_search="$(cd "$upstream" && env -u LEAN_PATH "$lake_bin" env printenv LEAN_PATH)"
  fi
  if [[ -z "$upstream_search" ]]; then
    echo 'Lake did not provide the companion library search path.' >&2
    exit 2
  fi
  IFS=: read -r -a upstream_paths <<<"$upstream_search"
  for req in PCP5Unconditional PCP5PaddingComputable EndToEnd; do
    found=false
    for lib in "${upstream_paths[@]}"; do
      if [[ -f "$lib/Pcp5Lean/$req.olean" ]]; then
        found=true
        break
      fi
    done
    if [[ "$found" != true ]]; then
      printf 'The companion library path lacks Pcp5Lean.%s.\n' "$req" >&2
      exit 2
    fi
  done
fi

cd "$(dirname "$0")"
out="$(mktemp -d "$PWD/.lean-check.XXXXXX")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out${upstream_search:+:$upstream_search}"

printf '%s\n' "$lean_version"
args=(-DwarningAsError=true "-j${LEAN_JOBS:-1}")
audit_args=("${args[@]}")
if [[ ${LEAN_TRUST_ZERO:-0} == 1 ]]; then
  audit_args+=(--trust=0)
fi
check_module() {
  printf 'Building %s\n' "$1"
  "$lean_bin" "${args[@]}" -o "$out/$1.olean" "$1.lean"
}

for module in \
  PCP4Grouping PCP4Groups PCP4Startup PCP4Continuation PCP4Reduction \
  PCP4Tokens PCP4Tracks PCP4LayoutBasics PCP4Layout \
  PCP4Walk PCP4FIFO PCP4CompilerControl PCP4Sampling PCP4LayoutSamples PCP4Drain PCP4Compiler; do
  check_module "$module"
done

if [[ "$mode" == full ]]; then
  for module in \
    PCP4Alphabet PCP4BinaryComputable PCP4TokensComputable PCP4LayoutBasicsComputable \
    PCP4LayoutComputable PCP4Source PCP4Hardness PCP4SourceCorrect PCP4Undecidable; do
    check_module "$module"
  done
  "$lean_bin" "${audit_args[@]}" Checks.lean
else
  sed -e 's/^import PCP4Undecidable$/import PCP4Compiler/' \
    -e '/-- BEGIN FULL AUDIT/,/-- END FULL AUDIT/c\  let full : List Name := []' \
    Checks.lean | "$lean_bin" "${audit_args[@]}" --stdin
fi
