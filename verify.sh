#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
if command -v sha256sum >/dev/null; then
  sha256sum --check paper/SHA256SUMS
else
  shasum -a 256 --check paper/SHA256SUMS
fi
shopt -s globstar nullglob
sources=(Challenge.lean Quantum.lean Quantum/**/*.lean)
if (( ${#sources[@]} <= 2 )); then
  printf 'No proof sources found.\n' >&2
  exit 1
fi

# Scan the sources before running the axiom audit.
if grep -nE '(^|[^[:alnum:]_])(sorry|sorryAx|admit|axiom|native_decide)([^[:alnum:]_]|$)' "${sources[@]}"; then
  printf 'A proof source contains a forbidden placeholder or declaration.\n' >&2
  exit 1
else
  status=$?
  if (( status != 1 )); then exit "$status"; fi
fi
printf 'PASS. Scanned %d Lean source files.\n' "${#sources[@]}"
if [[ ${1:-} == --source-only && $# == 1 ]]; then exit 0; fi
if (( $# != 0 )); then printf 'Usage: bash verify.sh [--source-only]\n' >&2; exit 2; fi

mkdir -p logs
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lean --version | tee logs/version.txt
mapfile -t modules < <(sed -n 's/^import \(Mathlib\..*\)$/\1/p' "${sources[@]}" | sort -u)
for module in "${modules[@]}"; do
  if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/${module//.//}.olean ]]; then
    lake exe cache get "${modules[@]}"
    break
  fi
done
lake build Challenge | tee logs/build.txt
run_logged() {
  local dest=$1
  shift
  if ! "$@" > "$dest" 2>&1; then
    tail -n 100 "$dest" >&2
    exit 1
  fi
}
run_logged logs/statements.txt lake env lean verification/Statements.lean
run_logged logs/figure.txt lake env lean --run verification/FigureCSV.lean
tail -n 1 logs/figure.txt
run_logged logs/audit.txt lake env lean verification/Audit.lean
tail -n 1 logs/audit.txt
run_logged logs/replay.txt lake env lean --run verification/Replay.lean
tail -n 1 logs/replay.txt

# Detect both missing imports and stale project modules reachable only as oleans.
diff -u <(printf '%s\n' "${sources[@]}" | sed 's/\.lean$//; s|/|.|g' | sort) \
        <(sed -n 's/^replaying //p' logs/replay.txt | sort)
printf 'PASS. Replay inventory matches every project proof file.\n' | tee -a logs/replay.txt
