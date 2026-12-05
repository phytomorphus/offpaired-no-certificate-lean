#!/usr/bin/env bash
# Rebuild everything and check the axioms of the 7 theorems; confirm the negative tests fail.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
fail=0

echo "== 1. lake build =="
out=$(lake build 2>&1); ec=$?
echo "$out" | grep -E "axioms|error|Build completed" 
[ $ec -eq 0 ] || { echo "FAIL: lake build exit $ec"; exit 1; }

echo "== 2. axioms of the 7 theorems =="
# Force the #print axioms lines even when the build is cached.
for n in U H Dp Dm UDp UDm D0; do
  line=$(lake env lean OffPaired/OffPairedFarkas_$n.lean 2>&1 | grep "depends on axioms")
  echo "$line"
  case "$line" in
    *"[propext, Classical.choice, Quot.sound]") ;;
    *) echo "FAIL: unexpected axioms for $n"; fail=1 ;;
  esac
done

echo "== 3. no native_decide / sorry / admit in sources =="
if grep -nE "native_decide|\bsorry\b|\badmit\b" OffPaired/*.lean; then echo "FAIL"; fail=1; else echo "none"; fi

echo "== 4. negative tests (must FAIL) =="
for f in NegTests/*.lean; do
  if lake env lean "$f" >/dev/null 2>&1; then echo "FAIL: $f unexpectedly passed"; fail=1
  else echo "ok (rejected as expected): $f"; fi
done

[ $fail -eq 0 ] && echo "ALL CHECKS PASSED" || echo "SOME CHECKS FAILED"
exit $fail
