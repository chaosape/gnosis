#!/bin/sh
set -eu
bin=.lake/build/bin
itp=$bin/gnosis-prove
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
expect_failure() {
  if "$@" >"$work/log" 2>&1; then echo "unexpected success $*" >&2; exit 1; fi
}
prove() {
  printf '%s\n' "$2" >"$work/$1.spec"
  printf '%s\n' "$3" >"$work/$1.proof"
  "$itp" --claim "$work/$1.spec" "$work/$1.claim"
  "$itp" "$work/$1.spec" "$work/$1.proof" "$work/$1.cert"
  "$bin/logic-check" "--$4" "$work/$1.claim" "$work/$1.cert"
}
prove linear 'sl free [] [p q p] (q ** (p ** p))' 'split [1]
id
split [0]
id
id' quantified
prove curried 'sl free [] [] ((p ** q) -o (q ** p))' 'intro
cases 0
split [1]
id
id' quantified
prove shared 'sl free [] [p] (p & p)' 'split
id
id' quantified
prove generic 'r free [] [] (all obj (nabla (ex obj (eq obj v0 v2))))' 'intro
intro
witness v1
reflexivity' reasoning
prove higher 'r free [] [] (all (name -> obj) (all name (eq obj (app name v1 v0) (app name v1 v0))))' 'intro
intro
reflexivity' reasoning
prove named 'r free [] [] ((p -> q) -> (p -> q))' 'intro rule
intro premise
apply rule
exact premise' reasoning
mutual='induction [name name] [(call name 1 v0) (call name 0 v0)] [(eq name v0 v0) (eq name v0 v0)]'
prove mutual "r free [] [] ($mutual)" "$mutual
split
intro
intro ih
exact ih
split
intro
intro ih
exact ih
intro z
exact z" reasoning
head -n 5 "$work/mutual.proof" > "$work/incomplete"
expect_failure "$itp" "$work/mutual.spec" "$work/incomplete"
grep -q 'unfinished proof' "$work/log"
printf 'split [1 1]\n' >"$work/bad"
expect_failure "$itp" "$work/linear.spec" "$work/bad"
grep -q 'distinct' "$work/log"
expect_failure "$bin/logic-check" --reasoning "$work/named.claim" "$work/mutual.cert"
expect_failure "$bin/logic-check" --quantified "$work/shared.claim" "$work/linear.cert"
printf 'intro rule\nintro premise\nundo\nsave %s/partial\nexport %s/hole\n' "$work" "$work" > "$work/start"
expect_failure "$itp" "$work/named.spec" < "$work/start"
test ! -e "$work/hole"
printf 'load %s/partial\nintro premise\napply rule\nexact premise\nexport %s/final\n' "$work" "$work" |
  "$itp" --open r "$work/named.claim" > "$work/view"
grep -q 'rule = ' "$work/view"
"$bin/logic-check" --reasoning "$work/named.claim" "$work/final"
cmp "$work/final" "$work/named.cert"
echo 'PASS typed R and quantified SL sessions, occurrence splits, induction, undo and standalone replay'
prove term 'sl free [] [(all 0 (p v0))] (all 0 (ex 0 (p v0)))' 'intro
instantiate 0 v0
witness v0
id' quantified
prove pred 'sl free [] [(allP [0] (all 0 (P0 v0)))] (allP [0] (all 0 (exP [0] (P0 v0))))' 'intro
intro
instantiate 0 (P0 v0)
instantiate 0 v0
witness (P0 v0)
id' quantified
prove abstract 'sl free [] [(exP [0] (ex 0 (P0 v0)))] top' 'cases 0
cases 0
top' quantified
prove block 'sl free [(name 0)] [(nabla 0 (p v0)) (nabla 0 (q v0))] (nabla 0 ((q v0) ** (p v0)))' 'open [1 0]
split [0]
id
id' quantified
prove opened 'sl free [(name 0)] [(nabla 0 one)] one' 'openLeft [0]
id' quantified
prove use 'sl free [] [q (p -o r) p] (r ** q)' 'apply 1 [2]
id
split [0]
id
id' quantified
prove cut 'sl full [] [p q] (q ** p)' 'cut q [1]
id
split [0]
id
id' quantified
printf 'cut q [1]\n' >"$work/bad"
expect_failure "$itp" "$work/linear.spec" "$work/bad"
grep -q 'full mode' "$work/log"
printf 'open [0 0]\n' >"$work/bad"
expect_failure "$itp" "$work/block.spec" "$work/bad"
grep -q 'distinct' "$work/log"
echo 'PASS quantified SL binders, predicate replacement, shared names, implication and cut'
prove sharing 'sl free [] [!p !q] ((!q ** !p) ** (!p ** !q))' 'split [] [1 0]
split [0]
id
id
split [0]
id
id' quantified
printf 'split [] [0]\n' >"$work/bad"
expect_failure "$itp" "$work/linear.spec" "$work/bad"
grep -q 'cannot be shared' "$work/log"
printf 'use previous\n' >"$work/import.proof"
"$itp" --lemma previous "$work/block.cert" "$work/block.spec" "$work/import.proof" "$work/reused.cert"
cmp "$work/block.cert" "$work/reused.cert"
expect_failure "$itp" --lemma previous "$work/term.cert" "$work/block.spec" "$work/import.proof"
grep -q 'evidence fails' "$work/log"
echo 'PASS explicit reusable occurrences and independently checked certificate import'
