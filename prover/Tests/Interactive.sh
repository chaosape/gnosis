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
prove replace 'r free [obj obj] [] ((eq obj v0 v1) -> ((rel obj 7 v1) -> (rel obj 7 v0)))' 'intro equal
intro known
rewrite equal
exact known' reasoning
prove back 'r free [obj obj] [(eq obj v0 v1) (rel obj 5 v0)] (rel obj 5 v1)' 'rewriteBack h0
exact h1' reasoning
prove selected 'r free [obj obj] [(eq obj v0 v1) (eq obj v1 v0)] (eq obj v0 v0)' 'rewrite h0 (eq obj v0 v1)
exact h1' reasoning
prove under 'r free [obj obj] [(eq obj v0 v1)] (all obj (nabla (eq (obj -> obj) (lam v3) (lam v4))))' 'rewrite h0
intro
intro
reflexivity' reasoning
prove function 'r free [(obj -> obj) (obj -> obj)] [(eq (obj -> obj) v0 v1)] (all obj (eq obj (app obj v1 v0) (app obj v2 v0)))' 'rewrite h0
intro
reflexivity' reasoning
prove beta 'r free [obj] [] (eq obj (app obj (lam v0) v0) v0)' 'beta' reasoning
prove eta 'r free [(obj -> obj)] [] (eq (obj -> obj) (lam (app obj v1 v0)) v0)' 'eta' reasoning
# A local binder at the same index and type is not the free variable.
echo 'r free [obj obj] [(eq obj v0 v1)] (all obj (eq obj v0 v0))' >"$work/shadow.spec"
echo 'rewrite h0' >"$work/bad"
expect_failure "$itp" "$work/shadow.spec" "$work/bad"
grep -q 'did not change' "$work/log"
for step in 'rewrite h0 (eq obj v0 v0)' 'rewrite h0 (rel name 5 v0)' 'rewrite h1'; do
    echo "$step" >"$work/bad"
    expect_failure "$itp" "$work/back.spec" "$work/bad"
    grep -Eq 'reconstruct|ill-typed rewrite|requires an equality' "$work/log"
done
expect_failure "$bin/logic-check" --reasoning "$work/back.claim" "$work/replace.cert"
echo 'PASS replayed R replacement, scoped matching, explicit occurrence choice, beta and eta'
prove slRewrite 'sl free [(var 0) (var 0)] [(p v1) (= v0 v1) q] ((p v0) ** q)' 'rewrite 1 ((p v0) ** q)
split [0]
id
id' quantified
prove slBack 'sl free [(var 0) (var 0) (pred [0])] [(= v0 v1) (all 0 (P0 v1))] (all 0 (P0 v2))' 'rewriteBack 0 (all 0 (P0 v1))
id' quantified
prove slConvert 'sl free [(var 0)] [] (= (app (lam 0 v0) v0) v0)' 'convert' quantified
prove slUnit 'sl free [(var 0)] [one] (= v0 v0)' 'convert
cases 0
one' quantified
echo 'sl free [(var 0)] [p] (= v0 v0)' >"$work/linearConvert.spec"
printf 'convert\none\n' >"$work/bad"
expect_failure "$itp" "$work/linearConvert.spec" "$work/bad"
grep -q 'checker rejected' "$work/log"
echo 'sl free [(var 0) (var 0)] [] (= v0 v1)' >"$work/linearConvert.spec"
echo convert >"$work/bad"
expect_failure "$itp" "$work/linearConvert.spec" "$work/bad"
grep -q 'not beta/eta convertible' "$work/log"
printf 'rewrite 0 ((p v0) ** q)\n' >"$work/bad"
expect_failure "$itp" "$work/slRewrite.spec" "$work/bad"
grep -q 'requires an equality occurrence' "$work/log"
printf 'rewrite 1 (p v0)\n' >"$work/bad"
expect_failure "$itp" "$work/slRewrite.spec" "$work/bad"
grep -q 'does not reconstruct' "$work/log"
echo 'PASS SL equality instance replay, exact exchange and resource-preserving conversion'
prove bothCases 'r free [] [] ((p and q) -> (q and p))' 'intro case0
cases case0
split
exact case2
exact case1' reasoning
prove hidden 'r free [obj] [(ex obj ((rel obj 1 v0) and (rel obj 2 v1)))] (rel obj 2 v0)' 'cases h0
cases case0
exact case2' reasoning
prove underName 'r free [obj] [(nabla (rel obj 2 v1))] (rel obj 2 v0)' 'cases h0
exact case0' reasoning
prove stronger 'r free [obj] [(all obj (rel obj 7 v0))] (rel obj 7 v0)' 'generalize obj v0
exact h0' reasoning
prove generalizeUnder 'r free [(obj -> obj) obj] [] (all obj (eq obj (app obj v1 v2) (app obj v1 v2)))' 'generalize obj (app obj v0 v1)
intro
intro
reflexivity' reasoning
echo 'r free [obj] [(ex obj (rel obj 1 v0))] (rel obj 1 v0)' >"$work/escape.spec"
printf 'cases h0\nexact case0\n' >"$work/bad"
expect_failure "$itp" "$work/escape.spec" "$work/bad"
grep -q 'hypothesis differs' "$work/log"
echo 'r free [obj] [(rel obj 7 v0)] (rel obj 7 v0)' >"$work/specific.spec"
printf 'generalize obj v0\nintro\nexact h0\n' >"$work/bad"
expect_failure "$itp" "$work/specific.spec" "$work/bad"
grep -q 'hypothesis differs' "$work/log"
echo 'generalize obj v0' >"$work/bad"
expect_failure "$itp" "$work/shadow.spec" "$work/bad"
grep -q 'absent from the goal' "$work/log"
echo 'PASS R inversion, eigenvariable scope and replay of generalized goals'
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
