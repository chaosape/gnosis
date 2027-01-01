#!/bin/sh
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
wf=.lake/build/bin/gnosis-workflow
checker=.lake/build/bin/logic-check
flow=libraries/reasoning/Flow
client=examples/initial/initial

reject() {
    msg=$1
    shift
    if "$@" >"$work/log" 2>&1; then
        echo "unexpected acceptance: $*" >&2
        exit 1
    fi
    grep -Fq "$msg" "$work/log" || { cat "$work/log" >&2; exit 1; }
}

"$wf" --reason "$flow.spec" "$flow.proof"
for theorem in sequence consequence fork handle continue preserve unreachable; do
    "$wf" --r-claim "$flow.spec" "$theorem" >"$work/goal"
    "$wf" --r-proof "$flow.spec" "$flow.proof" "$theorem" >"$work/proof"
    "$checker" --reasoning "$work/goal" "$work/proof" | grep -qx accepted
done
"$wf" --r-claim "$flow.spec" preserve >"$work/goal"
reject rejected "$checker" --reasoning "$work/goal" "$work/proof"
echo "PASS separate R claim and proof export, replay and mismatched theorem"

cat >"$work/job.spec" <<'THEORY'
namespace Job
def outcome[P,E] = (P or E)
theorem finish[P,Q,E] : (P -> Q) -> outcome[P,E] -> outcome[Q,E]
theorem cached[P,Q,E] : ((P and Q) -> P) -> outcome[(P and Q),E] -> outcome[P,E]
THEORY
cat >"$work/job.proof" <<'PROOF'
namespace Job
show finish by Flow.continue[P,E,Q]
show cached by finish[(P and Q),P,E]
PROOF
job() {
    "$wf" --reason "$work/job.spec" "$1" --lemmas "$flow.spec" "$flow.proof"
}
job "$work/job.proof"
reject "unknown premise 'Flow.continue'" "$wf" --reason "$work/job.spec" "$work/job.proof"
sed 's/Flow.continue\[P,E,Q\]/Flow.continue[P,Q]/' "$work/job.proof" >"$work/bad"
reject "expects 3 arguments" job "$work/bad"
sed 's/Flow.continue/finish/' "$work/job.proof" >"$work/bad"
reject "unknown premise 'finish'" job "$work/bad"
sed 's/Flow.continue/cached/' "$work/job.proof" >"$work/bad"
reject "unknown premise 'cached'" job "$work/bad"
sed 's/Flow.continue\[P,E,Q\]/Flow.continue[Q,P,E]/' "$work/job.proof" >"$work/bad"
reject "R rejected lemma" job "$work/bad"
sed 's/= (P or E)/= outcome[P,E]/' "$work/job.spec" >"$work/bad"
reject "unknown proposition 'outcome'" "$wf" --reason "$work/bad" "$work/job.proof"
sed 's/intro value value/intro value absurd value/' "$flow.proof" >"$work/bad"
reject "R rejected lemma" "$wf" --reason "$work/job.spec" "$work/job.proof" --lemmas "$flow.spec" "$work/bad"
reject "duplicate theory namespace" "$wf" --reason "$work/job.spec" "$work/job.proof" \
  --lemmas "$flow.spec" "$flow.proof" --lemmas "$flow.spec" "$flow.proof"
echo "PASS cross-module composition, bad specialization, cycles, missing and unused invalid proofs"

"$wf" --interface "$client.spec" "$client.bind" >"$work/review"
build() {
    "$wf" --build "$work/c.impl" "$work/c.spec" "$work/c.bind" "$work/c.proof" "$work/out.ll" "$@"
}
reset_files() {
    for ext in impl spec bind proof; do cp "$client.$ext" "$work/c.$ext"; done
}
reset_files
build --against "$work/review"
cp "$work/out.ll" "$work/accepted.ll"
clang=${CLANG:-$(command -v clang || printf '%s/bin/clang' "$(lean --print-prefix)")}
"$clang" -Wno-override-module -c "$work/out.ll" -o "$work/initial.o"
"${CC:-cc}" "$work/initial.o" build/libgnosis-linux.a -o "$work/initial"
"$work/initial" ignored Apple >"$work/result"
printf A >"$work/expected"
cmp "$work/result" "$work/expected"
if "$work/initial" >"$work/result"; then exit 1; else test "$?" = 1; fi
test ! -s "$work/result"

mutant() {
    reset_files
    sed "$2" "$client.$1" >"$work/c.$1"
    if cmp -s "$client.$1" "$work/c.$1"; then echo "invalid mutation: $2" >&2; exit 1; fi
    reject "$3" build
    cmp "$work/out.ll" "$work/accepted.ll"
}
mutant spec 's/\[\[prefix "A"\], \[any,prefix "A"\]\]/[]/' 'empty execution domain'
mutant spec 's/prefix "A"/prefix "B"/' "fact 'accepted'"
mutant impl 's/argByte count 0/argByte count 1/' 'unspecified byte 1'
mutant spec 's/prefix "A"/any/g' 'unspecified byte 0'
mutant impl 's/argByte count/argByte 1/' "fact 'missing'"
mutant impl 's/then 2 else 0/then 0 else 0/' "fact 'refused'"
mutant bind '/bind empty/d' 'bind every execution claim'
mutant proof 's/accepted, refused/accepted/' "unknown premise 'refused'"
mutant proof 's/pair accepted refused/pair accepted accepted/' "R rejected claim 'output'"
mutant proof 's/show empty/show output/' 'expected proofs'
mutant spec 's/(accepted and refused)/accepted -> accepted/; s/empty : missing/empty : missing -> missing/' 'positive execution claim'
mutant spec 's/returns 2/returns 1/' "fact 'refused'"
reset_files
sed -i 's/returns 2/returns 1/' "$work/c.spec"
sed -i 's/then 2 else 0/then 1 else 0/' "$work/c.impl"
reject 'reviewed specification' build --against "$work/review"
cmp "$work/out.ll" "$work/accepted.ll"
echo 'PASS independent ML client, native output, nonempty execution claims and pinned review'
