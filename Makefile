LAKE ?= lake
CHECK_LEAN = $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true
CLANG ?= $(shell command -v clang || printf '%s/bin/clang' "$$(lean --print-prefix)")
RANDOM_SUM_FLAGS = -std=c11 -Wall -Wextra -Werror -Iruntime $(CFLAGS)
RANDOM_SUM_INPUTS = examples/random-sum/main.c runtime/gnosis.h build/random-sum.o
GENERATED_RANDOM_SUM_LL = build/random-sum-generated.ll
GENERATED_RANDOM_SUM_INPUTS = examples/random-sum/main.c runtime/gnosis.h build/random-sum-generated.o

.PHONY: all logic check ascii test audit clean random-sum test-random-sum \
	random-sum-generated test-random-sum-generated test-random-sum-interpreter \
	test-random-sum-workflow

all: logic random-sum random-sum-generated

logic:
	$(LAKE) build

random-sum: build/random-sum

build/random-sum.o: examples/random-sum/random-sum.ll
	mkdir -p build
	$(CLANG) -c $< -o $@

build/random-sum: $(RANDOM_SUM_INPUTS) runtime/platforms/posix/services.c
	$(CC) $(RANDOM_SUM_FLAGS) $(filter %.c %.o,$^) $(LDFLAGS) -o $@

build/random-sum-test: $(RANDOM_SUM_INPUTS) runtime/testing/scripted.c
	$(CC) $(RANDOM_SUM_FLAGS) $(filter %.c %.o,$^) $(LDFLAGS) -o $@

$(GENERATED_RANDOM_SUM_LL): $(shell find language compiler -name '*.lean') \
	examples/random-sum/randomSum.impl
	$(LAKE) build gnosis-compile
	mkdir -p build
	$(LAKE) exe gnosis-compile examples/random-sum/randomSum.impl $@

build/random-sum-generated.o: $(GENERATED_RANDOM_SUM_LL)
	$(CLANG) -c $< -o $@

build/random-sum-generated: $(GENERATED_RANDOM_SUM_INPUTS) runtime/platforms/posix/services.c
	$(CC) $(RANDOM_SUM_FLAGS) $(filter %.c %.o,$^) $(LDFLAGS) -o $@

build/random-sum-generated-test: $(GENERATED_RANDOM_SUM_INPUTS) runtime/testing/scripted.c
	$(CC) $(RANDOM_SUM_FLAGS) $(filter %.c %.o,$^) $(LDFLAGS) -o $@

test-random-sum: build/random-sum build/random-sum-test
	sh tests/integration/random-sum.sh

random-sum-generated: build/random-sum-generated

test-random-sum-generated: build/random-sum-generated build/random-sum-generated-test
	RANDOM_SUM_BIN=build/random-sum-generated \
	RANDOM_SUM_TEST_BIN=build/random-sum-generated-test \
	sh tests/integration/random-sum.sh

test-random-sum-interpreter: logic
	$(LAKE) build gnosis-run gnosis-verify
	sh tests/integration/random-sum-interpreter.sh

test-random-sum-workflow: logic
	$(LAKE) build gnosis-workflow
	sh tests/integration/random-sum-workflow.sh

check: ascii all test audit

ascii:
	@LC_ALL=C find . \( -name .lake -o -name .git \) -prune -o \
		-type f \( -name '*.lean' -o -name '*.sh' -o -name '*.md' -o -name '*.toml' -o -name '*.json' -o \
		-name '*.ll' -o -name '*.c' -o -name '*.h' -o \
		-name Makefile -o -name lean-toolchain -o -name lake-manifest.json \) \
		-exec awk '/[^[:print:][:space:]]/ { print FILENAME ":" FNR ": expected ASCII"; bad=1 } \
			END { exit bad }' {} +

test: logic test-random-sum test-random-sum-generated test-random-sum-interpreter \
	test-random-sum-workflow
	$(LAKE) build GnosisLibraries GnosisLanguage
	$(CHECK_LEAN) libraries/Tests/Regression.lean
	$(CHECK_LEAN) language/Tests/Operational.lean
	$(CHECK_LEAN) language/Tests/Derivability.lean
	$(CHECK_LEAN) logic/Tests/Regression.lean
	sh logic/Tests/CLI.sh

audit: logic
	$(CHECK_LEAN) logic/Tests/Axioms.lean
	$(LAKE) build GnosisLibraries GnosisLanguage
	$(CHECK_LEAN) libraries/Tests/Axioms.lean
	$(CHECK_LEAN) language/Tests/Axioms.lean
	lake build GnosisVerifier
	$(CHECK_LEAN) verifier/Tests/Axioms.lean

clean:
	$(LAKE) clean
	$(RM) build/random-sum build/random-sum-test build/random-sum.o \
		build/random-sum-generated.ll build/random-sum-generated.o \
		build/random-sum-generated build/random-sum-generated-test
