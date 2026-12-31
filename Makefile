LAKE ?= lake
CHECK_LEAN = $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true
RUNTIME_FLAGS = -std=c11 -Wall -Wextra -Werror -Iruntime $(CFLAGS)

.PHONY: all logic tools check ascii test audit clean

all: logic tools linux-runtime

tools:
	$(LAKE) build GnosisLibraries GnosisLanguage GnosisVerifier GnosisCompiler Prover \
		gnosis-compile gnosis-workflow gnosis-run gnosis-verify

# Linux applications provide gnosis_main in their compiled object. Archive
# extraction keeps this entry point out of programs with their own main.
.PHONY: linux-runtime linux-tools test-streams
linux-tools: linux-runtime
	$(LAKE) build gnosis-compile gnosis-workflow

linux-runtime: build/libgnosis-linux.a

build/stream-faults.o: runtime/testing/stream_faults.c
	mkdir -p build
	$(CC) $(CPPFLAGS) $(RUNTIME_FLAGS) -c $< -o $@

build/read-faults.o: runtime/testing/read_faults.c
	mkdir -p build
	$(CC) $(CPPFLAGS) $(RUNTIME_FLAGS) -c $< -o $@

build/stream-bounds: runtime/testing/stream_bounds.c build/libgnosis-linux.a
	$(CC) $(CPPFLAGS) $(RUNTIME_FLAGS) -UNDEBUG $^ $(LDFLAGS) -o $@

test-streams: build/stream-bounds build/stream-faults.o build/read-faults.o
	./build/stream-bounds

build/libgnosis-linux.a: build/entry.o build/streams.o build/services.o
	$(AR) rcs $@ $^

build/%.o: runtime/platforms/posix/%.c runtime/streams.h runtime/gnosis.h
	mkdir -p build
	$(CC) $(CPPFLAGS) $(RUNTIME_FLAGS) -c $< -o $@

logic:
	$(LAKE) build

check: ascii all test audit

ascii:
	@LC_ALL=C find . \( -name .lake -o -name .git \) -prune -o \
		-type f \( -name '*.lean' -o -name '*.sh' -o -name '*.md' -o -name '*.toml' -o -name '*.json' -o \
		-name '*.ll' -o -name '*.c' -o -name '*.h' -o \
		-name '*.impl' -o -name '*.spec' -o -name '*.bind' -o -name '*.proof' -o \
		-name Makefile -o -name lean-toolchain -o -name lake-manifest.json \) \
		-exec awk '/[^[:print:][:space:]]/ { print FILENAME ":" FNR ": expected ASCII"; bad=1 } \
			END { exit bad }' {} +

# This separate client checkout is optional for toolkit development.
UTILITIES ?= ../gnosis-linux-utilities
.PHONY: test-utility-blocks
test-utility-blocks:
	$(LAKE) build Compiler.Frames Language.Cli Verifier.StatementCoverage gnosis-workflow
	$(CHECK_LEAN) --run tests/integration/StreamBlocks.lean "$(UTILITIES)"
	sh tests/integration/copy-selector.sh "$(UTILITIES)"
	LAKE="$(LAKE)" sh tests/integration/utility-mutants.sh "$(UTILITIES)"

test: all test-streams
	$(CHECK_LEAN) libraries/Tests/Regression.lean
	$(CHECK_LEAN) libraries/Tests/Memory.lean
	$(CHECK_LEAN) language/Tests/Memory.lean
	$(CHECK_LEAN) language/Tests/Operational.lean
	$(CHECK_LEAN) language/Tests/ProgramLogic.lean
	$(CHECK_LEAN) language/Tests/ProgramMachine.lean
	$(CHECK_LEAN) language/Tests/Derivability.lean
	$(CHECK_LEAN) compiler/Tests/Blocks.lean
	$(CHECK_LEAN) verifier/Tests/Expressions.lean
	$(CHECK_LEAN) verifier/Tests/Statements.lean
	$(CHECK_LEAN) verifier/Tests/Safety.lean
	$(CHECK_LEAN) verifier/Tests/Transfers.lean
	$(CHECK_LEAN) verifier/Tests/Arguments.lean
	$(CHECK_LEAN) verifier/Tests/Streams.lean
	$(CHECK_LEAN) verifier/Tests/Imports.lean
	$(CHECK_LEAN) verifier/Tests/Cli.lean
	$(CHECK_LEAN) logic/Tests/Regression.lean
	sh logic/Tests/CLI.sh
	sh tests/integration/explicit-input.sh
	sh tests/integration/imported-writer.sh
	sh tests/integration/byte-scan.sh
	sh tests/integration/cli.sh

audit: logic tools
	$(CHECK_LEAN) logic/Tests/Axioms.lean
	$(CHECK_LEAN) libraries/Tests/Axioms.lean
	$(CHECK_LEAN) language/Tests/Axioms.lean
	$(CHECK_LEAN) verifier/Tests/Axioms.lean

clean:
	$(LAKE) clean
	$(RM) build/entry.o build/streams.o build/services.o build/libgnosis-linux.a \
		build/stream-faults.o build/read-faults.o build/stream-bounds
