LAKE ?= lake
CLANG ?= $(shell command -v clang || printf '%s/bin/clang' "$$(lean --print-prefix)")
CHECK_LEAN = $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true
RUNTIME_FLAGS = -std=c11 -Wall -Wextra -Werror -Iruntime $(CFLAGS)

.PHONY: all logic tools check ascii test audit clean

all: logic tools linux-runtime

# Lake schedules parallel work within a build. Two Lake processes
# writing the same module can lose its .olean during a parallel check.
ifneq ($(filter all test check check-all audit logic,$(or $(MAKECMDGOALS),all)),)
compiler-tools: | logic
endif

.PHONY: compiler-tools
compiler-tools:
	$(LAKE) build gnosis-compile gnosis-workflow

tools: compiler-tools
	$(LAKE) build GnosisLibraries GnosisRuntime GnosisLanguage GnosisVerifier GnosisCompiler Prover \
		gnosis-run gnosis-verify gnosis-prove gnosis-replay gnosis-file-check

# Linux applications provide gnosis_main in their compiled object. Archive
# extraction keeps this entry point out of programs with their own main.
.PHONY: linux-runtime linux-tools test-streams
linux-tools: linux-runtime compiler-tools

linux-runtime: build/libgnosis-linux.a

# Recheck the four source files with the current verifier before linking.
BUFFER_CLIENT := examples/buffers/buffers
.PHONY: buffers
buffers: linux-tools $(addprefix $(BUFFER_CLIENT).,impl spec bind proof)
	.lake/build/bin/gnosis-workflow --build $(filter $(BUFFER_CLIENT).%,$^) build/buffers.ll
	CLANG="$(CLANG)" sh compiler/linux-entry.sh build/buffers.ll build/buffers.o
	$(CC) $(LDFLAGS) build/buffers.o build/libgnosis-linux.a $(LDLIBS) -o build/buffers

# Unary heap functions have their own launcher and a closed service table.
HEAP_CLIENTS := views emit
.PHONY: $(HEAP_CLIENTS) test-heap
$(foreach client,$(HEAP_CLIENTS),$(eval $(client): $(addprefix examples/$(client)/$(client).,impl spec bind proof)))
$(HEAP_CLIENTS): linux-tools build/heap.o build/heap-main.o
	CLANG="$(CLANG)" .lake/build/bin/gnosis-workflow --memory $(filter examples/%,$^) --emit build/$@.ll
	.lake/build/bin/gnosis-workflow --memory $(filter examples/%,$^) --check build/$@.ll
	CLANG="$(CLANG)" sh compiler/linux-entry.sh --heap build/$@.ll build/$@.o
	$(CC) $(LDFLAGS) build/$@.o build/heap-main.o build/heap.o build/libgnosis-linux.a $(LDLIBS) -o build/$@

build/heap.o build/heap-main.o: runtime/heap.h
build/heap-test: runtime/testing/heap.c build/heap.o
	$(CC) $(CPPFLAGS) $(RUNTIME_FLAGS) -UNDEBUG $^ $(LDFLAGS) -o $@

test-heap: $(HEAP_CLIENTS) build/heap-test
	$(CHECK_LEAN) --run verifier/Tests/HeapIR.lean
	CLANG="$(CLANG)" LAKE="$(LAKE)" CC="$(CC)" sh tests/integration/heap.sh
	$(LINK_CHECK) --heap build/views build $(CC) $(LDFLAGS)
	$(LINK_CHECK) --heap build/emit build $(CC) $(LDFLAGS)

# Small independent clients share the same four-role proof workflow.
PROTOCOL_CLIENTS := retry refusals tallies frames relay drain copy
.PHONY: $(PROTOCOL_CLIENTS)
$(foreach client,$(PROTOCOL_CLIENTS),$(eval $(client): $(addprefix examples/$(client)/$(client).,impl spec bind proof)))
$(PROTOCOL_CLIENTS): linux-tools
	.lake/build/bin/gnosis-workflow --build $(filter examples/%,$^) build/$@.ll
	CLANG="$(CLANG)" sh compiler/linux-entry.sh build/$@.ll build/$@.o
	$(CC) $(LDFLAGS) build/$@.o build/libgnosis-linux.a $(LDLIBS) -o build/$@

PAIR_CLIENT := examples/pairs/pairs
PAIR_FILES := $(addprefix $(PAIR_CLIENT).,impl spec bind proof)
PAIR_CLI := $(addprefix libraries/cli/Cli.,impl spec bind proof)
.PHONY: pairs
pairs: linux-tools $(PAIR_FILES) $(PAIR_CLI)
	.lake/build/bin/gnosis-workflow --build $(PAIR_FILES) build/pairs.ll --cli $(PAIR_CLI)
	CLANG="$(CLANG)" sh compiler/linux-entry.sh build/pairs.ll build/pairs.o
	$(CC) $(LDFLAGS) build/pairs.o build/libgnosis-linux.a $(LDLIBS) -o build/pairs

build/stream-faults.o: runtime/testing/stream_faults.c
	mkdir -p build
	$(CC) $(CPPFLAGS) $(RUNTIME_FLAGS) -c $< -o $@

build/read-faults.o: runtime/testing/read_faults.c
	mkdir -p build
	$(CC) $(CPPFLAGS) $(RUNTIME_FLAGS) -c $< -o $@

build/close-faults.o: runtime/testing/close_faults.c
	mkdir -p build
	$(CC) $(CPPFLAGS) $(RUNTIME_FLAGS) -c $< -o $@

build/interrupts: runtime/testing/interrupts.c build/libgnosis-linux.a
	$(CC) $(CPPFLAGS) $(RUNTIME_FLAGS) -UNDEBUG $^ $(LDFLAGS) -Wl,--wrap=read,--wrap=write -o $@

build/stream-bounds: runtime/testing/stream_bounds.c build/libgnosis-linux.a
	$(CC) $(CPPFLAGS) $(RUNTIME_FLAGS) -UNDEBUG $^ $(LDFLAGS) -o $@

build/argument-view: runtime/testing/argument_view.c build/libgnosis-linux.a
	$(CC) $(CPPFLAGS) $(RUNTIME_FLAGS) -UNDEBUG $^ $(LDFLAGS) -o $@

test-streams: build/interrupts build/argument-view build/stream-bounds build/stream-faults.o build/read-faults.o build/close-faults.o
	./build/interrupts
	./build/stream-bounds
	./build/argument-view
	./build/argument-view "" - "$$(printf '\377x')" </dev/null

build/libgnosis-linux.a: build/entry.o build/streams.o build/services.o
	$(AR) rcs $@ $^

build/entry.o: runtime/platforms/posix/argument_view.h
build/streams.o: runtime/platforms/posix/window.h runtime/platforms/posix/registry.h runtime/platforms/posix/transfer.h

build/%.o: runtime/platforms/posix/%.c runtime/streams.h runtime/gnosis.h
	mkdir -p build
	$(CC) $(CPPFLAGS) $(RUNTIME_FLAGS) -c $< -o $@

logic:
	$(LAKE) build

check: ascii all test audit

.PHONY: check-all check-pinned
LINK_CHECK = CLANG="$(CLANG)" LDLIBS="$(LDLIBS)" sh compiler/check-link.sh
check-all: check
	$(MAKE) test-utility-blocks
	$(MAKE) -C "$(UTILITIES)" GNOSIS="$(CURDIR)" check
	sh tests/integration/utility-replay.sh "$(UTILITIES)"
	$(LINK_CHECK) "$(UTILITIES)/build/wc" build $(CC) $(LDFLAGS)
	$(LINK_CHECK) "$(UTILITIES)/build/cat" build $(CC) $(LDFLAGS)

# Use the exact client tree in a disposable directory, leaving the
# utilities working tree (including uncommitted changes) untouched.
check-pinned: ci/UTILITIES_REVISION
	@set -eu; tmp=$$(mktemp -d); trap 'rm -rf -- "$$tmp"' EXIT; \
	  git -C "$(UTILITIES)" archive --format=tar "$$(cat $<)" > "$$tmp/client.tar"; \
	  mkdir "$$tmp/client"; tar -xf "$$tmp/client.tar" -C "$$tmp/client"; \
	  $(MAKE) check-all UTILITIES="$$tmp/client"

ascii:
	@LC_ALL=C find . \( -name .lake -o -name .git \) -prune -o \
		-type f \( -name '*.lean' -o -name '*.sh' -o -name '*.md' -o -name '*.yml' -o -name '*.toml' -o -name '*.json' -o \
		-name '*.ll' -o -name '*.c' -o -name '*.h' -o \
		-name '*.impl' -o -name '*.spec' -o -name '*.bind' -o -name '*.proof' -o \
		-name Makefile -o -name lean-toolchain -o -name lake-manifest.json \) \
		-exec awk '/[^[:print:][:space:]]/ { print FILENAME ":" FNR ": expected ASCII"; bad=1 } \
			END { exit bad }' {} +

# This separate client checkout is optional for toolkit development.
UTILITIES ?= ../gnosis-linux-utilities
.PHONY: test-utility-blocks
test-utility-blocks:
	$(LAKE) build Compiler.Frames Compiler.NamedExecution Compiler.IRAgreement Language.Cli Verifier.StatementCoverage gnosis-workflow
	$(CHECK_LEAN) --run tests/integration/StreamBlocks.lean "$(UTILITIES)"
	sh tests/integration/copy-selector.sh "$(UTILITIES)"
	LAKE="$(LAKE)" sh tests/integration/utility-mutants.sh "$(UTILITIES)"

test: all test-streams test-heap buffers pairs $(PROTOCOL_CLIENTS)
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
	$(CHECK_LEAN) verifier/Tests/Schedules.lean
	$(CHECK_LEAN) verifier/Tests/Window.lean
	$(CHECK_LEAN) verifier/Tests/Arguments.lean
	$(CHECK_LEAN) verifier/Tests/Streams.lean
	$(CHECK_LEAN) verifier/Tests/Imports.lean
	$(CHECK_LEAN) verifier/Tests/Cli.lean
	$(CHECK_LEAN) logic/Tests/Regression.lean
	sh logic/Tests/CLI.sh
	sh prover/Tests/Interactive.sh
	sh tests/integration/release.sh
	sh tests/integration/file-proof.sh
	sh tests/integration/loop-proof.sh
	$(LINK_CHECK) build/copy build $(CC) $(LDFLAGS)
	CLANG="$(CLANG)" sh tests/integration/link.sh
	sh tests/integration/explicit-input.sh
	sh tests/integration/review.sh
	sh tests/integration/imported-writer.sh
	sh tests/integration/pairs.sh
	CC="$(CC)" sh tests/integration/retry.sh
	CC="$(CC)" sh tests/integration/refusals.sh
	CC="$(CC)" sh tests/integration/tallies.sh
	CC="$(CC)" sh tests/integration/frames.sh
	CC="$(CC)" sh tests/integration/relay.sh
	CC="$(CC)" sh tests/integration/drain.sh
	CC="$(CC)" sh tests/integration/copy.sh
	sh tests/integration/byte-scan.sh
	sh tests/integration/buffers.sh
	sh tests/integration/reasoning.sh
	sh tests/integration/cli.sh

audit: logic tools
	mkdir -p build
	$(CHECK_LEAN) logic/Tests/Axioms.lean
	$(CHECK_LEAN) libraries/Tests/Axioms.lean
	$(CHECK_LEAN) language/Tests/Axioms.lean
	$(CHECK_LEAN) --run runtime/PrintArguments.lean > build/argument_view.h
	cmp build/argument_view.h runtime/platforms/posix/argument_view.h
	$(CHECK_LEAN) --run runtime/PrintWindow.lean > build/window.h
	cmp build/window.h runtime/platforms/posix/window.h
	$(CHECK_LEAN) --run runtime/PrintRegistry.lean > build/registry.h
	cmp build/registry.h runtime/platforms/posix/registry.h
	$(CHECK_LEAN) --run runtime/PrintTransfer.lean > build/transfer.h
	cmp build/transfer.h runtime/platforms/posix/transfer.h
	$(CHECK_LEAN) --run runtime/PrintHeap.lean > build/heap.h
	cmp build/heap.h runtime/heap.h
	$(CHECK_LEAN) --run runtime/PrintStreams.lean > build/streams.h
	cmp build/streams.h runtime/streams.h
	$(CHECK_LEAN) verifier/Tests/Axioms.lean

clean:
	$(LAKE) clean
	$(RM) build/heap.h build/heap.o build/heap-main.o build/heap-test \
		$(foreach client,$(HEAP_CLIENTS),build/$(client).ll build/$(client).o build/$(client))
	$(RM) build/interrupts build/transfer.h build/registry.h build/streams.h build/argument_view.h build/window.h build/entry.o build/streams.o build/services.o build/libgnosis-linux.a \
		build/stream-faults.o build/read-faults.o build/close-faults.o build/stream-bounds build/argument-view \
		build/buffers.ll build/buffers.o build/buffers \
		$(foreach client,$(PROTOCOL_CLIENTS),build/$(client).ll build/$(client).o build/$(client)) \
		build/pairs.ll build/pairs.o build/pairs
