# Out-of-tree build. Set WF, RUNTIME and CLANG to installed tools.
.DEFAULT_GOAL := all
.DELETE_ON_ERROR:
WF ?= ../../../.lake/build/bin/gnosis-workflow
RUNTIME ?= ../../../build/libgnosis-linux.a
CLANG ?= $(shell command -v clang || printf '%s/bin/clang' "$$(lean --print-prefix)")
OUT ?= ../../../build/stream-client
LIB ?= ../../../libraries/streams
WRITER := $(LIB)/Writer
IFACE := $(LIB)/Writer.spec $(LIB)/Writer.bind
CALLER := Copy.impl Copy.spec Copy.bind Copy.proof
PROVIDER := $(WRITER).impl $(IFACE) $(WRITER).proof
OBJECTS := $(OUT)/client.o $(OUT)/writer.o

.PHONY: all check
all: $(OUT)/copy

$(OUT):
	mkdir -p $@

$(OUT)/client.ll: Copy.impl $(IFACE) $(WF) | $(OUT)
	$(WF) --emit-caller $< $(IFACE) $@

$(OUT)/writer.ll: $(WRITER).impl $(IFACE) $(WF) | $(OUT)
	$(WF) --emit-writer $< $(IFACE) $@

$(OUT)/%.o: $(OUT)/%.ll
	$(CLANG) -c $< -o $@

$(OUT)/copy: $(OBJECTS) $(RUNTIME)
	$(CC) $(LDFLAGS) $^ $(LDLIBS) -o $@

# Recheck source and evidence every time, including both IR files.
check: $(OUT)/client.ll $(OUT)/writer.ll $(CALLER) $(PROVIDER)
	$(WF) --check-link $(CALLER) $(OUT)/client.ll $(OUT)/writer.ll --writer $(PROVIDER) $(REVIEW)
