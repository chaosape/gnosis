LAKE ?= lake
CHECK_LEAN = $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true

.PHONY: all logic check ascii test audit clean

all: logic

logic:
	$(LAKE) build

check: ascii all test audit

ascii:
	@LC_ALL=C find . \( -name .lake -o -name .git \) -prune -o \
		-type f \( -name '*.lean' -o -name '*.sh' -o -name '*.md' -o -name '*.toml' -o -name '*.json' -o \
		-name Makefile -o -name lean-toolchain -o -name lake-manifest.json \) \
		-exec awk '/[^[:print:][:space:]]/ { print FILENAME ":" FNR ": expected ASCII"; bad=1 } \
			END { exit bad }' {} +

test: logic
	$(CHECK_LEAN) logic/Tests/Regression.lean
	sh logic/Tests/CLI.sh

audit: logic
	$(CHECK_LEAN) logic/Tests/Axioms.lean

clean:
	$(LAKE) clean
