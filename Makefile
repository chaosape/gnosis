LAKE ?= lake
CHECK_LEAN = $(LAKE) env lean -DautoImplicit=false -DwarningAsError=true

.PHONY: all lucifer check ascii test audit clean

all: lucifer

lucifer:
	$(LAKE) build

check: ascii all test audit

ascii:
	@LC_ALL=C find . \( -name .lake -o -name .git \) -prune -o \
		-type f \( -name '*.lean' -o -name '*.sh' -o -name '*.md' -o -name '*.toml' -o -name '*.json' -o \
		-name Makefile -o -name lean-toolchain -o -name lake-manifest.json \) \
		-exec awk '/[^[:print:][:space:]]/ { print FILENAME ":" FNR ": expected ASCII"; bad=1 } \
			END { exit bad }' {} +

test: lucifer
	$(CHECK_LEAN) lucifer/Tests/Regression.lean
	sh lucifer/Tests/CLI.sh

audit: lucifer
	$(CHECK_LEAN) lucifer/Tests/Axioms.lean

clean:
	$(LAKE) clean
