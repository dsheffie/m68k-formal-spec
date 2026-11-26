# Checks the SMT lift of Boyer & Yu's MC68020 spec against the spec itself.
N ?= 500
SEED ?= 1

check:
	python3 lift/lift.py check $(N) $(SEED)
	python3 lift/z3check.py 40 $(SEED)

.PHONY: check
