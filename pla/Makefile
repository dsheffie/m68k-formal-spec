# prove_pla: the 68k PLA flows against the lifted MC68020 spec (README.md).
# UISA: a uisa checkout with build/ generated (make gen; python3 tools/gen_model.py;
# python3 tools/gen_smt.py); Z3, BZLA: the z3 and Bitwuzla prefixes.
UISA ?= ../../uisa
Z3 ?= /opt/homebrew
BZLA ?= /opt/homebrew
J ?= 8

prove_pla: prove_pla.cc $(UISA)/build/uisa_smt.inc $(UISA)/build/uisa_flows.inc $(UISA)/model/uisa_machine.cc
	c++ -std=c++17 -O1 -w -I$(UISA)/build -I$(UISA)/model -I$(Z3)/include -I$(BZLA)/include prove_pla.cc $(UISA)/model/uisa_machine.cc \
		-L$(Z3)/lib -L$(BZLA)/lib -lz3 -lbitwuzla -o $@

fastpath: prove_pla
	python3 run_pla.py fastpath.json results/fastpath.jsonl -j $(J)

.PHONY: fastpath
