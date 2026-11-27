# prove_pla: the 68k PLA flows against the lifted MC68020 spec (README.md).
# UISA: a uisa checkout with build/ generated (make gen; python3 tools/gen_model.py;
# python3 tools/gen_smt.py); M68K: the m68k checkout (the front end's
# lowering, fe68k_scope.hh, for -L: its uisa.h must be uisa's); Z3, BZLA: the z3 and Bitwuzla prefixes.
UISA ?= ../../uisa
M68K ?= ../../m68k
Z3 ?= /opt/homebrew
BZLA ?= /opt/homebrew
J ?= 8

prove_pla: prove_pla.cc $(UISA)/build/uisa_smt.inc $(UISA)/build/uisa_flows.inc $(UISA)/model/uisa_machine.cc $(M68K)/fe68k_scope.hh
	cmp -s $(M68K)/uisa.h $(UISA)/build/uisa.h || { echo "$(M68K)/uisa.h differs from $(UISA)/build/uisa.h"; exit 1; }
	c++ -std=c++17 -O1 -w -I$(M68K) -I$(UISA)/build -I$(UISA)/model -I$(Z3)/include -I$(BZLA)/include prove_pla.cc $(UISA)/model/uisa_machine.cc \
		-L$(Z3)/lib -L$(BZLA)/lib -lz3 -lbitwuzla -o $@

fastpath: prove_pla
	python3 run_pla.py fastpath.json results/fastpath.jsonl -j $(J)

.PHONY: fastpath
