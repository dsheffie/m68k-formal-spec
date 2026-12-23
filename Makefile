# Checks the SMT lift of Boyer & Yu's MC68020 spec against the spec itself.
N ?= 500
SEED ?= 1
J ?= 8

check: build/bin/z3
	python3 lift/lift.py check $(N) $(SEED)
	PATH="$(CURDIR)/build/bin:$$PATH" python3 lift/z3check.py 40 $(SEED)

# the pinned solvers (solvers/CMakeLists.txt); z3 takes some minutes, once
build/bin/z3: solvers/CMakeLists.txt
	cmake -S solvers -B build >/dev/null
	cmake --build build --target z3 -j$(J) >/dev/null
	touch $@
build/include/bitwuzla/cpp/bitwuzla.h: solvers/CMakeLists.txt
	cmake -S solvers -B build >/dev/null
	cmake --build build --target bitwuzla >/dev/null
	touch $@

.PHONY: check
