# The solvers at pinned versions, built from their releases, whatever is
# installed: z3, the library (pla/prove_pla) and the program (lift/z3check.py),
# and Bitwuzla, the library (pla/prove_pla).  Installed under the build
# directory (include, lib, bin).  ExternalProject, not FetchContent: inside
# another project z3 does not build its program, and Bitwuzla's build is meson.
# z3's version is the one uisa's compiler/CMakeLists.txt builds for ucc: change
# both together.
cmake_minimum_required(VERSION 3.16)
project(m68k_formal_solvers NONE)
if(POLICY CMP0135)
  cmake_policy(SET CMP0135 NEW)  # a fetched file's time is its download's
endif()
include(ExternalProject)

set(Z3_VERSION 4.13.3)
ExternalProject_Add(z3
  PREFIX ${CMAKE_BINARY_DIR}/z3
  URL https://github.com/Z3Prover/z3/archive/refs/tags/z3-${Z3_VERSION}.tar.gz
  URL_HASH SHA256=f59c9cf600ea57fb64ffeffbffd0f2d2b896854f339e846f48f069d23bc14ba0
  CMAKE_ARGS -DCMAKE_BUILD_TYPE=Release -DCMAKE_INSTALL_PREFIX=${CMAKE_BINARY_DIR} -DCMAKE_INSTALL_LIBDIR=lib
             -DZ3_BUILD_LIBZ3_SHARED=OFF -DZ3_BUILD_TEST_EXECUTABLES=OFF)

# (its SAT solver and symfpu: the versions it pins, not installed ones; GMP and
# MPFR are the system's)
set(BITWUZLA_VERSION 0.9.1)
ExternalProject_Add(bitwuzla
  PREFIX ${CMAKE_BINARY_DIR}/bitwuzla
  URL https://github.com/bitwuzla/bitwuzla/archive/refs/tags/${BITWUZLA_VERSION}.tar.gz
  URL_HASH SHA256=42707f38900a20bb18108e426ba667560d1fd2ccce0d4f75aa60439b546488b4
  CONFIGURE_COMMAND meson setup <BINARY_DIR> <SOURCE_DIR> --prefix ${CMAKE_BINARY_DIR} --libdir lib
                    --buildtype release -Ddefault_library=shared -Dtesting=disabled -Dunit_testing=disabled
                    --force-fallback-for=cadical,symfpu
  BUILD_COMMAND meson compile -C <BINARY_DIR>
  INSTALL_COMMAND meson install -C <BINARY_DIR>)
