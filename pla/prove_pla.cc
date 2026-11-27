// prove_pla: one 68k instruction's PLA flow (the uisa flow table the PLA ROM
// is generated from: gen_pla68k.py checks every PLA opword's template
// expansion against it), executed symbolically with uisa's own op semantics
// (build/uisa_smt.inc, tools/gen_smt.py from spec/uisa.yaml `sem`), against
// Yu's MC68020 spec lifted to SMT (liftsmt.py). z3 proves, for every value
// of d0-d7, a0-a7, the CCR and memory (the extension words are the given
// ones), that the flow leaves the registers, the CCR, the pc and memory as
// the spec does.
//
//   prove_pla [-v] LIFT.smt2 HEX [HEX ...]
//
// prints one line:  PROVED | CEX <what> | NOTCMP <why> | UNHANDLED <why>
// (exit 0 / 1 / 2 / 3).  Memory is compared outside the code overlay (the
// instruction's own bytes: both sides read them from the overlay first).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

#include <set>
#include <bitwuzla/cpp/bitwuzla.h>
#include <bitwuzla/cpp/parser.h>
#include "uisa_symsem.h"
#include "uisa_machine.h"

using namespace uisa;
using namespace uisa_model;
using usym::Sym;

static z3::context &ZC() { return usym::ctx(); }
static const uint32_t CODE = 0x00F01000;
static bool verbose = false;

// Bitwuzla on one query: the z3 solver's assertions as SMT-LIB text, parsed
// in-process. z3 builds every term; Bitwuzla decides (it is much faster on the
// bit-level multiplies and divides). Bitwuzla gives sat / unsat only: a model
// for a counterexample comes from z3.
static z3::check_result bzla_check(const std::string &assertions_smt2, unsigned ms) {
  bitwuzla::TermManager tm;
  bitwuzla::Options o;
  o.set(bitwuzla::Option::TIME_LIMIT_PER, (uint64_t)ms);
  std::ostringstream sink;
  bitwuzla::parser::Parser p(tm, o, "smt2", &sink);
  std::istringstream in("(set-logic QF_AUFBV)\n" + assertions_smt2);
  p.parse("<string>", in, true);  // parse only: the check below is ours
  bitwuzla::Result r = p.bitwuzla()->check_sat();
  return r == bitwuzla::Result::UNSAT ? z3::unsat : r == bitwuzla::Result::SAT ? z3::sat : z3::unknown;
}

[[noreturn]] static void finish(int code, const std::string &what) {
  static const char *const tag[5] = {"PROVED", "CEX", "NOTCMP", "UNHANDLED", "TIMEOUT"};
  printf("%s%s%s\n", tag[code], what.empty() ? "" : " ", what.c_str());
  exit(code);
}

// the instruction's words, for the model's immediates and flow selection
struct WordMem : Mem {
  std::map<uint32_t, uint8_t> b;
  bool ifetch(uint32_t addr, int n, uint32_t &v) override {
    v = 0;
    for (int i = 0; i < n; i++) {
      auto it = b.find(addr + i);
      v = (v << 8) | (it == b.end() ? 0 : it->second);   // past the words: 0, as the lift's overlay is not
    }
    return true;
  }
  bool load(int, uint32_t, int, uint32_t &v) override { v = 0; return false; }
  void store(int, uint32_t, int, uint32_t) override {}
  uint32_t probe(int, uint32_t, bool) override { return 0; }
};

struct Exec : SymSem {
  Sym R[64];
  z3::expr mem = ZC().constant("mem", ZC().array_sort(ZC().bv_sort(32), ZC().bv_sort(8)));
  std::map<uint32_t, uint8_t> code;   // the overlay: loads read it first
  Sym gnpc;                           // the next pc (fall-through unless a guest branch sets it)
  z3::expr trap = ZC().bool_val(false);
  std::string unhandled;
  std::map<int, Sym> csr;

  Sym CSR_READ(const Sym &i) override {
    z3::expr e = usym::conv(i, usym::U32).e.simplify();
    if (!e.is_numeral()) { unhandled = "symbolic CSR number"; return Sym(0u); }
    int k = (int)e.get_numeral_uint64() & 0xff;
    auto it = csr.find(k);
    if (it == csr.end()) {
      char nm[16];
      snprintf(nm, sizeof nm, "csr%02x", k);
      it = csr.emplace(k, Sym::var(nm, usym::U32)).first;
    }
    return it->second;
  }
  void CSR_WRITE(const Sym &, const Sym &) override { unhandled = "CSR write"; }
  Sym GREG_READ(const Sym &) override { unhandled = "rdg"; return Sym(0u); }
  void GREG_WRITE(const Sym &, const Sym &) override { unhandled = "wrg"; }
  void CSTACK_PUSH(const Sym &) override { unhandled = "return stack push"; }
  Sym CSTACK_POP() override { unhandled = "return stack pop"; return Sym(0u); }
  void GNPC_SET(const Sym &v) override { gnpc = usym::conv(v, usym::U32); }   // guarded assignment
  void GSTORE(int, const Sym &addr, int n, const Sym &v) override { store(usym::conv(addr, usym::U32).e, n, v); }

  z3::expr byte(const z3::expr &a) {
    z3::expr t = z3::select(mem, a);
    for (auto &kv : code) t = z3::ite(a == ZC().bv_val(kv.first, 32), ZC().bv_val(kv.second, 8), t);
    return t;
  }
  Sym load(const z3::expr &addr, int n) {
    z3::expr v = byte(addr);
    for (int i = 1; i < n; i++) v = z3::concat(v, byte(addr + ZC().bv_val(i, 32)));
    if (n < 4) v = z3::zext(v, 32 - 8 * n);
    return Sym(v, usym::U32);
  }
  void store(const z3::expr &addr, int n, const Sym &v) {
    z3::expr w = usym::conv(v, usym::U32).e;
    for (int i = 0; i < n; i++) {
      int hi = 8 * (n - i) - 1;
      mem = z3::store(mem, addr + ZC().bv_val(i, 32), w.extract(hi, hi - 7));
    }
  }
};

// the model's full-format EA (Machine::full_ea), over symbolic registers and memory
static Sym index_reg(Exec &S, uint32_t w) {
  Sym x = S.R[G_D + ((w & 0x8000) ? 8 : 0) + ((w >> 12) & 7)];
  if (!(w & 0x800)) x = usym::conv(usym::SX(x, Sym(16u)), usym::U32);
  return usym::conv(x << ((w >> 9) & 3), usym::U32);
}

// ---- multiply and divide abstraction
// A bvmul of two operands that are each a sign (or zero) extension of a k-bit
// value (k = 16, 32), in a result at least 2k bits wide, is the exact k x k
// product extended (neither a constant: those z3 proves bit-level, and the
// lift narrows them): it is replaced by an uninterpreted mulk{s,u} of the two
// k-bit values, made commutative by ordering its arguments. Each operand's
// extension is a lemma z3 proves first (no multiply in it). Both sides go
// through the same pass, so z3 proves everything around the multiplier
// without bit-blasting it. Division likewise: a 32-bit dividend by a 16- or
// 32-bit divisor becomes div32_k{s,u} / rem32_k{s,u}. A counterexample found under the abstraction is
// checked against the original terms before it is reported.
static std::set<std::string> abstracted;

static bool valid(const z3::expr &f) {
  z3::solver ls(ZC());
  z3::params p(ZC());
  p.set("timeout", 10000u);
  ls.set(p);
  ls.add(!f);
  return ls.check() == z3::unsat;
}

static bool is_ext(const z3::expr &a, unsigned k, bool sgn) {
  unsigned w = a.get_sort().bv_size();
  if (w < k) return false;
  if (w == k) return true;
  z3::expr lo = a.extract(k - 1, 0);
  return valid(a == (sgn ? z3::sext(lo, w - k) : z3::zext(lo, w - k)));
}

static z3::expr ext_to(const z3::expr &p, unsigned w, bool sgn) {
  unsigned pw = p.get_sort().bv_size();
  return w == pw ? p : (sgn ? z3::sext(p, w - pw) : z3::zext(p, w - pw));
}

static z3::expr abs_op(const z3::expr &e, const z3::expr_vector &args) {
  Z3_decl_kind dk = e.decl().decl_kind();
  switch (dk) {
  case Z3_OP_BMUL: case Z3_OP_BUDIV: case Z3_OP_BSDIV: case Z3_OP_BUREM: case Z3_OP_BSREM:
  case Z3_OP_BUDIV_I: case Z3_OP_BSDIV_I: case Z3_OP_BUREM_I: case Z3_OP_BSREM_I: break;
  default: return e;
  }
  if (args.size() != 2 || args[0].simplify().is_numeral() || args[1].simplify().is_numeral()) return e;
  // the lift writes a shift as a multiply by 2^n (a bvshl of 1): that is a
  // shift on the other side, so it stays bit-level
  auto pow2 = [](z3::expr a) {
    while (a.is_app() && (a.decl().decl_kind() == Z3_OP_ZERO_EXT || a.decl().decl_kind() == Z3_OP_EXTRACT)) a = a.arg(0);
    return a.is_app() && a.decl().decl_kind() == Z3_OP_BSHL;
  };
  if (pow2(args[0]) || pow2(args[1])) return e;
  unsigned w = e.get_sort().bv_size();
  if (dk == Z3_OP_BMUL) {
    // k x k -> 2k, commutative
    for (unsigned k : {16u, 32u}) {
      if (w < 2 * k) continue;
      for (bool sgn : {false, true}) {
        if (!is_ext(args[0], k, sgn) || !is_ext(args[1], k, sgn)) continue;
        std::string nm = std::string("mul") + std::to_string(k) + (sgn ? "s" : "u");
        z3::func_decl f = ZC().function(nm.c_str(), ZC().bv_sort(k), ZC().bv_sort(k), ZC().bv_sort(2 * k));
        z3::expr x = args[0].extract(k - 1, 0), y = args[1].extract(k - 1, 0);
        abstracted.insert(nm);
        return ext_to(z3::ite(z3::ule(x, y), f(x, y), f(y, x)), w, sgn);
      }
    }
    return e;
  }
  bool quot = dk == Z3_OP_BUDIV || dk == Z3_OP_BSDIV || dk == Z3_OP_BUDIV_I || dk == Z3_OP_BSDIV_I;
  bool rem = dk == Z3_OP_BUREM || dk == Z3_OP_BSREM || dk == Z3_OP_BUREM_I || dk == Z3_OP_BSREM_I;
  if (!quot && !rem) return e;
  bool sgn = dk == Z3_OP_BSDIV || dk == Z3_OP_BSREM || dk == Z3_OP_BSDIV_I || dk == Z3_OP_BSREM_I;
  // a k1-bit dividend by a k2-bit divisor: the quotient needs k1 bits
  // (k1+1 signed, for -2^(k1-1) / -1), the remainder k2. A zero divisor
  // keeps SMT-LIB's own answer, written out.
  const unsigned k1 = 32;
  for (unsigned k2 : {16u, 32u}) {
    unsigned qw = quot ? k1 + (sgn ? 1 : 0) : k2;
    if (w < qw || !is_ext(args[0], k1, sgn) || !is_ext(args[1], k2, sgn)) continue;
    std::string nm = std::string(quot ? "div" : "rem") + std::to_string(k1) + "_" + std::to_string(k2) + (sgn ? "s" : "u");
    z3::func_decl f = ZC().function(nm.c_str(), ZC().bv_sort(k1), ZC().bv_sort(k2), ZC().bv_sort(qw));
    z3::expr x = args[0].extract(k1 - 1, 0), y = args[1].extract(k2 - 1, 0);
    z3::expr zero = ZC().bv_val(0, w);
    z3::expr dz = rem ? args[0]
                      : (sgn ? z3::ite(z3::slt(args[0], zero), ZC().bv_val(1, w), ZC().bv_val(-1, w))
                             : ZC().bv_val(-1, w));
    abstracted.insert(nm);
    return z3::ite(y == ZC().bv_val(0, k2), dz, ext_to(f(x, y), w, sgn));
  }
  return e;
}

// memo: id -> (the original, kept alive so its id is not reused; the result)
typedef std::map<unsigned, std::pair<z3::expr, z3::expr>> AbsMemo;

static z3::expr abs_mul(const z3::expr &e, AbsMemo &memo) {
  if (!e.is_app()) return e;
  unsigned id = e.id();
  auto it = memo.find(id);
  if (it != memo.end()) return it->second.second;
  z3::expr_vector args(ZC());
  bool changed = false;
  for (unsigned i = 0; i < e.num_args(); i++) {
    z3::expr a = abs_mul(e.arg(i), memo);
    changed = changed || !z3::eq(a, e.arg(i));
    args.push_back(a);
  }
  z3::expr r = changed ? e.decl()(args) : e;
  r = abs_op(r, args);
  memo.emplace(id, std::make_pair(e, r));
  return r;
}

int main(int argc, char **argv) {
  int ai = 1;
  // -p NAME=VALUE pins an input: a register (d0..a7), ccr, or m32@ADDR (the
  // big-endian long at ADDR), to read a counterexample with chosen values
  std::vector<std::pair<std::string, uint32_t>> pins;
  for (;;) {
    if (ai < argc && !strcmp(argv[ai], "-v")) { verbose = true; ai++; continue; }
    if (ai + 1 < argc && !strcmp(argv[ai], "-p")) {
      std::string a = argv[ai + 1];
      size_t eq = a.find('=');
      if (eq == std::string::npos) { fprintf(stderr, "-p NAME=VALUE\n"); return 4; }
      pins.push_back({a.substr(0, eq), (uint32_t)strtoul(a.c_str() + eq + 1, nullptr, 0)});
      ai += 2;
      continue;
    }
    break;
  }
  if (argc - ai < 2) { fprintf(stderr, "usage: prove_pla [-v] [-p NAME=VALUE]... LIFT.smt2 HEX...\n"); return 4; }
  const char *liftfile = argv[ai++];
  std::vector<uint16_t> words;
  for (; ai < argc; ai++) words.push_back((uint16_t)strtoul(argv[ai], nullptr, 16));

  // ---- the flow, as the model selects and runs it
  WordMem wm;
  for (size_t i = 0; i < words.size(); i++) {
    wm.b[CODE + 2 * i] = words[i] >> 8;
    wm.b[CODE + 2 * i + 1] = words[i] & 0xff;
  }
  Machine m;
  m.mem = &wm;
  memset(m.R, 0, sizeof m.R);
  memset(m.csr, 0, sizeof m.csr);
  m.cur_op = words[0];
  m.gpc_insn = CODE;
  m.gnpc_set = false;
  Flow f = select_flow(words[0], 0x0000, CODE, wm);   // user state
  if (f.kind != K_PLA) finish(2, std::string("flow kind ") + std::to_string(f.kind));
  for (int k = 0; k < f.len; k++)
    if (f.uops[k].op == UISA_PSEUDO_IDX) m.scan_full(f.uops[k].ioff);

  // ---- the symbolic state
  Exec S;
  S.code = wm.b;
  static const char *const rn[16] = {"d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7",
                                     "a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"};
  for (int i = 0; i < 64; i++) {
    char nm[16];
    snprintf(nm, sizeof nm, "x%d", i);
    S.R[i] = Sym::var(nm, usym::U32);
  }
  S.R[0] = Sym(0u);
  for (int i = 0; i < 16; i++) S.R[G_D + i] = Sym::var(rn[i], usym::U32);
  S.R[G_PC] = Sym(CODE);
  S.R[G_SR] = Sym(0u);                                // user state, interrupt level 0
  z3::expr ccr = ZC().bv_const("ccr", 8);
  auto bit = [&](int k) { return Sym(ccr.extract(k, k), usym::B); };
  S.X = bit(4); S.N = bit(3); S.Z = bit(2); S.V = bit(1); S.C = bit(0);
  S.U = Sym(0u);
  S.U = usym::conv(S.U, usym::B);
  S.GPC_INSN = Sym(CODE);
  S.pc = Sym(CODE);
  S.npc = Sym(CODE + 4);
  S.gnpc = Sym((uint32_t)(CODE + f.ilen + m.full_extra));

  for (int k = 0; k < f.len; k++) {
    uisa_fuop u = f.uops[k];
    if (u.rd == G_XREG) u.rd = (uint8_t)f.xreg;
    if (u.rs1 == G_XREG) u.rs1 = (uint8_t)f.xreg;
    if (u.rs2 == G_XREG) u.rs2 = (uint8_t)f.xreg;
    if (u.rd == G_XREG2) u.rd = (uint8_t)f.xreg2;
    if (u.rs1 == G_XREG2) u.rs1 = (uint8_t)f.xreg2;
    if (u.rs2 == G_XREG2) u.rs2 = (uint8_t)f.xreg2;
    if (u.op == UISA_PSEUDO_IDX) {
      int off = m.adj(u.ioff);
      if (m.is_full(u.ioff)) {
        // Machine::full_ea, symbolically
        uint32_t w = m.ext16(off);
        int p = off + 2;
        Sym bd(0u), od(0u);
        switch ((w >> 4) & 3) {
        case 2: bd = Sym((uint32_t)(int32_t)(int16_t)m.ext16(p)); p += 2; break;
        case 3: bd = Sym(m.ext32(p)); p += 4; break;
        }
        Sym base = (w & 0x80) ? Sym(0u) : S.R[u.rs1];
        Sym x = (w & 0x40) ? Sym(0u) : index_reg(S, w);
        int iis = w & 7;
        Sym ea(0u);
        if (iis == 0) ea = usym::conv(base + bd + x, usym::U32);
        else {
          switch (iis & 3) {
          case 2: od = Sym((uint32_t)(int32_t)(int16_t)m.ext16(p)); break;
          case 3: od = Sym(m.ext32(p)); break;
          }
          if (iis < 4) ea = usym::conv(S.load(usym::conv(base + bd + x, usym::U32).e, 4) + od, usym::U32);
          else ea = usym::conv(S.load(usym::conv(base + bd, usym::U32).e, 4) + x + od, usym::U32);
        }
        S.R[u.rd] = ea;
      } else {
        uint32_t w = m.ext16(off);
        if (w & 0x100) finish(3, "full-format word not scanned");
        S.R[u.rd] = usym::conv(S.R[u.rs1] + index_reg(S, w), usym::U32);
      }
      S.R[0] = Sym(0u);
      continue;
    }
    const opinfo &o = OPS[u.op];
    uint32_t imm = m.imm(u);
    if (m.fail != R_MATCH) finish(3, "immediate: " + m.why);
    Sym immv(imm);
    Sym a = S.R[u.rs1];
    Sym b = o.reads_rs2 ? S.R[u.rs2] : immv;
    if (u.op == UISA_GFAULT || u.op == UISA_GFAULTR) finish(2, "decode-time exception flow");
    if (o.is_probe || o.reads_u || o.lock_begin || o.lock_end) finish(3, std::string("op ") + o.mnem);
    if (o.unit == UNIT_FPU) finish(3, std::string("FP op ") + o.mnem);
    if (o.is_load && o.is_store) finish(3, std::string("op ") + o.mnem);
    if (o.is_load) {
      z3::expr addr = usym::conv(a + immv, usym::U32).e;
      Sym v = S.load(addr, o.mem_bytes);
      if (o.load_signed) v = usym::conv(usym::SX(v, Sym((unsigned)(8 * o.mem_bytes))), usym::U32);
      S.R[u.rd] = v;
    } else if (o.is_store) {
      if (u.op == UISA_GPUSHR) {
        Sym ra((uint32_t)(CODE + imm + m.full_extra));
        S.store(usym::conv(a - Sym(4u), usym::U32).e, 4, ra);
        S.R[u.rd] = usym::conv(a - Sym(4u), usym::U32);
      } else if (o.wb == 1) {
        S.store(usym::conv(a + immv, usym::U32).e, o.mem_bytes, S.R[u.rs2]);
        S.R[u.rd] = usym::conv(a + immv, usym::U32);
      } else if (o.wb == 2) {
        S.store(usym::conv(a, usym::U32).e, o.mem_bytes, S.R[u.rs2]);
        S.R[u.rd] = usym::conv(a + immv, usym::U32);
      } else {
        S.store(usym::conv(a + immv, usym::U32).e, o.mem_bytes, S.R[u.rd]);
      }
    } else if (o.gform != GF_NONE) {
      SymGop g;
      sym_gop_eval(o.gfn, o.gsize_bits, a, b, S.X, S.N, S.Z, S.V, S.C, g);
      if (o.writes_rd) {
        Sym r = usym::conv(g.r, usym::U32);
        uint32_t msk = o.gsize_bits >= 32 ? 0xffffffffu : ((1u << o.gsize_bits) - 1);
        if (o.gform == GF_MERGE) r = usym::conv((S.R[u.rd] & ~msk) | (r & msk), usym::U32);
        else if (o.gform == GF_ZFILL) r = usym::conv(r & msk, usym::U32);
        S.R[u.rd] = r;
      }
      S.trap = S.trap || usym::conv(g.T, usym::U32).cond();
      if (o.flags_on) {
        if (o.writes_nzvc) {
          S.N = usym::conv(g.N, usym::B); S.Z = usym::conv(g.Z, usym::B);
          S.V = usym::conv(g.V, usym::B); S.C = usym::conv(g.C, usym::B);
        }
        if (o.writes_x) S.X = usym::conv(g.X, usym::B);
      }
    } else {
      S.a = a; S.b = b; S.r = Sym(0u); S.OLD = S.R[u.rd]; S.IMM = immv;
      S.xin = S.X; S.nin = S.N; S.zin = S.Z; S.vin = S.V; S.cin = S.C; S.uin = S.U;
      if (!S.base(u.op)) finish(3, std::string("no semantics for ") + o.mnem);
      if (o.writes_rd) S.R[u.rd] = usym::conv(S.r, usym::U32);
    }
    if (!S.unhandled.empty()) finish(3, S.unhandled + " in " + o.mnem);
    S.R[0] = Sym(0u);
  }

  // ---- the lift, and the comparison
  std::ifstream in(liftfile);
  std::stringstream ss;
  ss << in.rdbuf();
  std::string txt = ss.str();
  int running = -1;
  {
    size_t p = txt.find("; running = ");
    if (p != std::string::npos) running = atoi(txt.c_str() + p + 12);
  }
  if (txt.find("; status = '") != std::string::npos && txt.find("; status = 'running") == std::string::npos &&
      txt.find("; status = 'trap-exception") == std::string::npos) {
    size_t p = txt.find("; status = '");
    finish(2, "spec halts: " + txt.substr(p + 12, txt.find('\n', p) - p - 12));
  }
  std::vector<std::string> names = {"status", "pc", "ccr", "mem"};
  for (int i = 0; i < 16; i++) names.push_back(std::string("out_") + rn[i]);
  std::string q = txt;
  for (const std::string &n : names) {
    std::string nm = n.compare(0, 4, "out_") == 0 ? n : "out_" + n;
    q += "(assert (= " + nm + " " + nm + "))\n";
  }
  z3::expr_vector as = ZC().parse_string(q.c_str());
  std::map<std::string, z3::expr> L;
  for (unsigned i = 0; i < as.size(); i++) L.emplace(names[i].compare(0, 4, "out_") == 0 ? names[i].substr(4) : names[i], as[i].arg(0));
  auto lo32 = [&](const z3::expr &e) {
    unsigned w = e.get_sort().bv_size();
    return w > 32 ? e.extract(31, 0) : (w < 32 ? z3::zext(e, 32 - w) : e);
  };

  // s: the query as decided (multiplies / divides abstracted); sr: the same
  // assertions without the abstraction, kept only to re-check a counterexample
  // the abstraction may have made up. Bitwuzla decides both unless
  // PROVE_SOLVER=z3; z3 then only builds terms and supplies models.
  z3::solver s(ZC()), sr(ZC());
  const char *tms = getenv("PROVE_TIMEOUT_MS");
  const unsigned timeout_ms = tms ? atoi(tms) : 60000;
  const bool use_bzla = !(getenv("PROVE_SOLVER") && !strcmp(getenv("PROVE_SOLVER"), "z3"));
  {
    z3::params p(ZC());
    p.set("timeout", timeout_ms);
    s.set(p);
  }
  // check s. need_model: on sat, also have z3 find the model (for -v and the
  // abstraction check); has_model says whether it did
  bool has_model = false;
  auto check = [&](bool need_model) -> z3::check_result {
    has_model = false;
    if (!use_bzla) {
      z3::check_result r = s.check();
      has_model = r == z3::sat;
      return r;
    }
    z3::check_result r = bzla_check(s.to_smt2(), timeout_ms);
    if (r == z3::sat && need_model) has_model = s.check() == z3::sat;
    return r;
  };
  // the inputs: a 68k CCR has no bits above X
  s.add(ccr.extract(7, 5) == ZC().bv_val(0, 3));
  sr.add(ccr.extract(7, 5) == ZC().bv_val(0, 3));
  z3::expr pinned = ZC().bool_val(true);
  for (auto &pn : pins) {
    if (pn.first == "ccr") pinned = pinned && ccr == ZC().bv_val(pn.second, 8);
    else if (pn.first.compare(0, 4, "m32@") == 0) {
      uint32_t ad = (uint32_t)strtoul(pn.first.c_str() + 4, nullptr, 0);
      z3::expr m0 = ZC().constant("mem", ZC().array_sort(ZC().bv_sort(32), ZC().bv_sort(8)));
      for (int k = 0; k < 4; k++)
        pinned = pinned && z3::select(m0, ZC().bv_val(ad + k, 32)) == ZC().bv_val((pn.second >> (24 - 8 * k)) & 0xff, 8);
    } else pinned = pinned && ZC().bv_const(pn.first.c_str(), 32) == ZC().bv_val(pn.second, 32);
  }
  s.add(pinned);
  sr.add(pinned);
  z3::expr ok_status = L.at("status") == ZC().bv_val(running, 16);
  // the spec's status symbols: its trap-exception (a zero divide) is a guest
  // op's trap; any other halt (divs-overflow, ...) is outside the spec: those
  // inputs are excluded, and named in the result
  int trap_id = -1;
  std::vector<std::pair<int, std::string>> syms;
  for (size_t p = txt.find("; sym "); p != std::string::npos; p = txt.find("; sym ", p + 1)) {
    int id = atoi(txt.c_str() + p + 6);
    size_t q0 = txt.find(' ', p + 6) + 1;
    std::string nm = txt.substr(q0, txt.find('\n', q0) - q0);
    syms.push_back({id, nm});
    if (nm == "trap-exception") trap_id = id;
  }
  z3::expr trap_status = trap_id < 0 ? ZC().bool_val(false) : L.at("status") == ZC().bv_val(trap_id, 16);
  std::string excluded;
  for (auto &sy : syms) {
    if (sy.first == running || sy.first == trap_id) continue;
    s.push();
    s.add(L.at("status") == ZC().bv_val(sy.first, 16));
    if (check(false) == z3::sat) excluded += (excluded.empty() ? "" : ",") + sy.second;
    s.pop();
  }
  const bool no_abs = getenv("PROVE_NO_ABSTRACT") != nullptr;
  AbsMemo amemo;
  auto AB = [&](const z3::expr &e) { return no_abs ? e : abs_mul(e, amemo); };
  s.add(AB(ok_status || trap_status));
  sr.add(ok_status || trap_status);
  {
    s.push();
    s.add(AB(S.trap != trap_status));
    z3::check_result tr = check(verbose);
    if (tr == z3::unknown) finish(4, "trap");
    if (tr == z3::sat) {
      if (verbose && has_model) {
        z3::model md = s.get_model();
        std::cerr << "trap " << md.eval(S.trap, true) << " status " << md.eval(L.at("status"), true) << " (running " << running << ")\n";
        for (int i = 0; i < 16; i++) std::cerr << "  " << rn[i] << " = " << md.eval(ZC().bv_const(rn[i], 32), true) << "\n";
      }
      finish(1, "trap vs spec halt");
    }
    s.pop();
  }
  s.add(AB(ok_status));
  sr.add(ok_status);
  {
    z3::params p(ZC());
    p.set("timeout", timeout_ms);
    sr.set(p);
  }
  std::vector<std::pair<std::string, z3::expr>> goals;
  for (int i = 0; i < 16; i++) goals.push_back({rn[i], lo32(L.at(rn[i])) != usym::conv(S.R[G_D + i], usym::U32).e});
  goals.push_back({"pc", lo32(L.at("pc")) != usym::conv(S.gnpc, usym::U32).e});
  auto fb = [&](const Sym &x) { return usym::conv(x, usym::B).e; };
  z3::expr ccr_uop = z3::concat(fb(S.X), z3::concat(fb(S.N), z3::concat(fb(S.Z), z3::concat(fb(S.V), fb(S.C)))));
  z3::expr lccr = L.at("ccr");
  goals.push_back({"ccr", (lccr.get_sort().bv_size() >= 5 ? lccr.extract(4, 0) : z3::zext(lccr, 5 - lccr.get_sort().bv_size())) != ccr_uop});
  {
    z3::expr probe = ZC().bv_const("probe_addr", 32);
    z3::expr outside = ZC().bool_val(true);
    for (auto &kv : S.code) outside = outside && probe != ZC().bv_val(kv.first, 32);
    goals.push_back({"mem", outside && z3::select(L.at("mem"), probe) != z3::select(S.mem, probe)});
  }
  std::string bad, unk;
  for (auto &g : goals) {
    s.push();
    sr.push();
    s.add(AB(g.second));
    sr.add(g.second);
    if (const char *dd = getenv("PROVE_DUMP")) {
      // one SMT-LIB file per goal, for running other solvers on the same query
      std::ofstream(std::string(dd) + "/" + g.first + ".smt2") << "(set-logic QF_AUFBV)\n" << s.to_smt2();
    }
    z3::check_result r = check(true);
    z3::solver *msol = &s;  // the solver whose model shows the counterexample
    if (r == z3::sat && !abstracted.empty()) {
      // a counterexample under the abstraction is real only if the original
      // terms agree with it. If they do not (or z3 found no model), decide the
      // goal again bit-level, without the abstraction
      z3::expr orig = g.second && ok_status && ccr.extract(7, 5) == ZC().bv_val(0, 3) && pinned;
      if (!(has_model && s.get_model().eval(orig, true).is_true())) {
        if (verbose) std::cerr << (has_model ? "spurious under abstraction: " : "no model under abstraction: ") << g.first
                               << (use_bzla ? "; deciding it bit-level\n" : "\n");
        r = use_bzla ? bzla_check(sr.to_smt2(), timeout_ms) : z3::unknown;
        if (r == z3::sat) {
          msol = &sr;
          has_model = sr.check() == z3::sat;
        }
      }
    }
    if (r == z3::sat) {
      if (!bad.empty()) bad += ",";
      bad += g.first;
      if (verbose && !has_model) std::cerr << "counterexample for " << g.first << " (z3 found no model in time)\n";
      if (verbose && has_model) {
        z3::model md = msol->get_model();
        std::cerr << "counterexample for " << g.first << ":\n";
        for (int i = 0; i < 16; i++) std::cerr << "  " << rn[i] << " = " << md.eval(ZC().bv_const(rn[i], 32), true) << "\n";
        std::cerr << "  ccr = " << md.eval(ccr, true) << "\n";
        if (g.first == "ccr") std::cerr << "  spec ccr " << md.eval(lccr, true) << " flow XNZVC " << md.eval(ccr_uop, true) << "\n";
        else if (g.first == "mem") {
          z3::expr pa = ZC().bv_const("probe_addr", 32);
          std::cerr << "  at " << md.eval(pa, true) << ": spec " << md.eval(z3::select(L.at("mem"), pa), true)
                    << " flow " << md.eval(z3::select(S.mem, pa), true) << "\n";
        } else if (g.first == "pc") std::cerr << "  spec " << md.eval(lo32(L.at("pc")), true) << " flow " << md.eval(S.gnpc.e, true) << "\n";
        else for (int i = 0; i < 16; i++) if (g.first == rn[i])
          std::cerr << "  spec " << md.eval(lo32(L.at(rn[i])), true) << " flow " << md.eval(S.R[G_D + i].e, true) << "\n";
      }
    } else if (r == z3::unknown) {
      unk += (unk.empty() ? "" : ",") + g.first;
    }
    s.pop();
    sr.pop();
  }
  std::string absn;
  for (auto &a : abstracted) absn += (absn.empty() ? "" : ",") + a;
  std::string note = (excluded.empty() ? "" : "excluding spec halts: " + excluded) +
                     (absn.empty() ? "" : std::string(excluded.empty() ? "" : "; ") + "abstracted: " + absn);
  if (!bad.empty()) finish(1, bad + (note.empty() ? "" : " (" + note + ")"));
  if (!unk.empty()) finish(4, unk + (absn.empty() ? "" : " (abstracted: " + absn + ")"));
  finish(0, note);
}
