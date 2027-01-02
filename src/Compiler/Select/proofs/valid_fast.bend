# Select: the step for a flat array makes valid instructions
# ==========================================================
#
# valid: the function that Fun.fast makes from the block that starts an array function

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proof.bend as Fp
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_fits.bend as Fit
import ./find.bend as F
import ./valid.bend as V
import ./valid_env.bend as E
import ./valid_code.bend as C
import ./valid_gen.bend as G
import ./valid_fun.bend as U
import ./walks.bend as Ws

# Expressions
# -----------

def when.ok(+o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +n: Nat, ho: V.T(Nt.Test.is_valid(o)), hx: V.Exp.ok(x, n), hy: V.Exp.ok(y, n), ha: V.Exp.ok(a, n)) -> V.Exp.ok(Sl.Exp.when(o, x, y, a), n):
  (ho, (hx, (hy, (ha, {==}))))

# Steps
# -----

def Step(+n: Nat, +c: Nt.Ins, +d: Nt.Ins, +fs: List<&2, Nt.Fun>) -> Data:
  V.Ins.ok(Sl.New.fast(c, d), 1n+n, fs)

# Functions
# ---------

def max.same(n: Nat) -> {Nat.max(n, n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, a => 1n+a, Nat.max(p, p), p, max.same(p))

def Codes(+c: Fl.Code, +n: Nat, +k: Nat) -> Sl.Gen:
  Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, k)

def codes.ok(+c: Fl.Code, +n: Nat, +k: Nat, +m: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps), +fits: V.T(Fl.Code.fits(c, m)), +jumps: V.T(Fs.Code.jumps(c, Fs.Prog.blocks(Fs.Prog{st, ps}))),
  +l: V.Le(n, k), +hl: V.T(Nat.is_lt(n, k))) -> G.Gen.ok(Codes(c, n, k), k, fs):
  G.code.gen(c, m, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, k, y, st, ps, fs, fe, named, fits, jumps,
    E.env.of(Sl.Exp.locs(n, 0n, Nil{}), k, E.exps.locs(n, 0n, k, Nil{}, (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : V.Le(_, k); l), Unit{})), hl)

# LAW: the function of Array.new is valid
def valid(t: Ws.New, +m: U32, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +fits: V.T(Fl.Block.fits(Ws.Start(t), m)), +jumps: V.T(Fs.Block.jumps(Ws.Start(t), Fs.Prog.blocks(Fs.Prog{st, ps}))),
  +depth: {Nt.Fn.depth(F.Name.of(Ws.Start(t)), V.Depths()) == Nt.Call.limit() : Nat}) -> V.T(U.Fun.is_valid(Sl.Fun.fast(Ws.Start(t)), fs)):
  match t:
    case Ws.New{+h, +f, +u, _}:
      +c = {Sl.Code.new(f, Nt.Home.fn(h, u)) : Fl.Code}
      +k = {2n+3n : Nat}
      +r = Fl.Code.room(c)
      U.gen.ok(Sl.Gen.or(Codes(c, 3n, 1n+3n), Codes(c, 3n, k), i2 => j2 => Sl.New.fast(i2, j2)), f, 1n+3n, y, st, ps, fs, fe, {==}, (%Equal.sym(Nat, U.Gen.room(Sl.Gen.or(Codes(c, 3n, 1n+3n), Codes(c, 3n, k), i2 => j2 => Sl.New.fast(i2, j2))), Nat.max(r, r), U.room.or(Codes(c, 3n, 1n+3n), Codes(c, 3n, k), i2 => j2 => Sl.New.fast(i2, j2), r, r, U.code.room(c, Sl.Env.of(Sl.Exp.locs(3n, 0n, Nil{})), Nt.Exp.loc{3n}, 1n+3n), U.code.room(c, Sl.Env.of(Sl.Exp.locs(3n, 0n, Nil{})), Nt.Exp.loc{3n}, k))) : V.T(Nt.Nat.fits(_)); %Equal.sym(Nat, Nat.max(r, r), r, max.same(r)) : V.T(Nt.Nat.fits(_)); Fit.fits.le(r, m, Fp.code.room(c, U32.to_nat(m), K.and.r(Fl.Way.fits(Fl.Way.run{}, 3n), Fl.Code.fits(c, U32.to_nat(m)), fits)))), depth, {\{Sl.Gen: +c2 => _ => \{Sl.Gen: +d => _ => hg2 => hh2 => ({==}, (when.ok(Nt.Test.num{Nt.Num.nat{}}, Nt.Exp.loc{1n}, Sl.Exp.any(), Sl.Exp.when(Sl.Test.less(), Nt.Exp.loc{1n}, Sl.Exp.nat(23n), Sl.Exp.kept(Nt.Exp.loc{2n}, Nt.Exp.imm{Nt.Wd.rfl{}})), 4n, {==}, {==}, {==}, when.ok(Sl.Test.less(), Nt.Exp.loc{1n}, Sl.Exp.nat(23n), Sl.Exp.kept(Nt.Exp.loc{2n}, Nt.Exp.imm{Nt.Wd.rfl{}}), 4n, {==}, {==}, {==}, ({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==})))))), ({==}, (hg2, (({==}, ({==}, Unit{})), (C.call(y, st, ps, fs, fe, Sl.Rt.array.new(), 2n, {==}), ({==}, ({==}, ({==}, (hh2, C.give.ok(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}, 5n, y, st, ps, fs, fe, {==}, {==}))))))))))); \{}}; \{}} : @g2: Sl.Gen -> @h2: Sl.Gen -> @hg2: G.Gen.ok(g2, 1n+3n, fs) -> @hh2: G.Gen.ok(h2, k, fs) -> G.Gen.ok(Sl.Gen.or(g2, h2, i2 => j2 => Sl.New.fast(i2, j2)), 1n+3n, fs)}(Codes(c, 3n, 1n+3n), Codes(c, 3n, k), codes.ok(c, 3n, 1n+3n, U32.to_nat(m), y, st, ps, fs, fe, named, K.and.r(Fl.Way.fits(Fl.Way.run{}, 3n), Fl.Code.fits(c, U32.to_nat(m)), fits), jumps, E.le.up(1n, 3n), E.lt.one(3n)), codes.ok(c, 3n, k, U32.to_nat(m), y, st, ps, fs, fe, named, K.and.r(Fl.Way.fits(Fl.Way.run{}, 3n), Fl.Code.fits(c, U32.to_nat(m)), fits), jumps, {==}, {==})))
