# Select: the step for a flat array makes valid instructions
# ==========================================================
#
# valid: the function that Fun.fast makes from the block that starts an array function

import Base
import ../../shared/wasm/kit.bend as K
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

def arr.ok(+e: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp, +n: Nat, he: V.Exp.ok(e, n), ha: V.Exp.ok(a, n), hb: V.Exp.ok(b, n)) -> V.Exp.ok(Sl.Exp.arr(e, a, b), n):
  ({==}, (he, ({==}, (ha, hb))))

def kept.ok(+e: Nt.Exp, +x: Nt.Exp, +n: Nat, +he: V.Exp.ok(e, n), hx: V.Exp.ok(x, n)) -> V.Exp.ok(Sl.Exp.kept(e, x), n):
  ({==}, (he, ({==}, (({==}, (he, ({==}, ({==}, hx)))), {==}))))

def inside.ok(+a: Nt.Exp, +m: Nt.Exp, +i: Nt.Exp, +z: Nt.Exp, +x: Nt.Exp, +n: Nat, +ha: V.Exp.ok(a, n), +hm: V.Exp.ok(m, n), +hi: V.Exp.ok(i, n), +hz: V.Exp.ok(z, n), +hx: V.Exp.ok(x, n)) ->
  V.Exp.ok(Sl.Exp.inside(a, m, i, z, x), n):
  ({==}, (ha, ({==}, (({==}, (hm, ({==}, (({==}, (hi, ({==}, (({==}, (hm, (({==}, (ha, {==})), (({==}, (hi, (hm, (({==}, (hi, (({==}, (hm, {==})), (({==}, (hz, ({==}, (hx, {==})))), ({==}, (hz, ({==}, (hx, {==})))))))), {==})))), {==})))), {==})))), {==})))), {==}))))

# Steps
# -----

def Step(+t: Sl.Walk, +n: Nat, +c: Nt.Ins, +d: Nt.Ins, +fs: List<&2, Nt.Fun>) -> Data:
  V.Ins.ok(Sl.Walk.fast(t, c, d), 1n+n, fs)

def both.ok(+a: Nt.Exp, +b: Nt.Exp, +i: Nat, +k: Nt.Exp, +n: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, ha: V.Exp.ok(a, n), hb: V.Exp.ok(b, n), hi: V.T(Nat.is_lt(i, 1n+n)), +hk: V.Exp.ok(k, 1n+n)) ->
  V.Ins.ok(Sl.Ins.both(a, b, i, k), n, fs):
  ((ha, (hb, Unit{})), C.give.ok(Nt.Exp.loc{i}, k, 1n+n, y, st, ps, fs, fe, hi, hk))

def count.ok(+l: Nat, +n: Nat, h: V.T(Nat.is_lt(l, n))) -> V.Exp.ok(Sl.Exp.count(Nt.Exp.loc{l}), n):
  ({==}, (h, {==}))

def num.ok(+l: Nat, +n: Nat, h: V.T(Nat.is_lt(l, n))) -> V.Exp.ok(Sl.Exp.num(Nt.Exp.loc{l}), n):
  ({==}, (h, {==}))

def size.ok(+c: Nt.Ins, +d: Nt.Ins, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, hc: V.Ins.ok(c, 3n, fs)) -> Step(Sl.Walk.size{}, 2n, c, d, fs):
  ({==}, ({==}, ({==}, (both.ok(Nt.Exp.loc{1n}, Sl.Exp.count(Nt.Exp.loc{1n}), 3n, Nt.Exp.loc{2n}, 3n, y, st, ps, fs, fe, {==}, count.ok(1n, 3n, {==}), {==}, {==}), hc))))

def get.ok(+c: Nt.Ins, +d: Nt.Ins, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, hc: V.Ins.ok(c, 6n, fs)) -> Step(Sl.Walk.get{}, 5n, c, d, fs):
  ({==}, (inside.ok(Nt.Exp.loc{1n}, Nt.Exp.loc{2n}, Nt.Exp.loc{3n}, Nt.Exp.loc{4n}, Nt.Exp.loc{1n}, 6n, {==}, {==}, {==}, {==}, {==}), ({==}, ((({==}, (num.ok(3n, 6n, {==}), Unit{})), (C.call(y, st, ps, fs, fe, Sl.Rt.array.get(), 2n, {==}), both.ok(Nt.Exp.loc{1n}, Nt.Exp.loc{6n}, 7n, Nt.Exp.loc{5n}, 7n, y, st, ps, fs, fe, {==}, {==}, {==}, {==}))), hc))))

def set.ok(+c: Nt.Ins, +d: Nt.Ins, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, hc: V.Ins.ok(c, 7n, fs), hd: V.Ins.ok(d, 9n, fs)) -> Step(Sl.Walk.set{}, 6n, c, d, fs):
  ({==}, (inside.ok(Nt.Exp.loc{1n}, Nt.Exp.loc{2n}, Nt.Exp.loc{3n}, Nt.Exp.loc{5n}, Sl.Exp.kept(Nt.Exp.loc{4n}, Nt.Exp.loc{1n}), 7n, {==}, {==}, {==}, {==}, kept.ok(Nt.Exp.loc{4n}, Nt.Exp.loc{1n}, 7n, {==}, {==})), ({==}, ((({==}, (num.ok(3n, 7n, {==}), Unit{})), (C.call(y, st, ps, fs, fe, Sl.Rt.array.get(), 2n, {==}), (({==}, (num.ok(3n, 8n, {==}), ({==}, Unit{}))), (C.call(y, st, ps, fs, fe, Sl.Rt.array.set(), 3n, {==}), ({==}, ({==}, ({==}, (hd, both.ok(Nt.Exp.loc{8n}, Nt.Exp.loc{7n}, 9n, Nt.Exp.loc{6n}, 9n, y, st, ps, fs, fe, {==}, {==}, {==}, {==}))))))))), hc))))

def new.ok(+c: Nt.Ins, +d: Nt.Ins, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, hc: V.Ins.ok(c, 4n, fs), hd: V.Ins.ok(d, 5n, fs)) -> Step(Sl.Walk.new{}, 3n, c, d, fs):
  ({==}, (when.ok(Nt.Test.num{Nt.Num.nat{}}, Nt.Exp.loc{1n}, Sl.Exp.any(), Sl.Exp.when(Sl.Test.less(), Nt.Exp.loc{1n}, Sl.Exp.nat(23n), Sl.Exp.kept(Nt.Exp.loc{2n}, Nt.Exp.imm{Nt.Wd.rfl{}})), 4n, {==}, {==}, {==},
      when.ok(Sl.Test.less(), Nt.Exp.loc{1n}, Sl.Exp.nat(23n), Sl.Exp.kept(Nt.Exp.loc{2n}, Nt.Exp.imm{Nt.Wd.rfl{}}), 4n, {==}, {==}, {==}, kept.ok(Nt.Exp.loc{2n}, Nt.Exp.imm{Nt.Wd.rfl{}}, 4n, {==}, {==}))), ({==}, (hc, (({==}, ({==}, Unit{})), (C.call(y, st, ps, fs, fe, Sl.Rt.array.new(), 2n, {==}), ({==}, ({==}, ({==}, (hd, C.give.ok(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}, 5n, y, st, ps, fs, fe, {==}, {==})))))))))))

# Functions
# ---------

def max.same(n: Nat) -> {Nat.max(n, n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, a => 1n+a, Nat.max(p, p), p, max.same(p))

# the two codes of g and h have bound a and b locals
def gen.or(g: Sl.Gen, h: Sl.Gen, -f: Nt.Ins -> Nt.Ins -> Nt.Ins, -a: Nat, -b: Nat, -n: Nat, -fs: List<&2, Nt.Fun>, hg: G.Gen.ok(g, a, fs), hh: G.Gen.ok(h, b, fs),
  step: @+c: Nt.Ins -> @+d: Nt.Ins -> V.Ins.ok(c, a, fs) -> V.Ins.ok(d, b, fs) -> V.Ins.ok(f(c, d), n, fs)) -> G.Gen.ok(Sl.Gen.or(g, h, f), n, fs):
  match g h:
    case Sl.Gen{+c, _} Sl.Gen{+d, _}:
      step(c, d, hg, hh)

def Codes(+c: Fl.Code, +n: Nat, +k: Nat) -> Sl.Gen:
  Sl.Code.gen(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, k)

def codes.ok(+c: Fl.Code, +n: Nat, +k: Nat, +m: Nat, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps), +fits: V.T(Fl.Code.fits(c, m)), +jumps: V.T(Fs.Code.jumps(c, Fs.Prog.blocks(Fs.Prog{st, ps}))),
  +l: V.Le(n, k), +hl: V.T(Nat.is_lt(n, k))) -> G.Gen.ok(Codes(c, n, k), k, fs):
  G.code.gen(c, m, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, k, y, st, ps, fs, fe, named, fits, jumps,
    E.env.of(Sl.Exp.locs(n, 0n, Nil{}), k, E.exps.locs(n, 0n, k, Nil{}, (%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : V.Le(_, k); l), Unit{})), hl)

# m is any bound that fits in 32 bits: with a number here, Bend would count up to it
def fast.ok(+t: Sl.Walk, +f: Nt.Fn, +n: Nat, +c: Fl.Code, +m: U32, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +fits: V.T(Fl.Code.fits(c, U32.to_nat(m))), +jumps: V.T(Fs.Code.jumps(c, Fs.Prog.blocks(Fs.Prog{st, ps}))), +few: V.Le(1n+n, 24n),
  +depth: {Nt.Fn.depth(f, V.Depths()) == Nt.Call.limit() : Nat}, +l: V.Le(n, Nat.add(Sl.Walk.binds(t), 1n+n)), +hl: V.T(Nat.is_lt(n, Nat.add(Sl.Walk.binds(t), 1n+n))),
  step: @+i: Nt.Ins -> @+j: Nt.Ins -> V.Ins.ok(i, 1n+n, fs) -> V.Ins.ok(j, Nat.add(Sl.Walk.binds(t), 1n+n), fs) -> Step(t, n, i, j, fs)) ->
  V.T(U.Fun.is_valid(Sl.Fun.fast(t, Fl.Block{f, Fl.Way.run{}, n, c}), fs)):
  +k = Nat.add(Sl.Walk.binds(t), 1n+n)
  +r = Fl.Code.room(c)
  U.gen.ok(Sl.Gen.or(Codes(c, n, 1n+n), Codes(c, n, k), i => j => Sl.Walk.fast(t, i, j)), f, 1n+n, y, st, ps, fs, fe, few,
    (%Equal.sym(Nat, U.Gen.room(Sl.Gen.or(Codes(c, n, 1n+n), Codes(c, n, k), i => j => Sl.Walk.fast(t, i, j))), Nat.max(r, r),
        U.room.or(Codes(c, n, 1n+n), Codes(c, n, k), i => j => Sl.Walk.fast(t, i, j), r, r, U.code.room(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), U.code.room(c, Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, k))) : V.T(Nt.Nat.fits(_));
     %Equal.sym(Nat, Nat.max(r, r), r, max.same(r)) : V.T(Nt.Nat.fits(_));
     Fit.fits.le(r, m, Fp.code.room(c, U32.to_nat(m), fits))),
    depth, gen.or(Codes(c, n, 1n+n), Codes(c, n, k), i => j => Sl.Walk.fast(t, i, j), 1n+n, k, 1n+n, fs,
      codes.ok(c, n, 1n+n, U32.to_nat(m), y, st, ps, fs, fe, named, fits, jumps, E.le.up(1n, n), E.lt.one(n)), codes.ok(c, n, k, U32.to_nat(m), y, st, ps, fs, fe, named, fits, jumps, l, hl), step))

# LAW: the function that starts an array function is valid
def valid(t: Sl.Walk, +h: Nt.Home, +all: List<&2, Fl.Block>, +m: U32, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fs: List<&2, Nt.Fun>, +fe: {F.Prog.funs(y, st, ps) == fs : List<&2, Nt.Fun>}, +named: F.Named(st, ps),
  +ist: {Sl.Walk.is(t, h, all) == True{} : Bool}, +fits: V.T(Fl.Block.fits(Ws.Start(t, h), m)), +jumps: V.T(Fs.Block.jumps(Ws.Start(t, h), Fs.Prog.blocks(Fs.Prog{st, ps}))),
  +depth: {Nt.Fn.depth(F.Name.of(Ws.Start(t, h)), V.Depths()) == Nt.Call.limit() : Nat}) -> V.T(U.Fun.is_valid(Sl.Fun.fast(t, Ws.Start(t, h)), fs)):
  match t:
    case Sl.Walk.size{}:
      +c = {Sl.Code.size(Nt.Home.fn(h, 0n), Nt.Home.fn(h, 1n)) : Fl.Code}
      fast.ok(Sl.Walk.size{}, Nt.Home.fn(h, 0n), 2n, c, m, y, st, ps, fs, fe, named, K.and.r(Fl.Way.fits(Fl.Way.run{}, 2n), Fl.Code.fits(c, U32.to_nat(m)), fits), jumps, {==}, depth, {==}, {==},
        +i => +j => a => _ => size.ok(i, j, y, st, ps, fs, fe, a))
    case Sl.Walk.get{}:
      +c = {Sl.Code.get(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n)) : Fl.Code}
      fast.ok(Sl.Walk.get{}, Nt.Home.fn(h, 1n), 5n, c, m, y, st, ps, fs, fe, named, K.and.r(Fl.Way.fits(Fl.Way.run{}, 5n), Fl.Code.fits(c, U32.to_nat(m)), fits), jumps, {==}, depth, {==}, {==},
        +i => +j => a => _ => get.ok(i, j, y, st, ps, fs, fe, a))
    case Sl.Walk.set{}:
      +c = {Sl.Code.set(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n)) : Fl.Code}
      fast.ok(Sl.Walk.set{}, Nt.Home.fn(h, 1n), 6n, c, m, y, st, ps, fs, fe, named, K.and.r(Fl.Way.fits(Fl.Way.run{}, 6n), Fl.Code.fits(c, U32.to_nat(m)), fits), jumps, {==}, depth, {==}, {==},
        +i => +j => a => b => set.ok(i, j, y, st, ps, fs, fe, a, b))
    case Sl.Walk.new{}:
      +c = {Sl.Code.new(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n)) : Fl.Code}
      fast.ok(Sl.Walk.new{}, Nt.Home.fn(h, 1n), 3n, c, m, y, st, ps, fs, fe, named, K.and.r(Fl.Way.fits(Fl.Way.run{}, 3n), Fl.Code.fits(c, U32.to_nat(m)), fits), jumps, {==}, depth, {==}, {==},
        +i => +j => a => b => new.ok(i, j, y, st, ps, fs, fe, a, b))
    case Sl.Walk.none{}:
      K.ft(V.T(U.Fun.is_valid(Sl.Fun.fast(Sl.Walk.none{}, Ws.Start(Sl.Walk.none{}, h)), fs)), Equal.sym(Bool, False{}, True{}, ist))
