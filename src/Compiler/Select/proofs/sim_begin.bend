# selection: a call runs the function of the block
# ================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_enter.bend as En
import ../../Runtime/proofs/arr_hold.bend as Ah
import ../../Runtime/proofs/arr_kept.bend as Ak
import ./find.bend as F
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_steps.bend as Sb
import ./sim_linked.bend as Ln

# Functions by name and by a word
# -------------------------------

def code.if(-ok: Bool, -c: Nt.Ins, h: Ss.T(ok)) -> {Nt.Fun.code.if(ok, c) == Some{c} : Maybe<&2, Nt.Ins>}:
  %Equal.sym(Bool, ok, True{}, h) : {Nt.Fun.code.if(_, c) == Some{c} : Maybe<&2, Nt.Ins>}
  {==}

def goto.if(-ok: Bool, -c: Nt.Ins, -k: Nt.Ins -> Nt.Res, h: Ss.T(ok)) -> {Nt.Res.goto.if(ok, c, k) == k(c) : Nt.Res}:
  %Equal.sym(Bool, ok, True{}, h) : {Nt.Res.goto.if(_, c, k) == k(c) : Nt.Res}
  {==}

def takes(+n0: Nat, +ws: List<&2, Nt.Wd>, len: {List.length(&2, Nt.Wd, ws) == n0 : Nat}) -> Ss.T(Nat.is_eq(n0, List.length(&2, Nt.Wd, ws))):
  %Equal.sym(Nat, List.length(&2, Nt.Wd, ws), n0, len) : Ss.T(Nat.is_eq(n0, _))
  K.eq.refl(n0)

# a function f of as many words as it gets runs its code
def fn.run(+n: Nat, +f: Nt.Fn, +n0: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, n0, c0}} : Maybe<&2, Nt.Fun>}, len: {List.length(&2, Nt.Wd, ws) == n0 : Nat}) -> {Gc.Fn.run(n, f, ws, s, fs) == Nt.Ins.run(n, c0, ws, s, fs) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n0, c0}}, found) : {Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Ins.run(n, c0, ws, s, fs) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code.if(Nat.is_eq(n0, List.length(&2, Nt.Wd, ws)), c0), Some{c0}, code.if(Nat.is_eq(n0, List.length(&2, Nt.Wd, ws)), c0, takes(n0, ws, len))) : {Nt.Res.code(_, c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Ins.run(n, c0, ws, s, fs) : Nt.Res}
  {==}

def wd.run(+n: Nat, +w: Nt.Wd, +f: Nt.Fn, fn: {Nt.Wd.fn(w) == Some{f} : Maybe<&2, Nt.Fn>}, +n0: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, n0, c0}} : Maybe<&2, Nt.Fun>}, len: {List.length(&2, Nt.Wd, ws) == n0 : Nat}) ->
  {Gc.Wd.run(n, w, ws, s, fs) == Nt.Ins.run(n, c0, ws, s, fs) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(w), Some{f}, fn) : {Nt.Res.goto(Nt.Fun.named(fs, _), List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Ins.run(n, c0, ws, s, fs) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n0, c0}}, found) : {Nt.Res.goto(_, List.length(&2, Nt.Wd, ws), c => Nt.Ins.run(n, c, ws, s, fs)) == Nt.Ins.run(n, c0, ws, s, fs) : Nt.Res}
  goto.if(Nat.is_eq(n0, List.length(&2, Nt.Wd, ws)), c0, c => Nt.Ins.run(n, c, ws, s, fs), takes(n0, ws, len))

def go.run.of(o: Ss.Go, +n: Nat, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +n0: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, n0, c0}} : Maybe<&2, Nt.Fun>}, +len: {List.length(&2, Nt.Wd, ws) == n0 : Nat}) ->
  {Ss.Go.run(n, o, ws, s, fs) == Gc.Fn.run(n, f, ws, s, fs) : Nt.Res}:
  match o:
    case Ss.Go.jump{+f1}:
      Equal.cong(Nt.Fn, Nt.Res, f2 => Gc.Fn.run(n, f2, ws, s, fs), f1, f, K.some.inj(Nt.Fn, f1, f, names))
    case Ss.Go.goto{+w}:
      Equal.trans(Nt.Res, Gc.Wd.run(n, w, ws, s, fs), Nt.Ins.run(n, c0, ws, s, fs), Gc.Fn.run(n, f, ws, s, fs), wd.run(n, w, f, names, n0, c0, ws, s, fs, found, len),
        Equal.sym(Nt.Res, Gc.Fn.run(n, f, ws, s, fs), Nt.Ins.run(n, c0, ws, s, fs), fn.run(n, f, n0, c0, ws, s, fs, found, len)))

# the code of a function that asks for 1 + a words
def Head.ins(+a: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}},
    Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c}

# both ways to call run the same code
def go.run(m0: Nat, +o: Ss.Go, +n: Nat, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +n0: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>},
  +len: {List.length(&2, Nt.Wd, ws) == n0 : Nat}) -> {Ss.Go.run(n, o, ws, s, fs) == Gc.Fn.run(n, f, ws, s, fs) : Nt.Res}:
  match m0:
    case 0n:
      go.run.of(o, n, f, names, n0, c0, ws, s, fs, found, len)
    case 1n+(+a):
      go.run.of(o, n, f, names, n0, Head.ins(a, f, n0, c0), ws, s, fs, found, len)

# The start of a function
# -----------------------

# a function that takes no words has no test
def found.none(+fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +c0: Nt.Ins, e: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(0n, f, n0, c0)} : Maybe<&2, Nt.Fun>}) -> {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, n0, c0}} : Maybe<&2, Nt.Fun>}:
  Equal.trans(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Sl.Fun.of(0n, f, n0, c0)}, Some{Nt.Fun{f, n0, c0}}, e, {==})

# the same run, with the state written as that of a heap
def run.here(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: Nat, +c0: Nt.Ins, +ws: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +r1: Nt.Res, e: {r1 == Nt.Ins.run(n, c0, ws, Hp.State.of(m, r, g), fs) : Nt.Res}) -> {r1 == Nt.Ins.run(n, c0, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), fs) : Nt.Res}:
  e

# LAW: a function runs its code c0 from a heap with room for what it takes, or memory ends
def begin(m0: Nat, +n: Nat, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +flats: Ah.Flats(m, max), +f: Nt.Fn, +n0: Nat, +few: Gc.Le(n0, Gc.Roots.most()), +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +c0: Nt.Ins,
  +found: {Nt.Fun.find(F.Prog.funs(y, st, ps), f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n0 : Nat}, +xs: Gc.Tree, +pure: Ak.Pure(xs), +holds: Ah.Holds.all(xs, m, new, old, ws), +asks: Gc.Lim.asks(q, xs, m0), +t: Fl.Step, +tight: Gc.Regs.room(r, 0n),
  body: @+p: Nat -> @+h2: Ss.Here -> @+ws2: List<&2, Nt.Wd> -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, h2) -> Ss.Here.room(h2, m0) -> Ss.Here.all(h2, xs, ws2) -> {List.length(&2, Nt.Wd, ws2) == n0 : Nat} ->
    Ss.Ends(Ss.Fix{y, q, max, st, ps}, Sn.Code.steps(Ss.Fix{y, q, max, st, ps}), 1n, p, t, Nt.Ins.run(p, c0, ws2, Ss.Here.state(h2), F.Prog.funs(y, st, ps)))) -> Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, t, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps))):
  match m0:
    case 0n:
      %Equal.sym(Nt.Res, Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), Nt.Ins.run(n, c0, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), F.Prog.funs(y, st, ps)), run.here(m, r, g, new, old, n, c0, ws, F.Prog.funs(y, st, ps), Gc.Fn.run(n, f, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps)), fn.run(n, f, n0, c0, ws, Hp.State.of(m, r, g), F.Prog.funs(y, st, ps), found.none(F.Prog.funs(y, st, ps), f, n0, c0, found), len))) : Ss.Ends(Ss.Fix{y, q, max, st, ps}, Nat.add(3n, Gc.Steps(max)), 3n, n, t, _)
      Sb.shifted(y, q, max, st, ps, 0n, n, t, Nt.Ins.run(n, c0, ws, Ss.Here.state(Ss.Here{m, r, g, new, old}), F.Prog.funs(y, st, ps)), {==}, body(n, Ss.Here{m, r, g, new, old}, ws, Sh.live.in(y, q, max, st, ps, m, r, g, new, old, live, flats), tight, holds, len))
    case 1n+(+a):
      Sb.entered(n, y, q, max, st, ps, m, r, g, f, n0, a, c0, ws, xs, t, Ah.enter(y, fine, F.Prog.funs(y, st, ps), Ln.linked(y, st, ps), q, max, m, r, g, new, old, live, flats, f, n0, few, a, small, c0, found, ws, len, xs, pure, holds, asks), body)
