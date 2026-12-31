# sim_env.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Runtime/proofs/arr_half.bend as Af
import ../../impl.bend as Sl
import ../sim_array.bend as Sy
import ../sim_env.bend as Me9
import ../../../Flow/impl.bend as Fl
import ../rel.bend as Re
import ./sim_heap.bend as ShQ
import ../sim_heap.bend as Sh
import ./sim_array.bend as SyQ
import ../../../../Shared/proofs/kit.bend as K
import ../../../Flow/proofs/view.bend as Fv

def Load.holds(+own9: Ow.Own, e: Nt.Exp, +i: Nat, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match e:
    case Nt.Exp.loc{+l}:
      Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Gc.Tree, zs => Gc.And({Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>},
        Gc.And({Ah.Cell.is_solid(t) == True{} : Bool}, Gc.And(SsQ.Here.holds(own9, h, Gc.Tree.cell{t, d, zs}, w), {Hp.Tree.at(zs, i) == Some{z} : Maybe<&2, Gc.Tree>})))))))
    case _: Empty

def Half.of(+own9: Ow.Own, +e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +l: Nat, +first: Bool, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree) -> Data:
  Gc.And({e == Sl.Exp.half(l, first) : Nt.Exp}, Gc.And({Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>},
    Gc.And(SsQ.Here.holds(own9, h, Gc.Tree.cell{Sy.Node(), d, zs}, w), {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>})))

def Half.holds(+own9: Ow.Own, +e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  Hp.Ex(Nat, l => Hp.Ex(Bool, first => Hp.Ex(Nt.Wd, w => Hp.Ex(Bool, d => Hp.Ex(Gc.Tree, zs => Half.of(own9, e, z, ls, h, l, first, w, d, zs))))))

def Exp.holds(+own9: Ow.Own, e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match e:
    case Nt.Exp.loc{+i}: Hp.Ex(Nt.Wd, w => Gc.And({Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, z, w)))
    case Nt.Exp.imm{w}: SsQ.Here.holds(own9, h, z, w)
    case Nt.Exp.load{x, +i}: Load.holds(own9, x, i, z, ls, h)
    case Nt.Exp.if{+o, +x, +y, +a, +b}: Half.holds(own9, Nt.Exp.if{o, x, y, a, b}, z, ls, h)
    case _: Empty

def Env.rel(+own9: Ow.Own, e: Fl.Val, +env: Sl.Env, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  match e:
    case Fl.Val.con{v, rest}: Gc.And(Exp.holds(own9, Sl.Env.at(env, i), Re.Tree.of(v), ls, h), Env.rel(own9, rest, env, 1n+i, ls, h))
    case Fl.Val.nil{}: {i == Me9.Env.size(env) : Nat}
    case _: Empty

def load.next(+own9: Ow.Own, e: Nt.Exp, +i: Nat, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +k: Ss.Here, -a: Nat, +after: SsQ.Here.after(own9, a, h, k), +x: Nt.Wd, holds: Load.holds(own9, e, i, z, ls, h)) -> Load.holds(own9, e, i, z, Nt.Wds.snoc(ls, x), k):
  match e holds:
    case Nt.Exp.loc{+l} Tuple{+w, Tuple{+t, Tuple{+d, Tuple{+zs, Tuple{g, Tuple{no, Tuple{c, at}}}}}}}:
      (w, (t, (d, (zs, (Me9.get.snoc(ls, l, x, w, g), (no, (ShQ.keep(own9, a, h, k, after, Gc.Tree.cell{t, d, zs}, w, c), at)))))))
    case Nt.Exp.imm{_} _: Empty.absurd(Empty, holds)
    case Nt.Exp.reg{_} _: Empty.absurd(Empty, holds)
    case Nt.Exp.load{_, _} _: Empty.absurd(Empty, holds)
    case Nt.Exp.field{_, _, _} _: Empty.absurd(Empty, holds)
    case Nt.Exp.byte{_, _} _: Empty.absurd(Empty, holds)
    case Nt.Exp.op{_, _, _} _: Empty.absurd(Empty, holds)
    case Nt.Exp.if{_, _, _, _, _} _: Empty.absurd(Empty, holds)

def half.next(+own9: Ow.Own, +e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +k: Ss.Here, -a: Nat, +after: SsQ.Here.after(own9, a, h, k), +x: Nt.Wd, holds: Half.holds(own9, e, z, ls, h)) -> Half.holds(own9, e, z, Nt.Wds.snoc(ls, x), k):
  (+l, (+first, (+w, (+d, (+zs, (e1, (g, (c, at)))))))) = holds
  (l, (first, (w, (d, (zs, (e1, (Me9.get.snoc(ls, l, x, w, g), (ShQ.keep(own9, a, h, k, after, Gc.Tree.cell{Sy.Node(), d, zs}, w, c), at))))))))

def exp.next(+own9: Ow.Own, e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +k: Ss.Here, -a: Nat, +after: SsQ.Here.after(own9, a, h, k), +x: Nt.Wd, holds: Exp.holds(own9, e, z, ls, h)) -> Exp.holds(own9, e, z, Nt.Wds.snoc(ls, x), k):
  match e holds:
    case Nt.Exp.loc{+i} Tuple{+w, Tuple{g, c}}: (w, (Me9.get.snoc(ls, i, x, w, g), ShQ.keep(own9, a, h, k, after, z, w, c)))
    case Nt.Exp.imm{+w} c: ShQ.keep(own9, a, h, k, after, z, w, c)
    case Nt.Exp.load{e2, +i} c: load.next(own9, e2, i, z, ls, h, k, a, after, x, c)
    case Nt.Exp.reg{_} _: Empty.absurd(Empty, holds)
    case Nt.Exp.field{_, _, _} _: Empty.absurd(Empty, holds)
    case Nt.Exp.byte{_, _} _: Empty.absurd(Empty, holds)
    case Nt.Exp.op{_, _, _} _: Empty.absurd(Empty, holds)
    case Nt.Exp.if{+o, +e1, +e2, +e3, +e4} c: half.next(own9, Nt.Exp.if{o, e1, e2, e3, e4}, z, ls, h, k, a, after, x, c)

def exp.loc(+own9: Ow.Own, h: Ss.Here, +i: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.loc{i}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}: g

def exp.imm(+own9: Ow.Own, h: Ss.Here, +w: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.imm{w}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}: {==}

def Evals(+own9: Ow.Own, e: Nt.Exp, +z: Gc.Tree, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And({Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, z, w)))

def load.eval(+own9: Ow.Own, e: Nt.Exp, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)), +ls: List<&2, Nt.Wd>, holds: Load.holds(own9, e, i, z, ls, h)) ->
  Evals(own9, Nt.Exp.load{e, i}, z, ls, h):
  match e holds:
    case Nt.Exp.loc{+l} Tuple{+w, Tuple{+t, Tuple{+d, Tuple{+zs, Tuple{g, Tuple{no, Tuple{c, at}}}}}}}:
      ShQ.load(own9, x, fine, h, live, t, no, d, zs, w, c, i, z, at, value, Nt.Exp.loc{l}, ls, exp.loc(own9, h, l, ls, w, g))
    case Nt.Exp.imm{+u} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.imm{u}, i}, z, ls, h), holds)
    case Nt.Exp.reg{+u} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.reg{u}, i}, z, ls, h), holds)
    case Nt.Exp.load{+u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.load{u, v}, i}, z, ls, h), holds)
    case Nt.Exp.field{+j, +u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.field{j, u, v}, i}, z, ls, h), holds)
    case Nt.Exp.byte{+u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.byte{u, v}, i}, z, ls, h), holds)
    case Nt.Exp.op{+o, +u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.op{o, u, v}, i}, z, ls, h), holds)
    case Nt.Exp.if{+o, +u, +v, +a, +b} _: Empty.absurd(Evals(own9, Nt.Exp.load{Nt.Exp.if{o, u, v, a, b}, i}, z, ls, h), holds)

def half.eval(+own9: Ow.Own, +e: Nt.Exp, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)), +ls: List<&2, Nt.Wd>, holds: Half.holds(own9, e, z, ls, h)) -> Evals(own9, e, z, ls, h):
  (+l, (+first, (+w, (+d, (+zs, (e1, (g, (c, at)))))))) = holds
  %Equal.sym(Nt.Exp, e, Sl.Exp.half(l, first), e1) : Evals(own9, _, z, ls, h)
  SyQ.half(own9, x, fine, h, live, first, l, ls, w, d, zs, z, value, g, c, at)

def exp.eval(+own9: Ow.Own, e: Nt.Exp, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)), +ls: List<&2, Nt.Wd>, holds: Exp.holds(own9, e, z, ls, h)) -> Evals(own9, e, z, ls, h):
  match e holds:
    case Nt.Exp.loc{+i} Tuple{+w, Tuple{g, c}}: (w, (exp.loc(own9, h, i, ls, w, g), c))
    case Nt.Exp.imm{+w} c: (w, (exp.imm(own9, h, w, ls), c))
    case Nt.Exp.load{e2, +i} c: load.eval(own9, e2, i, x, fine, h, live, z, value, ls, c)
    case Nt.Exp.reg{+u} _: Empty.absurd(Evals(own9, Nt.Exp.reg{u}, z, ls, h), holds)
    case Nt.Exp.field{+j, +u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.field{j, u, v}, z, ls, h), holds)
    case Nt.Exp.byte{+u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.byte{u, v}, z, ls, h), holds)
    case Nt.Exp.op{+o, +u, +v} _: Empty.absurd(Evals(own9, Nt.Exp.op{o, u, v}, z, ls, h), holds)
    case Nt.Exp.if{+o, +u, +v, +a, +b} c: half.eval(own9, Nt.Exp.if{o, u, v, a, b}, x, fine, h, live, z, value, ls, c)

type OwnCtx is Data:
  OwnCtx{own: Ow.Own, rel: Me9.RelCtx}

def OwnCtx.own(c: OwnCtx) -> Ow.Own:
  match c:
    case OwnCtx{o, _}:
      o

def OwnCtx.rel(c: OwnCtx) -> Me9.RelCtx:
  match c:
    case OwnCtx{_, r}:
      r

def env.rel.rec(~C: Data, ~RC: C -> OwnCtx, ~P: C -> Fl.Val -> Nat -> Type,
  ~fcon: @+c: C -> @+v: Fl.Val -> @+rest: Fl.Val -> @+i: Nat -> Exp.holds(OwnCtx.own(RC(c)), Sl.Env.at(Me9.RelCtx.env(OwnCtx.rel(RC(c))), i), Re.Tree.of(v), Me9.RelCtx.ls(OwnCtx.rel(RC(c))), Me9.RelCtx.h(OwnCtx.rel(RC(c)))) -> Env.rel(OwnCtx.own(RC(c)), rest, Me9.RelCtx.env(OwnCtx.rel(RC(c))), 1n+i, Me9.RelCtx.ls(OwnCtx.rel(RC(c))), Me9.RelCtx.h(OwnCtx.rel(RC(c)))) -> P(c, rest, 1n+i) -> P(c, Fl.Val.con{v, rest}, i),
  ~fnil: @+c: C -> @+i: Nat -> @+r: {i == Me9.Env.size(Me9.RelCtx.env(OwnCtx.rel(RC(c)))) : Nat} -> P(c, Fl.Val.nil{}, i),
  +c: C, e: Fl.Val, +i: Nat, rel: Env.rel(OwnCtx.own(RC(c)), e, Me9.RelCtx.env(OwnCtx.rel(RC(c))), i, Me9.RelCtx.ls(OwnCtx.rel(RC(c))), Me9.RelCtx.h(OwnCtx.rel(RC(c))))) -> P(c, e, i):
  match e rel:
    case Fl.Val.con{+v, +rest} Tuple{hd, +tl}: fcon(c, v, rest, i, hd, tl, env.rel.rec(C, RC, P, fcon, fnil, c, rest, 1n+i, tl))
    case Fl.Val.nil{} +r: fnil(c, i, r)
    case Fl.Val.lab{_} r: match r:
    case Fl.Val.rfl{} r: match r:
    case Fl.Val.opq{} r: match r:
    case Fl.Val.tup{_, _, _} r: match r:
    case Fl.Val.ctor{_, _} r: match r:
    case Fl.Val.nat{_} r: match r:
    case Fl.Val.u32{_} r: match r:
    case Fl.Val.word{_, _} r: match r:
    case Fl.Val.odd{_} r: match r:
    case Fl.Val.fun{_, _} r: match r:
    case Fl.Val.exp{_, _} r: match r:

def rel.next.Goal(c: OwnCtx, u: Fl.Val, i0: Nat) -> Type:
  @+k0: Ss.Here -> @-a0: Nat -> @+af0: SsQ.Here.after(OwnCtx.own(c), a0, Me9.RelCtx.h(OwnCtx.rel(c)), k0) -> @+x0: Nt.Wd -> Env.rel(OwnCtx.own(c), u, Me9.RelCtx.env(OwnCtx.rel(c)), i0, Nt.Wds.snoc(Me9.RelCtx.ls(OwnCtx.rel(c)), x0), k0)

def rel.next.cons(+c: OwnCtx, +v: Fl.Val, +rest: Fl.Val, +i0: Nat,
  hd: Exp.holds(OwnCtx.own(c), Sl.Env.at(Me9.RelCtx.env(OwnCtx.rel(c)), i0), Re.Tree.of(v), Me9.RelCtx.ls(OwnCtx.rel(c)), Me9.RelCtx.h(OwnCtx.rel(c))),
  r: Env.rel(OwnCtx.own(c), rest, Me9.RelCtx.env(OwnCtx.rel(c)), 1n+i0, Me9.RelCtx.ls(OwnCtx.rel(c)), Me9.RelCtx.h(OwnCtx.rel(c))), ih: rel.next.Goal(c, rest, 1n+i0)) ->
  rel.next.Goal(c, Fl.Val.con{v, rest}, i0):
  +k0 => a0 => +af0 => +x0 => (exp.next(OwnCtx.own(c), Sl.Env.at(Me9.RelCtx.env(OwnCtx.rel(c)), i0), Re.Tree.of(v), Me9.RelCtx.ls(OwnCtx.rel(c)), Me9.RelCtx.h(OwnCtx.rel(c)), k0, a0, af0, x0, hd), ih(k0, a0, af0, x0))

def rel.next.base(+c: OwnCtx, +i: Nat, +r: {i == Me9.Env.size(Me9.RelCtx.env(OwnCtx.rel(c))) : Nat}) -> rel.next.Goal(c, Fl.Val.nil{}, i):
  +_ => _ => +_ => +_ => r

def rel.next(+own9: Ow.Own, e: Fl.Val, +env: Sl.Env, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +k: Ss.Here, -a: Nat, +after: SsQ.Here.after(own9, a, h, k), +x: Nt.Wd, rel: Env.rel(own9, e, env, i, ls, h)) -> Env.rel(own9, e, env, i, Nt.Wds.snoc(ls, x), k):
  env.rel.rec(OwnCtx, c => c, rel.next.Goal, rel.next.cons,
    rel.next.base,
    OwnCtx{own9, Me9.RelCtx{env, ls, h}}, e, i, rel)(k, a, after, x)

def rel.size(+own9: Ow.Own, e: Fl.Val, +env: Sl.Env, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, rel: Env.rel(own9, e, env, i, ls, h)) -> {Nat.add(Fl.Val.length(e), i) == Me9.Env.size(env) : Nat}:
  env.rel.rec(OwnCtx, c => c, c => u => i0 => {Nat.add(Fl.Val.length(u), i0) == Me9.Env.size(Me9.RelCtx.env(OwnCtx.rel(c))) : Nat},
    +c => +_ => +rest => +i0 => _ => _ => ih => (%K.add.succ(Fl.Val.length(rest), i0) : {_ == Me9.Env.size(Me9.RelCtx.env(OwnCtx.rel(c))) : Nat}; ih),
    +_ => +_ => r => r,
    OwnCtx{own9, Me9.RelCtx{env, ls, h}}, e, i, rel)

def rel.lt(+own9: Ow.Own, +rest: Fl.Val, +env: Sl.Env, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, r: Env.rel(own9, rest, env, 1n+i, ls, h)) -> Gc.Lt(i, Me9.Env.size(env)):
  %rel.size(own9, rest, env, 1n+i, ls, h, r) : Gc.Lt(i, _)
  %Equal.sym(Nat, Nat.add(Fl.Val.length(rest), 1n+i), 1n+Nat.add(Fl.Val.length(rest), i), K.add.succ(Fl.Val.length(rest), i)) : Gc.Lt(i, _)
  Me9.lt.sum(Fl.Val.length(rest), i)

def rel.old(+own9: Ow.Own, +u: Fl.Val, +env: Sl.Env, +x: Nt.Exp, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, lt: Gc.Lt(i, Me9.Env.size(env)), c: Exp.holds(own9, Sl.Env.at(env, i), Re.Tree.of(u), ls, h)) ->
  Exp.holds(own9, Sl.Env.at(Sl.Env.snoc(env, x), i), Re.Tree.of(u), ls, h):
  %Equal.sym(Nt.Exp, Sl.Env.at(Sl.Env.snoc(env, x), i), Sl.Env.at(env, i), Me9.at.old(env, x, i, lt)) : Exp.holds(own9, _, Re.Tree.of(u), ls, h)
  c

def rel.new(+own9: Ow.Own, +v: Fl.Val, +env: Sl.Env, +x: Nt.Exp, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +r: {i == Me9.Env.size(env) : Nat}, c: Exp.holds(own9, x, Re.Tree.of(v), ls, h)) ->
  Exp.holds(own9, Sl.Env.at(Sl.Env.snoc(env, x), i), Re.Tree.of(v), ls, h):
  %Equal.sym(Nat, i, Me9.Env.size(env), r) : Exp.holds(own9, Sl.Env.at(Sl.Env.snoc(env, x), _), Re.Tree.of(v), ls, h)
  %Equal.sym(Nt.Exp, Sl.Env.at(Sl.Env.snoc(env, x), Me9.Env.size(env)), x, Me9.at.new(env, x)) : Exp.holds(own9, _, Re.Tree.of(v), ls, h)
  c

def rel.more.Goal(c: OwnCtx, u: Fl.Val, i0: Nat) -> Type:
  @+x0: Nt.Exp -> @+v0: Fl.Val -> @+ho0: Exp.holds(OwnCtx.own(c), x0, Re.Tree.of(v0), Me9.RelCtx.ls(OwnCtx.rel(c)), Me9.RelCtx.h(OwnCtx.rel(c))) -> Env.rel(OwnCtx.own(c), Fl.Val.snoc(u, v0), Sl.Env.snoc(Me9.RelCtx.env(OwnCtx.rel(c)), x0), i0, Me9.RelCtx.ls(OwnCtx.rel(c)), Me9.RelCtx.h(OwnCtx.rel(c)))

def rel.more.cons(+c: OwnCtx, +u: Fl.Val, +rest: Fl.Val, +i0: Nat,
  hd: Exp.holds(OwnCtx.own(c), Sl.Env.at(Me9.RelCtx.env(OwnCtx.rel(c)), i0), Re.Tree.of(u), Me9.RelCtx.ls(OwnCtx.rel(c)), Me9.RelCtx.h(OwnCtx.rel(c))),
  r: Env.rel(OwnCtx.own(c), rest, Me9.RelCtx.env(OwnCtx.rel(c)), 1n+i0, Me9.RelCtx.ls(OwnCtx.rel(c)), Me9.RelCtx.h(OwnCtx.rel(c))), ih: rel.more.Goal(c, rest, 1n+i0)) ->
  rel.more.Goal(c, Fl.Val.con{u, rest}, i0):
  +x0 => +v0 => +ho0 => (rel.old(OwnCtx.own(c), u, Me9.RelCtx.env(OwnCtx.rel(c)), x0, i0, Me9.RelCtx.ls(OwnCtx.rel(c)), Me9.RelCtx.h(OwnCtx.rel(c)), rel.lt(OwnCtx.own(c), rest, Me9.RelCtx.env(OwnCtx.rel(c)), i0, Me9.RelCtx.ls(OwnCtx.rel(c)), Me9.RelCtx.h(OwnCtx.rel(c)), r), hd), ih(x0, v0, ho0))

def rel.more.base(+c: OwnCtx, +i0: Nat, +r: {i0 == Me9.Env.size(Me9.RelCtx.env(OwnCtx.rel(c))) : Nat}) -> rel.more.Goal(c, Fl.Val.nil{}, i0):
  +x0 => +v0 => +ho0 => (rel.new(OwnCtx.own(c), v0, Me9.RelCtx.env(OwnCtx.rel(c)), x0, i0, Me9.RelCtx.ls(OwnCtx.rel(c)), Me9.RelCtx.h(OwnCtx.rel(c)), r, ho0), Me9.rel.end(Me9.RelCtx.env(OwnCtx.rel(c)), x0, i0, r))

def rel.more(+own9: Ow.Own, e: Fl.Val, +env: Sl.Env, +x: Nt.Exp, +v: Fl.Val, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, rel: Env.rel(own9, e, env, i, ls, h), +holds: Exp.holds(own9, x, Re.Tree.of(v), ls, h)) ->
  Env.rel(own9, Fl.Val.snoc(e, v), Sl.Env.snoc(env, x), i, ls, h):
  env.rel.rec(OwnCtx, c => c, rel.more.Goal, rel.more.cons,
    rel.more.base,
    OwnCtx{own9, Me9.RelCtx{env, ls, h}}, e, i, rel)(x, v, holds)

def rel.at.go(+own9: Ow.Own, j: Nat, e: Fl.Val, +env: Sl.Env, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +v: Fl.Val, rel: Env.rel(own9, e, env, i, ls, h), +at: {Fl.Val.at(e, j) == Some{v} : Maybe<&2, Fl.Val>}) ->
  Exp.holds(own9, Sl.Env.at(env, Nat.add(j, i)), Re.Tree.of(v), ls, h):
  match j at:
    case 0n at0:
      Fv.val.at.m(12n, Fl.Val, e, w => Fl.Val.at(w, 0n), v, w => Env.rel(own9, w, env, i, ls, h) -> Exp.holds(own9, Sl.Env.at(env, i), Re.Tree.of(v), ls, h), at0, {==},
        +u => +rest => +e0 => p => %K.some.inj(Fl.Val, u, v, e0) : Exp.holds(own9, Sl.Env.at(env, i), Re.Tree.of(_), ls, h); Me9.rel.at.fst(Exp.holds(own9, Sl.Env.at(env, i), Re.Tree.of(u), ls, h), Env.rel(own9, rest, env, 1n+i, ls, h), p))(rel)
    case 1n+(+p) at0:
      Fv.val.at.m(12n, Fl.Val, e, w => Fl.Val.at(w, 1n+p), v, w => Env.rel(own9, w, env, i, ls, h) -> Exp.holds(own9, Sl.Env.at(env, 1n+Nat.add(p, i)), Re.Tree.of(v), ls, h), at0, {==},
        +u => +rest => +e0 => q => %K.add.succ(p, i) : Exp.holds(own9, Sl.Env.at(env, _), Re.Tree.of(v), ls, h); rel.at.go(own9, p, rest, env, 1n+i, ls, h, v, Me9.rel.at.snd(Exp.holds(own9, Sl.Env.at(env, i), Re.Tree.of(u), ls, h), Env.rel(own9, rest, env, 1n+i, ls, h), q), e0))(rel)

def rel.at(+own9: Ow.Own, e: Fl.Val, j: Nat, +env: Sl.Env, +i: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +v: Fl.Val, rel: Env.rel(own9, e, env, i, ls, h), at: {Fl.Val.at(e, j) == Some{v} : Maybe<&2, Fl.Val>}) ->
  Exp.holds(own9, Sl.Env.at(env, Nat.add(j, i)), Re.Tree.of(v), ls, h):
  rel.at.go(own9, j, e, env, i, ls, h, v, rel, at)
