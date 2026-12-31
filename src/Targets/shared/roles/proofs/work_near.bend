# roles: how many stretches a step of a helper has
# ================================================
#
# Near of steps.bend says how far a helper is in its step. Left is more than the number of stretches that can follow, when each call ends
# in fewer than y steps of Flow.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Sm
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Program/impl.bend as Pg
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ./call_spec.bend as C
import ./state.bend as Sa
import ./value_flow.bend as Vf
import ./steps.bend as Sp

# The measure
# -----------

def After(+y: Nat, k: Nat, i: Nat) -> Nat:
  match k:
    case 0n: 2n+Nat.sub(y, i)
    case 1n: 1n
    case 2n+_: 0n

def Left(+y: Nat, a: Sp.Near) -> Nat:
  match a:
    case Sp.Near{q, k, i}: Nat.add(Nat.mul(q, 3n+y), After(y, k, i))

# the call that runs is not past its end
def Within(+y: Nat, a: Sp.Near) -> Data:
  match a:
    case Sp.Near{_, 0n, i}: Gc.Lt(i, y)
    case Sp.Near{_, 1n+_, _}: Unit

# the places that a chain has
def Plain(a: Sp.Near) -> Data:
  match a:
    case Sp.Near{_, 0n, _}: Unit
    case Sp.Near{_, 1n, i}: {i == 0n : Nat}
    case Sp.Near{_, 2n, i}: {i == 0n : Nat}
    case Sp.Near{_, 3n+_, _}: Empty

def plain.of(+q: Nat, l: Nat, +j: Nat, p: Plain(Sp.Near{q, l, j})) -> Plain(Sp.Near{0n, l, j}):
  match l p:
    case 0n _: Unit{}
    case 1n e: e
    case 2n e: e
    case 3n+_ e: e

def within.of(+q: Nat, k: Nat, +i: Nat, +y: Nat, w: Within(y, Sp.Near{q, k, i})) -> Within(y, Sp.Near{0n, k, i}):
  match k w:
    case 0n h: h
    case 1n+_ _: Unit{}

def sub.less(y: Nat, i: Nat, j: Nat, hy: Gc.Lt(i, y), hj: Gc.Lt(i, j)) -> Gc.Le(1n+Nat.sub(y, j), Nat.sub(y, i)):
  match y i j hy hj:
    case 0n +i1 +j1 h _: K.lt.zero(Gc.Le(1n+Nat.sub(0n, j1), Nat.sub(0n, i1)), i1, h)
    case 1n+(+p) 0n 0n _ h: K.lt.zero(Gc.Le(1n+Nat.sub(1n+p, 0n), Nat.sub(1n+p, 0n)), 0n, h)
    case 1n+(+p) 0n 1n+(+q) _ _: K.sub.le(p, q)
    case 1n+(+p) 1n+(+i1) 0n _ h: K.lt.zero(Gc.Le(1n+Nat.sub(1n+p, 0n), Nat.sub(1n+p, 1n+i1)), 1n+i1, h)
    case 1n+(+p) 1n+(+i1) 1n+(+q) h g: sub.less(p, i1, q, h, g)

def kind.most(+y: Nat, k: Nat, +i: Nat) -> Gc.Le(After(y, k, i), 2n+y):
  match k:
    case 0n: K.sub.le(y, i)
    case 1n: {==}
    case 2n+_: {==}

def two.no(-G: Type, +x: Nat, h: Gc.Lt(2n+x, 2n)) -> G:
  K.lt.zero(G, x, h)

def nat.lt.zero(-G: Type, +i: Nat, +j: Nat, +e: {j == 0n : Nat}, +h: Gc.Lt(i, j)) -> G:
  K.lt.zero(G, i, (%e : Gc.Lt(i, _); h))

# the same call, or none: a later kind has less left
def kind.less(+y: Nat, k: Nat, l: Nat, +i: Nat, +j: Nat, +p: Plain(Sp.Near{0n, l, j}), h: Gc.Lt(k, l)) -> Gc.Le(1n+After(y, l, j), After(y, k, i)):
  match k l p h:
    case +k1 0n _ h1: K.lt.zero(Gc.Le(1n+After(y, 0n, j), After(y, k1, i)), k1, h1)
    case 0n 1n _ _: K.le.add(2n, Nat.sub(y, i))
    case 0n 2n _ _: {==}
    case 1n 1n _ h1: K.ff(Gc.Le(2n, 1n), h1)
    case 1n 2n _ _: {==}
    case 2n+(+x) 1n _ h1: K.lt.zero(Gc.Le(2n, 0n), 1n+x, h1)
    case 2n+(+x) 2n _ h1: K.lt.zero(Gc.Le(1n, 0n), x, h1)
    case 0n 3n+(+x) p1 _: Empty.absurd(Gc.Le(1n, 2n+Nat.sub(y, i)), p1)
    case 1n 3n+(+x) p1 _: Empty.absurd(Gc.Le(1n, 1n), p1)
    case 2n+(+z) 3n+(+x) p1 _: Empty.absurd(Gc.Le(1n, 0n), p1)

def step.less(+y: Nat, k: Nat, +i: Nat, +j: Nat, w: Within(y, Sp.Near{0n, k, i}), +p: Plain(Sp.Near{0n, k, j}), +h: Gc.Lt(i, j)) -> Gc.Le(1n+After(y, k, j), After(y, k, i)):
  match k w p:
    case 0n w1 _: sub.less(y, i, j, w1, h)
    case 1n _ +e: nat.lt.zero(Gc.Le(2n, 1n), i, j, e, h)
    case 2n _ +e: nat.lt.zero(Gc.Le(1n, 0n), i, j, e, h)
    case 3n+_ _ e: Empty.absurd(Gc.Le(1n, 0n), e)

def mul.up(+a: Nat, +b: Nat, +c: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(a, c), Nat.mul(b, c)):
  %K.le.sub(a, b, h) : Gc.Le(Nat.mul(a, c), Nat.mul(_, c))
  %Equal.sym(Nat, Nat.mul(Nat.add(a, Nat.sub(b, a)), c), Nat.add(Nat.mul(a, c), Nat.mul(Nat.sub(b, a), c)), L.mul.add(a, Nat.sub(b, a), c)) : Gc.Le(Nat.mul(a, c), _)
  K.le.add(Nat.mul(a, c), Nat.mul(Nat.sub(b, a), c))

# fewer calls wait
def call.less(+y: Nat, +q: Nat, +p: Nat, +x: Nat, +z: Nat, +hx: Gc.Le(x, 2n+y), +h: Gc.Lt(p, q)) -> Gc.Le(1n+Nat.add(Nat.mul(p, 3n+y), x), Nat.add(Nat.mul(q, 3n+y), z)):
  +m = {mul.up(1n+p, q, 3n+y, K.lt.le(p, q, h)) : Gc.Le(Nat.add(3n+y, Nat.mul(p, 3n+y)), Nat.mul(q, 3n+y))}
  L.lin([Nat.mul(p, 3n+y), x, Nat.mul(q, 3n+y), z, y], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.V{3n}}, [L.F{L.V{1n}, L.P{L.C{2n}, L.V{4n}}}, L.F{L.P{L.P{L.C{3n}, L.V{4n}}, L.V{0n}}, L.V{2n}}], (hx, (m, Unit{})), {==})

def add.less(+m: Nat, +x: Nat, +z: Nat, +h: Gc.Le(1n+x, z)) -> Gc.Le(1n+Nat.add(m, x), Nat.add(m, z)):
  L.lin([m, x, z], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}], (h, Unit{}), {==})

# FACT: a stretch leaves fewer of them
def left.less(+y: Nat, a: Sp.Near, b: Sp.Near, w: Within(y, a), +p: Plain(b), h: Sp.Near.less(a, b)) -> Gc.Le(1n+Left(y, b), Left(y, a)):
  match a b w p h:
    case Sp.Near{+q, +k, +i} Sp.Near{+u, +l, +j} _ +p1 Inl{+lt}: call.less(y, q, u, After(y, l, j), After(y, k, i), kind.most(y, l, j), lt)
    case Sp.Near{+q, +k, +i} Sp.Near{+u, +l, +j} _ +p1 Inr{Tuple{+e, Inl{lt}}}:
      %e : Gc.Le(1n+Nat.add(Nat.mul(_, 3n+y), After(y, l, j)), Nat.add(Nat.mul(q, 3n+y), After(y, k, i)))
      add.less(Nat.mul(q, 3n+y), After(y, l, j), After(y, k, i), kind.less(y, k, l, i, j, plain.of(u, l, j, p1), lt))
    case Sp.Near{+q, +k, +i} Sp.Near{+u, +l, +j} +w1 +p1 Inr{Tuple{+e, Inr{Tuple{+ek, +lt}}}}:
      %e : Gc.Le(1n+Nat.add(Nat.mul(_, 3n+y), After(y, l, j)), Nat.add(Nat.mul(q, 3n+y), After(y, k, i)))
      %ek : Gc.Le(1n+Nat.add(Nat.mul(q, 3n+y), After(y, _, j)), Nat.add(Nat.mul(q, 3n+y), After(y, k, i)))
      add.less(Nat.mul(q, 3n+y), After(y, k, j), After(y, k, i), step.less(y, k, i, j, within.of(q, k, i, y, w1), (%Equal.sym(Nat, k, l, ek) : Plain(Sp.Near{0n, _, j}); plain.of(u, l, j, p1)), lt))

# FACT: from a call that runs to the end, also when the call does not go on
def last.less(+y: Nat, +q: Nat, +i: Nat, +u: Nat, h: Sp.Near.less(Sp.Near{q, 0n, i}, Sp.Near{u, 2n, 0n})) -> Gc.Le(1n+Left(y, Sp.Near{u, 2n, 0n}), Left(y, Sp.Near{q, 0n, i})):
  match h:
    case Inl{+lt}: call.less(y, q, u, After(y, 2n, 0n), After(y, 0n, i), kind.most(y, 2n, 0n), lt)
    case Inr{Tuple{+e, Inl{+lt}}}:
      %e : Gc.Le(1n+Nat.add(Nat.mul(_, 3n+y), After(y, 2n, 0n)), Nat.add(Nat.mul(q, 3n+y), After(y, 0n, i)))
      add.less(Nat.mul(q, 3n+y), After(y, 2n, 0n), After(y, 0n, i), kind.less(y, 0n, 2n, i, 0n, {==}, lt))
    case Inr{Tuple{_, Inr{Tuple{+ek, _}}}}: K.ff(Gc.Le(1n+Left(y, Sp.Near{u, 2n, 0n}), Left(y, Sp.Near{q, 0n, i})), Equal.sym(Bool, True{}, False{}, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 2n, ek)))

# Steps
# -----

# so many steps are enough, when each stretch takes at most b
def Most(+y: Nat, +b: Nat, +a: Sp.Near) -> Nat:
  Nat.mul(1n+Left(y, a), b)

# FACT: when they are not enough after a stretch, they were not before it
def most.back(+y: Nat, +b: Nat, +a: Sp.Near, +c: Sp.Near, +n: Nat, +m: Nat, +le: Gc.Le(1n+Left(y, c), Left(y, a)), +fuel: Gc.Le(n, Nat.add(b, m)), +h: Gc.Lt(m, Most(y, b, c))) -> Gc.Lt(n, Most(y, b, a)):
  +u = {mul.up(1n+Left(y, c), Left(y, a), b, le) : Gc.Le(Most(y, b, c), Nat.mul(Left(y, a), b))}
  K.le.lt(n, Most(y, b, a), L.lin([n, b, m, Most(y, b, c), Nat.mul(Left(y, a), b)], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.V{4n}}, [L.F{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}], (fuel, (K.lt.le(m, Most(y, b, c), h), (u, Unit{}))), {==}))

# the first stretch has them
def most.first(+y: Nat, +b: Nat, +a: Sp.Near, +n: Nat, +h: Gc.Lt(n, b)) -> Gc.Lt(n, Most(y, b, a)):
  K.lt.le.lt(n, b, Most(y, b, a), h, K.le.add(b, Nat.mul(Left(y, a), b)))

# Calls that end
# --------------

# the call of the levels vs, whose cut is g, at its start
def Start(+bs: List<&2, Fl.Block>, +g: Nt.Fn, +vs: Fl.Val) -> Fl.Step:
  Fl.Step.app(bs, False{}, Fl.Val.fun{g, vs}, Fl.Val.nullary(Pg.Program.name.nil()), [Sa.Hook.frame()])

def Over(+bs: List<&2, Fl.Block>, +z: Nat, +g: Nt.Fn, +vs: Fl.Val) -> Data:
  {Sp.Step.is_next(Fl.State.run(z, bs, Start(bs, g, vs))) == False{} : Bool}

# with each cut that the call o has, it ends in z steps
def Cuts.end(cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, +f: Nt.Fn, +vs: Fl.Val) -> Data:
  match cs:
    case Nil{}: Unit
    case Con{Cu.Cut{+h, +n, _, Fl.Block{+u, _, _, _}}, rest}: Gc.And(Gc.Alt({Nt.Fn.is_eq(h, f) && Nat.is_eq(Nat.sub(n, 1n), Fl.Val.length(vs)) == False{} : Bool}, Over(bs, z, u, vs)), Cuts.end(rest, bs, z, f, vs))

def Works.end(us: Ro.Table(Pa.Offer), +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat) -> Data:
  match us:
    case Nil{}: Unit
    case Con{Ro.Row{_, Pa.Offer{+f, +vs, _}}, rest}: Gc.And(Cuts.end(cs, bs, z, f, vs), Works.end(rest, cs, bs, z))

def Offer.end(o: Pa.Offer, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat) -> Data:
  match o:
    case Pa.Offer{+f, +vs, _}: Cuts.end(cs, bs, z, f, vs)

def works.end.if(b: Bool, +o1: Pa.Offer, +rest: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, +h: Offer.end(o1, cs, bs, z), +e: {Bool.pick(Maybe<&2, Pa.Offer>, b, Some{o1}, Ro.Table.get(~Pa.Offer, rest, k)) == Some{o} : Maybe<&2, Pa.Offer>},
  more: {Ro.Table.get(~Pa.Offer, rest, k) == Some{o} : Maybe<&2, Pa.Offer>} -> Offer.end(o, cs, bs, z)) -> Offer.end(o, cs, bs, z):
  match b e:
    case True{} +e1:
      %K.some.inj(Pa.Offer, o1, o, e1) : Offer.end(_, cs, bs, z)
      h
    case False{} e1: more(e1)

def works.end.at(us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, h: Works.end(us, cs, bs, z), +e: {Ro.Table.get(~Pa.Offer, us, k) == Some{o} : Maybe<&2, Pa.Offer>}) -> Offer.end(o, cs, bs, z):
  match us h e:
    case Nil{} _ e1: K.none.some(Pa.Offer, Offer.end(o, cs, bs, z), o, e1)
    case Con{Ro.Row{+j, Pa.Offer{+f, +vs, +hs}}, +rest} Tuple{+a, +more} +e1: works.end.if(U32.is_eq(j, k), Pa.Offer{f, vs, hs}, rest, k, o, cs, bs, z, a, e1, g => works.end.at(rest, k, o, cs, bs, z, more, g))

def cuts.end.at(cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, +f: Nt.Fn, +g: Nt.Fn, +vs: Fl.Val, h: C.Cuts.has(cs, f, g, Fl.Val.length(vs)), x: Cuts.end(cs, bs, z, f, vs)) -> Over(bs, z, g, vs):
  match cs h x:
    case Nil{} h1 _: Empty.absurd(Over(bs, z, g, vs), h1)
    case Con{Cu.Cut{+h0, +n, _, Fl.Block{+u, _, _, _}}, +rest} Inl{Tuple{+e1, Tuple{+e2, +e3}}} Tuple{Inl{+no}, _}:
      K.ff(Over(bs, z, g, vs), Equal.trans(Bool, False{}, Nt.Fn.is_eq(h0, f) && Nat.is_eq(Nat.sub(n, 1n), Fl.Val.length(vs)), True{}, Equal.sym(Bool, Nt.Fn.is_eq(h0, f) && Nat.is_eq(Nat.sub(n, 1n), Fl.Val.length(vs)), False{}, no),
        K.and.i(Nt.Fn.is_eq(h0, f), Nat.is_eq(Nat.sub(n, 1n), Fl.Val.length(vs)), (%e1 : {Nt.Fn.is_eq(h0, _) == True{} : Bool}; Sm.fn.refl(h0)), (%e3 : {Nat.is_eq(Nat.sub(n, 1n), _) == True{} : Bool}; K.eq.refl(Nat.sub(n, 1n))))))
    case Con{Cu.Cut{+h0, +n, _, Fl.Block{+u, _, _, _}}, +rest} Inl{Tuple{+e1, Tuple{+e2, +e3}}} Tuple{Inr{+yes}, _}: (%e2 : Over(bs, z, _, vs); yes)
    case Con{Cu.Cut{+h0, +n, _, Fl.Block{+u, _, _, _}}, +rest} Inr{h1} Tuple{_, more}: cuts.end.at(rest, bs, z, f, g, vs, h1, more)

# a run that ended stays where it is
def stays(j: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +h: {Sp.Step.is_next(s) == False{} : Bool}) -> {Sp.Step.is_next(Fl.State.run(j, bs, s)) == False{} : Bool}:
  match j s h:
    case +j1 Fl.Step.next{+t} h1: K.ft({Sp.Step.is_next(Fl.State.run(j1, bs, Fl.Step.next{t})) == False{} : Bool}, h1)
    case 0n Fl.Step.done{_} _: {==}
    case 0n Fl.Step.stuck{} _: {==}
    case 0n Fl.Step.wrong{} _: {==}
    case 1n+_ Fl.Step.done{_} _: {==}
    case 1n+_ Fl.Step.stuck{} _: {==}
    case 1n+_ Fl.Step.wrong{} _: {==}

# FACT: a run that goes on after i steps, and not after z, has i < z
def early(b: Bool, +i: Nat, +z: Nat, +bs: List<&2, Fl.Block>, +s: Fl.Step, +t: Fl.Step, +e: {Nat.is_lt(i, z) == b : Bool}, +at: {Fl.State.run(i, bs, s) == t : Fl.Step}, +go: {Sp.Step.is_next(t) == True{} : Bool}, +end: {Sp.Step.is_next(Fl.State.run(z, bs, s)) == False{} : Bool}) -> Gc.Lt(i, z):
  match b e:
    case True{} e1: e1
    case False{} +e1:
      +l = {K.lt.not(i, z, e1) : Gc.Le(z, i)}
      +r = {Fl.State.run(z, bs, s) : Fl.Step}
      +q = {Vf.run.on(z, i, bs, s, r, l, {==}) : {Fl.State.run(i, bs, s) == Fl.State.run(Nat.sub(i, z), bs, r) : Fl.Step}}
      +no = {(%Equal.sym(Fl.Step, Fl.State.run(i, bs, s), Fl.State.run(Nat.sub(i, z), bs, r), q) : {Sp.Step.is_next(_) == False{} : Bool}; stays(Nat.sub(i, z), bs, r, end)) : {Sp.Step.is_next(Fl.State.run(i, bs, s)) == False{} : Bool}}
      K.ft(Gc.Lt(i, z), Equal.trans(Bool, True{}, Sp.Step.is_next(t), False{}, Equal.sym(Bool, Sp.Step.is_next(t), True{}, go), (%at : {Sp.Step.is_next(_) == False{} : Bool}; no)))

# FACT: so the call of a helper that goes on in Flow is before its end
def job.early(o: Pa.Offer, +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, +i: Nat, +c: Ss.Call, x: Offer.end(o, cs, bs, z), h: Sa.Job.at(cs, bs, o, i, c), +go: {Sp.Step.is_next(Ss.Call.step(bs, c)) == True{} : Bool}) -> Gc.Lt(i, z):
  match o x h:
    case Pa.Offer{+f, +vs, _} x1 Tuple{+g, Tuple{has, +at}}: early(Nat.is_lt(i, z), i, z, bs, Start(bs, g, vs), Ss.Call.step(bs, c), {==}, at, go, cuts.end.at(cs, bs, z, f, g, vs, has, x1))

def jobs.early(+us: Ro.Table(Pa.Offer), +cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +z: Nat, +k: U32, +i: Nat, +c: Ss.Call, +x: Works.end(us, cs, bs, z), h: Sa.Jobs.at(cs, bs, us, k, i, c), +go: {Sp.Step.is_next(Ss.Call.step(bs, c)) == True{} : Bool}) -> Gc.Lt(i, z):
  (+o, (+e, (j, _))) = h
  job.early(o, cs, bs, z, i, c, works.end.at(us, k, o, cs, bs, z, x, e), j, go)
