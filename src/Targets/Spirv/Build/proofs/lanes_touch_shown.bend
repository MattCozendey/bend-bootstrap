# What a lane finds shown is old, or it showed it itself
# ======================================================
#
# ./lanes_stay_mine.bend asks for the touches in a state in which no lane before this one had a turn (./lanes_null_chain.bend). A pass in which a lane decides shows no cell (Wy.Moved), so there the lane finds only what was shown before the dispatch,
# and what it showed in its own turns.
#
#   LEMMA shown   from Stand: what is shown now ends in what was shown before the first lane
#
# A lane from 1 on has no turn in a stop. This is not said by Ki.Turned, so the lemma leaves that case (Stop) to its user.

import Base
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as Cd
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_sees.bend as Se
import ./lanes_stay_kind.bend as Ki
import ./lanes_stay_ways.bend as Wy
import ./lanes_stay_one.bend as So
import ./lanes_null_chain.bend as Ch
import ./lanes_null_agree.bend as Ag
import ./lanes_stay_mine.bend as Mi

def Cells() -> Data:
  Maybe<&2, S.Cells>

def Spots() -> Data:
  List<&2, Gc.Spot>

# what ds shows ends in what cs shows
def Ends(+cs: S.Cells, +ds: S.Cells) -> Data:
  Hp.Ex(Spots(), js => {Se.Cells.shown(ds) == List.append(&2, Gc.Spot, js, Se.Cells.shown(cs)) : Spots()})

def More(c: Cells(), d: Cells()) -> Data:
  match c d:
    case Some{+cs} Some{+ds}:
      Ends(cs, ds)
    case _ _:
      Unit

def same(+cs: S.Cells, +ds: S.Cells, e: {Se.Cells.shown(ds) == Se.Cells.shown(cs) : Spots()}) -> Ends(cs, ds):
  (Nil{}, e)

def trans(+cs: S.Cells, +ds: S.Cells, +es: S.Cells, a: Ends(cs, ds), b: Ends(ds, es)) -> Ends(cs, es):
  match a b:
    case Tuple{+js, +p} Tuple{+ks, +q}:
      (List.append(&2, Gc.Spot, ks, js), Equal.trans(Spots(), Se.Cells.shown(es), List.append(&2, Gc.Spot, ks, Se.Cells.shown(ds)), List.append(&2, Gc.Spot, List.append(&2, Gc.Spot, ks, js), Se.Cells.shown(cs)), q,
        Equal.trans(Spots(), List.append(&2, Gc.Spot, ks, Se.Cells.shown(ds)), List.append(&2, Gc.Spot, ks, List.append(&2, Gc.Spot, js, Se.Cells.shown(cs))), List.append(&2, Gc.Spot, List.append(&2, Gc.Spot, ks, js), Se.Cells.shown(cs)),
          Equal.cong(Spots(), Spots(), r => List.append(&2, Gc.Spot, ks, r), Se.Cells.shown(ds), List.append(&2, Gc.Spot, js, Se.Cells.shown(cs)), p), Equal.sym(Spots(), List.append(&2, Gc.Spot, List.append(&2, Gc.Spot, ks, js), Se.Cells.shown(cs)), List.append(&2, Gc.Spot, ks, List.append(&2, Gc.Spot, js, Se.Cells.shown(cs))), K.app.assoc(Gc.Spot, ks, js, Se.Cells.shown(cs))))))

# One pass
# --------

# from cells there are always cells
def On(c: Cells(), d: Cells()) -> Data:
  match c d:
    case Some{+cs} Some{+ds}:
      Ends(cs, ds)
    case Some{_} None{}:
      Empty
    case None{} _:
      Unit

def moved(c: Cells(), d: Cells(), +h: L.Here, +u: Mm.Buffers, m: Wy.Moved(c, d, h, u)) -> On(c, d):
  match c d m:
    case Some{+cs} Some{+ds} Tuple{_, e}:
      same(cs, ds, e)
    case Some{_} None{} m:
      m
    case None{} _ _:
      Unit{}

def on.trans(c: Cells(), d: Cells(), e: Cells(), a: On(c, d), b: On(d, e)) -> On(c, e):
  match c d e a b:
    case Some{+cs} Some{+ds} Some{+es} a b:
      trans(cs, ds, es, a, b)
    case Some{_} Some{_} None{} _ b:
      b
    case Some{+cs} None{} +e a _:
      Empty.absurd(On(Some{cs}, e), a)
    case None{} _ _ _ _:
      Unit{}

# The lanes before this one
# -------------------------

def began(+h: L.Here, +w: Cells(), +y: Me.St, +u: Me.St, +c: Cells(), b: Ch.Began(h, w, y, u, c)) -> On(w, c):
  match b:
    case Tuple{_, Tuple{_, m}}:
      moved(w, c, h, N.Now(L.Here.l(h), L.Here.two(h), L.Here.bs(h)), m)

def did(+h: L.Here, +w: Cells(), +v: Cells(), +b: S.All, +i: N.Far, +n: Mm.Buffers, d: Ch.Did(h, w, v, b, i, n)) -> On(w, v):
  match d:
    case Tuple{+y, Tuple{+u, Tuple{+c, Tuple{bg, Tuple{+p, Tuple{+z, Tuple{_, Tuple{Tuple{m, _}, _}}}}}}}}:
      on.trans(w, c, v, began(h, w, y, u, c, bg), moved(c, v, h, Cd.St.bs(u), m))

def on.same(c: Cells()) -> On(c, c):
  match c:
    case Some{+cs}:
      same(cs, cs, {==})
    case None{}:
      Unit{}

# LEMMA. No lane before this one showed a cell
def chain(k: Nat, +h0: L.Here, +c0: Cells(), +h: L.Here, +w: Cells(), c: Ch.Chain(k, h0, c0, h, w)) -> On(c0, w):
  match k c:
    case 0n Tuple{_, e}:
      %Equal.sym(Cells(), w, c0, e) : On(c0, _)
      on.same(c0)
    case 1n+p Tuple{+g, Tuple{+v, Tuple{+b, Tuple{+i, Tuple{+n, Tuple{Tuple{_, Tuple{_, d}}, r}}}}}}:
      on.trans(c0, v, w, chain(p, h0, c0, g, v, r), did(g, v, w, b, i, n, d))

# The turns of the lane
# ---------------------

def cells.step(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Spots(), cs: S.Cells, ds: S.Cells, s: Re.Cells.step(y, l, rs, gone, cs, ds)) -> Ends(cs, ds):
  match cs ds s:
    case S.Cells{+m, +shown, +notes, +ss} S.Cells{+m2, +shown2, +notes2, +ss2} Tuple{_, Tuple{Tuple{Tuple{+js, Tuple{e, _}}, _}, _}}:
      (js, e)

def steps(ms: List<&2, S.Cells>, +h: L.Here, +cs: S.Cells, +ds: S.Cells, s: Ki.Steps(ms, h, cs, ds)) -> Ends(cs, ds):
  match ms s:
    case Nil{} Tuple{+rs, Tuple{s, _}}:
      cells.step(N.Prog.layout(Ki.Prog(h)), L.Here.l(h), rs, Nil{}, cs, ds, s)
    case Con{+m, rest} Tuple{Tuple{+rs, Tuple{s, _}}, more}:
      trans(cs, m, ds, cells.step(N.Prog.layout(Ki.Prog(h)), L.Here.l(h), rs, Nil{}, cs, m, s), steps(rest, h, m, ds, more))

def turned(c: Cells(), d: Cells(), +h: L.Here, +u: Mm.Buffers, t: Ki.Turned(c, d, h, u)) -> More(c, d):
  match c d t:
    case Some{+cs} Some{+ds} Inl{Tuple{+rs, Tuple{+gone, Tuple{s, _}}}}:
      cells.step(N.Prog.layout(Ki.Prog(h)), L.Here.l(h), rs, gone, cs, ds, s)
    case Some{+cs} Some{+ds} Inr{Tuple{+ms, s}}:
      steps(ms, h, cs, ds, s)
    case Some{_} None{} _:
      Unit{}
    case None{} _ _:
      Unit{}

def weaken(c: Cells(), d: Cells(), o: On(c, d)) -> More(c, d):
  match c d o:
    case Some{_} Some{_} o:
      o
    case Some{_} None{} _:
      Unit{}
    case None{} _ _:
      Unit{}

def link(+e: Bool, +h: L.Here, +c: Cells(), +a: S.All, +u: Mm.Buffers, +d: Cells(), +b: S.All, k: Mi.Link(e, h, c, a, u, d, b)) -> More(c, d):
  match k:
    case Inl{Tuple{m, _}}:
      weaken(c, d, moved(c, d, h, u, m))
    case Inr{Tuple{t, _}}:
      turned(c, d, h, u, t)

# the lane was in a stop on its way
def Stop(+h: L.Here) -> Data:
  Hp.Ex(N.Far, i => Hp.Ex(S.All, a => Hp.Ex(Mm.Buffers, u => Ki.With(None{}, h, i, a, u))))

def Seen(+h: L.Here, +c: Cells(), +d: Cells()) -> Data:
  Gc.Alt(More(c, d), Stop(h))

def same.more(c: Cells()) -> More(c, c):
  match c:
    case Some{+cs}:
      same(cs, cs, {==})
    case None{}:
      Unit{}

def over(c: Cells(), +m: S.Cells, d: Cells(), +h: L.Here, a: Seen(h, c, Some{m}), b: More(Some{m}, d)) -> Seen(h, c, d):
  match c d a b:
    case _ _ Inr{s} _:
      Inr{s}
    case Some{+cs} Some{+ds} Inl{a} b:
      Inl{trans(cs, m, ds, a, b)}
    case Some{_} None{} Inl{_} _:
      Inl{Unit{}}
    case None{} _ Inl{_} _:
      Inl{Unit{}}

def none(c: Cells(), d: Cells(), +h: L.Here, e: {c == None{} : Cells()}) -> Seen(h, c, d):
  %Equal.sym(Cells(), c, None{}, e) : Seen(h, _, d)
  Inl{Unit{}}

# one more link, from the cells m
def next(p: Nat, m: Cells(), +h: L.Here, +c: Cells(), +d: Cells(), +g: S.All, +z: Mm.Buffers, o: Mi.On(p, h, m, g, z), e: {Nat.is_eq(p, 0n) == True{} : Bool} -> {c == m : Cells()}, a: Seen(h, c, m), b: More(m, d)) -> Seen(h, c, d):
  match p m o:
    case _ Some{+m} _:
      over(c, m, d, h, a, b)
    case 0n None{} _:
      none(c, d, h, e({==}))
    case 1n+_ None{} Tuple{_, Tuple{+i, w}}:
      Inr{(i, (g, (z, w)))}

def first(p: Nat, +h: L.Here, +c: Cells(), +a: S.All, +u: Mm.Buffers, +m: Cells(), +g: S.All, +z: Mm.Buffers, l: Mi.Links(p, True{}, h, c, a, u, m, g, z), e: {Nat.is_eq(p, 0n) == True{} : Bool}) -> {c == m : Cells()}:
  match p l e:
    case 0n Tuple{q, _} _:
      q
    case 1n+_ _ e:
      K.ff({c == m : Cells()}, e)

# LEMMA
def links(k: Nat, +e: Bool, +h: L.Here, +c: Cells(), +a: S.All, +u: Mm.Buffers, +d: Cells(), +b: S.All, +v: Mm.Buffers, l: Mi.Links(k, e, h, c, a, u, d, b, v)) -> Seen(h, c, d):
  match k l:
    case 0n Tuple{q, _}:
      %q : Seen(h, c, _)
      Inl{same.more(c)}
    case 1n++p Tuple{+m, Tuple{+g, Tuple{+z, Tuple{Tuple{+ls, o}, li}}}}:
      next(p, m, h, c, d, g, z, o, q => first(p, h, c, a, u, m, g, z, ls, q), links(p, True{}, h, c, a, u, m, g, z, ls), link(e, h, m, g, z, d, b, li))

def joined(c0: Cells(), c: Cells(), d: Cells(), +h: L.Here, a: On(c0, c), b: Seen(h, c, d)) -> Seen(h, c0, d):
  match c0 c d a b:
    case _ _ _ _ Inr{s}:
      Inr{s}
    case Some{+cs} Some{+ds} Some{+es} a Inl{b}:
      Inl{trans(cs, ds, es, a, b)}
    case Some{_} None{} Some{_} a Inl{_}:
      Empty.absurd(Seen(h, c0, d), a)
    case Some{_} _ None{} _ Inl{_}:
      Inl{Unit{}}
    case None{} _ _ _ Inl{_}:
      Inl{Unit{}}

# LAW. What the lane finds shown ends in what was shown before the first lane, or the lane was in a stop on its way
def shown(+e: Bool, -Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +u: Me.St, +c: Cells(), +a: S.All, +i: N.Far, s: Mi.Stand(e, Of, h0, c0, ds, h, w, zs, u, c, a, i)) -> Seen(h, c0, c):
  match s:
    case Tuple{Tuple{_, Tuple{Tuple{Tuple{_, ch}, _}, _}}, Tuple{_, Tuple{+y, Tuple{+z, Tuple{+d, Tuple{bg, Tuple{+k, ls}}}}}}}:
      joined(c0, d, c, h, on.trans(c0, w, d, chain(L.Here.l(h), h0, c0, h, w, ch), began(h, w, y, z, d, bg)), links(k, e, h, d, L.Here.a(h), Cd.St.bs(z), c, a, Cd.St.bs(u), ls))
