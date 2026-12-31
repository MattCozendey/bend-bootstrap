# lanes: a lane begins to work
# ============================
#
# Fresh and then Clean of ../../Machine/group.bend, as Enter does them for each lane but the first: whatever the work before left, the registers are those of lanes_clean.bend, Piece.space, whose
# S.Space.fit is fresh.fine there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_show.bend as Shw
import ./lanes_clean.bend as Cl
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc

# The places of a piece
# ---------------------

def old.is(+h: Nat, +s: Nat, +b: Nat) -> {Nat.add(h, Nat.add(s, b)) == Nat.add(Nat.add(h, s), b) : Nat}:
  Equal.sym(Nat, Nat.add(Nat.add(h, s), b), Nat.add(h, Nat.add(s, b)), K.add.assoc(h, s, b))

def lim.is(+r: Nat, +o: Nat, +q: Nat, +b: Nat, e: {Nat.add(r, q) == o : Nat}) -> {Nat.sub(Nat.add(o, b), r) == Nat.add(q, b) : Nat}:
  %e : {Nat.sub(Nat.add(_, b), r) == Nat.add(q, b) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(r, q), b), Nat.add(r, Nat.add(q, b)), K.add.assoc(r, q, b)) : {Nat.sub(_, r) == Nat.add(q, b) : Nat}
  K.sub.add(r, Nat.add(q, b))

# q: how many words of the piece are before the end of the room in its nursery of h words
def piece.is(+y: Rt.Layout, +k: Nat, +h: Nat, +q: Nat, +b: Nat, +j: Nat, +next: Nt.Wd, e: {Nat.add(Rt.Layout.spare(y), q) == Nat.add(h, Rt.Layout.start(y)) : Nat}) ->
  {Shw.Space.empty(k, Nat.add(Rt.Layout.start(y), b), Nat.add(q, b), Nat.add(Rt.Layout.start(y), b), Nat.add(Nat.add(h, Rt.Layout.start(y)), b), Nat.add(j, b), next) == Cl.Piece.space(y, k, h, b, j, next) : S.Space}:
  +s = Rt.Layout.start(y)
  %Equal.sym(Nat, Nat.add(h, Nat.add(s, b)), Nat.add(Nat.add(h, s), b), old.is(h, s, b)) :
    {Shw.Space.empty(k, Nat.add(s, b), Nat.add(q, b), Nat.add(s, b), Nat.add(Nat.add(h, s), b), Nat.add(j, b), next) == Shw.Space.empty(k, Nat.add(s, b), Nat.sub(_, Rt.Layout.spare(y)), Nat.add(s, b), _, Nat.add(j, b), next) : S.Space}
  %Equal.sym(Nat, Nat.sub(Nat.add(Nat.add(h, s), b), Rt.Layout.spare(y)), Nat.add(q, b), lim.is(Rt.Layout.spare(y), Nat.add(h, s), q, b, e)) :
    {Shw.Space.empty(k, Nat.add(s, b), Nat.add(q, b), Nat.add(s, b), Nat.add(Nat.add(h, s), b), Nat.add(j, b), next) == Shw.Space.empty(k, Nat.add(s, b), _, Nat.add(s, b), Nat.add(Nat.add(h, s), b), Nat.add(j, b), next) : S.Space}
  {==}

# Both
# ----

def rel.known(+lo: U32, +pc: U32, +rel: U32, +vs: List<&2, U32>, +r: Le.Room(vs)) -> {Le.Puts(Cc.Known(rel), Le.Puts(Fc.Known(lo, pc, rel), vs)) == Le.Puts(Fc.Known(lo, pc, rel), vs) : List<&2, U32>}:
  Le.selfs(Cc.Known(rel), Le.Puts(Fc.Known(lo, pc, rel), vs), (Le.knows(Fc.Known(lo, pc, rel), vs, G.Rel(), rel, r, {==}, {==}), Unit{}))

def Cleaned(+start: Nat, +lim: Nat, +old: Nat, +rel: U32) -> St.Stores():
  Cc.Cleaned(Cd.Low8(start), Cd.Low8(lim), Cd.Low8(old), rel)

# the buffers after Fresh, and after both
def Placed(+b: Nat, +pc: U32, +rel: U32, +e: U32, +bs: Mm.Buffers) -> Mm.Buffers:
  St.After(Fc.Freshed(Cd.Low8(b), pc, rel, e), bs)

def Begun(+y: Rt.Layout, +h: Nat, +q: Nat, +b: Nat, +pc: U32, +rel: U32, +e: U32, +bs: Mm.Buffers) -> Mm.Buffers:
  St.After(Cleaned(Nat.add(Rt.Layout.start(y), b), Nat.add(q, b), Nat.add(Nat.add(h, Rt.Layout.start(y)), b), rel), Placed(b, pc, rel, e, bs))

def idle.start(+n: Lr.Nums, +bs: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, h: Cc.Idle(n, bs, start, lim, base, old, end, next)) ->
  K.P2(Cc.Read(bs, G.Reg.start(), Cd.Low8(start)), K.P2(Cc.Read(bs, G.Reg.lim(), Cd.Low8(lim)), Cc.Read(bs, G.Reg.old(), Cd.Low8(old)))):
  (((a, _), ((b, _), (_, ((c, _), _)))), _) = h
  (a, (b, c))

# the run of Clean on what is idle, with any variables that know rel
def clean.idle(+n: Lr.Nums, +l: U32, +ws: List<&2, U32>, +bs: Mm.Buffers, +rel: U32, +start: Nat, +lim: Nat, +old: Nat, +r: Le.Room(ws), +t: St.There(Cleaned(start, lim, old, rel), bs), +c: {U32.is_le(64, U32.add(rel, G.At.copy())) == True{} : Bool},
  +f: {U32.is_le(64, U32.add(rel, G.At.follow())) == True{} : Bool}, h: K.P2(Cc.Read(bs, G.Reg.start(), Cd.Low8(start)), K.P2(Cc.Read(bs, G.Reg.lim(), Cd.Low8(lim)), Cc.Read(bs, G.Reg.old(), Cd.Low8(old))))) ->
  {Me.Code.run(G.Clean(), l, 0, 0, Le.Puts(Cc.Known(rel), ws), bs) == Some{Me.St{Le.Puts(Cc.Frozen.vars(Cd.Low8(old), Cc.Known(rel)), ws), St.After(Cleaned(start, lim, old, rel), bs)}} : Maybe<&2, Me.St>}:
  (h1, (h2, h3)) = h
  Cc.clean(l, ws, bs, rel, Cd.Low8(start), Cd.Low8(lim), Cd.Low8(old), r, t, h1, h2, h3, c, f)

# LAW: the first work of a lane in the epoch e, in the piece that starts at the word b: the code comes to the end, and the registers are those of a lane with no cell in this piece
def first(+n: Lr.Nums, +y: Rt.Layout, +l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +pc: U32, +rel: U32, +m: U32, +e: U32, +b: Nat, +k: Nat, +h: Nat, +q: Nat, +j: Nat, +next: Nt.Wd, +r: Le.Room(vs), +t: St.There(Fc.Freshed(Cd.Low8(b), pc, rel, e), bs),
  +u: St.There(Cleaned(Nat.add(Rt.Layout.start(y), b), Nat.add(q, b), Nat.add(Nat.add(h, Rt.Layout.start(y)), b), rel), Placed(b, pc, rel, e, bs)), hm: Cc.Read(bs, U32.add(rel, G.At.made()), m), he: Cc.Read(bs, U32.add(rel, G.At.epoch()), e),
  ne: {U32.is_eq(m, U32.add(e, 1)) == False{} : Bool}, +f86: {U32.is_le(64, U32.add(rel, G.At.made())) == True{} : Bool}, +c: {U32.is_le(64, U32.add(rel, G.At.copy())) == True{} : Bool}, +f: {U32.is_le(64, U32.add(rel, G.At.follow())) == True{} : Bool},
  z: Fc.Sizes(Rt.Layout.start(y), Nat.add(h, Rt.Layout.start(y)), q, j, pc), blank: Fc.Blank(n, bs, next), ek: {Cd.Low8(k) == Cc.Slack8() : U32}, eq: {Nat.add(Rt.Layout.spare(y), q) == Nat.add(h, Rt.Layout.start(y)) : Nat},
  lows: Cc.Lows(k, Nat.add(Rt.Layout.start(y), b), Nat.add(q, b), Nat.add(Rt.Layout.start(y), b), Nat.add(Nat.add(h, Rt.Layout.start(y)), b), Nat.add(j, b))) ->
  K.P2({Me.Code.run(G.Seq(G.Fresh(), G.Clean()), l, 0, 0, Le.Puts(Fc.Known(Cd.Low8(b), pc, rel), vs), bs) ==
      Some{Me.St{Le.Puts(Cc.Frozen.vars(Cd.Low8(Nat.add(Nat.add(h, Rt.Layout.start(y)), b)), Cc.Known(rel)), Le.Puts(Fc.Known(Cd.Low8(b), pc, rel), vs)), Begun(y, h, q, b, pc, rel, e, bs)}} : Maybe<&2, Me.St>},
    S.Space.at(n, Begun(y, h, q, b, pc, rel, e, bs), Cl.Piece.space(y, k, h, b, j, next))):
  +s = Rt.Layout.start(y)
  +o = Nat.add(h, s)
  +us = Fc.Known(Cd.Low8(b), pc, rel)
  +ws = Le.Puts(us, vs)
  +ds = Placed(b, pc, rel, e, bs)
  +id = Fc.fresh.idle(n, bs, pc, rel, e, b, s, o, q, j, next, t, f86, z, blank)
  (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Seq(G.Fresh(), G.Clean()), l, 0, 0, ws, bs), Me.Code.run(G.Clean(), l, 0, 0, ws, ds),
      Some{Me.St{Le.Puts(Cc.Frozen.vars(Cd.Low8(Nat.add(o, b)), Cc.Known(rel)), ws), Begun(y, h, q, b, pc, rel, e, bs)}},
      Ro.seq(1, G.Fresh(), Sh.Code.end{}, G.Clean(), l, ws, bs, ws, ds, {==}, Fc.fresh.first(l, vs, bs, Cd.Low8(b), pc, rel, m, e, r, t, hm, he, ne)),
      (%rel.known(Cd.Low8(b), pc, rel, vs, r) : {Me.Code.run(G.Clean(), l, 0, 0, _, ds) == Some{Me.St{Le.Puts(Cc.Frozen.vars(Cd.Low8(Nat.add(o, b)), Cc.Known(rel)), ws), Begun(y, h, q, b, pc, rel, e, bs)}} : Maybe<&2, Me.St>};
        clean.idle(n, l, ws, ds, rel, Nat.add(s, b), Nat.add(q, b), Nat.add(o, b), Le.room.puts(us, vs, r), u, c, f, idle.start(n, ds, Nat.add(s, b), Nat.add(q, b), Nat.add(s, b), Nat.add(o, b), Nat.add(j, b), next, id)))),
    (%piece.is(y, k, h, q, b, j, next, eq) : S.Space.at(n, Begun(y, h, q, b, pc, rel, e, bs), _);
      Cc.clean.space(n, ds, rel, k, Nat.add(s, b), Nat.add(q, b), Nat.add(s, b), Nat.add(o, b), Nat.add(j, b), next, u, c, f, ek, lows, id)))
