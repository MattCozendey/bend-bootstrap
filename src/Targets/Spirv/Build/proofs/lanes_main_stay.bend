# A dispatch keeps what the lanes stand for, with one law in place of two
# ========================================================================
#
# lanes_main_proof.bend takes from the lanes alone that they never race (M.Apart.law) and that each ends (M.Alone.law), all from the buffers of the start. But the laws of a lane speak of the buffers that the lanes before it left. Lane.law says
# that the lanes end one after the other. So only one thing is needed besides it, Stay.law: in that order each lane stays in what one deal of the start gives it. Then ../../Machine/proofs/together_seq.bend gives both.
#
# What Stay.law asks of a lane: a cell that an earlier lane shows in this dispatch is in the part of that lane in the deal of the start. So a later lane must not touch it: it reaches only what its own task and the records of the other bank
# name, and these are from the time before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_law.bend as Tl
import ./lanes_main.bend as M
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/together_seq.bend as Sq
import ./lanes_main_proof.bend as Mp

# The law
# -------

def Then(m: Maybe<&2, Me.St>, Q: Me.St -> Data) -> Data:
  match m:
    case Some{+x}:
      Q(x)
    case None{}:
      Unit

# the lanes from l on, w of them, one after the other from the buffers u: each stays in what the deal gives it, as long as the lanes before it ended
def Stays(w: Nat, +l: Nat, +d: M.Disp, +ds: D.Deals(), +u: Mm.Buffers) -> Data:
  match w:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Zo.Inside(T.Touched(G.Group.shader(), M.Vars(d), M.Disp.k(d), Gr.U(l), u), D.Zones(l, ds)), Then(M.Run(d, l, u), x => Stays(p, 1n+l, d, ds, T.St.buffers(x))))

# One after the other
# -------------------

def Seq(+w: Nat, +l: Nat, +d: M.Disp, +ds: D.Deals(), +u: Mm.Buffers) -> Data:
  Sq.Seq(w, l, G.Group.shader(), M.Vars(d), M.Disp.k(d), ds, u)

def Next(+p: Nat, +l: Nat, +d: M.Disp, m: Maybe<&2, Me.St>) -> Maybe<&2, Mm.Buffers>:
  Maybe.bind(&2, Me.St, Mm.Buffers, m, x => Mp.Runs(p, 1n+l, d, T.St.buffers(x)))

def seq.if(m: Maybe<&2, Me.St>, +p: Nat, +l: Nat, +d: M.Disp, +ds: D.Deals(), +u: Mm.Buffers, +z: Mm.Buffers, i: Zo.Inside(T.Touched(G.Group.shader(), M.Vars(d), M.Disp.k(d), Gr.U(l), u), D.Zones(l, ds)), e: {M.Run(d, l, u) == m : Maybe<&2, Me.St>},
  h: {Next(p, l, d, m) == Some{z} : Maybe<&2, Mm.Buffers>}, y: Then(m, x => Stays(p, 1n+l, d, ds, T.St.buffers(x))), go: @+v: Mm.Buffers -> {Mp.Runs(p, 1n+l, d, v) == Some{z} : Maybe<&2, Mm.Buffers>} -> Stays(p, 1n+l, d, ds, v) -> Seq(p, 1n+l, d, ds, v)) -> Seq(1n+p, l, d, ds, u):
  match m e h y:
    case Some{+x} g r s:
      (x, (g, (i, go(T.St.buffers(x))(r)(s))))
    case None{} _ r _:
      K.none.some(Mm.Buffers, Seq(1n+p, l, d, ds, u), z, r)

# LEMMA: lanes that stay in the deal, and come to the end, end and stay in it
def seq(w: Nat, +l: Nat, +d: M.Disp, +ds: D.Deals(), +u: Mm.Buffers, +z: Mm.Buffers, r: {Mp.Runs(w, l, d, u) == Some{z} : Maybe<&2, Mm.Buffers>}, s: Stays(w, l, d, ds, u)) -> Seq(w, l, d, ds, u):
  match w r s:
    case 0n _ _:
      Unit{}
    case 1n++p e Tuple{i, y}:
      seq.if(M.Run(d, l, u), p, l, d, ds, u, z, i, {==}, e, y, v => r2 => s2 => seq(p, 1n+l, d, ds, v, z, r2, s2))

# What M1 asks
# ------------

# as Mp.stands, with the fact that each lane ends alone
def stands(n: Nat, +l: Nat, ls: Od.Lanes(), +d: M.Disp, +c: Ln.Code, +r: Nat, +bs: Mm.Buffers, a: Sq.Alone(n, l, G.Group.shader(), M.Vars(d), M.Disp.k(d), bs), m: M.Module.go(n, l, ls, d, c, r, bs)) -> Mp.Stands(n, l, ls, d, c, r, bs):
  match n ls a m:
    case 0n Nil{} _ _:
      (Unit{}, Unit{})
    case 0n Con{+x, +rest} _ z:
      Empty.absurd(Mp.Stands(0n, l, Con{x, rest}, d, c, r, bs), z)
    case 1n++p Nil{} _ z:
      Empty.absurd(Mp.Stands(1n+p, l, Nil{}, d, c, r, bs), z)
    case 1n++p Con{+x, +rest} Tuple{one, more} Tuple{go, Tuple{alone, ms}}:
      Mp.stands.more(p, l, x, rest, d, c, r, bs, go(one), alone, stands(p, 1n+l, rest, d, c, r, bs, more, ms))

# The law of a dispatch
# ---------------------

# the word 1 is as before
def Module(+u: Mm.Buffers, +bs: Mm.Buffers) -> Data:
  {Me.Read(u, 0, 1) == Me.Read(bs, 0, 1) : Maybe<&2, U32>}

# the lanes end in u one after the other too, and u has no marks
def Ended(+d: M.Disp, +cs: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Tl.Clean(u), {Mp.Runs(M.Disp.n(d), 0n, d, cs) == Some{u} : Maybe<&2, Mm.Buffers>})

