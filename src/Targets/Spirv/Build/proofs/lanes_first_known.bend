# From the variables of the first lane to what ./lanes_lane.bend says of them
# ===========================================================================
#
# The other way round than ./lanes_first_vars.bend: when the variables have the values of their expressions, the code that sets them changes nothing.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/word.bend as W
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/start_all.bend as Sa
import ../../Machine/proofs/pieces_text.bend as Pt
import ./lanes_state.bend as S
import ./lanes_lane.bend as La
import ./lanes_make_numbers.bend as Mn
import ./lanes_code_says.bend as St
import ./lanes_first_vars.bend as Fv
import ../../Machine/proofs/again.bend as Ag

def Xs() -> Data:
  List<&2, U32>

# one variable more
def still(+v: U32, +e: Sh.Exp, +d: Sh.Code, +us: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +y: U32, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +h: L.Has.all(us, vs), +k: {L.Ev(e, 0, us, vs, bs) == Some{y} : Maybe<&2, U32>}, +a: Bt.Vars.has(vs, v, y), +n: Ag.Still(d, 0, vs, bs)) -> Ag.Still(Sh.Code.set{v, e, d}, 0, vs, bs):
  Ag.still.set(v, e, d, 0, vs, bs, y, Equal.trans(Maybe<&2, U32>, Me.Exp.eval(e, 0, vs, bs), L.Ev(e, 0, us, vs, bs), Some{y}, Fv.ev(e, 0, us, vs, bs, r, g, h), k), a, n)

# The variables that no code changes after the first one
# ------------------------------------------------------

def Last.code() -> Sh.Code:
  Ma.Let(G.Rel(), Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), Ma.Let(G.On(), G.K(1), Ma.End()))

def Two.code() -> Sh.Code:
  Ma.Let(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Last.code())

def Turns.code() -> Sh.Code:
  Ma.Let(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, Two.code())

def Base.code() -> Sh.Code:
  Ma.Let(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Turns.code())

def fixed(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +tn: U32, +r: L.Room(vs), +t: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +c: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, h: L.Has.all(Fv.Own(two), vs), +ht: Bt.Vars.has(vs, G.Turns(), tn), +ho: Bt.Vars.has(vs, G.On(), 1)) -> Ag.Still(La.Fixed.code(), 0, vs, bs):
  match h:
    case (+me, (+ba, (+tw, (+re, _)))):
      still(G.Me(), Sh.Exp.lane{}, Base.code(), Nil{}, vs, bs, 0, r, {==}, Unit{}, {==}, me,
        still(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Turns.code(), Nil{}, vs, bs, 0, r, {==}, Unit{}, Fv.pitch(bs, two, t), ba,
          still(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, Two.code(), Nil{}, vs, bs, tn, r, {==}, Unit{}, c, ht,
            still(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Last.code(), Nil{}, vs, bs, Gr.U(two), r, {==}, Unit{}, t, tw,
              still(G.Rel(), Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), Ma.Let(G.On(), G.K(1), Ma.End()), [L.Known{Ma.Two(), Gr.U(two)}], vs, bs, Gr.U(Sl.Slice.links(two)), r, {==}, (tw, Unit{}), Fv.rel(two, vs, bs), re,
                still(G.On(), G.K(1), Ma.End(), Nil{}, vs, bs, 1, r, {==}, Unit{}, {==}, ho, {==}))))))

# Those that are words of the slice too
# -------------------------------------

def Piece.code() -> Sh.Code:
  Sh.Code.set{G.Piece(), Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Fv.Link.exp(G.At.class())), Ma.End()}

def Aside.code() -> Sh.Code:
  Sh.Code.set{G.Aside(), Fv.Link.exp(G.At.park()), Piece.code()}

def Mode.code() -> Sh.Code:
  Sh.Code.set{G.Mode(), Fv.Link.exp(G.At.mode()), Aside.code()}

def words(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +bk: U32, +m: U32, +pk: U32, +cl: U32, +r: L.Room(vs), +o: L.Has.all(Fv.Own(two), vs), h: L.Has.all(Fv.Mode.vars(bk, m, pk, cl), vs), +a: S.Link.is(bs, two, G.At.parity(), bk), +b: S.Link.is(bs, two, G.At.mode(), m), +c: S.Link.is(bs, two, G.At.park(), pk), +d: S.Link.is(bs, two, G.At.class(), cl), +k: Mn.Class(cl)) -> Ag.Still(G.Group.slice(La.Words.code(0n)), 0, vs, bs):
  match h:
    case (+x, (+y, (+z, (+w, _)))):
      still(G.Bank(), Fv.Link.exp(G.At.parity()), Mode.code(), Fv.Own(two), vs, bs, bk, r, {==}, o, Fv.link(G.At.parity(), vs, bs, two, bk, a), x,
        still(G.Mode(), Fv.Link.exp(G.At.mode()), Aside.code(), Fv.Own(two), vs, bs, m, r, {==}, o, Fv.link(G.At.mode(), vs, bs, two, m, b), y,
          still(G.Aside(), Fv.Link.exp(G.At.park()), Piece.code(), Fv.Own(two), vs, bs, pk, r, {==}, o, Fv.link(G.At.park(), vs, bs, two, pk, c), z,
            still(G.Piece(), Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Fv.Link.exp(G.At.class())), Ma.End(), Fv.Own(two), vs, bs, Pt.Piece.of(cl), r, {==}, o, Fv.piece(vs, bs, two, cl, k, d), w, {==}))))
