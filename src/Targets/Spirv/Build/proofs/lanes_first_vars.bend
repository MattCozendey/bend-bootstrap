# The variables of the first lane when it decides
# ===============================================
#
# Known, Loaded and Fresh of ./lanes_lane.bend for the lane 0, as values: `says` of ./lanes_code_says.bend on their codes. x is a word that the state names.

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

# On known variables
# ------------------

def ev(+e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: St.Us(), +bs: Mm.Buffers, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +h: L.Has.all(us, vs)) -> {Me.Exp.eval(e, n, vs, bs) == L.Ev(e, n, us, vs, bs) : Maybe<&2, U32>}:
  %L.selfs(us, vs, h) : {Me.Exp.eval(e, n, _, bs) == L.Ev(e, n, us, vs, bs) : Maybe<&2, U32>}
  L.ev(e, n, us, vs, bs, r, g)

# the variable v has the value y of its expression
def Value(+v: U32, +e: Sh.Exp, +n: U32, +vs: St.Us(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And({Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, Bt.Vars.has(vs, v, x)))

def value(+v: U32, +e: Sh.Exp, +n: U32, +us: L.Sets(), +vs: St.Us(), +bs: Mm.Buffers, +y: U32, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +h: L.Has.all(us, vs), +k: {L.Ev(e, n, us, vs, bs) == Some{y} : Maybe<&2, U32>}, a: Value(v, e, n, vs, bs)) -> Bt.Vars.has(vs, v, y):
  match a:
    case (+x, (+b, +c)):
      %K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Exp.eval(e, n, vs, bs), Some{y}, Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, bs), Some{x}, b), Equal.trans(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, bs), L.Ev(e, n, us, vs, bs), Some{y}, ev(e, n, us, vs, bs, r, g, h), k))) : Bt.Vars.has(vs, v, _)
      c

# What the lane always has
# ------------------------

def Own(+two: Nat) -> L.Sets():
  [L.Known{G.Me(), 0}, L.Known{G.Base(), 0}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}]

def plain() -> Gc.And({St.Plain(La.Fixed.code()) == True{} : Bool}, Gc.And({St.Plain(G.Group.slice(La.Words.code(0n))) == True{} : Bool}, Gc.And({St.Plain(G.Group.slice(La.Loads.code())) == True{} : Bool}, {St.Plain(G.Group.slice(La.Fresh.code())) == True{} : Bool}))):
  ({==}, ({==}, ({==}, {==})))

def resumes() -> {St.Plain(G.Group.slice(Ma.Machine.resume(G.V(G.Turns())))) == True{} : Bool}:
  {==}

def none.times(a: U32) -> {U32.mul(0, a) == 0 : U32}:
  match a:
    case U32{_}:
      {==}

def pitch(+bs: Mm.Buffers, +two: Nat, +t: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> {L.Ev(Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), 0, Nil{}, Nil{}, bs) == Some{0} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(bs, 3, 4), Some{Gr.U(two)}, t) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Some{5}, b => Me.Bin.eval(Sh.Bin.shl{}, a, b))), b => Me.Bin.eval(Sh.Bin.add{}, 256, b)), b => Me.Bin.eval(Sh.Bin.mul{}, 0, b)) == Some{0} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.mul(0, U32.add(256, O.Left(Gr.U(two), 5n))), 0, none.times(U32.add(256, O.Left(Gr.U(two), 5n))))

def rel(+two: Nat, +vs: St.Us(), +bs: Mm.Buffers) -> {L.Ev(Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), 0, [L.Known{Ma.Two(), Gr.U(two)}], vs, bs) == Some{Gr.U(Sl.Slice.links(two))} : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.add(128, O.Left(Gr.U(two), 5n)), Gr.U(Sl.Slice.links(two)), Sa.rel.word(two))

def own(+vs: St.Us(), +bs: Mm.Buffers, +two: Nat, +r: L.Room(vs), +t: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, h: St.Says(La.Fixed.code(), 0, vs, bs)) -> L.Has.all(Own(two), vs):
  match h:
    case (a, (b, (_, (c, (d, _))))):
      +me = {value(G.Me(), Sh.Exp.lane{}, 0, Nil{}, vs, bs, 0, r, {==}, Unit{}, {==}, a) : Bt.Vars.has(vs, G.Me(), 0)}
      +tw = {value(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, 0, Nil{}, vs, bs, Gr.U(two), r, {==}, Unit{}, t, c) : Bt.Vars.has(vs, Ma.Two(), Gr.U(two))}
      (me, (value(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), 0, Nil{}, vs, bs, 0, r, {==}, Unit{}, pitch(bs, two, t), b), (tw,
        (value(G.Rel(), Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), 0, [L.Known{Ma.Two(), Gr.U(two)}], vs, bs, Gr.U(Sl.Slice.links(two)), r, {==}, (tw, Unit{}), rel(two, vs, bs), d), Unit{}))))

def fixed(+vs: St.Us(), +bs: Mm.Buffers, +two: Nat, +r: L.Room(vs), +t: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, h: St.Runs(La.Fixed.code(), 0, vs, bs, vs, bs)) -> L.Has.all(Own(two), vs):
  own(vs, bs, two, r, t, St.says(La.Fixed.code(), 0, vs, bs, r, {==}, h))

# The words that it has loaded
# ----------------------------

# a word behind the machine, as the code of the lane reads it on its slice
def Link.exp(+i: U32) -> Sh.Exp:
  Sh.Exp.at{0, Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.K(i)))}

def link(+i: U32, +vs: St.Us(), +bs: Mm.Buffers, +two: Nat, +y: U32, +h: S.Link.is(bs, two, i, y)) -> {L.Ev(Link.exp(i), 0, Own(two), vs, bs) == Some{y} : Maybe<&2, U32>}:
  %Equal.sym(U32, U32.add(0, U32.add(Gr.U(Sl.Slice.links(two)), i)), U32.add(Gr.U(Sl.Slice.links(two)), i), Gr.zero.l(U32.add(Gr.U(Sl.Slice.links(two)), i))) : {Me.Read(bs, 0, _) == Some{y} : Maybe<&2, U32>}
  h

def linked(+v: U32, +i: U32, +vs: St.Us(), +bs: Mm.Buffers, +two: Nat, +y: U32, +r: L.Room(vs), +o: L.Has.all(Own(two), vs), +h: S.Link.is(bs, two, i, y), a: Value(v, Link.exp(i), 0, vs, bs)) -> Bt.Vars.has(vs, v, y):
  value(v, Link.exp(i), 0, Own(two), vs, bs, y, r, {==}, o, link(i, vs, bs, two, y, h), a)

def right.by(cl: U32, h: Mn.Class(cl)) -> {Me.Bin.eval(Sh.Bin.shr{}, 64, U32.and(cl, 31)) == Some{Pt.Piece.of(cl)} : Maybe<&2, U32>}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, cl, 0, e) : {Me.Bin.eval(Sh.Bin.shr{}, 64, U32.and(_, 31)) == Some{Pt.Piece.of(_)} : Maybe<&2, U32>}
      {==}
    case Inr{Inl{e}}:
      %Equal.sym(U32, cl, 1, e) : {Me.Bin.eval(Sh.Bin.shr{}, 64, U32.and(_, 31)) == Some{Pt.Piece.of(_)} : Maybe<&2, U32>}
      {==}
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, cl, 2, e) : {Me.Bin.eval(Sh.Bin.shr{}, 64, U32.and(_, 31)) == Some{Pt.Piece.of(_)} : Maybe<&2, U32>}
      {==}
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, cl, 3, e) : {Me.Bin.eval(Sh.Bin.shr{}, 64, U32.and(_, 31)) == Some{Pt.Piece.of(_)} : Maybe<&2, U32>}
      {==}

def shifted(+m: Maybe<&2, U32>, +cl: U32, +c: Mn.Class(cl), +e: {m == Some{cl} : Maybe<&2, U32>}) -> {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, +a => Maybe.bind(&2, U32, U32, Some{31}, b => Me.Bin.eval(Sh.Bin.and{}, a, b))), b => Me.Bin.eval(Sh.Bin.shr{}, 64, b)) == Some{Pt.Piece.of(cl)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, m, Some{cl}, e) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Some{31}, b => Me.Bin.eval(Sh.Bin.and{}, a, b))), b => Me.Bin.eval(Sh.Bin.shr{}, 64, b)) == Some{Pt.Piece.of(cl)} : Maybe<&2, U32>}
  right.by(cl, c)

def none.or(a: U32) -> {U32.or(0, a) == a : U32}:
  match a:
    case U32{x}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.or(32n, Word.zero(32n), x), x, W.zero.or(32n, x))

def joined(+m: Maybe<&2, U32>, +g: U32, +e: {m == Some{g} : Maybe<&2, U32>}) -> {Maybe.bind(&2, U32, U32, m, b => Me.Bin.eval(Sh.Bin.or{}, 0, b)) == Some{g} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, m, Some{g}, e) : {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.or{}, 0, b)) == Some{g} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.or(0, g), g, none.or(g))

# the bank, the mode, whether the lane has parked its place, and the pages of a piece
def Mode.vars(+bk: U32, +m: U32, +pk: U32, +cl: U32) -> L.Sets():
  [L.Known{G.Bank(), bk}, L.Known{G.Mode(), m}, L.Known{G.Aside(), pk}, L.Known{G.Piece(), Pt.Piece.of(cl)}]

def piece(+vs: St.Us(), +bs: Mm.Buffers, +two: Nat, +cl: U32, +c: Mn.Class(cl), +h: S.Link.is(bs, two, G.At.class(), cl)) -> {L.Ev(Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Link.exp(G.At.class())), 0, Own(two), vs, bs) == Some{Pt.Piece.of(cl)} : Maybe<&2, U32>}:
  shifted(L.Ev(Link.exp(G.At.class()), 0, Own(two), vs, bs), cl, c, link(G.At.class(), vs, bs, two, cl, h))

def modes(+vs: St.Us(), +bs: Mm.Buffers, +two: Nat, +bk: U32, +m: U32, +pk: U32, +cl: U32, +r: L.Room(vs), +o: L.Has.all(Own(two), vs), h: St.Says(G.Group.slice(La.Words.code(0n)), 0, vs, bs), +a: S.Link.is(bs, two, G.At.parity(), bk), +b: S.Link.is(bs, two, G.At.mode(), m), +c: S.Link.is(bs, two, G.At.park(), pk), +d: S.Link.is(bs, two, G.At.class(), cl), +k: Mn.Class(cl)) -> L.Has.all(Mode.vars(bk, m, pk, cl), vs):
  match h:
    case (x, (y, (z, (w, _)))):
      (linked(G.Bank(), G.At.parity(), vs, bs, two, bk, r, o, a, x), (linked(G.Mode(), G.At.mode(), vs, bs, two, m, r, o, b, y), (linked(G.Aside(), G.At.park(), vs, bs, two, pk, r, o, c, z),
        (value(G.Piece(), Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Link.exp(G.At.class())), 0, Own(two), vs, bs, Pt.Piece.of(cl), r, {==}, o, piece(vs, bs, two, cl, k, d), w), Unit{}))))

# whether there is a checkpoint
def early(+vs: St.Us(), +bs: Mm.Buffers, +two: Nat, +g: U32, +r: L.Room(vs), +o: L.Has.all(Own(two), vs), h: St.Says(G.Group.slice(La.Fresh.code()), 0, vs, bs), +a: S.Link.is(bs, two, G.At.ground(), g)) -> Bt.Vars.has(vs, G.Early.var(), g):
  match h:
    case (x, _):
      value(G.Early.var(), Ma.Join(G.V(G.Me()), Link.exp(G.At.ground())), 0, Own(two), vs, bs, g, r, {==}, o, joined(L.Ev(Link.exp(G.At.ground()), 0, Own(two), vs, bs), g, link(G.At.ground(), vs, bs, two, g, a)), x)
