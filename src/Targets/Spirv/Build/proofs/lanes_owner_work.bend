import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/owner_gives.bend as Og
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_first_writes.bend as Fa
import ./lanes_make_words.bend as Mw
import ./lanes_asks.bend as La
import ./lanes_owner_start.bend as Lo

# The first lane decides at its place: from the end of Owner.start over Work.start
# ================================================================================
#
# ./lanes_owner_start.bend says which variables and words Owner.start changes (Lo.End). Here: what else is known stays, and ../../Machine/proofs/owner_gives.bend goes on from there.

def Rs(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# Variables
# ---------

# those that Owner.start may set
def Set.vars() -> List<&2, U32>:
  [G.Allowed(), G.Mode(), Ma.Run(), G.Piece(), G.Wish(), G.T2(), G.T()]

def Sets(+e: Lo.End, +two: Nat) -> L.Sets():
  V.Un(Lo.End.sets(e), Rs(two))

def Good(+e: Lo.End, +two: Nat) -> Data:
  K.P2(L.Yes(L.Sets.ok(Sets(e, two))), L.Yes(L.Sets.of(Sets(e, two), Set.vars())))

def good.how(how: La.How, +cl: U32, +two: Nat) -> Good(Lo.End.asked{how, cl}, two):
  match how:
    case La.How.fits{}:
      ({==}, {==})
    case La.How.less{True{}}:
      ({==}, {==})
    case La.How.less{False{}}:
      ({==}, {==})
    case La.How.again{True{}}:
      ({==}, {==})
    case La.How.again{False{}}:
      ({==}, {==})
    case La.How.off{True{}}:
      ({==}, {==})
    case La.How.off{False{}}:
      ({==}, {==})

def good.many(little: Bool, no: Bool, +new: Bool, +pays: Bool, +live: U32, +x: U32, +two: Nat) -> Good(Lo.End.many{little, no, new, pays, live, x}, two):
  match little no:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      ({==}, {==})

def good(e: Lo.End, +two: Nat) -> Good(e, two):
  match e:
    case Lo.End.plain{}:
      ({==}, {==})
    case Lo.End.many{little, no, +new, +pays, +live, +x}:
      good.many(little, no, new, pays, live, x, two)
    case Lo.End.asked{how, +cl}:
      good.how(how, cl, two)

# LAW: the others stay
def vars(+kp: L.Sets(), +e: Lo.End, +two: Nat, +vs: List<&2, U32>, +r: L.Room(vs), +h: L.Has.all(kp, vs), +n: L.Sets.not(kp, Set.vars())) -> L.Has.all(kp, L.Puts(Sets(e, two), vs)):
  +g = {good(e, two) : Good(e, two)}
  L.keep(kp, Sets(e, two), Set.vars(), vs, r, K.p2.fst(L.Yes(L.Sets.ok(Sets(e, two))), L.Yes(L.Sets.of(Sets(e, two), Set.vars())), g), K.p2.snd(L.Yes(L.Sets.ok(Sets(e, two))), L.Yes(L.Sets.of(Sets(e, two), Set.vars())), g), h, n)

# whether the lane goes on in this dispatch: not when it asks the host again
def End.runs(e: Lo.End) -> Bool:
  match e:
    case Lo.End.asked{La.How.again{_}, _}:
      False{}
    case Lo.End.asked{La.How.fits{}, _}:
      True{}
    case Lo.End.asked{La.How.less{_}, _}:
      True{}
    case Lo.End.asked{La.How.off{_}, _}:
      True{}
    case Lo.End.plain{}:
      True{}
    case Lo.End.many{_, _, _, _, _, _}:
      True{}

# what the lists say of the mode and of Run
def Looks(+e: Lo.End, +two: Nat, +vs: List<&2, U32>, +m: U32) -> Data:
  K.P2({L.Look(Sets(e, two), vs, Ma.Run()) == Some{Me.Bit(End.runs(e))} : Maybe<&2, U32>}, {L.Look(Sets(e, two), vs, G.Mode()) == Some{Lo.End.mode(e, m)} : Maybe<&2, U32>})

def looks.how(how: La.How, +cl: U32, +two: Nat, +vs: List<&2, U32>, +m: U32, +hr: Bt.Vars.has(vs, Ma.Run(), 1)) -> Looks(Lo.End.asked{how, cl}, two, vs, m):
  match how:
    case La.How.fits{}:
      (hr, {==})
    case La.How.less{True{}}:
      (hr, {==})
    case La.How.less{False{}}:
      (hr, {==})
    case La.How.again{True{}}:
      ({==}, {==})
    case La.How.again{False{}}:
      ({==}, {==})
    case La.How.off{True{}}:
      (hr, {==})
    case La.How.off{False{}}:
      (hr, {==})

def looks.many(little: Bool, no: Bool, +new: Bool, +pays: Bool, +live: U32, +x: U32, +two: Nat, +vs: List<&2, U32>, +m: U32, +hr: Bt.Vars.has(vs, Ma.Run(), 1), +hm: Bt.Vars.has(vs, G.Mode(), m)) -> Looks(Lo.End.many{little, no, new, pays, live, x}, two, vs, m):
  match little no:
    case True{} True{}:
      (hr, hm)
    case True{} False{}:
      (hr, hm)
    case False{} True{}:
      (hr, hm)
    case False{} False{}:
      (hr, hm)

def looks(e: Lo.End, +two: Nat, +vs: List<&2, U32>, +m: U32, +hr: Bt.Vars.has(vs, Ma.Run(), 1), +hm: Bt.Vars.has(vs, G.Mode(), m)) -> Looks(e, two, vs, m):
  match e:
    case Lo.End.plain{}:
      (hr, hm)
    case Lo.End.many{little, no, +new, +pays, +live, +x}:
      looks.many(little, no, new, pays, live, x, two, vs, m, hr, hm)
    case Lo.End.asked{how, +cl}:
      looks.how(how, cl, two, vs, m, hr)

def runs.of(+e: Lo.End, +two: Nat, +vs: List<&2, U32>, +m: U32, +r: L.Room(vs), k: Looks(e, two, vs, m)) -> L.Has.all([L.Known{Ma.Run(), Me.Bit(End.runs(e))}, L.Known{G.Mode(), Lo.End.mode(e, m)}], L.Puts(Sets(e, two), vs)):
  match k:
    case (+a, +b):
      +us = Sets(e, two)
      +g = {K.p2.fst(L.Yes(L.Sets.ok(Sets(e, two))), L.Yes(L.Sets.of(Sets(e, two), Set.vars())), good(e, two)) : L.Yes(L.Sets.ok(Sets(e, two)))}
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, vs), Ma.Run(), 0), L.Look(us, vs, Ma.Run()), Some{Me.Bit(End.runs(e))}, L.look(us, vs, Ma.Run(), r, g), a),
        (Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, vs), G.Mode(), 0), L.Look(us, vs, G.Mode()), Some{Lo.End.mode(e, m)}, L.look(us, vs, G.Mode(), r, g), b), Unit{}))

# LAW: the mode, and whether the lane runs
def runs(+e: Lo.End, +two: Nat, +vs: List<&2, U32>, +m: U32, +r: L.Room(vs), +hr: Bt.Vars.has(vs, Ma.Run(), 1), +hm: Bt.Vars.has(vs, G.Mode(), m)) -> L.Has.all([L.Known{Ma.Run(), Me.Bit(End.runs(e))}, L.Known{G.Mode(), Lo.End.mode(e, m)}], L.Puts(Sets(e, two), vs)):
  runs.of(e, two, vs, m, r, looks(e, two, vs, m, hr, hm))

# The pages of a piece, what the lane may give away, and whether it wants a stop, after Owner.start
def End.piece(e: Lo.End, +p: U32) -> U32:
  match e:
    case Lo.End.asked{La.How.less{t}, +cl}:
      Bool.pick(U32, t, Pt.Piece.of(U32.add(cl, 1)), p)
    case Lo.End.asked{La.How.again{t}, +cl}:
      Bool.pick(U32, t, Pt.Piece.of(U32.add(cl, 1)), p)
    case Lo.End.asked{La.How.off{t}, +cl}:
      Bool.pick(U32, t, Pt.Piece.of(U32.add(cl, 1)), p)
    case Lo.End.asked{La.How.fits{}, _}:
      p
    case Lo.End.plain{}:
      p
    case Lo.End.many{_, _, _, _, _, _}:
      p

def End.allowed(e: Lo.End, +f: U32) -> U32:
  match e:
    case Lo.End.many{_, _, _, _, _, _}:
      f
    case Lo.End.plain{}:
      0
    case Lo.End.asked{_, _}:
      0

def Wish.many(little: Bool, no: Bool, pays: Bool) -> U32:
  match little no:
    case True{} True{}:
      1
    case True{} False{}:
      Me.Bit(pays)
    case False{} _:
      Me.Bit(pays)

def End.wish(e: Lo.End, +x: U32) -> U32:
  match e:
    case Lo.End.many{little, no, _, pays, _, _}:
      Wish.many(little, no, pays)
    case Lo.End.plain{}:
      x
    case Lo.End.asked{_, _}:
      x

def Others(+e: Lo.End, +p: U32, +f: U32, +x: U32) -> L.Sets():
  [L.Known{G.Piece(), End.piece(e, p)}, L.Known{G.Allowed(), End.allowed(e, f)}, L.Known{G.Wish(), End.wish(e, x)}]

def Says(+e: Lo.End, +two: Nat, +vs: List<&2, U32>, +p: U32, +f: U32, +x: U32) -> Data:
  L.Looks(Others(e, p, f, x), Sets(e, two), vs)

def says.how(how: La.How, +cl: U32, +two: Nat, +vs: List<&2, U32>, +p: U32, +f: U32, +x: U32, +hp: Bt.Vars.has(vs, G.Piece(), p), +hx: Bt.Vars.has(vs, G.Wish(), x)) -> Says(Lo.End.asked{how, cl}, two, vs, p, f, x):
  match how:
    case La.How.fits{}:
      (hp, ({==}, (hx, Unit{})))
    case La.How.less{True{}}:
      ({==}, ({==}, (hx, Unit{})))
    case La.How.less{False{}}:
      (hp, ({==}, (hx, Unit{})))
    case La.How.again{True{}}:
      ({==}, ({==}, (hx, Unit{})))
    case La.How.again{False{}}:
      (hp, ({==}, (hx, Unit{})))
    case La.How.off{True{}}:
      ({==}, ({==}, (hx, Unit{})))
    case La.How.off{False{}}:
      (hp, ({==}, (hx, Unit{})))

def says.many(little: Bool, no: Bool, +new: Bool, +pays: Bool, +live: U32, +t: U32, +two: Nat, +vs: List<&2, U32>, +p: U32, +f: U32, +x: U32, +hp: Bt.Vars.has(vs, G.Piece(), p), +hf: Bt.Vars.has(vs, G.Allowed(), f)) -> Says(Lo.End.many{little, no, new, pays, live, t}, two, vs, p, f, x):
  match little no:
    case True{} True{}:
      (hp, (hf, ({==}, Unit{})))
    case True{} False{}:
      (hp, (hf, ({==}, Unit{})))
    case False{} True{}:
      (hp, (hf, ({==}, Unit{})))
    case False{} False{}:
      (hp, (hf, ({==}, Unit{})))

def says(e: Lo.End, +two: Nat, +vs: List<&2, U32>, +p: U32, +f: U32, +x: U32, +hp: Bt.Vars.has(vs, G.Piece(), p), +hf: Bt.Vars.has(vs, G.Allowed(), f), +hx: Bt.Vars.has(vs, G.Wish(), x)) -> Says(e, two, vs, p, f, x):
  match e:
    case Lo.End.plain{}:
      (hp, ({==}, (hx, Unit{})))
    case Lo.End.many{little, no, +new, +pays, +live, +t}:
      says.many(little, no, new, pays, live, t, two, vs, p, f, x, hp, hf)
    case Lo.End.asked{how, +cl}:
      says.how(how, cl, two, vs, p, f, x, hp, hx)

# LAW
def others(+e: Lo.End, +two: Nat, +vs: List<&2, U32>, +p: U32, +f: U32, +x: U32, +r: L.Room(vs), +hp: Bt.Vars.has(vs, G.Piece(), p), +hf: Bt.Vars.has(vs, G.Allowed(), f), +hx: Bt.Vars.has(vs, G.Wish(), x)) -> L.Has.all(Others(e, p, f, x), L.Puts(Sets(e, two), vs)):
  L.looks(Others(e, p, f, x), Sets(e, two), vs, r, K.p2.fst(L.Yes(L.Sets.ok(Sets(e, two))), L.Yes(L.Sets.of(Sets(e, two), Set.vars())), good(e, two)), says(e, two, vs, p, f, x, hp, hf, hx))

# The board and the epoch
# -----------------------

# the words that change are all of the first slice, and none is a word of a board, or the epoch
def Clear(+e: Lo.End, +two: Nat, +b: Bool) -> Data:
  K.P2({Fa.Firsts(Lo.End.words(e), Rs(two)) == True{} : Bool}, K.P2({Mw.Free(Lo.End.words(e), 1n, Gr.U(Bt.Place(b, 0n)), Rs(two)) == True{} : Bool}, {Mw.Free(Lo.End.words(e), 1n, 47, Rs(two)) == True{} : Bool}))

def clear(e: Lo.End, +two: Nat, b: Bool) -> Clear(e, two, b):
  match e b:
    case Lo.End.plain{} True{}:
      ({==}, ({==}, {==}))
    case Lo.End.plain{} False{}:
      ({==}, ({==}, {==}))
    case Lo.End.many{_, _, _, _, _, _} True{}:
      ({==}, ({==}, {==}))
    case Lo.End.many{_, _, _, _, _, _} False{}:
      ({==}, ({==}, {==}))
    case Lo.End.asked{_, _} True{}:
      ({==}, ({==}, {==}))
    case Lo.End.asked{_, _} False{}:
      ({==}, ({==}, {==}))

def place.near(b: Bool) -> Li.Le(1n+Bt.Place(b, 0n), 128n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def place.has(b: Bool, +two: Nat) -> {Ar.Has(Rs(two), 1n, Gr.U(Bt.Place(b, 0n))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# what the first lane knows after it, and what its board says
def Knew(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +ep: U32, +f: Nat, +xs: List<&2, U32>, +w: U32) -> Data:
  Gc.And(Og.Place(vs, bs, two, b, ep, f), Og.Board(vs, bs, two, b, ep, xs, f, w))

def Kept.vars(+two: Nat, +b: Bool, +f: Nat) -> L.Sets():
  [L.Known{G.Me(), 0}, L.Known{G.Base(), 0}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Aside(), 0}, L.Known{G.Fc(), Gr.U(f)}]

def Read.vars(+xs: List<&2, U32>) -> L.Sets():
  [L.Known{G.J(), Gr.U(List.length(&2, U32, xs))}, L.Known{G.FL(), U32{Bt.Column(32n, 0n, xs)}}, L.Known{G.FH(), U32{Bt.Column(32n, 0n, Bt.After(32n, xs))}}, L.Known{G.OL(), U32{Bt.Column(32n, 2n, xs)}}, L.Known{G.OH(), U32{Bt.Column(32n, 2n, Bt.After(32n, xs))}},
    L.Known{G.PL(), U32{Bt.Column(32n, 3n, xs)}}, L.Known{G.PH(), U32{Bt.Column(32n, 3n, Bt.After(32n, xs))}}, L.Known{G.QL(), U32{Bt.Column(32n, 4n, xs)}}, L.Known{G.QH(), U32{Bt.Column(32n, 4n, Bt.After(32n, xs))}}]

def slot(+e: Lo.End, +k: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +sm: Sw.Small(two), +fit: Fa.Fit(two), +n: Nr.Near(k, Rs(two), 0, Lo.End.words(e), bs, cs), +i: Nat, +hi: Li.Le(1n+i, 128n), +g: {Ar.Has(Rs(two), 1n, Gr.U(i)) == True{} : Bool}, +c0: {Fa.Firsts(Lo.End.words(e), Rs(two)) == True{} : Bool}, +c1: {Mw.Free(Lo.End.words(e), 1n, Gr.U(i), Rs(two)) == True{} : Bool}, +x: U32, h: Bt.Slot.is(bs, two, 0n, i, x)) -> Bt.Slot.is(cs, two, 0n, i, x):
  Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, i), Bt.Slot(bs, two, 0n, i), Some{x}, Fa.slot(0n, k, two, Lo.End.words(e), bs, cs, i, sm, fit, {==}, hi, c0, g, c1, n), h)

def place.of(+ws: List<&2, U32>, +cs: Mm.Buffers, +two: Nat, +b: Bool, +ep: U32, +f: Nat, +r: L.Room(ws), h: L.Has.all(Kept.vars(two, b, f), ws), +z: Bt.Slot.is(cs, two, 0n, 47n, ep)) -> Og.Place(ws, cs, two, b, ep, f):
  match h:
    case (m, (s, (l, (t, (q, (a, (g, _))))))):
      ((r, (m, (s, (l, (t, (q, z)))))), (a, g))

def read.of(+ws: List<&2, U32>, +xs: List<&2, U32>, h: L.Has.all(Read.vars(xs), ws)) -> Bt.Board.read(ws, xs):
  match h:
    case (j, (v0, (v1, (v2, (v3, (v4, (v5, (v6, (v7, _))))))))):
      (j, ((v0, v1), ((v2, v3), ((v4, v5), (v6, v7)))))

def place(+e: Lo.End, +k: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +b: Bool, +ep: U32, +f: Nat, +sm: Sw.Small(two), +fit: Fa.Fit(two), +n: Nr.Near(k, Rs(two), 0, Lo.End.words(e), bs, cs), c: Clear(e, two, b), h: Og.Place(vs, bs, two, b, ep, f)) -> Og.Place(L.Puts(Sets(e, two), vs), cs, two, b, ep, f):
  match c h:
    case Tuple{+c0, Tuple{_, +c2}} Tuple{(+r, (+m, (+s, (+l, (+t, (+q, +z)))))), Tuple{+a, +g}}:
      place.of(L.Puts(Sets(e, two), vs), cs, two, b, ep, f, L.room.puts(Sets(e, two), vs, r), vars(Kept.vars(two, b, f), e, two, vs, r, (m, (s, (l, (t, (q, (a, (g, Unit{}))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), slot(e, k, two, bs, cs, b, sm, fit, n, 47n, {==}, {==}, c0, c2, ep, z))

def board(+e: Lo.End, +k: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +b: Bool, +ep: U32, +f: Nat, +xs: List<&2, U32>, +w: U32, +sm: Sw.Small(two), +fit: Fa.Fit(two), +r: L.Room(vs), +n: Nr.Near(k, Rs(two), 0, Lo.End.words(e), bs, cs), c: Clear(e, two, b), h: Og.Board(vs, bs, two, b, ep, xs, f, w)) -> Og.Board(L.Puts(Sets(e, two), vs), cs, two, b, ep, xs, f, w):
  match c h:
    case Tuple{+c0, Tuple{+c1, _}} Inl{(+a, +z)}:
      Inl{(slot(e, k, two, bs, cs, b, sm, fit, n, Bt.Place(b, 0n), place.near(b), place.has(b, two), c0, c1, w, a), z)}
    case Tuple{+c0, Tuple{+c1, _}} Inr{((+len, +o), ((+j, ((+v0, +v1), ((+v2, +v3), ((+v4, +v5), (+v6, +v7))))), (+sh, +a)))}:
      Inr{((len, o), (read.of(L.Puts(Sets(e, two), vs), xs, vars(Read.vars(xs), e, two, vs, r, (j, (v0, (v1, (v2, (v3, (v4, (v5, (v6, (v7, Unit{}))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))),
        (Fa.shown(xs, 0n, k, two, Lo.End.words(e), bs, cs, b, ep, sm, fit, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, xs), 0n), List.length(&2, U32, xs), K.add.zero(List.length(&2, U32, xs))) : Li.Le(_, 64n); len), c0, place.near(b), place.has(b, two), c1, n, sh), slot(e, k, two, bs, cs, b, sm, fit, n, Bt.Place(b, 0n), place.near(b), place.has(b, two), c0, c1, w, a))))}
