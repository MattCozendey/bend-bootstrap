import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_slots.bend as Sl2
import ./lanes_lost.bend as Lo
import ./lanes_own_view.bend as O
import ../../Machine/proofs/note_code.bend as Nc

# What the number of the progress reads stays in a turn of another lane
# =====================================================================
#
# Quiet of ./lanes_lost.bend, for a lane that is not the first one: it writes no word of the slice of the first lane, and no buffer grows in a turn.

def Mu() -> Data:
  Maybe<&2, U32>

def put.size(m: O.Ms(), +rest: O.Ps(), +z: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +x: U32, +c: U32, e: {Me.Write(z, b, i, x) == m : O.Ms()}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, k => O.Puts(rest, k)) == Some{u} : O.Ms()}, next: @+k: Mm.Buffers -> {O.Puts(rest, k) == Some{u} : O.Ms()} -> {W.Size(u, c) == W.Size(k, c) : Mu()}) ->
  {W.Size(u, c) == W.Size(z, c) : Mu()}:
  match m:
    case None{}:
      K.ff({W.Size(u, c) == W.Size(z, c) : Mu()}, Equal.cong(O.Ms(), Bool, a => Maybe.is_some(&2, Mm.Buffers, a), None{}, Some{u}, h))
    case Some{+k}:
      Equal.trans(Mu(), W.Size(u, c), W.Size(k, c), W.Size(z, c), next(k)(h), W.size(z, b, i, x, k, c, e))

def puts.size(ps: O.Ps(), +z: Mm.Buffers, +u: Mm.Buffers, +c: U32, h: {O.Puts(ps, z) == Some{u} : O.Ms()}) -> {W.Size(u, c) == W.Size(z, c) : Mu()}:
  match ps:
    case Nil{}:
      %K.some.inj(Mm.Buffers, z, u, h) : {W.Size(_, c) == W.Size(z, c) : Mu()}
      {==}
    case Con{Nc.Note{+b, +i, +x}, +rest}:
      put.size(Me.Write(z, b, i, x), rest, z, u, b, i, x, c, {==}, h, +k => g => puts.size(rest, k, u, c, g))

# LEMMA: no buffer grows in a turn
def sizes(+zs: Zo.Zones(), +u: Mm.Buffers, +w: Mm.Buffers, +c: U32, h: Sa.Keeps(zs, u, w), +k: {Sc.Buffer.is_known(c) == True{} : Bool}) -> {W.Size(u, c) == W.Size(w, c) : Mu()}:
  match h:
    case Tuple{+z, Tuple{+y, Tuple{l, Tuple{Tuple{+ps, Tuple{a, _}}, Tuple{+qs, Tuple{b, _}}}}}}:
      Equal.trans(Mu(), W.Size(u, c), W.Size(z, c), W.Size(w, c), puts.size(ps, z, u, c, a), Equal.trans(Mu(), W.Size(z, c), W.Size(y, c), W.Size(w, c), Pl.like.size(zs, z, y, c, Pl.like.pick(zs, z, y, c, k, l)), Equal.sym(Mu(), W.Size(w, c), W.Size(y, c), puts.size(qs, y, w, c, b))))

# a word of the slice of the first lane
def word(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +miss: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +ne: {Nat.is_eq(0n, l) == False{} : Bool}, +hp: Gc.Le(1n+p, Sl.Slice.size(N.Prog.two(g))), h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) ->
  {Me.Read(u, 0, Gr.U(p)) == Me.Read(w, 0, Gr.U(p)) : Maybe<&2, U32>}:
  %Gr.zero.l(Gr.U(p)) : {Me.Read(u, 0, _) == Me.Read(w, 0, _) : Maybe<&2, U32>}
  Equal.sym(Maybe<&2, U32>, Me.Read(w, 0, U32.add(0, Gr.U(p))), Me.Read(u, 0, U32.add(0, Gr.U(p))), V.same.read(u, w, 0, U32.add(0, Gr.U(p)), V.word(g, l, rs, ls, gone, cs, u, w, 0n, p, miss, room, {==}, ne, hp, h)))

def link(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +miss: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +ne: {Nat.is_eq(0n, l) == False{} : Bool}, +hi: Gc.Le(1n+i, 128n), h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) ->
  Lo.Link.same(N.Prog.two(g), u, w, Gr.U(i)):
  +k = Sl.Slice.links(N.Prog.two(g))
  %Gr.nat(k, i) : {Me.Read(u, 0, _) == Me.Read(w, 0, _) : Maybe<&2, U32>}
  word(g, l, rs, ls, gone, cs, u, w, Nat.add(k, i), miss, room, ne, Sl2.in.slice(N.Prog.two(g), i, hi), h)

# LEMMA
def quiet(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +miss: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +ne: {Nat.is_eq(0n, l) == False{} : Bool}, +h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) -> Lo.Quiet(N.Prog.two(g), u, w):
  ((link(g, l, rs, ls, gone, cs, u, w, U32.to_nat(G.At.mode()), miss, room, ne, {==}, h), (link(g, l, rs, ls, gone, cs, u, w, U32.to_nat(G.At.class()), miss, room, ne, {==}, h), (link(g, l, rs, ls, gone, cs, u, w, U32.to_nat(G.At.less()), miss, room, ne, {==}, h),
    (link(g, l, rs, ls, gone, cs, u, w, U32.to_nat(G.At.last()), miss, room, ne, {==}, h), (link(g, l, rs, ls, gone, cs, u, w, U32.to_nat(G.At.short()), miss, room, ne, {==}, h), link(g, l, rs, ls, gone, cs, u, w, U32.to_nat(G.At.idle()), miss, room, ne, {==}, h)))))),
    (word(g, l, rs, ls, gone, cs, u, w, U32.to_nat(G.Pages.all()), miss, room, ne, K.le.trans(1n+U32.to_nat(G.Pages.all()), 128n, Sl.Slice.size(N.Prog.two(g)), {==}, K.le.add(128n, Sl.Slice.links(N.Prog.two(g)))), h), (sizes(Re.Zones(g, l, cs, rs, ls, gone), u, w, 1, h, {==}), sizes(Re.Zones(g, l, cs, rs, ls, gone), u, w, 2, h, {==}))))
