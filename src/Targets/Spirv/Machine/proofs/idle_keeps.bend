# A part of a lane without work leaves what the other lanes show
# =============================================================
#
# It writes in its own slice and one word behind the slices, so a board of another lane stays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Link/proofs/turn_mem.bend as Tm
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./group.bend as Sl
import ./assign.bend as A
import ./together.bend as T
import ./zones.bend as Zo
import ./deals.bend as D
import ./control.bend as C
import ./control_own.bend as Co
import ./control_sites.bend as Cs
import ./columns.bend as Cl
import ./dispatch_deal.bend as Dd
import ./board_text.bend as Bt
import ./search.bend as S
import ./takes.bend as Tk
import ./lets.bend as L
import ./rooms.bend as Ro
import ./pass.bend as Pa
import ./turns_board.bend as Tu
import ./reads.bend as Re
import ./idle_loop.bend as Il
import ./idle_first.bend as Ifi
import ./idle_reads.bend as Ird
import ./lane_union.bend as Lu
import ./width_touched.bend as Wi
import ./known.bend as Kn
import ./known_zones.bend as Kz
import ./known_less.bend as Le
import ./idle_known.bend as Ik
import ./idle_fair.bend as If
import ./idle_symbols.bend as Is
import ./idle_apart.bend as Ia
import ./idle_zones.bend as Iz

import ./idle_loops.bend as Ip
import ./left.bend as Lf
import ./like_same.bend as Ls
import ./writes.bend as W
import ../../Model/shared/shared/tree.bend as Tr
import ./touched_there.bend as Th
import ./together_marks.bend as Mz

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# A word that no touch writes stays
# ---------------------------------

def size.in(+m: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +e: {W.Size(cs, 0) == W.Size(m, 0) : Mu()}, h: W.In(m, 0, j)) -> W.In(cs, 0, j):
  match h:
    case Tuple{+n, Tuple{+a, +l}}:
      (n, (Equal.trans(Mu(), W.Size(cs, 0), W.Size(m, 0), Some{n}, e, a), l))

def size.of(+cs: Mm.Buffers, +m: Mm.Buffers, +e: {Mz.Sizes(cs) == Mz.Sizes(m) : Tr.Tree<U32>}) -> {W.Size(cs, 0) == W.Size(m, 0) : Mu()}:
  K.trans3(Mu(), W.Size(cs, 0), Tr.Tree.get(U32, Mz.Sizes(cs), 0), Tr.Tree.get(U32, Mz.Sizes(m), 0), W.Size(m, 0),
    Equal.sym(Mu(), Tr.Tree.get(U32, Mz.Sizes(cs), 0), W.Size(cs, 0), Mz.size.at(cs, 0)), Equal.cong(Tr.Tree<U32>, Mu(), x => Tr.Tree.get(U32, x, 0), Mz.Sizes(cs), Mz.Sizes(m), e), Mz.size.at(m, 0))

def raw.of(a: Maybe<&2, Mm.Buffer>, +j: U32) -> {Ls.Raw.of(a, j) == Maybe.map(&2, Word(Nu.n32()), U32, x => U32{x}, Lf.Raw.of(a, j)) : Mu()}:
  match a:
    case None{}:
      {==}
    case Some{d}:
      {==}

def read.of(+m: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +x: U32, +e: {W.Size(cs, 0) == W.Size(m, 0) : Mu()}, +r: {Lf.Raw(cs, 0, j) == Lf.Raw(m, 0, j) : Lf.Wd()}, h: K.P2({Ls.Raw(m, 0, j) == Some{x} : Mu()}, W.In(m, 0, j))) -> {Me.Read(cs, 0, j) == Some{x} : Mu()}:
  match h:
    case Tuple{+a, +i}:
      Equal.trans(Mu(), Me.Read(cs, 0, j), Ls.Raw(cs, 0, j), Some{x}, Ls.in.raw(cs, 0, j, size.in(m, cs, j, e, i)),
        Equal.trans(Mu(), Ls.Raw(cs, 0, j), Ls.Raw(m, 0, j), Some{x}, K.trans3(Mu(), Ls.Raw(cs, 0, j), Maybe.map(&2, Word(Nu.n32()), U32, x => U32{x}, Lf.Raw(cs, 0, j)), Maybe.map(&2, Word(Nu.n32()), U32, x => U32{x}, Lf.Raw(m, 0, j)), Ls.Raw(m, 0, j),
          raw.of(Mm.Buffers.at(cs, 0), j), Equal.cong(Lf.Wd(), Mu(), q => Maybe.map(&2, Word(Nu.n32()), U32, x => U32{x}, q), Lf.Raw(cs, 0, j), Lf.Raw(m, 0, j), r), Equal.sym(Mu(), Ls.Raw(m, 0, j), Maybe.map(&2, Word(Nu.n32()), U32, x => U32{x}, Lf.Raw(m, 0, j)), raw.of(Mm.Buffers.at(m, 0), j))), a))

def left.is(r: Maybe<&2, Me.St>, +j: U32, +m: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +g: {r == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, h: Lf.Left(r, 0, j, Lf.Raw(m, 0, j))) -> {Lf.Raw(cs, 0, j) == Lf.Raw(m, 0, j) : Lf.Wd()}:
  %g : Lf.Left(_, 0, j, Lf.Raw(m, 0, j))
  h

def stays(+c: Sh.Code, +n: U32, +vs: Us(), +m: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +j: U32, +x: U32, +go: {Me.Code.run(c, n, 0, 0, vs, m) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +s: Yes(Lf.All.spare(T.Code.touches(c, n, 0, 0, vs, m), 0, j)), +h: {Me.Read(m, 0, j) == Some{x} : Mu()}) -> {Me.Read(cs, 0, j) == Some{x} : Mu()}:
  read.of(m, cs, j, x, size.of(cs, m, Th.sizes(c, n, 0, 0, vs, m, Mz.Sizes(m), Me.St{ws, cs}, go, {==})), left.is(Me.Code.run(c, n, 0, 0, vs, m), j, m, ws, cs, go, Lf.code(c, n, 0, 0, vs, m, 0, j, Lf.Raw(m, 0, j), s, {==})), Ls.raw.read(m, 0, j, x, h))

# The boards of the others
# ------------------------

def contra(+i: U32, +j: U32, +e: {i == j : U32}, h: Yes(T.Touch.is_apart(T.Touch{True{}, 0, i}, T.Touch{False{}, 0, j}))) -> {False{} == True{} : Bool}:
  %Q.eq.same(j) : Yes(Bool.not(_) || False{})
  %e : Yes(Bool.not(U32.is_eq(_, j)) || False{})
  h

def out.of(t: Bool, q: Bool, +i: U32, +j: U32, +f: {U32.is_eq(j, i) == q : Bool}, +h: Yes(T.Touch.is_apart(T.Touch{t, 0, i}, T.Touch{False{}, 0, j}))) -> Yes(Lf.Touch.spares(T.Touch{t, 0, i}, 0, j)):
  match t q:
    case False{} _:
      {==}
    case True{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, f) : Yes(Bool.not(_))
      {==}
    case True{} True{}:
      K.ff(Yes(Lf.Touch.spares(T.Touch{True{}, 0, i}, 0, j)), contra(i, j, Equal.sym(U32, j, i, Q.eq.of(j, i, f)), h))

def place(b: Bool, +two: Nat, +j: Nat) -> {Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n)))) == U32.add(U32.add(0, U32.add(Is.Rel(two), U32.add(Gr.U(Nat.mul(j, Sl.Slice.size(two))), U32.add(Is.Row(b), U32.add(U32.sub(0, 0), 0))))), 0) : U32}:
  match b:
    case True{}:
      Gr.eq([Nat.mul(j, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{114n}}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.k{0}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.k{114}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.k{0}}, Gr.G.k{0}}}}}}, Gr.G.k{0}} : Gr.G}, {==})
    case False{}:
      Gr.eq([Nat.mul(j, Sl.Slice.size(two)), Sl.Slice.links(two)], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{109n}}}} : Gr.G}, {Gr.G.a{Gr.G.a{Gr.G.k{0}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.a{Gr.G.k{109}, Gr.G.a{Gr.G.s{Gr.G.k{0}, Gr.G.k{0}}, Gr.G.k{0}}}}}}, Gr.G.k{0}} : Gr.G}, {==})

def read.board(+two: Nat, +j: Nat, +p: Nat, +b: Bool, +w: U32, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(j, 64n))) -> Iz.Good(two, p, b, w, False{}, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n))))):
  Iz.board(two, j, p, b, w, False{}, 0, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n)))), 0, f, o, {==}, {==}, place(b, two, j))

def next(p: Nat) -> {Nat.is_eq(1n+p, 2n+p) == False{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      next(q)

def spared(+t: Bool, +two: Nat, +p: Nat, +b: Bool, +w: U32, +i: U32, +j: U32, +r: Iz.Good(two, 1n+p, b, w, False{}, j), +g: Iz.Good(two, p, b, w, t, i)) -> Yes(Lf.Touch.spares(T.Touch{t, 0, i}, 0, j)):
  +ds = C.Row(C.Control(two, b, w), 0, 0n)
  out.of(t, U32.is_eq(j, i), i, j, {==}, Zo.zones(D.Zones(1n+p, ds), D.Zones(2n+p, ds), T.Touch{t, 0, i}, T.Touch{False{}, 0, j}, g, r, D.two(ds, 1n+p, 2n+p, next(p), C.control(two, b, w))))

def one(x: T.Touch, +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +j: Nat, +o: Yes(Nat.is_lt(j, 64n)), c: K.P2(Cs.Fits(two), K.P2(Yes(Nat.is_lt(1n+p, 64n)), K.P2(Yes(Nat.is_lt(k, 6n)), Yes(U32.is_lt(U32.shln(1, k), w))))), h: Kz.Touch.fair(Ik.Zones(Gr.U(k)), Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs), x)) -> Yes(Lf.Touch.spares(x, 0, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n)))))):
  match x c h:
    case T.Touch{+t, +c, +i} _ Inl{Tuple{+e, _}}:
      %Equal.sym(Bool, t, False{}, e) : Yes(Lf.Touch.spares(T.Touch{_, c, i}, 0, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n))))))
      {==}
    case T.Touch{+t, +c, +i} Tuple{+f, Tuple{+o1, Tuple{+hk, +g}}} Inr{Tuple{+e0, z}}:
      %Equal.sym(U32, c, 0, e0) : Yes(Lf.Touch.spares(T.Touch{t, _, i}, 0, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n))))))
      spared(t, two, p, b, w, i, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n)))), read.board(two, j, 1n+p, b, w, f, o), Iz.place.a(two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, t, i, f, o1, hk, g, z))

def all(ts: T.Touches(), +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +j: Nat, +o: Yes(Nat.is_lt(j, 64n)), +c: K.P2(Cs.Fits(two), K.P2(Yes(Nat.is_lt(1n+p, 64n)), K.P2(Yes(Nat.is_lt(k, 6n)), Yes(U32.is_lt(U32.shln(1, k), w))))), h: Kz.All(ts, Ik.Zones(Gr.U(k)), Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs))) -> Yes(Lf.All.spare(ts, 0, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n)))))):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} Tuple{a, more}:
      K.and.i(Lf.Touch.spares(t, 0, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n))))), Lf.All.spare(rest, 0, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n))))), one(t, two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, j, o, c, a), all(rest, two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, j, o, c, more))

def shown(xs: Us(), +a: Nat, +two: Nat, +b: Bool, +new: Bool, +asks: Bool, +e: U32, +ep: U32, +y: U32, +pa: U32, +ck: U32, +br: U32, +p: Nat, +k: Nat, +w: U32, +qs: Us(), +c: K.P2(Cs.Fits(two), K.P2(Yes(Nat.is_lt(1n+p, 64n)), K.P2(Yes(Nat.is_lt(k, 6n)), Yes(U32.is_lt(U32.shln(1, k), w))))), +d: Sh.Code, +n: U32, +vs: Us(), +m: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +go: {Me.Code.run(d, n, 0, 0, vs, m) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +h: Kz.All(T.Code.touches(d, n, 0, 0, vs, m), Ik.Zones(Gr.U(k)), Is.Syms(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, qs)), +en: U32, +le: Li.Le(Nat.add(List.length(&2, U32, xs), a), 64n), sh: Bt.Shown(xs, a, m, two, b, en)) -> Bt.Shown(xs, a, cs, two, b, en):
  match xs sh:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{+u, Tuple{+su, +eu}}, more}:
      +j = a
      +l = List.length(&2, U32, rest)
      ((u, (stays(d, n, vs, m, ws, cs, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n)))), u, go, all(T.Code.touches(d, n, 0, 0, vs, m), two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, a, K.le.lt(a, 64n, Li.le([l, a], [Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.k{64n}}], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{64n}, (le, Unit{}), {==})), c, h), su), eu)),
        shown(rest, 1n+a, two, b, new, asks, e, ep, y, pa, ck, br, p, k, w, qs, c, d, n, vs, m, ws, cs, go, h, en, Li.le([l, a], [Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.k{64n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{64n}, (le, Unit{}), {==}), more))
