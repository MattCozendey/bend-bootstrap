import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/assign.bend as As
import ./lanes_still_state.bend as St
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_records.bend as Rr

# The boards stay in a turn
# =========================
#
# For ./lanes_rest.bend. A lane writes its board only at its end. So a turn of the lane l leaves the boards of all lanes as they are, also its own: these are the links 109 to 118, and Step allows none of them. LEMMA slot. LEMMA
# shown: so what the boards show is as before.

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# a link of a board
def Board(+i: Nat) -> Data:
  Gc.And(S.Yes(Re.Told.has(Re.Told.links(), Gr.U(i))), Gc.And(Gc.Le(109n, i), Gc.Le(1n+i, 128n)))

def place(b: Bool, k: Nat, h: Gc.Le(k, 4n)) -> Board(Bt.Place(b, k)):
  match b k:
    case False{} 0n:
      ({==}, ({==}, {==}))
    case False{} 1n:
      ({==}, ({==}, {==}))
    case False{} 2n:
      ({==}, ({==}, {==}))
    case False{} 3n:
      ({==}, ({==}, {==}))
    case False{} 4n:
      ({==}, ({==}, {==}))
    case True{} 0n:
      ({==}, ({==}, {==}))
    case True{} 1n:
      ({==}, ({==}, {==}))
    case True{} 2n:
      ({==}, ({==}, {==}))
    case True{} 3n:
      ({==}, ({==}, {==}))
    case True{} 4n:
      ({==}, ({==}, {==}))
    case +b0 5n+(+p):
      K.ff(Board(Bt.Place(b0, 5n+p)), h)

# The own slice
# -------------

def have.two(a: Bool, +b: Bool, +c: Bool, h: No(a || b), next: No(b) -> No(c)) -> No(a || c):
  match a:
    case True{}:
      h
    case False{}:
      next(h)

def have.app(xs: Zo.Zones(), +ys: Zo.Zones(), +t: T.Touch, h: No(Zo.Zones.have(xs, t)), g: No(Zo.Zones.have(ys, t))) -> No(Zo.Zones.have(List.append(&2, Zo.Zone, xs, ys), t)):
  match xs:
    case Nil{}:
      g
    case Con{+x, +rest}:
      have.two(Zo.Zone.has(x, t), Zo.Zones.have(rest, t), Zo.Zones.have(List.append(&2, Zo.Zone, rest, ys), t), h, k => have.app(rest, ys, t, k, g))

# the words of Control behind the machine are before the boards
def early(+a: Nat, +two: Nat, +i: Nat, +n: Nat, +h: Gc.Le(Nat.add(i, n), 104n)) ->
  Gc.Alt(No(U32.is_eq(0, 0)), Gc.And(Gc.Le(a, Nat.add(Nat.add(a, Sl.Slice.links(two)), i)), Gc.Le(Nat.add(Nat.add(Nat.add(a, Sl.Slice.links(two)), i), n), Nat.add(Nat.add(a, Sl.Slice.links(two)), 104n)))):
  Inr{(V.link.lo(a, two, i), Li.le([a, Sl.Slice.links(two), i, n], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, Li.E.k{104n}}], Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.v{3n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{104n}}, (h, Unit{}), {==}))}

def control(+a: Nat, +two: Nat) -> V.Low(Sa.Control(a, two), a, Nat.add(Nat.add(a, Sl.Slice.links(two)), 104n)):
  +m = Nat.mul(32n, two)
  (Inr{(Li.le([a], Nil{}, Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Unit{}, {==}), Li.le([a, m], Nil{}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.a{Li.E.k{122n}, Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.E.k{104n}}, Unit{}, {==}))},
    (early(a, two, 20n, 1n, {==}), (early(a, two, 21n, 1n, {==}), (early(a, two, 22n, 1n, {==}), (early(a, two, 44n, 1n, {==}), (early(a, two, 45n, 1n, {==}), (early(a, two, 103n, 1n, {==}), (early(a, two, 96n, 4n, {==}), Unit{}))))))))

# a word that may be written is none that others read
def other(q: Bool, +i: U32, +p: Nat, e: {Nat.is_eq(p, U32.to_nat(i)) == q : Bool}, n: No(Re.Told.has(Re.Told.links(), i)), t: S.Yes(Re.Told.has(Re.Told.links(), Gr.U(p)))) -> No(q):
  match q:
    case False{}:
      {==}
    case True{}:
      %t : {_ == False{} : Bool}
      %Equal.sym(Nat, p, U32.to_nat(i), K.eq.nat(p, U32.to_nat(i), e)) : No(Re.Told.has(Re.Told.links(), Gr.U(_)))
      %Dv.U32.nat(i) : No(Re.Told.has(Re.Told.links(), _))
      n

def beside(+k: Nat, +p: Nat, +x: Nat, h: Gc.Alt(Gc.Le(1n+p, x), Gc.Le(1n+x, p))) -> Gc.Alt(Gc.Le(1n+Nat.add(k, p), Nat.add(k, x)), Gc.Le(Nat.add(Nat.add(k, x), 1n), Nat.add(k, p))):
  match h:
    case Inl{+l}:
      Inl{Li.le([k, p, x], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (l, Unit{}), {==})}
    case Inr{+l}:
      Inr{Li.le([k, p, x], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.k{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (l, Unit{}), {==})}

def links(ls: List<&2, U32>, +a: Nat, +two: Nat, +j: U32, +p: Nat, +e: {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), p) : Nat}, +t: S.Yes(Re.Told.has(Re.Told.links(), Gr.U(p))), h: Re.Links.miss(ls)) -> No(Zo.Zones.have(Re.Link.zones(ls, a, two), T.Touch{True{}, 0, j})):
  match ls h:
    case Nil{} _:
      {==}
    case Con{+i, +rest} Tuple{+n, h}:
      +k = Nat.add(a, Sl.Slice.links(two))
      +x = Nat.add(k, U32.to_nat(i))
      Me2.or.no(Zo.Zone.has(Zo.Zone{True{}, 0, x, 1n}, T.Touch{True{}, 0, j}), Zo.Zones.have(Re.Link.zones(rest, a, two), T.Touch{True{}, 0, j}),
        V.out.one(True{}, 0, x, 1n, U32.to_nat(j), x, Nat.add(x, 1n), Inr{(K.le.refl(x), K.le.refl(Nat.add(x, 1n)))},
          (%Equal.sym(Nat, U32.to_nat(j), Nat.add(k, p), e) : Gc.Alt(Gc.Le(1n+_, x), Gc.Le(Nat.add(x, 1n), _)); beside(k, p, U32.to_nat(i), V.order(p, U32.to_nat(i), other(Nat.is_eq(p, U32.to_nat(i)), i, p, {==}, n, t))))),
        links(rest, a, two, j, p, e, t, h))

# the zones that are not in control
def rest.low(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +gone: Re.Spots()) ->
  V.Low(List.append(&2, Zo.Zone, Re.Rec.zones(rs), List.append(&2, Zo.Zone, Sa.Arrays(l), List.append(&2, Zo.Zone, Sa.Spots(gone), Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))))), 0n, 0n):
  +z = Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))
  V.low.app(Re.Rec.zones(rs), List.append(&2, Zo.Zone, Sa.Arrays(l), List.append(&2, Zo.Zone, Sa.Spots(gone), z)), 0n, 0n, V.low.recs(rs, 0n, 0n),
    V.low.app(Sa.Arrays(l), List.append(&2, Zo.Zone, Sa.Spots(gone), z), 0n, 0n, V.low.arrays(l, 0n, 0n), V.low.app(Sa.Spots(gone), z, 0n, 0n, V.low.spots(gone, 0n, 0n), V.low.spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)), 0n, 0n))))

def in.slice(+two: Nat, +p: Nat, h: Gc.Le(1n+p, 128n)) -> Gc.Le(1n+Nat.add(Sl.Slice.links(two), p), Sl.Slice.size(two)):
  %K.add.comm(Sl.Slice.links(two), 128n) : Gc.Le(1n+Nat.add(Sl.Slice.links(two), p), _)
  %K.add.succ(Sl.Slice.links(two), p) : Gc.Le(_, Nat.add(Sl.Slice.links(two), 128n))
  K.le.mono(Sl.Slice.links(two), 1n+p, 128n, h)

# LEMMA: the turn of l does not write its board
def own(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +miss: Re.Links.miss(ls), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hl: Gc.Le(1n+l, 64n), b: Board(p), h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) ->
  Sp.Same(u, w, 0, U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(N.Prog.two(g)))), Gr.U(Nat.add(Sl.Slice.links(N.Prog.two(g)), p)))):
  (+t, (+lo, +hi)) = b
  +two = N.Prog.two(g)
  +a = Nat.mul(l, Sl.Slice.size(two))
  +k = Nat.add(a, Sl.Slice.links(two))
  +q = Nat.add(Sl.Slice.links(two), p)
  +j = U32.add(Gr.U(a), Gr.U(q))
  +hq = {in.slice(two, p, hi) : Gc.Le(1n+q, Sl.Slice.size(two))}
  +e = {Equal.trans(Nat, U32.to_nat(j), Nat.add(a, q), Nat.add(k, p), V.here(l, two, q, V.places.fit(l, two, q, hl, hq, V.fits(two, room))), Equal.sym(Nat, Nat.add(k, p), Nat.add(a, q), K.add.assoc(a, Sl.Slice.links(two), p))) : {U32.to_nat(j) == Nat.add(k, p) : Nat}}
  +r = List.append(&2, Zo.Zone, Re.Rec.zones(rs), List.append(&2, Zo.Zone, Sa.Arrays(l), List.append(&2, Zo.Zone, Sa.Spots(gone), Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))))))
  +c = {T.Touch{True{}, 0, j} : T.Touch}
  Pl.keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w, 0, j,
    have.app(Sa.Control(a, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, a, two), r), c,
      V.out(Sa.Control(a, two), j, a, Nat.add(k, 104n), control(a, two), Inr{(%Equal.sym(Nat, U32.to_nat(j), Nat.add(k, p), e) : Gc.Le(Nat.add(k, 104n), _); K.le.mono(k, 104n, p, K.le.trans(104n, 109n, p, {==}, lo)))}),
      have.app(Re.Link.zones(ls, a, two), r, c, links(ls, a, two, j, p, e, t, miss), V.out(r, j, 0n, 0n, rest.low(g, l, cs, rs, gone), Inr{K.le.add(0n, U32.to_nat(j))}))), h)

# Any lane
# --------

def slot.if(q: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +p: Nat, +e: {Nat.is_eq(m, l) == q : Bool}, +miss: Re.Links.miss(ls), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hm: Gc.Le(1n+m, 64n), +hp: Gc.Le(1n+p, 128n), b: Gc.Alt(Board(p), No(q)), +h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) ->
  Sp.Same(u, w, 0, U32.add(Gr.U(Nat.mul(m, Sl.Slice.size(N.Prog.two(g)))), Gr.U(Nat.add(Sl.Slice.links(N.Prog.two(g)), p)))):
  match q b:
    case False{} _:
      V.word(g, l, rs, ls, gone, cs, u, w, m, Nat.add(Sl.Slice.links(N.Prog.two(g)), p), fine, room, hm, e, in.slice(N.Prog.two(g), p, hp), h)
    case True{} Inl{+b1}:
      +n = K.eq.nat(m, l, e)
      %Equal.sym(Nat, m, l, n) : Sp.Same(u, w, 0, U32.add(Gr.U(Nat.mul(_, Sl.Slice.size(N.Prog.two(g)))), Gr.U(Nat.add(Sl.Slice.links(N.Prog.two(g)), p))))
      own(g, l, rs, ls, gone, cs, u, w, p, miss, fine, room, (%n : Gc.Le(1n+_, 64n); hm), b1, h)
    case True{} Inr{f}:
      K.ft(Sp.Same(u, w, 0, U32.add(Gr.U(Nat.mul(m, Sl.Slice.size(N.Prog.two(g)))), Gr.U(Nat.add(Sl.Slice.links(N.Prog.two(g)), p)))), f)

# LEMMA: a link of the lane m stays, when it is one of the board, or m is not the lane l
def slot(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +p: Nat, +x: U32, +miss: Re.Links.miss(ls), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hm: Gc.Le(1n+m, 64n), +hp: Gc.Le(1n+p, 128n), b: Gc.Alt(Board(p), No(Nat.is_eq(m, l))), +h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), s: Bt.Slot.is(u, N.Prog.two(g), m, p, x)) ->
  Bt.Slot.is(w, N.Prog.two(g), m, p, x):
  +two = N.Prog.two(g)
  +a = Nat.mul(m, Sl.Slice.size(two))
  +q = Nat.add(Sl.Slice.links(two), p)
  %Equal.sym(U32, Gr.U(Nat.add(a, q)), U32.add(Gr.U(a), Gr.U(q)), Gr.nat(a, q)) : {Me.Read(w, 0, _) == Some{x} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, U32.add(Gr.U(a), Gr.U(q))), Me.Read(u, 0, U32.add(Gr.U(a), Gr.U(q))), Some{x}, V.same.read(u, w, 0, U32.add(Gr.U(a), Gr.U(q)), slot.if(Nat.is_eq(m, l), g, l, rs, ls, gone, cs, u, w, m, p, {==}, miss, fine, room, hm, hp, b, h)),
    (%Gr.nat(a, q) : {Me.Read(u, 0, _) == Some{x} : Maybe<&2, U32>}; s))

def below(+p: Nat, h: Board(p)) -> Gc.Le(1n+p, 128n):
  (_, (_, x)) = h
  x

# LEMMA: the boards show what they did. m: the lane of the first one of xs
def shown(xs: List<&2, U32>, +m: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: Bool, +e: U32, +miss: Re.Links.miss(ls), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hm: Gc.Le(Nat.add(List.length(&2, U32, xs), m), 64n), +h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), s: Bt.Shown(xs, m, u, N.Prog.two(g), b, e)) ->
  Bt.Shown(xs, m, w, N.Prog.two(g), b, e):
  match xs s:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{+y, Tuple{+a, +c}}, s}:
      +bd = {place(b, 0n, {==}) : Board(Bt.Place(b, 0n))}
      ((y, (slot(g, l, rs, ls, gone, cs, u, w, m, Bt.Place(b, 0n), y, miss, fine, room, K.le.trans(1n+m, 1n+Nat.add(List.length(&2, U32, rest), m), 64n, K.le.right(List.length(&2, U32, rest), m), hm), below(Bt.Place(b, 0n), bd), Inl{bd}, h, a), c)),
        shown(rest, 1n+m, g, l, rs, ls, gone, cs, u, w, b, e, miss, fine, room, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, rest), 1n+m), 1n+Nat.add(List.length(&2, U32, rest), m), K.add.succ(List.length(&2, U32, rest), m)) : Gc.Le(_, 64n); hm), h, s))

def back(b: Bool, +p: Nat, h: Gc.Le(p, 8n)) -> Gc.Le(1n+Bt.Place(b, p), 128n):
  match b:
    case False{}:
      K.le.trans(p, 8n, 18n, h, {==})
    case True{}:
      K.le.trans(p, 8n, 13n, h, {==})

# LEMMA: somebody gets the offer id, and the lane that made it has not had its turn
def taken(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: Nat, +id: Nat, +miss: Re.Links.miss(ls), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w),
  h: N.Taken(N.Turn{g, q, s, r, e, wd}, o, u, id)) -> N.Taken(N.Turn{g, q, s, r, e, wd}, o, w, id):
  match h:
    case Tuple{+xs, Tuple{+m, Tuple{+j, Tuple{+i, Tuple{Tuple{+a1, +a2}, Tuple{a3, Tuple{+a4, Tuple{+a5, a6}}}}}}}}:
      +b = U32.is_eq(N.Other(r), 1)
      +p = Bt.Place(b, 1n+i)
      (xs, (m, (j, (i, ((a1, a2), (shown(xs, 0n, g, l, rs, ls, gone, cs, u, w, b, e, miss, fine, room, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, xs), 0n), List.length(&2, U32, xs), K.add.zero(List.length(&2, U32, xs))) : Gc.Le(_, 64n); K.le.trans(List.length(&2, U32, xs), wd, 64n, a4, hw)), k, a3),
        (a4, (a5, slot(g, l, rs, ls, gone, cs, u, w, j, p, S.Bytes(id), miss, fine, room, K.le.trans(1n+j, wd, 64n, a2, hw), back(b, 1n+i, St.few.word(Gr.Nth(j, xs), i, St.takes.last(xs, m, j, i, a5))), Inr{St.later(l, j, o, ho, a1)}, k, a6)))))))))

def opens(ids: Re.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: Nat, +owns: Re.Nats(), +miss: Re.Links.miss(ls), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w),
  h: N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, u)) -> N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, w):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{Inl{a}, h}:
      (Inl{a}, opens(rest, g, q, s, r, e, wd, l, rs, ls, gone, cs, u, w, o, owns, miss, fine, room, ho, hw, k, h))
    case Con{+id, +rest} Tuple{Inr{a}, h}:
      (Inr{taken(g, q, s, r, e, wd, l, rs, ls, gone, cs, u, w, o, id, miss, fine, room, ho, hw, k, a)}, opens(rest, g, q, s, r, e, wd, l, rs, ls, gone, cs, u, w, o, owns, miss, fine, room, ho, hw, k, h))

def opens.of(+ids: Re.Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: Nat, +owns: Re.Nats(), +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +miss: Re.Links.miss(ls), st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w),
  h: N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, u)) -> N.Opens.now(ids, N.Turn{g, q, s, r, e, wd}, o, owns, w):
  match st:
    case Tuple{Tuple{_, +room}, Tuple{+k, Tuple{_, Tuple{_, Tuple{+fine, _}}}}}:
      opens(ids, g, q, s, r, e, wd, l, rs, ls, gone, cs, u, w, o, owns, miss, fine, room, ho, hw, k, h)

# LAW: the offers that nobody has
def opens.law() -> Rr.Opens.law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +miss => +ids => +owns => +o => +ho => +hw => h =>
    opens.of(ids, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, o, owns, ho, hw, miss, st, h)
