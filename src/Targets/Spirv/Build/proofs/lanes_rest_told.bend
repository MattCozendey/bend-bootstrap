# What stays of the state: one word that the state names
# ======================================================
#
# For ./lanes_rest_boards.bend. LEMMA word: a turn of the lane l writes none of the words Bank.links() of ./lanes_rest.bend, in the slice of any lane, also in its own. LEMMA slot, link and first say so of a word that has a value.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saved_memory.bend as Ms
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# what the clauses on control need of Re.Step
def Pre(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Re.Room(N.Prog.two(g)), Gc.And(Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), Gc.And(Re.Links.boards(ls), Re.Links.fine(ls))))

def pre(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), miss: Re.Links.boards(ls)) -> Pre(g, l, rs, ls, gone, cs, u, w):
  match st:
    case Tuple{Tuple{_, r}, Tuple{k, Tuple{_, Tuple{_, Tuple{m, _}}}}}:
      (r, (k, (miss, m)))

# The numbers
# -----------

# apart from the n words from c on
def Apart(+q: Nat, +c: Nat, +n: Nat) -> Bool:
  Nat.is_le(1n+q, c) || Nat.is_le(Nat.add(c, n), q)

# the words of Sa.Control behind the machine
def Kept() -> List<&2, Gc.Spot>:
  [Gc.Spot{20n, 1n}, Gc.Spot{21n, 1n}, Gc.Spot{22n, 1n}, Gc.Spot{44n, 1n}, Gc.Spot{45n, 1n}, Gc.Spot{103n, 1n}, Gc.Spot{96n, 4n}]

def Aparts(xs: List<&2, Gc.Spot>, +q: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Gc.Spot{+c, +n}, rest}:
      Apart(q, c, n) && Aparts(rest, q)

def Ok(+q: Nat) -> Bool:
  Nat.is_le(1n+q, 128n) && Aparts(Kept(), q)

def Oks(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, rest}:
      Ok(U32.to_nat(x)) && Oks(rest)

def ok.if(b: Bool, +x: U32, +i: U32, +t: Bool, e: {U32.is_eq(x, i) == b : Bool}, a: Yes(Ok(U32.to_nat(x))), h: Yes(Bool.or(b, t)), next: Yes(t) -> Yes(Ok(U32.to_nat(i)))) -> Yes(Ok(U32.to_nat(i))):
  match b:
    case True{}:
      %Q.eq.of(x, i, e) : Yes(Ok(U32.to_nat(_)))
      a
    case False{}:
      next(h)

def ok(xs: List<&2, U32>, +i: U32, +g: Yes(Oks(xs)), h: Yes(Re.Told.has(xs, i))) -> Yes(Ok(U32.to_nat(i))):
  match xs:
    case Nil{}:
      K.ff(Yes(Ok(U32.to_nat(i))), h)
    case Con{+x, +rest}:
      ok.if(U32.is_eq(x, i), x, i, Re.Told.has(rest, i), {==}, K.and.l(Ok(U32.to_nat(x)), Oks(rest), g), h, t => ok(rest, i, K.and.r(Ok(U32.to_nat(x)), Oks(rest), g), t))

def Named(+q: U32) -> Data:
  Yes(Re.Told.has(Re.Bank.links(), q))

def fine(+q: U32, h: Named(q)) -> Yes(Ok(U32.to_nat(q))):
  ok(Re.Bank.links(), q, {==}, h)

def below(+q: U32, h: Named(q)) -> Gc.Le(1n+U32.to_nat(q), 128n):
  K.and.l(Nat.is_le(1n+U32.to_nat(q), 128n), Aparts(Kept(), U32.to_nat(q)), fine(q, h))

# The own slice
# -------------

def Far(+j: Nat, +a: Nat, +n: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+j, a), Gc.Le(Nat.add(a, n), j))

def far.or(b: Bool, +q: Nat, +c: Nat, +n: Nat, e: {Nat.is_le(1n+q, c) == b : Bool}, h: Yes(b || Nat.is_le(Nat.add(c, n), q))) -> Far(q, c, n):
  match b:
    case True{}:
      Inl{e}
    case False{}:
      Inr{h}

def far.of(+q: Nat, +c: Nat, +n: Nat, h: Yes(Apart(q, c, n))) -> Far(q, c, n):
  far.or(Nat.is_le(1n+q, c), q, c, n, {==}, h)

def far.no(+a: Nat, +n: Nat, +j: Nat, h: Far(j, a, n)) -> No(Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n))):
  match h:
    case Inl{e}:
      Ms.and.l(Nat.is_le(a, j), Nat.is_lt(j, Nat.add(a, n)), Ms.no.le(a, j, e))
    case Inr{e}:
      Ms.and.r(Nat.is_le(a, j), Nat.is_lt(j, Nat.add(a, n)), Ms.no.lt(j, Nat.add(a, n), e))

def Has(+zs: Zo.Zones(), +i: U32) -> Bool:
  Zo.Zones.have(zs, T.Touch{True{}, 0, i})

def At(+a: Nat, +two: Nat, +q: Nat) -> Nat:
  Nat.add(a, Nat.add(Sl.Slice.links(two), q))

def Zone(+b: Nat, +n: Nat) -> Zo.Zone:
  Zo.Zone{True{}, 0, b, n}

def place.no(+i: U32, +j: Nat, +b: Nat, +n: Nat, +e: {U32.to_nat(i) == j : Nat}, h: Far(j, b, n)) -> No(Zo.Zone.has(Zone(b, n), T.Touch{True{}, 0, i})):
  %Equal.sym(Nat, U32.to_nat(i), j, e) : No(Nat.is_le(b, _) && Nat.is_lt(_, Nat.add(b, n)))
  far.no(b, n, j, h)

def links.far(+a: Nat, +z: Nat, +q: Nat, +c: Nat, +n: Nat, h: Far(q, c, n)) -> Far(Nat.add(a, Nat.add(z, q)), Nat.add(Nat.add(a, z), c), n):
  match h:
    case Inl{e}:
      Inl{Li.le([a, z, q, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{3n}}, (e, Unit{}), {==})}
    case Inr{e}:
      Inr{Li.le([a, z, q, c, n], [Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{4n}}, Li.E.v{2n}}], Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{3n}}, Li.E.v{4n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, (e, Unit{}), {==})}

# n words from the word c behind the machine on
def links.no(+i: U32, +a: Nat, +two: Nat, +q: Nat, +c: Nat, +n: Nat, +e: {U32.to_nat(i) == At(a, two, q) : Nat}, h: Far(q, c, n)) -> No(Zo.Zone.has(Zone(Nat.add(Nat.add(a, Sl.Slice.links(two)), c), n), T.Touch{True{}, 0, i})):
  place.no(i, At(a, two, q), Nat.add(Nat.add(a, Sl.Slice.links(two)), c), n, e, links.far(a, Sl.Slice.links(two), q, c, n, h))

# the place of the machine
def machine.no(+i: U32, +a: Nat, +two: Nat, +q: Nat, +e: {U32.to_nat(i) == At(a, two, q) : Nat}) -> No(Zo.Zone.has(Zone(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)), T.Touch{True{}, 0, i})):
  +m = Nat.mul(32n, two)
  place.no(i, At(a, two, q), Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n), e,
    Inr{Li.le([a, m, q], Nil{}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.a{Li.E.k{122n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{2n}}}, Unit{}, {==})})

def Own(+a: Nat, +two: Nat, +c: Nat, +n: Nat) -> Zo.Zone:
  Zone(Nat.add(Nat.add(a, Sl.Slice.links(two)), c), n)

# zones of words behind the machine: where, and how many
def Runs(xs: List<&2, Gc.Spot>, +a: Nat, +two: Nat) -> Zo.Zones():
  match xs:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{+c, +n}, rest}:
      Con{Own(a, two, c, n), Runs(rest, a, two)}

def runs.no(xs: List<&2, Gc.Spot>, +i: U32, +a: Nat, +two: Nat, +q: Nat, +e: {U32.to_nat(i) == At(a, two, q) : Nat}, +h: Yes(Aparts(xs, q))) -> No(Has(Runs(xs, a, two), i)):
  match xs:
    case Nil{}:
      {==}
    case Con{Gc.Spot{+c, +n}, +rest}:
      Ms.or.no(Zo.Zone.has(Own(a, two, c, n), T.Touch{True{}, 0, i}), Has(Runs(rest, a, two), i), links.no(i, a, two, q, c, n, e, far.of(q, c, n, K.and.l(Apart(q, c, n), Aparts(rest, q), h))), runs.no(rest, i, a, two, q, e, K.and.r(Apart(q, c, n), Aparts(rest, q), h)))

# what the lane keeps for itself
def control.no(+i: U32, +a: Nat, +two: Nat, +q: Nat, +e: {U32.to_nat(i) == At(a, two, q) : Nat}, +h: Yes(Aparts(Kept(), q))) -> No(Has(Sa.Control(a, two), i)):
  Ms.or.no(Zo.Zone.has(Zone(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)), T.Touch{True{}, 0, i}), Has(Runs(Kept(), a, two), i), machine.no(i, a, two, q, e), runs.no(Kept(), i, a, two, q, e, h))

def far.next(+q: Nat, +c: Nat, h: Far(q, c, 1n)) -> Far(1n+q, 1n+c, 1n):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{e}

# two numbers that are not the same
def far.ne(q: Nat, c: Nat, h: No(Nat.is_eq(q, c))) -> Far(q, c, 1n):
  match q c:
    case 0n 0n:
      K.ft(Far(0n, 0n, 1n), h)
    case 0n 1n+c:
      Inl{K.le.of_zero(c)}
    case 1n+q 0n:
      Inr{K.le.of_zero(q)}
    case 1n+(+q) 1n+(+c):
      far.next(q, c, far.ne(q, c, h))

def nat.eq(+q: U32, +c: U32, +e: {Nat.is_eq(U32.to_nat(q), U32.to_nat(c)) == True{} : Bool}) -> {q == c : U32}:
  %Equal.sym(U32, c, Gr.U(U32.to_nat(c)), Dv.U32.nat(c)) : {q == _ : U32}
  %K.eq.nat(U32.to_nat(q), U32.to_nat(c), e) : {q == Gr.U(_) : U32}
  Dv.U32.nat(q)

# a word that the state names is not one that it does not name
def ne.if(b: Bool, +q: U32, +c: U32, +e: {Nat.is_eq(U32.to_nat(q), U32.to_nat(c)) == b : Bool}, +h: Named(q), +n: No(Re.Told.has(Re.Bank.links(), c))) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Re.Told.has(Re.Bank.links(), c), False{}, (%nat.eq(q, c, e) : {True{} == Re.Told.has(Re.Bank.links(), _) : Bool}; Equal.sym(Bool, Re.Told.has(Re.Bank.links(), q), True{}, h)), n)

def miss.no(ls: List<&2, U32>, +i: U32, +a: Nat, +two: Nat, +q: U32, +e: {U32.to_nat(i) == At(a, two, U32.to_nat(q)) : Nat}, +h: Named(q), f: Re.Links.boards(ls)) -> No(Has(Re.Link.zones(ls, a, two), i)):
  match ls f:
    case Nil{} _:
      {==}
    case Con{+c, +rest} Tuple{+n, r}:
      Ms.or.no(Zo.Zone.has(Own(a, two, U32.to_nat(c), 1n), T.Touch{True{}, 0, i}), Has(Re.Link.zones(rest, a, two), i),
        links.no(i, a, two, U32.to_nat(q), U32.to_nat(c), 1n, e, far.ne(U32.to_nat(q), U32.to_nat(c), ne.if(Nat.is_eq(U32.to_nat(q), U32.to_nat(c)), q, c, {==}, h, n))),
        miss.no(rest, i, a, two, q, e, h, r))

# the memory and the arrays are no control
def recs.no(rs: Re.Recs(), +i: U32) -> No(Has(Re.Rec.zones(rs), i)):
  match rs:
    case Nil{}:
      {==}
    case Con{Re.Rec{_, _, _}, rest}:
      recs.no(rest, i)

def spots.no(ps: Re.Spots(), +i: U32) -> No(Has(Sa.Spots(ps), i)):
  match ps:
    case Nil{}:
      {==}
    case Con{Gc.Spot{_, _}, rest}:
      spots.no(rest, i)

def arrays.no(l: Nat, +i: U32) -> No(Has(Sa.Arrays(l), i)):
  match l:
    case 0n:
      {==}
    case 1n+_:
      {==}

def app.if(b: Bool, +r: Bool, +t: Bool, h: No(b || r), next: No(r) -> No(t)) -> No(b || t):
  match b:
    case True{}:
      K.ft(No(True{}), h)
    case False{}:
      next(h)

def app.no(xs: Zo.Zones(), +ys: Zo.Zones(), +i: U32, h: No(Has(xs, i)), +g: No(Has(ys, i))) -> No(Has(List.append(&2, Zo.Zone, xs, ys), i)):
  match xs:
    case Nil{}:
      g
    case Con{+x, +rest}:
      app.if(Zo.Zone.has(x, T.Touch{True{}, 0, i}), Has(rest, i), Has(List.append(&2, Zo.Zone, rest, ys), i), h, r => app.no(rest, ys, i, r, g))

def zones.no(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +i: U32, +q: U32, +e: {U32.to_nat(i) == At(Nat.mul(l, Sl.Slice.size(N.Prog.two(g))), N.Prog.two(g), U32.to_nat(q)) : Nat}, +h: Named(q), +m: Re.Links.boards(ls)) -> No(Has(Re.Zones(g, l, cs, rs, ls, gone), i)):
  +two = N.Prog.two(g)
  +a = Nat.mul(l, Sl.Slice.size(two))
  +ps = S.Spaces.spans(Re.Lanes.only(N.Cells.lanes(cs), l), N.Prog.layout(g))
  +z1 = List.append(&2, Zo.Zone, Sa.Spots(gone), Sa.Spots(ps))
  +z2 = List.append(&2, Zo.Zone, Sa.Arrays(l), z1)
  +z3 = List.append(&2, Zo.Zone, Re.Rec.zones(rs), z2)
  app.no(Sa.Control(a, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, a, two), z3), i, control.no(i, a, two, U32.to_nat(q), e, K.and.r(Nat.is_le(1n+U32.to_nat(q), 128n), Aparts(Kept(), U32.to_nat(q)), fine(q, h))),
    app.no(Re.Link.zones(ls, a, two), z3, i, miss.no(ls, i, a, two, q, e, h, m), app.no(Re.Rec.zones(rs), z2, i, recs.no(rs, i), app.no(Sa.Arrays(l), z1, i, arrays.no(l, i), app.no(Sa.Spots(gone), Sa.Spots(ps), i, spots.no(gone, i), spots.no(ps, i))))))

# One word
# --------

def link.in(+two: Nat, +q: Nat, h: Gc.Le(1n+q, 128n)) -> Gc.Le(1n+Nat.add(Sl.Slice.links(two), q), Sl.Slice.size(two)):
  Li.le([Sl.Slice.links(two), q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{128n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, (h, Unit{}), {==})

def Place(+two: Nat, +k: Nat, +q: U32) -> U32:
  Gr.U(At(Nat.mul(k, Sl.Slice.size(two)), two, U32.to_nat(q)))

def word.if(b: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +q: U32, +hk: Gc.Le(1n+k, 64n), +hq: Named(q), +e: {Nat.is_eq(k, l) == b : Bool}, +room: Re.Room(N.Prog.two(g)), +ks: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +m: Re.Links.boards(ls), +fi: Re.Links.fine(ls)) -> Sp.Same(u, w, 0, Place(N.Prog.two(g), k, q)):
  match b:
    case False{}:
      +two = N.Prog.two(g)
      +p = Nat.add(Sl.Slice.links(two), U32.to_nat(q))
      %Equal.sym(U32, Gr.U(Nat.add(Nat.mul(k, Sl.Slice.size(two)), p)), U32.add(Gr.U(Nat.mul(k, Sl.Slice.size(two))), Gr.U(p)), Gr.nat(Nat.mul(k, Sl.Slice.size(two)), p)) : Sp.Same(u, w, 0, _)
      V.word(g, l, rs, ls, gone, cs, u, w, k, p, fi, room, hk, e, link.in(two, U32.to_nat(q), below(q, hq)), ks)
    case True{}:
      +two = N.Prog.two(g)
      +p = Nat.add(Sl.Slice.links(two), U32.to_nat(q))
      +j = Place(two, k, q)
      Pl.keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w, 0, j, zones.no(g, l, rs, ls, gone, cs, j, q,
        (%K.eq.nat(k, l, e) : {U32.to_nat(j) == Nat.add(Nat.mul(_, Sl.Slice.size(two)), p) : Nat}; Pc.to.u(Nat.add(Nat.mul(k, Sl.Slice.size(two)), p), V.places.fit(k, two, p, hk, link.in(two, U32.to_nat(q), below(q, hq)), V.fits(two, room)))), hq, m), ks, {==})

# LEMMA
def word(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +q: U32, +hk: Gc.Le(1n+k, 64n), +hq: Named(q), h: Pre(g, l, rs, ls, gone, cs, u, w)) -> Sp.Same(u, w, 0, Place(N.Prog.two(g), k, q)):
  match h:
    case Tuple{r, Tuple{a, Tuple{m, f}}}:
      word.if(Nat.is_eq(k, l), g, l, rs, ls, gone, cs, u, w, k, q, hk, hq, {==}, r, a, m, f)

def same.size(+u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +j: U32, h: Sp.Same(u, w, b, j)) -> {W.Size(w, b) == W.Size(u, b) : Maybe<&2, U32>}:
  match h:
    case Tuple{_, a}:
      a

def Slot(+bs: Mm.Buffers, +two: Nat, +k: Nat, +q: U32, +x: U32) -> Data:
  Bt.Slot.is(bs, two, k, U32.to_nat(q), x)

# LEMMA
def slot(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +q: U32, +x: U32, +hk: Gc.Le(1n+k, 64n), +hq: Named(q), +h: Pre(g, l, rs, ls, gone, cs, u, w), s: Slot(u, N.Prog.two(g), k, q, x)) -> Slot(w, N.Prog.two(g), k, q, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, Place(N.Prog.two(g), k, q)), Me.Read(u, 0, Place(N.Prog.two(g), k, q)), Some{x}, V.same.read(u, w, 0, Place(N.Prog.two(g), k, q), word(g, l, rs, ls, gone, cs, u, w, k, q, hk, hq, h)), s)

def small(+two: Nat, +f: Re.Room(two)) -> Sw.Small(two):
  +z = Sl.Slice.size(two)
  +a = {Nm.fits.le(Nu.n30(), z, Nat.mul(64n, z), K.le.add(z, Nat.mul(63n, z)), f) : Yes(Nm.fits(Nu.n30(), z))}
  (Nm.fits.more(Nu.n30(), 2n, z, a), a)

def Pre.small(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Pre(g, l, rs, ls, gone, cs, u, w)) -> Sw.Small(N.Prog.two(g)):
  match h:
    case Tuple{r, _}:
      small(N.Prog.two(g), r)

def small.fits(+two: Nat, h: Sw.Small(two)) -> Yes(Nm.fits(Nu.n32(), Sl.Slice.size(two))):
  (a, _) = h
  a

def Pre.size(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +h: Pre(g, l, rs, ls, gone, cs, u, w)) -> Yes(Nm.fits(Nu.n32(), Sl.Slice.size(N.Prog.two(g)))):
  small.fits(N.Prog.two(g), Pre.small(g, l, rs, ls, gone, cs, u, w, h))

# LEMMA. Each lane has a view of what is there now
def view(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +v: Mm.Buffers, +hk: Gc.Le(1n+k, 64n), +h: Pre(g, l, rs, ls, gone, cs, u, w), vw: S.View.of(u, k, N.Prog.two(g), v)) -> Hp.Ex(Mm.Buffers, x => S.View.of(w, k, N.Prog.two(g), x)):
  Sw.view.move(k, N.Prog.two(g), v, u, w, Pre.small(g, l, rs, ls, gone, cs, u, w, h), vw, same.size(u, w, 0, Place(N.Prog.two(g), k, 109), word(g, l, rs, ls, gone, cs, u, w, k, 109, hk, {==}, h)))

def nat.link(+v: Mm.Buffers, +two: Nat, +q: U32, +x: U32, h: S.Link.is(v, two, q, x)) -> S.Link.is(v, two, Gr.U(U32.to_nat(q)), x):
  %Dv.U32.nat(q) : S.Link.is(v, two, _, x)
  h

def link.nat(+v: Mm.Buffers, +two: Nat, +q: U32, +x: U32, h: S.Link.is(v, two, Gr.U(U32.to_nat(q)), x)) -> S.Link.is(v, two, q, x):
  %Equal.sym(U32, q, Gr.U(U32.to_nat(q)), Dv.U32.nat(q)) : S.Link.is(v, two, _, x)
  h

# LEMMA. The lane k saw v, and sees v2 now
def link(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +q: U32, +x: U32, +hk: Gc.Le(1n+k, 64n), +hq: Named(q), +h: Pre(g, l, rs, ls, gone, cs, u, w), +a: S.View.of(u, k, N.Prog.two(g), v), +b: S.View.of(w, k, N.Prog.two(g), v2), s: S.Link.is(v, N.Prog.two(g), q, x)) -> S.Link.is(v2, N.Prog.two(g), q, x):
  +two = N.Prog.two(g)
  +f = Pre.size(g, l, rs, ls, gone, cs, u, w, h)
  link.nat(v2, two, q, x, Sw.slot.link(w, k, two, v2, U32.to_nat(q), x, f, below(q, hq), b, slot(g, l, rs, ls, gone, cs, u, w, k, q, x, hk, hq, h, Sw.link.slot(u, k, two, v, U32.to_nat(q), x, f, a, nat.link(v, two, q, x, s)))))

# LEMMA. A word of the first lane
def first(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: U32, +x: U32, +hq: Named(q), +h: Pre(g, l, rs, ls, gone, cs, u, w), s: S.Link.is(u, N.Prog.two(g), q, x)) -> S.Link.is(w, N.Prog.two(g), q, x):
  +two = N.Prog.two(g)
  link.nat(w, two, q, x, Sw.first.link(w, two, U32.to_nat(q), x, slot(g, l, rs, ls, gone, cs, u, w, 0n, q, x, {==}, hq, h, Sw.first.slot(u, two, U32.to_nat(q), x, nat.link(u, two, q, x, s)))))
