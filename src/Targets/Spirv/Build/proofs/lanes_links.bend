import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/still.bend as St

# The words of the areas are links of a view
# ==========================================
#
# The laws of words (../../Machine/proofs/areas_run.bend) speak of the area 1, the links of the slice. The state speaks of a view of the slice (S.View.of, S.Link.is). half: a half of the words before the links.

def Half(+half: Nat, +two: Nat) -> Data:
  {Nat.double(half) == Sl.Slice.links(two) : Nat}

def Areas(+half: Nat) -> Ar.Areas():
  [Ar.Area{True{}, 0n, 128}, Ar.Area{True{}, half, 128}]

def Start(+l: Nat, +two: Nat) -> U32:
  Gr.U(Nat.mul(l, Sl.Slice.size(two)))

def fits(+two: Nat, sm: Sw.Small(two)) -> Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))):
  K.p2.fst(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm)

# the number of a link
def place(+two: Nat, +l: Nat, +half: Nat, +i: Nat, +eh: Half(half, two)) -> {Ar.Addr(Areas(half), Start(l, two), 1n, Gr.U(i)) == Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))) : U32}:
  +a = Nat.mul(l, Sl.Slice.size(two))
  +c = Sl.Slice.links(two)
  %Equal.sym(U32, Gr.U(Nat.add(a, Nat.add(c, i))), U32.add(Gr.U(a), Gr.U(Nat.add(c, i))), Gr.nat(a, Nat.add(c, i))) : {Ar.Addr(Areas(half), Start(l, two), 1n, Gr.U(i)) == _ : U32}
  %Equal.sym(U32, Gr.U(Nat.add(c, i)), U32.add(Gr.U(c), Gr.U(i)), Gr.nat(c, i)) : {Ar.Addr(Areas(half), Start(l, two), 1n, Gr.U(i)) == U32.add(Gr.U(a), _) : U32}
  %eh : {Ar.Addr(Areas(half), Start(l, two), 1n, Gr.U(i)) == U32.add(Gr.U(a), U32.add(Gr.U(_), Gr.U(i))) : U32}
  {==}

def slot(+cs: Mm.Buffers, +two: Nat, +l: Nat, +half: Nat, +i: Nat, +x: U32, +eh: Half(half, two), h: V.Holds(1n, Gr.U(i), x, Areas(half), Start(l, two), cs)) -> Bt.Slot.is(cs, two, l, i, x):
  %place(two, l, half, i, eh) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}
  K.p2.fst({Me.Read(cs, 0, Ar.Addr(Areas(half), Start(l, two), 1n, Gr.U(i))) == Some{x} : Maybe<&2, U32>}, {Ar.Has(Areas(half), 1n, Gr.U(i)) == True{} : Bool}, h)

# a word of the list is a link of the view u
def link(+ps: V.Cells(), +cs: Mm.Buffers, +two: Nat, +l: Nat, +half: Nat, +u: Mm.Buffers, +i: Nat, +x: U32, +eh: Half(half, two), +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, u), +hi: Li.Le(1n+i, 128n), +al: V.All(ps, Areas(half), Start(l, two), cs), f: {V.Find(ps, 1n, Gr.U(i)) == Some{Ar.Num{x}} : Maybe<&2, Ar.Val>}) -> S.Link.is(u, two, Gr.U(i), x):
  Sw.slot.link(cs, l, two, u, i, x, fits(two, sm), hi, vw, slot(cs, two, l, half, i, x, eh, V.find(ps, 1n, Gr.U(i), Ar.Num{x}, Areas(half), Start(l, two), cs, al, f)))

# and a link is such a word
def holds(+bs: Mm.Buffers, +two: Nat, +l: Nat, +half: Nat, +v: Mm.Buffers, +i: Nat, +x: U32, +eh: Half(half, two), +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), h: S.Link.is(v, two, Gr.U(i), x), +g: {Ar.Has(Areas(half), 1n, Gr.U(i)) == True{} : Bool}) -> V.Holds(1n, Gr.U(i), x, Areas(half), Start(l, two), bs):
  ((%Equal.sym(U32, Ar.Addr(Areas(half), Start(l, two), 1n, Gr.U(i)), Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))), place(two, l, half, i, eh)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; Sw.link.slot(bs, l, two, v, i, x, fits(two, sm), vw, h)), g)

def there.of(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +i: Nat, +hi: Li.Le(1n+i, 128n), +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), h: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, U32.add(Start(l, two), Gr.U(Nat.add(Sl.Slice.links(two), i)))) == Some{x} : Maybe<&2, U32>}>) -> Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(i), x)>:
  match h:
    case (+x, +e):
      (x, Sw.slot.link(bs, l, two, v, i, x, f, hi, vw,
        (%Equal.sym(U32, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))), U32.add(Start(l, two), Gr.U(Nat.add(Sl.Slice.links(two), i))), Gr.nat(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; e)))

# each link of a slice is there
def there(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +i: Nat, +hi: Li.Le(1n+i, 128n), +sm: Sw.Small(two), vw: S.View.of(bs, l, two, v)) -> Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(i), x)>:
  match sm vw:
    case Tuple{+f, +g} Tuple{+w, (+s, +o)}:
      +p = Nat.add(Sl.Slice.links(two), i)
      there.of(bs, two, l, v, i, hi, f, (w, (s, o)), Sw.there.word(v, bs, bs, Start(l, two), Sl.Slice.size(two), p, f, g, K.le.lt(p, Sl.Slice.size(two), Sl.link.word(two, i, hi)), w, s, {==}))

# A link that is none of the words of the list stays
# ---------------------------------------------------

def Free(ps: V.Cells(), +i: U32, +rs: Ar.Areas()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{V.Cell{+r, +q, _}, rest}:
      (Ar.Has(rs, r, q) && Bool.not(V.Same(r, q, 1n, i))) && Free(rest, i, rs)

def misses(ps: V.Cells(), +i: U32, +rs: Ar.Areas(), +s: U32, +fi: Ar.Areas.fine(rs), +g: {Ar.Has(rs, 1n, i) == True{} : Bool}, +c: {Ar.Buf(rs, 1n) == 0 : U32}, +h: L.Yes(Free(ps, i, rs))) -> R.Miss(ps, rs, s, 0, Ar.Addr(rs, s, 1n, i)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{V.Cell{+r, +q, +w}, +rest}:
      +h1 = {K.and.l(Ar.Has(rs, r, q) && Bool.not(V.Same(r, q, 1n, i)), Free(rest, i, rs), h) : L.Yes(Ar.Has(rs, r, q) && Bool.not(V.Same(r, q, 1n, i)))}
      ((%c : {W.Apart(Ar.Buf(rs, r), Ar.Addr(rs, s, r, q), _, Ar.Addr(rs, s, 1n, i)) == True{} : Bool}; R.apart(rs, s, r, q, 1n, i, fi, K.and.l(Ar.Has(rs, r, q), Bool.not(V.Same(r, q, 1n, i)), h1), g, R.not.true(V.Same(r, q, 1n, i), K.and.r(Ar.Has(rs, r, q), Bool.not(V.Same(r, q, 1n, i)), h1)))),
        misses(rest, i, rs, s, fi, g, c, K.and.r(Ar.Has(rs, r, q) && Bool.not(V.Same(r, q, 1n, i)), Free(rest, i, rs), h)))

# A word of the first lane
# ------------------------

# as First of ../../Machine/group.bend: the word c and the bank after the links of the first lane, on the slice of any lane
def Told(+c: U32) -> Sh.Exp:
  G.First(Ma.Add(G.K(c), G.V(G.Bank())))

def back(+s: U32, +h: U32, +q: U32) -> {U32.add(s, U32.add(h, U32.add(0, U32.sub(q, s)))) == U32.add(h, q) : U32}:
  %Equal.sym(U32, U32.add(0, U32.sub(q, s)), U32.sub(q, s), Gr.zero.l(U32.sub(q, s))) : {U32.add(s, U32.add(h, _)) == U32.add(h, q) : U32}
  %Equal.sym(U32, U32.add(s, U32.add(h, U32.sub(q, s))), U32.add(h, U32.add(s, U32.sub(q, s))), Gr.swap(h, s, U32.sub(q, s))) : {_ == U32.add(h, q) : U32}
  %Equal.sym(U32, U32.add(s, U32.sub(q, s)), U32.add(U32.sub(q, s), s), Gr.comm(s, U32.sub(q, s))) : {U32.add(h, _) == U32.add(h, q) : U32}
  %Equal.sym(U32, U32.add(U32.sub(q, s), s), q, Gr.back(q, s)) : {U32.add(h, _) == U32.add(h, q) : U32}
  {==}

def Told.facts(+s: U32, +b: Bool) -> V.Facts():
  [V.Fact{G.Rel(), Ar.Wrd{1n, 0}}, V.Fact{G.Base(), Ar.Num{s}}, V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}]

def told(+c: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +half: Nat, +s: U32, +n: U32, +b: Bool, +x: U32, +eh: Half(half, two), +fi: Ar.Areas.fine(Areas(half)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Told.facts(s, b), Areas(half)), vs), +h: S.Link.is(bs, two, U32.add(c, Me.Bit(b)), x)) -> {V.Num(Told(c), n, vs, bs) == Some{x} : Maybe<&2, U32>}:
  +q = U32.add(c, Me.Bit(b))
  +e = Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(c), G.V(G.Bank())), G.V(G.Base())))
  +w = {Ar.Wrd{1n, U32.add(0, U32.sub(q, s))} : Ar.Val}
  +i = Ar.Real(w, Areas(half))
  +su = {(ha, ({==}, (V.known(Told.facts(s, b), vs, G.Base(), Ar.Num{s}, Areas(half), ha, {==}), Unit{}))) : R.Sure(Nil{}, vs, Told.facts(s, b), Nil{}, bs, Areas(half), s)}
  Equal.trans(Maybe<&2, U32>, V.Num(Told(c), n, vs, bs), Me.Read(bs, 0, U32.add(s, i)), Some{x},
    St.word(e, n, vs, bs, s, i, R.base(Nil{}, vs, Told.facts(s, b), Nil{}, bs, Areas(half), s, r, su), R.value(e, n, Nil{}, vs, Told.facts(s, b), Nil{}, bs, Areas(half), s, w, r, fi, su, {==})),
    (%Equal.sym(U32, U32.add(s, i), U32.add(Gr.U(Nat.double(half)), q), back(s, Gr.U(Nat.double(half)), q)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>};
     %Equal.sym(Nat, Nat.double(half), Sl.Slice.links(two), eh) : {Me.Read(bs, 0, U32.add(Gr.U(_), q)) == Some{x} : Maybe<&2, U32>}; h))

# What the sizes give
# -------------------

def Halves(+two: Nat) -> Nat:
  Nat.add(64n, Nat.mul(16n, two))

def twice(+two: Nat) -> {Nat.mul(32n, two) == Nat.add(Nat.mul(16n, two), Nat.mul(16n, two)) : Nat}:
  Li.lineq([two], Li.Ex.mul{32n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.mul{16n, Li.Ex.v{0n}}}, {==})

def halves(+two: Nat) -> Half(Halves(two), two):
  %Equal.sym(Nat, Nat.mul(32n, two), Nat.add(Nat.mul(16n, two), Nat.mul(16n, two)), twice(two)) : {Nat.double(Halves(two)) == Nat.add(128n, _) : Nat}
  Li.eq([Nat.mul(16n, two)], [], Li.E.d{Li.E.a{Li.E.k{64n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{128n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Unit{}, {==}, {==})

def ends(+two: Nat) -> {Ar.End(Halves(two), 128) == Sl.Slice.size(two) : Nat}:
  %Equal.sym(Nat, Nat.double(Halves(two)), Sl.Slice.links(two), halves(two)) : {Nat.add(_, 128n) == Sl.Slice.size(two) : Nat}
  Li.eq([Sl.Slice.links(two)], [], Li.E.a{Li.E.v{0n}, Li.E.k{128n}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Unit{}, {==}, {==})

def fine(+two: Nat, sm: Sw.Small(two)) -> Ar.Areas.fine(Areas(Halves(two))):
  +z = Sl.Slice.size(two)
  +g = {K.p2.snd(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm) : Sc.Yes(Nu.fits(Nm.n30(), z))}
  +w = {(%Equal.sym(Nat, Ar.End(Halves(two), 128), z, ends(two)) : {Nu.fits(Nm.n32(), Nat.double(Nat.double(_))) == True{} : Bool}; No.fits.double(Nat.double(z), Nm.n31(), No.fits.double(z, Nm.n30(), g))) : {Nu.fits(Nm.n32(), Nat.double(Nat.double(Ar.End(Halves(two), 128)))) == True{} : Bool}}
  +a = {(%Equal.sym(Nat, Nat.double(Halves(two)), Sl.Slice.links(two), halves(two)) : Li.Le(128n, _); Li.lin([two], [], Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, {==}, {==})) : Li.Le(128n, Nat.double(Halves(two)))}
  (({==}, {==}), (((%Equal.sym(Bool, Nat.is_le(128n, Nat.double(Halves(two))), True{}, a) : {_ || Nat.is_le(Ar.End(Halves(two), 128), 0n) == True{} : Bool}; {==}), Unit{}), ((w, {==}), (Unit{}, Unit{}))))
