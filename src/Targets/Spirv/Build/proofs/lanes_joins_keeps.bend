import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/areas_eval.bend as Av
import ../../Machine/proofs/slice.bend as Sc
import ../../../../Shared/proofs/half.bend as Hf
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/keeps.bend as Ke
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_turn_end.bend as Te
import ./lanes_pops_turn.bend as Pt
import ./lanes_known_on.bend as Ko
import ./lanes_knows_on.bend as Kn
import ./lanes_lane.bend as L
import ./lanes_on_view.bend as V
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_rest.bend as Re
import ./lanes_turn_keeps.bend as Tk
import ./lanes_own_zones.bend as Oz
import ./lanes_save_keeps.bend as Sk
import ./lanes_save_quiet.bend as Sq

# A turn that writes one value in the frames of its lane, and the save after it, leave all else as it was
# =======================================================================================================
#
# Keeps of ./lanes_saved.bend for any zones that have those of Sa.Control: with only these, the memory and the arrays are the same.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Start(+l: Nat, +two: Nat) -> Nat:
  Nat.mul(l, Sl.Slice.size(two))

# zs has the zones of the slice
def All.in(xs: Zo.Zones(), +zs: Zo.Zones()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+z, rest}:
      Gc.And(Oz.In(zs, z), All.in(rest, zs))

def Low(+l: Nat, +two: Nat, +zs: Zo.Zones()) -> Data:
  All.in(Sa.Control(Start(l, two), two), zs)

def under(+a: Nat, +two: Nat, +n: Nat, +h: Gc.Le(1n+n, Sl.Slice.links(two))) -> Yes(Nat.is_lt(Nat.add(a, n), Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)))):
  K.le.lt(Nat.add(a, n), Nat.add(Nat.add(a, 6n), Nat.add(122n, Nat.mul(32n, two))), Li.lin([a, n, Nat.mul(32n, two)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}, Li.Ex.add{Li.Ex.k{122n}, Li.Ex.v{2n}}}, {==}, (h, {==})))

# a word of the machine or of the frames
def low(+l: Nat, +two: Nat, +zs: Zo.Zones(), +n: Nat, +h6: Gc.Le(6n, n), +h: Gc.Le(1n+n, Sl.Slice.links(two)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), i: Oz.In(zs, Zo.Zone{True{}, 0, Nat.add(Start(l, two), 6n), Nat.sub(Sl.Slice.links(two), 6n)})) -> Yes(Tt.Writes(zs, 0, U32.add(Ko.Start(l, two), Gr.U(n)))):
  +a = Start(l, two)
  +j = U32.add(Gr.U(a), Gr.U(n))
  +e = {Oz.place(l, two, n, hl, K.le.trans(1n+n, Sl.Slice.links(two), Sl.Slice.size(two), h, K.le.right(128n, Sl.Slice.links(two))), ro) : {U32.to_nat(j) == Nat.add(a, n) : Nat}}
  Oz.have(zs, Zo.Zone{True{}, 0, Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)}, T.Touch{True{}, 0, j}, i,
    (%Equal.sym(Nat, U32.to_nat(j), Nat.add(a, n), e) : Yes(Nat.is_le(Nat.add(a, 6n), _) && Nat.is_lt(_, Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n))));
      K.and.i(Nat.is_le(Nat.add(a, 6n), Nat.add(a, n)), Nat.is_lt(Nat.add(a, n), Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n))), K.le.mono(a, 6n, n, h6), under(a, two, n, h))))

# the word i behind the machine. n: its number
def link(+l: Nat, +two: Nat, +zs: Zo.Zones(), +i: U32, +n: Nat, +e: {Gr.U(n) == i : U32}, +hn: Gc.Le(1n+n, 128n), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), z: Oz.In(zs, Sa.One.word(Nat.add(Nat.add(Start(l, two), Sl.Slice.links(two)), n)))) -> Yes(Tt.Writes(zs, 0, U32.add(Ko.Start(l, two), U32.add(Ko.Rel(two), i)))):
  +j = U32.add(Ko.Start(l, two), U32.add(Ko.Rel(two), i))
  +a = Nat.add(Nat.add(Start(l, two), Sl.Slice.links(two)), n)
  Oz.have(zs, Sa.One.word(a), T.Touch{True{}, 0, j}, z, Oz.one.in(0, a, j, {==}, Oz.link.at(l, two, i, n, e, hn, hl, ro)))

def early(+two: Nat, +n: Nat, +h: Gc.Le(1n+n, 128n)) -> Gc.Le(1n+n, Sl.Slice.links(two)):
  K.le.trans(1n+n, 128n, Sl.Slice.links(two), h, K.le.add(128n, Nat.mul(32n, two)))

# LEMMA: what each lane saves
def saved(+l: Nat, +two: Nat, +zs: Zo.Zones(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), lo: Low(l, two, zs)) -> Sk.Spots.in(Sk.Saved(), zs, Ko.Start(l, two), Ko.Rel(two)):
  (+m, (a20, (a21, (a22, (a44, (a45, (a103, _))))))) = lo
  (low(l, two, zs, 6n, {==}, early(two, 6n, {==}), hl, ro, m), (low(l, two, zs, 7n, {==}, early(two, 7n, {==}), hl, ro, m), (low(l, two, zs, 8n, {==}, early(two, 8n, {==}), hl, ro, m), (low(l, two, zs, 9n, {==}, early(two, 9n, {==}), hl, ro, m), (low(l, two, zs, 10n, {==}, early(two, 10n, {==}), hl, ro, m),
    (link(l, two, zs, 45, 45n, {==}, {==}, hl, ro, a45), (link(l, two, zs, 20, 20n, {==}, {==}, hl, ro, a20), (link(l, two, zs, 21, 21n, {==}, {==}, hl, ro, a21), (link(l, two, zs, 22, 22n, {==}, {==}, hl, ro, a22), (link(l, two, zs, 44, 44n, {==}, {==}, hl, ro, a44), (link(l, two, zs, G.At.ready(), 103n, {==}, {==}, hl, ro, a103), Unit{})))))))))))

# the two words of the value
def value(+l: Nat, +two: Nat, +zs: Zo.Zones(), +v: Mm.Buffers, +alt: U32, +e: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), lo: Low(l, two, zs), sl: Pt.Slot(v, two, alt, e)) -> Tk.Control.in([Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], zs, Ko.Start(l, two)):
  match lo sl:
    case Tuple{+m, _} Tuple{Tuple{+i, Tuple{+q, Tuple{+a, +b}}}, _}:
      +p1 = {K.le.trans(1n+i, 2n+i, Sl.Slice.links(two), K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), b) : Gc.Le(1n+i, Sl.Slice.links(two))}
      +h6 = {K.le.trans(6n, 66n, i, {==}, a) : Gc.Le(6n, i)}
      %Equal.sym(U32, Te.Spot(alt, e), Gr.U(i), q) : Tk.Control.in([_, U32.add(_, 1)], zs, Ko.Start(l, two))
      (low(l, two, zs, i, h6, p1, hl, ro, m), ((%Equal.sym(U32, U32.add(Gr.U(i), 1), Gr.U(1n+i), Pt.next(i)) : Yes(Tt.Writes(zs, 0, U32.add(Ko.Start(l, two), _))); low(l, two, zs, 1n+i, K.le.trans(6n, i, 1n+i, h6, K.le.succ(i, i, K.le.refl(i))), b, hl, ro, m)), Unit{}))

# THE LANE SAVES WITH NO FAILURE: it knows of none, and the word 0 of its slice v is not that of one
def Calm(+vs: List<&2, U32>, +v: Mm.Buffers) -> Data:
  Gc.And(Ke.Has(vs, G.Fail(), 0), {Me.Read(v, 0, 0) == Some{0} : Maybe<&2, U32>})

def six(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, s: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +e: {Me.Read(v, 0, 0) == Some{0} : Maybe<&2, U32>}) -> {Av.Num(Sq.Six(), Gr.U(l), vs, bs) == Some{0} : Maybe<&2, U32>}:
  (f, (b, w)) = s
  Sc.exp(Sq.Six(), Gr.U(l), 0, vs, v, bs, Ko.Start(l, two), Ko.Size(two), 0, f, {==}, b, w, (%Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 0), Some{0}, e) : {Maybe.bind(&2, U32, U32, _, c => Some{Me.Bit(U32.is_eq(c, 6))}) == Some{0} : Maybe<&2, U32>}; {==}))

def quiet.of(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +s: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +c: Calm(vs, v), m: Sq.Value(vs, G.Me()), a: Sq.Value(vs, G.Aside())) -> Sk.Quiet(Gr.U(l), vs, bs):
  match c m a:
    case Tuple{+f0, +e} Tuple{+x, +hm} Tuple{+y, +ha}:
      +z = Sq.Are(x, y)
      ((%Hf.u32.and.zero(z) : {Av.Num(Sk.Lost(), Gr.U(l), vs, bs) == Some{_} : Maybe<&2, U32>}; Sq.lost.is(vs, x, y, 0, 0, Gr.U(l), bs, (hm, (ha, f0)), six(l, two, vs, bs, v, s, e))),
        (%Sq.zero.and(z) : {Av.Num(Sk.Fails(), Gr.U(l), vs, bs) == Some{_} : Maybe<&2, U32>}; Sq.fails.is(vs, x, y, 0, Gr.U(l), bs, (hm, (ha, f0)))))

def quiet(+l: Nat, +two: Nat, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +r: Le.Room(vs), +s: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +c: Calm(vs, v)) -> Sk.Quiet(Gr.U(l), vs, bs):
  quiet.of(l, two, vs, bs, v, s, c, Sq.value(vs, G.Me(), r, {==}), Sq.value(vs, G.Aside(), r, {==}))

def based(+vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, s: V.Sees(vs, v, bs, start, size)) -> Ke.Has(vs, G.Base(), start):
  (_, (b, _)) = s
  b

# LEMMA: one save
def one(+l: Nat, +two: Nat, +zs: Zo.Zones(), +vs: List<&2, U32>, +bs: Mm.Buffers, +u: Me.St, +v: Mm.Buffers, +sp: Sk.Spots.in(Sk.Saved(), zs, Ko.Start(l, two), Ko.Rel(two)), +r: Le.Room(vs), +s: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +h: Ke.Has(vs, G.Rel(), Ko.Rel(two)), +e: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{u} : Maybe<&2, Me.St>}, +c: Calm(vs, v)) -> Sa.From(zs, bs, C.St.bs(u)):
  match u e:
    case Me.St{+ws, +cs} +e1:
      Sk.saved(Gr.U(l), vs, bs, ws, cs, zs, Ko.Start(l, two), Ko.Rel(two), sp, (based(vs, v, bs, Ko.Start(l, two), Ko.Size(two), s), h), quiet(l, two, vs, bs, v, r, s, c), e1)

# LEMMA. sp, vi: what the lane saves and the two words of the value are in the zones. u, w: the saves before and after the turn
def keeps(+l: Nat, +two: Nat, +zs: Zo.Zones(), +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +ds: Mm.Buffers, +u: Me.St, +w: Me.St, +v: Mm.Buffers, +v2: Mm.Buffers, +alt: U32, +e: U32, +sp: Sk.Spots.in(Sk.Saved(), zs, Ko.Start(l, two), Ko.Rel(two)), +vi: Tk.Control.in([Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], zs, Ko.Start(l, two)), +on: Yes(Sa.Zones.on(zs, 0)), +r: Le.Room(vs), +r2: Le.Room(ws), +h1: Ke.Has(vs, G.Rel(), Ko.Rel(two)), +h2: Ke.Has(ws, G.Rel(), Ko.Rel(two)),
  +p: Ko.Passed(l, two, vs, bs, ws, ds, v, v2), +wt: Kn.Value(v, v2, alt, e), +su: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{u} : Maybe<&2, Me.St>}, +sw: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, ds}) == Some{w} : Maybe<&2, Me.St>}, c1: Calm(vs, v), c2: Calm(ws, v2)) -> Sa.Keeps(zs, C.St.bs(u), C.St.bs(w)):
  ((+s1, +s2), (+run, +e1)) = p
  Tk.keeps(G.Group.pass(), Gr.U(l), vs, v, bs, ws, v2, ds, Ko.Start(l, two), Ko.Size(two), [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], Nil{}, zs, C.St.bs(u), C.St.bs(w), on, (Gt.pass.local(), (s1, (run, e1))), vi, Unit{}, wt,
    one(l, two, zs, vs, bs, u, v, sp, r, s1, h1, su, c1), one(l, two, zs, ws, ds, w, v2, sp, r2, s2, h2, sw, c2))

# The zones
# ---------

# LEMMA: only those of the slice
def slice(+l: Nat, +two: Nat) -> Low(l, two, Sa.Control(Start(l, two), two)):
  (Inl{{==}}, (Inr{Inl{{==}}}, (Inr{Inr{Inl{{==}}}}, (Inr{Inr{Inr{Inl{{==}}}}}, (Inr{Inr{Inr{Inr{Inl{{==}}}}}}, (Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}, (Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}, (Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}, Unit{}))))))))

def lift(xs: Zo.Zones(), +g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), h: All.in(xs, Sa.Control(Start(l, N.Prog.two(g)), N.Prog.two(g)))) -> All.in(xs, Re.Zones(g, l, cs, rs, ls, gone)):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+z, +rest} Tuple{a, b}:
      (Oz.control(g, l, cs, rs, ls, gone, z, a), lift(rest, g, l, cs, rs, ls, gone, b))

# LEMMA: those of a step
def step(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots()) -> Low(l, N.Prog.two(g), Re.Zones(g, l, cs, rs, ls, gone)):
  lift(Sa.Control(Start(l, N.Prog.two(g)), N.Prog.two(g)), g, l, cs, rs, ls, gone, slice(l, N.Prog.two(g)))

# Fewer zones: of the machine only the words that are saved
# ---------------------------------------------------------

def Thin(+a: Nat, +two: Nat) -> Zo.Zones():
  +k = Nat.add(a, Sl.Slice.links(two))
  [Zo.Zone{True{}, 0, Nat.add(a, 6n), 5n}, Zo.Zone{True{}, 0, Nat.add(a, 66n), Nat.sub(Sl.Slice.links(two), 66n)}, Sa.One.word(Nat.add(k, 20n)), Sa.One.word(Nat.add(k, 21n)), Sa.One.word(Nat.add(k, 22n)), Sa.One.word(Nat.add(k, 44n)), Sa.One.word(Nat.add(k, 45n)), Sa.One.word(Nat.add(k, 103n)), Zo.Zone{True{}, 0, Nat.add(k, 96n), 4n}]

# the word n of the slice, in a zone of q words from its word b on
def one.at(+l: Nat, +two: Nat, +zs: Zo.Zones(), +n: Nat, +b: Nat, +q: Nat, +h6: Gc.Le(b, n), +hb: Gc.Le(1n+n, Nat.add(b, q)), +h: Gc.Le(1n+n, Sl.Slice.links(two)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), i: Oz.In(zs, Zo.Zone{True{}, 0, Nat.add(Start(l, two), b), q})) -> Yes(Tt.Writes(zs, 0, U32.add(Ko.Start(l, two), Gr.U(n)))):
  +a = Start(l, two)
  +j = U32.add(Gr.U(a), Gr.U(n))
  +e = {Oz.place(l, two, n, hl, K.le.trans(1n+n, Sl.Slice.links(two), Sl.Slice.size(two), h, K.le.right(128n, Sl.Slice.links(two))), ro) : {U32.to_nat(j) == Nat.add(a, n) : Nat}}
  Oz.have(zs, Zo.Zone{True{}, 0, Nat.add(a, b), q}, T.Touch{True{}, 0, j}, i,
    (%Equal.sym(Nat, U32.to_nat(j), Nat.add(a, n), e) : Yes(Nat.is_le(Nat.add(a, b), _) && Nat.is_lt(_, Nat.add(Nat.add(a, b), q)));
      K.and.i(Nat.is_le(Nat.add(a, b), Nat.add(a, n)), Nat.is_lt(Nat.add(a, n), Nat.add(Nat.add(a, b), q)), K.le.mono(a, b, n, h6),
        K.le.lt(Nat.add(a, n), Nat.add(Nat.add(a, b), q), Li.lin([a, n, b, q], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, {==}, (hb, {==}))))))

# LEMMA
def thin.saved(+l: Nat, +two: Nat, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> Sk.Spots.in(Sk.Saved(), Thin(Start(l, two), two), Ko.Start(l, two), Ko.Rel(two)):
  +zs = Thin(Start(l, two), two)
  (one.at(l, two, zs, 6n, 6n, 5n, {==}, {==}, early(two, 6n, {==}), hl, ro, Inl{{==}}), (one.at(l, two, zs, 7n, 6n, 5n, {==}, {==}, early(two, 7n, {==}), hl, ro, Inl{{==}}), (one.at(l, two, zs, 8n, 6n, 5n, {==}, {==}, early(two, 8n, {==}), hl, ro, Inl{{==}}), (one.at(l, two, zs, 9n, 6n, 5n, {==}, {==}, early(two, 9n, {==}), hl, ro, Inl{{==}}), (one.at(l, two, zs, 10n, 6n, 5n, {==}, {==}, early(two, 10n, {==}), hl, ro, Inl{{==}}),
    (link(l, two, zs, 45, 45n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}), (link(l, two, zs, 20, 20n, {==}, {==}, hl, ro, Inr{Inr{Inl{{==}}}}), (link(l, two, zs, 21, 21n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inl{{==}}}}}), (link(l, two, zs, 22, 22n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inl{{==}}}}}}), (link(l, two, zs, 44, 44n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}), (link(l, two, zs, G.At.ready(), 103n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}), Unit{})))))))))))

def thin.in(+l: Nat, +two: Nat, +i: Nat, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +a: Gc.Le(66n, i), +b: Gc.Le(1n+i, Sl.Slice.links(two))) -> Yes(Tt.Writes(Thin(Start(l, two), two), 0, U32.add(Ko.Start(l, two), Gr.U(i)))):
  one.at(l, two, Thin(Start(l, two), two), i, 66n, Nat.sub(Sl.Slice.links(two), 66n), a, b, b, hl, ro, Inr{Inl{{==}}})

# LEMMA
def thin.value(+l: Nat, +two: Nat, +v: Mm.Buffers, +alt: U32, +e: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), sl: Pt.Slot(v, two, alt, e)) -> Tk.Control.in([Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], Thin(Start(l, two), two), Ko.Start(l, two)):
  match sl:
    case Tuple{Tuple{+i, Tuple{+q, Tuple{+a, +b}}}, _}:
      %Equal.sym(U32, Te.Spot(alt, e), Gr.U(i), q) : Tk.Control.in([_, U32.add(_, 1)], Thin(Start(l, two), two), Ko.Start(l, two))
      (thin.in(l, two, i, hl, ro, a, K.le.trans(1n+i, 2n+i, Sl.Slice.links(two), K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), b)),
        ((%Equal.sym(U32, U32.add(Gr.U(i), 1), Gr.U(1n+i), Pt.next(i)) : Yes(Tt.Writes(Thin(Start(l, two), two), 0, U32.add(Ko.Start(l, two), _))); thin.in(l, two, 1n+i, hl, ro, K.le.trans(66n, i, 1n+i, a, K.le.succ(i, i, K.le.refl(i))), b)), Unit{}))
