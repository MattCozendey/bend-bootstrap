# The memory of the first lane below all that others have
# =======================================================
#
# For ./lanes_rest_off.bend. All notes and the spaces of the lanes behind the first one lie from b on (N.Others.past). LEMMA under: the turn of another lane than the first one leaves the words below b. LEMMA places: it leaves what the first lane may read of the program that stands (N.Root.places). LEMMA cover: so also each part of these places.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Wh
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_kinds.bend as Ki
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_walk.bend as Wk
import ./lanes_rest_parks.bend as Pk

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Parts of a place
# ----------------

def refl(n: Nat, +v: Mm.Buffers, +b: U32, +i: Nat) -> S.Words.both(n, v, b, i, v, b, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ({==}, refl(p, v, b, i))

# d cells into the place x, n cells
def part.of(+d: Nat, +n: Nat, +k: Nat, +x: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +le: Gc.Le(Nat.add(d, n), k), +h: S.Words.both(Nat.double(k), u, 1, Nat.double(x), w, 1, Nat.double(x))) -> S.Words.both(Nat.double(n), u, 1, Nat.double(Nat.add(x, d)), w, 1, Nat.double(Nat.add(x, d))):
  %Equal.sym(Nat, Nat.double(Nat.add(x, d)), Nat.add(Nat.double(x), Nat.double(d)), Pk.twice(x, d)) : S.Words.both(Nat.double(n), u, 1, _, w, 1, _)
  Pk.tail(Nat.double(n), 1, Nat.double(k), u, Nat.add(Nat.double(x), Nat.double(d)), u, w, Nat.double(x), Nat.double(d), Li.le([d, n, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}}, Li.E.d{Li.E.v{2n}}, (le, (le, Unit{})), {==}), h, refl(Nat.double(n), u, 1, Nat.add(Nat.double(x), Nat.double(d))))

def part(+a: Nat, +n: Nat, +x: Nat, +k: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +lo: Gc.Le(x, a), +hi: Gc.Le(Nat.add(n, a), Nat.add(k, x)), +h: S.Words.both(Nat.double(k), u, 1, Nat.double(x), w, 1, Nat.double(x))) -> S.Words.both(Nat.double(n), u, 1, Nat.double(a), w, 1, Nat.double(a)):
  +d = Nat.sub(a, x)
  +e = {K.le.sub(x, a, lo) : {Nat.add(x, d) == a : Nat}}
  %e : S.Words.both(Nat.double(n), u, 1, Nat.double(_), w, 1, Nat.double(_))
  part.of(d, n, k, x, u, w, Li.le([d, n, k, x], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.v{0n}}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}, ((%Equal.sym(Nat, Nat.add(x, d), a, e) : Gc.Le(Nat.add(n, _), Nat.add(k, x)); hi), Unit{}), {==}), h)

def in.both(qs: H.Spots(), +a: Nat, +n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, i: S.In(qs, a, n), h: Se.Spots.both(qs, u, w)) -> S.Words.both(Nat.double(n), u, 1, Nat.double(a), w, 1, Nat.double(a)):
  match qs i h:
    case Nil{} no _:
      Empty.absurd(S.Words.both(Nat.double(n), u, 1, Nat.double(a), w, 1, Nat.double(a)), no)
    case Con{Gc.Spot{+x, +k}, rest} Inl{Tuple{lo, hi}} Tuple{h, _}:
      part(a, n, x, k, u, w, lo, hi, h)
    case Con{Gc.Spot{_, _}, rest} Inr{i} Tuple{_, r}:
      in.both(rest, a, n, u, w, i, r)

# LEMMA
def cover(ps: H.Spots(), +qs: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, c: P.Cover(ps, qs), +h: Se.Spots.both(qs, u, w)) -> Se.Spots.both(ps, u, w):
  match ps c:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{i, r}:
      (in.both(qs, a, n, u, w, i, h), cover(rest, qs, u, w, r, h))

def both.app(xs: H.Spots(), +ys: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, h: Se.Spots.both(xs, u, w), g: Se.Spots.both(ys, u, w)) -> Se.Spots.both(List.append(&2, Gc.Spot, xs, ys), u, w):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{a, r}:
      (a, both.app(rest, ys, u, w, r, g))

# What another lane has lies from b on
# ------------------------------------

def past.apart(ps: H.Spots(), +a: Nat, +n: Nat, +b: Nat, +le: Gc.Le(Nat.add(n, a), b), h: N.Notes.past(ps, b)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, _}, rest} Tuple{p, r}:
      (Inl{K.le.trans(Nat.add(n, a), b, x, le, p)}, past.apart(rest, a, n, b, le, r))

def past.left(xs: H.Spots(), +ys: H.Spots(), +b: Nat, h: N.Notes.past(List.append(&2, Gc.Spot, xs, ys), b)) -> N.Notes.past(xs, b):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{p, r}:
      (p, past.left(rest, ys, b, r))

def past.right(xs: H.Spots(), +ys: H.Spots(), +b: Nat, h: N.Notes.past(List.append(&2, Gc.Spot, xs, ys), b)) -> N.Notes.past(ys, b):
  match xs h:
    case Nil{} h:
      h
    case Con{Gc.Spot{_, _}, rest} Tuple{_, r}:
      past.right(rest, ys, b, r)

def own(+o: Nat, +s: S.Space, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +a: Nat, +n: Nat, +e: {o == 0n : Nat}, +ne: No(Nat.is_eq(0n, l)), h: Hp.Spots.apart(S.Spaces.spans(rest, y), a, n)) -> Hp.Spots.apart(Re.Own.spans(Con{S.Lane{o, s}, rest}, l, y), a, n):
  %Equal.sym(Nat, o, 0n, e) : Hp.Spots.apart(Re.Own.spans(Con{S.Lane{_, s}, rest}, l, y), a, n)
  %Equal.sym(Bool, Nat.is_eq(0n, l), False{}, ne) : Hp.Spots.apart(S.Spaces.spans(Bool.pick(List<&2, S.Lane>, _, [S.Lane{0n, s}], Re.Lanes.only(rest, l)), y), a, n)
  Cl.own(rest, l, y, a, n, h)

def Behind(+y: Rt.Layout, +ns: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +a: Nat, +n: Nat) -> Data:
  Gc.And(Hp.Spots.apart(Re.Own.spans(ss, l, y), a, n), Hp.Spots.apart(ns, a, n))

def behind(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), ss: List<&2, S.Lane>, +l: Nat, +a: Nat, +n: Nat, +b: Nat, +le: Gc.Le(Nat.add(n, a), b), +ne: No(Nat.is_eq(0n, l)), +la: S.Cells.last(y, shown, ns, ss), +h: N.Others.past(y, b, S.Cells{m, shown, ns, ss})) -> Behind(y, ns, ss, l, a, n):
  match ss la:
    case Nil{} no:
      Empty.absurd(Behind(y, ns, Nil{}, l, a, n), no)
    case Con{S.Lane{+o, +s}, +rest} la:
      (own(o, s, rest, y, l, a, n, Hd.last.first(y, shown, ns, rest, o, s, la), ne, past.apart(S.Spaces.spans(rest, y), a, n, b, le, past.right(ns, S.Spaces.spans(rest, y), b, h))), past.apart(ns, a, n, b, le, past.left(ns, S.Spaces.spans(rest, y), b, h)))

# Nobody but the first lane has a place: then the turn writes no memory
# ---------------------------------------------------------------------

def no.gone(gone: Re.Spots(), h: Re.All.had(gone, Nil{})) -> {gone == Nil{} : Re.Spots()}:
  match gone h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{no, _}:
      Empty.absurd({Con{Gc.Spot{a, n}, rest} == Nil{} : Re.Spots()}, no)

def no.recs(rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, h: Re.Recs.now(rs, S.Cells{m, shown, Nil{}, ss}, u, w)) -> {rs == Nil{} : Re.Recs()}:
  match rs h:
    case Nil{} _:
      {==}
    case Con{Re.Rec{+id, +i, +x}, +rest} Tuple{Tuple{no, _}, _}:
      Empty.absurd({Con{Re.Rec{id, i, x}, rest} == Nil{} : Re.Recs()}, no)

def no.own(+o: Nat, +s: S.Space, +y: Rt.Layout, +l: Nat, +e: {o == 0n : Nat}, +ne: No(Nat.is_eq(0n, l))) -> {Re.Own.spans([S.Lane{o, s}], l, y) == Nil{} : Re.Spots()}:
  %Equal.sym(Nat, o, 0n, e) : {Re.Own.spans([S.Lane{_, s}], l, y) == Nil{} : Re.Spots()}
  %Equal.sym(Bool, Nat.is_eq(0n, l), False{}, ne) : {S.Spaces.spans(Bool.pick(List<&2, S.Lane>, _, [S.Lane{0n, s}], Nil{}), y) == Nil{} : Re.Spots()}
  {==}

def third(+m: H.Mem(), +shown: H.Spots(), +k: H.Mem(), +shown2: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, h: Ki.Still(m, shown, k, shown2, u, w)) -> Sc.Buffer.same(w, u, 1):
  match h:
    case Tuple{_, Tuple{_, e}}:
      e

def less.fits(+a: Nat, +n: Nat, +b: Nat, +le: Gc.Le(b, a), f: Pc.Fits(Nat.add(Nat.double(a), Nat.double(n)))) -> Pc.Fits(Nat.double(b)):
  Nm.fits.le(Nu.n32(), Nat.double(b), Nat.add(Nat.double(a), Nat.double(n)), Li.le([a, n, b], [Li.Two{Li.E.v{2n}, Li.E.v{0n}}, Li.Two{Li.E.v{2n}, Li.E.v{0n}}], Li.E.d{Li.E.v{2n}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}}, (le, (le, Unit{})), {==}), f)

# b is a small number, or the turn writes no memory
def Small(+b: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.Alt(Pc.Fits(Nat.double(b)), Sc.Buffer.same(w, u, 1))

def small.of(ns: H.Spots(), rest: List<&2, S.Lane>, +o: Nat, +s: S.Space, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +e: {o == 0n : Nat}, +ne: No(Nat.is_eq(0n, l)), +se: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, Con{S.Lane{o, s}, rest}, k, shown2, ns2, ss2, u, w), +had: Re.All.had(gone, ns), +r: Re.Recs.now(rs, S.Cells{m, shown, ns, Con{S.Lane{o, s}, rest}}, u, w), f1: Me2.Fit(ns), f2: Me2.Fit(S.Spaces.spans(rest, N.Prog.layout(g))), h: N.Notes.past(List.append(&2, Gc.Spot, ns, S.Spaces.spans(rest, N.Prog.layout(g))), b)) -> Small(b, u, w):
  match ns rest se had r f1 f2 h:
    case Con{Gc.Spot{+a, +n}, _} _ _ _ _ Tuple{f, _} _ Tuple{p, _}:
      Inl{less.fits(a, n, b, p, f)}
    case Nil{} Con{S.Lane{_, S.Space{+st, +lim, +base, +old, +rg, _}}, _} _ _ _ _ Tuple{f, _} Tuple{p, _}:
      Inl{less.fits(Nat.sub(base, S.Watch.words()), S.Watch.words(), b, p, f)}
    case Nil{} Nil{} +se +had +r _ _ _:
      Inr{third(m, shown, k, shown2, u, w, Ki.still(g, l, rs, ls, gone, m, shown, Nil{}, [S.Lane{o, s}], k, shown2, ns2, ss2, u, w, se, (no.recs(rs, m, shown, [S.Lane{o, s}], u, w, r), (no.gone(gone, had), no.own(o, s, N.Prog.layout(g), l, e, ne)))))}

def second(+xs: H.Spots(), +ys: H.Spots(), h: Me2.Fit(List.append(&2, Gc.Spot, xs, ys))) -> Me2.Fit(ys):
  Hd.snd(Me2.Fit(xs), Me2.Fit(ys), Sn.fit.app(xs, ys, h))

def small(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +ne: No(Nat.is_eq(0n, l)), +se: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +kn: Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +pa: Sn.Parts(g, S.Cells{m, shown, ns, ss}), +la: S.Cells.last(N.Prog.layout(g), shown, ns, ss), +h: N.Others.past(N.Prog.layout(g), b, S.Cells{m, shown, ns, ss})) -> Small(b, u, w):
  match ss se kn pa la h:
    case Nil{} _ _ _ no _:
      Empty.absurd(Small(b, u, w), no)
    case Con{S.Lane{+o, +s}, +rest} +se Tuple{_, Tuple{_, Tuple{_, Tuple{r, Tuple{_, Tuple{had, _}}}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{f1, f2}}}}}} +la h:
      small.of(ns, rest, o, s, g, l, rs, ls, gone, m, shown, k, shown2, ns2, ss2, u, w, b, Hd.last.first(N.Prog.layout(g), shown, ns, rest, o, s, la), ne, se, had, r, f1, second(S.Space.spans(N.Prog.layout(g), s), S.Spaces.spans(rest, N.Prog.layout(g)), f2), h)

# LEMMA
def under.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +ne: No(Nat.is_eq(0n, l)), +kn: Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +z: Behind(N.Prog.layout(g), ns, ss, l, 0n, b), h: Small(b, u, w)) -> S.Words.both(Nat.double(b), u, 1, 0n, w, 1, 0n):
  match z h:
    case Tuple{x, q} Inl{f}:
      Sn.both(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, 0n, b, f, kn, Sn.clear(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, 0n, b, kn, Wh.join(ss, l, N.Prog.layout(g), 0n, b, x, Wh.none(l, ss, 0n, b, ne)), q))
    case _ Inr{+e}:
      Sn.alike(Nat.double(b), u, w, 1, 0n, e)

def under(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +ne: No(Nat.is_eq(0n, l)), +se: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +kn: Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +pa: Sn.Parts(g, S.Cells{m, shown, ns, ss}), +la: S.Cells.last(N.Prog.layout(g), shown, ns, ss), +h: N.Others.past(N.Prog.layout(g), b, S.Cells{m, shown, ns, ss})) -> S.Words.both(Nat.double(b), u, 1, 0n, w, 1, 0n):
  under.of(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, ne, kn, behind(N.Prog.layout(g), m, shown, ns, ss, l, 0n, b, b, (%Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : Gc.Le(_, b); K.le.refl(b)), ne, la, h), small(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, b, ne, se, kn, pa, la, h))

# The places that the first lane may read
# ---------------------------------------

def none.left(a: Nat, b: Nat, h: No(Nat.is_le(a, b))) -> {Nat.sub(b, a) == 0n : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+b):
      K.ft({Nat.sub(1n+b, 0n) == 0n : Nat}, h)
    case 1n+_ 0n:
      {==}
    case 1n+a 1n+b:
      none.left(a, b, h)

def check.if(q: Bool, +a: Nat, +b: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +e: {Nat.is_le(a, b) == q : Bool}, +h: S.Words.both(Nat.double(b), u, 1, 0n, w, 1, 0n)) -> S.Words.both(Nat.double(Nat.sub(b, a)), u, 1, Nat.double(a), w, 1, Nat.double(a)):
  match q e:
    case True{} +e:
      part(a, Nat.sub(b, a), 0n, b, u, w, K.le.of_zero(a), Li.le([a, b, Nat.sub(b, a)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{0n}}, ((%Equal.sym(Nat, Nat.add(a, Nat.sub(b, a)), b, K.le.sub(a, b, e)) : Gc.Le(_, b); K.le.refl(b)), Unit{}), {==}), h)
    case False{} +e:
      %Equal.sym(Nat, Nat.sub(b, a), 0n, none.left(a, b, e)) : S.Words.both(Nat.double(_), u, 1, Nat.double(a), w, 1, Nat.double(a))
      Unit{}

def check(+y: Rt.Layout, +b: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +h: S.Words.both(Nat.double(b), u, 1, 0n, w, 1, 0n)) -> Se.Spots.both([N.Check.place(y, b)], u, w):
  (check.if(Nat.is_le(Rt.Layout.old(y), b), Rt.Layout.old(y), b, u, w, {==}, h), Unit{})

def space(ms: Maybe<&2, S.Space>, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ne: No(Nat.is_eq(l, 0n)), +kn: Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +pa: Sn.Parts(g, S.Cells{m, shown, ns, ss}), +e: {S.Spaces.of(ss, 0n) == ms : Maybe<&2, S.Space>}) -> Se.Spots.both(N.Space.places(N.Prog.layout(g), ms), u, w):
  match ms e:
    case None{} _:
      Unit{}
    case Some{+t} +e:
      Sn.spans(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, 0n, t, ne, e, kn, pa)

def places.join(+y: Rt.Layout, +b: Nat, +shown: H.Spots(), +ps: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, h: Se.Spots.both(Con{Se.Bottom(), shown}, u, w), c: Se.Spots.both([N.Check.place(y, b)], u, w), +s: Se.Spots.both(ps, u, w)) -> Se.Spots.both(Con{Se.Bottom(), Con{N.Check.place(y, b), List.append(&2, Gc.Spot, shown, ps)}}, u, w):
  match h c:
    case Tuple{a, r} Tuple{q, _}:
      (a, (q, both.app(shown, ps, u, w, r, s)))

# LEMMA
def places(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +b: Nat, +ne: No(Nat.is_eq(l, 0n)), +kn: Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +pa: Sn.Parts(g, S.Cells{m, shown, ns, ss}), +h: S.Words.both(Nat.double(b), u, 1, 0n, w, 1, 0n)) -> Se.Spots.both(N.Root.places(N.Prog.layout(g), b, S.Cells{m, shown, ns, ss}), u, w):
  +y = N.Prog.layout(g)
  +sp = {space(S.Spaces.of(ss, 0n), g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ne, kn, pa, {==}) : Se.Spots.both(N.Space.places(y, S.Spaces.of(ss, 0n)), u, w)}
  places.join(y, b, shown, N.Space.places(y, S.Spaces.of(ss, 0n)), u, w, Hd.snd(Hp.Spots.same(Con{Se.Bottom(), shown}, m, k), Se.Spots.both(Con{Se.Bottom(), shown}, u, w), Sn.seen(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, kn, pa)), check(y, b, u, w, h), sp)
