# What the other lanes hold, they still hold
# ==========================================
#
# For ./lanes_rest.bend. Known: what Step says, in the form that the proofs use. LEMMA seen: the bottom frame and what is shown. LEMMA view: all that another lane may look at is as before. LEMMA held: so it still holds what it held.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_whole.bend as Wh
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Spans(+g: N.Prog, +cs: S.Cells) -> H.Spots():
  S.Spaces.spans(N.Cells.lanes(cs), N.Prog.layout(g))

def Known(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), Gc.And(Re.Room(N.Prog.two(g)), Gc.And(Re.Links.fine(ls), Gc.And(Re.Recs.now(rs, cs, u, w), Gc.And(Pl.Recs.fit(rs), Gc.And(Re.All.had(gone, N.Cells.notes(cs)),
    S.Wrote(S.Cells.mem(cs), S.Cells.mem(cs2), Pl.Wrote.at(N.Prog.layout(g), l, N.Cells.lanes(cs), rs, gone))))))))

# how the places lie, and that they have numbers of 32 bits
def Parts(+g: N.Prog, +cs: S.Cells) -> Data:
  +shown = Se.Cells.shown(cs)
  +notes = N.Cells.notes(cs)
  +all = Spans(g, cs)
  Gc.And(Gc.And(S.Yes(S.Spots.are_apart(notes)), Ap.Apart(notes, all)), Gc.And(Gc.And(Ap.Apart(shown, notes), Ap.Apart(shown, all)), Gc.And(S.Yes(S.Spots.are_apart(all)), Gc.And(Gc.And(Gc.And(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n)), Wh.Held(N.Prog.layout(g), cs)),
    Gc.And(Me2.Fit(shown), Gc.And(Me2.Fit(notes), Me2.Fit(all)))))))

def are.first(+notes: H.Spots(), +all: H.Spots(), h: S.Yes(S.Spots.are_apart(Ap.app(notes, all)))) -> S.Yes(S.Spots.are_apart(notes)):
  P.are.is(notes, P.Split.a(notes, all, P.are.split(notes, all, P.are.of(Ap.app(notes, all), h))))

def parts.mid(+shown: H.Spots(), +notes: H.Spots(), +all: H.Spots(), h: Gc.And(S.Yes(S.Spots.are_apart(all)), Ap.Apart(notes, all)), +n: S.Yes(S.Spots.are_apart(notes)), g: Gc.And(Ap.Apart(shown, notes), Ap.Apart(shown, all))) -> Gc.And(Gc.And(S.Yes(S.Spots.are_apart(notes)), Ap.Apart(notes, all)), Gc.And(Gc.And(Ap.Apart(shown, notes), Ap.Apart(shown, all)), S.Yes(S.Spots.are_apart(all)))):
  match h:
    case Tuple{a, b}:
      ((n, b), (g, a))

def parts.go(+shown: H.Spots(), +notes: H.Spots(), +all: H.Spots(), h: Gc.And(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)))) -> Gc.And(Gc.And(S.Yes(S.Spots.are_apart(notes)), Ap.Apart(notes, all)), Gc.And(Gc.And(Ap.Apart(shown, notes), Ap.Apart(shown, all)), S.Yes(S.Spots.are_apart(all)))):
  match h:
    case Tuple{+a, b}:
      parts.mid(shown, notes, all, Ap.are.app(notes, all, a), are.first(notes, all, a), Ap.apart.right(shown, notes, all, b))

# the places of the notes, the shown cells and the spans
def parts.are(+shown: H.Spots(), +notes: H.Spots(), +all: H.Spots(), h: S.Yes(S.Spots.are_apart(Ap.app(shown, Ap.app(notes, all))))) -> Gc.And(Gc.And(S.Yes(S.Spots.are_apart(notes)), Ap.Apart(notes, all)), Gc.And(Gc.And(Ap.Apart(shown, notes), Ap.Apart(shown, all)), S.Yes(S.Spots.are_apart(all)))):
  parts.go(shown, notes, all, Ap.are.app(shown, Ap.app(notes, all), h))

def fit.con(+a: Nat, +n: Nat, +ps: H.Spots(), +qs: H.Spots(), x: Pc.Fits(Nat.add(Nat.double(a), Nat.double(n))), h: Gc.And(Me2.Fit(ps), Me2.Fit(qs))) -> Gc.And(Me2.Fit(Con{Gc.Spot{a, n}, ps}), Me2.Fit(qs)):
  match h:
    case Tuple{a, b}:
      ((x, a), b)

def fit.app(ps: H.Spots(), +qs: H.Spots(), h: Me2.Fit(List.append(&2, Gc.Spot, ps, qs))) -> Gc.And(Me2.Fit(ps), Me2.Fit(qs)):
  match ps h:
    case Nil{} h:
      (Unit{}, h)
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{x, r}:
      fit.con(a, n, rest, qs, x, fit.app(rest, qs, r))

# Reading
# -------

# the same words seen in the buffers of two lanes
def move(n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +b: U32, +i: Nat, +ev: Sc.Buffer.same(v, u, b), +ex: Sc.Buffer.same(x, w, b), h: S.Words.both(n, u, b, i, w, b, i)) -> S.Words.both(n, v, b, i, x, b, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+e, r}:
      +j = Gr.U(Nat.add(i, p))
      (K.trans3(Mu(), Me.Read(v, b, j), Me.Read(u, b, j), Me.Read(w, b, j), Me.Read(x, b, j), Vi.at.read(u, v, b, j, ev), e, Equal.sym(Mu(), Me.Read(x, b, j), Me.Read(w, b, j), Vi.at.read(w, x, b, j, ex))), move(p, u, w, v, x, b, i, ev, ex, r))

def moves(ps: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), h: Se.Spots.both(ps, u, w)) -> Se.Spots.both(ps, v, x):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{e, r}:
      (move(Nat.double(n), u, w, v, x, 1, Nat.double(a), ev, ex, e), moves(rest, u, w, v, x, ev, ex, r))

# words of one buffer that is the same
def alike(n: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +b: U32, +i: Nat, +e: Sc.Buffer.same(x, v, b)) -> S.Words.both(n, v, b, i, x, b, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Equal.sym(Mu(), Me.Read(x, b, Gr.U(Nat.add(i, p))), Me.Read(v, b, Gr.U(Nat.add(i, p))), Vi.at.read(v, x, b, Gr.U(Nat.add(i, p)), e)), alike(p, v, x, b, i, e))

# Clear places
# ------------

def Clear(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +a: Nat, +n: Nat) -> Data:
  Pl.Clear(N.Prog.layout(g), l, N.Cells.lanes(cs), rs, gone, a, n)

def Clears(ps: H.Spots(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Clear(g, l, rs, gone, cs, a, n), Clears(rest, g, l, rs, gone, cs))

# LEMMA. The words of a clear place, in the memory of the state and in the buffer
def mem(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, k: Known(g, l, rs, ls, gone, cs, cs2, u, w), h: Clear(g, l, rs, gone, cs, a, n)) ->
  {Hp.Mem.words(n, S.Cells.mem(cs2), a) == Hp.Mem.words(n, S.Cells.mem(cs), a) : H.Mem()}:
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{r, Tuple{_, Tuple{_, wr}}}}}}:
      Pl.mem(N.Prog.layout(g), l, N.Cells.lanes(cs), rs, gone, cs, u, w, S.Cells.mem(cs), S.Cells.mem(cs2), a, n, r, h, wr)

def both(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +f: Pc.Fits(Nat.add(Nat.double(a), Nat.double(n))), k: Known(g, l, rs, ls, gone, cs, cs2, u, w), h: Clear(g, l, rs, gone, cs, a, n)) ->
  S.Words.both(Nat.double(n), u, 1, Nat.double(a), w, 1, Nat.double(a)):
  match k:
    case Tuple{+kp, Tuple{_, Tuple{_, Tuple{+r, Tuple{+rf, _}}}}}:
      Pl.both(g, l, rs, ls, gone, cs, u, w, a, n, f, rf, r, h, kp)

def sames(ps: H.Spots(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Known(g, l, rs, ls, gone, cs, cs2, u, w), h: Clears(ps, g, l, rs, gone, cs)) -> Hp.Spots.same(ps, S.Cells.mem(cs), S.Cells.mem(cs2)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, r}:
      (mem(g, l, rs, ls, gone, cs, cs2, u, w, a, n, k, x), sames(rest, g, l, rs, ls, gone, cs, cs2, u, w, k, r))

def boths(ps: H.Spots(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, f: Me2.Fit(ps), +k: Known(g, l, rs, ls, gone, cs, cs2, u, w), h: Clears(ps, g, l, rs, gone, cs)) -> Se.Spots.both(ps, u, w):
  match ps f h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{f0, f1} Tuple{x, r}:
      (both(g, l, rs, ls, gone, cs, cs2, u, w, a, n, f0, k, x), boths(rest, g, l, rs, ls, gone, cs, cs2, u, w, f1, k, r))

# a place that is apart from the notes and from the spans of l
def clear(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, k: Known(g, l, rs, ls, gone, cs, cs2, u, w), h: Hp.Spots.apart(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g)), a, n),
  +m: Hp.Spots.apart(N.Cells.notes(cs), a, n)) -> Clear(g, l, rs, gone, cs, a, n):
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+r, Tuple{_, Tuple{+had, _}}}}}}:
      Cl.clear(N.Prog.layout(g), l, cs, rs, gone, u, w, a, n, h, m, had, r)

def clears(ps: H.Spots(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Known(g, l, rs, ls, gone, cs, cs2, u, w), h: Ap.Apart(ps, Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g))), m: Ap.Apart(ps, N.Cells.notes(cs))) -> Clears(ps, g, l, rs, gone, cs):
  match ps h m:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, r} Tuple{z, q}:
      (clear(g, l, rs, ls, gone, cs, cs2, u, w, a, n, k, x, z), clears(rest, g, l, rs, ls, gone, cs, cs2, u, w, k, r, q))

def owns(ps: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, h: Ap.Apart(ps, S.Spaces.spans(ss, y))) -> Ap.Apart(ps, Re.Own.spans(ss, l, y)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, r}:
      (Cl.own(ss, l, y, a, n, x), owns(rest, ss, l, y, r))

# the first four words are of nobody
def low(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +hn: Gc.Le(Nat.add(n, a), 4n), +q: Gc.Alt(Wh.No(Nat.is_eq(0n, l)), Gc.Le(1n, a)), +k: Known(g, l, rs, ls, gone, cs, cs2, u, w), p: Parts(g, cs)) -> Clear(g, l, rs, gone, cs, a, n):
  match p:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{x, z}, +he}, _}}}}:
      clear(g, l, rs, ls, gone, cs, cs2, u, w, a, n, k, Wh.join(N.Cells.lanes(cs), l, N.Prog.layout(g), a, n, Cl.own(N.Cells.lanes(cs), l, N.Prog.layout(g), a, n, Ap.one.within(0n, 4n, 4n, a, n, Spans(g, cs), K.le.of_zero(a), hn, {==}, z)), Wh.low(N.Prog.layout(g), cs, l, a, n, hn, he, q)), Ap.one.within(0n, 4n, 4n, a, n, N.Cells.notes(cs), K.le.of_zero(a), hn, {==}, x))

def shown.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Known(g, l, rs, ls, gone, cs, cs2, u, w), p: Parts(g, cs)) -> Clears(Se.Cells.shown(cs), g, l, rs, gone, cs):
  match p:
    case Tuple{_, Tuple{Tuple{x, z}, Tuple{_, Tuple{Tuple{_, he}, _}}}}:
      clears(Se.Cells.shown(cs), g, l, rs, ls, gone, cs, cs2, u, w, k, Wh.joins(Se.Cells.shown(cs), N.Cells.lanes(cs), l, N.Prog.layout(g), owns(Se.Cells.shown(cs), N.Cells.lanes(cs), l, N.Prog.layout(g), z), Wh.shown(N.Prog.layout(g), cs, l, he)), x)

def shown.fit(+g: N.Prog, +cs: S.Cells, p: Parts(g, cs)) -> Me2.Fit(Se.Cells.shown(cs)):
  match p:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{f, _}}}}}:
      f

def shown.clear(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Known(g, l, rs, ls, gone, cs, cs2, u, w), +p: Parts(g, cs)) -> Clears(Con{Se.Bottom(), Se.Cells.shown(cs)}, g, l, rs, gone, cs):
  (low(g, l, rs, ls, gone, cs, cs2, u, w, 2n, 2n, {==}, Inr{{==}}, k, p), shown.of(g, l, rs, ls, gone, cs, cs2, u, w, k, p))

# LEMMA seen
def seen(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Known(g, l, rs, ls, gone, cs, cs2, u, w), +p: Parts(g, cs)) ->
  Gc.And(Hp.Spots.same(Con{Se.Bottom(), Se.Cells.shown(cs)}, S.Cells.mem(cs), S.Cells.mem(cs2)), Se.Spots.both(Con{Se.Bottom(), Se.Cells.shown(cs)}, u, w)):
  (sames(Con{Se.Bottom(), Se.Cells.shown(cs)}, g, l, rs, ls, gone, cs, cs2, u, w, k, shown.clear(g, l, rs, ls, gone, cs, cs2, u, w, k, p)), boths(Con{Se.Bottom(), Se.Cells.shown(cs)}, g, l, rs, ls, gone, cs, cs2, u, w, ({==}, shown.fit(g, cs, p)), k, shown.clear(g, l, rs, ls, gone, cs, cs2, u, w, k, p)))

# The spans of the lane i
# -----------------------

def spans.pick(b: Bool, +rest: List<&2, S.Lane>, +y: Rt.Layout, +i: Nat, +s: S.Space, +t: S.Space, e: {Bool.pick(Maybe<&2, S.Space>, b, Some{s}, S.Spaces.of(rest, i)) == Some{t} : Maybe<&2, S.Space>}, h: Gc.And(Me2.Fit(S.Space.spans(y, s)), Me2.Fit(S.Spaces.spans(rest, y))),
  ih: Ap.Of(rest, i, t) -> Me2.Fit(S.Spaces.spans(rest, y)) -> Me2.Fit(S.Space.spans(y, t))) -> Me2.Fit(S.Space.spans(y, t)):
  match b h:
    case True{} Tuple{a, _}:
      %K.some.inj(S.Space, s, t, e) : Me2.Fit(S.Space.spans(y, _))
      a
    case False{} Tuple{_, r}:
      ih(e)(r)

def spans.fit(ss: List<&2, S.Lane>, +y: Rt.Layout, +i: Nat, +t: S.Space, e: Ap.Of(ss, i, t), h: Me2.Fit(S.Spaces.spans(ss, y))) -> Me2.Fit(S.Space.spans(y, t)):
  match ss h:
    case Nil{} _:
      K.none.some(S.Space, Me2.Fit(S.Space.spans(y, t)), t, e)
    case Con{S.Lane{+k, +s}, +rest} h:
      spans.pick(Nat.is_eq(k, i), rest, y, i, s, t, e, fit.app(S.Space.spans(y, s), S.Spaces.spans(rest, y), h), a => b => spans.fit(rest, y, i, t, a, b))

def spans(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +t: S.Space, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(N.Cells.lanes(cs), i, t), +k: Known(g, l, rs, ls, gone, cs, cs2, u, w), p: Parts(g, cs)) -> Se.Spots.both(S.Space.spans(N.Prog.layout(g), t), u, w):
  match p:
    case Tuple{Tuple{_, +na}, Tuple{_, Tuple{+are, Tuple{Tuple{_, +he}, Tuple{_, Tuple{_, fa}}}}}}:
      +y = N.Prog.layout(g)
      boths(S.Space.spans(y, t), g, l, rs, ls, gone, cs, cs2, u, w, spans.fit(N.Cells.lanes(cs), y, i, t, ei, fa), k, clears(S.Space.spans(y, t), g, l, rs, ls, gone, cs, cs2, u, w, k, Wh.joins(S.Space.spans(y, t), N.Cells.lanes(cs), l, y, Cl.other(N.Cells.lanes(cs), y, l, i, t, ne, ei, are), Wh.other(y, cs, l, i, t, ne, ei, he)),
        Ap.apart.sym(N.Cells.notes(cs), S.Space.spans(y, t), Ap.spans.of(N.Cells.lanes(cs), y, i, t, N.Cells.notes(cs), ei, na))))
