# The first lane by the state: it runs the program, or it has parked it
# =====================================================================
#
# For Place.law of ./lanes_fails_law.bend. LEMMA first: behind the save of the first lane the state says one of two things. Either it has parked no program, and no entry of it is its own work (Free); or it has parked one, and the mode is not the one of the first
# lane alone (Away).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Na
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_sees.bend as Se
import ./lanes_apart.bend as Ap
import ./lanes_atop.bend as At
import ./lanes_end_few.bend as F
import ./lanes_end_ids.bend as Id
import ./lanes_end_lead.bend as Le
import ./lanes_left_watch.bend as Wa
import ./lanes_lists.bend as Li
import ./lanes_make_numbers.bend as Mn
import ./lanes_note_areas.bend as Nb
import ./lanes_noted_left.bend as Nd
import ./lanes_own_law.bend as Ol
import ./lanes_place_vars.bend as Pv
import ./lanes_still_lane.bend as L0

def Ts() -> Data:
  List<&2, S.Task>

# No entry of a lane without a work of its own has the phase 3
# ------------------------------------------------------------

def not.three(p: S.Phase, +two: Nat, +v: Mm.Buffers, +i: U32, a: S.Link.is(v, two, i, S.Phase.number(p)), b: S.Link.is(v, two, i, 3)) -> Empty:
  match p a b:
    case S.Phase.open{} a b:
      K.ff(Empty, Equal.cong(U32, Bool, x => U32.is_eq(x, 3), 0, 3, Id.link.one(v, two, i, 0, 3, a, b)))
    case S.Phase.given{} a b:
      K.ff(Empty, Equal.cong(U32, Bool, x => U32.is_eq(x, 3), 1, 3, Id.link.one(v, two, i, 1, 3, a, b)))
    case S.Phase.self{_} a b:
      K.ff(Empty, Equal.cong(U32, Bool, x => U32.is_eq(x, 3), 2, 3, Id.link.one(v, two, i, 2, 3, a, b)))

def here(+two: Nat, +v: Mm.Buffers, +i: Nat, b: S.Link.is(v, two, Gr.U(Pv.Spot.of(Nat.add(i, 0n))), 3)) -> S.Link.is(v, two, U32.inc(Gr.U(Nat.add(64n, Nat.double(i)))), 3):
  (%Equal.sym(U32, U32.inc(Gr.U(Nat.add(64n, Nat.double(i)))), Gr.U(Nat.add(65n, Nat.double(Nat.add(i, 0n)))), At.word.first(i)) : S.Link.is(v, two, _, 3); b)

# the entry k of es, which begin at the entry i
def nth(es: Le.Es(), k: Nat, +i: Nat, +two: Nat, +v: Mm.Buffers, h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(i)))), le: Gc.Le(1n+k, L0.Len(es)), b: S.Link.is(v, two, Gr.U(Pv.Spot.of(Nat.add(i, k))), 3)) -> Empty:
  match es k h le b:
    case Nil{} 0n _ le _:
      K.ff(Empty, le)
    case Nil{} 1n+_ _ le _:
      K.ff(Empty, le)
    case Con{S.Entry.closed{_, _}, _} 0n Tuple{Tuple{_, x}, _} _ b:
      K.ff(Empty, Equal.cong(U32, Bool, z => U32.is_eq(z, 3), 4, 3, Id.link.one(v, two, U32.inc(Gr.U(Nat.add(64n, Nat.double(i)))), 4, 3, x, here(two, v, i, b))))
    case Con{S.Entry{_, _, +p, _}, _} 0n Tuple{Tuple{_, x}, _} _ b:
      not.three(p, two, v, U32.inc(Gr.U(Nat.add(64n, Nat.double(i)))), x, here(two, v, i, b))
    case Con{S.Entry.closed{_, _}, rest} 1n+(+q) Tuple{_, more} le b:
      nth(rest, q, 1n+i, two, v, (%At.word.next(i) : S.Offers.at(rest, v, two, _); more), le, (%K.add.succ(i, q) : S.Link.is(v, two, Gr.U(Pv.Spot.of(_)), 3); b))
    case Con{S.Entry{_, _, _, _}, rest} 1n+(+q) Tuple{_, more} le b:
      nth(rest, q, 1n+i, two, v, (%At.word.next(i) : S.Offers.at(rest, v, two, _); more), le, (%K.add.succ(i, q) : S.Link.is(v, two, Gr.U(Pv.Spot.of(_)), 3); b))

# the words 44 and those of the entries, of a lane whose entries are none of them its own work
def Quiet(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.Alt(S.Link.is(v, two, 44, 0), Hp.Ex(Le.Es(), es => Gc.And(N.Entries.count(v, two, 0n, es), S.Offers.at(es, v, two, 64))))

def low(+two: Nat, +v: Mm.Buffers, h: Quiet(two, v)) -> F.Low(two, v):
  match h:
    case Inl{a}:
      (0, (a, {==}))
    case Inr{Tuple{+es, Tuple{a, _}}}:
      F.count(two, v, 0n, es, a)

def quiet(+two: Nat, +v: Mm.Buffers, +k: Nat, +f: U32, +hk: Gc.Le(1n+k, 8n), +hf: Gc.Le(1n+k, U32.to_nat(f)), +a: S.Link.is(v, two, 44, f), +b: S.Link.is(v, two, Gr.U(Pv.Spot.of(k)), 3), h: Quiet(two, v)) -> Empty:
  match h:
    case Inl{c}:
      K.ff(Empty, Ol.low(k, f, 0, Id.link.one(v, two, 44, f, 0, a, c), hf))
    case Inr{Tuple{+es, Tuple{Tuple{+ds, Tuple{+os, Tuple{+e, Tuple{_, Tuple{_, Tuple{+le, Tuple{c, _}}}}}}}, d}}}:
      +n = {L0.Len(ds) : Nat}
      +l1 = {(%Equal.sym(Le.Es(), es, List.append(&2, S.Entry, ds, os), e) : Gc.Le(n, L0.Len(_)); F.len.app(ds, os)) : Gc.Le(n, L0.Len(es))}
      +l2 = {(%Ol.number.back(n, K.le.trans(n, L0.Len(es), 8n, l1, le)) : Gc.Le(1n+k, _); Ol.low(k, f, Gr.U(n), Id.link.one(v, two, 44, f, Gr.U(n), a, c), hf)) : Gc.Le(1n+k, n)}
      nth(es, k, 0n, two, v, d, K.le.trans(1n+k, n, L0.Len(es), l2, l1), b)

# The words of the state
# ----------------------

def words(+own: Maybe<&2, S.Own>, +c: Ss.Call, +w: Na.Wd, +es: Le.Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, cs: S.Cells, +s: S.Space, h: N.Task.words(own, c, w, es, xs, ys, v, two, cs, s)) -> Gc.And(N.Entries.count(v, two, S.Own.count(own), es), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{_, Tuple{_, Tuple{b, _}}}}:
      (a, b)

def goes.words(ix: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.goes.far(ix, g, l, own, c, es, cs, p, v)) -> Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))):
  match ix g l h:
    case None{} N.Prog{_, _, _, _, +two, _} _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{+ys, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}}}}}:
      words(own, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), p, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} 0n Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{+ys, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}}}}}}:
      words(own, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), p, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} 1n+_ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{+ys, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}}}}}:
      words(own, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), p, a)

def comes.words(ix: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.comes.far(ix, g, l, own, c, es, cs, p, v)) -> Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))):
  match ix g l h:
    case None{} N.Prog{_, _, _, _, +two, _} _ Tuple{Tuple{_, Tuple{+e1, +e2}}, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(_))))))
      %Equal.sym(Le.Es(), es, Nil{}, e2) : Gc.And(N.Entries.count(v, two, 0n, _), S.Offers.at(_, v, two, Gr.U(64n)))
      words(None{}, c, k, Nil{}, Nil{}, Nil{}, v, two, cs, p, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} 0n Tuple{Tuple{_, Tuple{+e1, +e2}}, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(_))))))
      %Equal.sym(Le.Es(), es, Nil{}, e2) : Gc.And(N.Entries.count(v, two, 0n, _), S.Offers.at(_, v, two, Gr.U(64n)))
      words(None{}, c, k, Nil{}, Nil{}, Nil{}, v, two, cs, p, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} 1n+_ Tuple{Tuple{_, Tuple{+e1, +e2}}, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(_))))))
      %Equal.sym(Le.Es(), es, Nil{}, e2) : Gc.And(N.Entries.count(v, two, 0n, _), S.Offers.at(_, v, two, Gr.U(64n)))
      words(None{}, c, k, Nil{}, Nil{}, Nil{}, v, two, cs, p, a)

def gathers.words(ix: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.gathers.far(ix, g, l, own, c, es, cs, p, v)) -> Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))):
  match ix g l h:
    case None{} N.Prog{_, _, _, _, +two, _} _ Tuple{Tuple{_, +e1}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(_))))))
      words(None{}, c, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), p, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} 0n Tuple{Tuple{_, +e1}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(_))))))
      words(None{}, c, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), p, a)
    case Some{_} N.Prog{_, _, _, _, +two, _} 1n+_ Tuple{Tuple{_, +e1}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+ks, Tuple{_, Tuple{+k, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+xs, Tuple{_, Tuple{_, a}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Maybe<&2, S.Own>, own, None{}, e1) : Gc.And(N.Entries.count(v, two, S.Own.count(_), es), S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(_))))))
      words(None{}, c, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), p, a)

def either.words(+ix: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: Gc.Alt(N.Lane.goes.far(ix, g, l, own, c, es, cs, p, v), Gc.Alt(N.Lane.comes.far(ix, g, l, own, c, es, cs, p, v), N.Lane.gathers.far(ix, g, l, own, c, es, cs, p, v)))) -> Gc.And(N.Entries.count(v, N.Prog.two(g), S.Own.count(own), es), S.Offers.at(es, v, N.Prog.two(g), Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))))):
  match h:
    case Inl{a}:
      goes.words(ix, g, l, own, c, es, cs, p, v, a)
    case Inr{Inl{a}}:
      comes.words(ix, g, l, own, c, es, cs, p, v, a)
    case Inr{Inr{a}}:
      gathers.words(ix, g, l, own, c, es, cs, p, v, a)

# The first lane
# --------------

# it has parked no program, and has no work of its own
def Free(+two: Nat, +yb: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(yb, 0n, two, v), Gc.And(S.Link.is(v, two, G.At.park(), 0), Quiet(two, v))))

def Away(+two: Nat, +yb: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, m => Gc.And(Gc.And(N.Lane.link(yb, two, 0n, G.At.park(), a), {U32.is_eq(a, 0) == False{} : Bool}), Gc.And(S.Link.is(yb, two, G.At.mode(), m), {U32.is_eq(m, G.Mode.off()) == False{} : Bool}))))

def First(+two: Nat, +yb: Mm.Buffers) -> Data:
  Gc.Alt(Free(two, yb), Away(two, yb))

def goes(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, h: N.Task.goes.far(ix, g, e, said, cs, yb, S.Task{None{}, S.Hand.runs{0n}, pt, es})) -> First(N.Prog.two(g), yb):
  match pt h:
    case S.Point.call{+c} Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{_, Tuple{+pk, _}}, Tuple{+p, Tuple{_, w}}}}}}}:
      Inl{(v, (vw, (pk, Inr{(es, either.words(ix, g, 0n, None{}, c, es, cs, p, v, w))})))}
    case S.Point.waits{+a1, +a2, +a3, +a4} a:
      Empty.absurd(First(N.Prog.two(g), yb), a)

def runs(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n, said, cs, yb, S.Task{None{}, S.Hand.runs{0n}, pt, es})) -> First(N.Prog.two(g), yb):
  match h:
    case Inl{a}:
      goes(ix, g, e, pt, es, said, cs, yb, a)
    case Inr{Inl{a}}:
      Empty.absurd(First(N.Prog.two(g), yb), a)
    case Inr{Inr{Inl{a}}}:
      Empty.absurd(First(N.Prog.two(g), yb), a)
    case Inr{Inr{Inr{Inl{a}}}}:
      Empty.absurd(First(N.Prog.two(g), yb), a)
    case Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(First(N.Prog.two(g), yb), a)
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(First(N.Prog.two(g), yb), a)

def ne.if(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b h:
    case True{} h:
      K.ff({True{} == False{} : Bool}, h)
    case False{} _:
      {==}

def ne.eq(+x: U32, h: {U32.is_ne(x, 0) == True{} : Bool}) -> {U32.is_eq(x, 0) == False{} : Bool}:
  ne.if(U32.is_eq(x, 0), h)

def up(n: Nat, +a: Nat) -> Gc.Le(a, Nat.add(n, a)):
  match n:
    case 0n:
      K.le.refl(a)
    case 1n+(+p):
      K.le.succ(a, Nat.add(p, a), up(p, a))

# the place of the program is not at 0
def place.pages(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +yb: Mm.Buffers, +a: Nat, +n: Nat, +h: N.Cells.real(y, yb, S.Cells{m, shown, notes, ss}), +sp: Gc.Spots.has(notes, a, n), p: Hp.Ex(Nat, q => Nd.Sized(yb, q))) -> {U32.is_eq(S.Bytes(a), 0) == False{} : Bool}:
  match p:
    case Tuple{+q, Tuple{+e, +lt}}:
      +le = {Li.within.has(notes, a, n, 0n, Mn.W(q), Nd.ends(y, m, shown, notes, ss, yb, q, (e, lt), h), sp) : Gc.Le(Nat.add(n, a), Mn.W(q))}
      ne.eq(S.Bytes(a), Wa.far(a, q, lt, Nb.low(notes, a, n, sp, Nb.reals(y, m, shown, notes, ss, yb, h)), K.le.trans(a, Nat.add(n, a), Mn.W(q), up(n, a), le)))

def place.some(+y: Rt.Layout, cs: S.Cells, +yb: Mm.Buffers, +a: Nat, +n: Nat, h: N.Cells.real(y, yb, cs), +sp: Gc.Spots.has(N.Cells.notes(cs), a, n), +wh: M.Whole(yb, 1)) -> {U32.is_eq(S.Bytes(a), 0) == False{} : Bool}:
  match cs h sp:
    case S.Cells{+m, +shown, +notes, +ss} +h0 +sp0:
      place.pages(y, m, shown, notes, ss, yb, a, n, h0, sp0, Nd.pages(yb, wh))

def parks(+g: N.Prog, pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +re: N.Cells.real(N.Prog.layout(g), yb, cs), +wh: M.Whole(yb, 1), +m: U32, +hm: S.Link.is(yb, N.Prog.two(g), G.At.mode(), m), +nm: {U32.is_eq(m, G.Mode.off()) == False{} : Bool}, h: N.Task.parks(g, said, cs, yb, S.Task{None{}, S.Hand.parks{}, pt, es})) -> First(N.Prog.two(g), yb):
  match pt h:
    case S.Point.waits{+a1, +a2, +a3, +a4} Tuple{_, Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{+a, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+pk, Tuple{_, Tuple{Tuple{+sp, _}, _}}}}}}}}}}}}}}}:
      Inr{(S.Bytes(a), (m, (((v, (vw, pk)), place.some(N.Prog.layout(g), cs, yb, a, Nat.add(24n, N.Prog.two(g)), re, sp, wh)), (hm, nm))))}
    case S.Point.call{+c} a:
      Empty.absurd(First(N.Prog.two(g), yb), a)

def parks.now(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +re: N.Cells.real(N.Prog.layout(g), yb, cs), +wh: M.Whole(yb, 1), +m: U32, +hm: S.Link.is(yb, N.Prog.two(g), G.At.mode(), m), +nm: {U32.is_eq(m, G.Mode.off()) == False{} : Bool},
  h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n, said, cs, yb, S.Task{None{}, S.Hand.parks{}, pt, es})) -> First(N.Prog.two(g), yb):
  match h:
    case Inl{a}:
      Empty.absurd(First(N.Prog.two(g), yb), a)
    case Inr{Inl{a}}:
      Empty.absurd(First(N.Prog.two(g), yb), a)
    case Inr{Inr{Inl{a}}}:
      Empty.absurd(First(N.Prog.two(g), yb), a)
    case Inr{Inr{Inr{Inl{a}}}}:
      Empty.absurd(First(N.Prog.two(g), yb), a)
    case Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(First(N.Prog.two(g), yb), a)
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      parks(g, pt, es, said, cs, yb, re, wh, m, hm, nm, a)

# no lane works: so the mode is that of all lanes
def many(rest: Ts(), es: Le.Es(), +pt: S.Point, +m: U32, h: Gc.Alt({m == G.Mode.many() : U32}, Gc.And(S.Tasks.are_one(Con{S.Task{None{}, S.Hand.parks{}, pt, es}, rest}), S.Yes(S.Nats.has(S.Tasks.lanes(Con{S.Task{None{}, S.Hand.parks{}, pt, es}, rest}), 0n))))) -> {U32.is_eq(m, G.Mode.off()) == False{} : Bool}:
  match rest es h:
    case _ _ Inl{+e}:
      %Equal.sym(U32, m, G.Mode.many(), e) : {U32.is_eq(_, G.Mode.off()) == False{} : Bool}
      {==}
    case Nil{} Nil{} Inr{Tuple{_, a}}:
      K.ff({U32.is_eq(m, G.Mode.off()) == False{} : Bool}, a)
    case Nil{} Con{_, _} Inr{Tuple{a, _}}:
      Empty.absurd({U32.is_eq(m, G.Mode.off()) == False{} : Bool}, a)
    case Con{_, _} Nil{} Inr{Tuple{a, _}}:
      Empty.absurd({U32.is_eq(m, G.Mode.off()) == False{} : Bool}, a)
    case Con{_, _} Con{_, _} Inr{Tuple{a, _}}:
      Empty.absurd({U32.is_eq(m, G.Mode.off()) == False{} : Bool}, a)

def mode.fst(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +ts: Ts(), +o: Nat, +m: U32, h: N.Mode.now(bs, two, r, e, ts, o, m)) -> Gc.Alt({m == G.Mode.many() : U32}, Gc.And(S.Tasks.are_one(ts), S.Yes(S.Nats.has(S.Tasks.lanes(ts), 0n)))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, _}}:
      Inr{a}

def head(ts: Ts(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +re: N.Cells.real(N.Prog.layout(g), yb, cs), +wh: M.Whole(yb, 1), +m: U32, +hm: S.Link.is(yb, N.Prog.two(g), G.At.mode(), m),
  ld: S.Tasks.lead(ts), md: Gc.Alt({m == G.Mode.many() : U32}, Gc.And(S.Tasks.are_one(ts), S.Yes(S.Nats.has(S.Tasks.lanes(ts), 0n)))), h: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, r, e, w}, 1n, said, cs, yb)) -> First(N.Prog.two(g), yb):
  match ts ld md h:
    case Nil{} a _ _:
      Empty.absurd(First(N.Prog.two(g), yb), a)
    case Con{S.Task{None{}, S.Hand.runs{+l}, +pt, +es}, _} +e0 _ Tuple{a, _}:
      runs(ix, g, q, s, r, e, w, pt, es, said, cs, yb, (%e0 : N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n, said, cs, yb, S.Task{None{}, S.Hand.runs{_}, pt, es}); a))
    case Con{S.Task{None{}, S.Hand.parks{}, +pt, +es}, +rest} _ md0 Tuple{a, _}:
      parks.now(ix, g, q, s, r, e, w, pt, es, said, cs, yb, re, wh, m, hm, many(rest, es, pt, m, md0), a)
    case Con{S.Task{None{}, S.Hand.leaves{_}, _, _}, _} a _ _:
      Empty.absurd(First(N.Prog.two(g), yb), a)
    case Con{S.Task{None{}, S.Hand.left{}, _, _}, _} a _ _:
      Empty.absurd(First(N.Prog.two(g), yb), a)
    case Con{S.Task{Some{_}, _, _, _}, _} a _ _:
      Empty.absurd(First(N.Prog.two(g), yb), a)

def lead(a: S.All, h: S.All.once(a)) -> S.Tasks.lead(N.All.tasks(a)):
  match a h:
    case S.All{_, _, _} Tuple{b, _}:
      b

def on(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +wh: M.Whole(yb, 1), h: L.Open.on.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb)) -> First(N.Prog.two(g), yb):
  match h:
    case Tuple{+cs, Tuple{+m, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{Tuple{_, Tuple{+re, _}}, Tuple{_, oc}}, Tuple{tn, _}}, Tuple{_, Tuple{Tuple{md, _}, Tuple{_, Tuple{_, Tuple{+hm, _}}}}}}, _}}}}}}:
      head(N.All.tasks(a), ix, g, q, s, r, e, w, S.Said.ids(N.All.said(a)), cs, yb, re, wh, m, hm, lead(a, oc), mode.fst(yb, N.Prog.two(g), r, e, N.All.tasks(a), 0n, m, md), tn)

def body(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +j: Nat, +last: Bool, +ps: List<&2, Gc.Spot>, h: N.Halts.body(g, q, c, ck, v, x, z, u, w, j, last, ps)) -> Gc.And(S.Link.is(v, N.Prog.two(g), G.At.park(), 0), S.Link.is(v, N.Prog.two(g), 44, 0)):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{p, Tuple{k, _}}}}, _}}}:
      (p, k)

def halts(ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, h: N.Halts.at.far(ix, g, q, c, ck, v)) -> Gc.And(S.Link.is(v, N.Prog.two(g), G.At.park(), 0), S.Link.is(v, N.Prog.two(g), 44, 0)):
  match ix h:
    case None{} Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+j, Tuple{+last, Tuple{+ps, b}}}}}}}:
      body(g, q, c, ck, v, x, z, u, w, j, last, ps, b)
    case Some{_} Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+j, Tuple{+last, Tuple{+ps, Tuple{_, b}}}}}}}}:
      body(g, q, c, ck, v, x, z, u, w, j, last, ps, b)

def halted(+two: Nat, +yb: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(yb, 0n, two, v), h: Gc.And(S.Link.is(v, two, G.At.park(), 0), S.Link.is(v, two, 44, 0))) -> First(two, yb):
  match h:
    case Tuple{a, b}:
      Inl{(v, (vw, (a, Inl{b})))}

# LEMMA. Or the epoch is not the one of the turn
def first(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a: S.All, +yb: Mm.Buffers, +wh: M.Whole(yb, 1), h: L.Open.far(ix, N.Turn{g, q, s, r, e, w}, 0n, w0, a, yb)) -> Gc.Alt(Gc.And(S.Link.is(yb, N.Prog.two(g), G.At.epoch(), U32.inc(e)), S.Yes(U32.is_lt(e, 4294967294))), First(N.Prog.two(g), yb)):
  match h:
    case Tuple{Tuple{Inl{o}, _}, _}:
      Inr{on(ix, g, q, s, r, e, w, w0, a, yb, wh, o)}
    case Tuple{Tuple{Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{x, _}, Tuple{_, Tuple{y, _}}}}}}}}}}}}, _}, _}:
      Inl{(x, y)}
    case Tuple{Tuple{Inr{Inr{Tuple{Tuple{+c, Tuple{+ck, Tuple{_, Tuple{+v, Tuple{+vw, x}}}}}, _}}}, _}, _}:
      Inr{halted(N.Prog.two(g), yb, v, vw, halts(ix, g, q, c, ck, v, x))}
