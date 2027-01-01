# A lane that fails works for an offer
# ====================================
#
# Busy of ./lanes_lane.bend says it of the words before the save, or the first lane has no parked program; but then it has nothing lent, and Lent says that it has. LEMMA busy: behind the save, where the state speaks, the word 17 of the lane is 1.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/lens.bend as Ln2
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spared.bend as Sp
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_links.bend as Ln
import ./lanes_bridge.bend as Br
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_end_facts.bend as Ef
import ./lanes_end_from.bend as En
import ./lanes_end_rests.bend as Er
import ../../Machine/proofs/writes.bend as W
import ./lanes_end_law.bend as El
import ./lanes_end_there.bend as Et
import ./lanes_own_law.bend as Ol
import ./lanes_fail_writes.bend as Fw
import ./lanes_fails_law.bend as Fa
import ./lanes_first_back.bend as Fb
import ./lanes_marks_shown.bend as Mr
import ./lanes_joins_keeps.bend as Jk
import ./lanes_known_on.bend as Ko
import ./lanes_rest.bend as Re
import ./lanes_rest_word.bend as Wo
import ./lanes_room_task.bend as Rt
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_vars.bend as Qv
import ./lanes_quits_words.bend as Qw
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_zero.bend as Q0

def Vs() -> Data:
  List<&2, U32>

def Run(+l: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers) -> Data:
  {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}

# the zones of the save
def few(+l: Nat, +two: Nat, +b: Bool, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +g0: Et.Longs(two, bs), +rm: Le.Room(vs), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +fx: Ef.Fix(l, two, b, wd, vs), +rn: Run(l, vs, bs, yv, yb)) ->
  Sa.From(Qw.Few(Jk.Start(l, two), two, Nil{}), bs, yb):
  +sm = {Et.small(two, bs, g0) : Sw.Small(two)}
  +hb = {Qv.based(l, two, b, wd, vs, fx) : Ef.Has(vs, G.Base(), Ln.Start(l, two))}
  +vb = {Qs.At(l, two, bs) : Mm.Buffers}
  +vw = {Qs.view(l, two, bs, hl, g0, sm) : S.View.of(bs, l, two, vb)}
  Jk.one(l, two, Qw.Few(Jk.Start(l, two), two, Nil{}), vs, bs, Me.St{yv, yb}, vb, Qw.spots(l, two, Nil{}, hl, ro), rm, Qs.sees(l, two, vs, bs, vb, sm, hb, vw), Qv.reled(l, two, b, wd, vs, fx), rn, (hf, Q0.seen(l, two, bs, vb, Q0.before(l, two, vs, bs, rm, hb, so, Et.there(l, two, bs, 0n, hl, {==}, g0)), vw)))

def turned(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32, h: Sp.Same(u, w, 0, j)) -> Sp.Same(w, u, 0, j):
  match h:
    case Tuple{a, b}:
      (Equal.sym(Maybe<&2, U32>, Me.Read(w, 0, j), Me.Read(u, 0, j), a), Equal.sym(Maybe<&2, U32>, W.Size(w, 0), W.Size(u, 0), b))

# a word of the lane that the save keeps
def kept(+l: Nat, +two: Nat, +bs: Mm.Buffers, +yb: Mm.Buffers, +i: U32, +x: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +sm: Sw.Small(two), +hi: Gc.Le(1n+U32.to_nat(i), 128n), +t: Qw.Yes(Re.Told.has(Qw.Stay(), i)), +f: Sa.From(Qw.Few(Jk.Start(l, two), two, Nil{}), bs, yb), h: N.Lane.link(bs, two, l, i, x)) -> N.Lane.link(yb, two, l, i, x):
  Wo.lane.view(l, two, i, x, bs, yb, sm, hi, turned(yb, bs, Wo.Raw(l, two, i), Qw.same(l, two, Nil{}, yb, bs, i, hl, ro, t, Qw.keeps(l, two, Nil{}, bs, yb, bs, hl, ro, f, Pl.from.none(Wi.Words(Ko.Start(l, two), Ko.Rel(two), Nil{}), bs)))), h)

def slot.of(+l: Nat, +two: Nat, +yb: Mm.Buffers, +sm: Sw.Small(two), h: N.Lane.link(yb, two, l, 17, 1)) -> Rt.Works.word(l, two, yb):
  match h:
    case Tuple{+v, Tuple{+vw, a}}:
      Mr.link.of(yb, l, two, v, 17n, 17, 1, sm, vw, {==}, a)

def one(+vs: Vs(), +i: U32, +a: U32, +b: U32, h: Ef.Has(vs, i, a), g: Ef.Has(vs, i, b)) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, Me.At(U32, vs, i, 0), Some{b}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Some{a}, h), g))

# what is lent to the first lane is its parked program
def none(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +hm: Ef.Has(vs, G.Me(), 0), +pk: S.Link.is(bs, two, G.At.park(), 0), a: En.Aside(two, vs, bs), h: Fa.Lent(vs)) -> Empty:
  match a h:
    case Tuple{+x, Tuple{+hx, +lx}} Tuple{+me, Tuple{+as, Tuple{+h1, Tuple{+h2, +nz}}}}:
      +e1 = {one(vs, G.Me(), me, 0, h1, hm) : {me == 0 : U32}}
      +e2 = {one(vs, G.Aside(), as, x, h2, hx) : {as == x : U32}}
      +e3 = {K.some.inj(U32, x, 0, Equal.trans(Maybe<&2, U32>, Some{x}, S.Link(bs, two, G.At.park()), Some{0}, Equal.sym(Maybe<&2, U32>, S.Link(bs, two, G.At.park()), Some{x}, lx), pk)) : {x == 0 : U32}}
      +n1 = {(%e1 : {U32.is_ne(U32.or(_, as), 0) == True{} : Bool}; nz) : {U32.is_ne(U32.or(0, as), 0) == True{} : Bool}}
      +n2 = {(%Equal.trans(U32, as, x, 0, e2, e3) : {U32.is_ne(U32.or(0, _), 0) == True{} : Bool}; n1) : {U32.is_ne(U32.or(0, 0), 0) == True{} : Bool}}
      K.ff(Empty, n2)

def first(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +hm: Ef.Has(vs, G.Me(), 0), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +a: En.Aside(two, vs, bs), le: Fa.Lent(vs), bu: Gc.Alt(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, 17, 1))) -> N.Lane.link(bs, two, 0n, 17, 1):
  match bu:
    case Inl{+p}:
      Empty.absurd(N.Lane.link(bs, two, 0n, 17, 1), none(two, vs, bs, hm, p, a, le))
    case Inr{+w}:
      (v, (vw, Mr.of.link(bs, 0n, two, v, 17n, 17, 1, sm, vw, {==}, {==}, Fb.to.slot(bs, two, 17n, 17, 1, {==}, w))))

def word(l: Nat, +two: Nat, +b: Bool, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +g0: Et.Longs(two, bs), +rm: Le.Room(vs), fx: Ef.Fix(l, two, b, wd, vs), +wo: L.Stays(L.Words.code(l), Gr.U(l), Me.St{vs, bs}), +le: Fa.Lent(vs), bu: L.Either.lane(l, Gc.Alt(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, 17, 1)), N.Lane.link(bs, two, l, 17, 1))) ->
  N.Lane.link(bs, two, l, 17, 1):
  match l hl fx wo bu:
    case 0n +hl Tuple{+hm, +fr} +wo bu:
      +sm = {Et.small(two, bs, g0) : Sw.Small(two)}
      first(two, vs, bs, Qs.At(0n, two, bs), hm, sm, Qs.view(0n, two, bs, hl, g0, sm), K.p2.snd(Er.Mode(two, vs, bs), En.Aside(two, vs, bs), En.two.words(two, b, wd, vs, bs, rm, g0, (hm, fr), wo)), le, bu)
    case 1n+_ _ _ _ bu:
      bu

def with(+l: Nat, +two: Nat, +b: Bool, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +rn: Run(l, vs, bs, yv, yb), +le: Fa.Lent(vs), bu: L.Either.lane(l, Gc.Alt(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, 17, 1)), N.Lane.link(bs, two, l, 17, 1)),
  va: Gc.And(Ln2.Enough(vs), El.Vars(l, two, b, wd, vs, bs))) -> Rt.Works.word(l, two, yb):
  match va:
    case Tuple{_, Tuple{+rm, Tuple{+g0, Tuple{+fx, Tuple{+wo, _}}}}}:
      +sm = {Et.small(two, bs, g0) : Sw.Small(two)}
      slot.of(l, two, yb, sm, kept(l, two, bs, yb, 17, 1, hl, ro, sm, {==}, {==}, few(l, two, b, wd, vs, bs, yv, yb, hl, ro, g0, rm, hf, so, fx, rn), word(l, two, b, wd, vs, bs, hl, g0, rm, fx, wo, le, bu)))

def bit(+d: M.Disp, +l: Nat, +two: Nat, +q: Bool, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, two, wd, yb), +rn: Run(l, vs, bs, yv, yb), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +le: Fa.Lent(vs), bu: L.Either.lane(l, Gc.Alt(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, 17, 1)), N.Lane.link(bs, two, l, 17, 1)),
  +kn: Ol.Kept(l, two, Me.Bit(q), wd, d, vs, bs)) -> Rt.Works.word(l, two, yb):
  with(l, two, Bool.not(q), wd, vs, bs, yv, yb, hl, Qs.room(d, two, wd, yb, ft), hf, so, rn, le, bu, El.vars.of(d, l, two, q, wd, vs, bs, yv, yb, hl, rn, ft, kn))

# LEMMA
def busy(+d: M.Disp, +l: Nat, +two: Nat, +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +wd: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, two, wd, yb), +rn: Run(l, vs, bs, yv, yb), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +le: Fa.Lent(vs), bu: L.Either.lane(l, Gc.Alt(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, 17, 1)), N.Lane.link(bs, two, l, 17, 1)),
  +kn: Ol.Kept(l, two, r, wd, d, vs, bs)) -> Rt.Works.word(l, two, yb):
  bit(d, l, two, U32.is_eq(r, 1), wd, vs, bs, yv, yb, hl, ft, rn, hf, so, le, bu, (%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr)) : Ol.Kept(l, two, _, wd, d, vs, bs); kn))
