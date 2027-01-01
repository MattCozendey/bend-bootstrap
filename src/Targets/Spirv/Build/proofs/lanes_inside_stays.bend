# What a turn of the lane leaves of its words of control
# ======================================================
#
# ./lanes_inside_blank.bend gives the turn of the lane on its view v. LEMMA stands: each word is as it was, or the turn stores it. So the first 16 words stay (LEMMA lows), and the links (LEMMA links). A word between them stays when the walk leaves it (LEMMA mid): so the lane
# is Calm (LEMMA calm), and its memory does not end before where it ended (LEMMA rises).

import Base
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/stores.bend as St
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_turn.bend as Wt
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_ahead.bend as Ah
import ../../Machine/proofs/stores_both.bend as Bo
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_holds.bend as H
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_links.bend as Il2
import ../../Machine/proofs/together_step.bend as Tp
import ./lanes_inside_kept.bend as Ky
import ./lanes_known_on.bend as Ko
import ../../Machine/proofs/group.bend as Sl
import ./lanes_next_joined.bend as Jo
import ./lanes_done_asks.bend as Da
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_slots.bend as Sx
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_boots_act.bend as Boa
import ./lanes_ground.bend as E
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Lg

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# A word is as it was, or the turn stores it
# ------------------------------------------

def stored.at(p: Bool, q: Bool, +c: U32, +j: U32, +b: U32, +i: U32, +ts: T.Touches(), +r: Bool, +ec: {U32.is_eq(c, b) == p : Bool}, +ej: {U32.is_eq(j, i) == q : Bool}, a: Tp.In(T.Touch{True{}, c, j}, ts), e: {Bool.and(Bool.not(Bool.and(p, q)), r) == False{} : Bool}, next: {r == False{} : Bool} -> Tp.In(T.Touch{True{}, b, i}, ts)) -> Tp.In(T.Touch{True{}, b, i}, ts):
  match p q:
    case True{} True{}:
      %U32p.u32.eq(c, b, ec) : Tp.In(T.Touch{True{}, _, i}, ts)
      %U32p.u32.eq(j, i, ej) : Tp.In(T.Touch{True{}, c, _}, ts)
      a
    case True{} False{}:
      next(e)
    case False{} _:
      next(e)

def stored(cs: St.Stores(), +ts: T.Touches(), +b: U32, +i: U32, m: Bo.Made(cs, ts), e: {St.Not(cs, b, i) == False{} : Bool}) -> Tp.In(T.Touch{True{}, b, i}, ts):
  match cs m e:
    case Nil{} _ e:
      K.ft(Tp.In(T.Touch{True{}, b, i}, ts), e)
    case Con{St.Store{+c, +j, _}, +rest} Tuple{a, r} e:
      stored.at(U32.is_eq(c, b), U32.is_eq(j, i), c, j, b, i, ts, St.Not(rest, b, i), {==}, {==}, a, e, z => stored(rest, ts, b, i, r, z))

def Keep(+v: Mm.Buffers, +v2: Mm.Buffers, +b: U32, +i: U32) -> Data:
  {Me.Read(v2, b, i) == Me.Read(v, b, i) : Mu()}

def stays.if(r: Bool, +cs: St.Stores(), +ts: T.Touches(), +v: Mm.Buffers, +v2: Mm.Buffers, +b: U32, +i: U32, e: {St.Not(cs, b, i) == r : Bool}, +q: {v2 == St.After(cs, v) : Mm.Buffers}, +t: St.There(cs, v), m: Bo.Made(cs, ts)) -> Gc.Alt(Keep(v, v2, b, i), Tp.In(T.Touch{True{}, b, i}, ts)):
  match r:
    case True{}:
      Inl{(%Equal.sym(Mm.Buffers, v2, St.After(cs, v), q) : {Me.Read(_, b, i) == Me.Read(v, b, i) : Mu()}; St.kept(cs, v, b, i, t, e))}
    case False{}:
      Inr{stored(cs, ts, b, i, m, e)}

# LEMMA. Of the turn from t and v that touches ts, on the side of v
def stands(+t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers, +b: U32, +i: U32, d: Wt.Same(t, v, ts, t2, v2)) -> Gc.Alt(Keep(v, v2, b, i), Tp.In(T.Touch{True{}, b, i}, ts)):
  (+cs, ((_, +e), ((_, +i0), +m))) = d
  stays.if(St.Not(cs, b, i), cs, ts, v, v2, b, i, {==}, e, i0, m)

# The first words of control, and the links
# -----------------------------------------

def low.of(+v: Mm.Buffers, +v2: Mm.Buffers, +ts: T.Touches(), +i: U32, +lt: Gc.Le(1n+U32.to_nat(i), 16n), hi: Mr.High.all(ts), h: Gc.Alt(Keep(v, v2, 0, i), Tp.In(T.Touch{True{}, 0, i}, ts))) -> Keep(v, v2, 0, i):
  match h:
    case Inl{e}:
      e
    case Inr{q}:
      K.ff(Keep(v, v2, 0, i), K.trans3(Bool, False{}, Nat.is_le(17n, 16n), Nat.is_le(17n, 16n), True{}, {==}, {==}, K.le.trans(17n, 1n+U32.to_nat(i), 16n, Sr.high.one(i, Sr.high.at(ts, T.Touch{True{}, 0, i}, hi, q)), lt)))

# LEMMA: a word before the word 16
def lows(+t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers, +i: U32, +lt: Gc.Le(1n+U32.to_nat(i), 16n), hi: Mr.High.all(ts), d: Wt.Same(t, v, ts, t2, v2)) -> Keep(v, v2, 0, i):
  low.of(v, v2, ts, i, lt, hi, stands(t, v, ts, t2, v2, 0, i, d))

def late.of(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +ts: T.Touches(), +i: U32, +ro: Re.Room(two), +le: Gc.Le(Sl.Slice.links(two), U32.to_nat(i)), +lo: Yes(Ls.Touches.may(Gr.U(two), ts)), h: Gc.Alt(Keep(v, v2, 0, i), Tp.In(T.Touch{True{}, 0, i}, ts))) -> Keep(v, v2, 0, i):
  match h:
    case Inl{e}:
      e
    case Inr{q}:
      K.ff(Keep(v, v2, 0, i), Ko.no.succ(Sl.Slice.links(two), K.le.trans(1n+Sl.Slice.links(two), 1n+U32.to_nat(i), Sl.Slice.links(two), le, Sr.under(two, i, Sr.two.fits(two, ro), Da.may.at(ts, Gr.U(two), T.Touch{True{}, 0, i}, q, lo)))))

def link.at(+two: Nat, +j: Nat, +ro: Re.Room(two), +lt: Gc.Le(1n+j, 128n)) -> Gc.Le(Sl.Slice.links(two), U32.to_nat(Gr.U(Nat.add(Sl.Slice.links(two), j)))):
  +n = {Nat.add(Sl.Slice.links(two), j) : Nat}
  +b = {K.le.trans(n, 1n+n, Nat.mul(64n, Sl.Slice.size(two)), K.le.right(1n, n), K.le.trans(1n+n, Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), Sx.in.slice(two, j, lt), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))))) : Gc.Le(n, Nat.mul(64n, Sl.Slice.size(two)))}
  %Equal.sym(Nat, U32.to_nat(Gr.U(n)), n, Pc.to.u(n, Nu.fits.le(Nms.n32(), n, Nat.mul(64n, Sl.Slice.size(two)), b, V.fits(two, ro)))) : Gc.Le(Sl.Slice.links(two), _)
  K.le.add(Sl.Slice.links(two), j)

def words(n: Nat, +k: Nat, +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers, +ro: Re.Room(two), +lo: Yes(Ls.Touches.may(Gr.U(two), ts)), +d: Wt.Same(t, v, ts, t2, v2), +lt: Gc.Le(Nat.add(n, k), 128n)) -> S.Words.both(n, v, 0, Nat.add(Sl.Slice.links(two), k), v2, 0, Nat.add(Sl.Slice.links(two), k)):
  match n lt:
    case 0n _:
      Unit{}
    case 1n+(+p) +lt:
      +l = Sl.Slice.links(two)
      +i = {Gr.U(Nat.add(Nat.add(l, k), p)) : U32}
      +lk = {(%K.add.comm(p, k) : Gc.Le(1n+_, 128n); lt) : Gc.Le(1n+Nat.add(k, p), 128n)}
      +le = {(%Equal.sym(Nat, Nat.add(Nat.add(l, k), p), Nat.add(l, Nat.add(k, p)), K.add.assoc(l, k, p)) : Gc.Le(l, U32.to_nat(Gr.U(_))); link.at(two, Nat.add(k, p), ro, lk)) : Gc.Le(l, U32.to_nat(i))}
      (Equal.sym(Mu(), Me.Read(v2, 0, i), Me.Read(v, 0, i), late.of(two, v, v2, ts, i, ro, le, lo, stands(t, v, ts, t2, v2, 0, i, d))), words(p, k, two, t, v, ts, t2, v2, ro, lo, d, K.le.trans(Nat.add(p, k), 1n+Nat.add(p, k), 128n, K.le.right(1n, Nat.add(p, k)), lt)))

# LEMMA
def links(+two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +ts: T.Touches(), +t2: Mm.Buffers, +v2: Mm.Buffers, +ro: Re.Room(two), +lo: Yes(Ls.Touches.may(Gr.U(two), ts)), +d: Wt.Same(t, v, ts, t2, v2)) -> Il2.Links(two, v, v2):
  ((%K.add.zero(Sl.Slice.links(two)) : S.Words.both(96n, v, 0, _, v2, 0, _); words(96n, 0n, two, t, v, ts, t2, v2, ro, lo, d, {==})), words(28n, 100n, two, t, v, ts, t2, v2, ro, lo, d, {==}))

# A word between them
# -------------------

# the lane sees the word that the walk has
def seen(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +lt: Gc.Le(1n+q, 112n), h: Wt.Sees(l, y, ks, ys, n, s, two, last, w, t, v)) -> {Me.Read(v, 0, Gr.U(Nat.add(16n, q))) == Me.Read(w, 0, Gr.U(Nat.add(16n, q))) : Mu()}:
  match h:
    case Tuple{_, Tuple{+kp, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, +cw}}}}, _}}}:
      +i = {Gr.U(Nat.add(16n, q)) : U32}
      +e0 = {Lg.fst(Sc.Buffer.same(w, t, 0), Sc.Buffer.same(t, w, 2), Lg.fst(Gc.And(Sc.Buffer.same(w, t, 0), Sc.Buffer.same(t, w, 2)), {W.Size(t, 1) == W.Size(w, 1) : Mu()}, Jo.silent.of(w, t, ys, n, s, Wt.kept.to(ys, n, s, w, t, kp)))) : Sc.Buffer.same(w, t, 0)}
      +a = {Wt.one(Nat.sub(Sl.Slice.links(two), 16n), q, 0, 16n, t, v, K.le.trans(1n+q, 112n, Nat.sub(Sl.Slice.links(two), 16n), lt, K.le.add(112n, Nat.mul(32n, two))), cw) : {Me.Read(t, 0, i) == Me.Read(v, 0, i) : Mu()}}
      Equal.trans(Mu(), Me.Read(v, 0, i), Me.Read(t, 0, i), Me.Read(w, 0, i), Equal.sym(Mu(), Me.Read(t, 0, i), Me.Read(v, 0, i), a), Equal.sym(Mu(), Me.Read(w, 0, i), Me.Read(t, 0, i), V.at.read(t, w, 0, i, e0)))

# the walk leaves the word 16+q: so does the lane
def Two(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers) -> Data:
  Gc.And(Wt.Sees(l, y, ks, ys, n, s, two, last, w, t, v), Wt.Sees(l, y, ks, ys, n, s, two, False{}, w2, t2, v2))

# LEMMA
def mid(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +q: Nat, +lt: Gc.Le(1n+q, 112n), h: Two(l, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2), e: Keep(w, w2, 0, Gr.U(Nat.add(16n, q)))) -> Keep(v, v2, 0, Gr.U(Nat.add(16n, q))):
  (a, b) = h
  +i = {Gr.U(Nat.add(16n, q)) : U32}
  K.trans3(Mu(), Me.Read(v2, 0, i), Me.Read(w2, 0, i), Me.Read(w, 0, i), Me.Read(v, 0, i), seen(l, y, ks, ys, n, s, two, False{}, w2, t2, v2, q, lt, b), e, Equal.sym(Mu(), Me.Read(v, 0, i), Me.Read(w, 0, i), seen(l, y, ks, ys, n, s, two, last, w, t, v, q, lt, a)))

def Mids(ps: List<&2, Nat>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And(Gc.And({p == Nat.add(16n, Nat.sub(p, 16n)) : Nat}, Gc.Le(1n+Nat.sub(p, 16n), 112n)), Mids(rest))

def start(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +q: U32, e: Keep(v, w, 0, q)) -> Keep(v, w, 0, U32.add(Ko.Start(0n, two), q)):
  %Equal.sym(U32, U32.add(0, q), q, Boa.zero.add(q)) : {Me.Read(w, 0, _) == Me.Read(v, 0, _) : Mu()}
  e

def name(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +p: Nat, +q: Nat, +ep: {p == Nat.add(16n, q) : Nat}, +lt: Gc.Le(1n+q, 112n), h: Two(l, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2), e: Keep(w, w2, 0, U32.add(Ko.Start(0n, two), Gr.U(p)))) -> Keep(v, v2, 0, U32.add(Ko.Start(0n, two), Gr.U(p))):
  start(two, v, v2, Gr.U(p), (%Equal.sym(Nat, p, Nat.add(16n, q), ep) : Keep(v, v2, 0, Gr.U(_)); mid(l, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2, q, lt, h, (%ep : Keep(w, w2, 0, Gr.U(_)); Ky.zero(two, w, w2, Gr.U(p), e)))))

# LEMMA
def sames(ps: List<&2, Nat>, +l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, m: Mids(ps), +h: Two(l, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2), e: Is.Sames(ps, 0n, two, w, w2)) -> Is.Sames(ps, 0n, two, v, v2):
  match ps m e:
    case Nil{} _ _:
      Unit{}
    case Con{+p, +rest} Tuple{Tuple{+m1, +m2}, mr} Tuple{e1, er}:
      (name(l, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2, p, Nat.sub(p, 16n), m1, m2, h, e1), sames(rest, l, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2, mr, h, er))

# LEMMA
def calm(l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +h: Two(l, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2), +li: Il2.Links(two, v, v2), e: Mr.Stays(l, two, w, w2)) -> Ah.Calm(l, two, v, v2):
  match l h e:
    case 0n _ _:
      Inr{((Il2.link(two, v, v2, 20n, Inl{{==}}, li), Il2.link(two, v, v2, 21n, Inl{{==}}, li)), (Il2.link(two, v, v2, 44n, Inl{{==}}, li), Il2.link(two, v, v2, 45n, Inl{{==}}, li)))}
    case 1n+(+p) +h e:
      sames(Is.Named(), 1n+p, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2, (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))))))), h, e)

# The end of the memory of the first lane
# ---------------------------------------

# what the walk says of it
def Ends(l: Nat, +w: Mm.Buffers, +w2: Mm.Buffers) -> Type:
  match l:
    case 0n:
      Keep(w, w2, 0, G.Pages.all()) & E.Ends.up(w, w2)
    case 1n+_:
      Unit

def back(+w: Mm.Buffers, +v: Mm.Buffers, +i: U32, e: {Me.Read(v, 0, i) == Me.Read(w, 0, i) : Mu()}) -> {Me.Read(w, 0, i) == Me.Read(v, 0, i) : Mu()}:
  Equal.sym(Mu(), Me.Read(v, 0, i), Me.Read(w, 0, i), e)

# LEMMA
def rises(l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +w2: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +h: Two(l, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2), e: Ends(l, w, w2)) -> Ah.Rises(l, v, v2):
  match l h e:
    case 0n Tuple{+a, +b} Tuple{p, up}:
      +r = {(a, b) : Two(0n, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2)}
      (mid(0n, y, ks, ys, n, s, two, last, w, t, v, w2, t2, v2, 18n, {==}, r, p),
        Ky.ends(w, w2, v, v2, back(w, v, 28, seen(0n, y, ks, ys, n, s, two, last, w, t, v, 12n, {==}, a)), back(w, v, 29, seen(0n, y, ks, ys, n, s, two, last, w, t, v, 13n, {==}, a)), seen(0n, y, ks, ys, n, s, two, False{}, w2, t2, v2, 12n, {==}, b), seen(0n, y, ks, ys, n, s, two, False{}, w2, t2, v2, 13n, {==}, b), up))
    case 1n+_ _ _:
      Unit{}
