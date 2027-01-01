# lanes: where a lane stands when it is to show
# =============================================
#
# A lane that shows is behind the operation of its jump (Called.by of ./lanes_lane_call.bend), and nothing is said of its slice there but what it would save if the pass ended now. LEMMA ends: what the lane sees there (v), and that what it
# would save is v after at most two words of its memory, the values of the jump in its frames, and its own words. So the registers and the links of that state are those of v (LEMMAS machine and link).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/banks_end.bend as Be
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/pass_far.bend as Pf
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_ends.bend as En
import ./lanes_lane_quiet.bend as Lq
import ./lanes_known_on.bend as Ko
import ./lanes_on_view.bend as V
import ./lanes_end_there.bend as Et
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_zero.bend as Q0
import ./lanes_ready_save.bend as Ry
import ./lanes_inside_clause.bend as Ic
import ./lanes_call_kept.bend as Ck
import ./lanes_save_plain.bend as Sp
import ./lanes_save_sees.bend as Sv
import ./lanes_saves_on.bend as So
import ./lanes_steps.bend as T
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta
import ./lanes_shows_quiet.bend as Qu

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Lk(+two: Nat) -> Nat:
  Sl.Slice.links(two)

# The words that stay
# -------------------

# v after the two words of Top and the values of the jump
def Last(+p: La.Two, +g: Ta.Gave, +t: U32, +i: Nat, +v: Bs()) -> Bs():
  St.After(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v))

def no.memory(p: La.Two, +t: U32, +q: U32) -> {St.Not(La.Puts(p, t), 0, q) == True{} : Bool}:
  match p:
    case La.Two.none{}:
      {==}
    case La.Two.both{+x, +y}:
      {==}

# the word q is before the frames or behind them
def Out(+q: Nat, +top: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+q, 64n), Gc.Le(top, q))

def ne(+q: Nat, +i: Nat, +k: Nat, +top: Nat, +lo: Gc.Le(64n, i), +up: Gc.Le(1n+Nat.add(i, k), top), o: Out(q, top)) -> {Nat.is_eq(Nat.add(i, k), q) == False{} : Bool}:
  match o:
    case Inl{b}:
      Be.ne.less(q, Nat.add(i, k), K.le.trans(1n+q, 64n, Nat.add(i, k), b, K.le.trans(64n, i, Nat.add(i, k), lo, K.le.add(i, k))))
    case Inr{b}:
      Pp.lt.ne(Nat.add(i, k), q, K.le.trans(1n+Nat.add(i, k), top, q, up, b))

def away(+q: Nat, +i: Nat, +k: Nat, +n: Nat, +top: Nat, +lo: Gc.Le(64n, i), +lk: Gc.Le(1n+k, n), +hi: Gc.Le(Nat.add(n, i), top), +fq: Pc.Fits(q), +ft: Pc.Fits(top), o: Out(q, top)) -> {Bool.not(U32.is_eq(Gr.U(Nat.add(i, k)), Gr.U(q))) == True{} : Bool}:
  +up = {Li.le([i, k, n, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{3n}, (lk, (hi, Unit{})), {==}) : Gc.Le(1n+Nat.add(i, k), top)}
  +fa = {Nu.fits.le(Nm.n32(), Nat.add(i, k), top, K.le.trans(Nat.add(i, k), 1n+Nat.add(i, k), top, K.le.succ(Nat.add(i, k), Nat.add(i, k), K.le.refl(Nat.add(i, k))), up), ft) : Pc.Fits(Nat.add(i, k))}
  %Equal.sym(Bool, U32.is_eq(Gr.U(Nat.add(i, k)), Gr.U(q)), False{}, Pp.other.word(Nat.add(i, k), q, fa, fq, ne(q, i, k, top, lo, up, o))) : {Bool.not(_) == True{} : Bool}
  {==}

def add.zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, add.zero(p))

def away.first(+q: Nat, +i: Nat, +n: Nat, +top: Nat, +lo: Gc.Le(64n, i), +lk: Gc.Le(1n, n), +hi: Gc.Le(Nat.add(n, i), top), +fq: Pc.Fits(q), +ft: Pc.Fits(top), +o: Out(q, top)) -> {Bool.not(U32.is_eq(Gr.U(i), Gr.U(q))) == True{} : Bool}:
  %add.zero(i) : {Bool.not(U32.is_eq(Gr.U(_), Gr.U(q))) == True{} : Bool}
  away(q, i, 0n, n, top, lo, lk, hi, fq, ft, o)

def away.at(+q: Nat, +i: Nat, +k: Nat, +n: Nat, +top: Nat, +lo: Gc.Le(64n, i), +lk: Gc.Le(1n+k, n), +hi: Gc.Le(Nat.add(n, i), top), +fq: Pc.Fits(q), +ft: Pc.Fits(top), +o: Out(q, top)) -> {Bool.not(U32.is_eq(U32.add(Gr.U(i), Gr.U(k)), Gr.U(q))) == True{} : Bool}:
  %Gr.nat(i, k) : {Bool.not(U32.is_eq(_, Gr.U(q))) == True{} : Bool}
  away(q, i, k, n, top, lo, lk, hi, fq, ft, o)

def no.frame(g: Ta.Gave, +q: Nat, +i: Nat, +top: Nat, +lo: Gc.Le(64n, i), +fq: Pc.Fits(q), +ft: Pc.Fits(top), +o: Out(q, top), l: Ta.Within(g, i, top)) -> {St.Not(Ta.Gives(g, Gr.U(i)), 0, Gr.U(q)) == True{} : Bool}:
  match g l:
    case Ta.Gave.none{} _:
      {==}
    case Ta.Gave.one{_, _} +l:
      K.and.i(Bool.not(U32.is_eq(U32.add(Gr.U(i), 1), Gr.U(q))), Bool.and(Bool.not(U32.is_eq(Gr.U(i), Gr.U(q))), True{}), away.at(q, i, 1n, 2n, top, lo, {==}, l, fq, ft, o),
        K.and.i(Bool.not(U32.is_eq(Gr.U(i), Gr.U(q))), True{}, away.first(q, i, 2n, top, lo, {==}, l, fq, ft, o), {==}))
    case Ta.Gave.two{_, _, _, _} +l:
      +n0 = K.and.i(Bool.not(U32.is_eq(Gr.U(i), Gr.U(q))), True{}, away.first(q, i, 4n, top, lo, {==}, l, fq, ft, o), {==})
      +n1 = K.and.i(Bool.not(U32.is_eq(U32.add(Gr.U(i), 1), Gr.U(q))), Bool.and(Bool.not(U32.is_eq(Gr.U(i), Gr.U(q))), True{}), away.at(q, i, 1n, 4n, top, lo, {==}, l, fq, ft, o), n0)
      +n2 = K.and.i(Bool.not(U32.is_eq(U32.add(Gr.U(i), 2), Gr.U(q))), Bool.and(Bool.not(U32.is_eq(U32.add(Gr.U(i), 1), Gr.U(q))), Bool.and(Bool.not(U32.is_eq(Gr.U(i), Gr.U(q))), True{})), away.at(q, i, 2n, 4n, top, lo, {==}, l, fq, ft, o), n1)
      K.and.i(Bool.not(U32.is_eq(U32.add(Gr.U(i), 3), Gr.U(q))), Bool.and(Bool.not(U32.is_eq(U32.add(Gr.U(i), 2), Gr.U(q))), Bool.and(Bool.not(U32.is_eq(U32.add(Gr.U(i), 1), Gr.U(q))), Bool.and(Bool.not(U32.is_eq(Gr.U(i), Gr.U(q))), True{}))), away.at(q, i, 3n, 4n, top, lo, {==}, l, fq, ft, o), n2)

# LEMMA: such a word stays
def stays(+p: La.Two, +g: Ta.Gave, +t: U32, +i: Nat, +v: Bs(), +q: Nat, +top: Nat, +lo: Gc.Le(64n, i), +fq: Pc.Fits(q), +ft: Pc.Fits(top), +o: Out(q, top), +tp: St.There(La.Puts(p, t), v), +tg: St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v)), +l: Ta.Within(g, i, top)) ->
  {Me.Read(Last(p, g, t, i, v), 0, Gr.U(q)) == Me.Read(v, 0, Gr.U(q)) : Mu()}:
  Equal.trans(Mu(), Me.Read(Last(p, g, t, i, v), 0, Gr.U(q)), Me.Read(St.After(La.Puts(p, t), v), 0, Gr.U(q)), Me.Read(v, 0, Gr.U(q)), St.kept(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v), 0, Gr.U(q), tg, no.frame(g, q, i, top, lo, fq, ft, o, l)),
    St.kept(La.Puts(p, t), v, 0, Gr.U(q), tp, no.memory(p, t, Gr.U(q))))

# What the lane sees
# ------------------

# b: its bank, v: its slice, i: the first word of the values of the jump, t: the first word of its memory
def Here(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Bs(), +v: Bs(), +i: Nat, +t: U32) -> Data:
  Gc.And(Gc.And(V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), Gc.And(So.Sized(two, v), Sw.Small(two))), Gc.And(Gc.And(Le.Room(vs), En.Placed(l, two, b, vs)), Gc.And(Gc.And(Gc.Le(64n, i), Ta.Aim(vs, Gr.U(i), i, Lk(two))), Gc.And(S.Control.is(v, 0, 0), {Lv.Eval(Tw.First(), Gr.U(l), vs, bs) == Some{t} : Mu()}))))

# ws: the variables when the pass is over, us: the buffers after the save
def Ends(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +i: Nat, +t: U32, +ws: Vs(), +us: Bs()) -> Type:
  Sigma<&2, &1, La.Two, p => Sigma<&2, &1, Ta.Gave, g => Sigma<&2, &1, Vs(), xs => Gc.And(Gc.And(St.There(La.Puts(p, t), v), Gc.And(Ta.Within(g, i, Lk(two)), St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v)))),
    Gc.And(La.Sets(La.Late.vars(), vs, xs), Gc.And(So.Quiet(two, ws, Last(p, g, t, i, v), 0), S.View.of(us, l, two, So.Out(two, ws, Last(p, g, t, i, v)))))) & Ta.Goes(Ta.End.code(), xs, ws, g, Gr.U(i))>>>

def fits.links(+two: Nat, +f: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}) -> Pc.Fits(Lk(two)):
  Nu.fits.le(Nm.n32(), Lk(two), Ko.Size(two), K.le.right(128n, Lk(two)), Nu.fits.more(Nm.n30(), 2n, Ko.Size(two), f))

def quarter(+m: Mu(), +y: U32, +e: {m == Some{y} : Mu()}) -> {En.Quarter(m) == Some{O.Right(y, 2n)} : Mu()}:
  %Equal.sym(Mu(), m, Some{y}, e) : {En.Quarter(_) == Some{O.Right(y, 2n)} : Mu()}
  {==}

# the first word of the memory is there
def first(+l: Nat, +two: Nat, +vs: Vs(), +bs: Bs(), +hb: Tw.Is(vs, G.Base(), Gr.U(En.At(l, two))), h: Et.There(l, two, bs, 54n)) -> Hp.Ex(U32, t => {Lv.Eval(Tw.First(), Gr.U(l), vs, bs) == Some{t} : Mu()}):
  match h:
    case (+y, +e):
      (O.Right(y, 2n), quarter(Lv.Eval(Tw.X(G.Reg(54)), Gr.U(l), vs, bs), y, Lv.bind(U32, U32, Lv.Eval(Ma.Add(G.V(G.Base()), G.K(54)), Gr.U(l), vs, bs), a => Me.Read(bs, 0, a), Gr.U(Nat.add(En.At(l, two), 54n)), Some{y}, Pf.machine.at(Gr.U(l), En.At(l, two), 54n, vs, bs, hb),
        (%Equal.sym(U32, Gr.U(Nat.add(En.At(l, two), 54n)), U32.add(Gr.U(En.At(l, two)), 54), Gr.nat(En.At(l, two), 54n)) : {Me.Read(bs, 0, _) == Some{y} : Mu()}; e))))

def aim(+two: Nat, +vs: Vs(), +bs: Bs(), h: Lc.Slot(two, Me.St{vs, bs})) -> Hp.Ex(Nat, i => Gc.And(Gc.Le(64n, i), Ta.Aim(vs, Gr.U(i), i, Lk(two)))):
  match h:
    case (_, (+a, (+b, (+i, ((ha, hb), (e, (lo, (k, _)))))))):
      (i, (lo, (a, (b, ((ha, hb), (e, k))))))

def Both(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Bs(), +ws: Vs(), +us: Bs()) -> Type:
  Sigma<&2, &1, Bs(), v => Sigma<&2, &1, Nat, i => Sigma<&2, &1, U32, t => Here(l, two, b, vs, bs, v, i, t) & Ends(l, two, vs, v, i, t, ws, us)>>>

def placed.base(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), p: En.Placed(l, two, b, vs)) -> Gc.And(Tw.Is(vs, G.Base(), Gr.U(En.At(l, two))), Tw.Is(vs, G.Rel(), Gr.U(Lk(two)))):
  match p:
    case (a, (c, _)):
      (a, c)

def ends.saved(+l: Nat, +two: Nat, +vs: Vs(), +bs: Bs(), +v: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +g: Ta.Gave, +zs: Vs(), +sm: Sw.Small(two), +sz: So.Sized(two, v), +lo: Gc.Le(64n, i), +rw: Le.Room(ws), +fw: Tw.Is(ws, G.Fail(), 0), +pw: Gc.And(Tw.Is(ws, G.Base(), Gr.U(En.At(l, two))), Tw.Is(ws, G.Rel(), Gr.U(Lk(two)))), +s0: S.Control.is(v, 0, 0),
  +e: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Maybe<&2, Me.St>}, +tp: St.There(La.Puts(p, t), v), +wi: Ta.Within(g, i, Lk(two)), +se: La.Sets(La.Late.vars(), vs, zs), +vw: Sc.View(Last(p, g, t, i, v), cs, Ko.Start(l, two), Ko.Size(two)), f: Ta.Goes(Ta.End.code(), zs, ws, g, Gr.U(i))) -> Ends(l, two, vs, v, i, t, ws, us):
  (+f32, +f30) = sm
  (+hb, +hr) = pw
  +s1 = {Qu.sized.after(two, La.Puts(p, t), v, tp, sz) : So.Sized(two, St.After(La.Puts(p, t), v))}
  +tg = {Qu.values(g, two, St.After(La.Puts(p, t), v), i, s1, wi) : St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v))}
  +s2 = {Qu.sized.after(two, Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v), tg, s1) : So.Sized(two, Last(p, g, t, i, v))}
  +z0 = {Equal.trans(Mu(), Me.Read(Last(p, g, t, i, v), 0, 0), Me.Read(v, 0, 0), Some{0}, stays(p, g, t, i, v, 0n, Lk(two), lo, {==}, fits.links(two, f30), Inl{{==}}, tp, tg, wi), s0) : S.Control.is(Last(p, g, t, i, v), 0, 0)}
  +q = {((rw, s2), ((fw, hr), (z0, {==}))) : So.Quiet(two, ws, Last(p, g, t, i, v), 0)}
  (p, (g, (zs, (((tp, (wi, tg)), (se, (q, So.found(two, Gr.U(l), ws, Last(p, g, t, i, v), cs, Ko.Start(l, two), 0, Me.St{xs, us}, q, (f32, (hb, vw)), e)))), f))))

def ends.quiet(+l: Nat, +two: Nat, +vs: Vs(), +bs: Bs(), +v: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +i: Nat, +t: U32, +sm: Sw.Small(two), +sz: So.Sized(two, v), +lo: Gc.Le(64n, i), +rw: Le.Room(ws), +fw: Tw.Is(ws, G.Fail(), 0), +pw: Gc.And(Tw.Is(ws, G.Base(), Gr.U(En.At(l, two))), Tw.Is(ws, G.Rel(), Gr.U(Lk(two)))), +s0: S.Control.is(v, 0, 0),
  +e: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Maybe<&2, Me.St>}, q: Qu.Quiet(two, Ko.Start(l, two), t, i, vs, v, ws, cs)) -> Ends(l, two, vs, v, i, t, ws, us):
  match q:
    case (+p, (+g, (+zs, (((+tp, +wi), (+se, +vw)), f)))):
      ends.saved(l, two, vs, bs, v, ws, cs, xs, us, i, t, p, g, zs, sm, sz, lo, rw, fw, pw, s0, e, tp, wi, se, vw, f)

def ends.join(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +e: En.Ended(l, two, b, vs, bs, ws, cs), +rm: Le.Room(vs), +sm: Sw.Small(two), +hl: Gc.Le(1n+l, 64n), +pl: En.Placed(l, two, b, vs), +r: Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs), +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Maybe<&2, Me.St>},
  +fa: Tw.Is(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +lg: Et.Longs(two, bs), +hb: Tw.Is(vs, G.Base(), Gr.U(En.At(l, two))), a: Hp.Ex(Nat, i => Gc.And(Gc.Le(64n, i), Ta.Aim(vs, Gr.U(i), i, Lk(two)))), f: Hp.Ex(U32, t => {Lv.Eval(Tw.First(), Gr.U(l), vs, bs) == Some{t} : Mu()})) -> Both(l, two, b, vs, bs, ws, us):
  match a f:
    case Tuple{+i, Tuple{+lo, +ai}} Tuple{+t, +ht}:
      +v = {Qs.At(l, two, bs) : Bs()}
      +vw = {Qs.view(l, two, bs, hl, lg, sm) : S.View.of(bs, l, two, v)}
      +se = {Qs.sees(l, two, vs, bs, v, sm, hb, vw) : V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two))}
      +sz = {Ry.sized(two, l, bs, v, K.p2.snd(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), vw) : So.Sized(two, v)}
      +s0 = {Q0.seen(l, two, bs, v, Q0.before(l, two, vs, bs, rm, hb, so, Et.there(l, two, bs, 0n, hl, {==}, lg)), vw) : S.Control.is(v, 0, 0)}
      (v, (i, (t, (((se, (sz, sm)), ((rm, pl), ((lo, ai), (s0, ht)))), ends.quiet(l, two, vs, bs, v, ws, cs, xs, us, i, t, sm, sz, lo, Pe.room(Pe.End(), Gr.U(l), vs, bs, ws, cs, rm, r), En.var.after(l, two, b, vs, bs, ws, cs, G.Fail(), 0, e, {==}, fa), placed.base(l, two, b, ws, En.placed.after(l, two, b, vs, bs, ws, cs, e)), s0, rs,
        Qu.quiet(Gr.U(l), two, Ko.Start(l, two), t, i, vs, v, bs, ws, cs, rm, sz, se, ai, ht, r))))))

# the links below the top of the slice
def small.top(+two: Nat) -> Gc.Le(55n, Ko.Size(two)):
  K.le.trans(55n, 128n, Ko.Size(two), {==}, K.le.add(128n, Lk(two)))

# LEMMA
def ends(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +e: En.Ended(l, two, b, vs, bs, ws, cs), +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Maybe<&2, Me.St>}, +fa: Tw.Is(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +sl: Lc.Slot(two, Me.St{vs, bs}), +lu: Et.Longs(two, us)) -> Both(l, two, b, vs, bs, ws, us):
  (+rm, ((+hl, (_, (_, +sm))), (+pl, (_, +r)))) = e
  +hb = {K.p2.fst(Tw.Is(vs, G.Base(), Gr.U(En.At(l, two))), Tw.Is(vs, G.Rel(), Gr.U(Lk(two))), placed.base(l, two, b, vs, pl)) : Tw.Is(vs, G.Base(), Gr.U(En.At(l, two)))}
  +z1 = {Lv.after(Pe.End(), Lv.Fact.size{0, W.Size(bs, 0)}, Gr.U(l), vs, bs, ws, cs, {==}, r, {==}) : {W.Size(cs, 0) == W.Size(bs, 0) : Mu()}}
  +z2 = {Lv.after(G.Group.slice(L.Save.code()), Lv.Fact.size{0, W.Size(cs, 0)}, Gr.U(l), ws, cs, xs, us, {==}, rs, {==}) : {W.Size(us, 0) == W.Size(cs, 0) : Mu()}}
  +lg = {Et.longs.move(two, us, bs, Equal.sym(Mu(), W.Size(us, 0), W.Size(bs, 0), Equal.trans(Mu(), W.Size(us, 0), W.Size(cs, 0), W.Size(bs, 0), z2, z1)), lu) : Et.Longs(two, bs)}
  ends.join(l, two, b, vs, bs, ws, cs, xs, us, e, rm, sm, hl, pl, r, rs, fa, so, lg, hb, aim(two, vs, bs, sl), first(l, two, vs, bs, hb, Et.there(l, two, bs, 54n, hl, small.top(two), lg)))

# The words that the state has
# ----------------------------

# what it saved, w, and what it saw, v: the registers from the word 16 on, and the links but for the six of the save
def machine.of(+two: Nat, +ws: Vs(), +t: U32, +i: Nat, +p: La.Two, +g: Ta.Gave, +v: Bs(), +j: Nat, +lo: Gc.Le(16n, j), +hi: Gc.Le(1n+j, 64n), +sz: So.Sized(two, v), +li: Gc.Le(64n, i), +sl: So.Sized(two, Last(p, g, t, i, v)), +tp: St.There(La.Puts(p, t), v), +tg: St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v)), +l: Ta.Within(g, i, Lk(two)),
  +f30: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}) -> {Me.Read(So.Out(two, ws, Last(p, g, t, i, v)), 0, Gr.U(j)) == Me.Read(v, 0, Gr.U(j)) : Mu()}:
  +fj = {Nu.fits.le(Nm.n32(), j, 64n, K.le.trans(j, 1n+j, 64n, K.le.succ(j, j, K.le.refl(j)), hi), {==}) : Pc.Fits(j)}
  Equal.trans(Mu(), Me.Read(So.Out(two, ws, Last(p, g, t, i, v)), 0, Gr.U(j)), Me.Read(Last(p, g, t, i, v), 0, Gr.U(j)), Me.Read(v, 0, Gr.U(j)),
    Ic.low(two, ws, Last(p, g, t, i, v), j, sl, hi, Sv.low.not(T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc()), j, lo, fj)),
    stays(p, g, t, i, v, j, Lk(two), li, fj, fits.links(two, f30), Inl{hi}, tp, tg, l))

def slot.in(+two: Nat, +j: Nat, +hi: Gc.Le(1n+j, 128n)) -> Gc.Le(Nat.add(Lk(two), j), Ko.Size(two)):
  +k = Lk(two)
  Li.le([k, j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{128n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, (hi, Unit{}), {==})

def link.of(+two: Nat, +ws: Vs(), +t: U32, +i: Nat, +p: La.Two, +g: Ta.Gave, +v: Bs(), +j: Nat, +hi: Gc.Le(1n+j, 128n), +ot: Sv.Other(Gr.U(j)), +li: Gc.Le(64n, i), +sl: So.Sized(two, Last(p, g, t, i, v)), +tp: St.There(La.Puts(p, t), v), +tg: St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v)), +l: Ta.Within(g, i, Lk(two)),
  +f30: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}) -> {S.Link(So.Out(two, ws, Last(p, g, t, i, v)), two, Gr.U(j)) == S.Link(v, two, Gr.U(j)) : Mu()}:
  +fj = {Nu.fits.le(Nm.n32(), Nat.add(Lk(two), j), Ko.Size(two), slot.in(two, j, hi), Nu.fits.more(Nm.n30(), 2n, Ko.Size(two), f30)) : Pc.Fits(Nat.add(Lk(two), j))}
  %Gr.nat(Lk(two), j) : {Me.Read(So.Out(two, ws, Last(p, g, t, i, v)), 0, _) == Me.Read(v, 0, _) : Mu()}
  Equal.trans(Mu(), Me.Read(So.Out(two, ws, Last(p, g, t, i, v)), 0, Gr.U(Nat.add(Lk(two), j))), Me.Read(Last(p, g, t, i, v), 0, Gr.U(Nat.add(Lk(two), j))), Me.Read(v, 0, Gr.U(Nat.add(Lk(two), j))),
    Equal.sym(Mu(), Me.Read(Last(p, g, t, i, v), 0, Gr.U(Nat.add(Lk(two), j))), Me.Read(So.Out(two, ws, Last(p, g, t, i, v)), 0, Gr.U(Nat.add(Lk(two), j))), Ck.same(two, ws, Last(p, g, t, i, v), j, sl, hi, ot)),
    stays(p, g, t, i, v, Nat.add(Lk(two), j), Lk(two), li, fj, fits.links(two, f30), Inr{K.le.add(Lk(two), j)}, tp, tg, l))
