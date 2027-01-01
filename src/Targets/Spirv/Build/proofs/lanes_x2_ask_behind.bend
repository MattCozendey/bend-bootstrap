# X2: the host answers a program that is behind a call
# ====================================================
#
# LEMMA behind: the third case of Steps.law of lanes_x2_ask.bend. The program asked for nothing or for pages, and it goes on behind the same call.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_boots_kept.bend as Bk
import ./lanes_first_turn.bend as Ft
import ./lanes_first_rest.bend as Fr
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_on.bend as Son
import ./lanes_solo_goes.bend as Go
import ./lanes_x2.bend as X
import ./lanes_x2_pages.bend as Pg
import ./lanes_x2_word.bend as Wo
import ./lanes_x2_two.bend as Tw
import ./lanes_x2_ask.bend as Ask
import ./lanes_x2_ask_does.bend as Do
import ./lanes_x2_ask_stays.bend as St

def MU() -> Data:
  Maybe<&2, U32>

def MT() -> Data:
  Maybe<&2, X.Told>

# The next dispatch has the far words of this one
# -----------------------------------------------

# the host answers q at m with m1
def Serves(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Yes(U32.is_lt(most, 65536)), Pg.Fine(m, most)), Gc.And(St.Beside(q, Sv.Spirv.control(m, 3)), Hp.Ex(X.Bs(), xs => Hp.Ex(X.Bs(), qs => Hp.Ex(X.Bs(), xs1 => Hp.Ex(X.Bs(), qs1 => {X.Served(q, m, xs, qs, most) == Some{X.Told{m1, xs1, qs1}} : MT()}))))))

def one(+m: Mm.Buffers, +most: U32, f: Pg.Fine(m, most)) -> Pg.First(m):
  (x, _) = f
  x

def first(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, h: Serves(q, m, most, m1)) -> Pg.First(m1):
  ((+hm, +f), (_, (+xs, (+qs, (+xs1, (+qs1, e)))))) = h
  one(m1, most, (%e : Pg.Told(_, most); Pg.answer(q, m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), xs, qs, most, hm, f)))

def stay(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +j: U32, +f: St.Far(j), h: Serves(q, m, most, m1)) -> St.Stay(m, j, m1):
  ((+hm, +fi), (o, (+xs, (+qs, (+xs1, (+qs1, e)))))) = h
  St.served(q, m, xs, qs, most, m1, xs1, qs1, hm, j, f, o, one(m, most, fi), e)

# LEMMA
def ready(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +n: Nat, +j: U32, +f: St.Far(j), +h: Serves(q, m, most, m1)) -> St.Stay(m, j, Md.Ready(m1, n)):
  +w = Sv.Spirv.with_control(m1, 0, 0)
  +fi = {first(q, m, most, m1, h) : Pg.First(m1)}
  +a = {St.word(m1, 0, 0, j, f, {==}, fi) : St.Stay(m1, j, w)}
  St.then(m, j, m1, Md.Ready(m1, n), stay(q, m, most, m1, j, f, h), St.then(m1, j, w, Md.Ready(m1, n), a, St.word(w, 2, U32.from_nat(n), j, f, {==}, Pg.first.at(m1, w, K.p2.fst({W.Size(w, 0) == W.Size(m1, 0) : MU()}, {Me.Read(w, 0, j) == Me.Read(m1, 0, j) : MU()}, a), fi))))

def read(+m: Mm.Buffers, +j: U32, +u: Mm.Buffers, h: St.Stay(m, j, u)) -> {Me.Read(u, 0, j) == Me.Read(m, 0, j) : MU()}:
  (_, r) = h
  r

def size(+m: Mm.Buffers, +j: U32, +u: Mm.Buffers, h: St.Stay(m, j, u)) -> {W.Size(u, 0) == W.Size(m, 0) : MU()}:
  (s, _) = h
  s

def words(k: Nat, +q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +n: Nat, +i: Nat, +hi: Gc.Le(5n, i), +fi: S.Yes(Nm.fits(Nu.n32(), Nat.add(i, k))), +h: Serves(q, m, most, m1)) -> S.Words.both(k, m, 0, i, Md.Ready(m1, n), 0, i):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      +j = Nat.add(i, p)
      +fp : S.Yes(Nm.fits(Nu.n32(), j)) = Nm.fits.le(Nu.n32(), j, Nat.add(i, 1n+p), Ft.less(i, p, Nat.add(i, 1n+p), K.le.refl(Nat.add(i, 1n+p))), fi)
      (Equal.sym(MU(), Me.Read(Md.Ready(m1, n), 0, Gr.U(j)), Me.Read(m, 0, Gr.U(j)), read(m, Gr.U(j), Md.Ready(m1, n), ready(q, m, most, m1, n, Gr.U(j), A.num.far(j, fp, K.le.trans(5n, i, j, hi, K.le.add(i, p))), h))), words(p, q, m, most, m1, n, i, hi, fp, h))

# LEMMA
def tail(+two: Nat, +f: A.Fits(two), +q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +n: Nat, +h: Serves(q, m, most, m1)) -> Fr.Tail(two, m, Md.Ready(m1, n)):
  +o = Sl.Slice.links(two)
  +a = Nat.mul(N.Lanes.most(), Sl.Slice.size(two))
  words(Nat.sub(a, o), q, m, most, m1, n, o, {==}, (%Equal.sym(Nat, Nat.add(o, Nat.sub(a, o)), a, K.le.sub(o, a, K.le.trans(o, Sl.Slice.size(two), a, A.link.all(two), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two)))))) : S.Yes(Nm.fits(Nu.n32(), _)); Nm.fits.more(Nu.n30(), 2n, a, f)), h)

def wide(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +n: Nat, +h: Serves(q, m, most, m1)) -> Ca.Wide(m, Md.Ready(m1, n)):
  (read(m, 52, Md.Ready(m1, n), ready(q, m, most, m1, n, 52, {==}, h)), read(m, 5, Md.Ready(m1, n), ready(q, m, most, m1, n, 5, {==}, h)))

def sizes(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +n: Nat, +h: Serves(q, m, most, m1)) -> {W.Size(Md.Ready(m1, n), 0) == W.Size(m, 0) : MU()}:
  size(m, 5, Md.Ready(m1, n), ready(q, m, most, m1, n, 5, {==}, h))

# What the program asked for
# --------------------------

# behind a call it asks for nothing, or for pages that are not those of control
def Plain(q: X.Asking, +a: U32) -> Data:
  match q:
    case X.Asking.none{}:
      Unit
    case X.Asking.pages{_}:
      {U32.is_eq(0, a) == False{} : Bool}
    case X.Asking.input{}:
      Empty
    case X.Asking.said{}:
      Empty

def one.of(+a: U32, h: Gc.Alt({a == 1 : U32}, {a == 2 : U32})) -> {U32.is_eq(0, a) == False{} : Bool}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, a, 1, e) : {U32.is_eq(0, _) == False{} : Bool}
      {==}
    case Inr{e}:
      %Equal.sym(U32, a, 2, e) : {U32.is_eq(0, _) == False{} : Bool}
      {==}

def apart(-G: Type, +a: U32, +b: U32, e: {a == b : U32}, n: {U32.is_eq(a, b) == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, U32.is_eq(a, b), True{}, Equal.sym(Bool, U32.is_eq(a, b), False{}, n), (%e : {U32.is_eq(a, _) == True{} : Bool}; Q.eq.same(a))))

def plain.of(q: X.Asking, +m: Mm.Buffers, +w: Mm.Buffers, +b: U32, +c3: {Sv.Spirv.control(m, 3) == b : U32}, st: Ca.Status(X.Asking.status(q)), g: Gc.Alt({U32.is_eq(X.Asking.status(q), 4) == False{} : Bool}, Gc.Alt({b == 1 : U32}, {b == 2 : U32}))) -> Plain(q, Sv.Spirv.control(m, 3)):
  match q st g:
    case X.Asking.none{} _ _:
      Unit{}
    case X.Asking.pages{_} _ Inl{no}:
      K.ft({U32.is_eq(0, Sv.Spirv.control(m, 3)) == False{} : Bool}, no)
    case X.Asking.pages{_} _ Inr{x}:
      %Equal.sym(U32, Sv.Spirv.control(m, 3), b, c3) : {U32.is_eq(0, _) == False{} : Bool}
      one.of(b, x)
    case X.Asking.input{} Inl{e} _:
      apart(Empty, 1, 0, e, {==})
    case X.Asking.input{} Inr{Inl{e}} _:
      apart(Empty, 1, 4, e, {==})
    case X.Asking.input{} Inr{Inr{Inl{e}}} _:
      apart(Empty, 1, 5, e, {==})
    case X.Asking.input{} Inr{Inr{Inr{e}}} _:
      apart(Empty, 1, 6, e, {==})
    case X.Asking.said{} Inl{e} _:
      apart(Empty, 3, 0, e, {==})
    case X.Asking.said{} Inr{Inl{e}} _:
      apart(Empty, 3, 4, e, {==})
    case X.Asking.said{} Inr{Inr{Inl{e}}} _:
      apart(Empty, 3, 5, e, {==})
    case X.Asking.said{} Inr{Inr{Inr{e}}} _:
      apart(Empty, 3, 6, e, {==})

# the registers that the program left say what it asked for
def plain.pages(+q: X.Asking, +m: Mm.Buffers, +z: S.Cpu, +w: Mm.Buffers, +two: Nat, +f: A.Fits(two), +g5: Fs.Wrote5(z, w), +vw: S.View.of(m, 0n, two, Fs.Saves(z, w)), st: Ca.Status(X.Asking.status(q)), g: Ca.Grows(X.Asking.status(q), w)) -> Plain(q, Sv.Spirv.control(m, 3)):
  match g:
    case Inl{no}:
      plain.of(q, m, w, Sv.Spirv.control(m, 3), {==}, st, Inl{no})
    case Inr{Tuple{_, Tuple{+b, Tuple{c3, x}}}}:
      plain.of(q, m, w, b, Go.asked(z, w, m, two, f, g5, vw, b, c3), st, Inr{x})

def plain.both(+q: X.Asking, +m: Mm.Buffers, +z: S.Cpu, +w: Mm.Buffers, +two: Nat, +f: A.Fits(two), +g5: Fs.Wrote5(z, w), +vw: S.View.of(m, 0n, two, Fs.Saves(z, w)), pg: Ca.Pages(X.Asking.status(q), w)) -> Plain(q, Sv.Spirv.control(m, 3)):
  (st, g) = pg
  plain.pages(q, m, z, w, two, f, g5, vw, st, g)

# LEMMA
def plain(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Mm.Buffers, +q: X.Asking, +f: A.Fits(N.Prog.two(g)), +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, h: Son.Halts(g, fx, s, m, m)) -> Plain(q, Sv.Spirv.control(m, 3)):
  (+z, (+w, (_, (+g5, (+vw, (_, (+q0, (+st, pg)))))))) = h
  +c = {Bh.control(m, 0, q0, A.view.read(Fs.Saves(z, w), m, N.Prog.two(g), 0, q0, f, vw, Fs.moved(z, w, 0, q0, Fs.near(z, w, 0, {==}, {==}, {==}, {==}, {==}, g5), st))) : {Sv.Spirv.control(m, 0) == q0 : U32}}
  +e = {Equal.trans(U32, q0, Sv.Spirv.control(m, 0), X.Asking.status(q), Equal.sym(U32, Sv.Spirv.control(m, 0), q0, c), cq) : {q0 == X.Asking.status(q) : U32}}
  plain.both(q, m, z, w, N.Prog.two(g), f, g5, vw, (%e : Ca.Pages(_, w); pg))

def beside(q: X.Asking, +a: U32, p: Plain(q, a)) -> St.Beside(q, a):
  match q p:
    case X.Asking.none{} _:
      Unit{}
    case X.Asking.pages{_} x:
      x
    case X.Asking.input{} no:
      Empty.absurd(Unit, no)
    case X.Asking.said{} no:
      Empty.absurd(Unit, no)

def asks(q: X.Asking, +a: U32, p: Plain(q, a)) -> Go.Asks(U32.to_nat(X.Asking.status(q))):
  match q p:
    case X.Asking.none{} _:
      Inl{{==}}
    case X.Asking.pages{_} _:
      Inr{{==}}
    case X.Asking.input{} no:
      Empty.absurd(Go.Asks(1n), no)
    case X.Asking.said{} no:
      Empty.absurd(Go.Asks(3n), no)

def after(q: X.Asking, +o: Br.Says, +m: Mm.Buffers, +xs: X.Bs(), +a: U32, p: Plain(q, a)) -> {Ask.After(q, o, m, xs) == o : Br.Says}:
  match q p:
    case X.Asking.none{} _:
      {==}
    case X.Asking.pages{_} _:
      {==}
    case X.Asking.input{} no:
      Empty.absurd({Ask.After(X.Asking.input{}, o, m, xs) == o : Br.Says}, no)
    case X.Asking.said{} no:
      Empty.absurd({Ask.After(X.Asking.said{}, o, m, xs) == o : Br.Says}, no)

def fits(+z: X.Fixed, q: X.Asking, +o: Br.Says, +s: Fl.Step, +m: Mm.Buffers, +a: U32, p: Plain(q, a)) -> Ask.Fits(z, q, o, s, m):
  match q p:
    case X.Asking.none{} _:
      Unit{}
    case X.Asking.pages{_} _:
      Unit{}
    case X.Asking.input{} no:
      Empty.absurd(Ask.Fits(z, X.Asking.input{}, o, s, m), no)
    case X.Asking.said{} no:
      Empty.absurd(Ask.Fits(z, X.Asking.said{}, o, s, m), no)

# The program goes on behind the call
# -----------------------------------

def whole(+m: Mm.Buffers, +b: U32, +most: U32, h: Bk.Pages(m, b, most)) -> M.Whole(m, b):
  (+n, (s, (p, _))) = h
  (n, (s, p))

def waits(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +t: U32, +m: Mm.Buffers, +us: Mm.Buffers, h: Go.Goes(g, fx, s, t, m, us)) -> Son.Waits(g, fx, s, us):
  (w, _) = h
  w

def goes(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: Br.Says, +m: Mm.Buffers, +q: X.Asking, +xs: X.Bs(), +qs: X.Bs(), +most: U32, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +n: Nat, +f: A.Fits(N.Prog.two(g)), +hm: S.Yes(U32.is_lt(most, 65536)), fi: Pg.Fine(m, most), +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, +e: {X.Served(q, m, xs, qs, most) == Some{X.Told{m1, xs1, qs1}} : MT()}, +p: Plain(q, Sv.Spirv.control(m, 3)), h: Son.Halts(g, fx, s, m, m)) -> Son.Waits(g, fx, s, Md.Ready(m1, n)):
  (_, (p1, p2)) = fi
  waits(g, fx, s, U32.from_nat(n), m, Md.Ready(m1, n), (%Do.does(q, o, m, xs, qs, most, X.Told{m1, xs1, qs1}, hm, e) : Go.Answer(_, g, fx, s, U32.from_nat(n), m);
    %cq : Go.Answer(Bh.Host.does(U32.to_nat(_), m, o, xs, Do.Grant(q), most), g, fx, s, U32.from_nat(n), m);
    Go.halts(g, fx, s, m, m, o, xs, Do.Grant(q), most, U32.from_nat(n), f, hm, whole(m, 1, most, p1), whole(m, 2, most, p2), h, (%Equal.sym(U32, Sv.Spirv.control(m, 0), X.Asking.status(q), cq) : Go.Asks(U32.to_nat(_)); asks(q, Sv.Spirv.control(m, 3), p)))))

def small(+z: X.Fixed, h: X.Fixed.fine(z)) -> S.Yes(U32.is_lt(X.Fixed.most(z), 65536)):
  (_, (l, _)) = h
  l

def serves(+q: X.Asking, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +most: U32, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), hm: S.Yes(U32.is_lt(most, 65536)), fi: Pg.Fine(m, most), p: Plain(q, Sv.Spirv.control(m, 3)), e: {X.Served(q, m, xs, qs, most) == Some{X.Told{m1, xs1, qs1}} : MT()}) -> Serves(q, m, most, m1):
  ((hm, fi), (beside(q, Sv.Spirv.control(m, 3), p), (xs, (qs, (xs1, (qs1, e))))))

# LEMMA
def behind(+z: X.Fixed, +b: Bool, +s: Fl.Step, +o: Br.Says, +m: Mm.Buffers, +q: X.Asking, +xs: X.Bs(), +qs: X.Bs(), +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +n: Nat, +fz: X.Fixed.fine(z), +fi: Pg.Fine(m, X.Fixed.most(z)), +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, +e: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : MT()}, h: X.Behind(False{}, b, X.Fixed.g(z), X.Fixed.x(z), s, m)) ->
  X.Behind(True{}, b, X.Fixed.g(z), X.Fixed.x(z), s, Md.Ready(m1, n)):
  (+a, un) = h
  +g = X.Fixed.g(z)
  +most = X.Fixed.most(z)
  +f = {Wo.fits(z, fz) : A.Fits(N.Prog.two(g))}
  +hm = {small(z, fz) : S.Yes(U32.is_lt(most, 65536))}
  +p = {plain(g, X.Fixed.x(z), s, m, q, f, cq, a) : Plain(q, Sv.Spirv.control(m, 3))}
  +sv = {serves(q, m, xs, qs, most, m1, xs1, qs1, hm, fi, p, e) : Serves(q, m, most, m1)}
  (goes(g, X.Fixed.x(z), s, o, m, q, xs, qs, most, m1, xs1, qs1, n, f, hm, fi, cq, e, p, a),
    Tw.unused(b, g, m, Md.Ready(m1, n), sizes(q, m, most, m1, n, sv), tail(N.Prog.two(g), f, q, m, most, m1, n, sv), wide(q, m, most, m1, n, sv), un))

# what it asked for, from the state
def asked(+z: X.Fixed, +b: Bool, +s: Fl.Step, +m: Mm.Buffers, +q: X.Asking, +fz: X.Fixed.fine(z), +cq: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, h: X.Behind(False{}, b, X.Fixed.g(z), X.Fixed.x(z), s, m)) -> Plain(q, Sv.Spirv.control(m, 3)):
  (a, _) = h
  plain(X.Fixed.g(z), X.Fixed.x(z), s, m, q, Wo.fits(z, fz), cq, a)
