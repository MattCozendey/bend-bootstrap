import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/wait.bend as Wa
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_offer_real.bend as Of
import ./lanes_spares.bend as Np
import ./lanes_now.bend as N
import ./lanes_calm.bend as Cm
import ./lanes_sees.bend as Se
import ./lanes_used.bend as Us
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_placed.bend as Pd
import ./lanes_first.bend as Fi
import ./lanes_first_turn.bend as Ft
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_on.bend as On
import ./lanes_solo_state.bend as St
import ./lanes_unasked.bend as Qu
import ./lanes_rides.bend as Ri
import ./lanes_echo_touched.bend as Ect
import ./lanes_x2_zeros.bend as Zx
import ./lanes_x2_ask_on.bend as Xo
import ./lanes_x2_ask_step.bend as Xs
import ./lanes_x2_ask_answer.bend as Xa
import ./lanes_x2_ask_call.bend as Xc
import ./lanes_x2_ask_walk.bend as Xw
import ./lanes_x2_ask_near.bend as Ne
import ../../Model/impl.bend as Sv
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/one.bend as Oe
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So
import ./lanes_solo_host.bend as Sh
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L
import ./lanes_x2_pages.bend as Pg
import ./lanes_x2_word.bend as Wo
import ./lanes_x2_between.bend as Bt
import ./lanes_x2_talk.bend as Tk
import ./lanes_x2_ask.bend as Ak
import ./lanes_x2_ask_solo.bend as As
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F

# The module of many lanes begins before the first call
# ====================================================
#
# For Change.law of ./lanes_x2_ask.bend. The first lane is k steps before the first call of the turn, in the buffers m of the first module, and cs is as m but for the words of the host. Then the state of the many lanes is Boots, with the same k.
# A word of the host is none that the program reads, so what may come after cs may come after m.

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# The steps of the program
# ------------------------

def span.low(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +h: Ne.Near(two, w, v)) -> S.Words.both(18n, v, 0, 16n, w, 0, 16n):
  (Equal.sym(Mu(), Me.Read(w, 0, 33), Me.Read(v, 0, 33), Ne.near.at(two, w, v, 33n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 32), Me.Read(v, 0, 32), Ne.near.at(two, w, v, 32n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 31), Me.Read(v, 0, 31), Ne.near.at(two, w, v, 31n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 30), Me.Read(v, 0, 30), Ne.near.at(two, w, v, 30n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 29), Me.Read(v, 0, 29), Ne.near.at(two, w, v, 29n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 28), Me.Read(v, 0, 28), Ne.near.at(two, w, v, 28n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 27), Me.Read(v, 0, 27), Ne.near.at(two, w, v, 27n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 26), Me.Read(v, 0, 26), Ne.near.at(two, w, v, 26n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 25), Me.Read(v, 0, 25), Ne.near.at(two, w, v, 25n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 24), Me.Read(v, 0, 24), Ne.near.at(two, w, v, 24n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 23), Me.Read(v, 0, 23), Ne.near.at(two, w, v, 23n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 22), Me.Read(v, 0, 22), Ne.near.at(two, w, v, 22n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 21), Me.Read(v, 0, 21), Ne.near.at(two, w, v, 21n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 20), Me.Read(v, 0, 20), Ne.near.at(two, w, v, 20n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 19), Me.Read(v, 0, 19), Ne.near.at(two, w, v, 19n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 18), Me.Read(v, 0, 18), Ne.near.at(two, w, v, 18n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 17), Me.Read(v, 0, 17), Ne.near.at(two, w, v, 17n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 16), Me.Read(v, 0, 16), Ne.near.at(two, w, v, 16n, {==}, {==}, h)), Unit{}))))))))))))))))))

def span.mid(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +h: Ne.Near(two, w, v)) -> S.Words.both(3n, v, 0, 35n, w, 0, 35n):
  (Equal.sym(Mu(), Me.Read(w, 0, 37), Me.Read(v, 0, 37), Ne.near.at(two, w, v, 37n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 36), Me.Read(v, 0, 36), Ne.near.at(two, w, v, 36n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 35), Me.Read(v, 0, 35), Ne.near.at(two, w, v, 35n, {==}, {==}, h)), Unit{})))

def span.high(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +h: Ne.Near(two, w, v)) -> S.Words.both(7n, v, 0, 39n, w, 0, 39n):
  (Equal.sym(Mu(), Me.Read(w, 0, 45), Me.Read(v, 0, 45), Ne.near.at(two, w, v, 45n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 44), Me.Read(v, 0, 44), Ne.near.at(two, w, v, 44n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 43), Me.Read(v, 0, 43), Ne.near.at(two, w, v, 43n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 42), Me.Read(v, 0, 42), Ne.near.at(two, w, v, 42n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 41), Me.Read(v, 0, 41), Ne.near.at(two, w, v, 41n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 40), Me.Read(v, 0, 40), Ne.near.at(two, w, v, 40n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 39), Me.Read(v, 0, 39), Ne.near.at(two, w, v, 39n, {==}, {==}, h)), Unit{})))))))

def span.ask(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +h: Ne.Near(two, w, v)) -> S.Words.both(2n, v, 0, 3n, w, 0, 3n):
  (Equal.sym(Mu(), Me.Read(w, 0, 4), Me.Read(v, 0, 4), Ne.near.at(two, w, v, 4n, {==}, {==}, h)), (Equal.sym(Mu(), Me.Read(w, 0, 3), Me.Read(v, 0, 3), Ne.near.at(two, w, v, 3n, {==}, {==}, h)), Unit{}))

def word(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +lt: Ne.Yes(Nat.is_lt(p, Sl.Slice.size(two))), +o: Ne.No(Wa.Words.has(Wa.Asks(), Gr.U(p))), h: Ne.Near(two, w, v)) -> {Me.Read(v, 0, Gr.U(p)) == Me.Read(w, 0, Gr.U(p)) : Mu()}:
  Equal.sym(Mu(), Me.Read(w, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Ne.near.at(two, w, v, p, lt, o, h))

def near.size(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, h: Ne.Near(two, w, v)) -> B.Same.size(v, w, 0):
  (_, (e, (e2, _))) = h
  Equal.trans(Mu(), W.Size(w, 0), Some{Gr.U(Sl.Slice.size(two))}, W.Size(v, 0), e, Equal.sym(Mu(), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, e2))

def near.of(+keep: Bool, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +f: A.Fits(two), +h: Ne.Near(two, w, v), sh: Sc.Shared.same(w, v), n: So.Near(keep, two, w, u)) -> So.Near(keep, two, v, u):
  (c1, (c2, c3)) = sh
  ((e0, sz), (k, ((a1, (a2, (a3, a4))), ((p1, p2), ((l4, lm), (g1, (g2, e3))))))) = n
  +b1 = {Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), c1) : {Mm.Buffers.at(v, 1) == Mm.Buffers.at(w, 1) : MB()}}
  +es = {Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(v, 1), Mm.Buffers.at(w, 1), b1) : {W.Size(v, 1) == W.Size(w, 1) : Mu()}}
  +z = Sl.Slice.size(two)
  +o = Sl.Slice.links(two)
  +f2 = {A.size.fits(two, f) : S.Yes(Nm.fits(Nu.n32(), z))}
  +md = {Bh.mode.same(two, v, w, As.near.both(1n, two, w, v, Nat.add(o, 49n), {==}, (%Equal.sym(Nat, Nat.add(Nat.add(o, 49n), 1n), Nat.add(o, 50n), K.add.assoc(o, 49n, 1n)) : Gc.Le(_, z); A.link.in(50n, two, {==})), f2, h)) : {S.Link(v, two, G.At.mode()) == S.Link(w, two, G.At.mode()) : Mu()}}
  ((Equal.trans(Mu(), Me.Read(v, 0, 0), Me.Read(w, 0, 0), Me.Read(u, 0, 0), word(two, w, v, 0n, {==}, {==}, h), e0), B.size.back(v, w, u, 0, near.size(two, w, v, h), sz)),
    (Bh.low.back(keep, v, w, u, es, Inr{span.ask(two, w, v, h)}, k),
      ((Bh.both.trans(18n, v, w, u, 16n, span.low(two, w, v, h), a1), (Bh.both.trans(3n, v, w, u, 35n, span.mid(two, w, v, h), a2), (Bh.both.trans(7n, v, w, u, 39n, span.high(two, w, v, h), a3),
          Bh.both.trans(Nat.sub(o, 50n), v, w, u, 50n, As.near.both(Nat.sub(o, 50n), two, w, v, 50n, {==}, (%Equal.sym(Nat, Nat.add(50n, Nat.sub(o, 50n)), o, K.le.sub(50n, o, {==})) : Gc.Le(_, z); A.link.all(two)), f2, h), a4)))),
        ((Bh.count.back(Unit, Unit, v, w, u, word(two, w, v, 34n, {==}, {==}, h), es, t => t, p1), Bh.pages.back.of(v, w, u, 38, 2, word(two, w, v, 38n, {==}, {==}, h), p2)),
          ((Bh.both.trans(4n, v, w, u, Nat.add(o, 96n), As.near.both(4n, two, w, v, Nat.add(o, 96n), {==}, (%Equal.sym(Nat, Nat.add(Nat.add(o, 96n), 4n), Nat.add(o, 100n), K.add.assoc(o, 96n, 4n)) : Gc.Le(_, z); A.link.in(100n, two, {==})), f2, h), l4),
              Equal.trans(Mu(), S.Link(v, two, G.At.mode()), S.Link(w, two, G.At.mode()), S.Link(u, two, G.At.mode()), md, lm)),
            (Bh.memory.back(two, v, w, u, (word(two, w, v, 54n, {==}, {==}, h), md), b1, g1), (Bh.arrays.back(v, w, u, Equal.sym(MB(), Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), c2), g2), Equal.trans(MB(), Mm.Buffers.at(v, 3), Mm.Buffers.at(w, 3), Mm.Buffers.at(u, 3), Equal.sym(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), c3), e3))))))))

# LEMMA: what may come after w may come after v
def near(+keep: Bool, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +f: A.Fits(two), +h: Ne.Near(two, w, v), n: So.Near(keep, two, w, u)) -> So.Near(keep, two, v, u):
  near.of(keep, two, w, v, u, f, h, As.near.shared(two, w, v, h), n)

def way(k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +keep: Bool, +o: B.Says, +xs: X.Bs(), +z: S.Cpu, +w: Mm.Buffers, +v: Mm.Buffers, +f: A.Fits(N.Prog.two(g)), +h: Ne.Near(N.Prog.two(g), w, v), x: So.Way(k, d, g, fx, s, keep, o, xs, z, v)) -> So.Way(k, d, g, fx, s, keep, o, xs, z, w):
  match k x:
    case 0n no:
      no
    case 1n+p Tuple{t, c}:
      (t, +u => n => c(u)(near(keep, N.Prog.two(g), w, v, u, f, h, n)))

# The state
# ---------

def count(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +h: Ne.Near(two, w, v), sh: Sc.Shared.same(w, v), c: B.Count.zero(v)) -> B.Count.zero(w):
  match sh c:
    case _ Inl{z}:
      Inl{Equal.trans(Mu(), Me.Read(w, 0, 40), Me.Read(v, 0, 40), Some{0}, Ne.near.at(two, w, v, 40n, {==}, {==}, h), z)}
    case Tuple{+q1, Tuple{+q2, _}} Inr{Tuple{z, Tuple{m, a}}}:
      Inr{(Equal.trans(Mu(), Me.Read(w, 0, 54), Me.Read(v, 0, 54), Some{G.Start.bytes()}, Ne.near.at(two, w, v, 54n, {==}, {==}, h), z),
        (Equal.trans(Mu(), Me.Read(w, 1, 128), Me.Read(v, 1, 128), Some{0}, Equal.cong(MB(), Mu(), b => Maybe.bind(&2, Mm.Buffer, U32, b, c => Me.Read.of(c, 128)), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), q1), m), Bh.arrays.there(v, w, q2, a)))}

def memory(+w: Mm.Buffers, +v: Mm.Buffers, sh: Sc.Shared.same(w, v), m: B.Memory(v)) -> B.Memory(w):
  (q1, _) = sh
  Bh.memory.size(w, v, Equal.cong(MB(), Mu(), b => W.Size.of(b), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), q1), m)

def solo(+k: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: X.Bs(), +m: Mm.Buffers, +bs: Mm.Buffers, +size: Nat, +f: A.Fits(N.Prog.two(g)), +sz: Gc.Le(Sl.Slice.size(N.Prog.two(g)), size), +l: Wa.Like(Mm.Buffers.settle(bs), m, size, Wa.Asks()),
  +fi: Hp.Ex(U32, z => Fi.Fine(Mm.Buffers.settle(bs), N.Prog.two(g), z)), +bh: Fi.Behind(Mm.Buffers.settle(bs), N.Prog.two(g)), h: Sh.Body(k, o, d, g, fx, s, 0, 0, 1n, xs, m)) -> So.Solo(k, d, o, g, fx, s, 0, 1n, xs, bs):
  (+v, (+z, (+keep, (((+vv, (sv, c0)), (_, (c5, (me, co)))), wy)))) = h
  +two = N.Prog.two(g)
  +cs = Mm.Buffers.settle(bs)
  +w = Fi.Slice(cs, 0n, two)
  +vw = {Zx.view(cs, two, fi) : S.View.of(cs, 0n, two, w)}
  +n = {Ne.views(two, size, cs, m, w, v, sz, l, vw, vv) : Ne.Near(two, w, v)}
  +sh = {As.near.shared(two, w, v, n) : Sc.Shared.same(w, v)}
  (w, (z, (keep, (((vw, (As.saved(two, z, w, v, n, sv), Ne.near.says(two, w, v, 0n, 0, {==}, {==}, n, c0))), ((Zx.blank(w, two, Zx.zeros(cs, two, fi, bh)), Zx.rest(g, cs, fi, bh)), (Ne.near.says(two, w, v, 5n, 0, {==}, {==}, n, c5), (memory(w, v, sh, me), count(two, w, v, n, sh, co))))),
    way(k, d, g, fx, s, keep, o, xs, z, w, v, f, n, wy)))))

# The buffers in the whole run
# ----------------------------

def other(+b: U32, +cs: Mm.Buffers, +m: Mm.Buffers, e: Sc.Buffer.same(cs, m, b)) -> {W.Size(cs, b) == W.Size(m, b) : Mu()}:
  Equal.cong(MB(), Mu(), c => W.Size.of(c), Mm.Buffers.at(cs, b), Mm.Buffers.at(m, b), e)

def pages(+most: U32, +cs: Mm.Buffers, +m: Mm.Buffers, +size: Nat, l: Wa.Like(cs, m, size, Wa.Asks()), p: Pg.Fine(m, most)) -> Pg.Fine(cs, most):
  (_, (e, (e2, (c1, (c2, _))))) = l
  Pg.at(m, cs, most, Equal.trans(Mu(), W.Size(cs, 0), Some{Gr.U(size)}, W.Size(m, 0), e, Equal.sym(Mu(), W.Size(m, 0), Some{Gr.U(size)}, e2)), other(1, cs, m, c1), other(2, cs, m, c2), p)

def coded(+z: X.Fixed, +cs: Mm.Buffers, +m: Mm.Buffers, +size: Nat, l: Wa.Like(cs, m, size, Wa.Asks()), c: X.Coded(z, m)) -> X.Coded(z, cs):
  (_, (_, (_, (_, (_, c3))))) = l
  Equal.trans(MB(), Mm.Buffers.at(cs, 3), Mm.Buffers.at(m, 3), Mm.Buffers.at(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), 3), c3, c)

def four(+z: X.Fixed, +cs: Mm.Buffers, +c: X.Coded(z, cs), f: X.Fixed.fine(z)) -> {Me.Read(cs, 3, 4) == Some{Gr.U(X.Fixed.two(z))} : Mu()}:
  match f:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +lk}}}}}}}, _}:
      Bt.four.to(z, cs, c, Wo.linked(X.Run.q(X.Fixed.run(z)), X.Fixed.g(z), X.Made.code(X.Fixed.m(z)), lk))

def long(+z: X.Fixed, +cs: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +rm: S.Yes(Nm.fits(Nu.n30(), size)), +e: {W.Size(cs, 0) == Some{Gr.U(size)} : Mu()}, +e2: {W.Size(m, 0) == Some{Gr.U(size)} : Mu()}, h: So.Sliced(X.Fixed.two(z), m)) ->
  Hp.Ex(U32, n => Gc.And({W.Size(cs, 0) == Some{n} : Mu()}, Gc.And({Nm.fits(Nu.n30(), U32.to_nat(n)) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(N.Lanes.most(), Sl.Slice.size(X.Fixed.two(z))), N.Lanes.most()), U32.to_nat(n))))):
  (+n, (en, le)) = h
  +q = {K.some.inj(U32, Gr.U(size), n, (%e2 : {_ == Some{n} : Mu()}; en)) : {Gr.U(size) == n : U32}}
  (Gr.U(size), (e, ((%Equal.sym(Nat, U32.to_nat(Gr.U(size)), size, Ect.number(size, Nm.fits.more(Nu.n30(), 2n, size, rm))) : {Nm.fits(Nu.n30(), _) == True{} : Bool}; rm), (%Equal.sym(U32, Gr.U(size), n, q) : Gc.Le(Nat.add(Nat.mul(N.Lanes.most(), Sl.Slice.size(X.Fixed.two(z))), N.Lanes.most()), U32.to_nat(_)); le))))

def kept.of(+z: X.Fixed, +cs: Mm.Buffers, +sz: Hp.Ex(U32, n => Gc.And({W.Size(cs, 0) == Some{n} : Mu()}, Gc.And({Nm.fits(Nu.n30(), U32.to_nat(n)) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(N.Lanes.most(), Sl.Slice.size(X.Fixed.two(z))), N.Lanes.most()), U32.to_nat(n))))), +fo: {Me.Read(cs, 3, 4) == Some{Gr.U(X.Fixed.two(z))} : Mu()}, +c: X.Coded(z, cs), +ct: S.Control.is(cs, 1, 1), p: Pg.Fine(cs, X.Fixed.most(z))) -> L.Kept(z, cs):
  (_, (+p1, +p2)) = p
  +m = X.Fixed.most(z)
  ((sz, (fo, ((Bt.whole.of(1, m, cs, p1), Bt.whole.of(2, m, cs, p2)), (Bt.most.of(m, cs, p1, p2), c)))), ct)

# LEMMA: control has a slice for each lane, so all is there that the whole run asks for
def kept(+z: X.Fixed, +cs: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +rm: S.Yes(Nm.fits(Nu.n30(), size)), +l: Wa.Like(cs, m, size, Wa.Asks()), +fi: X.Fixed.fine(z), +c: X.Coded(z, m), +p: Pg.Fine(m, X.Fixed.most(z)), +ct: S.Control.is(cs, 1, 1), h: So.Sliced(X.Fixed.two(z), m)) -> L.Kept(z, cs):
  (_, (+e, (+e2, _))) = l
  +c2 = {coded(z, cs, m, size, l, c) : X.Coded(z, cs)}
  kept.of(z, cs, long(z, cs, m, size, rm, e, e2, h), four(z, cs, c2, fi), c2, ct, pages(X.Fixed.most(z), cs, m, size, l, p))

# The place of the session
# ------------------------

# k steps are no more than the dispatches that the whole rest takes in the first module
def counts(left: Maybe<&2, Nat>, c: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +o: B.Says, +p: Nat, +k: Nat, u: X.Under(c, p, k), h: X.Counts(left, X.Place.first{o, c}, z, s, xs)) -> X.Counts(left, X.Place.boots{o, k}, z, s, xs):
  match left c u h:
    case None{} _ _ _:
      Unit{}
    case Some{+n} None{} _ Tuple{+a, Tuple{+r, Tuple{+e, _}}}:
      K.none.some(Nat, X.Counts(Some{n}, X.Place.boots{o, k}, z, s, xs), a, e)
    case Some{+n} Some{+b} +u1 Tuple{+a, Tuple{+r, Tuple{+e, Tuple{+le, +rs}}}}:
      +q = {K.some.inj(Nat, b, a, e) : {b == a : Nat}}
      +ka = {K.le.trans(k, Nat.add(p, k), a, (%K.add.comm(k, p) : Gc.Le(k, _); K.le.add(k, p)), (%q : Gc.Le(Nat.add(p, k), _); u1)) : Gc.Le(k, a)}
      Tuple{r, Tuple{K.le.trans(Nat.add(k, r), Nat.add(a, r), n, (%K.add.comm(r, k) : Gc.Le(_, Nat.add(a, r)); %K.add.comm(r, a) : Gc.Le(Nat.add(r, k), _); K.le.mono(r, k, a, ka)), le), rs}}

# what Change.law gives
def To(+z: X.Fixed, +left: Maybe<&2, Nat>, +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers) -> Type:
  Sigma<X.Pos, v => Gc.And({X.Pos.left(v) == left : Maybe<&2, Nat>}, Gc.And({X.Pos.xs(v) == xs : X.Bs()}, Gc.And({X.Pos.qs(v) == qs : X.Bs()}, L.Kept(z, Mm.Buffers.settle(bs))))) & X.Held(True{}, z, v, bs)>

def goes(+z: X.Fixed, +c: Maybe<&2, Nat>, +p: Nat, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +left: Maybe<&2, Nat>, +bs: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +u: X.Under(c, p, k), +f: A.Fits(X.Fixed.two(z)), +rm: S.Yes(Nm.fits(Nu.n30(), size)), +le: Gc.Le(Nat.mul(64n, Sl.Slice.size(X.Fixed.two(z))), size), +bm: Fi.Behind(m, X.Fixed.two(z)), +sl: So.Sliced(X.Fixed.two(z), m),
  +fi: X.Fixed.fine(z), +sa: Ak.Says.at(z, c, o, s, xs, qs, left), +cd: X.Coded(z, m), +pf: Pg.Fine(m, X.Fixed.most(z)), +ct: S.Control.is(Mm.Buffers.settle(bs), 1, 1), +l: Wa.Like(Mm.Buffers.settle(bs), m, size, Wa.Asks()), h: Sh.Body(k, o, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, 0, 0, 1n, xs, m)) -> To(z, left, xs, qs, bs):
  ((+t, (+n, (+us, (+asked, (+kk, (+j, +wh)))))), +cn) = sa
  +two = X.Fixed.two(z)
  +cs = Mm.Buffers.settle(bs)
  +fs = {Nm.fits.more(Nu.n30(), 2n, size, rm) : Ne.Yes(Nm.fits(Nu.n32(), size))}
  +kp = {kept(z, cs, m, size, rm, l, fi, cd, pf, ct, sl) : L.Kept(z, cs)}
  +sz = {K.le.trans(Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), size, K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))), le) : Gc.Le(Sl.Slice.size(two), size)}
  (Tk.Place(z, t, n, us, asked, kk, j, s, xs, qs, False{}, 0, 1n, o, k, left), (({==}, ({==}, ({==}, kp))),
    Tk.held(z, t, n, us, asked, kk, j, s, xs, qs, False{}, 0, 1n, o, k, left, bs, wh, fi, ({==}, ({==}, {==})), counts(left, c, z, s, xs, o, p, k, u, cn),
      So.switch(k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, 0, 1n, xs, bs, solo(k, X.Fixed.driver(z), o, X.Fixed.g(z), X.Fixed.x(z), s, xs, m, bs, size, f, sz, l, As.fine(two, size, cs, m, le, fs, f, l), As.behind(two, size, cs, m, le, fs, l, bm), h)), kp)))

def sizes(+two: Nat, +m: Mm.Buffers, +size: Nat, +rm: S.Yes(Nm.fits(Nu.n30(), size)), +e: {W.Size(m, 0) == Some{Gr.U(size)} : Mu()}, h: Hp.Ex(U32, n => Fi.Fine(m, two, n))) -> Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), size):
  (+n, (en, (le, _))) = h
  +q = {K.some.inj(U32, n, Gr.U(size), (%en : {_ == Some{Gr.U(size)} : Mu()}; e)) : {n == Gr.U(size) : U32}}
  %Ect.number(size, Nm.fits.more(Nu.n30(), 2n, size, rm)) : Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), _)
  %q : Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), U32.to_nat(_))
  le

# LEMMA: Change.law of ./lanes_x2_ask.bend before the first call
def before(+z: X.Fixed, +c: Maybe<&2, Nat>, +p: Nat, +k: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +left: Maybe<&2, Nat>, +bs: Mm.Buffers, +m: Mm.Buffers, +fi: X.Fixed.fine(z), +sa: Ak.Says.at(z, c, o, s, xs, qs, left), +cd: X.Coded(z, m), +pf: Pg.Fine(m, X.Fixed.most(z)),
  al: Ak.Alike(Mm.Buffers.settle(bs), m), +u: X.Under(c, p, k), sl: X.Slices(X.Fixed.two(z), m), h: Sh.Body(k, o, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, 0, 0, 1n, xs, m)) -> To(z, left, xs, qs, bs):
  (_, (+ct, (+size, (((+rm, _), _), +l)))) = al
  (_, (_, (+e2, _))) = l
  ((+fm, +sd), +bm) = sl
  goes(z, c, p, k, o, s, xs, qs, left, bs, m, size, u, Wo.fits(z, fi), rm, sizes(X.Fixed.two(z), m, size, rm, e2, fm), bm, sd, fi, sa, cd, pf, ct, l, h)
