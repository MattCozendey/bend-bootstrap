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
import ./lanes_x2_ask_before.bend as Be
import ./lanes_x2_ask_heard.bend as He
import ./lanes_x2_code.bend as Co
import ./lanes_main.bend as M
import ./lanes_call_lands.bend as Cl
import ./lanes_most_turns.bend as Tn
import ./lanes_most_calls.bend as Mc
import ./lanes_boots_kept.bend as Bk

# The module of many lanes comes next
# ==================================
#
# Change.law of ./lanes_x2_ask.bend, from one premise. Before the first call the state is Boots (./lanes_x2_ask_before.bend). Behind a call the first lane goes on at the call where it was, and all lanes are at Work (./lanes_x2_ask_solo.bend, ./lanes_x2_ask_heard.bend).
#
# Waits.pages.law, OPEN: behind a call the first module has in the word 34 of control no more pages than the memory has. Waits of ./lanes_solo_on.bend does not say it (handover/gaps/X2.txt), and N.Counted of ./lanes_now.bend still asks for the same number, which is false here
# (./lanes_x2_ask_stale.bend): the law is meant with the text of number 3 in handover/worker/round.txt.

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Waits.pages.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+m: Mm.Buffers -> X.Fixed.fine(z) -> X.Coded(z, m) -> Pg.Fine(m, X.Fixed.most(z)) -> On.Waits(X.Fixed.g(z), X.Fixed.x(z), s, m) -> N.Counted(m)

# The buffers
# -----------

def word(+size: Nat, +cs: Mm.Buffers, +m: Mm.Buffers, +p: Nat, +x: U32, +lt: Ne.Yes(Nat.is_lt(p, size)), +o: Ne.No(Wa.Words.has(Wa.Asks(), Gr.U(p))), l: Wa.Like(cs, m, size, Wa.Asks()), h: S.Control.is(m, Gr.U(p), x)) -> S.Control.is(cs, Gr.U(p), x):
  (ws, _) = l
  Equal.trans(Mu(), Me.Read(cs, 0, Gr.U(p)), Me.Read(m, 0, Gr.U(p)), Some{x}, Wa.words.at(size, cs, m, Wa.Asks(), p, lt, o, ws), h)

def counted(+size: Nat, +cs: Mm.Buffers, +m: Mm.Buffers, +lt: Ne.Yes(Nat.is_lt(34n, size)), +l: Wa.Like(cs, m, size, Wa.Asks()), h: N.Counted(m)) -> N.Counted(cs):
  (_, (_, (_, (+c1, _)))) = l
  (+p, (+n, (+hp, (+hn, le)))) = h
  (p, (n, (word(size, cs, m, 34n, p, lt, {==}, l, hp), (Equal.trans(Mu(), W.Size(cs, 1), W.Size(m, 1), Some{n}, Be.other(1, cs, m, c1), hn), le))))

def there(+two: Nat, +cs: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +f: A.Fits(two), +vw: S.View.of(cs, 0n, two, w), +lp: Ne.Yes(Nat.is_lt(p, Sl.Slice.size(two))), h: Ne.There(w, Gr.U(p))) -> Hp.Ex(U32, x => S.Control.is(cs, Gr.U(p), x)):
  (+x, r) = h
  (x, Equal.trans(Mu(), Me.Read(cs, 0, Gr.U(p)), Me.Read(w, 0, Gr.U(p)), Some{x}, Equal.sym(Mu(), Me.Read(w, 0, Gr.U(p)), Me.Read(cs, 0, Gr.U(p)), Ft.inside(w, cs, Sl.Slice.size(two), p, lp, vw)), r))

# no question waits, as the last answer is read
def quiet(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +size: Nat, +cs: Mm.Buffers, +m: Mm.Buffers, +f: A.Fits(N.Prog.two(g)), +sz: Gc.Le(Sl.Slice.size(N.Prog.two(g)), size), +l: Wa.Like(cs, m, size, Wa.Asks()), +vw: S.View.of(cs, 0n, N.Prog.two(g), Fi.Slice(cs, 0n, N.Prog.two(g))), h: On.Waits(g, fx, s, m)) -> S.Control.is(cs, 0, 0):
  (_, (+v, (_, (_, (+vv, +st))))) = h
  +two = N.Prog.two(g)
  +w = Fi.Slice(cs, 0n, two)
  A.view.read(w, cs, two, 0, 0, f, vw, Ne.near.says(two, w, v, 0n, 0, {==}, {==}, Ne.views(two, size, cs, m, w, v, sz, l, vw, vv), st))

def size.one(+cs: Mm.Buffers, +most: U32, h: Pg.Fine(cs, most)) -> Hp.Ex(U32, n => {W.Size(cs, 1) == Some{n} : Mu()}):
  (_, ((+n, (e, _)), _)) = h
  (n, e)

def begun(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Mm.Buffers, +cs: Mm.Buffers, +size: Nat, +le: Gc.Le(Nat.mul(64n, Sl.Slice.size(N.Prog.two(g))), size), +fs: Ne.Yes(Nm.fits(Nu.n32(), size)), +f: A.Fits(N.Prog.two(g)), +bm: Fi.Behind(m, N.Prog.two(g)), +l: Wa.Like(cs, m, size, Wa.Asks()),
  +loaded: N.Loaded(N.Turn{g, fx, s, 0, 0, 1n}, cs), +wt: On.Waits(g, fx, s, m), h: Hp.Ex(U32, x => {W.Size(cs, 1) == Some{x} : Mu()})) -> As.Begun(g, fx, s, cs):
  (+k, +sk) = h
  As.begins(g, fx, s, m, cs, size, k, le, fs, f, bm, l, sk, loaded, wt)

def low(+size: Nat, h: {Nat.is_le(64n, size) == True{} : Bool}) -> Ne.Yes(Nat.is_lt(34n, size)):
  K.le.lt(34n, size, K.le.trans(35n, 64n, size, {==}, h))

def loads(+z: X.Fixed, +s: Fl.Step, +size: Nat, +cs: Mm.Buffers, +m: Mm.Buffers, +s64: {Nat.is_le(64n, size) == True{} : Bool}, +l: Wa.Like(cs, m, size, Wa.Asks()), +fi: X.Fixed.fine(z), +cd: X.Coded(z, m), cn: N.Counted(m)) -> N.Loaded(N.Turn{X.Fixed.g(z), X.Fixed.x(z), s, 0, 0, 1n}, cs):
  Cl.loaded(X.Fixed.g(z), X.Fixed.x(z), s, 0, 0, 1n, cs, cs, {==}, {==}, counted(size, cs, m, low(size, s64), l, cn), Co.there(z, cs, fi, Be.coded(z, cs, m, size, l, cd)))

def ready(+z: X.Fixed, +s: Fl.Step, +ds: Mm.Buffers, +i: Nat, +f: A.Fits(X.Fixed.two(z)), +w: Mm.Buffers, +vw: S.View.of(Mm.Buffers.settle(Oe.Fresh(ds, i)), 0n, X.Fixed.two(z), w), +sw: {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(X.Fixed.two(z)))} : Mu()}, +zo: Fi.Zero(128n, Mm.Buffers.settle(Oe.Fresh(ds, i)), X.Fixed.two(z)), +st: S.Control.is(Mm.Buffers.settle(Oe.Fresh(ds, i)), 0, 0)) -> He.Ready(z, s, ds, i):
  +two = X.Fixed.two(z)
  +cs = Mm.Buffers.settle(Oe.Fresh(ds, i))
  (zo, (st, (there(two, cs, w, 3n, f, vw, {==}, Ne.there(two, w, 3n, f, {==}, {==}, {==}, sw)), there(two, cs, w, 4n, f, vw, {==}, Ne.there(two, w, 4n, f, {==}, {==}, {==}, sw)))))

# Behind a call
# -------------

def Place(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +c: Maybe<&2, Nat>, +left: Maybe<&2, Nat>) -> X.Pos:
  X.Pos{X.Place.works{c}, t, n, us, asked, k, j, s, xs, qs, False{}, 0, 1n, left}

def held(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +c: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +bs: Mm.Buffers, +wh: X.Goes.where(z, t, n, us, asked, k, j, s, xs, qs), +fi: X.Fixed.fine(z), +cn: X.Counts(left, X.Place.works{c}, z, s, xs), +an: M.Answered(X.Fixed.two(z), Mm.Buffers.settle(bs)), +kp: L.Kept(z, Mm.Buffers.settle(bs)),
  w: X.Work(True{}, z, X.Turn.of(z, s, 0, 0, 1n), bs, c)) -> Be.To(z, left, xs, qs, bs):
  (+sd, +ct) = kp
  (Place(z, t, n, us, asked, k, j, s, xs, qs, c, left), (({==}, ({==}, ({==}, (sd, ct)))), ((w, (sd, an)), (wh, (fi, ((({==}, ({==}, {==})), ct), cn))))))

def goes(+most: Nat, +em: {most == Mc.Calls(Tn.big()) : Nat}, +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +left: Maybe<&2, Nat>, +ds: Mm.Buffers, +i: Nat, +wh: X.Goes.where(z, t, n, us, asked, k, j, s, xs, qs), +fi: X.Fixed.fine(z), +kp: L.Kept(z, Mm.Buffers.settle(Oe.Fresh(ds, i))), +r: He.Ready(z, s, ds, i), b: As.Begun(X.Fixed.g(z), X.Fixed.x(z), s, Mm.Buffers.settle(Oe.Fresh(ds, i))), h: He.Known(left, z, s, xs)) -> Be.To(z, left, xs, qs, Oe.Fresh(ds, i)):
  (+o, (+st, _)) = r
  (+q, (+en, +cn)) = h
  held(z, t, n, us, asked, k, j, s, xs, qs, He.Starts(q, z), left, Oe.Fresh(ds, i), wh, fi, cn, He.answered(X.Fixed.two(z), Mm.Buffers.settle(Oe.Fresh(ds, i)), o, st), kp, He.work(most, em, z, s, ds, i, q, en, r, b))

# LEMMA
def behind(+most: Nat, +em: {most == Mc.Calls(Tn.big()) : Nat}, pages: Waits.pages.law(), +z: X.Fixed, +c: Maybe<&2, Nat>, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +left: Maybe<&2, Nat>, +ds: Mm.Buffers, +i: Nat, +m: Mm.Buffers, +fi: X.Fixed.fine(z), +sa: Ak.Says.at(z, c, B.Says.has{}, s, xs, qs, left), +cd: X.Coded(z, m), +pf: Pg.Fine(m, X.Fixed.most(z)),
  al: Ak.Alike(Mm.Buffers.settle(Oe.Fresh(ds, i)), m), sl: X.Slices(X.Fixed.two(z), m), +wt: On.Waits(X.Fixed.g(z), X.Fixed.x(z), s, m)) -> Be.To(z, left, xs, qs, Oe.Fresh(ds, i)):
  ((+t, (+n, (+us, (+asked, (+k, (+j, +wh)))))), +cn) = sa
  (_, (+ct, (+size, (((+rm, +s64), _), (+l0, (+l1, (+e2, +l3))))))) = al
  ((+fm, +sd), +bm) = sl
  +g = X.Fixed.g(z)
  +fx = X.Fixed.x(z)
  +two = X.Fixed.two(z)
  +cs = Mm.Buffers.settle(Oe.Fresh(ds, i))
  +l = {(l0, (l1, (e2, l3))) : Wa.Like(cs, m, size, Wa.Asks())}
  +f = {Wo.fits(z, fi) : A.Fits(two)}
  +fs = {Nm.fits.more(Nu.n30(), 2n, size, rm) : Ne.Yes(Nm.fits(Nu.n32(), size))}
  +le = {Be.sizes(two, m, size, rm, e2, fm) : Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), size)}
  +sz = {K.le.trans(Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), size, K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))), le) : Gc.Le(Sl.Slice.size(two), size)}
  +fc = {As.fine(two, size, cs, m, le, fs, f, l) : Hp.Ex(U32, x => Fi.Fine(cs, two, x))}
  +bh = {As.behind(two, size, cs, m, le, fs, l, bm) : Fi.Behind(cs, two)}
  +w = Fi.Slice(cs, 0n, two)
  +vw = {Zx.view(cs, two, fc) : S.View.of(cs, 0n, two, w)}
  +sw = {As.one.size(two, cs, fc, w, vw) : {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}}
  +zo = {Fi.zero.first(128n, cs, two, bh, {==}) : Fi.Zero(128n, cs, two)}
  +ld = {loads(z, s, size, cs, m, s64, l, fi, cd, pages(z)(s)(m)(fi)(cd)(pf)(wt)) : N.Loaded(N.Turn{g, fx, s, 0, 0, 1n}, cs)}
  goes(most, em, z, t, n, us, asked, k, j, s, xs, qs, left, ds, i, wh, fi, Be.kept(z, cs, m, size, rm, l, fi, cd, pf, ct, sd),
    ready(z, s, ds, i, f, w, vw, sw, zo, quiet(g, fx, s, size, cs, m, f, sz, l, vw, wt)),
    begun(g, fx, s, m, cs, size, le, fs, f, bm, l, ld, wt, size.one(cs, X.Fixed.most(z), Be.pages(X.Fixed.most(z), cs, m, size, l, pf))), He.known(left, z, s, xs, c, cn))

# The law
# -------

def has.of(+most: Nat, +em: {most == Mc.Calls(Tn.big()) : Nat}, pages: Waits.pages.law(), +z: X.Fixed, +c: Maybe<&2, Nat>, +p: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +left: Maybe<&2, Nat>, +ds: Mm.Buffers, +i: Nat, +m: Mm.Buffers, +fi: X.Fixed.fine(z), +sa: Ak.Says.at(z, c, o, s, xs, qs, left), +cd: X.Coded(z, m), +pf: Pg.Fine(m, X.Fixed.most(z)),
  al: Ak.Alike(Mm.Buffers.settle(Oe.Fresh(ds, i)), m), h: Gc.And(Gc.And(X.Under(c, p, 0n), {o == B.Says.has{} : B.Says}), X.Behind(True{}, True{}, X.Fixed.g(z), X.Fixed.x(z), s, m))) -> Be.To(z, left, xs, qs, Oe.Fresh(ds, i)):
  match h:
    case Tuple{Tuple{_, +eo}, Tuple{+wt, Tuple{_, Inl{sl}}}}:
      behind(most, em, pages, z, c, s, xs, qs, left, ds, i, m, fi, (%eo : Ak.Says.at(z, c, _, s, xs, qs, left); sa), cd, pf, al, sl, wt)
    case Tuple{_, Tuple{_, Tuple{_, Inr{Tuple{Tuple{_, +no}, _}}}}}:
      K.ft(Be.To(z, left, xs, qs, Oe.Fresh(ds, i)), no)

def middle(+most: Nat, +em: {most == Mc.Calls(Tn.big()) : Nat}, pages: Waits.pages.law(), +z: X.Fixed, +c: Maybe<&2, Nat>, +p: Nat, +o: B.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +left: Maybe<&2, Nat>, +ds: Mm.Buffers, +i: Nat, +m: Mm.Buffers, +fi: X.Fixed.fine(z), +sa: Ak.Says.at(z, c, o, s, xs, qs, left), +cd: X.Coded(z, m), +pf: Pg.Fine(m, X.Fixed.most(z)),
  +al: Ak.Alike(Mm.Buffers.settle(Oe.Fresh(ds, i)), m), h: X.Middle(True{}, True{}, c, p, z, o, s, xs, m)) -> Be.To(z, left, xs, qs, Oe.Fresh(ds, i)):
  match h:
    case Inl{Tuple{+k, Tuple{+u, Inl{Tuple{+sl, w}}}}}:
      Be.before(z, c, p, k, o, s, xs, qs, left, Oe.Fresh(ds, i), m, fi, sa, cd, pf, al, u, sl, w)
    case Inl{Tuple{_, Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{Tuple{_, +no}, _}, _}, _}}}}}}}}:
      K.ft(Be.To(z, left, xs, qs, Oe.Fresh(ds, i)), no)
    case Inr{Tuple{+a, +b}}:
      has.of(most, em, pages, z, c, p, o, s, xs, qs, left, ds, i, m, fi, sa, cd, pf, al, (a, b))

# LAW: Change.law of ./lanes_x2_ask.bend. most: a name for the number of turns, so that nobody computes it
def change(+most: Nat, +em: {most == Mc.Calls(Tn.big()) : Nat}, pages: Waits.pages.law()) -> Ak.Change.law():
  +z => +c => +p => +o => +s => +xs => +qs => +left => +ds => +n => +m => +fi => +sa => +cd => +pf => +al => h => middle(most, em, pages, z, c, p, o, s, xs, qs, left, ds, n, m, fi, sa, cd, pf, al, h)
