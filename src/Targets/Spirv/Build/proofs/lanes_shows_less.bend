# Without room, from the state behind the operation
# =================================================
#
#   quiet    LEMMA: the turn goes on, when nothing comes in this pass
#   less     LEMMA: the turn goes on, when a call wants to be shown and the nursery has no room (told of ./lanes_shows_short.bend)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/writes.bend as W
import ./lanes_end_there.bend as Et
import ./lanes_first_step.bend as Fs
import ./lanes_goes_runs.bend as Gs
import ./lanes_inside_ran.bend as Ir
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_ends.bend as En
import ./lanes_lane_quiet.bend as Lq
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_quits_saves.bend as Qs
import ./lanes_rest.bend as Re
import ./lanes_saves_on.bend as So
import ./lanes_shows_asked.bend as Ak
import ./lanes_shows_count.bend as Cu
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_near.bend as Nr
import ./lanes_shows_pair.bend as Pi
import ./lanes_shows_quiet.bend as Qu
import ./lanes_shows_still.bend as Sq
import ./lanes_shows_word.bend as Wd
import ./lanes_shows_wrote.bend as Wt
import ./lanes_state.bend as S
import ./lanes_told_join.bend as Jn
import ./lanes_told_looks.bend as Lo
import ./lanes_told_same.bend as Sm
import ./lanes_told_sim.bend as R
import ./lanes_told_tasks.bend as Tt
import ./lanes_told_vars.bend as Tv
import ./lanes_turn_keeps.bend as Tk

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Ms() -> Data:
  Maybe<&2, Me.St>

import ./lanes_shows_short.bend as Ss2
import ./lanes_told_slice.bend as Is
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta

# Nothing comes
# -------------

def quiet(+h: L.Here, +vs: Vs(), +bs: Bs(), +bd: Lc.Bound(h), +st: Tw.Stays(G.Group.slice(Lc.Due.code()), L.Here.n(h), vs, bs), q: Lc.Called(h, Me.St{vs, bs})) -> Lq.Goes.on(h, Me.St{vs, bs}):
  +e = Ss2.due.does(L.Here.n(h), vs, bs, bs, st)
  Lq.quiet.join(h, Me.St{vs, bs}, e, Lq.tail.go(Lc.After.code(), h, vs, bs, bd, q, e))

# What the lane saves, without the function that the end of the pass is
def Fin(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +i: Nat, +t: U32, +ws: Vs(), +us: Bs()) -> Data:
  Hp.Ex(La.Two, p => Hp.Ex(Ta.Gave, g => Gc.And(Gc.And(St.There(La.Puts(p, t), v), Gc.And(Ta.Within(g, i, Ed.Lk(two)), St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v)))),
    Gc.And(So.Quiet(two, ws, Ed.Last(p, g, t, i, v), 0), S.View.of(us, l, two, So.Out(two, ws, Ed.Last(p, g, t, i, v)))))))

def fin(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +i: Nat, +t: U32, +ws: Vs(), +us: Bs(), h: Ed.Ends(l, two, vs, v, i, t, ws, us)) -> Fin(l, two, vs, v, i, t, ws, us):
  match h:
    case Tuple{+p, Tuple{+g, Tuple{+xs, Tuple{Tuple{a, Tuple{_, k}}, _}}}}:
      (p, (g, (a, k)))

# Small facts
# -----------

def fine.of(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +w0: Nat, p: Gc.And({U32.is_lt(r0, 2) == True{} : Bool}, Gc.Le(wd, 64n)), +w: Gc.Le(w0, 64n)) -> Jn.Fine(N.Turn{g, x, s, r0, e0, wd}, w0):
  match p:
    case Tuple{a, b}:
      (b, (w, a))

def width(+i: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Bs(), h: L.Open.far(i, t, l, w0, a, bs)) -> Gc.Le(w0, 64n):
  match h:
    case (_, (_, (w, _))):
      w

def far(+i: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Bs(), +z: Me.St, h: Lc.Opens(i, t, l, w0, a, u, z)) -> L.Open.far(i, t, l, w0, a, u):
  match h:
    case (o, _):
      o

def fine(+i: Maybe<&2, N.Far>, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +bs: Bs(), +h: L.Open.far(i, N.Turn{g, x, s, r0, e0, wd}, l, w0, a, bs)) -> Jn.Fine(N.Turn{g, x, s, r0, e0, wd}, w0):
  fine.of(g, x, s, r0, e0, wd, w0, Lq.open.facts(i, N.Turn{g, x, s, r0, e0, wd}, l, w0, a, bs, h), width(i, N.Turn{g, x, s, r0, e0, wd}, l, w0, a, bs, h))

# the offers are 8 at the most
def few(+j: Maybe<&2, N.Far>, +q: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +z: Me.St, +vs: Vs(), +v: Bs(), +i: Nat, +t: U32, +ws: Vs(), +us: Bs(), h: Fin(l, N.Turn.two(q), vs, v, i, t, ws, us), o: Lc.Opens(j, q, l, w0, a, us, z)) -> Cu.Few(ws):
  match h:
    case Tuple{+p, Tuple{+g, Tuple{_, Tuple{Tuple{Tuple{+rw, +sz}, _}, +wo}}}}:
      Cu.few(j, q, l, w0, a, us, z, ws, Ed.Last(p, g, t, i, v), rw, sz, wo, o)

def bound(+n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +r: Lv.Ran(Pe.End(), n, vs, bs, ws, cs), k: Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0)), f: Cu.Few(ws)) -> Lo.Bound(vs):
  match k f:
    case Inl{a} _:
      Inl{a}
    case Inr{+a} Tuple{+f, Tuple{_, Tuple{+e, +le}}}:
      +q = {En.same.of(n, vs, bs, ws, cs, G.Fc(), a, {==}, {==}, Pe.parts(n, vs, bs, ws, cs, r)) : {Me.At(U32, ws, G.Fc(), 0) == Me.At(U32, vs, G.Fc(), 0) : Mu()}}
      Inr{(f, (Equal.trans(Mu(), Me.At(U32, vs, G.Fc(), 0), Me.At(U32, ws, G.Fc(), 0), Some{Gr.U(f)}, Equal.sym(Mu(), Me.At(U32, ws, G.Fc(), 0), Me.At(U32, vs, G.Fc(), 0), q), e), le))}

# the link short of the first lane, before the write
def was.at(+two: Nat, +x: U32, +vs: Vs(), +v: Bs(), +i: Nat, +t: U32, +ws: Vs(), +us: Bs(), +sm: Sw.Small(two), +lo: Gc.Le(64n, i), h: Fin(0n, two, vs, v, i, t, ws, us), +e: S.Link.is(v, two, G.At.short(), x)) -> S.Link.is(us, two, G.At.short(), x):
  match sm h:
    case Tuple{_, +f30} Tuple{+p, Tuple{+g, Tuple{Tuple{+tp, Tuple{+wi, +tg}}, Tuple{Tuple{Tuple{_, +sl}, _}, +wo}}}}:
      +y = {So.Out(two, ws, Ed.Last(p, g, t, i, v)) : Bs()}
      Equal.trans(Mu(), S.Link(us, two, 89), S.Link(y, two, 89), Some{x}, Equal.sym(Mu(), S.Link(y, two, 89), S.Link(us, two, 89), Gs.seen(y, us, two, 89, {==}, wo)),
        Equal.trans(Mu(), S.Link(y, two, 89), S.Link(v, two, 89), Some{x}, Ed.link.of(two, ws, t, i, p, g, v, 89n, {==}, Wd.other(89n, Inr{{==}}), lo, sl, tp, tg, wi, f30), e))

def was(l: Nat, li: Bool, +two: Nat, +vs: Vs(), +v: Bs(), +i: Nat, +t: U32, +ws: Vs(), +us: Bs(), +sm: Sw.Small(two), +sz: So.Sized(two, v), +lo: Gc.Le(64n, i), h: Fin(l, two, vs, v, i, t, ws, us), e: Ak.Zero(li, two, v)) -> Jn.Was(l, li, two, us):
  match l li h e:
    case 0n True{} h e:
      was.at(two, 0, vs, v, i, t, ws, us, sm, lo, h, e)
    case 0n False{} h _:
      (Pw.Val(Me.Read(v, 0, U32.add(Ko.Rel(two), 89))), was.at(two, Pw.Val(Me.Read(v, 0, U32.add(Ko.Rel(two), 89))), vs, v, i, t, ws, us, sm, lo, h, Pw.read.some(v, 0, U32.add(Ko.Rel(two), 89), So.link.at(two, v, 89n, sz, {==}))))
    case 1n+_ True{} _ _:
      Unit{}
    case 1n+_ False{} _ _:
      Unit{}

def memory(+n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +r: Lv.Ran(Pe.End(), n, vs, bs, ws, cs), +rs: {L.Does(L.Save.code(), n, Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, +m: Re.Memory.fits(us)) -> Re.Memory.fits(bs):
  +z1 = {Lv.after(Pe.End(), Lv.Fact.size{1, W.Size(bs, 1)}, n, vs, bs, ws, cs, {==}, r, {==}) : {W.Size(cs, 1) == W.Size(bs, 1) : Mu()}}
  +z2 = {Lv.after(G.Group.slice(L.Save.code()), Lv.Fact.size{1, W.Size(cs, 1)}, n, ws, cs, xs, us, {==}, rs, {==}) : {W.Size(us, 1) == W.Size(cs, 1) : Mu()}}
  Fs.fits.of(us, bs, Equal.sym(Mu(), W.Size(us, 1), W.Size(bs, 1), Equal.trans(Mu(), W.Size(us, 1), W.Size(cs, 1), W.Size(bs, 1), z2, z1)), m)

def low(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), e: En.Ended(l, two, b, vs, bs, ws, cs)) -> Gc.Le(1n+l, 64n):
  match e:
    case (_, ((hl, _), _)):
      hl

def run(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), e: En.Ended(l, two, b, vs, bs, ws, cs)) -> Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs):
  match e:
    case (_, (_, (_, (_, r)))):
      r

def fail(+h: L.Here, +z: Me.St, v: Lc.Lane.vars(h, z)) -> L.Var(z, G.Fail(), 0):
  match v:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{fa, _}}}}}:
      fa

# Without room
# ------------

def arm(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +b: Nat, +c: Nat, +i: Nat, +t: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +e: En.Ended(l, N.Prog.two(g), b, vs, bs, ws, cs), +ht: Ed.Here(l, N.Prog.two(g), b, vs, bs, v, i, t), +en: Fin(l, N.Prog.two(g), vs, v, i, t, ws, us),
  +va: Lc.Lane.vars(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +bu: L.Busy(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +lk: Lc.Looks.by(Lc.After.code(), Gr.U(l), Me.St{vs, bs}), +sl: Lc.Slot(N.Prog.two(g), Me.St{vs, bs}), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +fw: Cu.Few(ws), +fi: Jn.Fine(N.Turn{g, x, s, r0, e0, wd}, w0), +ro: Re.Room(N.Prog.two(g)), +mu: Re.Memory.fits(us),
  +rq: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, op: Jn.Open(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), us, Me.St{vs, bs}), +ak: Ak.Asks(Gr.U(l), vs, bs), w: Sq.Does(N.Prog.two(g), vs, v)) -> Lq.Goes.on(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}):
  match ht w:
    case Tuple{Tuple{+se, Tuple{+sz, +sm}}, _} Inl{+z}:
      +two = N.Prog.two(g)
      quiet(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), vs, bs, bd, Sq.still(Gr.U(l), vs, v, bs, Ko.Start(l, two), Ko.Size(two), se, ak, z), (((va, bu), (lk, (sl, (c, (he, lc))))), (Me.St{ws, cs}, (rq, (Me.St{xs, us}, (rs, op))))))
    case Tuple{Tuple{+se, Tuple{+sz, +sm}}, Tuple{_, Tuple{Tuple{+lo, _}, _}}} Inr{Tuple{+li, Tuple{+rd, +zr}}}:
      +two = N.Prog.two(g)
      +r = run(l, two, b, vs, bs, ws, cs, e)
      Ss2.told(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, li, b, c, i, t, vs, v, bs, ws, us, bd, low(l, two, b, vs, bs, ws, cs, e), he, lc, ht, va, bu, lk, sl, bound(Gr.U(l), vs, bs, ws, cs, r, Lq.looks.again(Lc.After.code(), Gr.U(l), vs, bs, lk), fw), ro, mu, memory(Gr.U(l), vs, bs, ws, cs, xs, us, r, rs, mu), fi, was(l, li, two, vs, v, i, t, ws, us, sm, sz, lo, en, zr),
        Pi.pair(Lc.Due.code(), l, two, b, Ak.Num(li), c, i, t, vs, v, bs, ws, cs, xs, us, Wt.tells(li), {==}, {==}, fw, e, fail(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, va), he, lc, rq, rs, rd, ht), op)
