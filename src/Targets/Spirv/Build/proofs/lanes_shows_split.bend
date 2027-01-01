# A call wants to be shown
# ========================
#
# Shows.law of ./lanes_lane_call.bend from its two arms: with room in the nursery (Roomy.law), and without (arm of ./lanes_shows_less.bend).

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
import ./lanes_lane_named.bend as Ln
import ./lanes_after_quiet.bend as Aq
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

import ./lanes_shows_less.bend as Ls
import ./lanes_live.bend as Lw

# LAW, open: with room the lane shows its calls
def Roomy.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+s: Fl.Step -> @+r0: U32 -> @+e0: U32 -> @+wd: Nat ->
    @+d: M.Disp -> @+l: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+jj: N.Far ->
    @+b0: Bs() -> @+b: Nat -> @+c: Nat -> @+i: Nat -> @+t: U32 -> @+vs: Vs() ->
    @+v: Bs() -> @+bs: Bs() -> @+ws: Vs() -> @+cs: Bs() -> @+xs: Vs() -> @+us: Bs() ->
    @+bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)) -> @+e: En.Ended(l, N.Prog.two(g), b, vs, bs, ws, cs) -> @+ht: Ed.Here(l, N.Prog.two(g), b, vs, bs, v, i, t) -> @en: Ed.Ends(l, N.Prog.two(g), vs, v, i, t, ws, us) -> @+va: Lc.Lane.vars(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}) -> @+bu: L.Busy(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}) ->
    @+lk: Lc.Looks.by(Lc.After.code(), Gr.U(l), Me.St{vs, bs}) -> @+sl: Lc.Slot(N.Prog.two(g), Me.St{vs, bs}) -> @+he: Tw.Is(vs, G.Ent(), Gr.U(c)) -> @+lc: Gc.Le(c, 24n) -> @+fw: Cu.Few(ws) -> @+fi: Jn.Fine(N.Turn{g, x, s, r0, e0, wd}, w0) ->
    @+ro: Re.Room(N.Prog.two(g)) -> @+mu: Re.Memory.fits(us) -> @+rq: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()} -> @+rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()} -> M.Right(N.Turn{g, x, s, r0, e0, wd}) -> @+cc: S.Cells -> @+ba: S.All -> @+ia: N.Far -> @op: Jn.Open(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), us, Me.St{vs, bs}, cc, ba, ia) -> @+ak: Ak.Asks(Gr.U(l), vs, bs) -> {Ak.Room(N.Prog.two(g), vs, v) == True{} : Bool} -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us})

# what the pass leaves, also for whoever asks for less
def ends.both(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +i: Nat, +t: U32, +ws: Vs(), +us: Bs(), h: Ed.Ends(l, two, vs, v, i, t, ws, us)) -> Gc.And(Ls.Fin(l, two, vs, v, i, t, ws, us), Unit) & Ed.Ends(l, two, vs, v, i, t, ws, us):
  match h:
    case Tuple{+p, Tuple{+g, Tuple{+xs, Tuple{Tuple{+a, Tuple{+b, +k}}, +f}}}}:
      (((p, (g, (a, k))), Unit{}), (p, (g, (xs, ((a, (b, k)), f)))))

def split(r: Bool, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +b: Nat, +c: Nat, +i: Nat, +t: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +e: En.Ended(l, N.Prog.two(g), b, vs, bs, ws, cs), +ht: Ed.Here(l, N.Prog.two(g), b, vs, bs, v, i, t), +en: Ls.Fin(l, N.Prog.two(g), vs, v, i, t, ws, us), +va: Lc.Lane.vars(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +bu: L.Busy(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +lk: Lc.Looks.by(Lc.After.code(), Gr.U(l), Me.St{vs, bs}), +sl: Lc.Slot(N.Prog.two(g), Me.St{vs, bs}), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +fw: Cu.Few(ws), +fi: Jn.Fine(N.Turn{g, x, s, r0, e0, wd}, w0), +ro: Re.Room(N.Prog.two(g)), +mu: Re.Memory.fits(us), +rq: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, +cc: S.Cells, +ba: S.All, +ia: N.Far, op: Jn.Open(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), us, Me.St{vs, bs}, cc, ba, ia), +ak: Ak.Asks(Gr.U(l), vs, bs), +er: {Ak.Room(N.Prog.two(g), vs, v) == r : Bool}, shows: Roomy.law(), ends: Ed.Ends(l, N.Prog.two(g), vs, v, i, t, ws, us), kn: M.Right(N.Turn{g, x, s, r0, e0, wd})) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  match r ht:
    case True{} +ht:
      shows(g)(x)(s)(r0)(e0)(wd)(d)(l)(w0)(most)(a)(jj)(b0)(b)(c)(i)(t)(vs)(v)(bs)(ws)(cs)(xs)(us)(bd)(e)(ht)(ends)(va)(bu)(lk)(sl)(he)(lc)(fw)(fi)(ro)(mu)(rq)(rs)(kn)(cc)(ba)(ia)(op)(ak)(er)
    case False{} Tuple{Tuple{+se, Tuple{+sz, +sm}}, Tuple{Tuple{+rm, Tuple{+hb, Tuple{+hr, +bk}}}, +mo}}:
      Ls.arm(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, b, c, i, t, vs, v, bs, ws, cs, xs, us, bd, e, ((se, (sz, sm)), ((rm, (hb, (hr, bk))), mo)), en, va, bu, lk, sl, he, lc, fw, fi, ro, mu, rq, rs, cc, ba, ia, op, ak, Sq.short(Gr.U(l), N.Prog.two(g), vs, bs, v, er, Ak.seen(N.Prog.two(g), vs, v, rm, sz, hr), ak))

def both.of(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +b: Nat, +c: Nat, +i: Nat, +t: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +e: En.Ended(l, N.Prog.two(g), b, vs, bs, ws, cs), +ht: Ed.Here(l, N.Prog.two(g), b, vs, bs, v, i, t), +va: Lc.Lane.vars(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +bu: L.Busy(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +lk: Lc.Looks.by(Lc.After.code(), Gr.U(l), Me.St{vs, bs}), +sl: Lc.Slot(N.Prog.two(g), Me.St{vs, bs}), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +fi: Jn.Fine(N.Turn{g, x, s, r0, e0, wd}, w0), +ro: Re.Room(N.Prog.two(g)), +mu: Re.Memory.fits(us), +rq: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, +cc: S.Cells, +ba: S.All, +ia: N.Far, op: Jn.Open(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), us, Me.St{vs, bs}, cc, ba, ia), +ak: Ak.Asks(Gr.U(l), vs, bs), +jo: Maybe<&2, N.Far>, +ao: S.All, +oo: Lc.Opens(jo, N.Turn{g, x, s, r0, e0, wd}, l, w0, ao, us, Me.St{vs, bs}), en0: Gc.And(Ls.Fin(l, N.Prog.two(g), vs, v, i, t, ws, us), Unit) & Ed.Ends(l, N.Prog.two(g), vs, v, i, t, ws, us), shows: Roomy.law() & M.Right(N.Turn{g, x, s, r0, e0, wd})) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  ((+en, _), ends) = en0
  (roomy, kn) = shows
  split(Ak.Room(N.Prog.two(g), vs, v), g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, b, c, i, t, vs, v, bs, ws, cs, xs, us, bd, e, ht, en, va, bu, lk, sl, he, lc, Ls.few(jo, N.Turn{g, x, s, r0, e0, wd}, l, w0, ao, Me.St{vs, bs}, vs, v, i, t, ws, us, en, oo), fi, ro, mu, rq, rs, cc, ba, ia, op, ak, {==}, roomy, ends, kn)

def both(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +b: Nat, +c: Nat, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +e: En.Ended(l, N.Prog.two(g), b, vs, bs, ws, cs), +va: Lc.Lane.vars(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +bu: L.Busy(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +lk: Lc.Looks.by(Lc.After.code(), Gr.U(l), Me.St{vs, bs}), +sl: Lc.Slot(N.Prog.two(g), Me.St{vs, bs}), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +fi: Jn.Fine(N.Turn{g, x, s, r0, e0, wd}, w0), +ro: Re.Room(N.Prog.two(g)), +mu: Re.Memory.fits(us), +rq: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, +cc: S.Cells, +ba: S.All, +ia: N.Far, op: Jn.Open(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), us, Me.St{vs, bs}, cc, ba, ia), +ak: Ak.Asks(Gr.U(l), vs, bs), +jo: Maybe<&2, N.Far>, +ao: S.All, +oo: Lc.Opens(jo, N.Turn{g, x, s, r0, e0, wd}, l, w0, ao, us, Me.St{vs, bs}), h: Ed.Both(l, N.Prog.two(g), b, vs, bs, ws, us), shows: Roomy.law() & M.Right(N.Turn{g, x, s, r0, e0, wd})) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  match h:
    case Tuple{+v, Tuple{+i, Tuple{+t, Tuple{+ht, en}}}}:
      both.of(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, b, c, i, t, vs, v, bs, ws, cs, xs, us, bd, e, ht, va, bu, lk, sl, he, lc, fi, ro, mu, rq, rs, cc, ba, ia, op, ak, jo, ao, oo, ends.both(l, N.Prog.two(g), vs, v, i, t, ws, us, en), shows)

# The questions
# -------------

def asks(+n: U32, +vs: Vs(), +bs: Bs(), +rm: Lt.Room(vs), +hv: Lv.Value(Me.At(U32, vs, G.Vars(), 0)), +g: U32, +vg: Tw.Is(vs, G.Goes(), g), +eg: {U32.is_ne(g, 0) == True{} : Bool}, +a: {L.Is(G.Due(), n, Me.St{vs, bs}) == False{} : Bool}, +c: {L.Is(G.Soon(), n, Me.St{vs, bs}) == True{} : Bool}, +q: {L.Is(G.Bare(), n, Me.St{vs, bs}) == False{} : Bool}) -> Ak.Asks(n, vs, bs):
  ((g, (vg, eg)), (Lq.answer(G.Due(), n, vs, bs, False{}, rm, hv, {==}, a), (Lq.answer(G.Soon(), n, vs, bs, True{}, rm, hv, {==}, c), Lq.answer(G.Bare(), n, vs, bs, False{}, rm, hv, {==}, q))))

# With the numbers of the lane
def ended(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +va: Lc.Lane.vars(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +bu: L.Busy(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +lk: Lc.Looks.by(Lc.After.code(), Gr.U(l), Me.St{vs, bs}), +sl: Lc.Slot(N.Prog.two(g), Me.St{vs, bs}), +fi: Jn.Fine(N.Turn{g, x, s, r0, e0, wd}, w0), +ro: Re.Room(N.Prog.two(g)), +mu: Re.Memory.fits(us), +rq: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, +cc: S.Cells, +ba: S.All, +ia: N.Far, op: Jn.Open(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), us, Me.St{vs, bs}, cc, ba, ia), +ak: Ak.Asks(Gr.U(l), vs, bs), f: Lc.Few(Me.St{vs, bs}), +jo: Maybe<&2, N.Far>, +ao: S.All, +oo: Lc.Opens(jo, N.Turn{g, x, s, r0, e0, wd}, l, w0, ao, us, Me.St{vs, bs}), +lu: Et.Longs(N.Prog.two(g), us), +fa: Tw.Is(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), h: Hp.Ex(Nat, b => En.Ended(l, N.Prog.two(g), b, vs, bs, ws, cs)), shows: Roomy.law() & M.Right(N.Turn{g, x, s, r0, e0, wd})) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  match f h:
    case Tuple{+c, Tuple{+he, +lc}} Tuple{+b, +e}:
      both(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, b, c, vs, bs, ws, cs, xs, us, bd, e, va, bu, lk, sl, he, lc, fi, ro, mu, rq, rs, cc, ba, ia, op, ak, jo, ao, oo, Ed.ends(l, N.Prog.two(g), b, vs, bs, ws, cs, xs, us, e, rs, fa, so, sl, lu), shows)

def sound(+h: L.Here, +z: Me.St, v: Lc.Lane.vars(h, z)) -> L.Sound(L.Here.n(h), z):
  match v:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{so, _}}}}}}}}}}:
      so

def opens(+i: N.Far, +t: N.Turn, +l: Nat, +w0: Nat, +cs: S.Cells, +b: S.All, +u: Bs(), +z: Me.St, h: Ln.Opens.at(i, t, l, w0, cs, b, u, z)) -> Lc.Opens(Some{i}, t, l, w0, b, u, z):
  match h:
    case Tuple{a, Tuple{k, s}}:
      (a, (cs, (k, s)))

def saves(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +va: Lc.Lane.vars(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +bu: L.Busy(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +lk: Lc.Looks.by(Lc.After.code(), Gr.U(l), Me.St{vs, bs}), +sl: Lc.Slot(N.Prog.two(g), Me.St{vs, bs}), +f: Lc.Few(Me.St{vs, bs}), +kn: L.Known(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +ak: Ak.Asks(Gr.U(l), vs, bs),
  +rq: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, +cc: S.Cells, +ba: S.All, +ia: N.Far, op: Jn.Open(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), us, Me.St{vs, bs}, cc, ba, ia), shows: Roomy.law() & M.Right(N.Turn{g, x, s, r0, e0, wd})) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  match op:
    case Tuple{me, Tuple{gr, Tuple{+oa, Tuple{+ft, +re}}}}:
      +two = N.Prog.two(g)
      +jo = {Some{ia} : Maybe<&2, N.Far>}
      +ao = ba
      +oo = opens(ia, N.Turn{g, x, s, r0, e0, wd}, l, w0, cc, ba, us, Me.St{vs, bs}, oa)
      +fo = Ls.far(jo, N.Turn{g, x, s, r0, e0, wd}, l, w0, ao, us, Me.St{vs, bs}, oo)
      +pr = Lq.open.facts(jo, N.Turn{g, x, s, r0, e0, wd}, l, w0, ao, us, fo)
      ended(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, vs, bs, ws, cs, xs, us, bd, va, bu, lk, sl, Ls.fine(jo, g, x, s, r0, e0, wd, l, w0, ao, us, fo), Qs.room(d, two, wd, us, ft), Ir.memory(d, two, wd, us, ft), rq, rs, cc, ba, ia, (me, (gr, (oa, (ft, re)))), ak, f, jo, ao, oo, Et.longs(d, two, wd, us, ft), Ls.fail(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, va), sound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, va),
        Lq.ended.of(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), vs, bs, ws, cs, us, xs, bd, kn, sl, rq, rs, pr, ft, Lq.bank(r0, K.p2.fst({U32.is_lt(r0, 2) == True{} : Bool}, Gc.Le(wd, 64n), pr))), shows)

def goes(q: Bool, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +vs: Vs(), +bs: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +rm: Lt.Room(vs), +hv: Lv.Value(Me.At(U32, vs, G.Vars(), 0)), +g1: U32, +vg: Tw.Is(vs, G.Goes(), g1), +eg: {U32.is_ne(g1, 0) == q : Bool}, +kn: L.Known(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}),
  +a1: {L.Is(G.Due(), Gr.U(l), Me.St{vs, bs}) == False{} : Bool}, +a2: {L.Is(G.Soon(), Gr.U(l), Me.St{vs, bs}) == True{} : Bool}, +a3: {L.Is(G.Bare(), Gr.U(l), Me.St{vs, bs}) == False{} : Bool}, +xs: Vs(), +us: Bs(), +cc: S.Cells, +ba: S.All, +ia: N.Far, c: Ln.Called.at(Lc.After.code(), Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, ia, Me.St{xs, us}), shows: Roomy.law() & M.Right(N.Turn{g, x, s, r0, e0, wd})) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  match q c:
    case False{} Tuple{me, Tuple{Tuple{gr, _}, Tuple{+v, Tuple{+r, op}}}}:
      Ls.quiet(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), vs, bs, Me.St{xs, us}, cc, ba, ia, bd, Tw.when.no(G.V(G.Goes()), Lq.More(), Gr.U(l), vs, bs, g1, vg, eg), v, r, (me, (gr, op)))
    case True{} Tuple{me, Tuple{Tuple{gr, _}, Tuple{Tuple{Tuple{+va, +bu}, Tuple{+lk, Tuple{+sl, +f}}}, Tuple{Tuple{Me.St{+ws, +cs}, Tuple{+rq, +rs}}, op}}}}:
      saves(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, vs, bs, ws, cs, xs, us, bd, va, bu, lk, sl, f, kn, asks(Gr.U(l), vs, bs, rm, hv, g1, vg, eg, a1, a2, a3), rq, rs, cc, ba, ia, (me, (gr, op)), shows)

def goes.of(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +vs: Vs(), +bs: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +a1: {L.Is(G.Due(), Gr.U(l), Me.St{vs, bs}) == False{} : Bool}, +a2: {L.Is(G.Soon(), Gr.U(l), Me.St{vs, bs}) == True{} : Bool}, +a3: {L.Is(G.Bare(), Gr.U(l), Me.St{vs, bs}) == False{} : Bool}, +xs: Vs(), +us: Bs(), +cc: S.Cells, +ba: S.All, +ia: N.Far, c: Ln.Called.at(Lc.After.code(), Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, ia, Me.St{xs, us}), +kn: L.Known(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), +rm: Lt.Room(vs), +hv: Lv.Value(Me.At(U32, vs, G.Vars(), 0)),
  v: Lv.Value(Me.At(U32, vs, G.Goes(), 0)), shows: Roomy.law() & M.Right(N.Turn{g, x, s, r0, e0, wd})) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  match v:
    case (+g1, +vg):
      goes(U32.is_ne(g1, 0), g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, vs, bs, bd, rm, hv, g1, vg, {==}, kn, a1, a2, a3, xs, us, cc, ba, ia, c, shows)

def start(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +vs: Vs(), +bs: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +a1: {L.Is(G.Due(), Gr.U(l), Me.St{vs, bs}) == False{} : Bool}, +a2: {L.Is(G.Soon(), Gr.U(l), Me.St{vs, bs}) == True{} : Bool}, +a3: {L.Is(G.Bare(), Gr.U(l), Me.St{vs, bs}) == False{} : Bool}, +xs: Vs(), +us: Bs(), +cc: S.Cells, +ba: S.All, +ia: N.Far, c: Ln.Called.at(Lc.After.code(), Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, ia, Me.St{xs, us}), v: Gc.And(L.Known(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}), Gc.And(Lt.Room(vs), Lv.Value(Me.At(U32, vs, G.Vars(), 0)))), shows: Roomy.law() & M.Right(N.Turn{g, x, s, r0, e0, wd})) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  match v:
    case (+kn, (+rm, +hv)):
      goes.of(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, vs, bs, bd, a1, a2, a3, xs, us, cc, ba, ia, c, kn, rm, hv, Lv.value.of(Me.At(U32, vs, G.Goes(), 0), Lt.there(vs, G.Goes(), rm, {==})), shows)

def shows.of(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +jj: N.Far, +b0: Bs(), +vs: Vs(), +bs: Bs(), +bd: Lc.Bound(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0)), +a1: {L.Is(G.Due(), Gr.U(l), Me.St{vs, bs}) == False{} : Bool}, +a2: {L.Is(G.Soon(), Gr.U(l), Me.St{vs, bs}) == True{} : Bool}, +a3: {L.Is(G.Bare(), Gr.U(l), Me.St{vs, bs}) == False{} : Bool}, +xs: Vs(), +us: Bs(), +cc: S.Cells, +ba: S.All, +ia: N.Far, c: Ln.Called.at(Lc.After.code(), Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, ia, Me.St{xs, us}), shows: Roomy.law() & M.Right(N.Turn{g, x, s, r0, e0, wd})) -> Ln.After.at(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), Me.St{vs, bs}, cc, ba, Me.St{Nil{}, us}):
  match c:
    case Tuple{me, Tuple{gr, Tuple{Tuple{+v, k}, more}}}:
      start(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, vs, bs, bd, a1, a2, a3, xs, us, cc, ba, ia, (me, (gr, ((v, k), more))), Lq.vars.of(Jn.H(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0), vs, bs, v), shows)

def holds.of(h: L.Here, z: Me.St, +cc: S.Cells, +ba: S.All, +ia: N.Far, w: Me.St, +bd: Lc.Bound(h), c: Ln.Called.at(Lc.After.code(), h, z, cc, ba, ia, w), +a1: {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool}, +a2: {L.Is(G.Soon(), L.Here.n(h), z) == True{} : Bool}, +a3: {L.Is(G.Bare(), L.Here.n(h), z) == False{} : Bool}, roomy: Roomy.law(), kn: M.Right(L.Here.t(h))) -> Ln.After.at(h, z, cc, ba, w):
  match h z w kn:
    case L.Here{N.Turn{+g, +x, +s, +r0, +e0, +wd}, +d, +l, +w0, +most, +a, +jj, +b0} Me.St{+vs, +bs} Me.St{+xs, +us} kn:
      shows.of(g, x, s, r0, e0, wd, d, l, w0, most, a, jj, b0, vs, bs, bd, a1, a2, a3, xs, us, cc, ba, ia, c, (roomy, kn))

# LAW, as Shows.at of ./lanes_lane_named.bend is to say it: M.Right in the place of M.Knows
def Shows.right() -> Type:
  @+h: L.Here -> @+z: Me.St -> @+ds: S.Cells -> @+b: S.All -> @+i: N.Far -> @+w: Me.St -> Lc.Bound(h) -> Ln.Called.at(Lc.After.code(), h, z, ds, b, i, w) -> M.Right(L.Here.t(h)) -> {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool} -> {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool} ->
    {L.Is(G.Soon(), L.Here.n(h), z) == True{} : Bool} -> {L.Is(G.Bare(), L.Here.n(h), z) == False{} : Bool} -> Ln.After.at(h, z, ds, b, w)

# LAW
def holds(roomy: Roomy.law()) -> Shows.right():
  h => z => cc => ba => ia => w => bd => c => kn => on => a1 => a2 => a3 => holds.of(h, z, cc, ba, ia, w, bd, c, a1, a2, a3, roomy, kn)
