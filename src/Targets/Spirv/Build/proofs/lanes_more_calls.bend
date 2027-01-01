# The lane at its call knows its entries
# ======================================
#
# calls: from the pass without Show (Pass) and the state that it would save (At.start of ./lanes_next_call.bend): the space and the registers of the lane, its first watched word, its number of entries, and the frames that it notes.

import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_apart.bend as Ap
import ./lanes_atop.bend as At
import ./lanes_back_place.bend as Bpl
import ./lanes_due_places.bend as Dpl
import ./lanes_shows_ends.bend as Ed
import ./lanes_lane_ends.bend as En
import ./lanes_enter_state.bend as Ens
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_flag_quiet.bend as Fq
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_known_on.bend as Ko
import ./lanes_shows_late.bend as La
import ./lanes_lane_call.bend as Lc
import ../../../../Shared/proofs/lin.bend as Li
import ../../Link/proofs/rel.bend as Lr
import ./lanes_shows_lists.bend as Ls
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_words.bend as Lw
import ./lanes_lane.bend as Lx
import ./lanes_more_behind.bend as Mbh
import ./lanes_more_count.bend as Mco
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_more_held.bend as Mhe
import ./lanes_more_known.bend as Mkn
import ./lanes_more_late.bend as Mla
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_stand.bend as Msd
import ./lanes_more_seen.bend as Mse
import ./lanes_more_soon.bend as Mso
import ./lanes_more_space.bend as Msp
import ./lanes_more_writes.bend as Mw
import ./lanes_now.bend as N
import ./lanes_next_call.bend as Nc
import ./lanes_more_news.bend as Ne
import ./lanes_note_law.bend as Nl
import ../../../../Shared/proofs/nums.bend as Nm
import ./lanes_start_saved.bend as Ns
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_saves_on.bend as So
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Machine/proofs/stores.bend as St
import ./lanes_steps.bend as T
import ./lanes_shows_tail.bend as Tax
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/writes.bend as W
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# what the lane would save
def Saved(+two: Nat, +v: Bs(), +ws: Vs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave) -> Bs():
  So.Out(two, ws, Ed.Last(p, gg, t, i, v))

def Ends(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave) -> Data:
  Gc.And(Gc.And(St.There(La.Puts(p, t), v), Gc.And(Tax.Within(gg, i, Ed.Lk(two)), St.There(Tax.Gives(gg, Gr.U(i)), St.After(La.Puts(p, t), v)))),
    Gc.And(So.Quiet(two, ws, Ed.Last(p, gg, t, i, v), 0), S.View.of(us, l, two, Saved(two, v, ws, i, t, p, gg))))

def Pass(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave) -> Data:
  Gc.And(Ed.Here(l, two, b, vs, bs, v, i, t), Gc.And(Gc.And(En.Ended(l, two, b, vs, bs, ws, cs), {Lx.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}), Ends(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg)))

# the offers of the lane, its own work too
def K0(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>) -> Nat:
  Nat.add(S.Own.count(own), List.length(&2, S.Entry, es))

def Calls(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>) -> Data:
  +w = {Saved(two, v, ws, i, t, p, gg) : Bs()}
  Gc.And(Gc.And(Msd.Stand(y, n, st, ps, m0, shown, notes, ss, m, v, w, q, l, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en)), Gc.And(Gc.And(Mw.Two(t, bb), Gc.And(Wa.Pages(v, q), Nl.Long(bb, q))),
    Gc.And(Gc.And(Mco.Known(ws, w, two, K0(own, es), List.length(&2, S.Noted, nt), T.D(vs, G.Ripe())), {c == N.Task.count(own, es, nt) : Nat}), Ne.Held(nt, Msd.Z(y, n, st, ps, m0, shown, notes, ss, m, v, w, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), Ne.B(K0(own, es), bb)))))

# The space, before the lane is known to have one more word
def outs(+y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +us: Bs(), +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +l: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +of: Ap.Of(ss, l, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), +sm: Dpl.Small(q), +pg: Wa.Pages(us, q), h: Msd.Env(y, n, ms, st, ps, m0, shown, notes, ss, us), g: Msd.Parts(n, ms, top, l, m, u, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds))) -> Msp.Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds):
  (_, (+ey, (+cf, (+od, +re)))) = h
  (_, (_, (+ti, _))) = g
  Msp.out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds, sm, ey, Msp.has(y, l, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), m0, shown, notes, ss, us, q, Dpl.small.fits(q, sm), pg, of, cf, od, re, ti))

def long(+y: Rt.Layout, +l: Nat, +ss: List<&2, S.Lane>, +shown: H.Spots(), +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), h: Msp.Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds)) -> Gc.Le(Nat.add(960n, bb), Mn.T(13n, q)):
  match h:
    case Tuple{_, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, +bh}}}, Tuple{Tuple{+h48, _}, _}}, _}}:
      K.le.trans(Nat.add(960n, bb), hp, Mn.T(13n, q), bh, K.le.trans(hp, Nat.add(48n, hp), Mn.T(13n, q), K.le.right(48n, hp), h48))

def longer(+bb: Nat, +q: Nat, +h: Gc.Le(Nat.add(960n, bb), Mn.T(13n, q))) -> Nl.Long(bb, q):
  K.le.trans(2n+Nat.add(bb, 958n), Nat.add(960n, bb), Mn.T(13n, q), Li.le([bb], [], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Unit{}, {==}), h)

# the sizes stay
def sized(+two: Nat, +v: Bs(), +t: U32, +i: Nat, +p: La.Two, +gg: Tax.Gave, +sz: So.Sized(two, v), +tp: St.There(La.Puts(p, t), v), +tg: St.There(Tax.Gives(gg, Gr.U(i)), St.After(La.Puts(p, t), v))) -> So.Sized(two, Ed.Last(p, gg, t, i, v)):
  Mbh.sized(Tax.Gives(gg, Gr.U(i)), two, St.After(La.Puts(p, t), v), tg, Mbh.sized(La.Puts(p, t), two, v, tp, sz))

# The number of the entries
# -------------------------

def zero(+n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  K.add.zero(n)

def some(+m: Mu(), +x: U32, +z: U32, a: {m == Some{x} : Mu()}, b: {m == Some{z} : Mu()}) -> {x == z : U32}:
  K.some.inj(U32, x, z, Equal.trans(Mu(), Some{x}, m, Some{z}, Equal.sym(Mu(), m, Some{x}, a), b))

def number(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +la: Bs(), +c: Nat, +d: Nat, +sl: So.Sized(two, la), +e: En.Ended(l, two, b, vs, bs, ws, cs), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +ld: Gc.Le(d, 24n), +h: S.Link.is(So.Out(two, ws, la), two, 20, Gr.U(d))) -> {c == d : Nat}:
  Mco.nat.same(c, d, Mco.fits(c, lc), Mco.fits(d, ld), some(S.Link(So.Out(two, ws, la), two, 20), Gr.U(c), Gr.U(d),
    (%At.held.is(ws, G.Ent(), Gr.U(c), En.var.after(l, two, b, vs, bs, ws, cs, G.Ent(), Gr.U(c), e, {==}, he)) : S.Link.is(So.Out(two, ws, la), two, 20, _); Ns.six.ent(two, ws, la, Ns.written(two, ws, la, sl))), h))

# what the words of the task say
def Words(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +w: Bs(), +two: Nat, +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +a: Nat) -> Data:
  Gc.And(N.Entries.count(w, two, S.Own.count(own), es), Gc.And(S.Link.is(w, two, 20, Gr.U(N.Task.count(own, es, nt))), Gc.And(Gc.Le(N.Task.count(own, es, nt), 24n),
    Hp.Ex(Nt.Wd, x => Hp.Ex(Nat, z => N.Watched.at(S.Watched.noted(nt), m, y, shown, Nat.add(K0(own, es), a), x, z))))))

def words(+own: Maybe<&2, S.Own>, +e: Ssp.Call, +k: Nt.Wd, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +w: Bs(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Task.words(own, e, k, es, nt, Nil{}, w, two, S.Cells{m, shown, notes, ss}, s)) -> Words(own, es, nt, w, two, m, S.Space.lay(s), shown, S.Space.watch(s, 0n)):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, +r}}}}, +c}}}}}}:
      (a, ((%zero(N.Task.count(own, es, nt)) : S.Link.is(w, two, 20, Gr.U(_)); b), (r, (k, (List.length(&2, Fl.Frame, S.Call.frames(e)), Ls.tail(own, S.Call.is_own(own, e), es, S.Watched.noted(nt), m, S.Space.lay(s), shown, S.Space.watch(s, 0n), k, List.length(&2, Fl.Frame, S.Call.frames(e)), c))))))

def lasts.size(+two: Nat, +ws: Vs(), +la: Bs(), +v: Bs(), +t: U32, +i: Nat, +p: La.Two, +gg: Tax.Gave, +el: {la == Ed.Last(p, gg, t, i, v) : Bs()}, +tp: St.There(La.Puts(p, t), v), +tg: St.There(Tax.Gives(gg, Gr.U(i)), St.After(La.Puts(p, t), v)), +to: St.There(So.Puts(two, ws, la), la)) -> {W.Size(So.Out(two, ws, la), 1) == W.Size(v, 1) : Mu()}:
  Equal.trans(Mu(), W.Size(So.Out(two, ws, la), 1), W.Size(la, 1), W.Size(v, 1), St.after.size(So.Puts(two, ws, la), la, 1, to),
    (%Equal.sym(Bs(), la, Ed.Last(p, gg, t, i, v), el) : {W.Size(_, 1) == W.Size(v, 1) : Mu()}; Equal.trans(Mu(), W.Size(Ed.Last(p, gg, t, i, v), 1), W.Size(St.After(La.Puts(p, t), v), 1), W.Size(v, 1), St.after.size(Tax.Gives(gg, Gr.U(i)), St.After(La.Puts(p, t), v), 1, tg), St.after.size(La.Puts(p, t), v, 1, tp))))

def pages(+w: Bs(), +v: Bs(), +q: Nat, +e: {W.Size(w, 1) == W.Size(v, 1) : Mu()}, h: Wa.Pages(w, q)) -> Wa.Pages(v, q):
  %e : {_ == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}
  h

def watched(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +y: Rt.Layout, +n: Lr.Nums, +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +v: Bs(), +w: Bs(), +q: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +kn: Mkn.Knowns(nt, Fq.Whole(st, ps)), h: Hp.Ex(Nt.Wd, x => Hp.Ex(Nat, z => N.Watched.at(S.Watched.noted(nt), m, S.Lay{new, olds}, shown, Nat.add(K0(own, es), S.Space.watch(Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), 0n)), x, z)))) -> Ne.Held(nt, Msd.Z(y, n, st, ps, m0, shown, notes, ss, m, v, w, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), Ne.B(K0(own, es), bb)):
  (+x, (+z, +a)) = h
  Mhe.held(nt, Msd.Z(y, n, st, ps, m0, shown, notes, ss, m, v, w, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), x, z, Ne.B(K0(own, es), bb), a, kn)

# what the pass and the state say before Show
def Site(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>) -> Data:
  +w = {Saved(two, v, ws, i, t, p, gg) : Bs()}
  Gc.And(Gc.And(Ap.Of(ss, l, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), Gc.And(Dpl.Small(q), Wa.Pages(us, q))), Gc.And(Gc.And(Msd.Env(y, n, ms, st, ps, m0, shown, notes, ss, us), Msd.Parts(n, ms, top, l, m, u, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds))),
    Gc.And(Gc.And(Nc.Seen(l, two, u, w), Mkn.Knowns(nt, Fq.Whole(st, ps))), Gc.And(Words(own, es, nt, w, two, m, S.Lay{new, olds}, shown, S.Space.watch(Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), 0n)), Gc.And(Gc.And(Tw.Is(vs, G.Ent(), Gr.U(c)), Gc.Le(c, 24n)), Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0)))))))

def late(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +d: Nat, +q: Nat, +bb: Nat, +f16: Wa.Fits16(q), +pv: Wa.Pages(v, q), +lg: Nl.Long(bb, q), +e54: {Ak.Reg(v, 54) == Ne.Ba(bb) : U32}, +ak: Ak.Asks(Gr.U(l), vs, bs), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +al: Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0)), +ed: {c == d : Nat}, +r: Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), so: Mso.Said(vs)) -> Gc.And(Mla.Late(ws, d, T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready())), {T.D(vs, G.Fc()) == T.D(vs, G.Ripe()) : U32}):
  (((+se, (+sz, _)), ((+rv, (+hb, (+hr, _))), ((+li, +ai), (_, +ht)))), (((_, (_, (_, (_, +re)))), +rq), (_, (((+rw, _), _), _)))) = r
  (+fc, (+s0, _)) = so
  ((%ed : Mla.Late(ws, _, T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready())); Mla.late(l, two, vs, v, bs, ws, cs, i, t, c, bb, q, se, sz, rv, rw, rq, re, ht, ai, lc, f16, pv, lg, he, hr, Mbh.base(two, v, bb, sz, e54), s0, Mbh.lasts(c, two, v, sz, lc), al)), fc)

# the lane sees the registers of its space
def regs(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +m: H.Mem(), +u: Bs(), +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +f30: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}, +sn: Nc.Seen(l, two, u, Saved(two, v, ws, i, t, p, gg)), +pa: Msd.Parts(n, ms, top, l, m, u, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), r: Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg)) -> Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en):
  (_, (+sa, _)) = pa
  (((+se, (+sz, _)), (_, ((+li, _), _))), (_, ((+tpu, (+wi, +tg)), _))) = r
  Mse.regs(l, two, vs, v, ws, t, i, p, gg, u, n, start, lim, Ne.Base(bb), old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, S.Lay{new, olds}, sz, li, sized(two, v, t, i, p, gg, sz, tpu, tg), tpu, tg, wi, f30, sn, sa)

def Low(+two: Nat, +t: U32, +v: Bs(), +bb: Nat, +q: Nat) -> Data:
  Gc.And(Mw.Two(t, bb), Gc.And(Wa.Pages(v, q), Nl.Long(bb, q)))

def low(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bb: Nat, +q: Nat, +f16: Wa.Fits16(q), +pu: Wa.Pages(us, q), +e54: {Ak.Reg(v, 54) == Ne.Ba(bb) : U32}, +h: Gc.Le(Nat.add(960n, bb), Mn.T(13n, q)), r: Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg)) -> Low(two, t, v, bb, q):
  (((+se, (+sz, _)), ((_, (+hb, _)), (_, (_, +ht)))), (_, ((+tpu, (_, +tg)), (_, +vw)))) = r
  +la = {Ed.Last(p, gg, t, i, v) : Bs()}
  +sl = {sized(two, v, t, i, p, gg, sz, tpu, tg) : So.Sized(two, la)}
  +pw = {K.p2.fst(Wa.Pages(Saved(two, v, ws, i, t, p, gg), q), Sc.Buffer.same(us, Saved(two, v, ws, i, t, p, gg), 1), Ens.pages.move(us, l, two, Saved(two, v, ws, i, t, p, gg), q, pu, vw)) : Wa.Pages(Saved(two, v, ws, i, t, p, gg), q)}
  (Mhe.two.of(l, two, vs, v, bs, t, bb, sz, e54, se, hb, ht, Bpl.bytes(q, Nat.add(960n, bb), f16, h)), (pages(Saved(two, v, ws, i, t, p, gg), v, q, lasts.size(two, ws, la, v, t, i, p, gg, {==}, tpu, tg, So.there(two, ws, la, sl)), pw), longer(bb, q, h)))

def Kept(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave) -> Data:
  Gc.And(So.Sized(two, Ed.Last(p, gg, t, i, v)), Gc.And(St.There(La.Puts(p, t), v), Gc.And(St.There(Tax.Gives(gg, Gr.U(i)), St.After(La.Puts(p, t), v)), Gc.And(En.Ended(l, two, b, vs, bs, ws, cs), S.View.of(us, l, two, Saved(two, v, ws, i, t, p, gg))))))

def saved(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, r: Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg)) -> Kept(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg):
  (((_, (+sz, _)), _), ((+en0, _), ((+tpu, (_, +tg)), (_, +vw)))) = r
  (sized(two, v, t, i, p, gg, sz, tpu, tg), (tpu, (tg, (en0, vw))))

def room.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +q: Nat, r: Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg)) -> Lt.Room(vs):
  ((_, ((+rv, _), _)), _) = r
  rv

def base.of(+v: Bs(), +start: Nat, +lim: Nat, +base: Nat, +hp: Nat, +lr: Nat, +tp: Nat, +en: Nat, h: Mse.Regs(v, start, lim, base, hp, lr, tp, en)) -> {Ak.Reg(v, 54) == S.Bytes(base) : U32}:
  (_, (_, (_, +e))) = h
  e

def last.at(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +ak: Ak.Asks(Gr.U(l), vs, bs), +r: Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), +rs: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +f16: Wa.Fits16(q), +lg: Nl.Long(bb, q), +pv: Wa.Pages(v, q), +l20: S.Link.is(Saved(two, v, ws, i, t, p, gg), two, 20, Gr.U(N.Task.count(own, es, nt))), +l24: Gc.Le(N.Task.count(own, es, nt), 24n), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +al: Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0)), sv: Kept(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg)) -> Gc.And({c == N.Task.count(own, es, nt) : Nat}, Gc.And(Mla.Late(ws, N.Task.count(own, es, nt), T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready())), {T.D(vs, G.Fc()) == T.D(vs, G.Ripe()) : U32})):
  (+sl, (_, (_, (+en0, _)))) = sv
  +ed = {number(l, two, b, vs, bs, ws, cs, Ed.Last(p, gg, t, i, v), c, N.Task.count(own, es, nt), sl, en0, he, lc, l24, l20) : {c == N.Task.count(own, es, nt) : Nat}}
  (ed, late(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, N.Task.count(own, es, nt), q, bb, f16, pv, lg, base.of(v, start, lim, Ne.Base(bb), hp, lr, tp, en, rs), ak, he, lc, al, ed, r, Mso.soon(Gr.U(l), vs, bs, room.of(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, q, r), ak)))

def end(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +h: Site(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt), +sv: Kept(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), +rs: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +f16: Wa.Fits16(q), +lw: Low(two, t, v, bb, q), la: Gc.And({c == N.Task.count(own, es, nt) : Nat}, Gc.And(Mla.Late(ws, N.Task.count(own, es, nt), T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready())), {T.D(vs, G.Fc()) == T.D(vs, G.Ripe()) : U32}))) -> Calls(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt):
  ((+of, (+sm, +pu)), ((+ev, +pa), ((((+sb, _), _), +kn), ((+ec, (_, (+l24, +wt))), _)))) = h
  (+sl, (+tpu, (+tg, (_, +vw)))) = sv
  (+tw, _) = lw
  (+ed, (+lt, +ef)) = la
  +w = {Saved(two, v, ws, i, t, p, gg) : Bs()}
  ((Msd.stand(y, n, ms, st, ps, m0, shown, notes, ss, us, m, v, w, u, q, top, l, two, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, of, sm, pu, vw, Mhe.moved(two, vs, v, ws, t, i, p, gg, bb, sl, tpu, tg, tw), sb, ev, pa), rs), (lw,
    ((Mco.count(two, ws, Ed.Last(p, gg, t, i, v), sl, S.Own.count(own), es, K0(own, es), List.length(&2, S.Noted, nt), {==}, T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready()), ef, l24, lt, ec), ed), watched(own, es, nt, y, n, st, ps, m0, shown, notes, ss, m, v, w, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, kn, wt))))

def mid(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +ak: Ak.Asks(Gr.U(l), vs, bs), +r: Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), +h: Site(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt), +rs: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +f16: Wa.Fits16(q), +lw: Low(two, t, v, bb, q)) -> Calls(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt):
  (_, (_, (_, ((_, (+l20, (+l24, _))), ((+he, +lc), +al))))) = h
  (_, (+pv, +lg)) = lw
  end(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt, h, saved(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, r), rs, f16, lw, last.at(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt, ak, r, rs, f16, lg, pv, l20, l24, he, lc, al, saved(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, r)))

def some.low(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +ak: Ak.Asks(Gr.U(l), vs, bs), +r: Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), +h: Site(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt), +rs: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en)) -> Calls(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt):
  ((+of, (+sm, +pu)), ((+ev, +pa), _)) = h
  +f16 = {Dpl.small.fits(q, sm) : Wa.Fits16(q)}
  mid(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt, ak, r, h, rs, f16, low(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, q, f16, pu, base.of(v, start, lim, Ne.Base(bb), hp, lr, tp, en, rs), long(y, l, ss, shown, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, outs(y, n, ms, st, ps, m0, shown, notes, ss, us, m, u, q, top, l, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, of, sm, pu, ev, pa)), r))

# LEMMA
def calls(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +f30: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}, +ak: Ak.Asks(Gr.U(l), vs, bs), +r: Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), +h: Site(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt)) -> Calls(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt):
  (_, ((_, +pa), ((+sn, _), _))) = h
  some.low(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt, ak, r, h, regs(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, n, ms, top, m, u, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, f30, sn, pa, r))
