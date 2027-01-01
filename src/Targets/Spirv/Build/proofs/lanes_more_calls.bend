# The lane at its call knows its entries
# ======================================
#
# calls: from the pass without Show (Pass) and the state that it would save (At.start of ./lanes_next_call.bend): the space and the registers of the lane, its first watched word, its number of entries, and the frames that it notes.

import Base
import ./lanes_apart.bend as Ap
import ./lanes_atop.bend as At
import ./lanes_due_places.bend as Dpl
import ./lanes_shows_ends.bend as Ed
import ./lanes_lane_ends.bend as En
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_flag_quiet.bend as Fq
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_shows_late.bend as La
import ./lanes_lane_call.bend as Lc
import ../../../../Shared/proofs/lin.bend as Li
import ../../Link/proofs/rel.bend as Lr
import ./lanes_shows_lists.bend as Ls
import ./lanes_words.bend as Lw
import ./lanes_lane.bend as Lx
import ./lanes_more_behind.bend as Mbh
import ./lanes_more_count.bend as Mco
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_stand.bend as Msd
import ./lanes_more_seen.bend as Mse
import ./lanes_more_space.bend as Msp
import ./lanes_more_writes.bend as Mw
import ./lanes_now.bend as N
import ./lanes_more_news.bend as Ne
import ./lanes_note_law.bend as Nl
import ./lanes_start_saved.bend as Ns
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_saves_on.bend as So
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Machine/proofs/stores.bend as St
import ./lanes_steps.bend as T
import ./lanes_shows_tail.bend as Tax
import ../../Machine/proofs/top_twice.bend as Tw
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
