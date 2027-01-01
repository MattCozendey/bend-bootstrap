# lanes: the end of a pass after one link more was written
# ========================================================
#
# When the lane has no room to show its cells, it writes one link (full or short of ../../Machine/group.bend) and then ends the pass. v: its slice before this, u: the same with that link. LEMMA runs: from the end of the pass without the
# write (the run that the state has) to the end of the pass from u: the same variables, and the same writes, in the memory and in the frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/lin.bend as Li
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
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_moves.bend as Mo
import ./lanes_shows_again.bend as Ag

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# u has the words of v that the end of the pass reads. c: how many entries the lane has
def Near(+l: Nat, +two: Nat, +c: Nat, +t: U32, +vs: Vs(), +v: Bs(), +u: Bs(), +bs: Bs()) -> Data:
  Gc.And(Gc.And(Gc.And(Sw.Small(two), Gc.Le(c, 24n)), Gc.And(So.Sized(two, v), So.Sized(two, u))), Gc.And(Gc.And(V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), Mo.Has(l, two, c, t, vs, bs)),
    Gc.And(Gc.Alt({S.Link(u, two, Gr.U(En.Last(c))) == S.Link(v, two, Gr.U(En.Last(c))) : Mu()}, Gc.Le(9n, c)), Gc.And(Sc.Buffer.same(u, bs, 1), Gc.And({Lv.Eval(Mo.First(), 0, vs, u) == Some{t} : Mu()}, {Lv.Eval(Mo.First(), 0, vs, v) == Some{t} : Mu()})))))

# ws, cs: the end
def Runs(+l: Nat, +two: Nat, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +ws: Vs(), +cs: Bs()) -> Data:
  Hp.Ex(La.Two, p => Hp.Ex(Ta.Gave, g => Hp.Ex(Vs(), zs => Gc.And(Gc.And(Gc.And(St.There(La.Puts(p, t), v), St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v))), Gc.And(St.There(La.Puts(p, t), u), St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), u)))),
    Gc.And(Ta.Within(g, i, Ed.Lk(two)), Gc.And(La.Sets(La.Late.vars(), vs, zs), Gc.And(Sc.View(Ed.Last(p, g, t, i, v), cs, Ko.Start(l, two), Ko.Size(two)), Gc.And(Lv.Ran(Lc.Quiet.code(), 0, vs, u, ws, Ed.Last(p, g, t, i, u)), Lv.Ran(Lc.Quiet.code(), 0, vs, v, ws, Ed.Last(p, g, t, i, v))))))))))

# The last entry is no offer
# --------------------------

def older.zero(+us: Vs(), +u: Bs(), +c: Nat, +f: Nat, +hc: Tw.Is(us, G.Ent(), Gr.U(c)), +hf: Tw.Is(us, G.Fc(), Gr.U(f)), +lc: Gc.Le(c, 24n), +lf: Gc.Le(f, 8n), +g: Gc.Le(9n, c)) -> {Lv.Eval(Tw.Older(), 0, us, u) == Some{0} : Mu()}:
  +ne = {Pp.other.word(c, f, Nu.fits.le(Nm.n32(), c, 24n, lc, {==}), Nu.fits.le(Nm.n32(), f, 8n, lf, {==}), Be.ne.less(f, c, K.le.trans(1n+f, 9n, c, lf, g))) : {U32.is_eq(Gr.U(c), Gr.U(f)) == False{} : Bool}}
  Lv.bind(U32, U32, Me.At(U32, us, G.Ent(), 0), +a => Maybe.bind(&2, U32, U32, Me.At(U32, us, G.Fc(), 0), b => Some{Me.Bit(U32.is_eq(a, b))}), Gr.U(c), Some{0}, hc,
    Lv.bind(U32, U32, Me.At(U32, us, G.Fc(), 0), b => Some{Me.Bit(U32.is_eq(Gr.U(c), b))}, Gr.U(f), Some{0}, hf, (%Equal.sym(Bool, U32.is_eq(Gr.U(c), Gr.U(f)), False{}, ne) : {Some{Me.Bit(_)} == Some{0} : Mu()}; {==})))

# the variable has the same number before the last part
def fc.back(+n: U32, +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +x: U32, +rm: Le.Room(us), +r: Lv.Ran(Pe.Behind(), n, us, ds, ws, cs), +h: Tw.Is(ws, G.Fc(), x)) -> Tw.Is(us, G.Fc(), x):
  +y = T.D(us, G.Fc())
  +a = {T.held(us, G.Fc(), rm, {==}) : Tw.Is(us, G.Fc(), y)}
  %Tw.same(Me.At(U32, ws, G.Fc(), 0), y, x, Lv.after(Pe.Behind(), Lv.Fact.exp{G.V(G.Fc()), n, ds, Some{y}}, n, us, ds, ws, cs, {==}, r, a), h) : Tw.Is(us, G.Fc(), _)
  a

def alt(+two: Nat, +us: Vs(), +v: Bs(), +u: Bs(), +c: Nat, +f: Nat, +hc: Tw.Is(us, G.Ent(), Gr.U(c)), +hf: Tw.Is(us, G.Fc(), Gr.U(f)), +lc: Gc.Le(c, 24n), +lf: Gc.Le(f, 8n), a: Gc.Alt({S.Link(u, two, Gr.U(En.Last(c))) == S.Link(v, two, Gr.U(En.Last(c))) : Mu()}, Gc.Le(9n, c))) ->
  Gc.Alt({S.Link(u, two, Gr.U(En.Last(c))) == S.Link(v, two, Gr.U(En.Last(c))) : Mu()}, {Lv.Eval(Tw.Older(), 0, us, u) == Some{0} : Mu()}):
  match a:
    case Inl{e}:
      Inl{e}
    case Inr{+g}:
      Inr{older.zero(us, u, c, f, hc, hf, lc, lf, g)}

# The run
# -------

def close(+l: Nat, +two: Nat, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +p: La.Two, +g: Ta.Gave, +f32: {Nu.fits(Nm.n32(), Sl.Slice.size(two)) == True{} : Bool}, +sv: So.Sized(two, v), +su: So.Sized(two, u), +b: Sc.Based(us, Ko.Start(l, two)),
  +w: Sc.View(St.After(La.Puts(p, t), v), ds, Ko.Start(l, two), Ko.Size(two)), +tv: St.There(La.Puts(p, t), v), +tu: St.There(La.Puts(p, t), u), +se: La.Sets(La.Late.vars(), vs, us), +r: Lv.Ran(Pe.Behind(), Gr.U(l), us, ds, ws, cs), +ru: Lv.Ran(G.Top.late(), 0, Mo.Bare(vs), u, us, St.After(La.Puts(p, t), u)), +rv: Lv.Ran(G.Top.late(), 0, Mo.Bare(vs), v, us, St.After(La.Puts(p, t), v)), +li: Ta.Within(g, i, Ed.Lk(two)),
  f1: Ta.Goes(Ta.End.code(), us, ws, g, Gr.U(i)), f2: Ta.Goes(Ta.End.code(), us, ws, g, Gr.U(i))) -> Runs(l, two, t, i, vs, v, u, ws, cs):
  +v1 = {St.After(La.Puts(p, t), v) : Bs()}
  +u1 = {St.After(La.Puts(p, t), u) : Bs()}
  +gv = {Qu.values(g, two, St.After(La.Puts(p, t), v), i, Qu.sized.after(two, La.Puts(p, t), v, tv, sv), li) : St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v))}
  +gu = {Qu.values(g, two, St.After(La.Puts(p, t), u), i, Qu.sized.after(two, La.Puts(p, t), u, tu, su), li) : St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), u))}
  +fv = {f1(v1)(gv) : Lv.Ran(Ta.End.code(), 0, us, v1, ws, Ed.Last(p, g, t, i, v))}
  (p, (g, (us, (((tv, gv), (tu, gu)), (li, (se, (Qu.view.is(Ta.End.code(), Gr.U(l), us, ds, ws, cs, Ed.Last(p, g, t, i, v), Ko.Start(l, two), Ko.Size(two), r, V.does(Ta.End.code(), Gr.U(l), us, v1, ds, ws, Ed.Last(p, g, t, i, v), Ko.Start(l, two), Ko.Size(two), {==}, (f32, (b, w)), fv)),
    (Ag.seq(Lc.Clear.code(), Lc.Tail.code(), vs, u, Ag.cleared(vs), u, ws, Ed.Last(p, g, t, i, u), {==}, Ag.seq(G.Top.late(), Ta.End.code(), Ag.cleared(vs), u, us, u1, ws, Ed.Last(p, g, t, i, u), ru, f2(u1)(gu))), Ag.seq(Lc.Clear.code(), Lc.Tail.code(), vs, v, Ag.cleared(vs), v, ws, Ed.Last(p, g, t, i, v), {==}, Ag.seq(G.Top.late(), Ta.End.code(), Ag.cleared(vs), v, us, v1, ws, Ed.Last(p, g, t, i, v), rv, fv))))))))))

def ends(+l: Nat, +two: Nat, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +p: La.Two, +rm: Le.Room(vs), +sv: So.Sized(two, v), +su: So.Sized(two, u), +sees: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +tb: St.There(La.Puts(p, t), bs), +ed: {ds == St.After(La.Puts(p, t), bs) : Bs()}, +tu: St.There(La.Puts(p, t), u),
  +se: La.Sets(La.Late.vars(), vs, us), +r: Lv.Ran(Pe.Behind(), Gr.U(l), us, ds, ws, cs), +ru: Lv.Ran(G.Top.late(), 0, Mo.Bare(vs), u, us, St.After(La.Puts(p, t), u)), +rv: Lv.Ran(G.Top.late(), 0, Mo.Bare(vs), v, us, St.After(La.Puts(p, t), v)), h: Ta.Ends(Ta.End.code(), us, ws, Gr.U(i), i, Ed.Lk(two))) -> Runs(l, two, t, i, vs, v, u, ws, cs):
  match sees h:
    case Tuple{+f32, Tuple{+b, +w}} Tuple{+g, Tuple{+li, Tuple{f1, f2}}}:
      +tv = {Qu.there.both(p, t, v, bs, Qu.one.of(v, bs, Ko.Start(l, two), Ko.Size(two), w), tb) : St.There(La.Puts(p, t), v)}
      +w1 = {(%Equal.sym(Bs(), ds, St.After(La.Puts(p, t), bs), ed) : Sc.View(St.After(La.Puts(p, t), v), _, Ko.Start(l, two), Ko.Size(two)); Qu.after(La.Puts(p, t), v, bs, Ko.Start(l, two), Ko.Size(two), tv, tb, Qu.none(p, t), w)) : Sc.View(St.After(La.Puts(p, t), v), ds, Ko.Start(l, two), Ko.Size(two))}
      close(l, two, t, i, vs, v, u, bs, us, ds, ws, cs, p, g, f32, sv, su, Qu.stays(La.Late.vars(), vs, us, G.Base(), Ko.Start(l, two), rm, {==}, se, b), w1, tv, tu, se, r, ru, rv, li, f1, f2)

def late.join(+l: Nat, +two: Nat, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +rm: Le.Room(vs), +sv: So.Sized(two, v), +su: So.Sized(two, u), +sees: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +a: Ta.Aim(vs, Gr.U(i), i, Ed.Lk(two)), +r: Lv.Ran(Pe.Behind(), Gr.U(l), us, ds, ws, cs),
  h: Mo.Late(t, vs, bs, us, ds, v, u)) -> Runs(l, two, t, i, vs, v, u, ws, cs):
  match h:
    case (+p, ((+tb, +ed), (+se, ((+tu, +ru), (_, +rv))))):
      ends(l, two, t, i, vs, v, u, bs, us, ds, ws, cs, p, rm, sv, su, sees, tb, ed, tu, se, r, ru, rv,
        Ta.tail(Gr.U(l), us, ds, ws, cs, Gr.U(i), i, Ed.Lk(two), Qu.room(La.Late.vars(), vs, us, rm, se), Qu.aim(vs, us, Gr.U(i), i, Ed.Lk(two), rm, se, a), r))

def ent.of(+l: Nat, +two: Nat, +c: Nat, +t: U32, +vs: Vs(), +bs: Bs(), h: Mo.Has(l, two, c, t, vs, bs)) -> Tw.Is(vs, G.Ent(), Gr.U(c)):
  match h:
    case ((e, _), _):
      e

def view.of(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), h: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two))) -> S.View.of(bs, l, two, v):
  match h:
    case (_, (_, w)):
      w

def late.of(+l: Nat, +two: Nat, +c: Nat, +f: Nat, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), +rm: Le.Room(vs), +a: Ta.Aim(vs, Gr.U(i), i, Ed.Lk(two)), +hf: Tw.Is(ws, G.Fc(), Gr.U(f)), +lf: Gc.Le(f, 8n), +nr: Near(l, two, c, t, vs, v, u, bs),
  +r1: Lv.Ran(Pe.Late(), Gr.U(l), Mo.Bare(vs), bs, us, ds), +r2: Lv.Ran(Pe.Behind(), Gr.U(l), us, ds, ws, cs), h: La.Late(t, vs, bs, us, ds)) -> Runs(l, two, t, i, vs, v, u, ws, cs):
  match nr h:
    case Tuple{Tuple{Tuple{+sm, +lc}, Tuple{+sv, +su}}, Tuple{Tuple{+sees, +ha}, Tuple{+al, Tuple{+e1, Tuple{+ef, +ev}}}}} Tuple{_, +se}:
      +hc = {ent.of(l, two, c, t, vs, bs, ha) : Tw.Is(vs, G.Ent(), Gr.U(c))}
      +hu = {Qu.stays(La.Late.vars(), vs, us, G.Ent(), Gr.U(c), rm, {==}, se, hc) : Tw.Is(us, G.Ent(), Gr.U(c))}
      +fu = {fc.back(Gr.U(l), us, ds, ws, cs, Gr.U(f), Qu.room(La.Late.vars(), vs, us, rm, se), r2, hf) : Tw.Is(us, G.Fc(), Gr.U(f))}
      +e0 = {Qu.one.of(v, bs, Ko.Start(l, two), Ko.Size(two), view.of(l, two, vs, v, bs, sees)) : Sc.Buffer.same(v, bs, 1)}
      late.join(l, two, t, i, vs, v, u, bs, us, ds, ws, cs, rm, sv, su, sees, a, r2, Mo.late(l, two, c, t, vs, bs, us, ds, v, u, ha, ((sm, lc), (view.of(l, two, vs, v, bs, sees), (alt(two, us, v, u, c, f, hu, fu, lc, lf, al), (e1, ef)))), ((sm, lc), (view.of(l, two, vs, v, bs, sees), (Inl{{==}}, (e0, ev)))), r1))

def first.of(+l: Nat, +two: Nat, +c: Nat, +t: U32, +vs: Vs(), +v: Bs(), +u: Bs(), +bs: Bs(), h: Near(l, two, c, t, vs, v, u, bs)) -> {Lv.Eval(Tw.First(), Gr.U(l), vs, bs) == Some{t} : Mu()}:
  match h:
    case (_, ((_, (_, (_, e))), _)):
      e

def parts(+l: Nat, +two: Nat, +c: Nat, +f: Nat, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +rm: Le.Room(vs), +a: Ta.Aim(vs, Gr.U(i), i, Ed.Lk(two)), +hf: Tw.Is(ws, G.Fc(), Gr.U(f)), +lf: Gc.Le(f, 8n), +nr: Near(l, two, c, t, vs, v, u, bs), p: Pe.Parts(Gr.U(l), vs, bs, ws, cs)) -> Runs(l, two, t, i, vs, v, u, ws, cs):
  match p:
    case (+us, (+ds, (+r1, +r2))):
      late.of(l, two, c, f, t, i, vs, v, u, bs, us, ds, ws, cs, rm, a, hf, lf, nr, r1, r2, La.late(t, Gr.U(l), vs, bs, us, ds, first.of(l, two, c, t, vs, v, u, bs, nr), r1))

# LEMMA. c: the entries, f: where the offers end, t: the first word of the memory of the lane, i: the first word of the values
def runs(+l: Nat, +two: Nat, +c: Nat, +f: Nat, +t: U32, +i: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +rm: Le.Room(vs), +a: Ta.Aim(vs, Gr.U(i), i, Ed.Lk(two)), +hf: Tw.Is(ws, G.Fc(), Gr.U(f)), +lf: Gc.Le(f, 8n), +nr: Near(l, two, c, t, vs, v, u, bs), r: Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs)) -> Runs(l, two, t, i, vs, v, u, ws, cs):
  parts(l, two, c, f, t, i, vs, v, u, bs, ws, cs, rm, a, hf, lf, nr, Pe.parts(Gr.U(l), vs, bs, ws, cs, r))
