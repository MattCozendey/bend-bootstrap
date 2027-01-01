# The end of a pass and the save, without and with the link full or short
# =======================================================================
#
# Two runs from the buffers bs of a lane that is at the start of a call. One ends the pass and saves. The other writes the link full or short first (Due.code of ./lanes_lane_call.bend, without room). LEMMA pair: both runs are there, and what the lane saves in the second is what
# it saves in the first, with this link.

import Base
import ../../../../Shared/proofs/kit.bend as K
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
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_ends.bend as En
import ./lanes_known_on.bend as Ko
import ./lanes_on_view.bend as V
import ./lanes_saves_on.bend as So
import ./lanes_steps.bend as T
import ./lanes_jumps.bend as J
import ./lanes_turn_keeps.bend as Tk
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta
import ./lanes_shows_quiet.bend as Qu
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_runs.bend as Ru
import ./lanes_shows_word.bend as Wd
import ./lanes_shows_again.bend as Ag
import ./lanes_shows_near.bend as Nr
import ./lanes_told_sim.bend as R
import ./lanes_shows_count.bend as Cu
import ../../Machine/proofs/pass_end.bend as Pe

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

# Runs
# ----

def does.seq(+a: Sh.Code, +d: Sh.Code, +n: U32, +vs: Vs(), +bs: Bs(), +us: Vs(), +ds: Bs(), +ws: Vs(), +cs: Bs(), ha: {L.Does(a, n, Me.St{vs, bs}) == Some{Me.St{us, ds}} : Ms()}, hd: {L.Does(d, n, Me.St{us, ds}) == Some{Me.St{ws, cs}} : Ms()}) -> {L.Does(G.Seq(a, d), n, Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}:
  Equal.trans(Ms(), L.Does(G.Seq(a, d), n, Me.St{vs, bs}), L.Does(d, n, Me.St{us, ds}), Some{Me.St{ws, cs}}, Le.seq(G.Group.slice(a), G.Group.slice(d), n, vs, bs, us, ds, ha), hd)

# what the lane saves
def Saved(+c: Sh.Code, +l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +m: Bs(), +cs: Bs(), +us: Bs()) -> Data:
  Gc.And(Tk.Turn(G.Seq(c, L.Save.code()), Gr.U(l), vs, v, bs, So.Out.vars(two, ws, m), So.Out(two, ws, m), us, Ko.Start(l, two), Ko.Size(two)),
    Gc.And({L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{So.Out.vars(two, ws, m), us}} : Ms()}, S.View.of(us, l, two, So.Out(two, ws, m))))

# m: what it sees when the pass is over
def saved.of(+c: Sh.Code, +l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +m: Bs(), +cs: Bs(), +ok: {Sc.Code.is_local(G.Seq(c, L.Save.code())) == True{} : Bool}, +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +rv: J.Runs(c, vs, v, ws, m), +r: {L.Does(c, Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +q: So.Quiet(two, ws, m, 0),
  h: V.Ended(L.Save.code(), Gr.U(l), ws, cs, So.Out.vars(two, ws, m), So.Out(two, ws, m), Ko.Start(l, two), Ko.Size(two))) -> Hp.Ex(Bs(), us => Saved(c, l, two, vs, v, bs, ws, m, cs, us)):
  match h:
    case (+us, (+e, (_, (_, w)))):
      (us, ((ok, (se, (Ag.seq(c, L.Save.code(), vs, v, ws, m, So.Out.vars(two, ws, m), So.Out(two, ws, m), rv, So.runs(two, ws, m, 0, q)), does.seq(c, L.Save.code(), Gr.U(l), vs, bs, ws, cs, So.Out.vars(two, ws, m), us, r, e)))), (e, w)))

def saved(+c: Sh.Code, +l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +m: Bs(), +cs: Bs(), +ok: {Sc.Code.is_local(G.Seq(c, L.Save.code())) == True{} : Bool}, +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +rv: J.Runs(c, vs, v, ws, m), +r: {L.Does(c, Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +q: So.Quiet(two, ws, m, 0),
  +sm: V.Sees(ws, m, cs, Ko.Start(l, two), Ko.Size(two))) -> Hp.Ex(Bs(), us => Saved(c, l, two, vs, v, bs, ws, m, cs, us)):
  saved.of(c, l, two, vs, v, bs, ws, m, cs, ok, se, rv, r, q, So.saves(two, Gr.U(l), ws, m, cs, Ko.Start(l, two), 0, q, sm))

# the save is the one that is known
def saved.is(+c: Sh.Code, +l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +m: Bs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, h: Hp.Ex(Bs(), z => Saved(c, l, two, vs, v, bs, ws, m, cs, z))) -> Saved(c, l, two, vs, v, bs, ws, m, cs, us):
  match h:
    case (+ds, (t, (+e, w))):
      +q = {Equal.cong(Me.St, Bs(), z => C.St.bs(z), Me.St{So.Out.vars(two, ws, m), ds}, Me.St{xs, us}, K.some.inj(Me.St, Me.St{So.Out.vars(two, ws, m), ds}, Me.St{xs, us}, Equal.trans(Ms(), Some{Me.St{So.Out.vars(two, ws, m), ds}}, L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}), Some{Me.St{xs, us}},
        Equal.sym(Ms(), L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}), Some{Me.St{So.Out.vars(two, ws, m), ds}}, e), rs))) : {ds == us : Bs()}}
      %q : Saved(c, l, two, vs, v, bs, ws, m, cs, _)
      (t, (e, w))

# What the save asks
# ------------------

def last.quiet(+two: Nat, +ws: Vs(), +t: U32, +i: Nat, +p: La.Two, +g: Ta.Gave, +v: Bs(), +sm: Sw.Small(two), +sz: So.Sized(two, v), +rw: Le.Room(ws), +fw: Tw.Is(ws, G.Fail(), 0), +hr: Tw.Is(ws, G.Rel(), Gr.U(Ed.Lk(two))), +lo: Gc.Le(64n, i), +wi: Ta.Within(g, i, Ed.Lk(two)), +s0: S.Control.is(v, 0, 0), +tp: St.There(La.Puts(p, t), v), +tg: St.There(Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v))) ->
  So.Quiet(two, ws, Ed.Last(p, g, t, i, v), 0):
  (_, +f30) = sm
  +s1 = {Qu.sized.after(two, La.Puts(p, t), v, tp, sz) : So.Sized(two, St.After(La.Puts(p, t), v))}
  +s2 = {Qu.sized.after(two, Ta.Gives(g, Gr.U(i)), St.After(La.Puts(p, t), v), tg, s1) : So.Sized(two, Ed.Last(p, g, t, i, v))}
  +z0 = {Equal.trans(Mu(), Me.Read(Ed.Last(p, g, t, i, v), 0, 0), Me.Read(v, 0, 0), Some{0}, Ed.stays(p, g, t, i, v, 0n, Ed.Lk(two), lo, {==}, Ed.fits.links(two, f30), Inl{{==}}, tp, tg, wi), s0) : S.Control.is(Ed.Last(p, g, t, i, v), 0, 0)}
  ((rw, s2), ((fw, hr), (z0, {==})))

def out.sized(+two: Nat, +ws: Vs(), +m: Bs(), q: So.Quiet(two, ws, m, 0)) -> So.Sized(two, So.Out(two, ws, m)):
  ((_, +s), _) = q
  Qu.sized.after(two, So.Puts(two, ws, m), m, So.there(two, ws, m, s), s)

# The two runs
# ------------

# d: what writes the link. ds: behind it, es: the end of the pass then, fs: what it saves then
def Double(+d: Sh.Code, +l: Nat, +two: Nat, +j: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs(), +y: Bs(), +xs: Vs(), +zs: Vs(), +ds: Bs(), +es: Bs(), +fs: Bs()) -> Data:
  Gc.And(Gc.And(So.Sized(two, y), Tk.Turn(d, Gr.U(l), vs, v, bs, vs, Wd.Told(two, j, 1, v), ds, Ko.Start(l, two), Ko.Size(two))),
    Gc.And(Gc.And({L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, ds}) == Some{Me.St{ws, es}} : Ms()}, {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, es}) == Some{Me.St{zs, fs}} : Ms()}),
      Gc.And(Gc.And(Tk.Turn(G.Seq(Lc.Quiet.code(), L.Save.code()), Gr.U(l), vs, v, bs, xs, y, us, Ko.Start(l, two), Ko.Size(two)), Tk.Turn(G.Seq(G.Seq(d, Lc.Quiet.code()), L.Save.code()), Gr.U(l), vs, v, bs, zs, Wd.Told(two, j, 1, y), fs, Ko.Start(l, two), Ko.Size(two))),
        Gc.And(Gc.And(S.View.of(us, l, two, y), S.View.of(fs, l, two, Wd.Told(two, j, 1, y))), Gc.And(S.View.of(bs, l, two, v), S.View.of(ds, l, two, Wd.Told(two, j, 1, v)))))))

def Doubles(+d: Sh.Code, +l: Nat, +two: Nat, +j: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs()) -> Data:
  Hp.Ex(Bs(), y => Hp.Ex(Vs(), xs => Hp.Ex(Vs(), zs => Hp.Ex(Bs(), ds => Hp.Ex(Bs(), es => Hp.Ex(Bs(), fs => Double(d, l, two, j, vs, v, bs, ws, us, y, xs, zs, ds, es, fs)))))))

def pair.close(+d: Sh.Code, +l: Nat, +two: Nat, +j: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs(), +cs: Bs(), +m: Bs(), +m2: Bs(), +ds: Bs(), +es: Bs(), +sy: So.Sized(two, So.Out(two, ws, m)), +eo: {So.Out(two, ws, m2) == Wd.Told(two, j, 1, So.Out(two, ws, m)) : Bs()}, +td: Tk.Turn(d, Gr.U(l), vs, v, bs, vs, Wd.Told(two, j, 1, v), ds, Ko.Start(l, two), Ko.Size(two)),
  +re: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, ds}) == Some{Me.St{ws, es}} : Ms()}, +w1: S.View.of(bs, l, two, v), +w2: S.View.of(ds, l, two, Wd.Told(two, j, 1, v)), a: Saved(Lc.Quiet.code(), l, two, vs, v, bs, ws, m, cs, us), b: Hp.Ex(Bs(), fs => Saved(G.Seq(d, Lc.Quiet.code()), l, two, vs, v, bs, ws, m2, es, fs))) -> Doubles(d, l, two, j, vs, v, bs, ws, us):
  match a b:
    case Tuple{t1, Tuple{_, v1}} Tuple{+fs, Tuple{t2, Tuple{e2, v2}}}:
      (So.Out(two, ws, m), (So.Out.vars(two, ws, m), (So.Out.vars(two, ws, m2), (ds, (es, (fs, ((sy, td), ((re, e2), ((t1, (%eo : Tk.Turn(G.Seq(G.Seq(d, Lc.Quiet.code()), L.Save.code()), Gr.U(l), vs, v, bs, So.Out.vars(two, ws, m2), _, fs, Ko.Start(l, two), Ko.Size(two)); t2)),
        ((v1, (%eo : S.View.of(fs, l, two, _); v2)), (w1, w2)))))))))))

def pair.end(+d: Sh.Code, +l: Nat, +two: Nat, +j: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs(), +cs: Bs(), +xs: Vs(), +m: Bs(), +m2: Bs(), +ds: Bs(), +ok: {Sc.Code.is_local(G.Seq(G.Seq(d, Lc.Quiet.code()), L.Save.code())) == True{} : Bool}, +eo: {So.Out(two, ws, m2) == Wd.Told(two, j, 1, So.Out(two, ws, m)) : Bs()}, +td: Tk.Turn(d, Gr.U(l), vs, v, bs, vs, Wd.Told(two, j, 1, v), ds, Ko.Start(l, two), Ko.Size(two)),
  +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +sd: V.Sees(vs, Wd.Told(two, j, 1, v), ds, Ko.Start(l, two), Ko.Size(two)), +r: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, +sm: V.Sees(ws, m, cs, Ko.Start(l, two), Ko.Size(two)),
  +q1: So.Quiet(two, ws, m, 0), +q2: So.Quiet(two, ws, m2, 0), +ru: J.Runs(Lc.Quiet.code(), vs, Wd.Told(two, j, 1, v), ws, m2), +rv: J.Runs(Lc.Quiet.code(), vs, v, ws, m), h: V.Ended(Lc.Quiet.code(), Gr.U(l), vs, ds, ws, m2, Ko.Start(l, two), Ko.Size(two))) -> Doubles(d, l, two, j, vs, v, bs, ws, us):
  match td h:
    case Tuple{_, Tuple{_, Tuple{+rd, +ed}}} Tuple{+es, Tuple{+re, +s2}}:
      +u = {Wd.Told(two, j, 1, v) : Bs()}
      pair.close(d, l, two, j, vs, v, bs, ws, us, cs, m, m2, ds, es, out.sized(two, ws, m, q1), eo, td, re, Ru.view.of(l, two, vs, v, bs, se), Ru.view.of(l, two, vs, u, ds, sd),
        saved.is(Lc.Quiet.code(), l, two, vs, v, bs, ws, m, cs, xs, us, rs, saved(Lc.Quiet.code(), l, two, vs, v, bs, ws, m, cs, {==}, se, rv, r, q1, sm)),
        saved(G.Seq(d, Lc.Quiet.code()), l, two, vs, v, bs, ws, m2, es, ok, se, Ag.seq(d, Lc.Quiet.code(), vs, v, vs, u, ws, m2, rd, ru), does.seq(d, Lc.Quiet.code(), Gr.U(l), vs, bs, vs, ds, ws, es, ed, re), q2, s2))

def pair.does(+d: Sh.Code, +l: Nat, +two: Nat, +j: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs(), +cs: Bs(), +xs: Vs(), +m: Bs(), +m2: Bs(), +ld: {Sc.Code.is_local(d) == True{} : Bool}, +ok: {Sc.Code.is_local(G.Seq(G.Seq(d, Lc.Quiet.code()), L.Save.code())) == True{} : Bool}, +eo: {So.Out(two, ws, m2) == Wd.Told(two, j, 1, So.Out(two, ws, m)) : Bs()}, +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)),
  +r: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, +sm: V.Sees(ws, m, cs, Ko.Start(l, two), Ko.Size(two)), +q1: So.Quiet(two, ws, m, 0), +q2: So.Quiet(two, ws, m2, 0), +rd: J.Runs(d, vs, v, vs, Wd.Told(two, j, 1, v)),
  +ru: J.Runs(Lc.Quiet.code(), vs, Wd.Told(two, j, 1, v), ws, m2), +rv: J.Runs(Lc.Quiet.code(), vs, v, ws, m), h: V.Ended(d, Gr.U(l), vs, bs, vs, Wd.Told(two, j, 1, v), Ko.Start(l, two), Ko.Size(two))) -> Doubles(d, l, two, j, vs, v, bs, ws, us):
  match h:
    case Tuple{+ds, Tuple{+ed, +sd}}:
      pair.end(d, l, two, j, vs, v, bs, ws, us, cs, xs, m, m2, ds, ok, eo, (ld, (se, (rd, ed))), se, sd, r, rs, sm, q1, q2, ru, rv, V.does(Lc.Quiet.code(), Gr.U(l), vs, Wd.Told(two, j, 1, v), ds, ws, m2, Ko.Start(l, two), Ko.Size(two), {==}, sd, ru))

def pair.runs(+d: Sh.Code, +l: Nat, +two: Nat, +b: Nat, +j: Nat, +f: Nat, +i: Nat, +t: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +tj: Wd.Tells(j), +ld: {Sc.Code.is_local(d) == True{} : Bool}, +ok: {Sc.Code.is_local(G.Seq(G.Seq(d, Lc.Quiet.code()), L.Save.code())) == True{} : Bool}, +hf: {T.D(ws, G.Fc()) == Gr.U(f) : U32}, +lf: Gc.Le(f, 8n), +rw: Le.Room(ws), +fw: Tw.Is(ws, G.Fail(), 0), +pw: Gc.And(Tw.Is(ws, G.Base(), Gr.U(En.At(l, two))), Tw.Is(ws, G.Rel(), Gr.U(Ed.Lk(two)))),
  +r: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, +rd: J.Runs(d, vs, v, vs, Wd.Told(two, j, 1, v)), h: Ed.Here(l, two, b, vs, bs, v, i, t), k: Ru.Runs(l, two, t, i, vs, v, Wd.Told(two, j, 1, v), ws, cs)) -> Doubles(d, l, two, j, vs, v, bs, ws, us):
  match pw h k:
    case Tuple{+hb, +hr} Tuple{Tuple{+se, Tuple{+sz, Tuple{+f32, +f30}}}, Tuple{_, Tuple{Tuple{+lo, _}, Tuple{+s0, _}}}} Tuple{+p, Tuple{+g, Tuple{+zs, Tuple{Tuple{Tuple{+tp, +tg}, Tuple{+tq, +th}}, Tuple{+wi, Tuple{_, Tuple{+vw, Tuple{+ru, +rv}}}}}}}}:
      +u = {Wd.Told(two, j, 1, v) : Bs()}
      +sm = {(f32, f30) : Sw.Small(two)}
      +z0 = {R.control(two, v, u, 0n, 0, Nr.sim(two, j, v, tj, sm, sz), {==}, R.low.of(two, 0n, {==}), s0) : S.Control.is(u, 0, 0)}
      pair.does(d, l, two, j, vs, v, bs, ws, us, cs, xs, Ed.Last(p, g, t, i, v), Ed.Last(p, g, t, i, u), ld, ok, Wd.out(two, ws, p, g, t, i, v, j, 1, f, hf, lf, f30, sz, tj, lo, wi, tp, tg), se, r, rs, (f32, (hb, vw)),
        last.quiet(two, ws, t, i, p, g, v, sm, sz, rw, fw, hr, lo, wi, s0, tp, tg), last.quiet(two, ws, t, i, p, g, u, sm, Nr.sized(two, j, v, tj, sz), rw, fw, hr, lo, wi, z0, tq, th), rd, ru, rv, V.does(d, Gr.U(l), vs, v, bs, vs, u, Ko.Start(l, two), Ko.Size(two), ld, se, rd))

# LEMMA. c: how many frames the lane watches
def pair(+d: Sh.Code, +l: Nat, +two: Nat, +b: Nat, +j: Nat, +c: Nat, +i: Nat, +t: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +us: Bs(), +tj: Wd.Tells(j), +ld: {Sc.Code.is_local(d) == True{} : Bool}, +ok: {Sc.Code.is_local(G.Seq(G.Seq(d, Lc.Quiet.code()), L.Save.code())) == True{} : Bool}, fc: Cu.Few(ws), +e: En.Ended(l, two, b, vs, bs, ws, cs), +fa: Tw.Is(vs, G.Fail(), 0),
  +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +r: {L.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {L.Does(L.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{xs, us}} : Ms()}, +rd: J.Runs(d, vs, v, vs, Wd.Told(two, j, 1, v)), +h: Ed.Here(l, two, b, vs, bs, v, i, t)) -> Doubles(d, l, two, j, vs, v, bs, ws, us):
  match fc e h:
    case Tuple{+f, Tuple{+hf, Tuple{+ff, +lf}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, +rn}}}} Tuple{_, Tuple{Tuple{+rm, _}, Tuple{Tuple{_, +ai}, _}}}:
      pair.runs(d, l, two, b, j, f, i, t, vs, v, bs, ws, cs, xs, us, tj, ld, ok, hf, lf, Pe.room(Pe.End(), Gr.U(l), vs, bs, ws, cs, rm, rn), En.var.after(l, two, b, vs, bs, ws, cs, G.Fail(), 0, e, {==}, fa), Ed.placed.base(l, two, b, ws, En.placed.after(l, two, b, vs, bs, ws, cs, e)), r, rs, rd, h,
        Ru.runs(l, two, c, f, t, i, vs, v, Wd.Told(two, j, 1, v), bs, ws, cs, rm, ai, ff, lf, Nr.near(l, two, b, c, j, t, i, vs, v, bs, tj, he, lc, h), rn))
