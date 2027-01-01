# What a pass in a call comes to
# ==============================
#
# Done: what the pass of a lane did, said of the slice from which it runs (./lanes_inside_ahead.bend) and of its variables. LEMMA ran: with the state before it, this is Ran of ./lanes_inside_step.bend: the lane works on, what it saves is the same but for its own
# places, its task stands, and the first lane has fewer turns left.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/areas.bend as Ar
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_went.bend as We
import ./lanes_rest.bend as Re
import ./lanes_steps.bend as Ts
import ./lanes_jumps.bend as J
import ./lanes_beside.bend as Bd
import ./lanes_known_on.bend as Ko
import ./lanes_knows_on.bend as Kn
import ./lanes_sizes_on.bend as Sz
import ./lanes_saves_on.bend as So
import ./lanes_end_facts.bend as Ef
import ./lanes_end_vars.bend as Ev
import ./lanes_turn_last.bend as Tl
import ./lanes_lane_vars.bend as Lv
import ./lanes_lane_call.bend as Lc
import ./lanes_rest_all.bend as Al
import ./lanes_noted_left.bend as Nl
import ./lanes_quits_on.bend as Qo
import ./lanes_quits_saves.bend as Qs
import ./lanes_inside_law.bend as I
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_lens.bend as Le
import ./lanes_inside_on.bend as On
import ./lanes_inside_open.bend as Op
import ./lanes_inside_own.bend as Ow
import ./lanes_inside_count.bend as Co
import ./lanes_inside_links.bend as Il
import ./lanes_inside_phase.bend as Ph
import ./lanes_inside_works.bend as Wk
import ./lanes_inside_view.bend as Iv
import ./lanes_inside_save.bend as Sv
import ./lanes_inside_lost.bend as Lo
import ./lanes_inside_kept.bend as Ky
import ./lanes_inside_step.bend as St
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_next_call.bend as Nc

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# The pass
# --------

# the pass itself, on the slices v and w, and the variables js that it writes
def Steps(+h: L.Here, +g: N.Prog, +x: Me.St, +y: Me.St, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs()) -> Data:
  Gc.And(Gc.And(Ko.Passed(L.Here.l(h), N.Prog.two(g), C.St.vs(x), C.St.bs(x), C.St.vs(y), C.St.bs(y), v, w), Gc.And(L.Pass(L.Here.n(h), x, y), Wk.After(C.St.vs(y), w))), Gc.And(J.Sets(C.St.vs(x), C.St.vs(y), js), Gc.And(Wk.Clean(js), Il.Links(N.Prog.two(g), v, w))))

# what it leaves of the words
def Leaves(+l: Nat, +g: N.Prog, +own: Maybe<&2, S.Own>, +cs: S.Cells, +s: S.Space, +x: Me.St, +y: Me.St, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Sv.Writes(g, l, cs, v, w), Gc.And(Ky.Firm(l, N.Prog.two(g), C.St.vs(x), v, C.St.vs(y), w), Ah.Aside(l, own, s, v, w))), Gc.And(Gc.And(Ko.Reads(w, v, 0, 2), Sc.Buffer.same(w, v, 3)), Gc.And(L.Wants(l, N.Prog.two(g), y), Ky.Pages.word(l, v, w))))

# the task behind it, with the number j of the turns
def Task(+l: Nat, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +j: N.Far, +ws: Vs(), +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Records.at(es, cs), Ah.Space.is(l, cs, s)), Gc.And(Cl.Told(g, e, said, l, own, es, So.Out(N.Prog.two(g), ws, w)), Cl.Way(j, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), ws, w))))

# Small facts
# -----------

def counted(t: N.Turn, +u: Mm.Buffers, h: N.Loaded(t, u)) -> N.Counted(u):
  match t h:
    case N.Turn{N.Prog{_, _, _, _, _, _}, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{c, _}}}:
      c

def old.counted(+h: L.Here, +a: S.All, +i: N.Far, +u: Mm.Buffers, o: I.Old(h, a, i, u)) -> N.Counted(u):
  ((_, (_, (_, ld))), _) = o
  counted(I.Tn(h), u, ld)

def old.near(+h: L.Here, +a: S.All, +i: N.Far, +u: Mm.Buffers, o: I.Old(h, a, i, u)) -> We.Near(L.Here.most(h), i):
  (_, (_, (_, (n, _)))) = o
  n

# as many turns left as before, or fewer
def near(l: Nat, +most: Nat, +i: N.Far, +r: Nat, +er: {r == We.Left(most, i) : Nat}, t: Co.Turns(l, We.Left(most, i), We.Left(most, I.Next(l, i))), +n: We.Near(most, i)) -> We.Near(most, I.Next(l, i)):
  match l t:
    case 0n +t:
      K.le.trans(We.Left(most, I.Next(0n, i)), We.Left(most, i), We.Top(most), K.le.trans(We.Left(most, I.Next(0n, i)), 1n+We.Left(most, I.Next(0n, i)), We.Left(most, i), K.le.succ(We.Left(most, I.Next(0n, i)), We.Left(most, I.Next(0n, i)), K.le.refl(We.Left(most, I.Next(0n, i)))), t), n)
    case 1n+_ _:
      n

def memory(d: M.Disp, +two: Nat, +w: Nat, +u: Mm.Buffers, f: M.Fits(d, two, w, u)) -> Re.Memory.fits(u):
  match d f:
    case M.Disp{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{o, _}}}}}}}:
      Qo.fits(u, Nl.pages(u, o))

def length.of(+vs: Vs(), +ws: Vs(), +cs: Mm.Buffers, a: {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}, b: {List.length(&2, U32, vs) == 88n : Nat}) -> Tl.Long(Me.St{ws, cs}):
  Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), 88n, a, b)

def length(+h: L.Here, +x: Me.St, +ws: Vs(), +cs: Mm.Buffers, +js: Vs(), j: J.Sets(C.St.vs(x), ws, js), k: I.Works(h, x)) -> Tl.Long(Me.St{ws, cs}):
  (_, (_, ((kn, _), _))) = k
  length.of(C.St.vs(x), ws, cs, Ko.long(C.St.vs(x), ws, js, j), Lv.Known.len(h, x, kn))

def clean.fail(+js: Vs(), h: Wk.Clean(js)) -> {Bt.Numbers.has(js, G.Fail()) == False{} : Bool}:
  (_, (_, (_, n))) = h
  Wk.no.fail(js, n)

def clean.rel(+js: Vs(), h: Wk.Clean(js)) -> {Bt.Numbers.has(js, G.Rel()) == False{} : Bool}:
  (_, (_, ((_, (_, (_, (_, n)))), _))) = h
  n

def sized.in(+two: Nat, +ws: Vs(), +w: Mm.Buffers, q: So.Quiet(two, ws, w, 0)) -> So.Sized(two, w):
  ((_, sz), _) = q
  sz

# the slice behind the pass has its words
def sized.of(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), +ro: Re.Room(two), +rv: Lt.Room(vs), +j: J.Sets(vs, ws, js), +cl: Wk.Clean(js), +f0: S.Vars.has(vs, G.Fail(), 0), +hr: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +ps: Ko.Passed(l, two, vs, bs, ws, ds, v, w), +c0: S.Control.is(w, 0, 0)) -> So.Sized(two, w):
  sized.in(two, ws, w, Sv.quiet(l, two, vs, bs, ws, ds, v, w, js, ro, rv, j, clean.fail(js, cl), clean.rel(js, cl), f0, hr, ps, c0))

# LEMMA
# -----

def joined(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +ws: Vs(), +ds: Mm.Buffers, +a: S.All, +i: N.Far, +cs: S.Cells, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +w: Mm.Buffers, +js: Vs(), +z: Me.St,
  +old: I.Old(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), a, i, C.St.bs(us)), +lt: Lo.Told(g, a, cs, C.St.bs(us)), +be: I.Behind(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{ws, ds}), +tw: Ky.Two(l, N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs), ws, w, C.St.bs(us), C.St.bs(z)),
  +sv: Sv.Saved(g, l, cs, C.St.bs(us), ws, ds, w, z), +pa: L.Pass(Gr.U(l), Me.St{vs, bs}, Me.St{ws, ds}), +lv: Leaves(l, g, own, cs, s, Me.St{vs, bs}, Me.St{ws, ds}, Qs.At(l, N.Prog.two(g), bs), w), +ta: Task(l, g, e, S.Said.ids(N.All.said(a)), own, c, es, cs, s, I.Next(l, i), ws, w),
  +tn: Co.Turns(l, We.Left(most, i), We.Left(most, I.Next(l, i))), up: On.Up(l, Qs.At(l, N.Prog.two(g), bs), w)) -> St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es):
  (+rn, (+vz, +k)) = sv
  ((_, (+fi, +sd)), (_, (_, +pg))) = lv
  ((+rc, +sx), (+to, +wy)) = ta
  +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0) : L.Here}
  +two = N.Prog.two(g)
  +v = {Qs.At(l, two, bs) : Mm.Buffers}
  +u = C.St.bs(us)
  +t = C.St.bs(z)
  +sm = {Ky.same(l, g, cs, a, vs, v, ws, w, u, t, k, tw, pg, Lo.lost(g, l, a, cs, u, t, lt, k)) : Co.Same(two, a, u, t)}
  ((Me.St{ws, ds}, (z, ((((pa, be), (rn, (sm, (near(l, most, i, We.Left(most, i), {==}, tn, old.near(h, a, i, u, old)), tn)))),
    (k, (Ky.steady(l, two, vs, v, ws, w, u, t, tw, fi), (Ky.aside(l, own, cs, s, two, vs, v, ws, w, u, t, tw, sx, sd), (Ky.count(l, u, t, Ky.size(g, l, cs, u, t, 1, {==}, k), Ky.pages(l, g, cs, vs, v, ws, w, u, t, k, tw, pg), old.counted(h, a, i, u, old)),
      Cl.task(I.Next(l, i), g, e, S.Said.ids(N.All.said(a)), cs, t, l, own, c, es, s, So.Out(two, ws, w), rc, vz, to, sx, wy)))))),
    Ky.up(l, two, vs, v, ws, w, u, t, tw, up)))))

def rel(+two: Nat, +vs: Vs(), h: S.Vars.has(vs, G.Rel(), Ar.Real(Ar.Wrd{1n, 0}, Ln.Areas(Ln.Halves(two))))) -> S.Vars.has(vs, G.Rel(), Ko.Rel(two)):
  %Ev.rel(two) : S.Vars.has(vs, G.Rel(), _)
  h

def few(l: Nat, +w: Nat, a: Gc.Le(1n+l, w), b: Gc.Le(w, 64n)) -> Gc.Le(1n+l, 64n):
  K.le.trans(1n+l, w, 64n, a, b)

# what the lane works with
def Ready(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Mm.Buffers) -> Data:
  +v = Qs.At(l, two, bs)
  Gc.And(Gc.And(So.Sized(two, v), S.View.of(us, l, two, So.Out(two, vs, v))), Gc.And(Gc.And(Lt.Room(vs), S.Control.is(v, 0, 0)), Gc.And(S.Vars.has(vs, G.Fail(), 0), Gc.And(S.Vars.has(vs, G.Rel(), Ko.Rel(two)), Ko.Banked(vs)))))

def ready(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +us: Mm.Buffers, h: Iv.Lane(l, two, vs, bs, Qs.At(l, two, bs), us)) -> Ready(l, two, vs, bs, us):
  ((_, vu), ((rv, sz), (cv, (f0, (+b, (_, (_, (_, (_, (re, (_, (ba, _)))))))))))) = h
  ((sz, vu), ((rv, cv), (f0, (rel(two, vs, re), Wk.banked(b, vs, ba)))))

def saved(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +ws: Vs(), +ds: Mm.Buffers, +cs: S.Cells, +own: Maybe<&2, S.Own>, +s: S.Space, +w: Mm.Buffers, +js: Vs(), +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)),
  +rn: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{us} : Maybe<&2, Me.St>}, rd: Ready(l, N.Prog.two(g), vs, bs, C.St.bs(us)), st: Steps(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), g, Me.St{vs, bs}, Me.St{ws, ds}, Qs.At(l, N.Prog.two(g), bs), w, js), lv: Leaves(l, g, own, cs, s, Me.St{vs, bs}, Me.St{ws, ds}, Qs.At(l, N.Prog.two(g), bs), w)) ->
    Hp.Ex(Me.St, z => Sv.Saved(g, l, cs, C.St.bs(us), ws, ds, w, z)):
  ((_, _), ((+rv, +cv), (+f0, (+hr, _)))) = rd
  ((+ps, (_, (_, (+c0, _)))), (+j, (+cl, _))) = st
  ((+wr, _), _) = lv
  +two = N.Prog.two(g)
  Sv.after(g, l, cs, vs, bs, us, ws, ds, Qs.At(l, two, bs), w, js, hl, Qs.room(d, two, wd, C.St.bs(us), ft), memory(d, two, wd, C.St.bs(us), ft), rn, f0, hr, cv, rv, j, clean.fail(js, cl), clean.rel(js, cl), ps, wr, c0)

def works(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +ws: Vs(), +ds: Mm.Buffers, +cs: S.Cells, +own: Maybe<&2, S.Own>, +s: S.Space, +w: Mm.Buffers, +js: Vs(), +wl: Gc.Le(1n+l, wd), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)), +le: Gc.Le(U32.to_nat(Ts.D(vs, G.Fc())), 8n),
  rd: Ready(l, N.Prog.two(g), vs, bs, C.St.bs(us)), st: Steps(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), g, Me.St{vs, bs}, Me.St{ws, ds}, Qs.At(l, N.Prog.two(g), bs), w, js), lv: Leaves(l, g, own, cs, s, Me.St{vs, bs}, Me.St{ws, ds}, Qs.At(l, N.Prog.two(g), bs), w),
  +k: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs})) -> I.Behind(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{ws, ds}):
  ((_, _), ((+rv, _), (_, (+hr, +hb)))) = rd
  ((+ps, (+pa, +af)), (+j, (+cl, +li))) = st
  (_, (+kw, (+wn, _))) = lv
  +two = N.Prog.two(g)
  +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0) : L.Here}
  Wk.behind(h, vs, bs, ws, ds, Qs.At(l, two, bs), w, js, rv, Bd.room.sets(vs, ws, js, rv, j), length(h, Me.St{vs, bs}, ws, ds, js, j, k), j, cl, Sz.fits.of(d, two, wd, l, C.St.bs(us), wl, ft), hr, hb, le, (ps, li), kw, wn, af, pa, k)

def two.of(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +ws: Vs(), +ds: Mm.Buffers, +cs: S.Cells, +w: Mm.Buffers, +js: Vs(), +z: Me.St, +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)),
  rd: Ready(l, N.Prog.two(g), vs, bs, C.St.bs(us)), st: Steps(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), g, Me.St{vs, bs}, Me.St{ws, ds}, Qs.At(l, N.Prog.two(g), bs), w, js), sv: Sv.Saved(g, l, cs, C.St.bs(us), ws, ds, w, z)) -> Ky.Two(l, N.Prog.two(g), vs, Qs.At(l, N.Prog.two(g), bs), ws, w, C.St.bs(us), C.St.bs(z)):
  ((+sz, +vu), ((+rv, _), (+f0, (+hr, _)))) = rd
  ((+ps, (_, (_, (+c0, _)))), (+j, (+cl, _))) = st
  (_, (+vz, _)) = sv
  +two = N.Prog.two(g)
  ((sz, sized.of(l, two, vs, bs, ws, ds, Qs.At(l, two, bs), w, js, Qs.room(d, two, wd, C.St.bs(us), ft), rv, j, cl, f0, hr, ps, c0)), (vu, vz))

def pass.of(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +x: Me.St, +y: Me.St, +v: Mm.Buffers, +w: Mm.Buffers, +js: Vs(), st: Steps(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), g, x, y, v, w, js)) -> L.Pass(Gr.U(l), x, y):
  ((_, (pa, _)), _) = st
  pa

def found(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +b: S.All, +j0: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +us: Me.St, +ws: Vs(), +ds: Mm.Buffers, +a: S.All, +i: N.Far, +cs: S.Cells, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +w: Mm.Buffers, +js: Vs(),
  +wl: Gc.Le(1n+l, wd), +ft: M.Fits(d, N.Prog.two(g), wd, C.St.bs(us)), +le: Gc.Le(U32.to_nat(Ts.D(vs, G.Fc())), 8n), +k: I.Works(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}), +old: I.Old(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), a, i, C.St.bs(us)), +lt: Lo.Told(g, a, cs, C.St.bs(us)), +rd: Ready(l, N.Prog.two(g), vs, bs, C.St.bs(us)),
  +st: Steps(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), g, Me.St{vs, bs}, Me.St{ws, ds}, Qs.At(l, N.Prog.two(g), bs), w, js), +lv: Leaves(l, g, own, cs, s, Me.St{vs, bs}, Me.St{ws, ds}, Qs.At(l, N.Prog.two(g), bs), w), +ta: Task(l, g, e, S.Said.ids(N.All.said(a)), own, c, es, cs, s, I.Next(l, i), ws, w),
  +tn: Co.Turns(l, We.Left(most, i), We.Left(most, I.Next(l, i))), up: On.Up(l, Qs.At(l, N.Prog.two(g), bs), w), z: Hp.Ex(Me.St, z => Sv.Saved(g, l, cs, C.St.bs(us), ws, ds, w, z))) -> St.Ran(St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0), Me.St{vs, bs}, us, a, i, cs, own, c, es):
  (+z, +sv) = z
  joined(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, vs, bs, us, ws, ds, a, i, cs, own, c, es, s, w, js, z, old, lt, works(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, vs, bs, us, ws, ds, cs, own, s, w, js, wl, ft, le, rd, st, lv, k), two.of(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, vs, bs, us, ws, ds, cs, w, js, z, ft, rd, st, sv), sv,
    pass.of(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, Me.St{vs, bs}, Me.St{ws, ds}, Qs.At(l, N.Prog.two(g), bs), w, js, st), lv, ta, tn, up)

# LEMMA
def ran(+h: L.Here, +x: Me.St, +us: Me.St, +y: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +w: Mm.Buffers, +js: Vs(), +wl: I.Wide(h), +rn: I.Saves(h, x, us), +k: I.Works(h, x), +old: I.Old(h, a, i, C.St.bs(us)), +op: St.Open(h, a, i, cs, C.St.bs(us)),
  +bo: Gc.And({U32.is_lt(L.Turn.r(I.Tn(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(I.Tn(h)), 64n)), +ft: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(I.Tn(h)), C.St.bs(us)), +le: Gc.Le(U32.to_nat(Ts.D(C.St.vs(x), G.Fc())), 8n), +st: Steps(h, St.Prog(I.Tn(h)), x, y, Ah.V(h, x), w, js), +lv: Leaves(L.Here.l(h), St.Prog(I.Tn(h)), own, cs, s, x, y, Ah.V(h, x), w),
  +ta: Task(L.Here.l(h), St.Prog(I.Tn(h)), L.Turn.e(I.Tn(h)), S.Said.ids(N.All.said(a)), own, c, es, cs, s, I.Next(L.Here.l(h), i), C.St.vs(y), w), +tn: Co.Turns(L.Here.l(h), I.Left(h, i), I.Left(h, I.Next(L.Here.l(h), i))), up: On.Up(L.Here.l(h), Ah.V(h, x), w)) -> St.Ran(h, x, us, a, i, cs, own, c, es):
  match h x us y wl rn k old op bo ft le st lv ta tn up:
    case L.Here{N.Turn{+g, +q, +sp, +r, +e, +wd}, +d, +l, +w0, +most, +b, +j0, +b0} Me.St{+vs, +bs} Me.St{+yv, +yb} Me.St{+ws, +ds} +wl +rn +k +old +op Tuple{+hr, +h6} +ft +le +st +lv +ta +tn up:
      +h = {St.H(N.Turn{g, q, sp, r, e, wd}, d, l, w0, most, b, j0, b0) : L.Here}
      +hl = few(l, wd, wl, h6)
      +rd = {ready(l, N.Prog.two(g), vs, bs, yb, Iv.lane(h, Me.St{vs, bs}, Me.St{yv, yb}, hl, hr, ft, rn, k)) : Ready(l, N.Prog.two(g), vs, bs, yb)}
      found(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, vs, bs, Me.St{yv, yb}, ws, ds, a, i, cs, own, c, es, s, w, js, wl, ft, le, k, old, Lo.told(N.Turn{g, q, sp, r, e, wd}, i, l, w0, a, cs, yb, op), rd, st, lv, ta, tn, up, saved(g, q, sp, r, e, wd, d, l, w0, most, b, j0, b0, vs, bs, Me.St{yv, yb}, ws, ds, cs, own, s, w, js, hl, ft, rn, rd, st, lv))
