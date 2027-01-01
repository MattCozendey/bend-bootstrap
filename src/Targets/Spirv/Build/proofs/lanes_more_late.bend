# How many offers the lane counts before it shows, and after the pass without Show
# ================================================================================
#
# late: after the last part of the pass the variables of the offers are as before it, or as Top left them.

import Base
import ./lanes_shows_again.bend as Ag
import ./lanes_atop.bend as At
import ../../Shader/proofs/code.bend as C
import ../../Code/impl.bend as Cd
import ./lanes_shows_ends.bend as Ed
import ./lanes_lane_ends.bend as En
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_known_on.bend as Ko
import ./lanes_lane_call.bend as Lc
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/proofs/leaves.bend as Lv
import ./lanes_lane.bend as Lx
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_top.bend as Mto
import ./lanes_more_vars.bend as Mv
import ./lanes_note_law.bend as Nl
import ./lanes_note_run.bend as Nrx
import ../../Machine/proofs/pass_end.bend as Pe
import ./lanes_shows_quiet.bend as Qu
import ./lanes_state.bend as S
import ./lanes_saves_on.bend as So
import ../../Machine/proofs/stores.bend as St
import ./lanes_shows_swap.bend as Sx
import ./lanes_steps.bend as T
import ./lanes_shows_tail.bend as Tax
import ./lanes_top.bend as Tp
import ../../Machine/proofs/top_twice.bend as Tw
import ./lanes_on_view.bend as V
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

# c: how many entries the lane has; fc, ri, rd: the variables before
def Topped(+ws: Vs(), +c: Nat, +fc: U32, +ri: U32, +rd: U32) -> Data:
  Gc.And(Tw.Is(ws, G.Fc(), Tp.Min(Gr.U(c), fc)), Gc.And(Tw.Is(ws, G.Ripe(), Tp.Min(Gr.U(c), ri)), Tw.Is(ws, G.Ready(), U32.and(rd, Nrx.Mask(Gr.U(c))))))

def Kept(+ws: Vs(), +fc: U32, +ri: U32, +rd: U32) -> Data:
  Gc.And(Tw.Is(ws, G.Fc(), fc), Gc.And(Tw.Is(ws, G.Ripe(), ri), Tw.Is(ws, G.Ready(), rd)))

def Late(+ws: Vs(), +c: Nat, +fc: U32, +ri: U32, +rd: U32) -> Data:
  Gc.Alt(Topped(ws, c, fc, ri, rd), Kept(ws, fc, ri, rd))

# Before Top the lane forgets two variables
# -----------------------------------------

def none.at(+vs: Vs(), +i: U32, +g: {U32.is_eq(G.Goes(), i) == False{} : Bool}, +a: {U32.is_eq(G.Again(), i) == False{} : Bool}) -> {Me.At(U32, Ag.none(vs), i, 0) == Me.At(U32, vs, i, 0) : Mu()}:
  Equal.trans(Mu(), Me.At(U32, Ag.none(vs), i, 0), Me.At(U32, Ag.cleared(vs), i, 0), Me.At(U32, vs, i, 0), Lt.with.other(Ag.cleared(vs), G.Again(), i, 0, 0, a), Lt.with.other(vs, G.Goes(), i, 0, 0, g))

def none.def(+vs: Vs(), +i: U32, +g: {U32.is_eq(G.Goes(), i) == False{} : Bool}, +a: {U32.is_eq(G.Again(), i) == False{} : Bool}) -> {T.D(Ag.none(vs), i) == T.D(vs, i) : U32}:
  Equal.cong(Mu(), U32, z => Maybe.default(&2, U32, z, 0), Me.At(U32, Ag.none(vs), i, 0), Me.At(U32, vs, i, 0), none.at(vs, i, g, a))

def none.room(+vs: Vs(), +r: Lt.Room(vs)) -> Lt.Room(Ag.none(vs)):
  Tw.room(Ag.cleared(vs), G.Again(), 0, Tw.room(vs, G.Goes(), 0, r))

def held(+vs: Vs(), +ws: Vs(), +i: U32, +r: Lt.Room(vs), +o: Lt.Yes(Lt.Ok(i)), +e: {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Mu()}) -> Tw.Is(ws, i, T.D(vs, i)):
  Equal.trans(Mu(), Me.At(U32, ws, i, 0), Me.At(U32, vs, i, 0), Some{T.D(vs, i)}, e, T.held(vs, i, r, o))

# Top did not run
# ---------------

def kept(+n: U32, +vs: Vs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +rv: Lt.Room(vs), +a: Tw.Is(vs, G.Again(), 0), +r: Lv.Ran(Pe.End(), n, vs, bs, ws, cs)) -> Kept(ws, T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready())):
  +p = Pe.parts(n, vs, bs, ws, cs, r)
  (held(vs, ws, G.Fc(), rv, {==}, En.same.of(n, vs, bs, ws, cs, G.Fc(), a, {==}, {==}, p)), (held(vs, ws, G.Ripe(), rv, {==}, En.same.of(n, vs, bs, ws, cs, G.Ripe(), a, {==}, {==}, p)), held(vs, ws, G.Ready(), rv, {==}, En.same.of(n, vs, bs, ws, cs, G.Ready(), a, {==}, {==}, p))))

# Top ran
# -------

def vars.is(+ws: Vs(), +xs: Vs(), +ds: Bs(), +cs: Bs(), +e: {Some{Me.St{xs, ds}} == Some{Me.St{ws, cs}} : Ms()}) -> {xs == ws : Vs()}:
  Equal.cong(Me.St, Vs(), z => C.St.vs(z), Me.St{xs, ds}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{xs, ds}, Me.St{ws, cs}, e))

# the same variables, from the run on what the lane sees
def same(+n: U32, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +xs: Vs(), +u: Bs(), +start: U32, +size: Nat, +rq: {Lx.Does(Lc.Quiet.code(), n, Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, h: V.Ended(Lc.Quiet.code(), n, vs, bs, xs, u, start, size)) -> {xs == ws : Vs()}:
  match h:
    case (+ds, (+e, _)):
      vars.is(ws, xs, ds, cs, Equal.trans(Ms(), Some{Me.St{xs, ds}}, Lx.Does(Lc.Quiet.code(), n, Me.St{vs, bs}), Some{Me.St{ws, cs}}, Equal.sym(Ms(), Lx.Does(Lc.Quiet.code(), n, Me.St{vs, bs}), Some{Me.St{xs, ds}}, e), rq))

def topped(+ws: Vs(), +vs: Vs(), +us: Lt.Sets(), +c: Nat, +rv: Lt.Room(vs), +rw: Lt.Room(ws), +a: Mv.Of(Mv.All(us, Nil{})), +e: {Mv.End(vs, ws, us, Nil{}) == ws : Vs()}, +h1: S.Vars.has(Lt.Puts(us, Ag.none(vs)), G.Fc(), Tp.Min(Gr.U(c), T.D(Ag.none(vs), G.Fc()))), +h2: S.Vars.has(Lt.Puts(us, Ag.none(vs)), G.Ripe(), Tp.Min(Gr.U(c), T.D(Ag.none(vs), G.Ripe()))), +h3: S.Vars.has(Lt.Puts(us, Ag.none(vs)), G.Ready(), U32.and(T.D(Ag.none(vs), G.Ready()), Nrx.Mask(Gr.U(c))))) -> Topped(ws, c, T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready())):
  %e : Topped(_, c, T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready()))
  (Mv.top(vs, ws, us, Nil{}, G.Fc(), Tp.Min(Gr.U(c), T.D(vs, G.Fc())), rv, rw, {==}, {==}, a, (%none.def(vs, G.Fc(), {==}, {==}) : S.Vars.has(Lt.Puts(us, Ag.none(vs)), G.Fc(), Tp.Min(Gr.U(c), _)); h1)),
    (Mv.top(vs, ws, us, Nil{}, G.Ripe(), Tp.Min(Gr.U(c), T.D(vs, G.Ripe())), rv, rw, {==}, {==}, a, (%none.def(vs, G.Ripe(), {==}, {==}) : S.Vars.has(Lt.Puts(us, Ag.none(vs)), G.Ripe(), Tp.Min(Gr.U(c), _)); h2)),
      Mv.top(vs, ws, us, Nil{}, G.Ready(), U32.and(T.D(vs, G.Ready()), Nrx.Mask(Gr.U(c))), rv, rw, {==}, {==}, a, (%none.def(vs, G.Ready(), {==}, {==}) : S.Vars.has(Lt.Puts(us, Ag.none(vs)), G.Ready(), U32.and(_, Nrx.Mask(Gr.U(c)))); h3))))

def run(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +i: Nat, +t: U32, +c: Nat, +ts: St.Stores(), +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +sz: So.Sized(two, v), +rv: Lt.Room(vs), +rw: Lt.Room(ws), +ag: Tw.Is(vs, G.Again(), 1), +rq: {Lx.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +h: Mto.Run(Ag.none(vs), v, c, ts), q: Qu.Quiet(two, Ko.Start(l, two), t, i, vs, v, ws, cs)) ->
  Topped(ws, c, T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready())):
  match h q:
    case Tuple{+us, Tuple{Tuple{+r, +tt}, Tuple{Tuple{+ok, +of}, Tuple{Tuple{+h1, +h2}, Tuple{_, +h3}}}}} Tuple{+p, Tuple{+g, Tuple{+zs, Tuple{Tuple{Tuple{_, +wi}, Tuple{+la, _}}, f}}}}:
      +w = St.After(ts, v)
      +tg = {Sx.there.after(Tax.Gives(g, Gr.U(i)), ts, v, tt, Qu.values(g, two, v, i, sz, wi)) : St.There(Tax.Gives(g, Gr.U(i)), w)}
      +a = {Mv.all.of(us, Nil{}, ok, of, ({==}, {==})) : Mv.Of(Mv.All(us, Nil{}))}
      topped(ws, vs, us, c, rv, rw, a, same(Gr.U(l), vs, v, bs, ws, cs, Mv.End(vs, ws, us, Nil{}), St.After(Tax.Gives(g, Gr.U(i)), w), Ko.Start(l, two), Ko.Size(two), rq,
        V.does(Lc.Quiet.code(), Gr.U(l), vs, v, bs, Mv.End(vs, ws, us, Nil{}), St.After(Tax.Gives(g, Gr.U(i)), w), Ko.Start(l, two), Ko.Size(two), {==}, se, Mv.quiet(vs, zs, ws, us, Nil{}, v, w, St.After(Tax.Gives(g, Gr.U(i)), w), rv, la, a, Equal.trans(Mu(), Me.At(U32, Ag.cleared(vs), G.Again(), 0), Me.At(U32, vs, G.Again(), 0), Some{1}, Lt.with.other(vs, G.Goes(), G.Again(), 0, 0, {==}), ag), r, f(w)(tg)))), h1, h2, h3)

# LEMMA
def late(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +i: Nat, +t: U32, +c: Nat, +bb: Nat, +q: Nat, +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +sz: So.Sized(two, v), +rv: Lt.Room(vs), +rw: Lt.Room(ws), +rq: {Lx.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +re: Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs),
  +ht: {Lv.Eval(Tw.First(), Gr.U(l), vs, bs) == Some{t} : Mu()}, +ai: Tax.Aim(vs, Gr.U(i), i, Ed.Lk(two)), +lc: Gc.Le(c, 24n), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +lg: Nl.Long(bb, q), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +hr: Tw.Is(vs, G.Rel(), Gr.U(Ed.Lk(two))), +hb: {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, bb))} : Mu()}, +sp: {T.D(vs, G.Spec()) == 0 : U32}, +la: Mto.Lasts(c, v, Gr.U(Ed.Lk(two))), a: Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0))) ->
  Late(ws, c, T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready())):
  match a:
    case Inr{+a}:
      Inr{kept(Gr.U(l), vs, bs, ws, cs, rv, a, re)}
    case Inl{+a}:
      Inl{run(l, two, vs, v, bs, ws, cs, i, t, c, At.Cs(Ag.none(vs), bb, c), se, sz, rv, rw, a, rq, Mto.ran(c, Ag.none(vs), v, Gr.U(Ed.Lk(two)), bb, q, none.room(vs, rv), lc, fq, pg, lg, Equal.trans(Mu(), Me.At(U32, Ag.none(vs), G.Ent(), 0), Me.At(U32, vs, G.Ent(), 0), Some{Gr.U(c)}, none.at(vs, G.Ent(), {==}, {==}), he),
        Equal.trans(Mu(), Me.At(U32, Ag.none(vs), G.Rel(), 0), Me.At(U32, vs, G.Rel(), 0), Some{Gr.U(Ed.Lk(two))}, none.at(vs, G.Rel(), {==}, {==}), hr), hb, Equal.trans(U32, T.D(Ag.none(vs), G.Spec()), T.D(vs, G.Spec()), 0, none.def(vs, G.Spec(), {==}, {==}), sp), la), Qu.quiet(Gr.U(l), two, Ko.Start(l, two), t, i, vs, v, bs, ws, cs, rv, sz, se, ai, ht, re))}
