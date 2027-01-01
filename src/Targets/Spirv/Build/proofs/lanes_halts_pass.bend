# The pass of a stop, behind Halt
# ===============================
#
# LEMMA sets: what Halt and the collection set does not depend on the words that Halt read. LEMMA pass: from the memory behind the first part of Halt, as the lane sees it, the collection, Top, the values of the jump and the last step, as one run on what the lane sees, and that the save can follow.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nf
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_eval.bend as Ae
import ../../Machine/proofs/writes.bend as W
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_jumps.bend as J
import ./lanes_watch.bend as Wa
import ./lanes_note_law.bend as Nl
import ./lanes_atop.bend as At
import ./lanes_known_on.bend as Ko
import ./lanes_lane_call.bend as Lc
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_again.bend as Ag
import ./lanes_shows_quiet.bend as Sq
import ./lanes_shows_swap.bend as Sx
import ./lanes_saves_on.bend as So
import ./lanes_enter_control.bend as Enc
import ./lanes_more_vars.bend as Mv
import ./lanes_more_top.bend as Mto
import ./lanes_more_late.bend as Mla
import ./lanes_more_behind.bend as Mbh
import ./lanes_halt_run.bend as Hr
import ./lanes_halts_collect.bend as Co
import ./lanes_halts_run.bend as Hru
import ./lanes_halts_tail.bend as Hta

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# What is set
# -----------

def Halt.sets() -> Le.Sets():
  [Le.Known{G.Again(), 1}, Le.Known{G.Ready(), 0}, Le.Known{G.Join(), 0}, Le.Known{G.Late.var(), 0}, Le.Known{G.Spec(), 0}, Le.Known{G.Aged(), 0}, Le.Known{G.Ripe(), 0}, Le.Known{G.Fc(), 0}, Le.Known{G.Wish(), 0}, Le.Known{G.Allowed(), 0}, Le.Known{G.Mode(), G.Mode.stop()}, Le.Known{Ma.Run(), 0}]

def halt.sets(q: Hr.Vals, +two: Nat, +m: U32, +pc: U32, +wi: U32) -> {Ae.Un(R.State.us(Hr.After(q, 0, m, pc, wi)), Ln.Areas(Ln.Halves(two))) == Halt.sets() : Le.Sets()}:
  match q:
    case Hr.Vals{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# all that is set up to Top. a: the place of the two words of the collection, k: the size of the function, y: where the collection goes on
def Us(+a: U32, +k: U32, +y: U32) -> Le.Sets():
  Con{Le.Known{Ma.Next(), y}, Con{Le.Known{G.U0(), a}, Con{Le.Known{G.T2(), k}, Halt.sets()}}}

# LEMMA
def sets(+q: Hr.Vals, +two: Nat, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +k: U32, +a: U32, +i: U32) -> {Hru.Last(Hru.Mid(q, vs, two, m, pc, wi), k, a, i) == Le.Puts(Us(a, k, U32.add(i, 1)), vs) : Vs()}:
  %Equal.sym(Le.Sets(), Ae.Un(R.State.us(Hr.After(q, 0, m, pc, wi)), Ln.Areas(Ln.Halves(two))), Halt.sets(), halt.sets(q, two, m, pc, wi)) : {Le.Puts(Co.Sets(a, k, i), Le.Puts(_, vs)) == Le.Puts(Us(a, k, U32.add(i, 1)), vs) : Vs()}
  {==}

# a variable that none of them sets
def sets.keep(+a: U32, +k: U32, +y: U32, +vs: Vs(), +j: U32, +x: U32, +r: Le.Room(vs), +e: {Le.Look(Us(a, k, y), vs, j) == Me.At(U32, vs, j, 0) : Mu()}, +h: Tw.Is(vs, j, x)) -> Tw.Is(Le.Puts(Us(a, k, y), vs), j, x):
  Le.knows(Us(a, k, y), vs, j, x, r, {==}, Equal.trans(Mu(), Le.Look(Us(a, k, y), vs, j), Me.At(U32, vs, j, 0), Some{x}, e, h))

def none.keep(+vs: Vs(), +j: U32, +x: U32, +g: {U32.is_eq(G.Goes(), j) == False{} : Bool}, +a: {U32.is_eq(G.Again(), j) == False{} : Bool}, +h: Tw.Is(vs, j, x)) -> Tw.Is(Ag.none(vs), j, x):
  Equal.trans(Mu(), Me.At(U32, Ag.none(vs), j, 0), Me.At(U32, vs, j, 0), Some{x}, Mla.none.at(vs, j, g, a), h)

def d.is(+vs: Vs(), +j: U32, +x: U32, +h: Tw.Is(vs, j, x)) -> {T.D(vs, j) == x : U32}:
  %Equal.sym(Mu(), Me.At(U32, vs, j, 0), Some{x}, h) : {Maybe.default(&2, U32, _, 0) == x : U32}
  {==}

# no part before the last step names one of them
def free.app(us: Le.Sets(), +rest: Le.Sets(), +c: Sh.Code, +h: {Ta.Free(us, c) == True{} : Bool}, +g: {Ta.Free(rest, c) == True{} : Bool}) -> {Ta.Free(List.append(&2, Le.Known, us, rest), c) == True{} : Bool}:
  match us:
    case Nil{}:
      g
    case Con{Le.Known{+i, _}, +more}:
      K.and.i(Lv.Free(c, i), Ta.Free(List.append(&2, Le.Known, more, rest), c), K.and.l(Lv.Free(c, i), Ta.Free(more, c), h), free.app(more, rest, c, K.and.r(Lv.Free(c, i), Ta.Free(more, c), h), g))

def free(+us: Le.Sets(), +a: U32, +k: U32, +y: U32, +of: Le.Yes(Le.Sets.of(us, J.Top.vars()))) -> {Ta.Free(Mv.All(us, Us(a, k, y)), Ta.Inner()) == True{} : Bool}:
  free.app(us, Con{Le.Known{G.Again(), 0}, Con{Le.Known{G.Goes(), 0}, Us(a, k, y)}}, Ta.Inner(), Ag.free(us, J.Top.vars(), Ta.Inner(), {==}, of), {==})

# The memory
# ----------

# behind the collection
def V1(+a: U32, +f: U32, +v: Bs()) -> Bs():
  St.After(Co.Puts(a, f), v)

# the variables where Top starts
def Xs(+a: U32, +k: U32, +y: U32, +vs: Vs()) -> Vs():
  Ag.none(Le.Puts(Us(a, k, y), vs))

# behind Top
def V2(+a: U32, +k: U32, +y: U32, +vs: Vs(), +f: U32, +v: Bs(), +b: Nat, +c: Nat) -> Bs():
  St.After(At.Cs(Xs(a, k, y, vs), b, c), V1(a, f, v))

# at the end
def V3(+a: U32, +k: U32, +y: U32, +vs: Vs(), +f: U32, +v: Bs(), +b: Nat, +c: Nat, +g: Ta.Gave, +i: Nat) -> Bs():
  St.After(Ta.Gives(g, Gr.U(i)), V2(a, k, y, vs, f, v, b, c))

# what has to be known of the memory: v is behind the first part of Halt
def Memory(+two: Nat, +v: Bs(), +a: U32, +f: U32, +b: Nat, +q: Nat) -> Data:
  Gc.And(Gc.And(So.Sized(two, v), St.There(Co.Puts(a, f), v)), Gc.And(Gc.And({St.Not(Co.Puts(a, f), 0, G.Reg.base()) == True{} : Bool}, {St.Not(Co.Puts(a, f), 0, 0) == True{} : Bool}), Gc.And(Gc.And(Wa.Fits16(q), Gc.And(Wa.Pages(v, q), Nl.Long(b, q))),
    Gc.And({Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, b))} : Mu()}, S.Control.is(v, 0, 0)))))

def Passed(+two: Nat, +a: U32, +k: U32, +y: U32, +vs: Vs(), +f: U32, +v: Bs(), +b: Nat, +c: Nat, +g: Ta.Gave, +i: Nat) -> Data:
  Hp.Ex(Vs(), ws => Gc.And(Lv.Ran(Lc.Quiet.code(), 0, Le.Puts(Us(a, k, y), vs), V1(a, f, v), ws, V3(a, k, y, vs, f, v, b, c, g, i)), Gc.And(Gc.And(Tw.Is(ws, Ma.Pc(), y), Tw.Is(ws, Ma.Run(), 0)), So.Quiet(two, ws, V3(a, k, y, vs, f, v, b, c, g, i), 0))))

def ended(+two: Nat, +a: U32, +k: U32, +y: U32, +vs: Vs(), +f: U32, +v: Bs(), +b: Nat, +c: Nat, +g: Ta.Gave, +i: Nat, +rv: Le.Room(vs), +sz: So.Sized(two, V3(a, k, y, vs, f, v, b, c, g, i)), +h0: S.Control.is(V3(a, k, y, vs, f, v, b, c, g, i), 0, 0), +fa: Tw.Is(vs, G.Fail(), 0), +rl: Tw.Is(vs, G.Rel(), Ko.Rel(two)),
  h: Hta.Behind(Le.Puts(Us(a, k, y), vs), V1(a, f, v), V3(a, k, y, vs, f, v, b, c, g, i), y)) -> Passed(two, a, k, y, vs, f, v, b, c, g, i):
  match h:
    case (+ws, (+r, +p)):
      +xs = Le.Puts(Us(a, k, y), vs)
      +v1 = V1(a, f, v)
      +v3 = V3(a, k, y, vs, f, v, b, c, g, i)
      (ws, (r, (p, ((Pe.room(Lc.Quiet.code(), 0, xs, v1, ws, v3, Le.room.puts(Us(a, k, y), vs, rv), r), sz), ((Lv.after(Lc.Quiet.code(), Lv.Fact.exp{G.V(G.Fail()), 0, v1, Some{0}}, 0, xs, v1, ws, v3, {==}, r, sets.keep(a, k, y, vs, G.Fail(), 0, rv, {==}, fa)),
        Lv.after(Lc.Quiet.code(), Lv.Fact.exp{G.V(G.Rel()), 0, v1, Some{Ko.Rel(two)}}, 0, xs, v1, ws, v3, {==}, r, sets.keep(a, k, y, vs, G.Rel(), Ko.Rel(two), rv, {==}, rl))), (h0, {==}))))))

def topped(+two: Nat, +a: U32, +k: U32, +y: U32, +vs: Vs(), +zs: Vs(), +ws0: Vs(), +f: U32, +v: Bs(), +b: Nat, +c: Nat, +g: Ta.Gave, +i: Nat, +o: U32, +rv: Le.Room(vs), +s: La.Sets(La.Late.vars(), vs, zs), +sz: So.Sized(two, V3(a, k, y, vs, f, v, b, c, g, i)), +h0: S.Control.is(V3(a, k, y, vs, f, v, b, c, g, i), 0, 0), +fa: Tw.Is(vs, G.Fail(), 0), +rl: Tw.Is(vs, G.Rel(), Ko.Rel(two)),
  +hc: Tw.Is(vs, Ma.Code(), o), +far: Hta.Far(o), +e: Lv.Ran(Ta.End.code(), 0, zs, V2(a, k, y, vs, f, v, b, c), ws0, V3(a, k, y, vs, f, v, b, c, g, i)), h: Mto.Run(Xs(a, k, y, vs), V1(a, f, v), c, At.Cs(Xs(a, k, y, vs), b, c))) -> Passed(two, a, k, y, vs, f, v, b, c, g, i):
  match h:
    case (+us, ((+t, _), ((_, +of), _))):
      +sh = Us(a, k, y)
      +xs = Le.Puts(sh, vs)
      +v1 = V1(a, f, v)
      +v2 = V2(a, k, y, vs, f, v, b, c)
      +ys = Mv.Topped(vs, us, sh)
      +kc = {none.keep(xs, Ma.Code(), o, {==}, {==}, sets.keep(a, k, y, vs, Ma.Code(), o, rv, {==}, hc)) : Tw.Is(Ag.none(xs), Ma.Code(), o)}
      +kn = {none.keep(xs, Ma.Next(), y, {==}, {==}, Le.knows(sh, vs, Ma.Next(), y, rv, {==}, {==})) : Tw.Is(Ag.none(xs), Ma.Next(), y)}
      +kr = {none.keep(xs, Ma.Run(), 0, {==}, {==}, Le.knows(sh, vs, Ma.Run(), 0, rv, {==}, {==})) : Tw.Is(Ag.none(xs), Ma.Run(), 0)}
      +ag = {Equal.trans(Mu(), Me.At(U32, Ag.cleared(xs), G.Again(), 0), Me.At(U32, xs, G.Again(), 0), Some{1}, Le.with.other(xs, G.Goes(), G.Again(), 0, 0, {==}), Le.knows(sh, vs, G.Again(), 1, rv, {==}, {==})) : Tw.Is(Ag.cleared(xs), G.Again(), 1)}
      ended(two, a, k, y, vs, f, v, b, c, g, i, rv, sz, h0, fa, rl, Hta.behind(vs, zs, ws0, us, sh, v1, v2, V3(a, k, y, vs, f, v, b, c, g, i), y, o, rv, s, free(us, a, k, y, of), ag, t, hc,
        Lv.after(G.Top(), Lv.Fact.exp{G.V(Ma.Code()), 0, v1, Some{o}}, 0, Ag.none(xs), v1, ys, v2, {==}, t, kc), far, Lv.after(G.Top(), Lv.Fact.exp{G.V(Ma.Next()), 0, v1, Some{y}}, 0, Ag.none(xs), v1, ys, v2, {==}, t, kn),
        Lv.after(G.Top(), Lv.Fact.exp{G.V(Ma.Run()), 0, v1, Some{0}}, 0, Ag.none(xs), v1, ys, v2, {==}, t, kr), e))

# no word of Top is in the machine
def top.off(+xs: Vs(), +b: Nat, +c: Nat, +j: U32) -> {St.Not(At.Cs(xs, b, c), 0, j) == True{} : Bool}:
  {==}

def zero.stays(+two: Nat, +v2: Bs(), +g: Ta.Gave, +i: Nat, +f30: {Nf.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, +lo: Gc.Le(64n, i), +wi: Ta.Within(g, i, Ed.Lk(two)), +tg: St.There(Ta.Gives(g, Gr.U(i)), v2), +h: S.Control.is(v2, 0, 0)) -> S.Control.is(St.After(Ta.Gives(g, Gr.U(i)), v2), 0, 0):
  Equal.trans(Mu(), Me.Read(St.After(Ta.Gives(g, Gr.U(i)), v2), 0, Gr.U(0n)), Me.Read(v2, 0, Gr.U(0n)), Some{0}, St.kept(Ta.Gives(g, Gr.U(i)), v2, 0, Gr.U(0n), tg, Ed.no.frame(g, 0n, i, Ed.Lk(two), lo, {==}, Ed.fits.links(two, f30), Inl{{==}}, wi)), h)

# LEMMA. vs: behind the operation o, which is no test; c: the entries; zs, ws0, e: the last part of the pass without Halt
def pass(+two: Nat, +a: U32, +k: U32, +y: U32, +vs: Vs(), +zs: Vs(), +ws0: Vs(), +f: U32, +v: Bs(), +b: Nat, +q: Nat, +c: Nat, +g: Ta.Gave, +i: Nat, +o: U32, +rv: Le.Room(vs), +s: La.Sets(La.Late.vars(), vs, zs), +fa: Tw.Is(vs, G.Fail(), 0), +rl: Tw.Is(vs, G.Rel(), Ko.Rel(two)), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n),
  +hc: Tw.Is(vs, Ma.Code(), o), +far: Hta.Far(o), +lo: Gc.Le(64n, i), +wi: Ta.Within(g, i, Ed.Lk(two)), +me: Memory(two, v, a, f, b, q), e: Ta.Goes(Ta.End.code(), zs, ws0, g, Gr.U(i))) -> Passed(two, a, k, y, vs, f, v, b, c, g, i):
  ((+sz, +tc), ((+nb, +n0), ((+fq, (+pg, +lg)), (+hb, +h0)))) = me
  +sh = Us(a, k, y)
  +xs = Le.Puts(sh, vs)
  +ps = Co.Puts(a, f)
  +v1 = V1(a, f, v)
  +v2 = V2(a, k, y, vs, f, v, b, c)
  +cs = At.Cs(Xs(a, k, y, vs), b, c)
  +pg1 = {Enc.pages(ps, v, q, tc, pg) : Wa.Pages(v1, q)}
  +t2 = {At.slots(v1, Xs(a, k, y, vs), b, c, q, fq, pg1, lg) : St.There(cs, v1)}
  +sz1 = {Sq.sized.after(two, ps, v, tc, sz) : So.Sized(two, v1)}
  +sz2 = {Sq.sized.after(two, cs, v1, t2, sz1) : So.Sized(two, v2)}
  +tg = {Sq.values(g, two, v2, i, sz2, wi) : St.There(Ta.Gives(g, Gr.U(i)), v2)}
  +h1 = {Equal.trans(Mu(), Me.Read(v1, 0, 0), Me.Read(v, 0, 0), Some{0}, St.kept(ps, v, 0, 0, tc, n0), h0) : S.Control.is(v1, 0, 0)}
  +h2 = {Equal.trans(Mu(), Me.Read(v2, 0, 0), Me.Read(v1, 0, 0), Some{0}, St.kept(cs, v1, 0, 0, t2, top.off(Xs(a, k, y, vs), b, c, 0)), h1) : S.Control.is(v2, 0, 0)}
  topped(two, a, k, y, vs, zs, ws0, f, v, b, c, g, i, o, rv, s, Sq.sized.after(two, Ta.Gives(g, Gr.U(i)), v2, tg, sz2), zero.stays(two, v2, g, i, K.p2.fst({Nf.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, {W.Size(v, 0) == Some{Gr.U(Ko.Size(two))} : Mu()}, sz), lo, wi, tg, h2), fa, rl, hc, far, e(v2)(tg),
    Mto.ran(c, Xs(a, k, y, vs), v1, Ko.Rel(two), b, q, Mla.none.room(xs, Le.room.puts(sh, vs, rv)), lc, fq, pg1, lg, none.keep(xs, G.Ent(), Gr.U(c), {==}, {==}, sets.keep(a, k, y, vs, G.Ent(), Gr.U(c), rv, {==}, he)), none.keep(xs, G.Rel(), Ko.Rel(two), {==}, {==}, sets.keep(a, k, y, vs, G.Rel(), Ko.Rel(two), rv, {==}, rl)),
      Equal.trans(Mu(), Me.Read(v1, 0, G.Reg.base()), Me.Read(v, 0, G.Reg.base()), Some{Cd.Low8(Nat.add(960n, b))}, St.kept(ps, v, 0, G.Reg.base(), tc, nb), hb),
      d.is(Ag.none(xs), G.Spec(), 0, none.keep(xs, G.Spec(), 0, {==}, {==}, Le.knows(sh, vs, G.Spec(), 0, rv, {==}, {==}))), Mbh.lasts(c, two, v1, sz1, lc)))
