# The first lane at the first call, when it has saved its words
# =============================================================
#
# The lane came to a call in the module of many lanes (Stands of ./lanes_solo_call.bend for the view w), nobody waits for it, and it offers nothing. vs: its variables. LEMMA task: after L.Save.code of ./lanes_lane.bend the program is the one task that runs, as lanes_first.bend says it behind the first module.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ./lanes_records_links.bend as Rl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_steps.bend as T
import ./lanes_steps_known.bend as Kn
import ./lanes_save_plain.bend as Sp
import ./lanes_save_sees.bend as Sv
import ./lanes_saves_on.bend as So
import ./lanes_shows_words.bend as Sw
import ./lanes_start_saved.bend as Sa
import ./lanes_next_call.bend as Nx
import ./lanes_boots_act.bend as A
import ./lanes_boots.bend as B
import ./lanes_spares.bend as Np
import ./lanes_unasked.bend as Qu
import ./lanes_rides.bend as Ri
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_state.bend as Ss2
import ./lanes_fives.bend as Fi
import ./lanes_call_behind.bend as Bd

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The words that the save leaves
# ------------------------------

# the first words of control, up to 5
def low.of(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +i: Nat, +sz: So.Sized(two, w), +hi: Gc.Le(1n+i, 64n), +n: {St.Not(Sp.Low(T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc())), 0, Gr.U(i)) == True{} : Bool}, +k: Rl.Links(So.Lk(two))) ->
  {Me.Read(w, 0, Gr.U(i)) == Me.Read(So.Out(two, vs, w), 0, Gr.U(i)) : Mu()}:
  (_, +lo) = k
  +lk = So.Lk(two)
  +ds = So.Puts(two, vs, w)
  Equal.sym(Mu(), Me.Read(So.Out(two, vs, w), 0, Gr.U(i)), Me.Read(w, 0, Gr.U(i)), Sw.read(ds, Nil{}, w, Gr.U(i), Unit{}, So.there(two, vs, w, sz),
    Sv.stays(lk, T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc()), T.D(vs, G.Ripe()), T.D(vs, G.Ent()), T.D(vs, G.Join()), T.D(vs, G.Spec()), So.Fc.on(two, vs, w), T.D(vs, G.Ready()), Nil{}, w, Gr.U(i), Sv.six.low(lk, i, k, K.le.trans(1n+i, 64n, lk, hi, lo)), n)))

def low(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +i: Nat, +sz: So.Sized(two, w), +hi: Gc.Le(1n+i, 64n), +n: {St.Not(Sp.Low(T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc())), 0, Gr.U(i)) == True{} : Bool}) ->
  {Me.Read(w, 0, Gr.U(i)) == Me.Read(So.Out(two, vs, w), 0, Gr.U(i)) : Mu()}:
  low.of(two, vs, w, i, sz, hi, n, So.links.of(two, w, sz))

# the lane offers nothing, so the count of its offers stays 0
def asks.no(+vs: Vs(), +hc: S.Vars.has(vs, G.Fc(), 0), +hr: S.Vars.has(vs, G.Ripe(), 0)) -> {So.Asks(vs) == False{} : Bool}:
  %Equal.sym(U32, T.D(vs, G.Fc()), 0, Sa.known(vs, G.Fc(), 0, hc)) : {Bool.and(U32.is_lt(_, T.D(vs, G.Ripe())), U32.is_lt(_, 8)) == False{} : Bool}
  %Equal.sym(U32, T.D(vs, G.Ripe()), 0, Sa.known(vs, G.Ripe(), 0, hr)) : {Bool.and(U32.is_lt(0, _), U32.is_lt(0, 8)) == False{} : Bool}
  {==}

def over.no(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +hc: S.Vars.has(vs, G.Fc(), 0), +hr: S.Vars.has(vs, G.Ripe(), 0)) -> {So.Over(two, vs, w) == False{} : Bool}:
  %Equal.sym(Bool, So.Asks(vs), False{}, asks.no(vs, hc, hr)) : {Bool.and(_, U32.is_eq(So.Rec(two, vs, w), 0)) == False{} : Bool}
  {==}

# the variables that the save writes
def Idle(+vs: Vs()) -> Data:
  Gc.And(S.Vars.has(vs, G.Ent(), 0), Gc.And(S.Vars.has(vs, G.Fc(), 0), Gc.And(S.Vars.has(vs, G.Ripe(), 0), Gc.And(S.Vars.has(vs, G.Join(), 0), S.Vars.has(vs, G.Ready(), 0)))))

# the links that it writes, in v
def Blank(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, two, 20, 0), Gc.And(S.Link.is(v, two, 21, 0), Gc.And(S.Link.is(v, two, 44, 0), Gc.And(S.Link.is(v, two, 45, 0), S.Link.is(v, two, 103, 0)))))

def value(+two: Nat, +v: Mm.Buffers, +i: U32, +x: U32, e: {x == 0 : U32}, h: S.Link.is(v, two, i, x)) -> S.Link.is(v, two, i, 0):
  %e : S.Link.is(v, two, i, _)
  h

def blank(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +sz: So.Sized(two, w), h: Idle(vs)) -> Blank(two, So.Out(two, vs, w)):
  match h:
    case Tuple{+he, Tuple{+hc, Tuple{+hr, Tuple{+hj, +hd}}}}:
      +v = So.Out(two, vs, w)
      +s = Sa.written(two, vs, w, sz)
      (value(two, v, 20, T.D(vs, G.Ent()), Sa.known(vs, G.Ent(), 0, he), Sa.six.ent(two, vs, w, s)), (value(two, v, 21, T.D(vs, G.Join()), Sa.known(vs, G.Join(), 0, hj), Sa.six.join(two, vs, w, s)),
        (value(two, v, 44, So.Fc.on(two, vs, w), Equal.trans(U32, So.Fc.on(two, vs, w), T.D(vs, G.Fc()), 0, Sa.over.no(two, vs, w, over.no(two, vs, w, hc, hr)), Sa.known(vs, G.Fc(), 0, hc)), Sa.six.fc(two, vs, w, s)),
          (value(two, v, 45, T.D(vs, G.Ripe()), Sa.known(vs, G.Ripe(), 0, hr), Sa.six.ripe(two, vs, w, s)), value(two, v, 103, T.D(vs, G.Ready()), Sa.known(vs, G.Ready(), 0, hd), Sa.six.ready(two, vs, w, s))))))

# The walk from the call
# ----------------------

def Goes(+g: N.Prog, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, j => Hp.Ex(Bool, la => N.Lane.goes.far(Some{N.Far.on{False{}, j, la}}, g, 0n, None{}, c, Nil{}, B.One(m, x), x, v)))

def moved(+y: Rt.Layout, +m: Ca.Words(), +x: S.Space, +e: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +two: Nat, s: Nx.Sees(two, w, v), md: Se.Mode.goes(0n, w, v, two), +h: Se.Lane.held(0n, y, Nil{}, B.One(m, x), x, m, e, w, two)) -> Se.Lane.held(0n, y, Nil{}, B.One(m, x), x, m, e, v, two):
  match s:
    case Tuple{Tuple{+a, Tuple{+b, +c}}, Tuple{+d, _}}:
      Se.held.moved(0n, y, Nil{}, B.One(m, x), x, m, e, w, v, two, a, b, c, q => Se.words.trans(Nat.sub(Sl.Slice.links(two), 16n), e, w, v, 0, 16n, q, d), md, h)

def scanned(+e: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +two: Nat, s: Nx.Sees(two, w, v), +h: N.Scan.same(e, w, two)) -> N.Scan.same(e, v, two):
  match s:
    case Tuple{_, Tuple{_, Tuple{+d, _}}}:
      Se.words.trans(4n, e, w, v, 0, Nat.add(Sl.Slice.links(two), 96n), h, d)

# e0: the buffers of the walk, e: where the way ends, w: what the lane sees before the save, which may have another word 5. k: how many words the memory has
def goes.of(g: N.Prog, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +vs: Vs(), +e0: Mm.Buffers, +e: Mm.Buffers, +w: Mm.Buffers, +k: U32, +s1: {W.Size(e, 1) == Some{k} : Mu()}, +st: S.Control.is(w, 0, 0), +cp: S.Vars.cpu(vs, z), +pz: S.Placed(z), +room: N.Room.now(m, x, 0n),
  +f: A.Fits(N.Prog.two(g)), +rd: Qu.Rides(N.Prog.two(g), e0, e), +fv: B.Fives(N.Prog.two(g), e, w), +sz: So.Sized(N.Prog.two(g), w), b: Blank(N.Prog.two(g), So.Out(N.Prog.two(g), vs, w)), +nc: Se.Cap.now(0n, x, e, N.Prog.two(g)), h: Bd.Walked(g, c, m, x, hs, z, e0)) -> Goes(g, c, m, x, So.Out(N.Prog.two(g), vs, w)):
  match g b nc h:
    case N.Prog{+ps, +n, +y, +top, +two, +ms} Tuple{+l20, Tuple{+l21, Tuple{+l44, Tuple{+l45, +l103}}}} +nc Tuple{+x0, Tuple{+u, Tuple{+a, Tuple{+j, Tuple{Tuple{+r, +r2}, +wk}}}}}:
      +v = So.Out(two, vs, w)
      +ze = {Equal.trans(Mu(), Me.Read(e, 0, 0), Me.Read(w, 0, 0), Some{0}, Fi.read(two, e, w, 0n, f, {==}, {==}, fv), st) : S.Control.is(e, 0, 0)}
      +sees = {Sa.sees(two, vs, w, sz) : Nx.Sees(two, w, So.Out(two, vs, w))}
      +count = {(Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, ({==}, (l44, (0, (l45, Inl{{==}}))))))))) : N.Entries.count(So.Out(two, vs, w), two, 0n, Nil{})}
      +lane = {moved(y, m, x, e0, w, v, two, sees, Sa.mode(0n, two, vs, w, sz), moved(y, m, x, e0, e, w, two, Fi.sees(two, e, w, f, fv), Fi.mode(two, e, w, f, fv), Ss2.held(y, B.One(m, x), x, e0, e, two, k, s1, f, rd, nc))) : Se.Lane.held(0n, y, Nil{}, B.One(m, x), x, m, e0, So.Out(two, vs, w), two)}
      +scan = {scanned(e0, w, v, two, sees, scanned(e0, e, w, two, Fi.sees(two, e, w, f, fv), Ss2.scan(two, e0, e, f, rd))) : N.Scan.same(e0, So.Out(two, vs, w), two)}
      +zero = {Equal.trans(Mu(), Me.Read(So.Out(two, vs, w), 0, 0), Me.Read(w, 0, 0), Some{0}, Equal.sym(Mu(), Me.Read(w, 0, 0), Me.Read(So.Out(two, vs, w), 0, 0), low(two, vs, w, 0n, sz, {==}, {==})), st) : S.Control.is(So.Out(two, vs, w), 0, 0)}
      (j, (False{}, (x0, (z, (u, (e0, (m, (Nil{}, (j, (hs, (a, (False{}, (False{}, ({==}, (Inl{{==}}, (((r, Unit{}), r2), (wk, ((Sa.machine.on(z, two, vs, w, sz, (cp, pz)), ((Inl{(Ri.high(two, e0, e, 0n, 0, {==}, {==}, rd, ze), Inl{zero})}, Inl{{==}}), Unit{})),
        (Nil{}, (Nil{}, (e0, (Unit{}, ((hs, {==}), (({==}, {==}), ((lane, scan), (count, (l20, (Unit{}, (Unit{}, ((Inr{(l21, ({==}, Np.spares(c)))}, Inl{l21}), (room, Unit{})))))))))))))))))))))))))))))))

def goes(+g: N.Prog, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +vs: Vs(), +e0: Mm.Buffers, +e: Mm.Buffers, +w: Mm.Buffers, +k: U32, +s1: {W.Size(e, 1) == Some{k} : Mu()}, +st: S.Control.is(w, 0, 0), +cp: S.Vars.cpu(vs, z), +pz: S.Placed(z), +room: N.Room.now(m, x, 0n),
  +f: A.Fits(N.Prog.two(g)), +rd: Qu.Rides(N.Prog.two(g), e0, e), +fv: B.Fives(N.Prog.two(g), e, w), +sz: So.Sized(N.Prog.two(g), w), b: Blank(N.Prog.two(g), So.Out(N.Prog.two(g), vs, w)), +nc: Se.Cap.now(0n, x, e, N.Prog.two(g)), h: Ca.Walk.read(g, c, m, x, hs, z, e0)) -> Goes(g, c, m, x, So.Out(N.Prog.two(g), vs, w)):
  goes.of(g, c, m, x, hs, z, vs, e0, e, w, k, s1, st, cp, pz, room, f, rd, fv, sz, b, nc, Bd.since(g, c, m, x, hs, z, e0, h))

# The task
# --------

# what the slice says of the task of the first lane
def Root(+two: Nat, +ep: U32, +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, two, G.At.epoch(), ep), Gc.And(S.Link.is(v, two, 17, 0), S.Link.is(v, two, G.At.park(), 0)))

# LEMMA
def task(+g: N.Prog, +ep: U32, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, +us: Mm.Buffers, +uw: S.View.of(us, 0n, N.Prog.two(g), v), r: Root(N.Prog.two(g), ep, v), b: Blank(N.Prog.two(g), v), h: Goes(g, c, m, x, v)) ->
  Hp.Ex(Nat, j => Hp.Ex(Bool, la => N.Task.goes.far(Some{N.Far.on{False{}, j, la}}, g, ep, Nil{}, B.One(m, x), us, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}))):
  match r b h:
    case Tuple{+l47, Tuple{+l17, +l119}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, +l103}}}} Tuple{+j, Tuple{+la, +go}}:
      (j, (la, (Unit{}, (v, (uw, (l47, ((l17, (l119, (0, (l103, (Unit{}, {==}))))), (x, ({==}, Inl{go})))))))))
