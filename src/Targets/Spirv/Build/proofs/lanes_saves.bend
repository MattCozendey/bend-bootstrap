import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/rows.bend as Ro
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_links.bend as Ln
import ./lanes_steps.bend as T
import ./lanes_say.bend as Sy
import ./lanes_control.bend as Lc
import ./lanes_failed.bend as Fd
import ./lanes_gives_back.bend as B
import ./lanes_fails.bend as F
import ./lanes_given_up.bend as Gu
import ./lanes_lane.bend as L

# A lane that failed saves its words
# ==================================
#
# The part of Save.code (./lanes_lane.bend) behind Fail.code. The lane has no entry there (F.Vars). It writes five words of the machine and six of its links, so Failed of ./lanes_failed.bend gives Gone of ./lanes_given_up.bend.

def Vars() -> Data:
  List<&2, U32>

def Rest() -> Sh.Code:
  G.Seq(Ma.Machine.save(), G.Seq(G.Skip(), L.Kept.code()))

# the variable i of vs
def V(+vs: Vars(), +i: U32) -> U32:
  T.D(vs, i)

def Low1(+vs: Vars()) -> St.Stores():
  [St.Store{0, 6, V(vs, Ma.Pc())}]

def Low2(+vs: Vars()) -> St.Stores():
  Con{St.Store{0, 7, V(vs, Ma.Fp())}, Low1(vs)}

def Low3(+vs: Vars()) -> St.Stores():
  Con{St.Store{0, 8, V(vs, Ma.Alt())}, Low2(vs)}

def Low4(+vs: Vars()) -> St.Stores():
  Con{St.Store{0, 9, V(vs, Ma.Sp())}, Low3(vs)}

def Low(+vs: Vars()) -> St.Stores():
  Con{St.Store{0, 10, V(vs, Ma.Acc())}, Low4(vs)}

def Up1(+r: U32) -> St.Stores():
  [St.Store{0, U32.add(r, 45), 0}]

def Up2(+r: U32) -> St.Stores():
  Con{St.Store{0, U32.add(r, 20), 0}, Up1(r)}

def Up3(+r: U32) -> St.Stores():
  Con{St.Store{0, U32.add(r, 21), 0}, Up2(r)}

def Up4(+r: U32, +vs: Vars()) -> St.Stores():
  Con{St.Store{0, U32.add(r, 22), V(vs, G.Spec())}, Up3(r)}

def Up5(+r: U32, +vs: Vars()) -> St.Stores():
  Con{St.Store{0, U32.add(r, 44), 0}, Up4(r, vs)}

def Up(+r: U32, +vs: Vars()) -> St.Stores():
  Con{St.Store{0, U32.add(r, G.At.ready()), V(vs, G.Ready())}, Up5(r, vs)}

# the buffers have the words that the save writes
def Low.room(+v: Mm.Buffers) -> Data:
  Gc.And(W.In(v, 0, 6), Gc.And(W.In(v, 0, 7), Gc.And(W.In(v, 0, 8), Gc.And(W.In(v, 0, 9), W.In(v, 0, 10)))))

def Up.room(+r: U32, +v: Mm.Buffers) -> Data:
  Gc.And(W.In(v, 0, U32.add(r, 45)), Gc.And(W.In(v, 0, U32.add(r, 20)), Gc.And(W.In(v, 0, U32.add(r, 21)), Gc.And(W.In(v, 0, U32.add(r, 22)), Gc.And(W.In(v, 0, U32.add(r, 44)), W.In(v, 0, U32.add(r, G.At.ready())))))))

def low.there(+vs: Vars(), +v: Mm.Buffers, h: Low.room(v)) -> St.There(Low(vs), v):
  match h:
    case (a, (b, (c, (d, e)))):
      (e, (d, (c, (b, (a, Unit{})))))

def up.there(+r: U32, +vs: Vars(), +v: Mm.Buffers, h: Up.room(r, v)) -> St.There(Up(r, vs), v):
  match h:
    case (a, (b, (c, (d, (e, f))))):
      (f, (e, (d, (c, (b, (a, Unit{}))))))

def up.after(+r: U32, +cs: St.Stores(), +v: Mm.Buffers, +t: St.There(cs, v), h: Up.room(r, v)) -> Up.room(r, St.After(cs, v)):
  match h:
    case (a, (b, (c, (d, (e, f))))):
      (St.after.in(cs, v, 0, U32.add(r, 45), t, a), (St.after.in(cs, v, 0, U32.add(r, 20), t, b), (St.after.in(cs, v, 0, U32.add(r, 21), t, c), (St.after.in(cs, v, 0, U32.add(r, 22), t, d), (St.after.in(cs, v, 0, U32.add(r, 44), t, e), St.after.in(cs, v, 0, U32.add(r, G.At.ready()), t, f))))))

def low.after(+cs: St.Stores(), +v: Mm.Buffers, +t: St.There(cs, v), h: Low.room(v)) -> Low.room(St.After(cs, v)):
  match h:
    case (a, (b, (c, (d, e)))):
      (St.after.in(cs, v, 0, 6, t, a), (St.after.in(cs, v, 0, 7, t, b), (St.after.in(cs, v, 0, 8, t, c), (St.after.in(cs, v, 0, 9, t, d), St.after.in(cs, v, 0, 10, t, e)))))

# The run
# -------

def H5() -> Sh.Code:
  G.Hold(G.K(G.At.ready()), G.V(G.Ready()), Ma.End())

def H4() -> Sh.Code:
  G.Hold(G.K(44), G.V(G.Fc()), H5())

def H3() -> Sh.Code:
  G.Hold(G.K(22), G.V(G.Spec()), H4())

def H2() -> Sh.Code:
  G.Hold(G.K(21), G.V(G.Join()), H3())

def H1() -> Sh.Code:
  G.Hold(G.K(20), G.V(G.Ent()), H2())

def M4() -> Sh.Code:
  Ma.Put(0, G.K(10), G.V(Ma.Acc()), Ma.End())

def M3() -> Sh.Code:
  Ma.Put(0, G.K(9), G.V(Ma.Sp()), M4())

def M2() -> Sh.Code:
  Ma.Put(0, G.K(8), G.V(Ma.Alt()), M3())

def M1() -> Sh.Code:
  Ma.Put(0, G.K(7), G.V(Ma.Fp()), M2())

def Skip.test() -> Sh.Exp:
  Ma.And(Ma.Lt(G.V(G.Fc()), G.V(G.Ripe())), Ma.Lt(G.V(G.Fc()), G.K(8)))

def Skip.then() -> Sh.Code:
  G.When(Ma.Eq(G.Entry.rec(G.V(G.Fc())), G.K(0)), Ma.Let(G.Fc(), Ma.Add(G.V(G.Fc()), G.K(1)), Ma.End()))

def Us() -> Le.Sets():
  F.Vars()

def spot(+vs: Vars(), +cs: St.Stores(), +v: Mm.Buffers, +r: U32, +i: U32, hr: S.Vars.has(vs, G.Rel(), r)) -> T.Ev(Ma.Add(G.V(G.Rel()), G.K(i)), Us(), vs, cs, v, U32.add(r, i)):
  T.ev.op(Sh.Bin.add{}, G.V(G.Rel()), G.K(i), Us(), vs, cs, v, r, i, U32.add(r, i), hr, {==}, {==})

def ups(+vs: Vars(), +v: Mm.Buffers, +r: U32, +ro: Le.Room(vs), +hr: S.Vars.has(vs, G.Rel(), r), h: Up.room(r, v)) -> T.Go(L.Kept.code(), Us(), vs, Nil{}, v, Some{Me.St{Le.Puts(Us(), vs), St.After(Up(r, vs), v)}}):
  match h:
    case (+a, (+b, (+c, (+d, (+f, +g))))):
      +e = {Some{Me.St{Le.Puts(Us(), vs), St.After(Up(r, vs), v)}} : R.End()}
      +t1 = {(a, Unit{}) : St.There(Up1(r), v)}
      +t2 = {(b, t1) : St.There(Up2(r), v)}
      +t3 = {(c, t2) : St.There(Up3(r), v)}
      +t4 = {(d, t3) : St.There(Up4(r, vs), v)}
      +t5 = {(f, t4) : St.There(Up5(r, vs), v)}
      T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(45)), G.V(G.Ripe()), H1(), Us(), vs, Nil{}, v, U32.add(r, 45), 0, e, ro, {==}, Unit{}, spot(vs, Nil{}, v, r, 45, hr), {==}, a,
      T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(20)), G.V(G.Ent()), H2(), Us(), vs, Up1(r), v, U32.add(r, 20), 0, e, ro, {==}, t1, spot(vs, Up1(r), v, r, 20, hr), {==}, b,
      T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(21)), G.V(G.Join()), H3(), Us(), vs, Up2(r), v, U32.add(r, 21), 0, e, ro, {==}, t2, spot(vs, Up2(r), v, r, 21, hr), {==}, c,
      T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(22)), G.V(G.Spec()), H4(), Us(), vs, Up3(r), v, U32.add(r, 22), V(vs, G.Spec()), e, ro, {==}, t3, spot(vs, Up3(r), v, r, 22, hr), T.held(vs, G.Spec(), ro, {==}), d,
      T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(44)), G.V(G.Fc()), H5(), Us(), vs, Up4(r, vs), v, U32.add(r, 44), 0, e, ro, {==}, t4, spot(vs, Up4(r, vs), v, r, 44, hr), {==}, f,
      T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(G.At.ready())), G.V(G.Ready()), Ma.End(), Us(), vs, Up5(r, vs), v, U32.add(r, G.At.ready()), V(vs, G.Ready()), e, ro, {==}, t5, spot(vs, Up5(r, vs), v, r, G.At.ready(), hr), T.held(vs, G.Ready(), ro, {==}), g, {==}))))))

# there is no entry, so nothing is skipped
def skips(+vs: Vars(), +v: Mm.Buffers, +ro: Le.Room(vs)) -> T.Go(G.Skip(), Us(), vs, Nil{}, v, Some{Me.St{Le.Puts(Us(), vs), v}}):
  T.go.no(Skip.test(), Skip.then(), Us(), vs, Nil{}, v, 0, ro, {==}, Unit{}, {==}, {==})

def lows(+vs: Vars(), +v: Mm.Buffers, +ro: Le.Room(vs), h: Low.room(v)) -> T.Go(Ma.Machine.save(), Us(), vs, Nil{}, v, Some{Me.St{Le.Puts(Us(), vs), St.After(Low(vs), v)}}):
  match h:
    case (+a, (+b, (+c, (+d, +f)))):
      +e = {Some{Me.St{Le.Puts(Us(), vs), St.After(Low(vs), v)}} : R.End()}
      +t1 = {(a, Unit{}) : St.There(Low1(vs), v)}
      +t2 = {(b, t1) : St.There(Low2(vs), v)}
      +t3 = {(c, t2) : St.There(Low3(vs), v)}
      +t4 = {(d, t3) : St.There(Low4(vs), v)}
      T.go.put(0, G.K(6), G.V(Ma.Pc()), M1(), Us(), vs, Nil{}, v, 6, V(vs, Ma.Pc()), e, ro, {==}, Unit{}, {==}, T.held(vs, Ma.Pc(), ro, {==}), a,
      T.go.put(0, G.K(7), G.V(Ma.Fp()), M2(), Us(), vs, Low1(vs), v, 7, V(vs, Ma.Fp()), e, ro, {==}, t1, {==}, T.held(vs, Ma.Fp(), ro, {==}), b,
      T.go.put(0, G.K(8), G.V(Ma.Alt()), M3(), Us(), vs, Low2(vs), v, 8, V(vs, Ma.Alt()), e, ro, {==}, t2, {==}, T.held(vs, Ma.Alt(), ro, {==}), c,
      T.go.put(0, G.K(9), G.V(Ma.Sp()), M4(), Us(), vs, Low3(vs), v, 9, V(vs, Ma.Sp()), e, ro, {==}, t3, {==}, T.held(vs, Ma.Sp(), ro, {==}), d,
      T.go.put(0, G.K(10), G.V(Ma.Acc()), Ma.End(), Us(), vs, Low4(vs), v, 10, V(vs, Ma.Acc()), e, ro, {==}, t4, {==}, T.held(vs, Ma.Acc(), ro, {==}), f, {==})))))

def rests(+vs: Vars(), +v: Mm.Buffers, +r: U32, +ro: Le.Room(vs), +hr: S.Vars.has(vs, G.Rel(), r), +h: Low.room(v), +g: Up.room(r, v)) -> {R.Run(Rest(), 0, 0, Le.Puts(Us(), vs), v) == Some{Me.St{Le.Puts(Us(), vs), St.After(Up(r, vs), St.After(Low(vs), v))}} : R.End()}:
  +ws = Le.Puts(Us(), vs)
  +m = St.After(Low(vs), v)
  +e = {Some{Me.St{ws, St.After(Up(r, vs), m)}} : R.End()}
  Equal.trans(R.End(), R.Run(Rest(), 0, 0, ws, v), R.Run(G.Seq(G.Skip(), L.Kept.code()), 0, 0, ws, m), e, Le.seq(Ma.Machine.save(), G.Seq(G.Skip(), L.Kept.code()), 0, ws, v, ws, m, lows(vs, v, ro, h)),
    Equal.trans(R.End(), R.Run(G.Seq(G.Skip(), L.Kept.code()), 0, 0, ws, m), R.Run(L.Kept.code(), 0, 0, ws, m), e, Le.seq(G.Skip(), L.Kept.code(), 0, ws, m, ws, m, skips(vs, m, ro)), ups(vs, m, r, ro, hr, up.after(r, Low(vs), v, low.there(vs, v, h), g))))

# What it leaves
# --------------

def in.size(+two: Nat, +i: Nat, h: Gc.Le(1n+i, 128n)) -> Gc.Le(1n+Nat.add(Sl.Slice.links(two), i), Sl.Slice.size(two)):
  %K.add.comm(Sl.Slice.links(two), 128n) : Gc.Le(1n+Nat.add(Sl.Slice.links(two), i), _)
  %K.add.succ(Sl.Slice.links(two), i) : Gc.Le(_, Nat.add(Sl.Slice.links(two), 128n))
  K.le.mono(Sl.Slice.links(two), 1n+i, 128n, h)

# a link stays when the machine is saved
def low.link(+vs: Vars(), +v: Mm.Buffers, +two: Nat, +i: Nat, +x: U32, +sm: Sw.Small(two), +t: St.There(Low(vs), v), hi: Gc.Le(1n+i, 128n), h: S.Link.is(v, two, Gr.U(i), x)) -> S.Link.is(St.After(Low(vs), v), two, Gr.U(i), x):
  Lc.link(Low(vs), v, two, i, Sl.Slice.links(two), Sl.Slice.size(two), x, t,
    ((10n, ({==}, ({==}, Inl{{==}}))), ((9n, ({==}, ({==}, Inl{{==}}))), ((8n, ({==}, ({==}, Inl{{==}}))), ((7n, ({==}, ({==}, Inl{{==}}))), ((6n, ({==}, ({==}, Inl{{==}}))), Unit{}))))),
    Ln.fits(two, sm), K.le.add(Sl.Slice.links(two), i), in.size(two, i, hi), h)

# it is none of the six links that the save writes
def Other(+i: U32) -> Data:
  Gc.And({U32.is_eq(45, i) == False{} : Bool}, Gc.And({U32.is_eq(20, i) == False{} : Bool}, Gc.And({U32.is_eq(21, i) == False{} : Bool}, Gc.And({U32.is_eq(22, i) == False{} : Bool}, Gc.And({U32.is_eq(44, i) == False{} : Bool}, {U32.is_eq(G.At.ready(), i) == False{} : Bool})))))

def up.link(+vs: Vars(), +v: Mm.Buffers, +r: U32, +i: U32, +x: U32, +t: St.There(Up(r, vs), v), o: Other(i), h: {Me.Read(v, 0, U32.add(r, i)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(St.After(Up(r, vs), v), 0, U32.add(r, i)) == Some{x} : Maybe<&2, U32>}:
  match o:
    case (a, (b, (c, (d, (e, f))))):
      +j = U32.add(r, i)
      Sy.got(Up(r, vs), v, 0, j, x, t, Sy.under(U32.add(r, G.At.ready()), V(vs, G.Ready()), j, x, Up5(r, vs), v, T.far(r, G.At.ready(), i, f), Sy.under(U32.add(r, 44), 0, j, x, Up4(r, vs), v, T.far(r, 44, i, e),
        Sy.under(U32.add(r, 22), V(vs, G.Spec()), j, x, Up3(r), v, T.far(r, 22, i, d), Sy.under(U32.add(r, 21), 0, j, x, Up2(r), v, T.far(r, 21, i, c), Sy.under(U32.add(r, 20), 0, j, x, Up1(r), v, T.far(r, 20, i, b),
          Sy.under(U32.add(r, 45), 0, j, x, Nil{}, v, T.far(r, 45, i, a), h)))))))

def fc.zero(+vs: Vars(), +v: Mm.Buffers, +r: U32, +t: St.There(Up(r, vs), v)) -> {Me.Read(St.After(Up(r, vs), v), 0, U32.add(r, 44)) == Some{0} : Maybe<&2, U32>}:
  +j = U32.add(r, 44)
  Sy.got(Up(r, vs), v, 0, j, 0, t, Sy.under(U32.add(r, G.At.ready()), V(vs, G.Ready()), j, 0, Up5(r, vs), v, T.far(r, G.At.ready(), 44, {==}), Sy.top(0, j, 0, Up4(r, vs), v, {==})))

def ripe.zero(+vs: Vars(), +v: Mm.Buffers, +r: U32, +t: St.There(Up(r, vs), v)) -> {Me.Read(St.After(Up(r, vs), v), 0, U32.add(r, 45)) == Some{0} : Maybe<&2, U32>}:
  +j = U32.add(r, 45)
  Sy.got(Up(r, vs), v, 0, j, 0, t, Sy.under(U32.add(r, G.At.ready()), V(vs, G.Ready()), j, 0, Up5(r, vs), v, T.far(r, G.At.ready(), 45, {==}), Sy.under(U32.add(r, 44), 0, j, 0, Up4(r, vs), v, T.far(r, 44, 45, {==}),
    Sy.under(U32.add(r, 22), V(vs, G.Spec()), j, 0, Up3(r), v, T.far(r, 22, 45, {==}), Sy.under(U32.add(r, 21), 0, j, 0, Up2(r), v, T.far(r, 21, 45, {==}), Sy.under(U32.add(r, 20), 0, j, 0, Up1(r), v, T.far(r, 20, 45, {==}), Sy.top(0, j, 0, Nil{}, v, {==})))))))

def low.never(+vs: Vars(), +v: Mm.Buffers, t: St.There(Low(vs), v)) -> Fd.Never.two(v, St.After(Low(vs), v)):
  (Low(vs), ({==}, (t, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{}))))))))

def up.never(+vs: Vars(), +v: Mm.Buffers, +r: U32, t: St.There(Up(r, vs), v)) -> Fd.Never.two(v, St.After(Up(r, vs), v)):
  (Up(r, vs), ({==}, (t, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{})))))))))

def gone(+vs: Vars(), +v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +id: Nat, +b: U32, +sm: Sw.Small(two), +tl: St.There(Low(vs), u), +tu: St.There(Up(Fd.Rl(two), vs), St.After(Low(vs), u)), +nv: Fd.Never.two(v, u), a: S.Link.is(u, two, G.At.echo(), Sy.Back(id, b)), c: S.Link.is(u, two, U32.inc(G.At.echo()), 3), d: S.Link.is(u, two, 17, 0)) ->
  Gu.Gone(v, St.After(Up(Fd.Rl(two), vs), St.After(Low(vs), u)), two, id, b):
  +r = Fd.Rl(two)
  +m = St.After(Low(vs), u)
  ((up.link(vs, m, r, G.At.echo(), Sy.Back(id, b), tu, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), low.link(vs, u, two, 104n, Sy.Back(id, b), sm, tl, {==}, a)),
    (up.link(vs, m, r, U32.inc(G.At.echo()), 3, tu, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), low.link(vs, u, two, 105n, 3, sm, tl, {==}, c)),
      up.link(vs, m, r, 17, 0, tu, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), low.link(vs, u, two, 17n, 0, sm, tl, {==}, d)))),
    ((fc.zero(vs, m, r, tu), ripe.zero(vs, m, r, tu)), Fd.never.then(v, m, St.After(Up(r, vs), m), Fd.never.then(v, u, m, nv, low.never(vs, u, tl)), up.never(vs, m, r, tu))))

# LEMMA: FAILED PLUS THE SAVE GIVES GONE. v: the view before the lane gave its work back, u: after that
def saves(+vs: Vars(), +v: Mm.Buffers, +u: Mm.Buffers, +q: Bool, +end: U32, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32, +fc: U32, +ready: U32, +sm: Sw.Small(two), +ro: Le.Room(vs), +hr: S.Vars.has(vs, G.Rel(), Fd.Rl(two)), +lo: Low.room(v), +up: Up.room(Fd.Rl(two), v), fd: Fd.Failed(v, u, q, end, two, id, es, b, fc, ready)) ->
  Hp.Ex(Me.St, y => Gc.And({R.Run(Rest(), 0, 0, Le.Puts(F.Vars(), vs), u) == Some{y} : R.End()}, Gu.Gone(v, C.St.bs(y), two, id, b))):
  match fd:
    case (_, ((_, (+a, (+c, +d))), ((_, +nv), _))):
      (+cs, (+e, (+t, _))) = nv
      +lu = {(%Equal.sym(Mm.Buffers, u, St.After(cs, v), e) : Low.room(_); low.after(cs, v, t, lo)) : Low.room(u)}
      +pu = {(%Equal.sym(Mm.Buffers, u, St.After(cs, v), e) : Up.room(Fd.Rl(two), _); up.after(Fd.Rl(two), cs, v, t, up)) : Up.room(Fd.Rl(two), u)}
      +tl = {low.there(vs, u, lu) : St.There(Low(vs), u)}
      (Me.St{Le.Puts(F.Vars(), vs), St.After(Up(Fd.Rl(two), vs), St.After(Low(vs), u))}, (rests(vs, u, Fd.Rl(two), ro, hr, lu, pu),
        gone(vs, v, u, two, id, b, sm, tl, up.there(Fd.Rl(two), vs, St.After(Low(vs), u), up.after(Fd.Rl(two), Low(vs), u, tl, pu)), nv, a, c, d)))

# All of Save.code
# ----------------

def code.is() -> {L.Save.code() == B.Ends(Rest()) : Sh.Code}:
  {==}

def next(+vs: Vars(), +ws: Vars(), +v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +id: Nat, +b: U32, +e: {R.Run(B.Ends(Rest()), 0, 0, vs, v) == R.Run(Rest(), 0, 0, Le.Puts(F.Vars(), ws), u) : R.End()},
  h: Hp.Ex(Me.St, y => Gc.And({R.Run(Rest(), 0, 0, Le.Puts(F.Vars(), ws), u) == Some{y} : R.End()}, Gu.Gone(v, C.St.bs(y), two, id, b)))) -> Hp.Ex(Me.St, y => Gc.And({R.Run(L.Save.code(), 0, 0, vs, v) == Some{y} : R.End()}, Gu.Gone(v, C.St.bs(y), two, id, b))):
  match h:
    case (+y, (+f, g)):
      (y, (Equal.trans(R.End(), R.Run(L.Save.code(), 0, 0, vs, v), R.Run(Rest(), 0, 0, Le.Puts(F.Vars(), ws), u), Some{y}, e, f), g))

def joined(+vs: Vars(), +ws: Vars(), +v: Mm.Buffers, +q: Bool, +end: U32, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32, +fc: U32, +ready: U32, +sm: Sw.Small(two), +ro: Le.Room(ws), +hr: S.Vars.has(ws, G.Rel(), Fd.Rl(two)), +lo: Low.room(v), +up: Up.room(Fd.Rl(two), v),
  h: Hp.Ex(Mm.Buffers, u => Gc.And({R.Run(B.Ends(Rest()), 0, 0, vs, v) == R.Run(Rest(), 0, 0, Le.Puts(F.Vars(), ws), u) : R.End()}, Fd.Failed(v, u, q, end, two, id, es, b, fc, ready)))) ->
    Hp.Ex(Me.St, y => Gc.And({R.Run(L.Save.code(), 0, 0, vs, v) == Some{y} : R.End()}, Gu.Gone(v, C.St.bs(y), two, id, b))):
  match h:
    case (+u, (+e, fd)):
      next(vs, ws, v, u, two, id, b, e, saves(ws, v, u, q, end, two, id, es, b, fc, ready, sm, ro, hr, lo, up, fd))

# STATEMENT. A lane whose work failed saves its words. The premises are those of Failed.law, and that the slice has the words that the save writes
def Saves.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+v: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+es: List<&2, S.Entry> -> @+k: Nat -> @+b: U32 -> @+ready: U32 -> @+fail: U32 -> @+me: U32 -> @+aside: U32 -> @+end: U32 ->
    {U32.is_ne(F.Fails(B.Fail(B.Is.wrong(me, aside, end), fail), me, aside), 0) == True{} : Bool} -> Sw.Small(two) -> Le.Room(vs) -> F.Known(vs, Fd.Rl(two), b, Gr.U(k), ready, fail, me, aside) -> S.View.of(bs, l, two, v) -> S.Control.is(v, 0, end) ->
      S.Own.at(Some{S.Own{id, o, fs}}, v, two) -> S.Offers.at(es, v, two, Gr.U(66n)) -> Gc.Le(1n+List.length(&2, S.Entry, es), 8n) -> Gc.Le(k, 1n+List.length(&2, S.Entry, es)) -> Fd.Records.in(es, b, v) -> {N.fits(Nu.n32(), Fd.End(id)) == True{} : Bool} -> W.In(v, 1, Sy.Note.at(id, b)) ->
        Low.room(v) -> Up.room(Fd.Rl(two), v) -> Hp.Ex(Me.St, y => Gc.And({R.Run(L.Save.code(), 0, 0, vs, v) == Some{y} : R.End()}, Gu.Gone(v, C.St.bs(y), two, id, b)))

def rel(+vs: Vars(), +rl: U32, +b: U32, +fc: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, k: F.Known(vs, rl, b, fc, ready, fail, me, aside)) -> S.Vars.has(vs, G.Rel(), rl):
  match k:
    case (hr, _):
      hr

def saves.law() -> Saves.law():
  +vs => +bs => +v => +two => +l => +id => +o => +fs => +es => +k => +b => +ready => +fail => +me => +aside => +end => +f => +sm => +r => +kn => +vw => +hc => +ho => +hs => +n8 => +le => +rm => +hi => +wn => +lo => +up =>
    +q = B.Is.wrong(me, aside, end)
    joined(vs, B.Vars(q, vs), v, q, end, two, id, es, b, Gr.U(k), ready, sm, B.room(q, vs, r), rel(B.Vars(q, vs), Fd.Rl(two), b, Gr.U(k), ready, B.Fail(q, fail), me, aside, B.known(q, vs, Fd.Rl(two), b, Gr.U(k), ready, fail, me, aside, r, kn)), lo, up,
      Fd.failed.of(Rest())(vs)(bs)(v)(two)(l)(id)(o)(fs)(es)(k)(b)(ready)(fail)(me)(aside)(end)(f)(sm)(r)(kn)(vw)(hc)(ho)(hs)(n8)(le)(rm)(hi)(wn))
