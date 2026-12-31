# The call beside, at the start of it
# ===================================
#
# Beside of ../../Machine/group.bend: a call goes on under the frame KL while the lane is in the frame of its last entry. The walk down finds the frame of the call beside (a premise, J.Walks), and then
# the code goes on by what the last entry is: Rest(). Here is the head that all cases have (head), the frame of the last entry in the memory after it is written again (words, swap), and the first
# case: the own work of a lane comes to its call beside (own.law), which is Beside.own.law of ./lanes_jumps.bend.
#
# Owned() says more than that law: which words of the memory changed (S.Wrote). The other lanes and the shown cells need it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/exp.bend as Ex
import ../../Code/impl.bend as Cd
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr
import ./lanes_note_run.bend as Nr
import ../../Machine/impl.bend as Ma
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_jumps_proof.bend as Jp
import ./lanes_note_law.bend as Nl
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_popped.bend as Pd

# The code in parts
# -----------------

def Last() -> Sh.Exp:
  Ma.Sub(G.V(G.Ent()), G.K(1))

# the first lane runs the call beside itself, when it may not leave its place
def Alone() -> Sh.Code:
  G.Hold(G.K(G.At.solo()), G.K(0), G.Hold(G.Last(1), G.K(2), Ma.Let(G.Spec(), G.V(G.Ent()), G.Tops())))

def Asks() -> Sh.Exp:
  Ma.And(Ma.And(Ma.And(Ma.Eq(G.M(G.K(G.At.solo())), G.K(0)), Ma.Ne(G.V(Ma.Left()), G.K(0))), Ma.Eq(G.V(G.Wish()), G.K(0))), Ma.And(Ma.Eq(G.V(G.Flat()), G.K(0)), Ma.And(Ma.Eq(G.Reg(18), G.Reg(G.Reg.lim())), Ma.Lt(Ma.Add(G.Reg(16), G.Park.bytes()), G.Reg(18)))))

def Stays() -> Sh.Code:
  Sh.Code.if{Asks(), G.Park(), Alone(), Ma.End()}

def Waits() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.J()), G.K(3)), G.Pop(), Sh.Code.if{G.Lent(), G.Leave(), G.Root.put(Last(), G.V(G.GL()), G.V(G.GH()), Stays()), Ma.End()}, Ma.End()}

def Offers() -> Sh.Code:
  Ma.Let(G.J(), G.Rec(G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank()))), Sh.Code.if{Ma.Join(G.Entry.done(Last()), Ma.Eq(G.V(G.J()), G.K(2))), G.Deliver.last(), Waits(), Ma.End()})

def Own() -> Sh.Code:
  G.Root.put(Last(), G.V(G.GL()), G.V(G.GH()), Ma.Let(G.Watch(), G.V(G.GL()), Ma.End()))

def Lost() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.GiveUp(), G.Pop(), Ma.End()}

def Found() -> Sh.Exp:
  Ma.And(G.V(G.Came()), Ma.Ne(G.V(G.GL()), G.K(0)))

def Rest() -> Sh.Code:
  Sh.Code.if{Found(), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), Own(), Offers(), Ma.End()}, Lost(), Ma.End()}

# 1 + n steps down, and then d
def Down(n: Nat, d: Sh.Code) -> Sh.Code:
  match n:
    case 0n:
      G.Seq(G.Below(), d)
    case 1n+p:
      G.Seq(G.Below(), Down(p, d))

def Falls(n: Nat) -> Sh.Code:
  match n:
    case 0n:
      G.Below()
    case 1n+p:
      G.Seq(G.Below(), Falls(p))

# The walk, then the rest
# -----------------------

def on(m: R.End(), -f: List<&2, U32> -> Mm.Buffers -> R.End(), -g: List<&2, U32> -> Mm.Buffers -> R.End(), -z: Me.St, -e: R.End(), h: {Me.St.then(m, f) == Some{z} : R.End()}, ih: @+ys: List<&2, U32> -> @+w: Mm.Buffers -> {f(ys)(w) == Some{z} : R.End()} -> {g(ys)(w) == e : R.End()}) -> {Me.St.then(m, g) == e : R.End()}:
  match m h:
    case None{} h0:
      K.none.some(Me.St, {Me.St.then(None{}, g) == e : R.End()}, z, h0)
    case Some{Me.St{+ys, +w}} h0:
      ih(ys)(w)(h0)

# the steps end in ws and u: then d goes on from there
def falls(n: Nat, +d: Sh.Code, +xs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, h: J.Runs(Falls(n), xs, v, ws, u)) -> {Me.Code.run(Down(n, d), 0, 0, 0, xs, v) == Me.Code.run(d, 0, 0, 0, ws, u) : R.End()}:
  match n h:
    case 0n h0:
      Le.seq(G.Below(), d, 0, xs, v, ws, u, h0)
    case 1n+(+p) h0:
      on(Me.Code.run(G.Below(), 0, 0, 0, xs, v), ys => w => Me.Code.run(Falls(p), 0, 0, 0, ys, w), ys => w => Me.Code.run(Down(p, d), 0, 0, 0, ys, w), Me.St{ws, u}, Me.Code.run(d, 0, 0, 0, ws, u), h0, +ys => +w => k => falls(p, d, ys, w, ws, u, k))

# Questions
# ---------

def if.yes(+a: Sh.Exp, +d: Sh.Code, +f: Sh.Code, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +x: U32, +e: R.End(), r: Le.Room(vs), g: Le.Yes(Le.Sets.ok(us)), t: St.There(cs, v), h: T.Ev(a, us, vs, cs, v, x), y: {U32.is_ne(x, 0) == True{} : Bool}, next: T.Go(d, us, vs, cs, v, e)) ->
  T.Go(Sh.Code.if{a, d, f, Ma.End()}, us, vs, cs, v, e):
  +o = Me.Code.run(d, 0, 0, 0, Le.Puts(us, vs), St.After(cs, v))
  R.if.yes(o => {o == e : R.End()}, a, d, f, Ma.End(), 0, 0, Le.Puts(us, vs), St.After(cs, v), x, T.ev.is(a, us, vs, cs, v, x, r, g, t, h), y, Equal.trans(R.End(), R.Then(o, Ma.End(), 0, 0), o, e, Jp.nothing(o, 0, 0), next))

def if.no(+a: Sh.Exp, +d: Sh.Code, +f: Sh.Code, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +x: U32, +e: R.End(), r: Le.Room(vs), g: Le.Yes(Le.Sets.ok(us)), t: St.There(cs, v), h: T.Ev(a, us, vs, cs, v, x), y: {U32.is_ne(x, 0) == False{} : Bool}, next: T.Go(f, us, vs, cs, v, e)) ->
  T.Go(Sh.Code.if{a, d, f, Ma.End()}, us, vs, cs, v, e):
  +o = Me.Code.run(f, 0, 0, 0, Le.Puts(us, vs), St.After(cs, v))
  R.if.no(o => {o == e : R.End()}, a, d, f, Ma.End(), 0, 0, Le.Puts(us, vs), St.After(cs, v), x, T.ev.is(a, us, vs, cs, v, x, r, g, t, h), y, Equal.trans(R.End(), R.Then(o, Ma.End(), 0, 0), o, e, Jp.nothing(o, 0, 0), next))

# The start
# ---------

def one.less(+p: Nat) -> {U32.sub(Gr.U(1n+p), 1) == Gr.U(p) : U32}:
  Gr.eq([p], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.k{1}}, Gr.G.n{Li.E.v{0n}}, {==})

# the number of the last entry
def last(+us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +p: Nat, he: T.Ev(G.V(G.Ent()), us, vs, cs, v, Gr.U(1n+p))) -> T.Ev(Last(), us, vs, cs, v, Gr.U(p)):
  %one.less(p) : T.Ev(Last(), us, vs, cs, v, _)
  T.ev.op(Sh.Bin.sub{}, G.V(G.Ent()), G.K(1), us, vs, cs, v, Gr.U(1n+p), 1, U32.sub(Gr.U(1n+p), 1), he, {==}, {==})

# where its frame is
def place(+us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +b: Nat, +p: Nat, +q: Nat, +fq: Wa.Fits16(q), +le: Nl.Long(b, q), hr: {St.Get(cs, v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}, he: T.Ev(G.V(G.Ent()), us, vs, cs, v, Gr.U(1n+p))) ->
  T.Ev(G.Root(Last()), us, vs, cs, v, Ls.At(Nl.Spot(b, p))):
  %Nl.root(b, p) : T.Ev(G.Root(Last()), us, vs, cs, v, _)
  Nr.root(Last(), us, vs, cs, v, Cd.Low8(Nat.add(960n, b)), Ls.At(Nat.add(960n, b)), Gr.U(p), hr, Nl.base.shr(b, q, fq, le), last(us, vs, cs, v, p, he))

def Us6(+l: U32, +h: U32) -> Le.Sets():
  [Le.Known{G.T(), 1}, Le.Known{G.CH(), h}, Le.Known{G.CL(), l}, Le.Known{G.Came(), 0}, Le.Known{G.GL(), 0}, Le.Known{G.Join(), 0}]

def Us7(+l: U32, +h: U32, +z: U32) -> Le.Sets():
  Con{Le.Known{G.Stop(), z}, Us6(l, h)}

# where the walk stops: the frame below that of the last entry
def Stops() -> Sh.Exp:
  Sh.Exp.at{1, Ma.Add(Ma.Shr(Sh.Exp.at{1, G.Root(Last())}, 2), G.K(2))}

def stops(+us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +b: Nat, +p: Nat, +q: Nat, +w: U32, +z: U32, +fq: Wa.Fits16(q), +le: Nl.Long(b, q), hr: {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}, he: T.Ev(G.V(G.Ent()), us, vs, Nil{}, v, Gr.U(1n+p)),
  hw: {Me.Read(v, 1, Ls.At(Nl.Spot(b, p))) == Some{w} : Maybe<&2, U32>}, hz: {Me.Read(v, 1, U32.add(U32.shrn(w, 2n), 2)) == Some{z} : Maybe<&2, U32>}) -> T.Ev(Stops(), us, vs, Nil{}, v, z):
  +in1 = {Sh.Exp.at{1, G.Root(Last())} : Sh.Exp}
  T.ev.at(1, Ma.Add(Ma.Shr(in1, 2), G.K(2)), us, vs, Nil{}, v, U32.add(U32.shrn(w, 2n), 2), z,
    T.ev.op(Sh.Bin.add{}, Ma.Shr(in1, 2), G.K(2), us, vs, Nil{}, v, U32.shrn(w, 2n), 2, U32.add(U32.shrn(w, 2n), 2),
      T.ev.op(Sh.Bin.shr{}, in1, G.K(2), us, vs, Nil{}, v, w, 2, U32.shrn(w, 2n), T.ev.at(1, G.Root(Last()), us, vs, Nil{}, v, Ls.At(Nl.Spot(b, p)), w, place(us, vs, Nil{}, v, b, p, q, fq, le, hr, he), hw), {==}, T.shr(w)), {==}, {==}), hz)

# LEMMA: Beside comes to Rest() in the variables ws where the walk ended
def head(+vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +b: Nat, +p: Nat, +q: Nat, +l: U32, +h: U32, +w: U32, +z: U32, +e: R.End(), +room: Le.Room(vs), +fq: Wa.Fits16(q), +le: Nl.Long(b, q), hr: {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}, he: S.Vars.has(vs, G.Ent(), Gr.U(1n+p)), hl: S.Vars.has(vs, G.KL(), l), hh: S.Vars.has(vs, G.KH(), h),
  hw: {Me.Read(v, 1, Ls.At(Nl.Spot(b, p))) == Some{w} : Maybe<&2, U32>}, hz: {Me.Read(v, 1, U32.add(U32.shrn(w, 2n), 2)) == Some{z} : Maybe<&2, U32>}, walk: J.Runs(Falls(4n), J.Walk.vars(vs, l, h, z), v, ws, v), next: {Me.Code.run(Rest(), 0, 0, 0, ws, v) == e : R.End()}) -> {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == e : R.End()}:
  +d7 = {Down(4n, Rest()) : Sh.Code}
  +d6 = {Ma.Let(G.Stop(), Stops(), d7) : Sh.Code}
  +d5 = {Ma.Let(G.T(), G.K(1), d6) : Sh.Code}
  +d4 = {Ma.Let(G.CH(), G.V(G.KH()), d5) : Sh.Code}
  +d3 = {Ma.Let(G.CL(), G.V(G.KL()), d4) : Sh.Code}
  +d2 = {Ma.Let(G.Came(), G.K(0), d3) : Sh.Code}
  +d1 = {Ma.Let(G.GL(), G.K(0), d2) : Sh.Code}
  +u1 = {[Le.Known{G.Join(), 0}] : Le.Sets()}
  +u2 = {Con{Le.Known{G.GL(), 0}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.Came(), 0}, u2} : Le.Sets()}
  +u4 = {Con{Le.Known{G.CL(), l}, u3} : Le.Sets()}
  +u5 = {Con{Le.Known{G.CH(), h}, u4} : Le.Sets()}
  T.go.set(G.Join(), G.K(0), d1, Nil{}, vs, Nil{}, v, 0, e, room, {==}, Unit{}, {==},
    T.go.set(G.GL(), G.K(0), d2, u1, vs, Nil{}, v, 0, e, room, {==}, Unit{}, {==},
      T.go.set(G.Came(), G.K(0), d3, u2, vs, Nil{}, v, 0, e, room, {==}, Unit{}, {==},
        T.go.set(G.CL(), G.V(G.KL()), d4, u3, vs, Nil{}, v, l, e, room, {==}, Unit{}, hl,
          T.go.set(G.CH(), G.V(G.KH()), d5, u4, vs, Nil{}, v, h, e, room, {==}, Unit{}, hh,
            T.go.set(G.T(), G.K(1), d6, u5, vs, Nil{}, v, 1, e, room, {==}, Unit{}, {==},
              T.go.set(G.Stop(), Stops(), d7, Us6(l, h), vs, Nil{}, v, z, e, room, {==}, Unit{}, stops(Us6(l, h), vs, v, b, p, q, w, z, fq, le, hr, he, hw, hz),
                Equal.trans(R.End(), Me.Code.run(d7, 0, 0, 0, J.Walk.vars(vs, l, h, z), v), Me.Code.run(Rest(), 0, 0, 0, ws, v), e, falls(4n, Rest(), J.Walk.vars(vs, l, h, z), v, ws, v, walk), next))))))))

# The walk found the frame
# ------------------------

def not.zero(+g: U32, h: {U32.is_eq(g, 0) == False{} : Bool}) -> {Bool.and(True{}, U32.is_ne(g, 0)) == True{} : Bool}:
  Equal.cong(Bool, Bool, x => Bool.not(x), U32.is_eq(g, 0), False{}, h)

def found(+ws: List<&2, U32>, +v: Mm.Buffers, +g: U32, hc: S.Vars.has(ws, G.Came(), 1), hg: S.Vars.has(ws, G.GL(), g)) -> T.Ev(Found(), Nil{}, ws, Nil{}, v, Me.Bit(Bool.and(True{}, U32.is_ne(g, 0)))):
  T.ev.op(Sh.Bin.and{}, G.V(G.Came()), Ma.Ne(G.V(G.GL()), G.K(0)), Nil{}, ws, Nil{}, v, 1, Me.Bit(U32.is_ne(g, 0)), Me.Bit(Bool.and(True{}, U32.is_ne(g, 0))), hc,
    T.ev.op(Sh.Bin.ne{}, G.V(G.GL()), G.K(0), Nil{}, ws, Nil{}, v, g, 0, Me.Bit(U32.is_ne(g, 0)), hg, {==}, {==}), Nr.both(True{}, U32.is_ne(g, 0)))

# the own work: its frame is written, and Watch
def Us(+g: U32, +a: U32) -> Le.Sets():
  [Le.Known{G.Watch(), g}, Le.Known{G.U0(), a}]

def own.run(+ws: List<&2, U32>, +v: Mm.Buffers, +b: Nat, +p: Nat, +q: Nat, +g: U32, +gh: U32, +room: Le.Room(ws), +fq: Wa.Fits16(q), +le: Nl.Long(b, q), hr: {Me.Read(v, 0, G.Reg.base()) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}, +he: S.Vars.has(ws, G.Ent(), Gr.U(1n+p)), +hc: S.Vars.has(ws, G.Came(), 1), +hg: S.Vars.has(ws, G.GL(), g), +hh: S.Vars.has(ws, G.GH(), gh), +hp: S.Vars.has(ws, G.Phase(), 3), +nz: {U32.is_eq(g, 0) == False{} : Bool},
  t: St.There(Nr.Cs2(g, gh, Ls.At(Nl.Spot(b, p))), v)) -> J.Runs(Rest(), ws, v, Le.Puts(Us(g, Ls.At(Nl.Spot(b, p))), ws), St.After(Nr.Cs2(g, gh, Ls.At(Nl.Spot(b, p))), v)):
  (+i2, (+i1, _)) = t
  +a = Ls.At(Nl.Spot(b, p))
  +c1 = {[St.Store{1, a, g}] : St.Stores()}
  +c2 = {Nr.Cs2(g, gh, a) : St.Stores()}
  +u1 = {[Le.Known{G.U0(), a}] : Le.Sets()}
  +e = {Some{Me.St{Le.Puts(Us(g, a), ws), St.After(c2, v)}} : R.End()}
  +d1 = {Ma.Let(G.Watch(), G.V(G.GL()), Ma.End()) : Sh.Code}
  +d2 = {Ma.Put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.GH()), d1) : Sh.Code}
  if.yes(Found(), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), Own(), Offers(), Ma.End()}, Lost(), Nil{}, ws, Nil{}, v, Me.Bit(Bool.and(True{}, U32.is_ne(g, 0))), e, room, {==}, Unit{}, found(ws, v, g, hc, hg), Wo.bit.yes(Bool.and(True{}, U32.is_ne(g, 0)), not.zero(g, nz)),
    if.yes(Ma.Eq(G.V(G.Phase()), G.K(3)), Own(), Offers(), Nil{}, ws, Nil{}, v, 1, e, room, {==}, Unit{}, T.ev.op(Sh.Bin.eq{}, G.V(G.Phase()), G.K(3), Nil{}, ws, Nil{}, v, 3, 3, 1, hp, {==}, {==}), {==},
      T.go.set(G.U0(), G.Root(Last()), Ma.Put(1, G.V(G.U0()), G.V(G.GL()), d2), Nil{}, ws, Nil{}, v, a, e, room, {==}, Unit{}, place(Nil{}, ws, Nil{}, v, b, p, q, fq, le, hr, he),
        T.go.put(1, G.V(G.U0()), G.V(G.GL()), d2, u1, ws, Nil{}, v, a, g, e, room, {==}, Unit{}, {==}, hg, i1,
          T.go.put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.GH()), d1, u1, ws, c1, v, U32.add(a, 1), gh, e, room, {==}, (i1, Unit{}), {==}, hh, i2,
            T.go.set(G.Watch(), G.V(G.GL()), Ma.End(), u1, ws, c2, v, g, e, room, {==}, (i2, (i1, Unit{})), hg, {==}))))))

# The memory after it
# -------------------

def Puts(+b: Nat, +p: Nat, +w: Nt.Wd) -> List<&2, S.Put>:
  [S.Put{Nl.Spot(b, p), w}]

def Mem(+m: H.Mem(), +b: Nat, +p: Nat, +w: Nt.Wd) -> H.Mem():
  S.Puts.on(Puts(b, p, w), m)

def slots(+v: Mm.Buffers, +b: Nat, +p: Nat, +q: Nat, +hp: Gc.Le(1n+p, 24n), +le: Nl.Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +g: U32, +gh: U32) -> St.There(Nr.Cs2(g, gh, Ls.At(Nl.Spot(b, p))), v):
  +one = Rf.buf.in.slot(v, 1, q, Nl.Spot(b, p), pg, fq, Nl.long.spot(b, p, q, hp, le))
  +a = {Ls.At(Nl.Spot(b, p)) : U32}
  (K.p2.snd(W.In(v, 1, a), W.In(v, 1, U32.add(a, 1)), one), (K.p2.fst(W.In(v, 1, a), W.In(v, 1, U32.add(a, 1)), one), Unit{}))

def words(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +b: Nat, +p: Nat, +q: Nat, +g: U32, +gh: U32, +w: Nt.Wd, +hp: Gc.Le(1n+p, 24n), +le: Nl.Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +hw: Lw.Is(n, ms, w, g, gh), +x: Lw.Words(m, n, ms, v, 1, 0n), +t: St.There(Nr.Cs2(g, gh, Ls.At(Nl.Spot(b, p))), v)) ->
  Lw.Words(Mem(m, b, p, w), n, ms, St.After(Nr.Cs2(g, gh, Ls.At(Nl.Spot(b, p))), v), 1, 0n):
  +a = Ls.At(Nl.Spot(b, p))
  +c2 = {Nr.Cs2(g, gh, a) : St.Stores()}
  +u = St.After(c2, v)
  +n2 = Q.eq.sym(a, U32.add(a, 1), False{}, Ls.at.ne.next(Nl.Spot(b, p), Wa.fits31(Nl.Spot(b, p), q, fq, Wa.before(Nl.Spot(b, p), Nl.P(q), Nl.long.spot(b, p, q, hp, le)))))
  Wa.put(m, Nl.Spot(b, p), n, ms, c2, v, q, w, t, fq, pg, (({==}, Inr{{==}}), (({==}, Inl{{==}}), Unit{})), Nl.long.spot(b, p, q, hp, le),
    (g, (gh, (hw, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, a), St.Get(c2, v, 1, a), Some{g}, St.get(c2, v, 1, a, t), Nl.first(g, gh, a, v, n2)), Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, U32.add(a, 1)), St.Get(c2, v, 1, U32.add(a, 1)), Some{gh}, St.get(c2, v, 1, U32.add(a, 1), t), Nl.second(g, gh, a, v)))))), x)

def in.area(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +p: Nat, +w: Nt.Wd, +hp: Gc.Le(1n+p, 24n)) -> S.Puts.in(Puts(b, p, w), Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, y})):
  %Equal.sym(Nat, Nat.sub(b, 0n), b, Nl.sub.none(b)) : S.Puts.in(Puts(b, p, w), [Gc.Spot{_, S.Watch.words()}])
  (Inl{(Li.le([b, p], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}),
      Li.le([b, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, (hp, Unit{}), {==}))}, Unit{})

def wrote(+m: H.Mem(), +b: Nat, +p: Nat, +w: Nt.Wd, +hp: Gc.Le(1n+p, 24n)) -> S.Wrote(m, Mem(m, b, p, w), [Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 25n}]):
  %Equal.sym(Nat, Nat.sub(Nat.add(b, 0n), 0n), Nat.add(b, 0n), Nl.sub.none(Nat.add(b, 0n))) : S.Wrote(m, Mem(m, b, p, w), [Gc.Spot{_, 25n}])
  %Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : S.Wrote(m, Mem(m, b, p, w), [Gc.Spot{_, 25n}])
  (Puts(b, p, w), ({==}, (Inl{(Li.le([b, p], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}),
      Li.le([b, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{25n}, Li.E.v{0n}}, (hp, Unit{}), {==}))}, Unit{})))

def grows(+m: H.Mem(), +b: Nat, +p: Nat, +w: Nt.Wd, +hb: Gc.Le(64n, b)) -> Ah.Grows(m, Mem(m, b, p, w)):
  +two = {K.le.trans(2n, 64n, b, {==}, hb) : Gc.Le(2n, b)}
  Inl{Wa.get.other(Puts(b, p, w), m, Nt.Flat.at(), (Wa.ne.above(Nt.Flat.at(), Nl.Spot(b, p), Li.le([b, p], [Li.Two{Li.E.k{2n}, Li.E.v{0n}}], Li.E.k{2n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, (two, Unit{}), {==})), Unit{}))}

def miss.one(n: Nat, +x: S.Put, +z: S.Put, +a: Nat, h: Wa.Misses(n, [x, z], a)) -> Wa.Misses(n, [x], a):
  match n x h:
    case 0n _ _:
      Unit{}
    case 1n+(+k) S.Put{+i, +w} Tuple{Tuple{c, _}, more}:
      ((c, Unit{}), miss.one(k, S.Put{i, w}, z, 1n+a, more))

# the last of the watched frames is another one now
def swap(+L: List<&2, S.Frames()>, +m: H.Mem(), +shown: H.Spots(), +b: Nat, +p: Nat, +y: S.Lay, +gs: S.Frames(), +w: Nt.Wd, +el: {List.length(&2, S.Frames(), L) == p : Nat}, +k: H.Keeps(m, y, shown, Mem(m, b, p, w), y, shown), +g: Ah.Grows(m, Mem(m, b, p, w)), hh: S.Holds(m, y, shown, Re.Frames.tree(gs), w), hwa: S.Watched.at(L, m, y, shown, Nl.Spot(b, 0n))) ->
  S.Watched.at(List.append(&2, S.Frames(), L, [gs]), Mem(m, b, p, w), y, shown, Nl.Spot(b, 0n)):
  +m2 = {Mem(m, b, p, w) : H.Mem()}
  +len = List.length(&2, S.Frames(), L)
  +a = Nl.Spot(b, 0n)
  Wa.more(L, gs, m2, y, shown, a,
    Wa.stay(L, m, y, shown, Puts(b, p, w), a, k, g,
      (%Equal.sym(Nat, len, p, el) : Wa.Misses(_, Puts(b, p, w), a);
        miss.one(p, S.Put{Nl.Spot(b, p), w}, S.Put{b, w}, a, Wa.far.puts(p, a, Nl.Spot(b, p), b, w, w, Li.le([b, p], [], Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Unit{}, {==})))), hwa),
    (%Equal.sym(Nat, len, p, el) : S.Holds(m2, y, shown, Re.Frames.tree(gs), Nt.Mem.get(m2, Nat.add(_, a)));
      %Equal.sym(Nat, Nat.add(p, a), Nl.Spot(b, p), Li.eq([b, p], Nil{}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}, {==})) : S.Holds(m2, y, shown, Re.Frames.tree(gs), Nt.Mem.get(m2, _));
      %Equal.sym(Nt.Wd, Nt.Mem.get(m2, Nl.Spot(b, p)), w, M.get.same(m, Nl.Spot(b, p), w)) : S.Holds(m2, y, shown, Re.Frames.tree(gs), _);
      H.keep(m, y, shown, m2, y, shown, Re.Frames.tree(gs), w, k, g, hh)))

# the word of the frames of the call beside, with the marks of the headers
def pointer(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, r: Nc.Beside, +fs: S.Frames(), +w: Nt.Wd, +g: U32, +gh: U32, h: Lr.Is(n, w, g, gh), x: S.Holds(m, S.Space.lay(s), shown, Re.Frames.tree(Nc.Beside.frames(r, fs)), w)) -> Lw.Is(n, ms, w, g, gh):
  match r x:
    case Nc.Beside{_, _, _, +f, _, +js} x0:
      Fr.held(S.Cells{m, shown, notes, ss}, s, f, List.append(&2, Fl.Frame, js, fs), n, ms, w, g, gh, h, x0)

# Lists of variables
# ------------------

def has.if(q: Bool, +js: List<&2, U32>, +i: U32, no: {q == False{} : Bool} -> {Bt.Numbers.has(js, i) == False{} : Bool}, h: Le.Yes(Bt.Numbers.has(js, i))) -> Le.Yes(q):
  match q:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bool, False{}, Bt.Numbers.has(js, i), True{}, Equal.sym(Bool, Bt.Numbers.has(js, i), False{}, no({==})), h)

def sets.of(us: Le.Sets(), +js: List<&2, U32>, +ks: List<&2, U32>, +a: Le.Yes(Le.Among(js, ks)), +h: Le.Yes(Le.Sets.of(us, js))) -> Le.Yes(Le.Sets.of(us, ks)):
  match us:
    case Nil{}:
      {==}
    case Con{Le.Known{+i, _}, +rest}:
      K.and.i(Bt.Numbers.has(ks, i), Le.Sets.of(rest, ks), has.if(Bt.Numbers.has(ks, i), js, i, +e => Le.among(js, ks, i, a, e), K.and.l(Bt.Numbers.has(js, i), Le.Sets.of(rest, js), h)), sets.of(rest, js, ks, a, K.and.r(Bt.Numbers.has(js, i), Le.Sets.of(rest, js), h)))

def sets.wide(+vs: List<&2, U32>, +ws: List<&2, U32>, +js: List<&2, U32>, +ks: List<&2, U32>, +a: Le.Yes(Le.Among(js, ks)), h: J.Sets(vs, ws, js)) -> J.Sets(vs, ws, ks):
  (+us, (e, (ok, +of))) = h
  (us, (e, (ok, sets.of(us, js, ks, a, of))))

def room.sets(+vs: List<&2, U32>, +ws: List<&2, U32>, +js: List<&2, U32>, +r: Le.Room(vs), h: J.Sets(vs, ws, js)) -> Le.Room(ws):
  (+us, (+e, _)) = h
  %Equal.sym(List<&2, U32>, ws, Le.Puts(us, vs), e) : Le.Room(_)
  Le.room.puts(us, vs, r)

# After the walk
# --------------

def Start.vars() -> List<&2, U32>:
  [G.Stop(), G.T(), G.CH(), G.CL(), G.Came(), G.GL(), G.Join()]

def Walk.sets() -> List<&2, U32>:
  [G.T(), G.T2(), G.CL(), G.CH(), G.GL(), G.GH(), G.Came()]

# the variables that neither the start nor the walk sets
def Free(+i: U32) -> Data:
  Gc.And({Bt.Numbers.has(Start.vars(), i) == False{} : Bool}, {Bt.Numbers.has(Walk.sets(), i) == False{} : Bool})

def begun(+vs: List<&2, U32>, +l: U32, +h: U32, +z: U32) -> J.Sets(vs, J.Walk.vars(vs, l, h, z), Start.vars()):
  (Us7(l, h, z), ({==}, ({==}, {==})))

def kept(+vs: List<&2, U32>, +ws: List<&2, U32>, +l: U32, +h: U32, +z: U32, +i: U32, +x: U32, +room: Le.Room(vs), f: Free(i), st: J.Sets(J.Walk.vars(vs, l, h, z), ws, Walk.sets()), hx: S.Vars.has(vs, i, x)) -> S.Vars.has(ws, i, x):
  (+f1, +f2) = f
  +xs = {J.Walk.vars(vs, l, h, z) : List<&2, U32>}
  T.sets.stay(xs, ws, Walk.sets(), i, x, Le.room.puts(Us7(l, h, z), vs, room), f2, st, T.sets.stay(vs, xs, Start.vars(), i, x, room, f1, begun(vs, l, h, z), hx))

# LEMMA: Join is 0 after the walk
def left(+vs: List<&2, U32>, +ws: List<&2, U32>, +l: U32, +h: U32, +z: U32, +room: Le.Room(vs), st: J.Sets(J.Walk.vars(vs, l, h, z), ws, Walk.sets())) -> S.Vars.has(ws, G.Join(), 0):
  T.sets.stay(J.Walk.vars(vs, l, h, z), ws, Walk.sets(), G.Join(), 0, Le.room.puts(Us7(l, h, z), vs, room), {==}, st, Le.knows(Us7(l, h, z), vs, G.Join(), 0, room, {==}, {==}))

# THE OWN WORK COMES TO ITS CALL BESIDE
# -------------------------------------

# as the end of Beside.own.law, and which words of the memory changed
def Owned(+id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => J.Runs(G.Beside(), vs, v, ws, u) & J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) &
    S.Wrote(S.Cells.mem(cs), m, [Gc.Spot{Nat.sub(S.Space.watch(s, 0n), 1n), 25n}]) & J.Sets(vs, ws, J.Beside.vars()) & J.Writes(v, u, Nil{}, [J.Root(s, 0n), U32.inc(J.Root(s, 0n))])>>>

# how many entries there are does not change
def counted(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +c: Nat, +k: Nat, +vs: List<&2, U32>, +ws: List<&2, U32>, f: @+x: U32 -> S.Vars.has(vs, G.Fc(), x) -> S.Vars.has(ws, G.Fc(), x), g: @+x: U32 -> S.Vars.has(vs, G.Ripe(), x) -> S.Vars.has(ws, G.Ripe(), x), h: J.Counted(own, es, c, k, vs)) -> J.Counted(own, es, c, k, ws):
  match h:
    case Tuple{sp, Tuple{fc, Tuple{+x, Tuple{ri, rs}}}}:
      (sp, (f(Gr.U(k))(fc), (x, (g(Gr.U(x))(ri), rs))))

# the own work is in the phase 3
def phase(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space, +k: Nat, +ek: {k == 1n : Nat}, +e3: S.Link.is(v, two, 65, 3), h: J.Last(1n, k, vs, v, two, s)) -> S.Vars.has(vs, G.Phase(), 3):
  match h:
    case Tuple{+w, Tuple{_, Tuple{_, Inl{Tuple{_, Tuple{+f, Tuple{+a, +g}}}}}}}:
      %K.some.inj(U32, f, 3, Equal.trans(Maybe<&2, U32>, Some{f}, S.Link(v, two, 65), Some{3}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, 65), Some{f}, a), e3)) : S.Vars.has(vs, G.Phase(), _)
      g
    case Tuple{+w, Tuple{_, Tuple{_, Inr{Tuple{+e, _}}}}}:
      K.ft(S.Vars.has(vs, G.Phase(), 3), (%ek : {Nat.is_eq(1n, _) == False{} : Bool}; e))

def writes(+v: Mm.Buffers, +b: Nat, +g: U32, +gh: U32, +t: St.There(Nr.Cs2(g, gh, Ls.At(Nl.Spot(b, 0n))), v)) -> J.Writes(v, St.After(Nr.Cs2(g, gh, Ls.At(Nl.Spot(b, 0n))), v), Nil{}, [Ls.At(Nl.Spot(b, 0n)), U32.inc(Ls.At(Nl.Spot(b, 0n)))]):
  (Nr.Cs2(g, gh, Ls.At(Nl.Spot(b, 0n))), ({==}, (t, (Inr{({==}, Inr{Inl{Oi.u32.inc_eq(Ls.At(Nl.Spot(b, 0n)))}})}, (Inr{({==}, Inl{{==}})}, Unit{})))))

def seen(+id: Nat, o: S.Offer, +fs: S.Frames(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +a: Nat, h: S.Watched.at([Nc.Beside.frames(S.Offer.beside(o), fs)], m, y, shown, a)) -> S.Watched.at(S.Watched.own(Some{S.Own{id, o, fs}}, False{}, Nil{}), m, y, shown, a):
  match o h:
    case S.Offer{_, _} h0:
      h0

def owned(+id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +ws: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +w: U32, +z: U32, +wd: Nt.Wd, +lane: Nat, +q: Nat,
  +room: Le.Room(vs), +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b),
  +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n)), +k9: Nat, +ek: {k9 == 1n : Nat}, +hcn: J.Counted(Some{S.Own{id, o, fs}}, Nil{}, 1n, k9, vs), +hown: S.Own.at(Some{S.Own{id, o, fs}}, v, two), +hla: J.Last(1n, k9, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n),
  +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hw: {Me.Read(v, 1, Ls.At(Nl.Spot(b, 0n))) == Some{w} : Maybe<&2, U32>}, +hz: {Me.Read(v, 1, U32.add(U32.shrn(w, 2n), 2)) == Some{z} : Maybe<&2, U32>},
  +walk: J.Runs(Falls(4n), J.Walk.vars(vs, l, h, z), v, ws, v), +hc: S.Vars.has(ws, G.Came(), 1), +hg: S.Vars.has(ws, G.GL(), g), +hgh: S.Vars.has(ws, G.GH(), gh), +nz: {U32.is_eq(g, 0) == False{} : Bool}, +st: J.Sets(J.Walk.vars(vs, l, h, z), ws, Walk.sets()),
  +hi: Lr.Is(n, wd, g, gh), +hho: S.Holds(m, y, shown, Re.Frames.tree(Nc.Beside.frames(S.Offer.beside(o), fs)), wd)) -> Owned(id, o, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  +r9 = S.Offer.beside(o)
  +a = Ls.At(Nl.Spot(b, 0n))
  +c2 = {Nr.Cs2(g, gh, a) : St.Stores()}
  +t = slots(v, b, 0n, q, {==}, le, fq, pg, g, gh)
  +u = St.After(c2, v)
  +xs = {J.Walk.vars(vs, l, h, z) : List<&2, U32>}
  +X = {Us(g, a) : Le.Sets()}
  +zs = {Le.Puts(X, ws) : List<&2, U32>}
  +rw = room.sets(xs, ws, Walk.sets(), Le.room.puts(Us7(l, h, z), vs, room), st)
  +e3 = {Wa.fst(S.Link.is(v, two, 65, 3), S.Link.is(v, two, G.At.own(), S.Bytes(id)), Wa.snd(S.Link.is(v, two, 64, S.Bytes(id)), Gc.And(S.Link.is(v, two, 65, 3), S.Link.is(v, two, G.At.own(), S.Bytes(id))), hown)) : S.Link.is(v, two, 65, 3)}
  +hp = kept(vs, ws, l, h, z, G.Phase(), 3, room, ({==}, {==}), st, phase(vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, k9, ek, e3, hla))
  +hr2 = kept(vs, ws, l, h, z, G.Rel(), Gr.U(Sl.Slice.links(two)), room, ({==}, {==}), st, hr)
  +ho2 = kept(vs, ws, l, h, z, G.On(), 1, room, ({==}, {==}), st, ho)
  +he2 = kept(vs, ws, l, h, z, G.Ent(), Gr.U(1n), room, ({==}, {==}), st, he)
  +cn = {counted(Some{S.Own{id, o, fs}}, Nil{}, 1n, k9, vs, zs, +x9 => hx => Le.knows(X, ws, G.Fc(), x9, rw, {==}, kept(vs, ws, l, h, z, G.Fc(), x9, room, ({==}, {==}), st, hx)), +x9 => hx => Le.knows(X, ws, G.Ripe(), x9, rw, {==}, kept(vs, ws, l, h, z, G.Ripe(), x9, room, ({==}, {==}), st, hx)), hcn) : J.Counted(Some{S.Own{id, o, fs}}, Nil{}, 1n, k9, zs)}
  +e0 = Wa.same0(c2, v, t, {==})
  +bs = Nl.base(n, v, start, lim, b, old, r, y, hsp)
  +k = Wa.keeps(Tune.layout(), m, shown, notes, ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}, of, fine, Puts(b, 0n, wd), in.area(start, lim, b, old, r, y, 0n, wd, {==}))
  +m2 = {Mem(m, b, 0n, wd) : H.Mem()}
  +n2 = Q.eq.sym(a, U32.add(a, 1), False{}, Ls.at.ne.next(Nl.Spot(b, 0n), Wa.fits31(Nl.Spot(b, 0n), q, fq, Wa.before(Nl.Spot(b, 0n), Nl.P(q), Nl.long.spot(b, 0n, q, {==}, le)))))
  +js = {List.append(&2, U32, Start.vars(), Walk.sets()) : List<&2, U32>}
  +run = {head(vs, v, ws, b, 0n, q, l, h, w, z, Some{Me.St{zs, u}}, room, fq, le, bs, he, hl, hh, hw, hz, walk, own.run(ws, v, b, 0n, q, g, gh, rw, fq, le, bs, he2, hc, hg, hgh, hp, nz, t)) : J.Runs(G.Beside(), vs, v, zs, u)}
  +vars = {(Le.knows(X, ws, G.Rel(), Gr.U(Sl.Slice.links(two)), rw, {==}, hr2), (Le.knows(X, ws, G.On(), 1, rw, {==}, ho2), (Le.knows(X, ws, G.Ent(), Gr.U(1n), rw, {==}, he2), (cn, Le.knows(X, ws, G.Join(), 0, rw, {==}, left(vs, ws, l, h, z, room, st)))))) :
    Gc.And(S.Vars.has(zs, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(S.Vars.has(zs, G.On(), 1), Gc.And(S.Vars.has(zs, G.Ent(), Gr.U(1n)), Gc.And(J.Counted(Some{S.Own{id, o, fs}}, Nil{}, 1n, k9, zs), S.Vars.has(zs, G.Join(), 0)))))}
  +last = {(g, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, a), St.Get(c2, v, 1, a), Some{g}, St.get(c2, v, 1, a, t), Nl.first(g, gh, a, v, n2)), (Le.knows(X, ws, G.Watch(), g, rw, {==}, {==}), Inl{((%Equal.sym(Nat, k9, 1n, ek) : {Nat.is_eq(1n, _) == True{} : Bool}; {==}), (3, (Wa.link0(v, u, e0, two, 65, 3, e3), Le.knows(X, ws, G.Phase(), 3, rw, {==}, hp))))}))) : J.Last(1n, k9, zs, u, two, S.Space{start, lim, Nat.add(960n, b), old, r, y})}
  +wa = {seen(id, o, fs, m2, y, shown, Nl.Spot(b, 0n), swap(Nil{}, m, shown, b, 0n, y, Nc.Beside.frames(r9, fs), wd, {==}, k, grows(m, b, 0n, wd, hb), hho, Unit{})) : S.Watched.at(S.Watched.own(Some{S.Own{id, o, fs}}, False{}, Nil{}), m2, y, shown, Nl.Spot(b, 0n))}
  +wds = {words(m, n, ms, v, b, 0n, q, g, gh, wd, {==}, le, fq, pg, pointer(n, ms, m, shown, notes, ss, S.Space{start, lim, Nat.add(960n, b), old, r, y}, r9, fs, wd, g, gh, hi, hho), hwo, t) : Lw.Words(m2, n, ms, u, 1, 0n)}
  +tr = {(k9, (vars, (last, (Wa.own0(Some{S.Own{id, o, fs}}, v, u, e0, two, hown), (Unit{}, (wa, (Wa.space0(n, v, u, e0, S.Space{start, lim, Nat.add(960n, b), old, r, y}, hsp), wds))))))) : J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, False{}, False{}, zs, u, n, ms, two, S.Cells{m2, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})}
  +se = {sets.wide(vs, zs, List.append(&2, U32, js, [G.Watch(), G.U0()]), J.Beside.vars(), {==}, T.sets.then(vs, ws, zs, js, [G.Watch(), G.U0()], T.sets.then(vs, xs, ws, Start.vars(), Walk.sets(), begun(vs, l, h, z), st), (X, ({==}, ({==}, {==}))))) : J.Sets(vs, zs, J.Beside.vars())}
  (zs, (u, (m2, (run, (tr, (wrote(m, b, 0n, wd, {==}), (se, writes(v, b, g, gh, t))))))))

# From the state
# --------------

def Goal(+id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +lane: Nat, +base: Nat) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, True{}, True{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> J.Walks(vs, v, S.Space{start, lim, base, old, r, y}, 0n, l, h, g, gh) -> J.Beside.frame(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, S.Offer.beside(o), fs, g, gh) ->
    Owned(id, o, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y})

def opened(+id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +lane: Nat, +room: Le.Room(vs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hb: Gc.Le(64n, b),
  st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), tr: J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, True{}, True{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), wk: J.Walks(vs, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}, 0n, l, h, g, gh), bf: J.Beside.frame(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, S.Offer.beside(o), fs, g, gh)) -> Owned(id, o, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  match st tr wk bf:
    case Tuple{+fine, Tuple{+of, Tuple{+q, Tuple{+fq, Tuple{+pg, +le}}}}} Tuple{+k, Tuple{Tuple{+hr, Tuple{+ho, Tuple{+he, Tuple{Tuple{+sp, +cr}, _}}}}, Tuple{+hla, Tuple{+hown, Tuple{_, Tuple{_, Tuple{+hsp, +hwo}}}}}}} Tuple{+w, Tuple{+z, Tuple{+hw, Tuple{+hz, Tuple{+ws, Tuple{+walk, Tuple{+hc, Tuple{+hg, Tuple{+hgh, Tuple{+nz, +se}}}}}}}}}} Tuple{+wd, Tuple{+hi, +hho}}:
      owned(id, o, fs, vs, ws, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, h, g, gh, w, z, wd, lane, q, room, fine, of, fq, pg, le, hb, hr, ho, he, k, Pd.own.split(S.Own{id, o, fs}, k, sp), (sp, cr), hown, hla, hsp, hwo, hl, hh, hw, hz, walk, hc, hg, hgh, nz, se, hi, hho)

def from(+id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +lane: Nat, +room: Le.Room(vs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h)) -> Goal(id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, lane, Nat.add(960n, b)):
  +st => tr => wk => bf => opened(id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, h, g, gh, lane, room, hl, hh, Nl.start.of(lane, m, shown, notes, ss, start, lim, Nat.add(960n, b), old, r, y, v, st), st, tr, wk, bf)

def moved(+id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +lane: Nat, +room: Le.Room(vs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +base: Nat, le: Gc.Le(960n, base)) -> Goal(id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, lane, base):
  %K.le.sub(960n, base, le) : Goal(id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, lane, _)
  from(id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, Nat.sub(base, 960n), old, r, y, l, h, g, gh, lane, room, hl, hh)

# LEMMA
def own(+id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +lane: Nat, +room: Le.Room(vs), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h),
  st: J.Stands(lane, cs, s, v), tr: J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, True{}, True{}, vs, v, n, ms, two, cs, s), wk: J.Walks(vs, v, s, 0n, l, h, g, gh), bf: J.Beside.frame(n, cs, s, S.Offer.beside(o), fs, g, gh)) -> Owned(id, o, fs, vs, v, n, ms, two, cs, s):
  match cs s st tr wk bf:
    case S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +st0 tr0 wk0 bf0:
      moved(id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, lane, room, hl, hh, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0)))(st0)(tr0)(wk0)(bf0)

def plain(+id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, h: Owned(id, o, fs, vs, v, n, ms, two, cs, s)) ->
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => J.Runs(G.Beside(), vs, v, ws, u) & J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) &
    J.Sets(vs, ws, J.Beside.vars()) & J.Writes(v, u, Nil{}, [J.Root(s, 0n), U32.inc(J.Root(s, 0n))])>>>:
  (ws, (u, (m, (run, (tr2, (_, (se, wr))))))) = h
  (ws, (u, (m, (run, (tr2, (se, wr))))))

# LAW: Beside.own.law of lanes_jumps.bend
def own.law() -> J.Beside.own.law():
  +lane => +id => +o => +fs => +vs => +v => +n => +ms => +two => +cs => +s => +l => +h => +g => +gh => +long => st => tr => +hl => +hh => ha => wk => bf =>
    plain(id, o, fs, vs, v, n, ms, two, cs, s, own(id, o, fs, vs, v, n, ms, two, cs, s, l, h, g, gh, lane, T.room(vs, long), hl, hh, st, tr, wk, bf))
