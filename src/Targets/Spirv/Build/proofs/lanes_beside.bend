# The call beside, the first half of it
# =====================================
#
# Beside of ../../Machine/group.bend walks down from the frame under which the lane goes on, and finds the frame of the call beside. This walk is a premise (Walks of ./lanes_jumps.bend).
# Here are the run up to its end, and the first way behind it: the last entry is the own work of the lane, and now the lane watches the frame of the call.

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
import ../../Machine/impl.bend as Ma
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
import ./lanes_note_law.bend as Nl
import ./lanes_noted.bend as No
import ./lanes_jumps_proof.bend as Jp
import ../../Machine/proofs/board_text.bend as Bt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_atop.bend as At
import ./lanes_top.bend as Tp
import ./lanes_topped.bend as Td2
import ./lanes_now.bend as Nw
import ./lanes_told.bend as Td


# The walk, and then the rest
# ---------------------------

def Walk(n: Nat) -> Sh.Code:
  match n:
    case 0n:
      G.Below()
    case 1n+p:
      G.Seq(G.Below(), Walk(p))

def Walk.then(n: Nat, d: Sh.Code) -> Sh.Code:
  match n:
    case 0n:
      G.Seq(G.Below(), d)
    case 1n+p:
      G.Seq(G.Below(), Walk.then(p, d))

def walk.if(r: R.End(), +p: Nat, +ws: List<&2, U32>, +u: Mm.Buffers, +d: Sh.Code, h: {Me.St.then(r, xs => ds => Me.Code.run(Walk(p), 0, 0, 0, xs, ds)) == Some{Me.St{ws, u}} : R.End()},
  go: @+xs: List<&2, U32> -> @+x: Mm.Buffers -> {Me.Code.run(Walk(p), 0, 0, 0, xs, x) == Some{Me.St{ws, u}} : R.End()} -> {Me.Code.run(Walk.then(p, d), 0, 0, 0, xs, x) == Me.Code.run(d, 0, 0, 0, ws, u) : R.End()}) ->
  {Me.St.then(r, xs => ds => Me.Code.run(Walk.then(p, d), 0, 0, 0, xs, ds)) == Me.Code.run(d, 0, 0, 0, ws, u) : R.End()}:
  match r h:
    case None{} e:
      K.none.some(Me.St, {None{} == Me.Code.run(d, 0, 0, 0, ws, u) : R.End()}, Me.St{ws, u}, e)
    case Some{Me.St{+xs, +x}} e:
      go(xs)(x)(e)

# LEMMA
def walk(n: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +d: Sh.Code, h: {Me.Code.run(Walk(n), 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> {Me.Code.run(Walk.then(n, d), 0, 0, 0, vs, v) == Me.Code.run(d, 0, 0, 0, ws, u) : R.End()}:
  match n h:
    case 0n e:
      Le.seq(G.Below(), d, 0, vs, v, ws, u, e)
    case 1n++p e:
      walk.if(Me.Code.run(G.Below(), 0, 0, 0, vs, v), p, ws, u, d, e, +xs => +x => g => walk(p, xs, x, ws, u, d, g))

# The start
# ---------

# the variables that the walk needs
def Us(+l: U32, +h: U32, +z: U32) -> Le.Sets():
  [Le.Known{G.Stop(), z}, Le.Known{G.T(), 1}, Le.Known{G.CH(), h}, Le.Known{G.CL(), l}, Le.Known{G.Came(), 0}, Le.Known{G.GL(), 0}, Le.Known{G.Join(), 0}]

def Kn(+e: U32, +l: U32, +h: U32) -> Le.Sets():
  [Le.Known{G.Ent(), e}, Le.Known{G.KL(), l}, Le.Known{G.KH(), h}]

# what is behind the walk. The last entry is an offer
def Offered() -> Sh.Code:
  Ma.Let(G.J(), G.Rec(G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank()))), Sh.Code.if{Ma.Join(G.Entry.done(Ma.Sub(G.V(G.Ent()), G.K(1))), Ma.Eq(G.V(G.J()), G.K(2))), G.Deliver.last(),
    Sh.Code.if{Ma.Eq(G.V(G.J()), G.K(3)), G.Pop(), Sh.Code.if{G.Lent(), G.Leave(), G.Root.put(Ma.Sub(G.V(G.Ent()), G.K(1)), G.V(G.GL()), G.V(G.GH()),
      Sh.Code.if{Ma.And(Ma.And(Ma.And(Ma.Eq(G.M(G.K(G.At.solo())), G.K(0)), Ma.Ne(G.V(Ma.Left()), G.K(0))), Ma.Eq(G.V(G.Wish()), G.K(0))), Ma.And(Ma.Eq(G.V(G.Flat()), G.K(0)), Ma.And(Ma.Eq(G.Reg(18), G.Reg(G.Reg.lim())), Ma.Lt(Ma.Add(G.Reg(16), G.Park.bytes()), G.Reg(18))))), G.Park(),
        G.Hold(G.K(G.At.solo()), G.K(0), G.Hold(G.Last(1), G.K(2), Ma.Let(G.Spec(), G.V(G.Ent()), G.Tops()))), Ma.End()}), Ma.End()}, Ma.End()}, Ma.End()})

# the walk has found the frame, or not
def Seen() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.Root.put(Ma.Sub(G.V(G.Ent()), G.K(1)), G.V(G.GL()), G.V(G.GH()), Ma.Let(G.Watch(), G.V(G.GL()), Ma.End())), Offered(), Ma.End()}

def Lost() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.GiveUp(), G.Pop(), Ma.End()}

def Rest() -> Sh.Code:
  Sh.Code.if{Ma.And(G.V(G.Came()), Ma.Ne(G.V(G.GL()), G.K(0))), Seen(), Lost(), Ma.End()}

def Stop.exp() -> Sh.Exp:
  Sh.Exp.at{1, Ma.Add(Ma.Shr(Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))}, 2), G.K(2))}

# the place of the last one of 1 + p entries
def last(+p: Nat, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +r: U32, +b: Nat, hr: {St.Get(cs, v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, hb: Nr.Reg.shr(r, Ls.At(Nat.add(960n, b))), he: T.Ev(G.V(G.Ent()), us, vs, cs, v, Gr.U(1n+p))) ->
  T.Ev(G.Root(Ma.Sub(G.V(G.Ent()), G.K(1))), us, vs, cs, v, Ls.At(Nl.Spot(b, p))):
  %Nl.root(b, p) : T.Ev(G.Root(Ma.Sub(G.V(G.Ent()), G.K(1))), us, vs, cs, v, _)
  Nr.root(Ma.Sub(G.V(G.Ent()), G.K(1)), us, vs, cs, v, r, Ls.At(Nat.add(960n, b)), Gr.U(p), hr, hb,
    T.ev.op(Sh.Bin.sub{}, G.V(G.Ent()), G.K(1), us, vs, cs, v, Gr.U(1n+p), 1, Gr.U(p), he, {==}, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.sub(Gr.U(1n+p), 1), Gr.U(p), At.one.less(p))))

# the word below the frame of the last one of 1 + p entries
def stop(+p: Nat, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +b: Nat, +w: U32, +z: U32, hr: {Me.Read(v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, hb: Nr.Reg.shr(r, Ls.At(Nat.add(960n, b))), he: T.Ev(G.V(G.Ent()), us, vs, Nil{}, v, Gr.U(1n+p)),
  h1: {Me.Read(v, 1, Ls.At(Nl.Spot(b, p))) == Some{w} : Maybe<&2, U32>}, h2: {Me.Read(v, 1, U32.add(U32.shrn(w, 2n), 2)) == Some{z} : Maybe<&2, U32>}) -> T.Ev(Stop.exp(), us, vs, Nil{}, v, z):
  T.ev.at(1, Ma.Add(Ma.Shr(Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))}, 2), G.K(2)), us, vs, Nil{}, v, U32.add(U32.shrn(w, 2n), 2), z,
    T.ev.op(Sh.Bin.add{}, Ma.Shr(Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))}, 2), G.K(2), us, vs, Nil{}, v, U32.shrn(w, 2n), 2, U32.add(U32.shrn(w, 2n), 2),
      T.ev.op(Sh.Bin.shr{}, Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))}, G.K(2), us, vs, Nil{}, v, w, 2, U32.shrn(w, 2n),
        T.ev.at(1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1))), us, vs, Nil{}, v, Ls.At(Nl.Spot(b, p)), w, last(p, us, vs, Nil{}, v, r, b, hr, hb, he), h1), {==}, T.shr(w)), {==}, {==}), h2)

# LEMMA: the run up to the end of the walk
def ran(+p: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +r: U32, +b: Nat, +l: U32, +h: U32, +w: U32, +z: U32, +ws: List<&2, U32>, +room: Le.Room(vs), +hr: {Me.Read(v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, +hb: Nr.Reg.shr(r, Ls.At(Nat.add(960n, b))),
  +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+p)), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +h1: {Me.Read(v, 1, Ls.At(Nl.Spot(b, p))) == Some{w} : Maybe<&2, U32>}, +h2: {Me.Read(v, 1, U32.add(U32.shrn(w, 2n), 2)) == Some{z} : Maybe<&2, U32>},
  run: {Me.Code.run(Walk(4n), 0, 0, 0, Le.Puts(Us(l, h, z), vs), v) == Some{Me.St{ws, v}} : R.End()}) -> {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Me.Code.run(Rest(), 0, 0, 0, ws, v) : R.End()}:
  +e = Gr.U(1n+p)
  +kn = {Kn(e, l, h) : Le.Sets()}
  +fin = {Me.Code.run(Rest(), 0, 0, 0, ws, v) : R.End()}
  +d7 = {Walk.then(4n, Rest()) : Sh.Code}
  +d6 = {Ma.Let(G.Stop(), Stop.exp(), d7) : Sh.Code}
  +d5 = {Ma.Let(G.T(), G.K(1), d6) : Sh.Code}
  +d4 = {Ma.Let(G.CH(), G.V(G.KH()), d5) : Sh.Code}
  +d3 = {Ma.Let(G.CL(), G.V(G.KL()), d4) : Sh.Code}
  +d2 = {Ma.Let(G.Came(), G.K(0), d3) : Sh.Code}
  +d1 = {Ma.Let(G.GL(), G.K(0), d2) : Sh.Code}
  +u1 = {Con{Le.Known{G.Join(), 0}, kn} : Le.Sets()}
  +u2 = {Con{Le.Known{G.GL(), 0}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.Came(), 0}, u2} : Le.Sets()}
  +u4 = {Con{Le.Known{G.CL(), l}, u3} : Le.Sets()}
  +u5 = {Con{Le.Known{G.CH(), h}, u4} : Le.Sets()}
  +u6 = {Con{Le.Known{G.T(), 1}, u5} : Le.Sets()}
  +sf = {Le.selfs(kn, vs, (he, (hl, (hh, Unit{})))) : {Le.Puts(kn, vs) == vs : List<&2, U32>}}
  %sf : {Me.Code.run(G.Beside(), 0, 0, 0, _, v) == fin : R.End()}
  T.go.set(G.Join(), G.K(0), d1, kn, vs, Nil{}, v, 0, fin, room, {==}, Unit{}, {==},
  T.go.set(G.GL(), G.K(0), d2, u1, vs, Nil{}, v, 0, fin, room, {==}, Unit{}, {==},
  T.go.set(G.Came(), G.K(0), d3, u2, vs, Nil{}, v, 0, fin, room, {==}, Unit{}, {==},
  T.go.set(G.CL(), G.V(G.KL()), d4, u3, vs, Nil{}, v, l, fin, room, {==}, Unit{}, {==},
  T.go.set(G.CH(), G.V(G.KH()), d5, u4, vs, Nil{}, v, h, fin, room, {==}, Unit{}, {==},
  T.go.set(G.T(), G.K(1), d6, u5, vs, Nil{}, v, 1, fin, room, {==}, Unit{}, {==},
  T.go.set(G.Stop(), Stop.exp(), d7, u6, vs, Nil{}, v, z, fin, room, {==}, Unit{}, stop(p, u6, vs, v, r, b, w, z, hr, hb, {==}, h1, h2),
    (%Equal.sym(List<&2, U32>, Le.Puts(kn, vs), vs, sf) : {Me.Code.run(d7, 0, 0, 0, Le.Puts(Us(l, h, z), _), v) == fin : R.End()};
      walk(4n, Le.Puts(Us(l, h, z), vs), v, ws, v, Rest(), run)))))))))

# More variables than were set
# ----------------------------

def Each.in(js: List<&2, U32>, +ks: List<&2, U32>) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{j, rest}:
      Bool.and(Bt.Numbers.has(ks, j), Each.in(rest, ks))

def has.in.if(q: Bool, +j: U32, +i: U32, +rest: List<&2, U32>, +ks: List<&2, U32>, +e: {U32.is_eq(j, i) == q : Bool}, +hj: Le.Yes(Bt.Numbers.has(ks, j)), h: Le.Yes(Bool.or(q, Bt.Numbers.has(rest, i))), go: Le.Yes(Bt.Numbers.has(rest, i)) -> Le.Yes(Bt.Numbers.has(ks, i))) -> Le.Yes(Bt.Numbers.has(ks, i)):
  match q:
    case True{}:
      %Q.eq.of(j, i, e) : Le.Yes(Bt.Numbers.has(ks, _))
      hj
    case False{}:
      go(h)

def has.in(js: List<&2, U32>, +ks: List<&2, U32>, +i: U32, +a: Le.Yes(Each.in(js, ks)), h: Le.Yes(Bt.Numbers.has(js, i))) -> Le.Yes(Bt.Numbers.has(ks, i)):
  match js:
    case Nil{}:
      K.ff(Le.Yes(Bt.Numbers.has(ks, i)), h)
    case Con{+j, +rest}:
      has.in.if(U32.is_eq(j, i), j, i, rest, ks, {==}, K.and.l(Bt.Numbers.has(ks, j), Each.in(rest, ks), a), h, g => has.in(rest, ks, i, K.and.r(Bt.Numbers.has(ks, j), Each.in(rest, ks), a), g))

def of.in(us: Le.Sets(), +js: List<&2, U32>, +ks: List<&2, U32>, +a: Le.Yes(Each.in(js, ks)), +h: Le.Yes(Le.Sets.of(us, js))) -> Le.Yes(Le.Sets.of(us, ks)):
  match us:
    case Nil{}:
      {==}
    case Con{Le.Known{+i, _}, +rest}:
      K.and.i(Bt.Numbers.has(ks, i), Le.Sets.of(rest, ks), has.in(js, ks, i, a, K.and.l(Bt.Numbers.has(js, i), Le.Sets.of(rest, js), h)), of.in(rest, js, ks, a, K.and.r(Bt.Numbers.has(js, i), Le.Sets.of(rest, js), h)))

# LEMMA
def sets.in(+vs: List<&2, U32>, +ws: List<&2, U32>, +js: List<&2, U32>, +ks: List<&2, U32>, +a: Le.Yes(Each.in(js, ks)), h: J.Sets(vs, ws, js)) -> J.Sets(vs, ws, ks):
  (+us, (e, (ok, of))) = h
  (us, (e, (ok, of.in(us, js, ks, a, of))))

def room.sets(+vs: List<&2, U32>, +ws: List<&2, U32>, +js: List<&2, U32>, r: Le.Room(vs), h: J.Sets(vs, ws, js)) -> Le.Room(ws):
  (+us, (+e, _)) = h
  %Equal.sym(List<&2, U32>, ws, Le.Puts(us, vs), e) : Le.Room(_)
  Le.room.puts(us, vs, r)

# The first way
# -------------

# the question t of a choice has the answer yes
def go.then(+a: Sh.Exp, +d: Sh.Code, +c: Sh.Code, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +v: Mm.Buffers, +x: U32, +e: R.End(), r: Le.Room(vs), g: Le.Yes(Le.Sets.ok(us)), t: St.There(cs, v), h: T.Ev(a, us, vs, cs, v, x), y: {U32.is_ne(x, 0) == True{} : Bool}, next: T.Go(d, us, vs, cs, v, e)) ->
  T.Go(Sh.Code.if{a, d, c, Ma.End()}, us, vs, cs, v, e):
  R.if.yes(o => {o == e : R.End()}, a, d, c, Ma.End(), 0, 0, Le.Puts(us, vs), St.After(cs, v), x, T.ev.is(a, us, vs, cs, v, x, r, g, t, h), y,
    Equal.trans(R.End(), R.Then(Me.Code.run(d, 0, 0, 0, Le.Puts(us, vs), St.After(cs, v)), Ma.End(), 0, 0), Me.Code.run(d, 0, 0, 0, Le.Puts(us, vs), St.After(cs, v)), e, Jp.nothing(Me.Code.run(d, 0, 0, 0, Le.Puts(us, vs), St.After(cs, v)), 0, 0), next))

def Found(+gl: U32, +gh: U32) -> Le.Sets():
  [Le.Known{G.Came(), 1}, Le.Known{G.GL(), gl}, Le.Known{G.GH(), gh}, Le.Known{G.Phase(), 3}, Le.Known{G.Ent(), 1}]

def Zs(+gl: U32, +p: U32) -> Le.Sets():
  [Le.Known{G.Watch(), gl}, Le.Known{G.U0(), p}]

def there(+gl: U32, e: {U32.is_eq(gl, 0) == False{} : Bool}) -> {Me.Bin.eval(Sh.Bin.and{}, 1, Me.Bit(U32.is_ne(gl, 0))) == Some{1} : Maybe<&2, U32>}:
  %Equal.sym(Bool, U32.is_eq(gl, 0), False{}, e) : {Me.Bin.eval(Sh.Bin.and{}, 1, Me.Bit(Bool.not(_))) == Some{1} : Maybe<&2, U32>}
  {==}

def own.run(+ws: List<&2, U32>, +v: Mm.Buffers, +r: U32, +b: Nat, +gl: U32, +gh: U32, +room: Le.Room(ws), +hr: {Me.Read(v, 0, G.Reg.base()) == Some{r} : Maybe<&2, U32>}, +hb: Nr.Reg.shr(r, Ls.At(Nat.add(960n, b))), +ne: {U32.is_eq(gl, 0) == False{} : Bool}, hk: Le.Has.all(Found(gl, gh), ws),
  +i1: W.In(v, 1, Ls.At(Nl.Spot(b, 0n))), +i2: W.In(v, 1, U32.add(Ls.At(Nl.Spot(b, 0n)), 1))) -> {Me.Code.run(Rest(), 0, 0, 0, ws, v) == Some{Me.St{Le.Puts(Zs(gl, Ls.At(Nl.Spot(b, 0n))), ws), St.After(No.Cs(b, 0n, gl, gh), v)}} : R.End()}:
  +p = {Ls.At(Nl.Spot(b, 0n)) : U32}
  +kn = {Found(gl, gh) : Le.Sets()}
  +fin = {Some{Me.St{Le.Puts(Zs(gl, p), Le.Puts(kn, ws)), St.After(No.Cs(b, 0n, gl, gh), v)}} : R.End()}
  +sf = {Le.selfs(kn, ws, hk) : {Le.Puts(kn, ws) == ws : List<&2, U32>}}
  +u1 = {Con{Le.Known{G.U0(), p}, kn} : Le.Sets()}
  +e0 = {Ma.Let(G.Watch(), G.V(G.GL()), Ma.End()) : Sh.Code}
  +e1 = {Ma.Put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.GH()), e0) : Sh.Code}
  %sf : {Me.Code.run(Rest(), 0, 0, 0, _, v) == Some{Me.St{Le.Puts(Zs(gl, p), _), St.After(No.Cs(b, 0n, gl, gh), v)}} : R.End()}
  go.then(Ma.And(G.V(G.Came()), Ma.Ne(G.V(G.GL()), G.K(0))), Seen(), Lost(), kn, ws, Nil{}, v, 1, fin, room, {==}, Unit{}, T.ev.op(Sh.Bin.and{}, G.V(G.Came()), Ma.Ne(G.V(G.GL()), G.K(0)), kn, ws, Nil{}, v, 1, Me.Bit(U32.is_ne(gl, 0)), 1, {==}, {==}, there(gl, ne)), {==},
  go.then(Ma.Eq(G.V(G.Phase()), G.K(3)), G.Root.put(Ma.Sub(G.V(G.Ent()), G.K(1)), G.V(G.GL()), G.V(G.GH()), e0), Offered(), kn, ws, Nil{}, v, 1, fin, room, {==}, Unit{}, {==}, {==},
  T.go.set(G.U0(), G.Root(Ma.Sub(G.V(G.Ent()), G.K(1))), Ma.Put(1, G.V(G.U0()), G.V(G.GL()), e1), kn, ws, Nil{}, v, p, fin, room, {==}, Unit{}, last(0n, kn, ws, Nil{}, v, r, b, hr, hb, {==}),
  T.go.put(1, G.V(G.U0()), G.V(G.GL()), e1, u1, ws, Nil{}, v, p, gl, fin, room, {==}, Unit{}, {==}, {==}, i1,
  T.go.put(1, Ma.Add(G.V(G.U0()), G.K(1)), G.V(G.GH()), e0, u1, ws, [St.Store{1, p, gl}], v, U32.add(p, 1), gh, fin, room, {==}, (i1, Unit{}), {==}, {==}, i2,
  T.go.set(G.Watch(), G.V(G.GL()), Ma.End(), u1, ws, No.Cs(b, 0n, gl, gh), v, gl, fin, room, {==}, (i2, (i1, Unit{})), {==}, {==}))))))

def only.len(ds: List<&2, S.Entry>, +os: List<&2, S.Entry>, h: {Nil{} == List.append(&2, S.Entry, ds, os) : List<&2, S.Entry>}) -> {List.length(&2, S.Entry, ds) == 0n : Nat}:
  match ds h:
    case Nil{} _:
      {==}
    case Con{+d, +rest} e:
      K.zero.succ({List.length(&2, S.Entry, Con{d, rest}) == 0n : Nat}, List.length(&2, S.Entry, List.append(&2, S.Entry, rest, os)), Equal.cong(List<&2, S.Entry>, Nat, x => List.length(&2, S.Entry, x), Nil{}, Con{d, List.append(&2, S.Entry, rest, os)}, e))

def only(+id: Nat, +o: S.Offer, +fs: S.Frames(), +k: Nat, sp: J.Split(Some{S.Own{id, o, fs}}, Nil{}, k)) -> {k == 1n : Nat}:
  (+ds, (+os, (+e, (_, (_, f))))) = sp
  Equal.trans(Nat, k, 1n+List.length(&2, S.Entry, ds), 1n, f, Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, S.Entry, ds), 0n, only.len(ds, os, e)))

def phase.of(+k: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space, +ek: {k == 1n : Nat}, a: S.Link.is(v, two, 65, 3), h: J.Last(1n, k, vs, v, two, s)) -> S.Vars.has(vs, G.Phase(), 3):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Inl{Tuple{_, Tuple{+f, Tuple{+g, +c}}}}}}}:
      %K.some.inj(U32, f, 3, Equal.trans(Maybe<&2, U32>, Some{f}, S.Link(v, two, 65), Some{3}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, 65), Some{f}, g), a)) : S.Vars.has(vs, G.Phase(), _)
      c
    case Tuple{_, Tuple{_, Tuple{_, Inr{Tuple{+e, _}}}}}:
      K.ft(S.Vars.has(vs, G.Phase(), 3), (%ek : {Nat.is_eq(1n, _) == False{} : Bool}; e))

# LEMMA: a lane whose own work is its one entry is in the phase 3
def phase(+id: Nat, +o: S.Offer, +fs: S.Frames(), +k: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +s: S.Space, sp: J.Split(Some{S.Own{id, o, fs}}, Nil{}, k), a: S.Link.is(v, two, 65, 3), h: J.Last(1n, k, vs, v, two, s)) -> S.Vars.has(vs, G.Phase(), 3):
  phase.of(k, vs, v, two, s, only(id, o, fs, k, sp), a, h)

# The state after it
# ------------------

def Goal(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => J.Runs(G.Beside(), vs, v, ws, u) & J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, False{}, False{}, ws, u, n, ms, two, S.Cells.with(cs, m), s) & Nw.Room.now(m, s, 1n) & S.Wrote(S.Cells.mem(cs), m, [J.Watch.spot(s)]) &
    J.Sets(vs, ws, J.Beside.vars()) & J.Writes(v, u, Nil{}, [J.Root(s, 0n), U32.inc(J.Root(s, 0n))])>>>

# the variables that the walk and the way behind it set
def Set.vars() -> List<&2, U32>:
  List.append(&2, U32, List.append(&2, U32, [G.Stop(), G.T(), G.CH(), G.CL(), G.Came(), G.GL(), G.Join()], [G.T(), G.T2(), G.CL(), G.CH(), G.GL(), G.GH(), G.Came()]), [G.Watch(), G.U0()])

# the pointer w to the frames of the call is the one watched word
def held(be: Nc.Beside, +fs: S.Frames(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +n: Lr.Nums, +ms: Lw.Marks(), +w: Nt.Wd, +gl: U32, +gh: U32, r: Lr.Is(n, w, gl, gh), h: S.Holds(m, S.Space.lay(s), shown, Re.Frames.tree(Nc.Beside.frames(be, fs)), w)) -> Lw.Is(n, ms, w, gl, gh):
  match be h:
    case Nc.Beside{_, _, _, +g, _, +js} x:
      Fr.held(S.Cells{m, shown, notes, ss}, s, g, List.append(&2, Fl.Frame, js, fs), n, ms, w, gl, gh, r, x)

def stays(+vs: List<&2, U32>, +ws: List<&2, U32>, +i: U32, +x: U32, +room: Le.Room(vs), h: J.Sets(vs, ws, Set.vars()), no: {Bt.Numbers.has(Set.vars(), i) == False{} : Bool}, v: S.Vars.has(vs, i, x)) -> S.Vars.has(ws, i, x):
  T.sets.stay(vs, ws, Set.vars(), i, x, room, no, h, v)

def made(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +gl: U32, +gh: U32, +q: Nat, +w: Nt.Wd, +x0: Nat, +k: Nat, +ws: List<&2, U32>, +room: Le.Room(vs), +hb: Gc.Le(64n, b),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{1n} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +c0: Gc.Le(x0, 24n),
  +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +he: S.Vars.has(vs, G.Ent(), 1), +sp: J.Split(Some{S.Own{id, S.Offer{f, be}, fs}}, Nil{}, k), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +x1: Nat, +hx: S.Vars.has(vs, G.Ripe(), Gr.U(x1)), +ri: J.Ripe.is(1n, 1n, x1), +hp: S.Vars.has(vs, G.Phase(), 3),
  +how: S.Own.at(Some{S.Own{id, S.Offer{f, be}, fs}}, v, two), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +hw: Lr.Is(n, w, gl, gh), +hh: S.Holds(m, y, shown, Re.Frames.tree(Nc.Beside.frames(be, fs)), w),
  +begun: {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Me.Code.run(Rest(), 0, 0, 0, ws, v) : R.End()}, +came: S.Vars.has(ws, G.Came(), 1), +hgl: S.Vars.has(ws, G.GL(), gl), +hgh: S.Vars.has(ws, G.GH(), gh), +hj: S.Vars.has(ws, G.Join(), 0), +ne: {U32.is_eq(gl, 0) == False{} : Bool},
  +sets: J.Sets(vs, ws, List.append(&2, U32, [G.Stop(), G.T(), G.CH(), G.CL(), G.Came(), G.GL(), G.Join()], [G.T(), G.T2(), G.CL(), G.CH(), G.GL(), G.GH(), G.Came()]))) -> Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  +own = {Some{S.Own{id, S.Offer{f, be}, fs}} : Maybe<&2, S.Own>}
  +p = {Ls.At(Nl.Spot(b, 0n)) : U32}
  +cs = {No.Cs(b, 0n, gl, gh) : St.Stores()}
  +t = {No.slots(v, b, 0n, q, {==}, le, fq, pg, gl, gh) : St.There(cs, v)}
  +i2 = K.p2.fst(W.In(v, 1, U32.add(p, 1)), St.There([St.Store{1, p, gl}], v), t)
  +i1 = K.p2.fst(W.In(v, 1, p), Unit, K.p2.snd(W.In(v, 1, U32.add(p, 1)), St.There([St.Store{1, p, gl}], v), t))
  +u = St.After(cs, v)
  +zs = {Zs(gl, p) : Le.Sets()}
  +w2 = {Le.Puts(zs, ws) : List<&2, U32>}
  +e = Wa.same0(cs, v, t, {==})
  +js = {List.append(&2, U32, [G.Stop(), G.T(), G.CH(), G.CL(), G.Came(), G.GL(), G.Join()], [G.T(), G.T2(), G.CL(), G.CH(), G.GL(), G.GH(), G.Came()]) : List<&2, U32>}
  +rw = room.sets(vs, ws, js, room, sets)
  +all = {T.sets.then(vs, ws, w2, js, [G.Watch(), G.U0()], sets, (zs, ({==}, ({==}, {==})))) : J.Sets(vs, w2, Set.vars())}
  +m1 = {No.Mem(m, b, 0n, w) : H.Mem()}
  +kp = Wa.keeps(Tune.layout(), m, shown, notes, ss, lane, s, of, fine, No.Puts(b, 0n, w), No.in.area(start, lim, b, old, r, y, 0n, w, {==}))
  +gr = No.grows(m, b, 0n, w, hb)
  +hon = {T.sets.stay(vs, ws, js, G.Phase(), 3, room, {==}, sets, hp) : S.Vars.has(ws, G.Phase(), 3)}
  +hen = {T.sets.stay(vs, ws, js, G.Ent(), 1, room, {==}, sets, he) : S.Vars.has(ws, G.Ent(), 1)}
  +n2 = {Q.eq.sym(p, U32.add(p, 1), False{}, Ls.at.ne.next(Nl.Spot(b, 0n), Wa.fits31(Nl.Spot(b, 0n), q, fq, Wa.before(Nl.Spot(b, 0n), Q.times2(13n, q), Nl.long.spot(b, 0n, q, {==}, le))))) : {U32.is_eq(U32.add(p, 1), p) == False{} : Bool}}
  +ek = {only(id, S.Offer{f, be}, fs, k, sp) : {k == 1n : Nat}}
  +l65 = {K.p2.fst(S.Link.is(v, two, 65, 3), S.Link.is(v, two, G.At.own(), S.Bytes(id)), K.p2.snd(S.Link.is(v, two, 64, S.Bytes(id)), K.P2(S.Link.is(v, two, 65, 3), S.Link.is(v, two, G.At.own(), S.Bytes(id))), how)) : S.Link.is(v, two, 65, 3)}
  +run = {Equal.trans(R.End(), Me.Code.run(G.Beside(), 0, 0, 0, vs, v), Me.Code.run(Rest(), 0, 0, 0, ws, v), Some{Me.St{w2, u}}, begun,
      own.run(ws, v, Cd.Low8(Nat.add(960n, b)), b, gl, gh, rw, Nl.base(n, v, start, lim, b, old, r, y, hsp), Nl.base.shr(b, q, fq, le), ne, (came, (hgl, (hgh, (hon, (hen, Unit{}))))), i1, i2)) : J.Runs(G.Beside(), vs, v, w2, u)}
  +ct = {(sp, (stays(vs, w2, G.Fc(), Gr.U(k), room, all, {==}, hf), (x1, (stays(vs, w2, G.Ripe(), Gr.U(x1), room, all, {==}, hx), ri)))) : J.Counted(own, Nil{}, 1n, k, w2)}
  +rd = {Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, p), St.Get(cs, v, 1, p), Some{gl}, St.get(cs, v, 1, p, t), Nl.first(gl, gh, p, v, n2)) : {Me.Read(u, 1, p) == Some{gl} : Maybe<&2, U32>}}
  +ph = {(3, (Wa.link0(v, u, e, two, 65, 3, l65), stays(vs, w2, G.Phase(), 3, room, all, {==}, hp))) : Hp.Ex(U32, z => Gc.And(S.Link.is(u, two, 65, z), S.Vars.has(w2, G.Phase(), z)))}
  +la = {(gl, (rd, (Le.knows(zs, ws, G.Watch(), gl, rw, {==}, {==}), Inl{((%Equal.sym(Nat, k, 1n, ek) : {Nat.is_eq(1n, _) == True{} : Bool}; {==}), ph)}))) : J.Last(1n, k, w2, u, two, s)}
  +hd = {(%Equal.sym(Nt.Wd, Nt.Mem.get(m1, Nl.Spot(b, 0n)), w, M.get.same(m, Nl.Spot(b, 0n), w)) : S.Holds(m1, y, shown, Re.Frames.tree(Nc.Beside.frames(be, fs)), _); H.keep(m, y, shown, m1, y, shown, Re.Frames.tree(Nc.Beside.frames(be, fs)), w, kp, gr, hh)) : S.Holds(m1, y, shown, Re.Frames.tree(Nc.Beside.frames(be, fs)), Nt.Mem.get(m1, Nl.Spot(b, 0n)))}
  +wd = {No.words(m, n, ms, v, b, 0n, q, gl, gh, w, {==}, le, fq, pg, held(be, fs, m, shown, notes, ss, s, n, ms, w, gl, gh, hw, hh), hwo, t) : Lw.Words(m1, n, ms, u, 1, 0n)}
  +va = {(stays(vs, w2, G.Rel(), Gr.U(Sl.Slice.links(two)), room, all, {==}, hr), (stays(vs, w2, G.On(), 1, room, all, {==}, ho), (stays(vs, w2, G.Ent(), 1, room, all, {==}, he), (ct, Le.knows(zs, ws, G.Join(), 0, rw, {==}, hj)))))
    : Gc.And(S.Vars.has(w2, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(S.Vars.has(w2, G.On(), 1), Gc.And(S.Vars.has(w2, G.Ent(), 1), Gc.And(J.Counted(own, Nil{}, 1n, k, w2), S.Vars.has(w2, G.Join(), 0)))))}
  +tk = {(k, (va, (la, (Wa.own0(own, v, u, e, two, how), (Unit{}, ((hd, Unit{}), (Wa.space0(n, v, u, e, s, hsp), wd))))))) : J.Tracks(own, Nil{}, Nil{}, False{}, False{}, w2, u, n, ms, two, S.Cells{m1, shown, notes, ss}, s)}
  +e1 = {Equal.trans(Nt.Wd, Nt.Mem.get(m1, b), Nt.Mem.get(m, b), Nt.Wd.num{1n}, M.get.other(m, Nl.Spot(b, 0n), b, w, Wa.ne.above(b, Nl.Spot(b, 0n), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Unit{}, {==}))), e0) : {Nt.Mem.get(m1, b) == Nt.Wd.num{1n} : Nt.Wd}}
  +f1 = {Equal.trans(Nt.Wd, Nt.Mem.get(m1, Td2.Late(b)), Nt.Mem.get(m, Td2.Late(b)), Nt.Wd.num{x0}, M.get.other(m, Nl.Spot(b, 0n), Td2.Late(b), w, K.lt.ne(Nl.Spot(b, 0n), Td2.Late(b), K.le.lt(Nl.Spot(b, 0n), Td2.Late(b),
      Li.le([b], [], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, Unit{}, {==})))), f0) : {Nt.Mem.get(m1, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}}
  +nw = {At.now(m1, start, lim, b, old, r, y, 1n, (e1, (x0, (f1, c0)))) : Nw.Room.now(m1, s, 1n)}
  +wt = {(cs, ({==}, (t, (Inr{({==}, Inr{Inl{Oi.u32.inc_eq(p)}})}, (Inr{({==}, Inl{{==}})}, Unit{}))))) : J.Writes(v, u, Nil{}, [p, U32.inc(p)])}
  (w2, (u, (m1, (run, (tk, (nw, (No.wrote(m, b, 0n, w, {==}), (sets.in(vs, w2, Set.vars(), J.Beside.vars(), {==}, all), wt))))))))

# From the premises
# -----------------

def walked(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +gl: U32, +gh: U32, +q: Nat, +w: Nt.Wd, +x0: Nat, +k: Nat, +x1: Nat, +wf: U32, +z: U32, +room: Le.Room(vs), +hb: Gc.Le(64n, b),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{1n} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +c0: Gc.Le(x0, 24n),
  +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +ho: S.Vars.has(vs, G.On(), 1), +he: S.Vars.has(vs, G.Ent(), 1), +sp: J.Split(Some{S.Own{id, S.Offer{f, be}, fs}}, Nil{}, k), +hf: S.Vars.has(vs, G.Fc(), Gr.U(k)), +hx: S.Vars.has(vs, G.Ripe(), Gr.U(x1)), +ri: J.Ripe.is(1n, 1n, x1), +hp: S.Vars.has(vs, G.Phase(), 3),
  +how: S.Own.at(Some{S.Own{id, S.Offer{f, be}, fs}}, v, two), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n), +hw: Lr.Is(n, w, gl, gh), +hh: S.Holds(m, y, shown, Re.Frames.tree(Nc.Beside.frames(be, fs)), w),
  +hkl: S.Vars.has(vs, G.KL(), l), +hkh: S.Vars.has(vs, G.KH(), h), +h1: {Me.Read(v, 1, Ls.At(Nl.Spot(b, 0n))) == Some{wf} : Maybe<&2, U32>}, +h2: {Me.Read(v, 1, U32.add(U32.shrn(wf, 2n), 2)) == Some{z} : Maybe<&2, U32>}, fs2: J.Finds(v, J.Walk.vars(vs, l, h, z), gl, gh)) -> Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+ws, (+run, (+came, (+hgl, (+hgh, (+ne, +st)))))) = fs2
  +us = {Us(l, h, z) : Le.Sets()}
  +v0 = {Le.Puts(us, vs) : List<&2, U32>}
  +r0 = Le.room.puts(us, vs, room)
  made(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, l, h, gl, gh, q, w, x0, k, ws, room, hb, fine, of, fq, pg, le, e0, f0, c0, hr, ho, he, sp, hf, x1, hx, ri, hp, how, hsp, hwo, hw, hh,
    ran(0n, vs, v, Cd.Low8(Nat.add(960n, b)), b, l, h, wf, z, ws, room, Nl.base(n, v, start, lim, b, old, r, y, hsp), Nl.base.shr(b, q, fq, le), he, hkl, hkh, h1, h2, run),
    came, hgl, hgh, T.sets.stay(v0, ws, [G.T(), G.T2(), G.CL(), G.CH(), G.GL(), G.GH(), G.Came()], G.Join(), 0, r0, {==}, st, Le.knows(us, vs, G.Join(), 0, room, {==}, {==})), ne,
    T.sets.then(vs, v0, ws, [G.Stop(), G.T(), G.CH(), G.CL(), G.Came(), G.GL(), G.Join()], [G.T(), G.T2(), G.CL(), G.CH(), G.GL(), G.GH(), G.Came()], (us, ({==}, ({==}, {==}))), st))

def opened(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +gl: U32, +gh: U32, +room: Le.Room(vs), +hb: Gc.Le(64n, b), st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), tr: J.Tracks(Some{S.Own{id, S.Offer{f, be}, fs}}, Nil{}, Nil{}, True{}, True{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), nu: At.Counts(m, b, 1n),
  +hkl: S.Vars.has(vs, G.KL(), l), +hkh: S.Vars.has(vs, G.KH(), h), wk: J.Walks(vs, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}, 0n, l, h, gl, gh), fw: J.Beside.frame(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, be, fs, gl, gh)) -> Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+fine, (+of, (+q, (+fq, (+pg, +le))))) = st
  (+k, ((+hr, (+ho, (+he, ((+sp, (+hf, (+x1, (+hx, +ri)))), _)))), (+la, (+how, (_, (_, (+hsp, +hwo))))))) = tr
  (+e0, (+x0, (+f0, +c0))) = nu
  (+wf, (+z, (+h1, (+h2, fd)))) = wk
  (+w, (+hw, +hh)) = fw
  walked(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, l, h, gl, gh, q, w, x0, k, x1, wf, z, room, hb, fine, of, fq, pg, le, e0, f0, c0, hr, ho, he, sp, hf, hx, ri,
    phase(id, S.Offer{f, be}, fs, k, vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, sp, K.p2.fst(S.Link.is(v, two, 65, 3), S.Link.is(v, two, G.At.own(), S.Bytes(id)), K.p2.snd(S.Link.is(v, two, 64, S.Bytes(id)), K.P2(S.Link.is(v, two, 65, 3), S.Link.is(v, two, G.At.own(), S.Bytes(id))), how)), la),
    how, hsp, hwo, hw, hh, hkl, hkh, h1, h2, fd)

def Under(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +gl: U32, +gh: U32) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> J.Tracks(Some{S.Own{id, S.Offer{f, be}, fs}}, Nil{}, Nil{}, True{}, True{}, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> Nw.Room.now(m, S.Space{start, lim, base, old, r, y}, 1n) -> J.Walks(vs, v, S.Space{start, lim, base, old, r, y}, 0n, l, h, gl, gh) -> J.Beside.frame(n, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, be, fs, gl, gh) -> Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y})

def moved(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +gl: U32, +gh: U32, +room: Le.Room(vs), +le: Gc.Le(U32.to_nat(1024), base), +hkl: S.Vars.has(vs, G.KL(), l), +hkh: S.Vars.has(vs, G.KH(), h)) -> Under(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, base, old, r, y, l, h, gl, gh):
  +b = Nat.sub(base, 960n)
  +eb = {K.le.sub(960n, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, le)) : {Nat.add(960n, b) == base : Nat}}
  +hb = {(%Equal.sym(Nat, Nat.add(960n, b), base, eb) : Gc.Le(U32.to_nat(1024), _); le) : Gc.Le(64n, b)}
  %eb : Under(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, _, old, r, y, l, h, gl, gh)
  st => tr => nu => wk => fw => opened(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, l, h, gl, gh, room, hb, st, tr, At.counts(m, start, lim, b, old, r, y, 1n, nu), hkl, hkh, wk, fw)

def all(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, cs: S.Cells, s: S.Space, +l: U32, +h: U32, +gl: U32, +gh: U32, +room: Le.Room(vs), +hkl: S.Vars.has(vs, G.KL(), l), +hkh: S.Vars.has(vs, G.KH(), h),
  st: J.Stands(lane, cs, s, v), tr: J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, True{}, True{}, vs, v, n, ms, two, cs, s), nu: Nw.Room.now(S.Cells.mem(cs), s, 1n), wk: J.Walks(vs, v, s, 0n, l, h, gl, gh), fw: J.Beside.frame(n, cs, s, S.Offer.beside(o), fs, gl, gh)) -> Goal(n, ms, two, id, o, fs, vs, v, cs, s):
  match o cs s st tr nu wk fw:
    case S.Offer{+f, +be} S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +st0 tr0 nu0 wk0 fw0:
      moved(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, base, old, r, y, l, h, gl, gh, room, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0), hkl, hkh)(st0)(tr0)(nu0)(wk0)(fw0)

# LEMMA: Beside.own.law of ./lanes_jumps.bend
def beside.own.law() -> J.Beside.own.law():
  +lane => +id => +o => +fs => +vs => +v => +n => +ms => +two => +cs => +s => +l => +h => +gl => +gh => +long => st => tr => nu => +hkl => +hkh => wk => fw =>
    all(n, ms, two, lane, id, o, fs, vs, v, cs, s, l, h, gl, gh, T.room(vs, long), hkl, hkh, st, tr, nu, wk, fw)
