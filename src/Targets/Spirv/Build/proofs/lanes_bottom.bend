# The jump that ends a turn, before it goes on
# ============================================
#
# J.Before.law of lanes_jumps.bend leaves out the goto to the bottom frame. Here it is, for a turn with no checkpoint: with one the lane stops all others in the same pass.
# LEMMA bottom: the mode off becomes none, in the variable and in the slice. Nothing else changes, but for the variables that tell where the jump goes.
# LEMMA bottom.learns: this is the first jump of the first lane, and it still has to look which forks are there. Then the walk begins.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ../../../shared/word.bend as Kw
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_note_run.bend as Nr
import ./lanes_before.bend as Bf
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W

# The statement
# -------------

# the mode after the last value of a turn
def Moved(+m: U32) -> U32:
  Bool.pick(U32, U32.is_eq(m, G.Mode.off()), G.Mode.none(), m)

def Bottom.word() -> U32:
  U32.shrn(G.Bottom.bytes(), 2n)

def Bottom.vars() -> List<&2, U32>:
  [G.Mode(), G.KL(), G.KH(), G.KF(), G.Goes()]

# xl: the function of the bottom frame. w: the frame that the lane watches
def Bottom.law() -> Type:
  @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+two: Nat -> @+xl: U32 -> @+xh: U32 -> @+yh: U32 -> @+m: U32 -> @+w: U32 -> @+q: U32 -> @+k: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} ->
  S.Vars.has(vs, Ma.Code(), J.Goto()) -> S.Vars.has(vs, Ma.XL(), xl) -> S.Vars.has(vs, Ma.XHi(), xh) -> S.Vars.has(vs, Ma.YL(), G.Bottom.bytes()) -> S.Vars.has(vs, Ma.YHi(), yh) -> S.Vars.has(vs, G.On(), 1) -> S.Vars.has(vs, G.Mode(), m) ->
  S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))) -> S.Vars.has(vs, G.Join(), 0) -> S.Vars.has(vs, G.Watch(), w) -> S.Vars.has(vs, G.Late.var(), q) -> S.Vars.has(vs, Ma.Left(), k) -> {J.Jump.learns(q, k) == False{} : Bool} -> {U32.and(q, 1) == 0 : U32} ->
  {U32.is_eq(xh, 1920) == False{} : Bool} -> {J.Jump.is_frame(yh) == True{} : Bool} -> {Me.Read(v, 1, Bottom.word()) == Some{xl} : Maybe<&2, U32>} -> S.Link.is(v, two, G.At.ground(), 0) -> {U32.is_eq(G.Bottom.bytes(), w) == False{} : Bool} -> S.Link.is(v, two, G.At.mode(), m) ->
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => J.Runs(G.Before(), vs, v, ws, u) & J.Sets(vs, ws, Bottom.vars()) & J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}) &
    S.Vars.has(ws, G.KF(), xl) & S.Vars.has(ws, G.Goes(), 1) & S.Vars.has(ws, G.Mode(), Moved(m)) & S.Link.is(u, two, G.At.mode(), Moved(m))>>

# the same, whether yh points to a frame or not
def Bottom.any.law() -> Type:
  @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+two: Nat -> @+xl: U32 -> @+xh: U32 -> @+yh: U32 -> @+m: U32 -> @+w: U32 -> @+q: U32 -> @+k: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} ->
  S.Vars.has(vs, Ma.Code(), J.Goto()) -> S.Vars.has(vs, Ma.XL(), xl) -> S.Vars.has(vs, Ma.XHi(), xh) -> S.Vars.has(vs, Ma.YL(), G.Bottom.bytes()) -> S.Vars.has(vs, Ma.YHi(), yh) -> S.Vars.has(vs, G.On(), 1) -> S.Vars.has(vs, G.Mode(), m) ->
  S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))) -> S.Vars.has(vs, G.Join(), 0) -> S.Vars.has(vs, G.Watch(), w) -> S.Vars.has(vs, G.Late.var(), q) -> S.Vars.has(vs, Ma.Left(), k) -> {J.Jump.learns(q, k) == False{} : Bool} -> {U32.and(q, 1) == 0 : U32} ->
  {U32.is_eq(xh, 1920) == False{} : Bool} -> @+fb: Bool -> {J.Jump.is_frame(yh) == fb : Bool} -> {Me.Read(v, 1, Bottom.word()) == Some{xl} : Maybe<&2, U32>} -> S.Link.is(v, two, G.At.ground(), 0) -> {U32.is_eq(G.Bottom.bytes(), w) == False{} : Bool} -> S.Link.is(v, two, G.At.mode(), m) ->
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => J.Runs(G.Before(), vs, v, ws, u) & J.Sets(vs, ws, Bottom.vars()) & J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}) &
    S.Vars.has(ws, G.KF(), xl) & S.Vars.has(ws, G.Goes(), 1) & S.Vars.has(ws, G.Mode(), Moved(m)) & S.Link.is(u, two, G.At.mode(), Moved(m))>>

# Its proof
# ---------

def Wishes() -> Sh.Code:
  Ma.Let(G.Wish(), G.K(2), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Tops())))

def Off() -> Sh.Code:
  G.When(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.off())), G.Mode.put(G.Mode.none(), Ma.End()))

def Inner() -> Sh.Code:
  G.Seq(Off(), G.When(Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)), Wishes()))

# what is known of the variables
def Us(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32) -> Le.Sets():
  [Le.Known{Ma.Code(), J.Goto()}, Le.Known{Ma.XL(), xl}, Le.Known{Ma.XHi(), xh}, Le.Known{Ma.YL(), G.Bottom.bytes()}, Le.Known{Ma.YHi(), yh}, Le.Known{Ma.PD(), T.D(vs, Ma.PD())}, Le.Known{G.On(), 1}, Le.Known{G.Mode(), m},
    Le.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, Le.Known{G.Join(), 0}, Le.Known{G.Watch(), w}, Le.Known{G.Late.var(), q}, Le.Known{Ma.Left(), k}]

# what the first code sets
def Xs(+xl: U32, +yh: U32) -> Le.Sets():
  [Le.Known{G.Goes(), 1}, Le.Known{G.KF(), xl}, Le.Known{G.KH(), yh}, Le.Known{G.KL(), G.Bottom.bytes()}]

def Us4(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32) -> Le.Sets():
  List.append(&2, Le.Known, Xs(xl, yh), Us(vs, v, two, xl, xh, yh, m, w, q, k))

# with the new mode, when b says that the mode was off
def Moves(b: Bool, +us: Le.Sets()) -> Le.Sets():
  match b:
    case True{}: Con{Le.Known{G.Mode(), G.Mode.none()}, us}
    case False{}: us

def Puts.at(b: Bool, +two: Nat) -> St.Stores():
  match b:
    case True{}: [St.Store{0, J.Link.word(two, G.At.mode()), G.Mode.none()}]
    case False{}: Nil{}

def off(b: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +r: Le.Room(vs), +i: W.In(v, 0, J.Link.word(two, G.At.mode())), +e: {U32.is_eq(m, G.Mode.off()) == b : Bool}) ->
  J.Runs(Off(), Le.Puts(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs), v, Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), St.After(Puts.at(b, two), v)):
  match b:
    case True{}:
      +us = {Us4(vs, v, two, xl, xh, yh, m, w, q, k) : Le.Sets()}
      +j = J.Link.word(two, G.At.mode())
      +q = {T.ev.op(Sh.Bin.eq{}, G.V(G.Mode()), G.K(G.Mode.off()), us, vs, Nil{}, v, m, G.Mode.off(), Me.Bit(U32.is_eq(m, G.Mode.off())), {==}, {==}, {==}) : T.Ev(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.off())), us, vs, Nil{}, v, Me.Bit(U32.is_eq(m, G.Mode.off())))}
      +u5 = {Con{Le.Known{G.Mode(), G.Mode.none()}, us} : Le.Sets()}
      +fin = {Some{Me.St{Le.Puts(u5, vs), St.After([St.Store{0, j, G.Mode.none()}], v)}} : R.End()}
      T.go.yes(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.off())), G.Mode.put(G.Mode.none(), Ma.End()), us, vs, Nil{}, v, Me.Bit(U32.is_eq(m, G.Mode.off())), fin, r, {==}, Unit{}, q, Wo.bit.yes(U32.is_eq(m, G.Mode.off()), e),
        T.go.set(G.Mode(), G.K(G.Mode.none()), G.Hold(G.K(G.At.mode()), G.K(G.Mode.none()), Ma.End()), us, vs, Nil{}, v, G.Mode.none(), fin, r, {==}, Unit{}, {==},
          T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(G.At.mode())), G.K(G.Mode.none()), Ma.End(), u5, vs, Nil{}, v, j, G.Mode.none(), fin, r, {==}, Unit{},
            T.ev.op(Sh.Bin.add{}, G.V(G.Rel()), G.K(G.At.mode()), u5, vs, Nil{}, v, Gr.U(Sl.Slice.links(two)), G.At.mode(), j, {==}, {==}, {==}), {==}, i, {==})))
    case False{}:
      +us = {Us4(vs, v, two, xl, xh, yh, m, w, q, k) : Le.Sets()}
      +j = J.Link.word(two, G.At.mode())
      +q = {T.ev.op(Sh.Bin.eq{}, G.V(G.Mode()), G.K(G.Mode.off()), us, vs, Nil{}, v, m, G.Mode.off(), Me.Bit(U32.is_eq(m, G.Mode.off())), {==}, {==}, {==}) : T.Ev(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.off())), us, vs, Nil{}, v, Me.Bit(U32.is_eq(m, G.Mode.off())))}
      T.go.no(Ma.Eq(G.V(G.Mode()), G.K(G.Mode.off())), G.Mode.put(G.Mode.none(), Ma.End()), us, vs, Nil{}, v, Me.Bit(U32.is_eq(m, G.Mode.off())), r, {==}, Unit{}, q, Wo.bit.no(U32.is_eq(m, G.Mode.off()), e))

def free.ground(+two: Nat) -> T.Free(0, J.Link.word(two, G.At.ground()), [J.Link.word(two, G.At.mode())], Nil{}):
  %Equal.sym(Bool, U32.is_eq(J.Link.word(two, G.At.mode()), J.Link.word(two, G.At.ground())), False{}, T.far(Gr.U(Sl.Slice.links(two)), G.At.mode(), G.At.ground(), {==})) : K.P2(Le.Yes(Bool.and(Bool.not(_), True{})), Le.Yes(True{}))
  ({==}, {==})

# the write of the mode is not to the word of the checkpoint
def ground(b: Bool, +v: Mm.Buffers, +two: Nat, +i: W.In(v, 0, J.Link.word(two, G.At.mode())), +no: S.Link.is(v, two, G.At.ground(), 0)) -> {Me.Read(St.After(Puts.at(b, two), v), 0, J.Link.word(two, G.At.ground())) == Some{0} : Maybe<&2, U32>}:
  match b:
    case True{}:
      Equal.trans(Maybe<&2, U32>, Me.Read(St.After([St.Store{0, J.Link.word(two, G.At.mode()), G.Mode.none()}], v), 0, J.Link.word(two, G.At.ground())), Me.Read(v, 0, J.Link.word(two, G.At.ground())), Some{0},
        T.stay(v, St.After([St.Store{0, J.Link.word(two, G.At.mode()), G.Mode.none()}], v), [J.Link.word(two, G.At.mode())], Nil{}, 0, J.Link.word(two, G.At.ground()), free.ground(two), ([St.Store{0, J.Link.word(two, G.At.mode()), G.Mode.none()}], ({==}, ((i, Unit{}), (Inl{({==}, Inl{{==}})}, Unit{}))))), no)
    case False{}: no

# there is no checkpoint, so no lane is stopped
def alone.at(+us: Le.Sets(), +vs: List<&2, U32>, +u: Mm.Buffers, +two: Nat, +r: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)), +hr: {Le.Look(us, vs, G.Rel()) == Some{Gr.U(Sl.Slice.links(two))} : Maybe<&2, U32>}, +no: {Me.Read(u, 0, J.Link.word(two, G.At.ground())) == Some{0} : Maybe<&2, U32>}) ->
  J.Runs(G.When(Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)), Wishes()), Le.Puts(us, vs), u, Le.Puts(us, vs), u):
  T.go.no(Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)), Wishes(), us, vs, Nil{}, u, 0, r, ok, Unit{}, T.ev.op(Sh.Bin.ne{}, G.M(G.K(G.At.ground())), G.K(0), us, vs, Nil{}, u, 0, 0, 0, T.ev.at(0, Ma.Add(G.V(G.Rel()), G.K(G.At.ground())), us, vs, Nil{}, u, J.Link.word(two, G.At.ground()), 0,
    T.ev.op(Sh.Bin.add{}, G.V(G.Rel()), G.K(G.At.ground()), us, vs, Nil{}, u, Gr.U(Sl.Slice.links(two)), G.At.ground(), J.Link.word(two, G.At.ground()), hr, {==}, {==}), no), {==}, {==}), {==})

def alone(b: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +r: Le.Room(vs), +i: W.In(v, 0, J.Link.word(two, G.At.mode())), +no: S.Link.is(v, two, G.At.ground(), 0)) ->
  J.Runs(G.When(Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)), Wishes()), Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), St.After(Puts.at(b, two), v), Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), St.After(Puts.at(b, two), v)):
  match b:
    case True{}: alone.at(Con{Le.Known{G.Mode(), G.Mode.none()}, Us4(vs, v, two, xl, xh, yh, m, w, q, k)}, vs, St.After(Puts.at(True{}, two), v), two, r, {==}, {==}, ground(True{}, v, two, i, no))
    case False{}: alone.at(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs, v, two, r, {==}, {==}, no)

def same.bit(+x: U32) -> {Me.Bit(U32.is_eq(x, x)) == 1 : U32}:
  %Equal.sym(Bool, U32.is_eq(x, x), True{}, Wo.same(x)) : {Me.Bit(_) == 1 : U32}
  {==}

# the first question of Before
def ends(+b: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +r: Le.Room(vs), +i: W.In(v, 0, J.Link.word(two, G.At.mode())), +e: {U32.is_eq(m, G.Mode.off()) == b : Bool}, +no: S.Link.is(v, two, G.At.ground(), 0), +rd: {Me.Read(v, 1, Bottom.word()) == Some{xl} : Maybe<&2, U32>}) ->
  J.Runs(Bf.Ends(), Le.Puts(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs), v, Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), St.After(Puts.at(b, two), v)):
  +us = {Us4(vs, v, two, xl, xh, yh, m, w, q, k) : Le.Sets()}
  +ws = {Le.Puts(Moves(b, us), vs) : List<&2, U32>}
  +u = {St.After(Puts.at(b, two), v) : Mm.Buffers}
  +fin = {Some{Me.St{ws, u}} : R.End()}
  +same = {same.bit(xl) : {Me.Bit(U32.is_eq(xl, xl)) == 1 : U32}}
  T.go.yes(Ma.And(Bf.To(), Ma.And(G.V(G.On()), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes())))), G.When(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), Inner()), us, vs, Nil{}, v, 1, fin, r, {==}, Unit{}, {==}, {==},
    T.go.yes(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), Inner(), us, vs, Nil{}, v, 1, fin, r, {==}, Unit{},
      (%same : T.Ev(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), us, vs, Nil{}, v, _); T.ev.op(Sh.Bin.eq{}, Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X(), us, vs, Nil{}, v, xl, xl, Me.Bit(U32.is_eq(xl, xl)), T.ev.at(1, G.K(U32.shrn(G.Bottom.bytes(), 2n)), us, vs, Nil{}, v, Bottom.word(), xl, {==}, rd), {==}, {==})), {==},
      Equal.trans(R.End(), Me.Code.run(Inner(), 0, 0, 0, Le.Puts(us, vs), v), Me.Code.run(G.When(Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)), Wishes()), 0, 0, 0, ws, u), fin, Le.seq(Off(), G.When(Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)), Wishes()), 0, Le.Puts(us, vs), v, ws, u, off(b, vs, v, two, xl, xh, yh, m, w, q, k, r, i, e)), alone(b, vs, v, two, xl, xh, yh, m, w, q, k, r, i, no))))

def First.code() -> Sh.Code:
  Ma.Let(G.Join(), G.K(0), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.GiveUp(), G.Seq(G.Pop(), G.Top.late()), Ma.End()})

def Watched.code() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(1)), Ma.Let(G.Join(), G.K(1), Ma.End()), Sh.Code.if{Ma.Eq(G.V(G.Phase()), G.K(3)), G.Finish(), G.Pop(), Ma.End()}, Ma.End()}

def back.at(+us: Le.Sets(), +vs: List<&2, U32>, +u: Mm.Buffers, +w: U32, +r: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)), +hj: {Le.Look(us, vs, G.Join()) == Some{0} : Maybe<&2, U32>}, +hl: {Le.Look(us, vs, G.KL()) == Some{G.Bottom.bytes()} : Maybe<&2, U32>}, +hw: {Le.Look(us, vs, G.Watch()) == Some{w} : Maybe<&2, U32>}, +far: {U32.is_eq(G.Bottom.bytes(), w) == False{} : Bool}) ->
  J.Runs(G.Back(), Le.Puts(us, vs), u, Le.Puts(us, vs), u):
  +ws = {Le.Puts(us, vs) : List<&2, U32>}
  +t = {Ma.Eq(G.V(G.KL()), G.V(G.Watch())) : Sh.Exp}
  Equal.trans(R.End(), Me.Code.run(G.Back(), 0, 0, 0, ws, u), Me.Code.run(G.When(t, Watched.code()), 0, 0, 0, ws, u), Some{Me.St{ws, u}},
    Le.seq(G.When(G.V(G.Join()), First.code()), G.When(t, Watched.code()), 0, ws, u, ws, u, T.go.no(G.V(G.Join()), First.code(), us, vs, Nil{}, u, 0, r, ok, Unit{}, hj, {==})),
    T.go.no(t, Watched.code(), us, vs, Nil{}, u, Me.Bit(U32.is_eq(G.Bottom.bytes(), w)), r, ok, Unit{}, T.ev.op(Sh.Bin.eq{}, G.V(G.KL()), G.V(G.Watch()), us, vs, Nil{}, u, G.Bottom.bytes(), w, Me.Bit(U32.is_eq(G.Bottom.bytes(), w)), hl, hw, {==}), Wo.bit.no(U32.is_eq(G.Bottom.bytes(), w), far)))

# a value for a frame that nobody watches
def back(b: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +u: Mm.Buffers, +r: Le.Room(vs), +far: {U32.is_eq(G.Bottom.bytes(), w) == False{} : Bool}) ->
  J.Runs(G.Back(), Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), u, Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), u):
  match b:
    case True{}: back.at(Con{Le.Known{G.Mode(), G.Mode.none()}, Us4(vs, v, two, xl, xh, yh, m, w, q, k)}, vs, u, w, r, {==}, {==}, {==}, {==}, far)
    case False{}: back.at(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs, u, w, r, {==}, {==}, {==}, {==}, far)

def goes.at(+us: Le.Sets(), +vs: List<&2, U32>, +u: Mm.Buffers, +xl: U32, +yh: U32, +q: U32, +k: U32, +r: Le.Room(vs), +ok: Le.Yes(Le.Sets.ok(us)), +hq: {Le.Look(us, vs, G.Late.var()) == Some{q} : Maybe<&2, U32>}, +hk: {Le.Look(us, vs, Ma.Left()) == Some{k} : Maybe<&2, U32>}, +hc: {Le.Look(us, vs, Ma.Code()) == Some{J.Goto()} : Maybe<&2, U32>}, +hx: {Le.Look(us, vs, Ma.XL()) == Some{xl} : Maybe<&2, U32>},
  +hl: {Le.Look(us, vs, G.KL()) == Some{G.Bottom.bytes()} : Maybe<&2, U32>}, +hh: {Le.Look(us, vs, G.KH()) == Some{yh} : Maybe<&2, U32>}, +fb: Bool, +f: {J.Jump.is_frame(yh) == fb : Bool}, +rd: {Me.Read(u, 1, Bottom.word()) == Some{xl} : Maybe<&2, U32>}, +nl: {J.Jump.learns(q, k) == False{} : Bool}, run: J.Runs(G.Back(), Le.Puts(us, vs), u, Le.Puts(us, vs), u)) ->
  J.Runs(Bf.Goes(), Le.Puts(us, vs), u, Le.Puts(us, vs), u):
  match fb:
    case True{}:
      Bf.frame(True{}, True{}, us, vs, u, J.Goto(), xl, G.Bottom.bytes(), yh, xl, q, k, Le.Puts(us, vs), u, r, ok, hq, hk, hc, hx, hl, hh, f, Wo.same(xl), Inr{(rd, nl)}, run)
    case False{}:
      T.go.no(G.IsFrame(G.V(G.KH())), Bf.Framed(), us, vs, Nil{}, u, Me.Bit(J.Jump.is_frame(yh)), r, ok, Unit{},
        T.ev.op(Sh.Bin.eq{}, Ma.Shr(G.V(G.KH()), 7), G.K(Kw.Kind.frame()), us, vs, Nil{}, u, U32.shrn(yh, 7n), Kw.Kind.frame(), Me.Bit(J.Jump.is_frame(yh)), T.ev.op(Sh.Bin.shr{}, G.V(G.KH()), G.K(7), us, vs, Nil{}, u, yh, 7, U32.shrn(yh, 7n), hh, {==}, T.shr7(yh)), {==}, {==}), Wo.bit.no(J.Jump.is_frame(yh), f))

# the write to the slice is not to the cells
def cells(b: Bool, +v: Mm.Buffers, +two: Nat, +i: W.In(v, 0, J.Link.word(two, G.At.mode()))) -> {Me.Read(St.After(Puts.at(b, two), v), 1, Bottom.word()) == Me.Read(v, 1, Bottom.word()) : Maybe<&2, U32>}:
  match b:
    case True{}: St.kept([St.Store{0, J.Link.word(two, G.At.mode()), G.Mode.none()}], v, 1, Bottom.word(), (i, Unit{}), {==})
    case False{}: {==}

def goes(b: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +r: Le.Room(vs), +i: W.In(v, 0, J.Link.word(two, G.At.mode())), +rd: {Me.Read(v, 1, Bottom.word()) == Some{xl} : Maybe<&2, U32>}, +fb: Bool, +f: {J.Jump.is_frame(yh) == fb : Bool}, +far: {U32.is_eq(G.Bottom.bytes(), w) == False{} : Bool}, +nl: {J.Jump.learns(q, k) == False{} : Bool}) ->
  J.Runs(Bf.Goes(), Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), St.After(Puts.at(b, two), v), Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), St.After(Puts.at(b, two), v)):
  match b:
    case True{}:
      +u = {St.After(Puts.at(True{}, two), v) : Mm.Buffers}
      goes.at(Con{Le.Known{G.Mode(), G.Mode.none()}, Us4(vs, v, two, xl, xh, yh, m, w, q, k)}, vs, u, xl, yh, q, k, r, {==}, {==}, {==}, {==}, {==}, {==}, {==}, fb, f, Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, Bottom.word()), Me.Read(v, 1, Bottom.word()), Some{xl}, cells(True{}, v, two, i), rd), nl, back(True{}, vs, v, two, xl, xh, yh, m, w, q, k, u, r, far))
    case False{}:
      goes.at(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs, v, xl, yh, q, k, r, {==}, {==}, {==}, {==}, {==}, {==}, {==}, fb, f, rd, nl, back(False{}, vs, v, two, xl, xh, yh, m, w, q, k, v, r, far))

def late(b: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +u: Mm.Buffers, +r: Le.Room(vs), +ev: {U32.and(q, 1) == 0 : U32}, rs: Le.Room(Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs))) -> J.Runs(G.When(Bf.Lates(), G.Late()), Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), u, Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), u):
  match b rs:
    case True{} rs:
      +us = {Con{Le.Known{G.Mode(), G.Mode.none()}, Us4(vs, v, two, xl, xh, yh, m, w, q, k)} : Le.Sets()}
      Bf.late(Le.Puts(us, vs), u, rs, q, Le.knows(us, vs, G.Late.var(), q, r, {==}, {==}), ev)
    case False{} rs:
      Bf.late(Le.Puts(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs), u, rs, q, Le.knows(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs, G.Late.var(), q, r, {==}, {==}), ev)

def rest(+b: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +r: Le.Room(vs), +rs: Le.Room(Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs)), +i: W.In(v, 0, J.Link.word(two, G.At.mode())), +e: {U32.is_eq(m, G.Mode.off()) == b : Bool}, +no: S.Link.is(v, two, G.At.ground(), 0), +rd: {Me.Read(v, 1, Bottom.word()) == Some{xl} : Maybe<&2, U32>},
  +fb: Bool, +f: {J.Jump.is_frame(yh) == fb : Bool}, +far: {U32.is_eq(G.Bottom.bytes(), w) == False{} : Bool}, +nl: {J.Jump.learns(q, k) == False{} : Bool}, +ev: {U32.and(q, 1) == 0 : U32}) ->
  J.Runs(Bf.Rest(), Le.Puts(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs), v, Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), St.After(Puts.at(b, two), v)):
  +ws = {Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs) : List<&2, U32>}
  +u = {St.After(Puts.at(b, two), v) : Mm.Buffers}
  +fin = {Some{Me.St{ws, u}} : R.End()}
  Equal.trans(R.End(), Me.Code.run(Bf.Rest(), 0, 0, 0, Le.Puts(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs), v), Me.Code.run(G.Seq(Bf.Goes(), G.When(Bf.Lates(), G.Late())), 0, 0, 0, ws, u), fin,
    Le.seq(Bf.Ends(), G.Seq(Bf.Goes(), G.When(Bf.Lates(), G.Late())), 0, Le.Puts(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs), v, ws, u, ends(b, vs, v, two, xl, xh, yh, m, w, q, k, r, i, e, no, rd)),
    Equal.trans(R.End(), Me.Code.run(G.Seq(Bf.Goes(), G.When(Bf.Lates(), G.Late())), 0, 0, 0, ws, u), Me.Code.run(G.When(Bf.Lates(), G.Late()), 0, 0, 0, ws, u), fin,
      Le.seq(Bf.Goes(), G.When(Bf.Lates(), G.Late()), 0, ws, u, ws, u, goes(b, vs, v, two, xl, xh, yh, m, w, q, k, r, i, rd, fb, f, far, nl)), late(b, vs, v, two, xl, xh, yh, m, w, q, k, u, r, ev, rs)))

# the variables that say where the jump goes
def first(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +fin: R.End(), +r: Le.Room(vs), next: {Me.Code.run(Sh.Code.if{Bf.First(), Ma.Let(G.Goes(), G.K(0), G.Collected()), Bf.Rest(), Ma.End()}, 0, 0, 0, Le.Puts(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs), v) == fin : R.End()}) -> {Me.Code.run(G.Before(), 0, 0, 0, Le.Puts(Us(vs, v, two, xl, xh, yh, m, w, q, k), vs), v) == fin : R.End()}:
  +u0 = {Us(vs, v, two, xl, xh, yh, m, w, q, k) : Le.Sets()}
  +u1 = {Con{Le.Known{G.KL(), G.Bottom.bytes()}, u0} : Le.Sets()}
  +u2 = {Con{Le.Known{G.KH(), yh}, u1} : Le.Sets()}
  +u3 = {Con{Le.Known{G.KF(), xl}, u2} : Le.Sets()}
  +c5 = {Sh.Code.if{Bf.First(), Ma.Let(G.Goes(), G.K(0), G.Collected()), Bf.Rest(), Ma.End()} : Sh.Code}
  +c4 = {Ma.Let(G.Goes(), Ma.Join(Bf.To(), Ma.Shr(G.V(Ma.Code()), 7)), c5) : Sh.Code}
  +c3 = {Ma.Let(G.KF(), G.Pick(Bf.To(), Ma.X(), G.V(Ma.PD())), c4) : Sh.Code}
  +c2 = {Ma.Let(G.KH(), G.Pick(Bf.One(), Ma.XH(), Ma.YH()), c3) : Sh.Code}
  T.go.set(G.KL(), G.Pick(Bf.One(), Ma.X(), Ma.Y()), c2, u0, vs, Nil{}, v, G.Bottom.bytes(), fin, r, {==}, Unit{}, Bf.picked(False{}, xl, G.Bottom.bytes()),
  T.go.set(G.KH(), G.Pick(Bf.One(), Ma.XH(), Ma.YH()), c3, u1, vs, Nil{}, v, yh, fin, r, {==}, Unit{}, Bf.picked(False{}, xh, yh),
  T.go.set(G.KF(), G.Pick(Bf.To(), Ma.X(), G.V(Ma.PD())), c4, u2, vs, Nil{}, v, xl, fin, r, {==}, Unit{}, Bf.picked(True{}, xl, T.D(vs, Ma.PD())),
  T.go.set(G.Goes(), Ma.Join(Bf.To(), Ma.Shr(G.V(Ma.Code()), 7)), c5, u3, vs, Nil{}, v, 1, fin, r, {==}, Unit{}, {==}, next))))

# it is not the first word of a collection
def second(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +fin: R.End(), +r: Le.Room(vs), +h1: {U32.is_eq(xh, 1920) == False{} : Bool}, next: {Me.Code.run(Bf.Rest(), 0, 0, 0, Le.Puts(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs), v) == fin : R.End()}) -> {Me.Code.run(Sh.Code.if{Bf.First(), Ma.Let(G.Goes(), G.K(0), G.Collected()), Bf.Rest(), Ma.End()}, 0, 0, 0, Le.Puts(Us4(vs, v, two, xl, xh, yh, m, w, q, k), vs), v) == fin : R.End()}:
  +u4 = {Us4(vs, v, two, xl, xh, yh, m, w, q, k) : Le.Sets()}
  +ws = {Le.Puts(u4, vs) : List<&2, U32>}
  +x = Me.Bit(U32.is_eq(xh, 1920))
  R.if.no(o => {o == fin : R.End()}, Bf.First(), Ma.Let(G.Goes(), G.K(0), G.Collected()), Bf.Rest(), Ma.End(), 0, 0, ws, v, x,
    T.ev.is(Bf.First(), u4, vs, Nil{}, v, x, r, {==}, Unit{}, T.ev.op(Sh.Bin.and{}, Bf.To(), Ma.Eq(Ma.XH(), G.K(1920)), u4, vs, Nil{}, v, 1, x, x, {==}, {==}, Nr.both(True{}, U32.is_eq(xh, 1920)))), Wo.bit.no(U32.is_eq(xh, 1920), h1),
    Equal.trans(R.End(), R.Then(Me.Code.run(Bf.Rest(), 0, 0, 0, ws, v), Ma.End(), 0, 0), Me.Code.run(Bf.Rest(), 0, 0, 0, ws, v), fin, Jp.nothing(Me.Code.run(Bf.Rest(), 0, 0, 0, ws, v), 0, 0), next))

# Before, with the variables as known ones
def whole(+b: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +r: Le.Room(vs), +rs: Le.Room(Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs)), +i: W.In(v, 0, J.Link.word(two, G.At.mode())), +e: {U32.is_eq(m, G.Mode.off()) == b : Bool}, +no: S.Link.is(v, two, G.At.ground(), 0), +rd: {Me.Read(v, 1, Bottom.word()) == Some{xl} : Maybe<&2, U32>},
  +fb: Bool, +f: {J.Jump.is_frame(yh) == fb : Bool}, +far: {U32.is_eq(G.Bottom.bytes(), w) == False{} : Bool}, +h1: {U32.is_eq(xh, 1920) == False{} : Bool}, +nl: {J.Jump.learns(q, k) == False{} : Bool}, +ev: {U32.and(q, 1) == 0 : U32}) ->
  J.Runs(G.Before(), Le.Puts(Us(vs, v, two, xl, xh, yh, m, w, q, k), vs), v, Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), St.After(Puts.at(b, two), v)):
  first(vs, v, two, xl, xh, yh, m, w, q, k, Some{Me.St{Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), St.After(Puts.at(b, two), v)}}, r, second(vs, v, two, xl, xh, yh, m, w, q, k, Some{Me.St{Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), St.After(Puts.at(b, two), v)}}, r, h1, rest(b, vs, v, two, xl, xh, yh, m, w, q, k, r, rs, i, e, no, rd, fb, f, far, nl, ev)))

# What it leaves
# --------------

def moved(b: Bool, +m: U32, +e: {U32.is_eq(m, G.Mode.off()) == b : Bool}) -> {Bool.pick(U32, b, G.Mode.none(), m) == Moved(m) : U32}:
  %e : {Bool.pick(U32, _, G.Mode.none(), m) == Moved(m) : U32}
  {==}

def Said(+b: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32) -> Data:
  Gc.And(J.Sets(vs, Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), Bottom.vars()), Gc.And(J.Writes(v, St.After(Puts.at(b, two), v), [J.Link.word(two, G.At.mode())], Nil{}), Gc.And(S.Vars.has(Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), G.KF(), xl), Gc.And(S.Vars.has(Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), G.Goes(), 1),
    Gc.And(S.Vars.has(Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), G.Mode(), Bool.pick(U32, b, G.Mode.none(), m)), S.Link.is(St.After(Puts.at(b, two), v), two, G.At.mode(), Bool.pick(U32, b, G.Mode.none(), m)))))))

def put.is(+v: Mm.Buffers, +two: Nat, +i: W.In(v, 0, J.Link.word(two, G.At.mode()))) -> S.Link.is(St.After([St.Store{0, J.Link.word(two, G.At.mode()), G.Mode.none()}], v), two, G.At.mode(), G.Mode.none()):
  +j = J.Link.word(two, G.At.mode())
  Equal.trans(Maybe<&2, U32>, Me.Read(St.Do(v, 0, j, G.Mode.none()), 0, j), Bool.pick(Maybe<&2, U32>, St.Same(0, j, 0, j), Some{G.Mode.none()}, Me.Read(v, 0, j)), Some{G.Mode.none()}, St.get.do(v, 0, j, G.Mode.none(), 0, j, i),
    (%Equal.sym(Bool, U32.is_eq(j, j), True{}, Wo.same(j)) : {Bool.pick(Maybe<&2, U32>, _, Some{G.Mode.none()}, Me.Read(v, 0, j)) == Some{G.Mode.none()} : Maybe<&2, U32>}; {==}))

def said(b: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +r: Le.Room(vs), +self: {Le.Puts(Us(vs, v, two, xl, xh, yh, m, w, q, k), vs) == vs : List<&2, U32>}, +i: W.In(v, 0, J.Link.word(two, G.At.mode())), +l: S.Link.is(v, two, G.At.mode(), m)) -> Said(b, vs, v, two, xl, xh, yh, m, w, q, k):
  match b:
    case True{}:
      +us = {Con{Le.Known{G.Mode(), G.Mode.none()}, Us4(vs, v, two, xl, xh, yh, m, w, q, k)} : Le.Sets()}
      +xs = {Con{Le.Known{G.Mode(), G.Mode.none()}, Xs(xl, yh)} : Le.Sets()}
      +j = J.Link.word(two, G.At.mode())
      +cs = {[St.Store{0, j, G.Mode.none()}] : St.Stores()}
      ((xs, (Equal.cong(List<&2, U32>, List<&2, U32>, z => Le.Puts(xs, z), Le.Puts(Us(vs, v, two, xl, xh, yh, m, w, q, k), vs), vs, self), ({==}, {==}))), ((cs, ({==}, ((i, Unit{}), (Inl{({==}, Inl{{==}})}, Unit{})))),
        (Le.knows(us, vs, G.KF(), xl, r, {==}, {==}), (Le.knows(us, vs, G.Goes(), 1, r, {==}, {==}), (Le.knows(us, vs, G.Mode(), G.Mode.none(), r, {==}, {==}), put.is(v, two, i))))))
    case False{}:
      +us = {Us4(vs, v, two, xl, xh, yh, m, w, q, k) : Le.Sets()}
      +xs = {Xs(xl, yh) : Le.Sets()}
      ((xs, (Equal.cong(List<&2, U32>, List<&2, U32>, z => Le.Puts(xs, z), Le.Puts(Us(vs, v, two, xl, xh, yh, m, w, q, k), vs), vs, self), ({==}, {==}))), (T.writes.none(v, [J.Link.word(two, G.At.mode())], Nil{}),
        (Le.knows(us, vs, G.KF(), xl, r, {==}, {==}), (Le.knows(us, vs, G.Goes(), 1, r, {==}, {==}), (Le.knows(us, vs, G.Mode(), m, r, {==}, {==}), l)))))

def law.of(+b: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +q: U32, +k: U32, +e: {U32.is_eq(m, G.Mode.off()) == b : Bool}, s: Said(b, vs, v, two, xl, xh, yh, m, w, q, k), run: J.Runs(G.Before(), vs, v, Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), St.After(Puts.at(b, two), v))) ->
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => J.Runs(G.Before(), vs, v, ws, u) & J.Sets(vs, ws, Bottom.vars()) & J.Writes(v, u, [J.Link.word(two, G.At.mode())], Nil{}) &
    S.Vars.has(ws, G.KF(), xl) & S.Vars.has(ws, G.Goes(), 1) & S.Vars.has(ws, G.Mode(), Moved(m)) & S.Link.is(u, two, G.At.mode(), Moved(m))>>:
  match s:
    case Tuple{+a, Tuple{+c, Tuple{+d, Tuple{+g, Tuple{+h, +z}}}}}:
      (Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), (St.After(Puts.at(b, two), v), (run, (a, (c, (d, (g, ((%moved(b, m, e) : S.Vars.has(Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), G.Mode(), _); h), (%moved(b, m, e) : S.Link.is(St.After(Puts.at(b, two), v), two, G.At.mode(), _); z)))))))))

# LEMMA, for any word yh: also one that points to no frame
def bottom.any() -> Bottom.any.law():
  +vs => +v => +two => +xl => +xh => +yh => +m => +w => +q => +k => +long => +hc => +hx => +hxh => +hy => +hyh => +ho => +hm => +hr => +hj => +hw => +hl => +hk => +nl => +ev => +h1 => +fb => +f => +rd => +no => +far => +l =>
    +r = T.room(vs, long)
    +b = U32.is_eq(m, G.Mode.off())
    +us = {Us(vs, v, two, xl, xh, yh, m, w, q, k) : Le.Sets()}
    +self = Le.selfs(us, vs, (hc, (hx, (hxh, (hy, (hyh, (T.held(vs, Ma.PD(), r, {==}), (ho, (hm, (hr, (hj, (hw, (hl, (hk, Unit{}))))))))))))))
    +i = {T.in.read(v, 0, J.Link.word(two, G.At.mode()), m, l) : W.In(v, 0, J.Link.word(two, G.At.mode()))}
    +rs = T.room(Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), Equal.trans(Nat, List.length(&2, U32, Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs)), List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), T.puts.len(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), long))
    law.of(b, vs, v, two, xl, xh, yh, m, w, q, k, {==}, said(b, vs, v, two, xl, xh, yh, m, w, q, k, r, self, i, l), (%self : J.Runs(G.Before(), _, v, Le.Puts(Moves(b, Us4(vs, v, two, xl, xh, yh, m, w, q, k)), vs), St.After(Puts.at(b, two), v)); whole(b, vs, v, two, xl, xh, yh, m, w, q, k, r, rs, i, {==}, no, rd, fb, f, far, h1, nl, ev)))

# LEMMA
def bottom() -> Bottom.law():
  +vs => +v => +two => +xl => +xh => +yh => +m => +w => +q => +k => +long => +hc => +hx => +hxh => +hy => +hyh => +ho => +hm => +hr => +hj => +hw => +hl => +hk => +nl => +ev => +h1 => +f => +rd => +no => +far => +l =>
    bottom.any()(vs)(v)(two)(xl)(xh)(yh)(m)(w)(q)(k)(long)(hc)(hx)(hxh)(hy)(hyh)(ho)(hm)(hr)(hj)(hw)(hl)(hk)(nl)(ev)(h1)(True{})(f)(rd)(no)(far)(l)

# The first lane still has to look
# --------------------------------

# THE FIRST JUMP OF THE FIRST LANE IS THE LAST ONE OF THE TURN. It looks which forks are there first, as before each jump with a frame (J.Before.learns.law), and the jump comes again after the walk. There is no
# checkpoint, and the mode is another one than off. p: where the instruction is
def Bottom.learns.law() -> Type:
  @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+two: Nat -> @+xl: U32 -> @+xh: U32 -> @+yh: U32 -> @+m: U32 -> @+k: U32 -> @+p: U32 -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat} ->
  S.Vars.has(vs, Ma.Code(), J.Goto()) -> S.Vars.has(vs, Ma.XL(), xl) -> S.Vars.has(vs, Ma.XHi(), xh) -> S.Vars.has(vs, Ma.YL(), G.Bottom.bytes()) -> S.Vars.has(vs, Ma.YHi(), yh) -> S.Vars.has(vs, G.On(), 1) -> S.Vars.has(vs, G.Mode(), m) ->
  S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))) -> S.Vars.has(vs, G.Join(), 0) -> S.Vars.has(vs, G.Late.var(), 2) -> S.Vars.has(vs, Ma.Left(), k) -> S.Vars.has(vs, Ma.Pc(), p) ->
  {U32.is_eq(xh, 1920) == False{} : Bool} -> {J.Jump.is_frame(yh) == True{} : Bool} -> {U32.is_ne(k, 0) == True{} : Bool} -> {U32.is_eq(m, G.Mode.off()) == False{} : Bool} -> {Me.Read(v, 1, Bottom.word()) == Some{xl} : Maybe<&2, U32>} -> S.Link.is(v, two, G.At.ground(), 0) -> S.Link.is(v, two, G.At.mode(), m) ->
  Sigma<List<&2, U32>, ws => J.Runs(G.Before(), vs, v, ws, v) & J.Sets(vs, ws, J.Learn.vars()) & J.Learn.begins(ws, G.Bottom.bytes(), yh, p)>

def Walks(+xl: U32, +xh: U32, +yh: U32, +d: U32, +p: U32) -> Le.Sets():
  Bf.Zs(G.Bottom.bytes(), yh, p, J.Goto(), xl, xh, G.Bottom.bytes(), yh, d)

# with the variables as they are: self says that the known ones have their values
def learn.goes(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +k: U32, +p: U32, +r: Le.Room(vs), +self: {Le.Puts(Us(vs, v, two, xl, xh, yh, m, w, 2, k), vs) == vs : List<&2, U32>}, +old: {Le.Puts(Bf.Us0(vs, J.Goto(), xl, xh, G.Bottom.bytes(), yh, T.D(vs, Ma.PD()), 2, k), vs) == vs : List<&2, U32>},
  +hp: S.Vars.has(vs, Ma.Pc(), p), +f: {J.Jump.is_frame(yh) == True{} : Bool}, +hk: {U32.is_ne(k, 0) == True{} : Bool}) -> J.Runs(Bf.Goes(), Le.Puts(Us4(vs, v, two, xl, xh, yh, m, w, 2, k), vs), v, Le.Puts(Walks(xl, xh, yh, T.D(vs, Ma.PD()), p), vs), v):
  +d = T.D(vs, Ma.PD())
  +xs = {Xs(xl, yh) : Le.Sets()}
  +zs = {Walks(xl, xh, yh, d, p) : Le.Sets()}
  +u0 = {Bf.Us0(vs, J.Goto(), xl, xh, G.Bottom.bytes(), yh, d, 2, k) : Le.Sets()}
  %Equal.sym(List<&2, U32>, Le.Puts(Us(vs, v, two, xl, xh, yh, m, w, 2, k), vs), vs, self) : J.Runs(Bf.Goes(), Le.Puts(xs, _), v, Le.Puts(zs, vs), v)
  %old : J.Runs(Bf.Goes(), Le.Puts(xs, _), v, Le.Puts(zs, _), v)
  Bf.begins(vs, v, J.Goto(), xl, xh, G.Bottom.bytes(), yh, d, k, p, G.Bottom.bytes(), yh, r, {==}, {==}, hp, f, hk)

# from the end of the first questions on
def learn.rest(+vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +xl: U32, +xh: U32, +yh: U32, +m: U32, +w: U32, +k: U32, +p: U32, +r: Le.Room(vs), +self: {Le.Puts(Us(vs, v, two, xl, xh, yh, m, w, 2, k), vs) == vs : List<&2, U32>}, +old: {Le.Puts(Bf.Us0(vs, J.Goto(), xl, xh, G.Bottom.bytes(), yh, T.D(vs, Ma.PD()), 2, k), vs) == vs : List<&2, U32>},
  +i: W.In(v, 0, J.Link.word(two, G.At.mode())), +e: {U32.is_eq(m, G.Mode.off()) == False{} : Bool}, +no: S.Link.is(v, two, G.At.ground(), 0), +rd: {Me.Read(v, 1, Bottom.word()) == Some{xl} : Maybe<&2, U32>}, +hp: S.Vars.has(vs, Ma.Pc(), p), +f: {J.Jump.is_frame(yh) == True{} : Bool}, +hk: {U32.is_ne(k, 0) == True{} : Bool}) ->
  J.Runs(Bf.Rest(), Le.Puts(Us4(vs, v, two, xl, xh, yh, m, w, 2, k), vs), v, Le.Puts(Walks(xl, xh, yh, T.D(vs, Ma.PD()), p), vs), v):
  +us = {Us4(vs, v, two, xl, xh, yh, m, w, 2, k) : Le.Sets()}
  +zs = {Walks(xl, xh, yh, T.D(vs, Ma.PD()), p) : Le.Sets()}
  +ws = {Le.Puts(zs, vs) : List<&2, U32>}
  +fin = {Some{Me.St{ws, v}} : R.End()}
  Equal.trans(R.End(), Me.Code.run(Bf.Rest(), 0, 0, 0, Le.Puts(us, vs), v), Me.Code.run(G.Seq(Bf.Goes(), G.When(Bf.Lates(), G.Late())), 0, 0, 0, Le.Puts(us, vs), v), fin,
    Le.seq(Bf.Ends(), G.Seq(Bf.Goes(), G.When(Bf.Lates(), G.Late())), 0, Le.Puts(us, vs), v, Le.Puts(us, vs), v, ends(False{}, vs, v, two, xl, xh, yh, m, w, 2, k, r, i, e, no, rd)),
    Equal.trans(R.End(), Me.Code.run(G.Seq(Bf.Goes(), G.When(Bf.Lates(), G.Late())), 0, 0, 0, Le.Puts(us, vs), v), Me.Code.run(G.When(Bf.Lates(), G.Late()), 0, 0, 0, ws, v), fin,
      Le.seq(Bf.Goes(), G.When(Bf.Lates(), G.Late()), 0, Le.Puts(us, vs), v, ws, v, learn.goes(vs, v, two, xl, xh, yh, m, w, k, p, r, self, old, hp, f, hk)),
      Bf.late(ws, v, Le.room.puts(zs, vs, r), 0, Le.knows(zs, vs, G.Late.var(), 0, r, {==}, {==}), {==})))

# LEMMA
def bottom.learns() -> Bottom.learns.law():
  +vs => +v => +two => +xl => +xh => +yh => +m => +k => +p => +long => +hc => +hx => +hxh => +hy => +hyh => +ho => +hm => +hr => +hj => +hl => +hk => +hp => +h1 => +f => +nk => +e => +rd => +no => +l =>
    +r = T.room(vs, long)
    +w = T.D(vs, G.Watch())
    +d = T.D(vs, Ma.PD())
    +hd = {T.held(vs, Ma.PD(), r, {==}) : S.Vars.has(vs, Ma.PD(), d)}
    +self = Le.selfs(Us(vs, v, two, xl, xh, yh, m, w, 2, k), vs, (hc, (hx, (hxh, (hy, (hyh, (hd, (ho, (hm, (hr, (hj, (T.held(vs, G.Watch(), r, {==}), (hl, (hk, Unit{}))))))))))))))
    +old = Le.selfs(Bf.Us0(vs, J.Goto(), xl, xh, G.Bottom.bytes(), yh, d, 2, k), vs, (hc, (hx, (hxh, (hy, (hyh, (hd, (T.held(vs, G.On(), r, {==}), (hl, (hk, Unit{}))))))))))
    +i = {T.in.read(v, 0, J.Link.word(two, G.At.mode()), m, l) : W.In(v, 0, J.Link.word(two, G.At.mode()))}
    +Z = {Walks(xl, xh, yh, d, p) : Le.Sets()}
    +h = G.Bottom.bytes()
    (Le.Puts(Z, vs), ((%self : J.Runs(G.Before(), _, v, Le.Puts(Z, vs), v); first(vs, v, two, xl, xh, yh, m, w, 2, k, Some{Me.St{Le.Puts(Z, vs), v}}, r, second(vs, v, two, xl, xh, yh, m, w, 2, k, Some{Me.St{Le.Puts(Z, vs), v}}, r, h1, learn.rest(vs, v, two, xl, xh, yh, m, w, k, p, r, self, old, i, e, no, rd, hp, f, nk)))),
      ((Z, ({==}, ({==}, {==}))), (Le.knows(Z, vs, G.KL(), h, r, {==}, {==}), (Le.knows(Z, vs, G.KH(), yh, r, {==}, {==}), (Le.knows(Z, vs, G.CL(), h, r, {==}, {==}), (Le.knows(Z, vs, G.CH(), yh, r, {==}, {==}), (Le.knows(Z, vs, G.KF(), 0, r, {==}, {==}), (Le.knows(Z, vs, G.J(), 0, r, {==}, {==}), (Le.knows(Z, vs, G.Ent(), 0, r, {==}, {==}),
        (Le.knows(Z, vs, G.Late.var(), 0, r, {==}, {==}), (Le.knows(Z, vs, G.Stage(), 12, r, {==}, {==}), (Le.knows(Z, vs, Ma.Next(), p, r, {==}, {==}), (Le.knows(Z, vs, Ma.Many.var(), 0, r, {==}, {==}), Le.knows(Z, vs, G.Taken(), 1, r, {==}, {==})))))))))))))))
