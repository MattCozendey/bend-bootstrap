import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/alone.bend as Al
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ../group.bend as G
import ./checks.bend as Ck
import ./together.bend as T
import ./host/settle.bend as Se
import ./together_goal.bend as Tg
import ./together_marks.bend as Mk
import ./together_step.bend as St
import ./together_order.bend as Or
import ./together_whole.bend as Wt
import ./together_law.bend as Lw
import ./together_start.bend as Sa
import ./group_ok.bend as Go
import ./group_ids.bend as Gi
import ./group_tree.bend as Gt
import ./dispatch_tree.bend as Dt

# The lanes of the lane machine
# =============================
#
# What a lane of the module of the lane machine needs so that dispatch of ./together_start.bend says what it does. n: its number. p and q: the other two
# parts of its number. w: how many lanes the dispatch has. z: how many words control has. words: how many the module has.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def First() -> U32:
  1073741824

def Code(words: Nat) -> Ln.Code:
  Ds.Code.of(Gt.Module(words))

# what is in the variables outside of main
def Input(n: U32, p: U32, q: U32, w: U32) -> F.Vals():
  Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, Go.Wide(), Sx.Val.parts{[Sp.Lit(w), Sp.Lit(1), Sp.Lit(1)]}), 12, Sx.Val.parts{[Sp.Lit(n), Sp.Lit(p), Sp.Lit(q)]})

def Fix(+words: Nat, +n: U32, +p: U32, +q: U32, +t: Mm.Buffers) -> F.Fix:
  F.Fix{Code(words), n, 0n, Mm.Clock.new(), Go.Ids(), Go.Label(), S.Made.ss(Go.Slots(), First()), S.Made.nx(Go.Slots(), First()), n, [Sp.Lit(p), Sp.Lit(q)], t}

# the ids of the variables, and what is in them
def Ids.made() -> F.Vals():
  Sa.Made(Gi.Vars(), Gi.Base(), First())

def Vals(z: U32, w: U32) -> F.Vals():
  Sa.Vals(Go.Label(), z, w, [Sp.Lit(1), Sp.Lit(1)], Ids.made())

def Slots(n: U32, p: U32, q: U32, w: U32) -> F.Vals():
  Sa.Clear(Gi.Vars(), First(), Input(n, p, q, w))

# the variables with the size of control and with the number of lanes
def Long() -> U32:
  U32.add(First(), U32.inc(Gi.Count()))

def Many() -> U32:
  U32.add(First(), Gi.Count())

def ok(+words: Nat, +n: U32, +p: U32, +q: U32, +t: Mm.Buffers) -> Yes(S.Shader.ok(Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Fix(words, n, p, q, t), Go.Last())):
  Go.ok(Fix(words, n, p, q, t), {==})

def begin(b: Sx.Block) -> List<&2, Sx.Ins>:
  match b:
    case Sx.Block{_, _, code, _, _}:
      code

def merge(b: Sx.Block) -> Sx.Merge:
  match b:
    case Sx.Block{_, _, _, m, _}:
      m

def ending(b: Sx.Block) -> Sx.Term:
  match b:
    case Sx.Block{_, _, _, _, x}:
      x

def Entry() -> Sx.Block:
  Dt.First(Go.Slots(), Gi.Vars(), Gi.Count(), Go.Ids(), Go.Wide(), Go.Label(), S.Shader.first(Go.A(), Go.Ids(), Go.Last()))

def placed(+words: Nat, +n: U32, +p: U32, +q: U32, +t: Mm.Buffers) -> C.Placed(Go.Rest(), Fix(words, n, p, q, t)):
  Go.placed(Fix(words, n, p, q, t), Nil{}, begin(Entry()), merge(Entry()), ending(Entry()), {==})

def next(+words: Nat, +n: U32, +p: U32, +q: U32, +t: Mm.Buffers) -> {S.Made.nx(Go.Slots(), First()) == F.Fix.nx(Fix(words, n, p, q, t)) : U32}:
  {==}

def ready(+words: Nat, +n: U32, +p: U32, +q: U32, +w: U32, +t: Mm.Buffers) -> S.Ready(S.Made.ss(Gi.Vars(), First()), Gi.Base(), Fix(words, n, p, q, t), Ids.made(), Sa.Blank(Gi.Vars(), First(), Input(n, p, q, w))):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def consts(+words: Nat, +n: U32, +p: U32, +q: U32, +t: Mm.Buffers, +z: U32, +w: U32) -> F.Consts(Go.Constants(), 18, Fix(words, n, p, q, t), Vals(z, w)):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def vars(+words: Nat, +n: U32, +p: U32, +q: U32, +t: Mm.Buffers, +z: U32, +w: U32) -> F.Vars(S.Made.ss(Go.Slots(), First()), 0, Fix(words, n, p, q, t), Vals(z, w)):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def bufs(+words: Nat, +n: U32, +p: U32, +q: U32, +t: Mm.Buffers, +z: U32, +w: U32) -> K.P2(F.Bufs(4n, 0, Fix(words, n, p, q, t), Vals(z, w)), F.Input(Fix(words, n, p, q, t), Vals(z, w))):
  ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))), ({==}, {==}))

def seen(+words: Nat, +n: U32, +p: U32, +q: U32, +t: Mm.Buffers, +z: U32, +w: U32) -> X.Seen(Fix(words, n, p, q, t), T.Vars(G.Group.shader(), w, z), Sa.Slots(Long(), Many(), z, w, Slots(n, p, q, w))):
  (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), {==})

# A lane of the dispatch
# ----------------------

# before its first step. left: how many steps it may take after the first ones
def Lane(+words: Nat, +n: U32, +p: U32, +q: U32, +w: U32, left: Nat) -> Ln.Lane:
  Sa.Start(Fix(words, n, p, q, Mm.Buffers{Tr.Tree.none{}}), Gi.Vars(), Gi.Count(), Go.A(), Go.Label(), Gi.Base(), 18, Go.Wide(), First(), Input(n, p, q, w), left)

# how many steps it takes at most, when its loop has k turns
def Cost(k: Nat) -> Nat:
  S.Shader.cost(Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), k)

def Bound(k: Nat) -> Nat:
  Nat.add(Go.Slots(), Nat.add(Gi.Vars(), 5n+Cost(k)))

def Begin(w: U32, z: U32) -> List<&2, U32>:
  T.Vars(G.Group.shader(), w, z)

# LEMMA: when the shader means something on this lane, it ends within Bound(k) steps, leaves what the shader says, and no step touches more than the shader says
def lane(+words: Nat, +n: U32, +p: U32, +q: U32, +w: U32, +z: U32, +k: Nat, +left: Nat, +u: Mm.Buffers, +t: Mm.Buffers, +y: Me.St, +le: L.Le(Cost(k), left), +e: {Ln.Pointer.length(Sa.Control(), Mm.Buffers.settle(u)) == Some{z} : Maybe<&2, U32>},
  +h: {T.Run(G.Group.shader(), Begin(w, z), k, n, Mm.Buffers.settle(u)) == Some{y} : Maybe<&2, Me.St>}, +end: {C.St.bs(y) == t : Mm.Buffers}) ->
  Or.Goes(Bound(k), Code(words), Lw.Who(n), T.Touched(G.Group.shader(), Begin(w, z), k, n, Mm.Buffers.settle(u)), t, Lane(words, n, p, q, w, left), Mm.Buffers.settle(u)):
  +ts = T.Touched(G.Group.shader(), Begin(w, z), k, n, Mm.Buffers.settle(u))
  Sa.dispatch(ts, Gi.Count(), Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Begin(w, z), Gi.Vars(), Fix(words, n, p, q, t), Go.Label(), Gi.Base(), 18, Go.Wide(), Go.Wide(), First(), Input(n, p, q, w),
    Long(), Many(), z, w, [Sp.Lit(1), Sp.Lit(1)], Ln.Ty.blank(Tt.Ty.to_var()), Ln.Ty.blank(Tt.Ty.to_var()), k, Mm.Buffers.settle(u), y, left, Mm.Buffers.settle(u),
    ok(words, n, p, q, t), placed(words, n, p, q, t), next(words, n, p, q, t), ready(words, n, p, q, w, t), {==}, {==}, e, {==}, {==}, {==}, {==}, {==}, {==},
    ((consts(words, n, p, q, t, z, w), vars(words, n, p, q, t, z, w)), bufs(words, n, p, q, t, z, w)), seen(words, n, p, q, t, z, w), h, end, (Al.settled(u, n), Se.twice(u)), le, Lw.subs.all(ts))
