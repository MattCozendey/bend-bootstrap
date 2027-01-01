import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/value.bend as Vl
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/code.bend as C
import ../group.bend as G
import ./together.bend as T
import ./together_goal.bend as Tg
import ./together_marks.bend as Mk
import ./together_step.bend as St
import ./together_order.bend as Or
import ./together_whole.bend as Wt
import ./together_law.bend as Lw
import ./together_start.bend as Sa
import ./host/settle.bend as Se
import ./dispatch.bend as Di
import ./wait_ok.bend as Go
import ./wait_ids.bend as Gi
import ./wait_tree.bend as Gt
import ./wait_lanes.bend as Gl

# The lanes that the model starts for the first module of a program with forks
# ===========================================================================
#
# As ./group_starts.bend.
#
# w: how many lanes the dispatch has. z: how many words control has. k: the most turns of the loop. left: how many steps a lane may take after the first ones

def Long(bs: Mm.Buffers, z: U32) -> Data:
  {Ln.Pointer.length(Sa.Control(), bs) == Some{z} : Maybe<&2, U32>}

def Lane(+words: Nat, +w: U32, +left: Nat, +l: Nat) -> Ln.Lane:
  Gl.Lane(words, Gr.U(l), 0, 0, w, left)

# as many steps as such a lane may take
def Turns(left: Nat) -> Nat:
  Nat.add(Go.Slots(), Nat.add(Gi.Vars(), 5n+left))

def long.settle(+bs: Mm.Buffers, +us: Mm.Buffers, +z: U32, +e: Long(bs, z), +q: {Mk.Sizes(bs) == Mk.Sizes(us) : Tr.Tree<U32>}) -> Long(Mm.Buffers.settle(us), z):
  Equal.trans(Maybe<&2, U32>, Ln.Pointer.length(Sa.Control(), Mm.Buffers.settle(us)), Ln.Pointer.length(Sa.Control(), bs), Some{z},
    St.long.same(Sa.Control(), bs, Mm.Buffers.settle(us), Equal.trans(Tr.Tree<U32>, Mk.Sizes(bs), Mk.Sizes(us), Mk.Sizes(Mm.Buffers.settle(us)), q, Equal.sym(Tr.Tree<U32>, Mk.Sizes(Mm.Buffers.settle(us)), Mk.Sizes(us), Lw.sizes(us)))), e)

def end.same(y: Me.St) -> {C.St.bs(y) == T.St.buffers(y) : Mm.Buffers}:
  match y:
    case Me.St{_, _}:
      {==}

# LEMMA: such a lane, alone with any buffers of the same sizes
def alone(+words: Nat, +w: U32, +left: Nat, +l: Nat, +z: U32, +k: Nat, +bs: Mm.Buffers, +le: L.Le(Gl.Cost(k), left), +e: Long(bs, z)) ->
  Tg.Alone(G.Wait.shader(), Gl.Begin(w, z), k, Gl.Code(words), Gl.Bound(k), Gr.U(l), Lane(words, w, left, l), bs):
  u => q => _ => x => h => Wt.plain(Gl.Bound(k), Gl.Code(words), Lw.Who(Gr.U(l)), T.Touched(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(u)), T.St.buffers(x), Lane(words, w, left, l), Mm.Buffers.settle(u),
    Gl.lane(words, Gr.U(l), 0, 0, w, z, k, left, u, T.St.buffers(x), x, le, long.settle(bs, u, z, e, K.p2.fst({Mk.Sizes(bs) == Mk.Sizes(u) : Tr.Tree<U32>}, Mk.All(T.Touched(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(l), bs), Gr.U(l), bs, u), q)), h, end.same(x)))

def gives(r: Maybe<&2, Me.St>, +m: Mm.Buffers, some: {Maybe.is_some(&2, Me.St, r) == True{} : Bool}) -> Sigma<&2, &2, Me.St, y => K.P2({r == Some{y} : Maybe<&2, Me.St>}, {C.St.bs(y) == Lw.Alone.gives(r, m) : Mm.Buffers})>:
  match r:
    case None{}:
      K.ff(Sigma<&2, &2, Me.St, y => K.P2({None{} == Some{y} : Maybe<&2, Me.St>}, {C.St.bs(y) == Lw.Alone.gives(None{}, m) : Mm.Buffers})>, some)
    case Some{Me.St{+vs, +bs}}:
      (Me.St{vs, bs}, ({==}, {==}))

def stands.of(+words: Nat, +w: U32, +left: Nat, +l: Nat, +z: U32, +k: Nat, +bs: Mm.Buffers, +le: L.Le(Gl.Cost(k), left), +e: Long(Mm.Buffers.settle(bs), z), +some: {Maybe.is_some(&2, Me.St, T.Run(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(bs))) == True{} : Bool},
  y: Sigma<&2, &2, Me.St, y => K.P2({T.Run(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(bs)) == Some{y} : Maybe<&2, Me.St>},
    {C.St.bs(y) == Lw.Alone.gives(T.Run(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(bs)), Mm.Buffers.settle(bs)) : Mm.Buffers})>) ->
  Lw.Stands(G.Wait.shader(), Gl.Begin(w, z), k, Gl.Code(words), Gl.Bound(k), Gr.U(l), Lane(words, w, left, l), Mm.Buffers.settle(bs)):
  match y:
    case Tuple{+x, Tuple{+h, +g}}:
      (some, Gl.lane(words, Gr.U(l), 0, 0, w, z, k, left, bs, Lw.Alone.gives(T.Run(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(bs)), Mm.Buffers.settle(bs)), x, le, e, h, g))

# LEMMA: such a lane that means something on the buffers of the dispatch
def stands(+words: Nat, +w: U32, +left: Nat, +l: Nat, +z: U32, +k: Nat, +bs: Mm.Buffers, +le: L.Le(Gl.Cost(k), left), +e: Long(Mm.Buffers.settle(bs), z),
  +some: {Maybe.is_some(&2, Me.St, T.Run(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(bs))) == True{} : Bool}) ->
  Lw.Stands(G.Wait.shader(), Gl.Begin(w, z), k, Gl.Code(words), Gl.Bound(k), Gr.U(l), Lane(words, w, left, l), Mm.Buffers.settle(bs)):
  stands.of(words, w, left, l, z, k, bs, le, e, some, gives(T.Run(G.Wait.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(bs)), Mm.Buffers.settle(bs), some))

# The model starts them
# ---------------------

# the lanes from l on, c of them
def Lanes(c: Nat, +words: Nat, +w: U32, +left: Nat, +l: Nat) -> Od.Lanes():
  match c:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Lane(words, w, left, l), Lanes(p, words, w, left, 1n+l)}

def Groups(w: U32) -> Sx.Three:
  Sx.Three{w, 1, 1}

# a lane whose two inputs are a and b
def With(+words: Nat, +n: U32, +turns: Nat, a: Sx.Val, b: Sx.Val) -> Maybe<&2, Ln.Lane>:
  Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(Gl.Code(words), 13), g => Maybe.map(&2, Ln.Lane, Ln.Lane, x => Ln.Lane.root(x), Ln.Lane.call(g, Nil{}, Ds.Lane.new(n, Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, Go.Wide(), a), 12, b), turns), 0)))

def with(+words: Nat, +n: U32, +w: U32, +left: Nat) -> {With(words, n, Turns(left), Sx.Val.parts{[Sp.Lit(w), Sp.Lit(1), Sp.Lit(1)]}, Sx.Val.parts{[Sp.Lit(n), Sp.Lit(0), Sp.Lit(0)]}) == Some{Gl.Lane(words, n, 0, 0, w, left)} : Maybe<&2, Ln.Lane>}:
  {==}

def lit(x: U32) -> {Vl.U32.val(x) == Sp.Lit(x) : Sx.Val}:
  match x:
    case U32{w}:
      {==}

def start(+words: Nat, +n: Nat, +w: U32, +left: Nat, +h: L.Le(1n+n, U32.to_nat(w))) ->
  {Ds.Lane.start(Gt.Module(words), Gl.Code(words), U32.from_nat(n), Ds.Which.of(U32.from_nat(n), Groups(w), Sx.Three{1, 1, 1}), Turns(left)) == Some{Gl.Lane(words, U32.from_nat(n), 0, 0, w, left)} : Maybe<&2, Ln.Lane>}:
  +u = U32.from_nat(n)
  +a = Ds.Three.val(Groups(w))
  +b = Ds.Three.val(Di.Seen(U32.div(u, 1), U32.mod(u, 1), w))
  +a2 : Sx.Val = Sx.Val.parts{[Sp.Lit(w), Sp.Lit(1), Sp.Lit(1)]}
  +b2 : Sx.Val = Sx.Val.parts{[Sp.Lit(u), Sp.Lit(0), Sp.Lit(0)]}
  +c2 : Sx.Val = Sx.Val.parts{[Vl.U32.val(u), Vl.U32.val(0), Vl.U32.val(0)]}
  +eb = Equal.trans(Sx.Val, b, c2, b2, Equal.cong(Sx.Three, Sx.Val, x => Ds.Three.val(x), Di.Seen(U32.div(u, 1), U32.mod(u, 1), w), Sx.Three{u, 0, 0}, Di.seen(n, w, h)), Equal.cong(Sx.Val, Sx.Val, x => Sx.Val.parts{[x, Sp.Lit(0), Sp.Lit(0)]}, Vl.U32.val(u), Sp.Lit(u), lit(u)))
  +ea : {a == a2 : Sx.Val} = Equal.cong(Sx.Val, Sx.Val, x => Sx.Val.parts{[x, Sp.Lit(1), Sp.Lit(1)]}, Vl.U32.val(w), Sp.Lit(w), lit(w))
  Equal.trans(Maybe<&2, Ln.Lane>, Ds.Lane.start(Gt.Module(words), Gl.Code(words), u, Ds.Which.of(u, Groups(w), Sx.Three{1, 1, 1}), Turns(left)), With(words, u, Turns(left), a, b), Some{Gl.Lane(words, u, 0, 0, w, left)}, {==},
    (%Equal.sym(Sx.Val, a, a2, ea) : {With(words, u, Turns(left), _, b) == Some{Gl.Lane(words, u, 0, 0, w, left)} : Maybe<&2, Ln.Lane>};
     %Equal.sym(Sx.Val, b, b2, eb) : {With(words, u, Turns(left), a2, _) == Some{Gl.Lane(words, u, 0, 0, w, left)} : Maybe<&2, Ln.Lane>};
     with(words, u, w, left)))

def le.first(+l: Nat, +p: Nat, +w: Nat, h: L.Le(Nat.add(l, 1n+p), w)) -> L.Le(1n+l, w):
  K.le.trans(1n+l, Nat.add(l, 1n+p), w, (%Equal.sym(Nat, Nat.add(l, 1n+p), 1n+Nat.add(l, p), K.add.succ(l, p)) : L.Le(1n+l, _); K.le.add(l, p)), h)

def le.rest(+l: Nat, +p: Nat, +w: Nat, h: L.Le(Nat.add(l, 1n+p), w)) -> L.Le(Nat.add(1n+l, p), w):
  %K.add.succ(l, p) : L.Le(_, w)
  h

# LEMMA: from the lane l on, the model starts the lanes above
def started(c: Nat, +words: Nat, +w: U32, +left: Nat, +l: Nat, +h: L.Le(Nat.add(l, c), U32.to_nat(w))) ->
  {Ds.Lanes.new(c, U32.from_nat(l), Gt.Module(words), Gl.Code(words), Groups(w), Turns(left)) == Some{Lanes(c, words, w, left, l)} : Maybe<&2, Od.Lanes()>}:
  match c:
    case 0n:
      {==}
    case 1n++p:
      +u = U32.from_nat(l)
      +e1 : {Ds.Lane.start(Gt.Module(words), Gl.Code(words), u, Ds.Which.of(u, Groups(w), Sx.Three{1, 1, 1}), Turns(left)) == Some{Lane(words, w, left, l)} : Maybe<&2, Ln.Lane>} =
        Equal.trans(Maybe<&2, Ln.Lane>, Ds.Lane.start(Gt.Module(words), Gl.Code(words), u, Ds.Which.of(u, Groups(w), Sx.Three{1, 1, 1}), Turns(left)), Some{Gl.Lane(words, u, 0, 0, w, left)}, Some{Lane(words, w, left, l)},
          start(words, l, w, left, le.first(l, p, U32.to_nat(w), h)), Equal.cong(U32, Maybe<&2, Ln.Lane>, x => Some{Gl.Lane(words, x, 0, 0, w, left)}, u, Gr.U(l), N.u32.from(l)))
      %Equal.sym(Maybe<&2, Ln.Lane>, Ds.Lane.start(Gt.Module(words), Gl.Code(words), u, Ds.Which.of(u, Groups(w), Sx.Three{1, 1, 1}), Turns(left)), Some{Lane(words, w, left, l)}, e1) :
        {Maybe.bind(&2, Ln.Lane, Od.Lanes(), _, x => Maybe.map(&2, Od.Lanes(), Od.Lanes(), ls => Con{x, ls}, Ds.Lanes.new(p, U32.inc(u), Gt.Module(words), Gl.Code(words), Groups(w), Turns(left)))) == Some{Lanes(1n+p, words, w, left, l)} : Maybe<&2, Od.Lanes()>}
      %Equal.sym(Maybe<&2, Od.Lanes()>, Ds.Lanes.new(p, U32.inc(u), Gt.Module(words), Gl.Code(words), Groups(w), Turns(left)), Some{Lanes(p, words, w, left, 1n+l)}, started(p, words, w, left, 1n+l, le.rest(l, p, U32.to_nat(w), h))) :
        {Maybe.map(&2, Od.Lanes(), Od.Lanes(), ls => Con{Lane(words, w, left, l), ls}, _) == Some{Lanes(1n+p, words, w, left, l)} : Maybe<&2, Od.Lanes()>}
      {==}
