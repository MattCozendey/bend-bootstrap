import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/lin.bend as Li
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/proofs/alone.bend as Al
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/code.bend as C
import ../group.bend as G
import ../impl.bend as Ma
import ./together.bend as T
import ./together_goal.bend as Tg
import ./together_marks.bend as Mk
import ./together_order.bend as Or
import ./together_jump.bend as Jt
import ./together_whole.bend as Wt
import ./together_law.bend as Lw
import ./together_start.bend as Sa
import ./host/settle.bend as Se
import ./group_ok.bend as Go
import ./group_ids.bend as Gi
import ./group_lanes.bend as Gl
import ./group_starts.bend as Gs
import ./passes_step.bend as S
import ./passes_count.bend as Pc
import ./took.bend as Tk
import ./took_shader.bend as Ts
import ./together_same.bend as Sx2
import ./took_same.bend as Sm
import ./took_need.bend as Nd
import ./took_lane.bend as Tl

# The lanes of the model, with the count of the steps that they take
# ==================================================================
#
# ./group_starts.bend counts the dearer arm of each test, so a lane with few turns had not enough steps there. most: what the lane takes at most (./took_lane.bend).

def Took(+k: Nat, +n: U32, +w: U32, +z: U32, +m: Mm.Buffers) -> Nat:
  Tk.Shader.took(Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), k, n, Gl.Begin(w, z), m)

# with the first steps of a dispatch
def Bound(+most: Nat) -> Nat:
  Nat.add(Go.Slots(), Nat.add(Gi.Vars(), 5n+most))

# LEMMA: as lane of ./group_lanes.bend
def lane(+words: Nat, +n: U32, +w: U32, +z: U32, +k: Nat, +left: Nat, +most: Nat, +u: Mm.Buffers, +t: Mm.Buffers, +y: Me.St, +few: L.Le(Took(k, n, w, z, Mm.Buffers.settle(u)), most), +le: L.Le(most, left), +e: {Ln.Pointer.length(Sa.Control(), Mm.Buffers.settle(u)) == Some{z} : Maybe<&2, U32>},
  +h: {T.Run(G.Group.shader(), Gl.Begin(w, z), k, n, Mm.Buffers.settle(u)) == Some{y} : Maybe<&2, Me.St>}, +end: {C.St.bs(y) == t : Mm.Buffers}) ->
  Or.Goes(Bound(most), Gl.Code(words), Lw.Who(n), T.Touched(G.Group.shader(), Gl.Begin(w, z), k, n, Mm.Buffers.settle(u)), t, Gl.Lane(words, n, 0, 0, w, left), Mm.Buffers.settle(u)):
  +ts = T.Touched(G.Group.shader(), Gl.Begin(w, z), k, n, Mm.Buffers.settle(u))
  +r = Took(k, n, w, z, Mm.Buffers.settle(u))
  Jt.goes.le(ts, Bound(r), Bound(most), Gl.Code(words), Lw.Who(n), t, Gl.Lane(words, n, 0, 0, w, left), Mm.Buffers.settle(u),
    K.le.mono(Go.Slots(), Nat.add(Gi.Vars(), 5n+r), Nat.add(Gi.Vars(), 5n+most), K.le.mono(Gi.Vars(), 5n+r, 5n+most, few)),
    Ts.dispatch(ts, Gi.Count(), Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), Gl.Begin(w, z), Gi.Vars(), Gl.Fix(words, n, 0, 0, t), Go.Label(), Gi.Base(), 18, Go.Wide(), Go.Wide(), Gl.First(), Gl.Input(n, 0, 0, w),
      Gl.Long(), Gl.Many(), z, w, [Sp.Lit(1), Sp.Lit(1)], Ln.Ty.blank(Tt.Ty.to_var()), Ln.Ty.blank(Tt.Ty.to_var()), k, Mm.Buffers.settle(u), y, left, Mm.Buffers.settle(u),
      Gl.ok(words, n, 0, 0, t), Gl.placed(words, n, 0, 0, t), Gl.next(words, n, 0, 0, t), Gl.ready(words, n, 0, 0, w, t), {==}, {==}, e, {==}, {==}, {==}, {==}, {==}, {==},
      ((Gl.consts(words, n, 0, 0, t, z, w), Gl.vars(words, n, 0, 0, t, z, w)), Gl.bufs(words, n, 0, 0, t, z, w)), Gl.seen(words, n, 0, 0, t, z, w), h, end, (Al.settled(u, n), Se.twice(u)), K.le.trans(r, most, left, few, le), Lw.subs.all(ts)))

# The two facts of a lane
# -----------------------

def with.end(+words: Nat, +n: U32, +w: U32, +z: U32, +k: Nat, +left: Nat, +most: Nat, +u: Mm.Buffers, +y: Me.St, +few: L.Le(Took(k, n, w, z, Mm.Buffers.settle(u)), most), +le: L.Le(most, left), +e: Gs.Long(Mm.Buffers.settle(u), z), +h: {T.Run(G.Group.shader(), Gl.Begin(w, z), k, n, Mm.Buffers.settle(u)) == Some{y} : Maybe<&2, Me.St>}) ->
  L.Goes(Bound(most), Gl.Code(words), T.St.buffers(y), Gl.Lane(words, n, 0, 0, w, left), Mm.Buffers.settle(u)):
  Wt.plain(Bound(most), Gl.Code(words), Lw.Who(n), T.Touched(G.Group.shader(), Gl.Begin(w, z), k, n, Mm.Buffers.settle(u)), T.St.buffers(y), Gl.Lane(words, n, 0, 0, w, left), Mm.Buffers.settle(u),
    lane(words, n, w, z, k, left, most, u, T.St.buffers(y), y, few, le, e, h, Gs.end.same(y)))

# the numbers of the dispatch: its turns, and the registers of the code
def Given(+m: Mm.Buffers, +turns: U32, +two: Nat) -> Data:
  K.P2(K.P2({Me.Read(m, 0, 2) == Some{turns} : Maybe<&2, U32>}, {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}), K.P2(Li.Le(two, 256n), Pc.Fits(Nat.add(8n, S.Two(two)))))

def Steps(+g: Nd.Weights, +turns: U32) -> Nat:
  Tl.Steps(g, U32.to_nat(turns))

def few(+g: Nd.Weights, +en: Nd.Enough(g), +n: U32, +w: U32, +z: U32, +turns: U32, +two: Nat, +k: Nat, +m: Mm.Buffers, +y: Me.St, v: Given(m, turns, two), +h: {T.Run(G.Group.shader(), Gl.Begin(w, z), k, n, m) == Some{y} : Maybe<&2, Me.St>}) -> L.Le(Took(k, n, w, z, m), Steps(g, turns)):
  match v:
    case Tuple{Tuple{+r2, +r3}, Tuple{+sm, +f}}:
      Tl.shader(g, en, n, w, z, turns, two, k, m, y, sm, f, r2, r3, h)

def stands.of(+g: Nd.Weights, +en: Nd.Enough(g), +words: Nat, +w: U32, +left: Nat, +l: Nat, +z: U32, +turns: U32, +two: Nat, +k: Nat, +bs: Mm.Buffers, +v: Given(Mm.Buffers.settle(bs), turns, two), +le: L.Le(Steps(g, turns), left), +e: Gs.Long(Mm.Buffers.settle(bs), z),
  y: Sigma<&2, &2, Me.St, y => K.P2({T.Run(G.Group.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(bs)) == Some{y} : Maybe<&2, Me.St>},
    {C.St.bs(y) == Lw.Alone.gives(T.Run(G.Group.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(bs)), Mm.Buffers.settle(bs)) : Mm.Buffers})>) ->
  Or.Goes(Bound(Steps(g, turns)), Gl.Code(words), Lw.Who(Gr.U(l)), T.Touched(G.Group.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(bs)), Lw.Alone.gives(T.Run(G.Group.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(bs)), Mm.Buffers.settle(bs)), Gs.Lane(words, w, left, l), Mm.Buffers.settle(bs)):
  match y:
    case Tuple{+x, Tuple{+h, +a}}:
      lane(words, Gr.U(l), w, z, k, left, Steps(g, turns), bs, Lw.Alone.gives(T.Run(G.Group.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(bs)), Mm.Buffers.settle(bs)), x, few(g, en, Gr.U(l), w, z, turns, two, k, Mm.Buffers.settle(bs), x, v, h), le, e, h, a)

# LEMMA: such a lane that means something on the buffers of the dispatch
def stands(+g: Nd.Weights, +en: Nd.Enough(g), +words: Nat, +w: U32, +left: Nat, +l: Nat, +z: U32, +turns: U32, +two: Nat, +k: Nat, +bs: Mm.Buffers, +v: Given(Mm.Buffers.settle(bs), turns, two), +le: L.Le(Steps(g, turns), left), +e: Gs.Long(Mm.Buffers.settle(bs), z),
  +some: {Maybe.is_some(&2, Me.St, T.Run(G.Group.shader(), Gl.Begin(w, z), k, Gr.U(l), Mm.Buffers.settle(bs))) == True{} : Bool}) ->
  Lw.Stands(G.Group.shader(), Gl.Begin(w, z), k, Gl.Code(words), Bound(Steps(g, turns)), Gr.U(l), Gs.Lane(words, w, left, l), Mm.Buffers.settle(bs)):
  +m = Mm.Buffers.settle(bs)
  +r = T.Run(G.Group.shader(), Gl.Begin(w, z), k, Gr.U(l), m)
  (some, stands.of(g, en, words, w, left, l, z, turns, two, k, bs, v, le, e, Gs.gives(r, m, some)))

def agree(ts: T.Touches(), +a: U32, +m: Mm.Buffers, +u: Mm.Buffers, h: Mk.All(ts, a, m, u)) -> Sx2.Agree(ts, m, Mm.Buffers.settle(u)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+w, +b, +i}, +rest} Tuple{(x, _), r}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(m, b, i), Me.Read(u, b, i), Me.Read(Mm.Buffers.settle(u), b, i), x, Equal.sym(Maybe<&2, U32>, Me.Read(Mm.Buffers.settle(u), b, i), Me.Read(u, b, i), Lw.read(u, b, i))), agree(rest, a, m, u, r))

# so on such buffers it takes as many steps
def few.other(+g: Nd.Weights, +en: Nd.Enough(g), +n: U32, +w: U32, +z: U32, +turns: U32, +two: Nat, +k: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +v: Given(m, turns, two), q: Mk.View(T.Touched(G.Group.shader(), Gl.Begin(w, z), k, n, m), n, m, u),
  y: Sigma<&2, &2, Me.St, y => K.P2({T.Run(G.Group.shader(), Gl.Begin(w, z), k, n, m) == Some{y} : Maybe<&2, Me.St>}, {C.St.bs(y) == Lw.Alone.gives(T.Run(G.Group.shader(), Gl.Begin(w, z), k, n, m), m) : Mm.Buffers})>) -> L.Le(Took(k, n, w, z, Mm.Buffers.settle(u)), Steps(g, turns)):
  match q y:
    case Tuple{_, all} Tuple{+x, Tuple{+h, _}}:
      +ts = T.Touched(G.Group.shader(), Gl.Begin(w, z), k, n, m)
      %Equal.sym(Nat, Took(k, n, w, z, Mm.Buffers.settle(u)), Took(k, n, w, z, m), Sm.shader(Go.A(), Ma.V(Ma.Run()), Go.Turns(), Go.Z(), k, n, Gl.Begin(w, z), ts, m, Mm.Buffers.settle(u), x, h, Lw.subs.all(ts), agree(ts, n, m, u, all))) : L.Le(_, Steps(g, turns))
      few(g, en, n, w, z, turns, two, k, m, x, v, h)

# LEMMA: such a lane, alone with buffers that are the same at the words that it touches
def alone(+g: Nd.Weights, +en: Nd.Enough(g), +words: Nat, +w: U32, +left: Nat, +l: Nat, +z: U32, +turns: U32, +two: Nat, +k: Nat, +bs: Mm.Buffers, +v: Given(bs, turns, two), +le: L.Le(Steps(g, turns), left), +e: Gs.Long(bs, z)) ->
  Tg.Alone(G.Group.shader(), Gl.Begin(w, z), k, Gl.Code(words), Bound(Steps(g, turns)), Gr.U(l), Gs.Lane(words, w, left, l), bs):
  +u => +q => some => +x => +h => with.end(words, Gr.U(l), w, z, k, left, Steps(g, turns), u, x,
    few.other(g, en, Gr.U(l), w, z, turns, two, k, bs, u, v, q, Gs.gives(T.Run(G.Group.shader(), Gl.Begin(w, z), k, Gr.U(l), bs), bs, some)), le,
    Gs.long.settle(bs, u, z, e, K.p2.fst({Mk.Sizes(bs) == Mk.Sizes(u) : Tr.Tree<U32>}, Mk.All(T.Touched(G.Group.shader(), Gl.Begin(w, z), k, Gr.U(l), bs), Gr.U(l), bs, u), q)), h)
