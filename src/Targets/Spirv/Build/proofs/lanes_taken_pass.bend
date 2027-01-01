import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/passes.bend as Pa
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_pass_behind.bend as Pb
import ./lanes_state.bend as S
import ./lanes_turn_last.bend as Tl

# The whole pass, when Before took a value
# ========================================
#
# ./lanes_pass_behind.bend for a jump whose Before sets Taken (Deliver, Learn and Adopt of ../../Machine/group.bend): then Jumps leaves the operation out, and Due. LEMMA goes.on: the pass is the quiet end from the state behind Before


# WHAT THE OWNER OF SUCH A JUMP SHOWS OF THE CODE: x where the pass begins, x1 behind the head, x2 behind the operation with its mark, x3 behind Before
def Steps(+o: Pb.Jump, +n: U32, +x: Me.St, +x1: Me.St, +x2: Me.St, +x3: Me.St) -> Data:
  Gc.And(Gc.And({L.Does(L.Fetch.code(), n, x) == Some{x1} : Pb.End()}, Gc.And({L.Does(Pb.Op(o), n, x1) == Some{x2} : Pb.End()}, {L.Does(L.Before.code(), n, x2) == Some{x3} : Pb.End()})),
    Gc.And(Gc.And(L.Var(x, G.Stage(), 0), {Me.Exp.eval(Pb.Which(), n, C.St.vs(x1), C.St.bs(x1)) == Some{Pb.Number(o)} : Maybe<&2, U32>}),
      Gc.And(Hp.Ex(U32, g => Gc.And(L.Var(x2, G.Goes(), g), {U32.is_ne(g, 0) == True{} : Bool})), Gc.And(Hp.Ex(U32, a => L.Var(x2, G.Again(), a)), {Me.Exp.eval(Pb.Quiet(), n, C.St.vs(x3), C.St.bs(x3)) == Some{0} : Maybe<&2, U32>}))))

def middle(+n: U32, +vs: Pb.Vs(), +bs: Mm.Buffers, +e: {Me.Exp.eval(Pb.Quiet(), n, vs, bs) == Some{0} : Maybe<&2, U32>}) ->
  {Pb.Run(Pb.Slice(Pb.Middle()), n, vs, bs) == Pb.Then(Pb.Then(Some{Me.St{vs, bs}}, Sh.Code.end{}, n), Pb.Slice(Pb.Clear()), n) : Pb.End()}:
  %Equal.sym(Pb.End(), Pb.Run(Pb.Slice(G.When(Pb.Quiet(), G.Seq(Pb.Does.op(), Pb.Due()))), n, vs, bs), Pb.Then(Pb.Run(Sh.Code.end{}, n, vs, bs), Sh.Code.end{}, n), Pb.other(Pb.Quiet(), Pb.Slice(G.Seq(Pb.Does.op(), Pb.Due())), Sh.Code.end{}, Sh.Code.end{}, n, vs, bs, 0, e, {==})) :
    {Pb.Then(_, Pb.Slice(Pb.Clear()), n) == Pb.Then(Pb.Then(Some{Me.St{vs, bs}}, Sh.Code.end{}, n), Pb.Slice(Pb.Clear()), n) : Pb.End()}
  {==}

def chain(+o: Pb.Jump, +n: U32, +vs: Pb.Vs(), +bs: Mm.Buffers, +vs1: Pb.Vs(), +b1: Mm.Buffers, +vs2: Pb.Vs(), +b2: Mm.Buffers, +vs3: Pb.Vs(), +b3: Mm.Buffers, +g: U32, +a: U32,
  +r1: {Pb.Run(Pb.Slice(L.Fetch.code()), n, vs, bs) == Some{Me.St{vs1, b1}} : Pb.End()}, +r2: {Pb.Run(Pb.Slice(Pb.Op(o)), n, vs1, b1) == Some{Me.St{vs2, b2}} : Pb.End()}, +r3: {Pb.Run(Pb.Slice(L.Before.code()), n, vs2, b2) == Some{Me.St{vs3, b3}} : Pb.End()},
  +s0: S.Vars.has(vs, G.Stage(), 0), +kd: {Me.Exp.eval(Pb.Which(), n, vs1, b1) == Some{Pb.Number(o)} : Maybe<&2, U32>}, +hg: S.Vars.has(vs2, G.Goes(), g), +yg: {U32.is_ne(g, 0) == True{} : Bool}, +ha: S.Vars.has(vs2, G.Again(), a), +q: {Me.Exp.eval(Pb.Quiet(), n, vs3, b3) == Some{0} : Maybe<&2, U32>}) ->
  {Pb.Run(Pa.Pass(), n, vs, bs) == Pb.Run(Pb.Slice(Lc.Quiet.code()), n, vs3, b3) : Pb.End()}:
  +m4 = {Some{Me.St{vs3, b3}} : Pb.End()}
  +m = {Pb.Then(Pb.Then(m4, Sh.Code.end{}, n), Pb.Slice(Pb.Clear()), n) : Pb.End()}
  +jm = {Equal.trans(Pb.End(), Pb.Run(Pb.Slice(Pb.Jumps()), n, vs2, b2), Pb.Run(Pb.Slice(Pb.Middle()), n, vs3, b3), m, (%Equal.sym(Pb.End(), Pb.Run(Pb.Slice(L.Before.code()), n, vs2, b2), Some{Me.St{vs3, b3}}, r3) : {Pb.Then(_, Pb.Slice(Pb.Middle()), n) == Pb.Run(Pb.Slice(Pb.Middle()), n, vs3, b3) : Pb.End()}; {==}),
    middle(n, vs3, b3, q)) : {Pb.Run(Pb.Slice(Pb.Jumps()), n, vs2, b2) == m : Pb.End()}}
  +t1 = {Equal.trans(Pb.End(), Pb.Run(Pb.Slice(G.Group.turn()), n, vs, bs), Pb.Then(Pb.Run(Pb.Slice(L.Fetch.code()), n, vs, bs), Pb.Slice(Pb.Switch()), n), Pb.Run(Pb.Slice(Pb.Switch()), n, vs1, b1),
    (%Equal.sym(Sh.Code, Pb.Slice(G.Group.turn()), Ks.Seq(Pb.Slice(L.Fetch.code()), Pb.Slice(Pb.Switch())), Pb.turn.parts()) : {Pb.Run(_, n, vs, bs) == Pb.Then(Pb.Run(Pb.Slice(L.Fetch.code()), n, vs, bs), Pb.Slice(Pb.Switch()), n) : Pb.End()}; Pb.line(Pb.Slice(L.Fetch.code()), Pb.Slice(Pb.Switch()), n, vs, bs, {==})),
    (%Equal.sym(Pb.End(), Pb.Run(Pb.Slice(L.Fetch.code()), n, vs, bs), Some{Me.St{vs1, b1}}, r1) : {Pb.Then(_, Pb.Slice(Pb.Switch()), n) == Pb.Run(Pb.Slice(Pb.Switch()), n, vs1, b1) : Pb.End()}; {==})) : {Pb.Run(Pb.Slice(G.Group.turn()), n, vs, bs) == Pb.Run(Pb.Slice(Pb.Switch()), n, vs1, b1) : Pb.End()}}
  +t2 = {Equal.trans(Pb.End(), Pb.Run(Pb.Slice(Pb.Switch()), n, vs1, b1), Pb.Then(Pb.Run(Pb.Slice(Pb.Op(o)), n, vs1, b1), Pb.Slice(Pb.Rest()), n), Pb.Run(Pb.Slice(Pb.Rest()), n, vs2, b2), Pb.switched(o, n, vs1, b1, kd),
    (%Equal.sym(Pb.End(), Pb.Run(Pb.Slice(Pb.Op(o)), n, vs1, b1), Some{Me.St{vs2, b2}}, r2) : {Pb.Then(_, Pb.Slice(Pb.Rest()), n) == Pb.Run(Pb.Slice(Pb.Rest()), n, vs2, b2) : Pb.End()}; {==})) : {Pb.Run(Pb.Slice(Pb.Switch()), n, vs1, b1) == Pb.Run(Pb.Slice(Pb.Rest()), n, vs2, b2) : Pb.End()}}
  Equal.trans(Pb.End(), Pb.Run(Pa.Pass(), n, vs, bs), Pb.Run(Pb.Slice(G.Group.turn()), n, vs, bs), Pb.Run(Pb.Slice(Lc.Quiet.code()), n, vs3, b3), Pb.pass.turn(n, vs, bs, s0),
    Equal.trans(Pb.End(), Pb.Run(Pb.Slice(G.Group.turn()), n, vs, bs), Pb.Run(Pb.Slice(Pb.Switch()), n, vs1, b1), Pb.Run(Pb.Slice(Lc.Quiet.code()), n, vs3, b3), t1,
      Equal.trans(Pb.End(), Pb.Run(Pb.Slice(Pb.Switch()), n, vs1, b1), Pb.Run(Pb.Slice(Pb.Rest()), n, vs2, b2), Pb.Run(Pb.Slice(Lc.Quiet.code()), n, vs3, b3), t2,
        Equal.trans(Pb.End(), Pb.Run(Pb.Slice(Pb.Rest()), n, vs2, b2), Pb.Then(Pb.Then(Pb.Then(Pb.Then(m, Sh.Code.end{}, n), Pb.Slice(Pb.Late()), n), Sh.Code.end{}, n), Pb.Slice(Pb.Ends()), n), Pb.Run(Pb.Slice(Lc.Quiet.code()), n, vs3, b3), Pb.rest(n, vs2, b2, g, a, m, hg, ha, yg, Pb.or.not(g, a, yg), jm), Pb.tail.due(m4, n)))))

# LEMMA
def goes.on(+o: Pb.Jump, +n: U32, x: Me.St, x1: Me.St, x2: Me.St, x3: Me.St, h: Steps(o, n, x, x1, x2, x3)) -> {L.Run(Pa.Pass(), n, x) == L.Does(Lc.Quiet.code(), n, x3) : Pb.End()}:
  match x x1 x2 x3 h:
    case Me.St{+vs, +bs} Me.St{+v1, +b1} Me.St{+v2, +b2} Me.St{+v3, +b3} Tuple{Tuple{r1, Tuple{r2, r3}}, Tuple{Tuple{s0, kd}, Tuple{Tuple{+g, Tuple{hg, yg}}, Tuple{Tuple{+a, ha}, q}}}}:
      chain(o, n, vs, bs, v1, b1, v2, b2, v3, b3, g, a, r1, r2, r3, s0, kd, hg, yg, ha, q)

# x3 is the state that the kind is asked of
# -----------------------------------------

# LEMMA
def is.keyed(+o: Pb.Jump, +n: U32, +x: Me.St, +x1: Me.St, +x2: Me.St, +x3: Me.St, +l: Tl.Long(x1), h: Steps(o, n, x, x1, x2, x3)) -> {Lc.Keyed(n, Lc.Jumped(n, x)) == x3 : Me.St}:
  match h:
    case Tuple{Tuple{+r1, Tuple{+r2, +r3}}, Tuple{Tuple{_, +kd}, _}}:
      %Equal.sym(Me.St, L.From(L.Does(L.Fetch.code(), n, x), x), x1, Pb.from(L.Does(L.Fetch.code(), n, x), x, x1, r1)) : {Lc.Keyed(n, Lc.Marked(n, _)) == x3 : Me.St}
      %Equal.sym(Me.St, Lc.Marked(n, x1), x2, Pb.marked(o, n, x1, x2, l, kd, r2)) : {Lc.Keyed(n, _) == x3 : Me.St}
      Pb.from(L.Does(L.Before.code(), n, x2), x2, x3, r3)
