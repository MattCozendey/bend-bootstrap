# lanes: the pass of the loop in which the first lane goes back
# =============================================================
#
# When the host refuses memory (the operation host with the number 5) and there is a checkpoint, a pass of the loop is the turn of lanes_home_turn.bend: Fetch.code of lanes_lane.bend, then Back.go in place of the question, and then the end
# of the turn. After it the loop stops.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_holds.bend as H
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/fetch.bend as Fe
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tu
import ./lanes_boots_act.bend as Boa
import ./lanes_clean_code.bend as Cc
import ./lanes_ground.bend as Eg
import ./lanes_home.bend as Hm
import ./lanes_home_kept.bend as Hk
import ./lanes_loads.bend as Lo
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/back_flat_text.bend as Hf
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as Sx
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/back_text.bend as Y
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_home_turn.bend as H2
import ./lanes_home_turn_proof.bend as Hq
import ./lanes_home_goes.bend as Go
import ../../Shader/impl.bend as Sh
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/rows.bend as Ro
import ../../Machine/proofs/marks.bend as Mx
import ./lanes_lane.bend as La

def End() -> Data:
  Maybe<&2, Me.St>

# in no stage a pass is a turn
def turn(+n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, h: S.Vars.has(vs, G.Stage(), 0)) -> {Me.Code.run(Pa.Pass(), n, 0, 0, vs, m) == T.Code(G.Group.turn(), n, vs, m) : End()}:
  +o = Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, m)
  +a = {G.Group.slice(Sh.Code.if{Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), Ma.End()}, Ma.End()}, Ma.End()}) : Sh.Code}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{0}, h) : {Maybe.bind(&2, U32, Me.St, _, z => Me.St.then(Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(a, n, 0, 0, vs, m), o), ws => ds => Some{Me.St{ws, ds}})) == o : End()}
  Ro.then.end(o)

# the operation, and the end of the turn
def Switch.code() -> Sh.Code:
  Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), G.Group.cases(Ma.Ops.all()), H2.Rest.code()}

def parts() -> {G.Group.turn() == T.Then(La.Fetch.code(), Switch.code()) : Sh.Code}:
  {==}

def Asks() -> Sh.Code:
  G.Asked(Ma.Op.code(Ma.Op.host{}))

def cases(+vs: List<&2, U32>, +m: Mm.Buffers) -> {Me.Code.run(G.Group.slice(G.Group.cases(Ma.Ops.all())), 0, 70, 0, vs, m) == T.Code(Asks(), 0, vs, m) : End()}:
  Mt.flat(G.Group.slice(Asks()), 70, 70, vs, m, {==})

# the word that says where the checkpoint ends
def Ground() -> Sh.Exp:
  G.M(G.K(G.At.ground()))

def ground(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, h: Hk.Ready(flat, vs, bs, two, 0, tb, k, z, le)) -> {V.Num(Ground(), 0, vs, bs) == Some{Hk.link(bs, two, G.At.ground())} : Maybe<&2, U32>}:
  match h:
    case (_, (_, (+t, (+lg, (+r, (+hf, (+s0, (+r54, (+w0, +w1))))))))):
      R.value(Ground(), 0, Nil{}, vs, H2.Facts(flat, 0, two, le), H2.All(Hk.Saves.of(bs, two), H2.Words(Hk.Olds.of(bs, two))), bs, H2.Areas(Ln.Halves(two), two), 0, A.Num{Hk.link(bs, two, G.At.ground())}, r, Hk.fine(two, bs, t, lg), (hf, ({==}, (V.known(H2.Facts(flat, 0, two, le), vs, G.Base(), A.Num{0}, H2.Areas(Ln.Halves(two), two), hf, {==}), Hk.all(two, bs, lg, s0, r54, w0, w1)))), {==})

def test(+vs: List<&2, U32>, +bs: Mm.Buffers, +x: U32, p: S.Vars.has(vs, Ma.PD(), 5), g: {V.Num(Ground(), 0, vs, bs) == Some{x} : Maybe<&2, U32>}, y: {U32.is_ne(x, 0) == True{} : Bool}) -> {V.Num(Eg.Test(), 0, vs, bs) == Some{1} : Maybe<&2, U32>}:
  +rest = {Maybe.bind(&2, U32, U32, V.Num(Ground(), 0, vs, bs), a => Maybe.bind(&2, U32, U32, Some{0}, b => Me.Bin.eval(Sh.Bin.ne{}, a, b))) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.PD(), 0), Some{5}, p) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.eq{}, a, 5)), a => Maybe.bind(&2, U32, U32, rest, b => Me.Bin.eval(Sh.Bin.and{}, a, b))) == Some{1} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, V.Num(Ground(), 0, vs, bs), Some{x}, g) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.ne{}, a, 0)), b => Me.Bin.eval(Sh.Bin.and{}, 1, b)) == Some{1} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_ne(x, 0), True{}, y) : {Maybe.bind(&2, U32, U32, Some{Me.Bit(_)}, b => Me.Bin.eval(Sh.Bin.and{}, 1, b)) == Some{1} : Maybe<&2, U32>}
  {==}

# LEMMA asked: with a ground this question is Back.go
def asked(+vs: List<&2, U32>, +bs: Mm.Buffers, +me: S.Vars.has(vs, G.Me(), 0), t: {V.Num(Eg.Test(), 0, vs, bs) == Some{1} : Maybe<&2, U32>}) -> {T.Code(Asks(), 0, vs, bs) == T.Code(G.Back.go(), 0, vs, bs) : End()}:
  +c = Ma.Op.code(Ma.Op.host{})
  +inner = {Sh.Code.if{Eg.Test(), G.Back.go(), Eg.Tail(c), Ma.End()} : Sh.Code}
  Equal.trans(End(), T.Code(Asks(), 0, vs, bs), T.Code(inner, 0, vs, bs), T.Code(G.Back.go(), 0, vs, bs),
    Eg.if.part(False{}, G.V(G.Me()), G.Group.slice(Eg.Give()), G.Group.slice(inner), 0, vs, bs, 0, me, {==}), Eg.if.part(True{}, Mx.X(Eg.Test()), G.Group.slice(G.Back.go()), G.Group.slice(Eg.Tail(c)), 0, vs, bs, 1, t, {==}))

# LEMMA switch: the operation and the end of the turn are Turn.code
def switch(+vs: List<&2, U32>, +bs: Mm.Buffers, +hc: S.Vars.has(vs, Ma.Code(), 70), +me: S.Vars.has(vs, G.Me(), 0), +t: {V.Num(Eg.Test(), 0, vs, bs) == Some{1} : Maybe<&2, U32>}) -> {T.Code(Switch.code(), 0, vs, bs) == T.Code(H2.Turn.code(), 0, vs, bs) : End()}:
  +rest = {T.Goes(T.Code(G.Back.go(), 0, vs, bs), H2.Rest.code(), 0) : End()}
  Equal.trans(End(), T.Code(Switch.code(), 0, vs, bs), rest, T.Code(H2.Turn.code(), 0, vs, bs),
    (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Code(), 0), Some{70}, hc) : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, a => Maybe.bind(&2, U32, U32, Some{127}, b => Me.Bin.eval(Sh.Bin.and{}, a, b))), x => T.Goes(Me.Code.run(G.Group.slice(G.Group.cases(Ma.Ops.all())), 0, x, 0, vs, bs), H2.Rest.code(), 0)) == rest : End()};
     %Equal.sym(End(), Me.Code.run(G.Group.slice(G.Group.cases(Ma.Ops.all())), 0, 70, 0, vs, bs), T.Code(G.Back.go(), 0, vs, bs), Equal.trans(End(), Me.Code.run(G.Group.slice(G.Group.cases(Ma.Ops.all())), 0, 70, 0, vs, bs), T.Code(Asks(), 0, vs, bs), T.Code(G.Back.go(), 0, vs, bs), cases(vs, bs), asked(vs, bs, me, t))) : {T.Goes(_, H2.Rest.code(), 0) == rest : End()};
     {==}),
    Equal.sym(End(), T.Code(H2.Turn.code(), 0, vs, bs), rest, T.then(G.Back.go(), H2.Rest.code(), 0, vs, bs, {==})))

# THE PASS. vs: the variables after the head of the turn
def pass(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, +vs0: List<&2, U32>, +cs: Mm.Buffers, +ds: Mm.Buffers, +st: S.Vars.has(vs0, G.Stage(), 0), +hf: {T.Code(La.Fetch.code(), 0, vs0, bs) == Some{Me.St{vs, bs}} : End()}, +hc: S.Vars.has(vs, Ma.Code(), 70), +me: S.Vars.has(vs, G.Me(), 0), +pd: S.Vars.has(vs, Ma.PD(), 5),
  +y: {U32.is_ne(Hk.link(bs, two, G.At.ground()), 0) == True{} : Bool}, +h: Hk.Ready(flat, vs, bs, two, 0, tb, k, z, le), r: Hk.Runs(flat, vs, bs, two, 0, tb, k, z, le, cs, ds)) -> {Me.Code.run(Pa.Pass(), 0, 0, 0, vs0, bs) == Some{Me.St{H2.Vars(flat, Ln.Halves(two), two, z, Hk.link(bs, two, U32.add(G.At.back(), 1)), le, vs), cs}} : End()}:
  match r:
    case (r1, _):
      +end = {Some{Me.St{H2.Vars(flat, Ln.Halves(two), two, z, Hk.link(bs, two, U32.add(G.At.back(), 1)), le, vs), cs}} : End()}
      Equal.trans(End(), Me.Code.run(Pa.Pass(), 0, 0, 0, vs0, bs), T.Code(G.Group.turn(), 0, vs0, bs), end, turn(0, vs0, bs, st),
        (%Equal.sym(Sh.Code, G.Group.turn(), T.Then(La.Fetch.code(), Switch.code()), parts()) : {T.Code(_, 0, vs0, bs) == end : End()};
         Equal.trans(End(), T.Code(T.Then(La.Fetch.code(), Switch.code()), 0, vs0, bs), T.Goes(T.Code(La.Fetch.code(), 0, vs0, bs), Switch.code(), 0), end, T.then(La.Fetch.code(), Switch.code(), 0, vs0, bs, {==}),
           (%Equal.sym(End(), T.Code(La.Fetch.code(), 0, vs0, bs), Some{Me.St{vs, bs}}, hf) : {T.Goes(_, Switch.code(), 0) == end : End()};
            Equal.trans(End(), T.Code(Switch.code(), 0, vs, bs), T.Code(H2.Turn.code(), 0, vs, bs), end, switch(vs, bs, hc, me, test(vs, bs, Hk.link(bs, two, G.At.ground()), pd, ground(flat, vs, bs, two, tb, k, z, le, h), y)), r1)))))

def run.zero(flat: Bool, b: Bool, +o0: H2.Olds, +two: Nat, +z: U32, +le: U32, +ps: V.Cells()) -> {V.Sx(Ma.V(Ma.Run()), H2.Sets.left(b, le, H2.Sets.top(z, H2.Sets.go(flat, two, z, H2.Olds.fn(o0)))), H2.Facts(flat, 0, two, le), ps, H2.Areas(Ln.Halves(two), two)) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  match flat b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# LEMMA stops: then the loop ends
def stops(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, +ds: Mm.Buffers, h: Hk.Ready(flat, vs, bs, two, 0, tb, k, z, le), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds)) -> {Me.At(U32, H2.Vars(flat, Ln.Halves(two), two, z, Hk.link(bs, two, U32.add(G.At.back(), 1)), le, vs), Ma.Run(), 0) == Some{0} : Maybe<&2, U32>}:
  match h:
    case (_, (_, (+t, (+lg, (+r, (+hf, _)))))):
      +b = {U32.is_ne(le, 0) : Bool}
      +o0 = {Hk.Olds.of(bs, two) : H2.Olds}
      R.value(Ma.V(Ma.Run()), 0, H2.Sets(flat, two, z, H2.Olds.fn(o0), le), vs, H2.Facts(flat, 0, two, le), H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), ds, H2.Areas(Ln.Halves(two), two), 0, A.Num{0}, r, Hk.fine(two, bs, t, lg), (hf, (Hq.ok.left(flat, b, o0, Ln.Halves(two), two, z, le), (Hq.base.left(flat, b, o0, vs, Ln.Halves(two), two, 0, z, le, Hq.facts.base(flat, vs, Ln.Halves(two), two, 0, le, hf)), al))), run.zero(flat, b, o0, two, z, le, H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two)))))
