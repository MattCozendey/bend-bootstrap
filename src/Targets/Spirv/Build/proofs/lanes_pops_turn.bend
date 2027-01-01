# The whole turn of the kind pops
# ===============================
#
# G.Group.turn of ../../Machine/group.bend, on what the lane sees: the head of the turn, the mark of the operation, Jumps with Before, Back and the return (./lanes_pops.bend), Top, and the end that writes the value into the
# frame that goes on (./lanes_turn_end.bend). LEMMA turn: the lane tracks its task without the last entry.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../../shared/word.bend as Wo
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_steps.bend as T
import ./lanes_last_jump.bend as Lj
import ./lanes_turn_marked.bend as Tm
import ./lanes_control.bend as Co
import ./lanes_joins.bend as Jo
import ./lanes_pops.bend as Po
import ./lanes_return_run.bend as Rr
import ./lanes_turn_end.bend as Te
import ./lanes_pops_given.bend as Gi
import ./lanes_beside.bend as Bs

# The turn around the jump
# ------------------------

# what the head sets
def Head.vars() -> List<&2, U32>:
  [Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()]

# with the mark g
def On(+xs: List<&2, U32>, +g: U32) -> List<&2, U32>:
  Me.With(U32, xs, G.Goes(), 0, g)

def Mark() -> Sh.Exp:
  Ma.Join(Ma.Join(Ma.Eq(Ma.XH(), G.K(1920)), Ma.Join(Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes())))), Ma.Join(G.V(G.Join()), Ma.Join(G.V(G.Late.var()), Ma.Join(G.Due(), G.Soon()))))

def frame(+xs: List<&2, U32>, +v: Mm.Buffers, +yh: U32, h: S.Vars.has(xs, Ma.YHi(), yh)) -> R.Is(G.IsFrame(Ma.YH()), xs, v, Me.Bit(J.Jump.is_frame(yh))):
  R.bin(Sh.Bin.eq{}, Ma.Shr(Ma.YH(), 7), G.K(Wo.Kind.frame()), xs, v, U32.shrn(yh, 7n), Wo.Kind.frame(), Me.Bit(J.Jump.is_frame(yh)), R.bin(Sh.Bin.shr{}, Ma.YH(), G.K(7), xs, v, yh, 7, U32.shrn(yh, 7n), h, {==}, T.shr7(yh)), {==}, {==})

# jumps: Jumps when it is marked, with Top.late
def together(+ys: List<&2, U32>, +v: Mm.Buffers, +g: U32, +zs: List<&2, U32>, +z: Mm.Buffers, +hg: S.Vars.has(ys, G.Goes(), g), +y1: {U32.is_ne(g, 0) == True{} : Bool}, run: J.Runs(G.Seq(G.Jumps(), G.Top.late()), ys, v, zs, z)) -> J.Runs(G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late()), ys, v, zs, z):
  +a = {G.When(Ma.V(G.Goes()), G.Jumps()) : Sh.Code}
  +e = {R.if.yes(o => {o == Me.Code.run(G.Jumps(), 0, 0, 0, ys, v) : R.End()}, Ma.V(G.Goes()), G.Jumps(), Ma.End(), Ma.End(), 0, 0, ys, v, g, hg, y1, Jp.nothing(Me.Code.run(G.Jumps(), 0, 0, 0, ys, v), 0, 0)) : {Me.Code.run(a, 0, 0, 0, ys, v) == Me.Code.run(G.Jumps(), 0, 0, 0, ys, v) : R.End()}}
  Equal.trans(R.End(), Me.Code.run(G.Seq(a, G.Top.late()), 0, 0, 0, ys, v), R.Then(Me.Code.run(a, 0, 0, 0, ys, v), G.Top.late(), 0, 0), Some{Me.St{zs, z}}, {==},
    Equal.trans(R.End(), R.Then(Me.Code.run(a, 0, 0, 0, ys, v), G.Top.late(), 0, 0), R.Then(Me.Code.run(G.Jumps(), 0, 0, 0, ys, v), G.Top.late(), 0, 0), Some{Me.St{zs, z}}, Equal.cong(R.End(), R.End(), o => R.Then(o, G.Top.late(), 0, 0), Me.Code.run(a, 0, 0, 0, ys, v), Me.Code.run(G.Jumps(), 0, 0, 0, ys, v), e),
      Equal.trans(R.End(), R.Then(Me.Code.run(G.Jumps(), 0, 0, 0, ys, v), G.Top.late(), 0, 0), Me.Code.run(G.Seq(G.Jumps(), G.Top.late()), 0, 0, 0, ys, v), Some{Me.St{zs, z}}, Equal.sym(R.End(), Me.Code.run(G.Seq(G.Jumps(), G.Top.late()), 0, 0, 0, ys, v), R.Then(Me.Code.run(G.Jumps(), 0, 0, 0, ys, v), G.Top.late(), 0, 0), {==}), run)))

# after the switch
def rest(+ys: List<&2, U32>, +v: Mm.Buffers, +g: U32, +zs: List<&2, U32>, +z: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +hg: S.Vars.has(ys, G.Goes(), g), +ha: S.Vars.has(ys, G.Again(), 0), +y1: {U32.is_ne(g, 0) == True{} : Bool}, run: J.Runs(G.Seq(G.Jumps(), G.Top.late()), ys, v, zs, z), end: J.Runs(Ma.Tested(Ks.Turn.tail()), zs, z, ws, u)) ->
  J.Runs(Gt.Group.tail(), ys, v, ws, u):
  +t1 = {Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again())) : Sh.Exp}
  +c = {G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late()) : Sh.Code}
  Lj.pair(G.When(t1, c), Ma.Tested(Ks.Turn.tail()), ys, v, zs, z, ws, u, Lj.when.yes(t1, c, Ma.End(), ys, v, g, zs, z, R.bin(Sh.Bin.or{}, Ma.V(G.Goes()), Ma.V(G.Again()), ys, v, g, 0, g, hg, ha, Equal.cong(U32, Maybe<&2, U32>, q => Some{q}, U32.or(g, 0), g, Hf.u32.or.zero(g))), y1, together(ys, v, g, zs, z, hg, y1, run)), end)

# LEMMA around: the head, the mark, and what comes behind the switch
def around(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +g: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +code: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, v, J.Goto()), +mark: Gt.Runs(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v, On(xs, g), v), tail: J.Runs(Gt.Group.tail(), On(xs, g), v, ws, u)) ->
  J.Runs(G.Group.turn(), vs, v, ws, u):
  %Equal.sym(Sh.Code, G.Group.turn(), Ks.Seq(Ks.Turn.head(), Gt.Group.sw()), Gt.group.split()) : J.Runs(_, vs, v, ws, u)
  K.trans3(R.End(), R.Run(Ks.Seq(Ks.Turn.head(), Gt.Group.sw()), 0, 0, vs, v), R.Run(Gt.Group.sw(), 0, 0, xs, v), R.Run(Gt.Group.tail(), 0, 0, On(xs, g), v), Some{Me.St{ws, u}}, Gt.after(Gt.Group.sw(), vs, v, xs, v, head),
    Gt.chosen(G.Group.cases(Ma.Ops.all()), Gt.Group.tail(), J.Goto(), xs, v, On(xs, g), v, code, Equal.trans(R.End(), R.Run(G.Group.cases(Ma.Ops.all()), J.Goto(), 0, xs, v), R.Run(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v), Some{Me.St{On(xs, g), v}}, Tm.cases(xs, v), mark)), tail)

# What the lane has when the turn begins
# --------------------------------------

# vs: before the turn, xs: after its head. The instruction is the return of the value yl, yh.. to the frame; the function at xl takes p words, and the value goes to the slot e of the frame alt
def Reads(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +g: U32) -> Data:
  Gc.And(Gc.And(J.Runs(Ks.Turn.head(), vs, v, xs, v), J.Sets(vs, xs, Head.vars())), Gc.And(Gc.And(R.Is(Mark(), xs, v, g), {U32.is_eq(g, 0) == False{} : Bool}),
    Gc.And({Me.Read(v, 3, xl) == Some{p} : Maybe<&2, U32>}, Gc.And(S.Vars.has(xs, Ma.PD(), p), Gc.And(S.Vars.has(xs, Ma.PE(), e), Gc.And(S.Vars.has(xs, Ma.Alt(), alt), S.Vars.has(xs, Ma.Fp(), fp)))))))

# the slot is in a frame of the lane
def Slot(+v: Mm.Buffers, +two: Nat, +alt: U32, +e: U32) -> Data:
  Gc.And(Hp.Ex(Nat, i => Gc.And({Te.Spot(alt, e) == Gr.U(i) : U32}, Gc.And(Gc.Le(66n, i), Gc.Le(2n+i, Sl.Slice.links(two))))), Gc.And(Co.Fits(Sl.Slice.size(two)), Gc.And(W.In(v, 0, Te.Spot(alt, e)), W.In(v, 0, U32.add(Te.Spot(alt, e), 1)))))

# after the operation no lane is to stop and none is to show its calls. ys: with the mark, ds: after Before, which sets js
def Quiet(+js: List<&2, U32>, +ys: List<&2, U32>, +v: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +e: U32, +alt: U32, +fp: U32) -> Type:
  @+ds: List<&2, U32> -> @+u: Mm.Buffers -> J.Sets(ys, ds, js) -> S.Vars.has(ds, G.Goes(), 1) -> S.Vars.has(ds, G.Taken(), 0) -> J.Runs(G.Before(), Lj.Start(ys), v, ds, u) -> {Me.Read(u, 3, xl) == Me.Read(v, 3, xl) : Maybe<&2, U32>} -> Gc.And(R.Is(G.Due(), Le.Puts(Rr.New(xl, yl, yh, e, alt, fp), ds), u, 0), R.Is(G.Soon(), Le.Puts(Rr.New(xl, yl, yh, e, alt, fp), ds), u, 0))

# what a turn sets from the mark to its end, of the kind pops or joins
def Middle.vars() -> List<&2, U32>:
  Con{G.Join(), Po.Pops.vars()}

# what the whole turn sets, when the operation with Jumps and Top sets mid
def Turn.of(+mid: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, List.append(&2, U32, Head.vars(), [G.Goes()]), List.append(&2, U32, mid, Te.End.vars()))

def Turn.vars() -> List<&2, U32>:
  Turn.of(Middle.vars())

# the lane goes on, or it has no turn left
def Still(+vs: List<&2, U32>, +ws: List<&2, U32>) -> Data:
  Gc.Alt(S.Vars.has(ws, Ma.Run(), 0), S.Vars.has(ws, Ma.Run(), T.D(vs, Ma.Run())))

# WHAT IT HAS AFTER THE TURN. The machine is at the function xl in the frame alt
def Turned(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xl: U32, +e: U32, +alt: U32, +fp: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, w => Sigma<List<&2, S.Entry>, as => Sigma<List<&2, S.Noted>, ys => Sigma<List<&2, Nt.Wd>, m =>
    J.Runs(G.Group.turn(), vs, v, ws, w) & J.Popped(es, ns, as, ys) & J.Tracks(own, as, ys, False{}, False{}, ws, w, n, ms, two, S.Cells.with(cs, m), s) & Nw.Room.now(m, s, J.Count(own, as, ys)) & S.Wrote(S.Cells.mem(cs), m, Con{J.Watch.spot(s), J.Told.spots(es)}) & J.Sets(vs, ws, Turn.vars()) &
      J.Writes(v, w, [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], List.append(&2, U32, J.Dropped(es, b), J.Top.words(s))) & Gc.And(Still(vs, ws), Gc.And(Po.Zeroed(ws), Gc.And(S.Vars.has(ws, Ma.Pc(), U32.add(xl, 1)), Gc.And(S.Vars.has(ws, Ma.Fp(), alt), S.Vars.has(ws, Ma.Alt(), fp)))))>>>>>

# Before the jump
# ---------------

def on(+xs: List<&2, U32>, +g: U32) -> J.Sets(xs, On(xs, g), [G.Goes()]):
  ([Le.Known{G.Goes(), g}], ({==}, ({==}, {==})))

def returns(+xs: List<&2, U32>, +v: Mm.Buffers, +g: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32, +r: Le.Room(xs), h: Jo.Returns(xs, v, xl, xh, yl, yh, q, k)) -> Jo.Returns(On(xs, g), v, xl, xh, yl, yh, q, k):
  match h:
    case Tuple{Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, a5}}}}, Tuple{Tuple{b1, Tuple{b2, Tuple{b3, b4}}}, rest}}:
      +j = {on(xs, g) : J.Sets(xs, On(xs, g), [G.Goes()])}
      +ys = {On(xs, g) : List<&2, U32>}
      ((T.sets.stay(xs, ys, [G.Goes()], Ma.Code(), J.Goto(), r, {==}, j, a1), (T.sets.stay(xs, ys, [G.Goes()], Ma.XL(), xl, r, {==}, j, a2), (T.sets.stay(xs, ys, [G.Goes()], Ma.XHi(), xh, r, {==}, j, a3), (T.sets.stay(xs, ys, [G.Goes()], Ma.YL(), yl, r, {==}, j, a4), T.sets.stay(xs, ys, [G.Goes()], Ma.YHi(), yh, r, {==}, j, a5))))),
        ((T.sets.stay(xs, ys, [G.Goes()], G.Late.var(), q, r, {==}, j, b1), (T.sets.stay(xs, ys, [G.Goes()], Ma.Left(), k, r, {==}, j, b2), (T.sets.stay(xs, ys, [G.Goes()], Ma.Sp(), 1, r, {==}, j, b3), T.sets.stay(xs, ys, [G.Goes()], G.Fail(), 0, r, {==}, j, b4)))), rest))

def Begin.vars() -> List<&2, U32>:
  List.append(&2, U32, Head.vars(), [G.Goes()])

def lasts(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +ys: List<&2, U32>, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +l: U32, +b: U32, +x: U32, +r: Le.Room(vs), +j: J.Sets(vs, ys, Begin.vars()), a: Po.Last(lane, own, es, ns, vs, v, cs, s, l, b, x)) ->
  Po.Last(lane, own, es, ns, ys, v, cs, s, l, b, x):
  match a:
    case Tuple{one, Tuple{Tuple{a1, Tuple{a2, a3}}, Tuple{Tuple{b1, b2}, ne}}}:
      (one, ((T.sets.stay(vs, ys, Begin.vars(), G.Again(), 0, r, {==}, j, a1), (T.sets.stay(vs, ys, Begin.vars(), G.Bank(), b, r, {==}, j, a2), a3)), ((T.sets.stay(vs, ys, Begin.vars(), G.Phase(), x, r, {==}, j, b1), T.sets.stay(vs, ys, Begin.vars(), G.Watch(), l, r, {==}, j, b2)), ne)))

# The end
# -------

def in.after(+v: Mm.Buffers, +w: Mm.Buffers, +js: List<&2, U32>, +ks: List<&2, U32>, +i: U32, h: J.Writes(v, w, js, ks), a: W.In(v, 0, i)) -> W.In(w, 0, i):
  match h:
    case Tuple{+cs, Tuple{+e, Tuple{t, _}}}:
      %Equal.sym(Mm.Buffers, w, St.After(cs, v), e) : W.In(_, 0, i)
      St.after.in(cs, v, 0, i, t, a)

def given.writes(+w: Mm.Buffers, +alt: U32, +e: U32, +lo: U32, +hi: U32, +i1: W.In(w, 0, Te.Spot(alt, e)), +i2: W.In(w, 0, U32.add(Te.Spot(alt, e), 1))) -> J.Writes(w, St.After(Te.Given(alt, e, lo, hi), w), [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], Nil{}):
  (Te.Given(alt, e, lo, hi), ({==}, ((i2, (i1, Unit{})), (Inl{({==}, Inr{Inl{{==}}})}, (Inl{({==}, Inl{{==}})}, Unit{})))))

def next(+i: Nat) -> {U32.add(Gr.U(i), 1) == Gr.U(1n+i) : U32}:
  Gr.eq([i], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, {==})

# the two words are in the frames
def apart.at(+i: Nat, +two: Nat, +j: U32, +lo: U32, +hi: U32, +e: {j == Gr.U(i) : U32}, +a: Gc.Le(64n, i), +b: Gc.Le(2n+i, Sl.Slice.links(two)), +fs: Co.Fits(Sl.Slice.size(two))) -> Gi.Apart([St.Store{0, U32.add(j, 1), hi}, St.Store{0, j, lo}], two):
  %Equal.sym(U32, j, Gr.U(i), e) : Gi.Apart([St.Store{0, U32.add(_, 1), hi}, St.Store{0, _, lo}], two)
  +l = Sl.Slice.links(two)
  +z = Sl.Slice.size(two)
  +lz = {K.le.right(128n, l) : Gc.Le(l, z)}
  +b1 = {K.le.trans(1n+i, 2n+i, l, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), b) : Gc.Le(1n+i, l)}
  +b2 = {K.le.trans(i, 1n+i, l, K.le.succ(i, i, K.le.refl(i)), b1) : Gc.Le(i, l)}
  +f0 = {N.fits.le(Nu.n32(), i, z, K.le.trans(i, l, z, b2, lz), fs) : Co.Fits(i)}
  +f1 = {N.fits.le(Nu.n32(), 1n+i, z, K.le.trans(1n+i, l, z, b1, lz), fs) : Co.Fits(1n+i)}
  +a1 = {K.le.trans(64n, i, 1n+i, a, K.le.succ(i, i, K.le.refl(i))) : Gc.Le(64n, 1n+i)}
  ({==}, (((1n+i, (next(i), (f1, Inr{a1}))), ((i, ({==}, (f0, Inr{a}))), Unit{})), ((1n+i, (next(i), (f1, Inl{b}))), ((i, ({==}, (f0, Inl{b1}))), Unit{}))))

def apart(+v: Mm.Buffers, +two: Nat, +alt: U32, +e: U32, +lo: U32, +hi: U32, h: Slot(v, two, alt, e)) -> Gi.Apart(Te.Given(alt, e, lo, hi), two):
  match h:
    case Tuple{Tuple{+i, Tuple{+q, Tuple{+a, +b}}}, Tuple{+fs, _}}:
      apart.at(i, two, Te.Spot(alt, e), lo, hi, q, K.le.trans(64n, 66n, i, {==}, a), b, fs)

# The turn
# --------

def Long(+vs: List<&2, U32>) -> Data:
  Po.Long(vs)

def placed(more: Bool, +zs: List<&2, U32>, +nx: U32, +k: U32, +to: U32, +d: U32, +r: Le.Room(zs)) -> S.Vars.has(Le.Puts(Te.New(more, nx, k, to, d), zs), Ma.Pc(), nx):
  match more:
    case True{}:
      Le.knows(Te.New(True{}, nx, k, to, d), zs, Ma.Pc(), nx, r, {==}, {==})
    case False{}:
      Le.knows(Te.New(False{}, nx, k, to, d), zs, Ma.Pc(), nx, r, {==}, {==})

def still(more: Bool, +vs: List<&2, U32>, +zs: List<&2, U32>, +nx: U32, +k: U32, +to: U32, +d: U32, +r: Le.Room(zs), +h: S.Vars.has(zs, Ma.Run(), T.D(vs, Ma.Run()))) -> Still(vs, Le.Puts(Te.New(more, nx, k, to, d), zs)):
  match more:
    case True{}:
      Inr{T.sets.stay(zs, Le.Puts(Te.New(True{}, nx, k, to, d), zs), [Ma.U(), Ma.Pc(), Ma.Left()], Ma.Run(), T.D(vs, Ma.Run()), r, {==}, (Te.New(True{}, nx, k, to, d), ({==}, ({==}, {==}))), h)}
    case False{}:
      Inl{Le.knows(Te.New(False{}, nx, k, to, d), zs, Ma.Run(), 0, r, {==}, {==})}

def len(xs: List<&2, S.Entry>, +z: S.Entry) -> {List.length(&2, S.Entry, List.append(&2, S.Entry, xs, [z])) == Nat.add(List.length(&2, S.Entry, xs), 1n) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, S.Entry, List.append(&2, S.Entry, rest, [z])), Nat.add(List.length(&2, S.Entry, rest), 1n), len(rest, z))

# no more offers than before
def eight(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +as: List<&2, S.Entry>, +ys: List<&2, S.Noted>, h: J.Popped(es, ns, as, ys), rm: J.Room(own, es, ns)) -> Gc.Le(J.Offered(own, as), 8n):
  match h rm:
    case Inl{Tuple{+e, _}} Tuple{_, r}:
      %Equal.sym(List<&2, S.Entry>, as, es, e) : Gc.Le(J.Offered(own, _), 8n)
      r
    case Inr{Tuple{_, Tuple{+z, +e}}} Tuple{_, +r}:
      +o = S.Own.count(own)
      +i = List.length(&2, S.Entry, as)
      K.le.trans(Nat.add(o, i), Nat.add(Nat.add(o, i), List.length(&2, S.Entry, [z])), 8n, K.le.add(Nat.add(o, i), 1n), (%Equal.sym(Nat, Nat.add(Nat.add(o, i), 1n), Nat.add(o, Nat.add(i, 1n)), K.add.assoc(o, i, 1n)) : Gc.Le(_, 8n); %len(as, z) : Gc.Le(Nat.add(o, _), 8n); %e : Gc.Le(J.Offered(own, _), 8n); r))

# the last words that the turn writes are the value. w0: before them
def Gave(+v: Mm.Buffers, +w: Mm.Buffers, +ks: List<&2, U32>, +alt: U32, +e: U32, +yl: U32, +yh: U32) -> Data:
  Hp.Ex(Mm.Buffers, w0 => Gc.And(J.Writes(v, w0, Nil{}, ks), {w == St.After(Te.Given(alt, e, yl, yh), w0) : Mm.Buffers}))

# What every turn that gives a value to a frame comes to. ks: the words of the cells that it writes
def Closed(+mid: List<&2, U32>, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +ys: List<&2, S.Noted>, +enters: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +ks: List<&2, U32>, +xl: U32, +yl: U32, +yh: U32, +e: U32, +alt: U32, +fp: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, w => J.Runs(G.Group.turn(), vs, v, ws, w) & J.Tracks(own, as, ys, False{}, enters, ws, w, n, ms, two, cs, s) & J.Sets(vs, ws, Turn.of(mid)) &
    J.Writes(v, w, [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], ks) & Gave(v, w, ks, alt, e, yl, yh) & Gc.And(Still(vs, ws), Gc.And(Po.Zeroed(ws), Gc.And(S.Vars.has(ws, Ma.Pc(), U32.add(xl, 1)), Gc.And(S.Vars.has(ws, Ma.Fp(), alt), S.Vars.has(ws, Ma.Alt(), fp)))))>>

# ps: after the operation, zs: after Top
def close(+mid: List<&2, U32>, +own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +ys: List<&2, S.Noted>, +enters: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +ps: List<&2, U32>, +xl: U32, +yl: U32, +yh: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +zs: List<&2, U32>, +w: Mm.Buffers, +ks: List<&2, U32>,
  +l: Long(vs), +hd: Reads(vs, v, xs, xl, p, e, alt, fp, g), +mark: Gt.Runs(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v, On(xs, g), v), +code: S.Vars.has(xs, Ma.Code(), J.Goto()), +left: S.Vars.has(On(xs, g), Ma.Left(), k), +again: S.Vars.has(On(xs, g), G.Again(), 0), +yes: {U32.is_ne(g, 0) == True{} : Bool}, +sl: Slot(v, two, alt, e), +lp: Long(ps), +vals: Le.Has.all(Rr.New(xl, yl, yh, e, alt, fp), ps),
  +h8: Gc.Le(J.Offered(own, as), 8n), +run: J.Runs(G.Seq(G.Jumps(), G.Top.late()), On(xs, g), v, zs, w), +tr: J.Tracks(own, as, ys, False{}, enters, zs, w, n, ms, two, cs, s), +jz: J.Sets(On(xs, g), zs, Middle.vars()), +jm: J.Sets(On(xs, g), zs, mid), +jp: J.Sets(ps, zs, Po.Behind.vars()), +zz: Po.Zeroed(zs), +wt: J.Writes(v, w, Nil{}, ks)) ->
  Closed(mid, own, as, ys, enters, vs, v, ks, xl, yl, yh, e, alt, fp, n, ms, two, cs, s):
  match hd sl vals:
    case Tuple{Tuple{+head, +jx}, _} Tuple{+place, Tuple{+fz, Tuple{+i1, +i2}}} Tuple{+v1, Tuple{+v2, Tuple{+v3, Tuple{+v4, Tuple{+v5, Tuple{+v6, Tuple{+v7, Tuple{+v8, _}}}}}}}}:
      +y0 = {On(xs, g) : List<&2, U32>}
      +lx = {Jo.long.sets(vs, xs, Head.vars(), l, jx) : Long(xs)}
      +rx = {T.room(xs, lx) : Le.Room(xs)}
      +ly = {Jo.long.sets(xs, y0, [G.Goes()], lx, on(xs, g)) : Long(y0)}
      +ry = {T.room(y0, ly) : Le.Room(y0)}
      +rp = {T.room(ps, lp) : Le.Room(ps)}
      +lz = {Jo.long.sets(y0, zs, Middle.vars(), ly, jz) : Long(zs)}
      +rz = {T.room(zs, lz) : Le.Room(zs)}
      +nx = {U32.add(xl, 1) : U32}
      +more = {U32.is_ne(k, 0) : Bool}
      +j1 = {in.after(v, w, Nil{}, ks, Te.Spot(alt, e), wt, i1) : W.In(w, 0, Te.Spot(alt, e))}
      +j2 = {in.after(v, w, Nil{}, ks, U32.add(Te.Spot(alt, e), 1), wt, i2) : W.In(w, 0, U32.add(Te.Spot(alt, e), 1))}
      +hv = Po.Behind.vars()
      +all = {(T.sets.stay(y0, zs, Middle.vars(), Ma.Code(), J.Goto(), ry, {==}, jz, T.sets.stay(xs, y0, [G.Goes()], Ma.Code(), J.Goto(), rx, {==}, on(xs, g), code)), (T.sets.stay(ps, zs, hv, Ma.Many.var(), 1, rp, {==}, jp, v1), (T.sets.stay(ps, zs, hv, Ma.Next(), nx, rp, {==}, jp, v6), (T.sets.stay(y0, zs, Middle.vars(), Ma.Left(), k, ry, {==}, jz, left),
        (T.sets.stay(ps, zs, hv, Ma.To(), alt, rp, {==}, jp, v5), (T.sets.stay(ps, zs, hv, Ma.PD(), e, rp, {==}, jp, v2), (T.sets.stay(ps, zs, hv, Ma.RL(), yl, rp, {==}, jp, v8), (T.sets.stay(ps, zs, hv, Ma.RH(), yh, rp, {==}, jp, v7), Unit{})))))))) : Le.Has.all(Te.Us(nx, k, alt, e, yl, yh), zs)}
      +ws = {Le.Puts(Te.New(more, nx, k, alt, e), zs) : List<&2, U32>}
      +gs = {Te.Given(alt, e, yl, yh) : St.Stores()}
      +end = {Te.ends(more, zs, w, nx, k, alt, e, yl, yh, rz, all, j1, j2, {==}) : J.Runs(Ma.Tested(Ks.Turn.tail()), zs, w, ws, St.After(gs, w))}
      +je = {Te.sets(more, zs, nx, k, alt, e) : J.Sets(zs, ws, Te.End.vars())}
      +hc = {R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), xs, v, J.Goto(), 127, J.Goto(), code, {==}, {==}) : R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, v, J.Goto())}
      +hg = {Le.knows([Le.Known{G.Goes(), g}], xs, G.Goes(), g, rx, {==}, {==}) : S.Vars.has(y0, G.Goes(), g)}
      (ws, (St.After(gs, w), (around(vs, v, xs, g, ws, St.After(gs, w), head, hc, mark, rest(y0, v, g, zs, w, ws, St.After(gs, w), hg, again, yes, run, end)), (
        (Gi.tracks(own, as, ys, False{}, enters, ws, gs, w, n, ms, two, cs, s, (j2, (j1, Unit{})), fz, h8, apart(v, two, alt, e, yl, yh, (place, (fz, (i1, i2)))), Jo.tracks(own, as, ys, False{}, enters, zs, ws, Te.End.vars(), w, n, ms, two, cs, s, rz, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), je, tr)),
          (T.sets.then(vs, y0, ws, Begin.vars(), List.append(&2, U32, mid, Te.End.vars()), T.sets.then(vs, xs, y0, Head.vars(), [G.Goes()], jx, on(xs, g)), T.sets.then(y0, zs, ws, mid, Te.End.vars(), jm, je)),
            ((%K.app.nil(U32, ks) : J.Writes(v, St.After(gs, w), [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], _);
                T.writes.then(v, w, St.After(gs, w), Nil{}, ks, [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], Nil{}, wt, given.writes(w, alt, e, yl, yh, j1, j2))),
              ((w, (wt, {==})), (still(more, vs, zs, nx, k, alt, e, rz, T.sets.stay(y0, zs, Middle.vars(), Ma.Run(), T.D(vs, Ma.Run()), ry, {==}, jz, T.sets.stay(vs, y0, Begin.vars(), Ma.Run(), T.D(vs, Ma.Run()), T.room(vs, l), {==}, T.sets.then(vs, xs, y0, Head.vars(), [G.Goes()], jx, on(xs, g)), T.held(vs, Ma.Run(), T.room(vs, l), {==})))), ((T.sets.stay(zs, ws, Te.End.vars(), G.Goes(), 0, rz, {==}, je, K.p2.fst(S.Vars.has(zs, G.Goes(), 0), S.Vars.has(zs, G.Again(), 0), zz)), T.sets.stay(zs, ws, Te.End.vars(), G.Again(), 0, rz, {==}, je, K.p2.snd(S.Vars.has(zs, G.Goes(), 0), S.Vars.has(zs, G.Again(), 0), zz))), (placed(more, zs, nx, k, alt, e, rz), (T.sets.stay(zs, ws, Te.End.vars(), Ma.Fp(), alt, rz, {==}, je, T.sets.stay(ps, zs, hv, Ma.Fp(), alt, rp, {==}, jp, v3)), T.sets.stay(zs, ws, Te.End.vars(), Ma.Alt(), fp, rz, {==}, je, T.sets.stay(ps, zs, hv, Ma.Alt(), fp, rp, {==}, jp, v4))))))))))))))

def finish.of(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +e: U32, +alt: U32, +fp: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32, +as: List<&2, S.Entry>, +ys: List<&2, S.Noted>, +m: List<&2, Nt.Wd>, +pp: J.Popped(es, ns, as, ys), +now: Nw.Room.now(m, s, J.Count(own, as, ys)),
  +wr: S.Wrote(S.Cells.mem(cs), m, Con{J.Watch.spot(s), J.Told.spots(es)}), h: Closed(Middle.vars(), own, as, ys, False{}, vs, v, List.append(&2, U32, J.Dropped(es, b), J.Top.words(s)), xl, yl, yh, e, alt, fp, n, ms, two, S.Cells.with(cs, m), s)) -> Turned(own, es, ns, vs, v, xl, e, alt, fp, n, ms, two, cs, s, b):
  (+ws, h1) = h
  (+w, h2) = h1
  (run, h3) = h2
  (tr, h4) = h3
  (js, h5) = h4
  (wt, h6) = h5
  (_, at) = h6
  (ws, (w, (as, (ys, (m, (run, (pp, (tr, (now, (wr, (js, (wt, at))))))))))))

# ps: after the operation, zs: after Top
def finish(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +ps: List<&2, U32>, +xl: U32, +yl: U32, +yh: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32,
  +l: Long(vs), +hd: Reads(vs, v, xs, xl, p, e, alt, fp, g), +mark: Gt.Runs(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v, On(xs, g), v), +code: S.Vars.has(xs, Ma.Code(), J.Goto()), +left: S.Vars.has(On(xs, g), Ma.Left(), k), +again: S.Vars.has(On(xs, g), G.Again(), 0), +yes: {U32.is_ne(g, 0) == True{} : Bool}, +sl: Slot(v, two, alt, e), +lp: Long(ps), +vals: Le.Has.all(Rr.New(xl, yl, yh, e, alt, fp), ps),
  +rm: J.Room(own, es, ns), h: Po.Forgot(own, es, ns, On(xs, g), v, ps, n, ms, two, cs, s, b)) -> Turned(own, es, ns, vs, v, xl, e, alt, fp, n, ms, two, cs, s, b):
  match h:
    case Tuple{+zs, Tuple{+w, Tuple{+as, Tuple{+ys, Tuple{+m, Tuple{+run, Tuple{+pp, Tuple{+tr, Tuple{+now, Tuple{+wr, Tuple{+jz, Tuple{+jp, Tuple{+zz, +wt}}}}}}}}}}}}}:
      finish.of(own, es, ns, vs, v, xl, yl, yh, e, alt, fp, n, ms, two, cs, s, b, as, ys, m, pp, now, wr, close(Middle.vars(), own, as, ys, False{}, vs, v, xs, ps, xl, yl, yh, p, e, alt, fp, k, g, n, ms, two, S.Cells.with(cs, m), s, zs, w, List.append(&2, U32, J.Dropped(es, b), J.Top.words(s)), l, hd, mark, code, left, again, yes, sl, lp, vals, eight(own, es, ns, as, ys, pp, rm), run, tr, Bs.sets.wide(On(xs, g), zs, Po.Pops.vars(), Middle.vars(), {==}, jz), Bs.sets.wide(On(xs, g), zs, Po.Pops.vars(), Middle.vars(), {==}, jz), jp, zz, wt))

def ne(+g: U32, h: {U32.is_eq(g, 0) == False{} : Bool}) -> {U32.is_ne(g, 0) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b), U32.is_eq(g, 0), False{}, h)

# ds, u: after Back
def goes(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32,
  +l: Long(vs), +hd: Reads(vs, v, xs, xl, p, e, alt, fp, g), +mark: Gt.Runs(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v, On(xs, g), v), +re: Jo.Returns(xs, v, xl, xh, yl, yh, q, k), +again: S.Vars.has(vs, G.Again(), 0), +sl: Slot(v, two, alt, e), +rm: J.Room(own, es, ns), quiet: Quiet(Po.First.set(), On(xs, g), v, xl, yl, yh, e, alt, fp),
  h: Po.Pops(own, es, ns, On(xs, g), v, n, ms, two, cs, s, b)) -> Turned(own, es, ns, vs, v, xl, e, alt, fp, n, ms, two, cs, s, b):
  match hd re h:
    case Tuple{Tuple{+head, +jx}, Tuple{Tuple{+hm, +gn}, Tuple{+rd, Tuple{+x1, Tuple{+x2, Tuple{+x3, +x4}}}}}} Tuple{Tuple{+a1, Tuple{+a2, Tuple{_, Tuple{+a4, +a5}}}}, Tuple{Tuple{_, Tuple{+b2, _}}, _}} Tuple{+ds, Tuple{+u, Tuple{+jd, Tuple{+go, Tuple{+tk, Tuple{+bef, Tuple{+wr, next}}}}}}}:
      +y0 = {On(xs, g) : List<&2, U32>}
      +rv = {T.room(vs, l) : Le.Room(vs)}
      +lx = {Jo.long.sets(vs, xs, Head.vars(), l, jx) : Long(xs)}
      +rx = {T.room(xs, lx) : Le.Room(xs)}
      +ly = {Jo.long.sets(xs, y0, [G.Goes()], lx, on(xs, g)) : Long(y0)}
      +ld = {Jo.long.sets(y0, ds, Po.First.set(), ly, jd) : Long(ds)}
      +rd2 = {T.room(ds, ld) : Le.Room(ds)}
      +j = {T.sets.then(xs, y0, ds, [G.Goes()], Po.First.set(), on(xs, g), jd) : J.Sets(xs, ds, List.append(&2, U32, [G.Goes()], Po.First.set()))}
      +js = {List.append(&2, U32, [G.Goes()], Po.First.set()) : List<&2, U32>}
      +asks = {(T.sets.stay(xs, ds, js, Ma.XL(), xl, rx, {==}, j, a2), (T.sets.stay(xs, ds, js, Ma.YL(), yl, rx, {==}, j, a4), (T.sets.stay(xs, ds, js, Ma.YHi(), yh, rx, {==}, j, a5), (T.sets.stay(xs, ds, js, Ma.PD(), p, rx, {==}, j, x1), (T.sets.stay(xs, ds, js, Ma.PE(), e, rx, {==}, j, x2), (T.sets.stay(xs, ds, js, Ma.Alt(), alt, rx, {==}, j, x3), (T.sets.stay(xs, ds, js, Ma.Fp(), fp, rx, {==}, j, x4), Unit{}))))))) : Rr.Asks(ds, xl, yl, yh, p, e, alt, fp)}
      +rdu = {Equal.trans(Maybe<&2, U32>, Me.Read(u, 3, xl), Me.Read(v, 3, xl), Some{p}, T.stay(v, u, Nil{}, J.Dropped(es, b), 3, xl, ({==}, {==}), wr), rd) : {Me.Read(u, 3, xl) == Some{p} : Maybe<&2, U32>}}
      +nw = {Rr.New(xl, yl, yh, e, alt, fp) : Le.Sets()}
      +ps = {Le.Puts(nw, ds) : List<&2, U32>}
      +jn = {(nw, ({==}, ({==}, {==}))) : J.Sets(ds, ps, Po.Goto.vars())}
      finish(own, es, ns, vs, v, xs, ps, xl, yl, yh, p, e, alt, fp, k, g, n, ms, two, cs, s, b, l, hd, mark, a1, T.sets.stay(xs, y0, [G.Goes()], Ma.Left(), k, rx, {==}, on(xs, g), b2),
        T.sets.stay(vs, y0, Begin.vars(), G.Again(), 0, rv, {==}, T.sets.then(vs, xs, y0, Head.vars(), [G.Goes()], jx, on(xs, g)), again), ne(g, gn), sl, Jo.long.sets(ds, ps, Po.Goto.vars(), ld, jn),
        (Le.knows(nw, ds, Ma.Many.var(), 1, rd2, {==}, {==}), (Le.knows(nw, ds, Ma.PD(), e, rd2, {==}, {==}), (Le.knows(nw, ds, Ma.Fp(), alt, rd2, {==}, {==}), (Le.knows(nw, ds, Ma.Alt(), fp, rd2, {==}, {==}), (Le.knows(nw, ds, Ma.To(), alt, rd2, {==}, {==}), (Le.knows(nw, ds, Ma.Next(), U32.add(xl, 1), rd2, {==}, {==}), (Le.knows(nw, ds, Ma.RH(), yh, rd2, {==}, {==}), (Le.knows(nw, ds, Ma.RL(), yl, rd2, {==}, {==}), Unit{})))))))), rm,
        next(ps)(Rr.goes(ds, u, xl, yl, yh, p, e, alt, fp, rd2, asks, rdu, go, quiet(ds)(u)(jd)(go)(tk)(bef)(T.stay(v, u, Nil{}, J.Dropped(es, b), 3, xl, ({==}, {==}), wr)))))

def head.of(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +g: U32, h: Reads(vs, v, xs, xl, p, e, alt, fp, g)) -> Gc.And(J.Runs(Ks.Turn.head(), vs, v, xs, v), J.Sets(vs, xs, Head.vars())):
  (a, _) = h
  a

# the operation in the switch only leaves its mark
def mark(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +g: U32, +rx: Le.Room(xs), hd: Reads(vs, v, xs, xl, p, e, alt, fp, g), re: Jo.Returns(xs, v, xl, xh, yl, yh, q, k)) ->
  Gt.Runs(G.Group.op(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v, On(xs, g), v):
  match hd re:
    case Tuple{_, Tuple{Tuple{+hm, +gn}, _}} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, +a5}}}}, _}:
      +also = {Ma.Join(Ma.Eq(Ma.XH(), G.K(1920)), Ma.Join(Ma.Eq(Ma.Y(), G.V(G.Watch())), Ma.Eq(Ma.Y(), G.K(G.Bottom.bytes())))) : Sh.Exp}
      Tm.marked(Ma.Op.goto_one{}, Ma.Y(), Ma.YH(), also, J.Goto(), J.Goto(), xs, v, g, Me.Bit(J.Jump.is_frame(yh)), Le.there(xs, G.Goes(), rx, {==}), hm, frame(On(xs, g), v, yh, T.sets.stay(xs, On(xs, g), [G.Goes()], Ma.YHi(), yh, rx, {==}, on(xs, g), a5)), gn)

# LEMMA
def turn(+lane: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +x: U32, +p: U32, +e: U32, +alt: U32, +fp: U32, +k: U32, +g: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +cs: S.Cells, +s: S.Space, +b: U32,
  +l: Long(vs), +t: J.Tracks(own, es, ns, False{}, False{}, vs, v, n, ms, two, cs, s), +a: Po.Last(lane, own, es, ns, vs, v, cs, s, yl, b, x), +hd: Reads(vs, v, xs, xl, p, e, alt, fp, g), +re: Jo.Returns(xs, v, xl, xh, yl, yh, q, k), +sl: Slot(v, two, alt, e), quiet: Quiet(Po.First.set(), On(xs, g), v, xl, yl, yh, e, alt, fp)) -> Turned(own, es, ns, vs, v, xl, e, alt, fp, n, ms, two, cs, s, b):
  match a hd re:
    case Tuple{Tuple{+rm, +o2}, Tuple{Tuple{+again, +o3}, +o4}} Tuple{Tuple{+head, +jx}, Tuple{Tuple{+hm, +gn}, +more}} Tuple{Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, +a5}}}}, +rs}:
      +rv = {T.room(vs, l) : Le.Room(vs)}
      +lx = {Jo.long.sets(vs, xs, Head.vars(), l, jx) : Long(xs)}
      +rx = {T.room(xs, lx) : Le.Room(xs)}
      +y0 = {On(xs, g) : List<&2, U32>}
      +jy = {T.sets.then(vs, xs, y0, Head.vars(), [G.Goes()], jx, on(xs, g)) : J.Sets(vs, y0, Begin.vars())}
      +re2 = {((a1, (a2, (a3, (a4, a5)))), rs) : Jo.Returns(xs, v, xl, xh, yl, yh, q, k)}
      goes(own, es, ns, vs, v, xs, xl, xh, yl, yh, q, p, e, alt, fp, k, g, n, ms, two, cs, s, b, l, ((head, jx), ((hm, gn), more)), mark(vs, v, xs, xl, xh, yl, yh, q, k, p, e, alt, fp, g, rx, ((head, jx), ((hm, gn), more)), re2), re2, again, sl, rm, quiet,
        Po.pops(lane, own, es, ns, y0, v, n, ms, two, cs, s, xl, xh, yl, yh, q, k, b, x, Jo.long.sets(vs, y0, Begin.vars(), l, jy), Jo.tracks(own, es, ns, False{}, False{}, vs, y0, Begin.vars(), v, n, ms, two, cs, s, rv, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))), jy, t),
          lasts(lane, own, es, ns, vs, y0, v, cs, s, yl, b, x, rv, jy, ((rm, o2), ((again, o3), o4))), returns(xs, v, g, xl, xh, yl, yh, q, k, rx, re2)))
