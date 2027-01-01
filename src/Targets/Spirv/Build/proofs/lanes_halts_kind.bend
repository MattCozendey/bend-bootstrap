# The kind halts
# ==============
#
# The turn is a jump to a function that is known, and a stop is due behind it. LEMMA is.halts: what the kind says of the instruction: one of the three jumps, with no call of the machine open (Safe), and Due behind the operation.
# LEMMA sure: Heads.law of ./lanes_behind_goes.bend for the kind.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_fetched.bend as Fe
import ./lanes_behind_firm.bend as Fm
import ./lanes_behind_goes.bend as Go
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_lead.bend as Ld
import ./lanes_block.bend as Bl
import ./lanes_bulk.bend as Blk
import ./lanes_holds.bend as H
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_step.bend as St
import ./lanes_kinds.bend as Kd
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_next_means.bend as Me2
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_quits_saves.bend as Qs
import ./lanes_saves_on.bend as So
import ./lanes_sprung.bend as Sp
import ./lanes_state.bend as S
import ./lanes_turn_last.bend as Tl
import ./lanes_words.bend as Lw
import ./lanes_behind_leads.bend as Bls
import ./lanes_firm_facts.bend as Ff
import ./lanes_firm_turn.bend as Ft
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/proofs/names.bend as Nm
import ../../Shader/impl.bend as Sh

def Is(d: L.Deed) -> Bool:
  match d:
    case L.Deed.halts{}:
      True{}
    case _:
      False{}

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Of(d: L.Deed) -> Data:
  {Is(d) == True{} : Bool}

def Not(d: L.Deed) -> Data:
  {Is(d) == False{} : Bool}

def both(-A: Data, +d: L.Deed, a: Of(d), b: Not(d)) -> A:
  K.ft(A, Equal.trans(Bool, True{}, Is(d), False{}, Equal.sym(Bool, Is(d), True{}, a), b))

def not.pick(b: Bool, +a: L.Deed, +c: L.Deed, x: Not(a), y: Not(c)) -> Not(L.Deed.pick(b, a, c)):
  match b:
    case True{}:
      x
    case False{}:
      y

def first(b: Bool, +a: L.Deed, +c: L.Deed, h: Of(L.Deed.pick(b, a, c)), n: Not(c)) -> Gc.And(Yes(b), Of(a)):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      both(Gc.And(Yes(False{}), Of(a)), c, h, n)

def second(b: Bool, +a: L.Deed, +c: L.Deed, h: Of(L.Deed.pick(b, a, c)), n: Not(a)) -> Of(c):
  match b:
    case True{}:
      both(Of(c), a, h, n)
    case False{}:
      h

# The other kinds behind a jump
# -----------------------------

def beside.not(+n: U32, +y: Me.St) -> Not(Kd.Beside(n, y)):
  not.pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{})), {==},
    not.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}), {==}, not.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}, {==}, {==})))

def owns.not(+n: U32, +x: Me.St) -> Not(Kd.Owns(n, x)):
  not.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}, {==}, {==})

def given.not(+n: U32, +x: Me.St) -> Not(Kd.Given(n, x)):
  not.pick(Kd.Joins(n, x), L.Deed.skips{}, L.Deed.pick(Kd.Watched(n, x), L.Deed.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{})), L.Deed.calls{}), {==},
    not.pick(Kd.Watched(n, x), L.Deed.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{})), L.Deed.calls{},
      not.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{}), {==}, not.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{}, owns.not(n, x), {==})), {==}))

def frame.not(+n: U32, +x: Me.St, +y: Me.St) -> Not(L.Deed.frame(n, x, y)):
  not.pick(Kd.Return(n, x), Kd.Given(n, x), Kd.Called(n, x, y), given.not(n, x), not.pick(Kd.Joins(n, x), Kd.Beside(n, y), L.Deed.notes{}, beside.not(n, y), {==}))

def jump.not(+n: U32, +x: Me.St, +y: Me.St) -> Not(L.Deed.jump(n, x, y)):
  not.pick(Kd.Collected(n, x), L.Deed.collected{}, L.Deed.pick(Kd.Last(n, x), L.Deed.last{}, L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{})), {==},
    not.pick(Kd.Last(n, x), L.Deed.last{}, L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}), {==}, not.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}, frame.not(n, x, y), {==})))

def rest.not(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St) -> Not(Kd.Rest1(n, x, y, z)):
  not.pick(Kd.Soon(n, z), Kd.Shows(n, z), Kd.Rest2(n, x, y), not.pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}, {==}, {==}), not.pick(Kd.Learns(n, y), L.Deed.learns{}, Kd.Rest3(n, x, y), {==}, not.pick(Kd.Late(n, x, y), L.Deed.lates{}, L.Deed.jump(n, x, y), {==}, jump.not(n, x, y))))

def news.not(+n: U32, +x: Me.St) -> Not(Kd.News(n, x)):
  not.pick(Kd.New(n, x), L.Deed.pushes{}, Kd.Bulks(n, x), {==}, not.pick(Kd.Is.op(Ma.Op.go{}, n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, Kd.Flats(n, x), {==},
    not.pick(Kd.Is.op(Ma.Op.flat_get{}, n, x) || Kd.Is.op(Ma.Op.flat_set{}, n, x), L.Deed.arrays{}, Kd.Hosts(n, x), {==},
      not.pick(Kd.Is.op(Ma.Op.host{}, n, x), Kd.Again(n, x), Kd.Ends(n, x), not.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}, {==}, {==}),
        not.pick(Kd.Is.op(Ma.Op.return{}, n, x), L.Deed.returns{}, L.Deed.plain{}, {==}, {==})))))

# What the kind says
# ------------------

# y: after the operation of the jump
def Halts(+n: U32, +y: Me.St) -> Data:
  Gc.And(Yes(L.Is(G.V(G.Goes()), n, y)), Gc.And(Yes(L.Is(G.Safe(), n, y)), Yes(Kd.Due(n, Kd.Done(n, y)))))

def marked2(+n: U32, +y: Me.St, h: Gc.And(Yes(L.Is(G.Safe(), n, y)), Of(L.Deed.after(n, Kd.Keys(n, y), Kd.Before(n, y), Kd.Done(n, y))))) -> Gc.And(Yes(L.Is(G.Safe(), n, y)), Yes(Kd.Due(n, Kd.Done(n, y)))):
  (a, b) = h
  (a, K.p2.fst(Yes(Kd.Due(n, Kd.Done(n, y))), Of(L.Deed.halts{}), first(Kd.Due(n, Kd.Done(n, y)), L.Deed.halts{}, Kd.Rest1(n, Kd.Keys(n, y), Kd.Before(n, y), Kd.Done(n, y)), b, rest.not(n, Kd.Keys(n, y), Kd.Before(n, y), Kd.Done(n, y)))))

def marked1(+n: U32, +y: Me.St, h: Gc.And(Yes(L.Is(G.V(G.Goes()), n, y)), Of(L.Deed.jumps(n, y)))) -> Halts(n, y):
  (a, b) = h
  (a, marked2(n, y, first(L.Is(G.Safe(), n, y), L.Deed.after(n, Kd.Keys(n, y), Kd.Before(n, y), Kd.Done(n, y)), L.Deed.inner{}, b, {==})))

def marked(+n: U32, +y: Me.St, h: Of(L.Deed.marked(n, y))) -> Halts(n, y):
  marked1(n, y, first(L.Is(G.V(G.Goes()), n, y), L.Deed.jumps(n, y), L.Deed.plain{}, h, {==}))

def By(o: Ma.Op, +n: U32, +x: Me.St) -> Data:
  Gc.And(Yes(Kd.Is.op(o, n, x)), Halts(n, Kd.Op(o, n, x)))

# x: after the head
def Jumps(+n: U32, +x: Me.St) -> Data:
  Gc.Alt(By(Ma.Op.jump_one{}, n, x), Gc.Alt(By(Ma.Op.jump_two{}, n, x), By(Ma.Op.goto_one{}, n, x)))

def one(b: Bool, +o: Ma.Op, +n: U32, +x: Me.St, +c: L.Deed, +e: {Kd.Is.op(o, n, x) == b : Bool}, h: Of(L.Deed.pick(b, L.Deed.marked(n, Kd.Op(o, n, x)), c))) -> Gc.Alt(By(o, n, x), Of(c)):
  match b:
    case True{}:
      Inl{(e, marked(n, Kd.Op(o, n, x), h))}
    case False{}:
      Inr{h}

def tos(+n: U32, +x: Me.St, h: Gc.Alt(By(Ma.Op.goto_one{}, n, x), Of(Kd.News(n, x)))) -> By(Ma.Op.goto_one{}, n, x):
  match h:
    case Inl{a}:
      a
    case Inr{b}:
      both(By(Ma.Op.goto_one{}, n, x), Kd.News(n, x), b, news.not(n, x))

def twos(+n: U32, +x: Me.St, h: Gc.Alt(By(Ma.Op.jump_two{}, n, x), Of(Kd.Tos(n, x)))) -> Gc.Alt(By(Ma.Op.jump_two{}, n, x), By(Ma.Op.goto_one{}, n, x)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{tos(n, x, one(Kd.Is.op(Ma.Op.goto_one{}, n, x), Ma.Op.goto_one{}, n, x, Kd.News(n, x), {==}, b))}

def ones(+n: U32, +x: Me.St, h: Gc.Alt(By(Ma.Op.jump_one{}, n, x), Of(Kd.Twos(n, x)))) -> Jumps(n, x):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{twos(n, x, one(Kd.Is.op(Ma.Op.jump_two{}, n, x), Ma.Op.jump_two{}, n, x, Kd.Tos(n, x), {==}, b))}

def jumps(+n: U32, +x: Me.St, h: Of(L.Deed.op(n, x))) -> Jumps(n, x):
  ones(n, x, one(Kd.Is.op(Ma.Op.jump_one{}, n, x), Ma.Op.jump_one{}, n, x, Kd.Twos(n, x), {==}, h))

def ran(+n: U32, +x: Me.St, m: Maybe<&2, Me.St>, h: Of(L.Deed.ran(n, m))) -> Gc.And(Jumps(n, L.From(m, x)), Hp.Ex(Me.St, y => {m == Some{y} : Maybe<&2, Me.St>})):
  match m:
    case None{}:
      both(Gc.And(Jumps(n, x), Hp.Ex(Me.St, y => {None{} == Some{y} : Maybe<&2, Me.St>})), L.Deed.plain{}, h, {==})
    case Some{+y}:
      (jumps(n, y, h), (y, {==}))

# LEMMA. x: where the turn begins
def is.halts(+n: U32, +x: Me.St, +e: {L.Deed.of(n, x) == L.Deed.halts{} : L.Deed}) -> Gc.And(Jumps(n, Kd.Fetched(n, x)), Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, x) == Some{y} : Maybe<&2, Me.St>})):
  ran(n, x, L.Does(L.Fetch.code(), n, x), second(Kd.Fails(n, x), L.Deed.fails{}, L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), (%Equal.sym(L.Deed, L.Deed.of(n, x), L.Deed.halts{}, e) : Of(_); {==}), {==}))

# The head of the turn
# --------------------

def safe.by(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +ws: {Nm.Never(G.Group.op(o), Ma.Sp()) == True{} : Bool}, h: By(o, n, x)) -> L.Var(x, Ma.Sp(), 1):
  match h:
    case Tuple{_, Tuple{_, Tuple{+sa, _}}}:
      Ff.safe(o, n, x, l, ws, sa)

def safe(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Jumps(n, x)) -> L.Var(x, Ma.Sp(), 1):
  match h:
    case Inl{m}:
      safe.by(Ma.Op.jump_one{}, n, x, l, {==}, m)
    case Inr{Inl{m}}:
      safe.by(Ma.Op.jump_two{}, n, x, l, {==}, m)
    case Inr{Inr{m}}:
      safe.by(Ma.Op.goto_one{}, n, x, l, {==}, m)

# Firms of ./lanes_firm_turn.bend, but for Join
def Firms(+n: U32, +x: Me.St) -> Data:
  Gc.And(Yes(L.Is(N.Sure(), n, Kd.Fetched(n, x))), Gc.And(L.Var(Kd.Fetched(n, x), Ma.Sp(), 1), Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, x) == Some{y} : Maybe<&2, Me.St>})))

def firms(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Fm.Deeds(L.Deed.halts{}, n, x)) -> Firms(n, x):
  (+e, +f) = h
  +i = is.halts(n, x, e)
  (K.p2.fst(Yes(L.Is(N.Sure(), n, Kd.Fetched(n, x))), Yes(Ft.Framed(n, Kd.Keys(n, Kd.Fetched(n, x)))), Ft.halves(n, x, f)),
    (safe(n, Kd.Fetched(n, x), Tl.len(L.Fetch.code(), n, x, l), K.p2.fst(Jumps(n, Kd.Fetched(n, x)), Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, x) == Some{y} : Maybe<&2, Me.St>}), i)), K.p2.snd(Jumps(n, Kd.Fetched(n, x)), Hp.Ex(Me.St, y => {L.Does(L.Fetch.code(), n, x) == Some{y} : Maybe<&2, Me.St>}), i)))

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def heads.in(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +full: Gt.Full(vm), +ln: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +xs: Vs(), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v), fa: Firms(n, Me.St{Gt.Lane.vars(vm, more), bs})) -> Hp.Ex(U32, x1 => Ld.Heads(v, vm, xs, x1)):
  (+su, (+sp, _)) = fa
  Ff.heads(n, vm, more, v, bs, start, size, xs, full, ln, se, hd, sp, su)

def heads.of(+n: U32, +vs: Vs(), +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +e: {vs == Gt.Lane.vars(vm, more) : Vs()}, +full: Gt.Full(vm), +ln: {List.length(&2, U32, vs) == 88n : Nat}, +se: V.Sees(vs, v, bs, start, size), +fa: Firms(n, Me.St{vs, bs}), +xs: Vs(), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v)) -> Hp.Ex(U32, x1 => Ld.Heads(v, vm, xs, x1)):
  heads.in(n, vm, more, v, bs, start, size, full, (%e : Tl.Long(Me.St{_, bs}); ln), (%e : V.Sees(_, v, bs, start, size); se), xs, hd, (%e : Firms(n, Me.St{_, bs}); fa))

def sure.of(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +fa: Firms(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), ln: Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), +xs: Vs(), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, Blk.Of.machine(vs), Qs.At(l, two, bs), xs, Qs.At(l, two, bs))) -> Hp.Ex(U32, x1 => Ld.Heads(Qs.At(l, two, bs), Blk.Of.machine(vs), xs, x1)):
  match ln:
    case Tuple{Tuple{Tuple{+e, +f}, +len}, Tuple{Tuple{Tuple{+se, _}, _}, _}}:
      heads.of(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), vs, Blk.Of.machine(vs), Blk.Of.lane(vs), Qs.At(l, two, bs), bs, Ko.Start(l, two), Ko.Size(two), e, f, len, se, fa, xs, hd)

def heads.at(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +dp: Fm.Deeds(L.Deed.halts{}, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), +xs: Vs(), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, Blk.Of.machine(vs), Qs.At(l, two, bs), xs, Qs.At(l, two, bs))) -> Hp.Ex(U32, x1 => Ld.Heads(Qs.At(l, two, bs), Blk.Of.machine(vs), xs, x1)):
  +ln = {Go.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr) : Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u)}
  +lg = {Bls.long.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, ln) : Tl.Long(Me.St{vs, bs})}
  +fa = {firms(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}, lg, dp) : Firms(L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs})}
  sure.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, fa, ln, xs, hd)

# LEMMA
def sure() -> Go.Heads.law(L.Deed.halts{}):
  bl => nu => y => top => two => mk => q => s0 => r => e0 => wd => d => l => w0 => most => a0 => j0 => b0 => i => m1 => shown => notes => ss => s => vs => bs => u => tx => ty => sd => ck => own => c => es => k => z => b => m0 => ks => hs => ns => ys => j => zh => wh => t => last => gr => _ => _ => _ => dq => xs => hd => heads.at(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr, dq, xs, hd)
