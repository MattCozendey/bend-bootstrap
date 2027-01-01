# No late value is there before a turn that comes back to a join
# --------------------------------------------------------------
# Before a jump to a known function, Late looks for a late value: with one the turn is of the kind lates. So at a turn of the kind joins Late.var is 0. Runs.law of ./lanes_behind_slot.bend says that Late runs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/names.bend as Nm
import ./lanes_behind_empty.bend as Em
import ./lanes_behind_low.bend as Lo
import ./lanes_behind_slot.bend as Bs
import ./lanes_joins.bend as Jo
import ./lanes_jumps.bend as J
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_no_puts.bend as Np
import ./lanes_on_view.bend as V
import ./lanes_puts_late.bend as Pl
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_steps_known.bend as Kn
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(+b: Bool) -> Data:
  {b == True{} : Bool}

# behind the marks of the jump
def Mark(+n: U32, +x: Me.St) -> Me.St:
  Kd.Op(Vd.To(), n, x)

# a variable that the marks leave
def got(+n: U32, +x: Me.St, +i: U32, +l: Tl.Long(x), +ok: Le.Yes(Le.Ok(i)), +w: Yes(Nm.Never(G.Group.op(Vd.To()), i))) -> S.Vars.has(C.St.vs(Mark(n, x)), i, Vd.D(x, i)):
  %Vd.stay(G.Group.op(Vd.To()), n, x, i, w) : S.Vars.has(C.St.vs(Mark(n, x)), i, _)
  Tl.has(Mark(n, x), i, Vd.len.op(Vd.To(), n, x, l), ok)

# the same from the start of the pass
def kept(+n: U32, +x: Me.St, +i: U32, +w1: Yes(Nm.Never(L.Fetch.code(), i)), +w2: Yes(Nm.Never(G.Group.op(Vd.To()), i))) -> {Me.At(U32, C.St.vs(Mark(n, Kd.Fetched(n, x))), i, 0) == Me.At(U32, C.St.vs(x), i, 0) : Mu()}:
  +x1 = Kd.Fetched(n, x)
  Equal.trans(Mu(), Me.At(U32, C.St.vs(Mark(n, x1)), i, 0), Me.At(U32, C.St.vs(x1), i, 0), Me.At(U32, C.St.vs(x), i, 0), Tl.keeps(G.Group.op(Vd.To()), n, x1, i, w2), Tl.keeps(L.Fetch.code(), n, x, i, w1))

def had(+n: U32, +x: Me.St, +i: U32, +a: U32, +e: {Me.At(U32, C.St.vs(Mark(n, Kd.Fetched(n, x))), i, 0) == Me.At(U32, C.St.vs(x), i, 0) : Mu()}, h: L.Var(x, i, a)) -> S.Vars.has(C.St.vs(Mark(n, Kd.Fetched(n, x))), i, a):
  Equal.trans(Mu(), Me.At(U32, C.St.vs(Mark(n, Kd.Fetched(n, x))), i, 0), Me.At(U32, C.St.vs(x), i, 0), Some{a}, e, h)

# Back, at the join that the lane waits for
# -----------------------------------------

def Joined(+xl: U32, +yl: U32, +yh: U32) -> Le.Sets():
  Con{Le.Known{G.Join(), 1}, Pl.Found(xl, yl, yh)}

def none.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +r: Le.Room(vs), +hj: S.Vars.has(vs, G.Join(), 0)) -> Kn.Does(Pl.Sl(Pl.Then(G.Back())), Pl.At(n, Pl.Found(xl, yl, yh), vs, bs), Pl.At(n, Pl.Found(xl, yl, yh), vs, bs)):
  +c = {Pl.At(n, Pl.Found(xl, yl, yh), vs, bs) : Kn.At}
  Kn.ask(False{}, G.V(G.Join()), Pl.Sl(Pl.Then(Pl.Then(G.Back()))), Ma.End(), c, 0, c, (r, ({==}, Unit{})), hj, {==}, {==})

def Hits() -> Sh.Code:
  Pl.Then(Pl.More(G.Back()))

def hit(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +r: Le.Room(vs), +hw: S.Vars.has(vs, G.Watch(), yl), +hp: S.Vars.has(vs, G.Phase(), 1)) -> Kn.Does(Pl.Sl(Pl.More(G.Back())), Pl.At(n, Pl.Found(xl, yl, yh), vs, bs), Pl.At(n, Joined(xl, yl, yh), vs, bs)):
  +c = {Pl.At(n, Pl.Found(xl, yl, yh), vs, bs) : Kn.At}
  +z = {Pl.At(n, Joined(xl, yl, yh), vs, bs) : Kn.At}
  Kn.ask(True{}, Pl.Cond(Pl.More(G.Back())), Pl.Sl(Hits()), Ma.End(), c, 1, z, (r, ({==}, Unit{})), Kn.op(c, Sh.Bin.eq{}, G.V(G.KL()), G.V(G.Watch()), yl, yl, 1, {==}, hw, Pl.one.eq(yl)), {==},
    Kn.ask(True{}, Pl.Cond(Hits()), Pl.Sl(Pl.Then(Hits())), Pl.Sl(Pl.Else(Hits())), c, 1, z, (r, ({==}, Unit{})), Kn.op(c, Sh.Bin.eq{}, G.V(G.Phase()), Ma.K(1), 1, 1, 1, hp, {==}, {==}), {==},
      Kn.set(c, G.Join(), Ma.K(1), Ma.End(), 1, z, (r, ({==}, Unit{})), {==}, {==})))

def back(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +r: Le.Room(vs), +hj: S.Vars.has(vs, G.Join(), 0), +hw: S.Vars.has(vs, G.Watch(), yl), +hp: S.Vars.has(vs, G.Phase(), 1)) -> Kn.Does(Pl.Sl(G.Back()), Pl.At(n, Pl.Found(xl, yl, yh), vs, bs), Pl.At(n, Nil{}, Le.Puts(Joined(xl, yl, yh), vs), bs)):
  Kn.seq(Pl.Sl(Pl.Then(G.Back())), Pl.Sl(Pl.More(G.Back())), n, vs, bs, Pl.Found(xl, yl, yh), Nil{}, Pl.Found(xl, yl, yh), Nil{}, Pl.At(n, Joined(xl, yl, yh), vs, bs), none.of(n, vs, bs, xl, yl, yh, r, hj), hit(n, vs, bs, xl, yl, yh, r, hw, hp))

# The late value
# --------------

def bit(+n: U32, +x: Me.St, +b: Bool, +l: Tl.Long(x), h: L.Var(x, G.Late.var(), Me.Bit(b))) -> {L.Is(G.V(G.Late.var()), n, x) == b : Bool}:
  Vd.bit(G.V(G.Late.var()), n, x, b, l, h)

# Late begins with 0 there, and puts nothing else
def late.end(+n: U32, +ds: Vs(), +bs: Mm.Buffers, +zs: Vs(), +zb: Mm.Buffers, +r: Le.Room(ds), +e: {L.Does(G.Late(), n, Me.St{ds, bs}) == Some{Me.St{zs, zb}} : Maybe<&2, Me.St>}) -> S.Vars.has(zs, G.Late.var(), 0):
  +y = {Me.St{Me.With(U32, ds, G.Late.var(), 0, 0), bs} : Me.St}
  +e2 = {Equal.trans(Maybe<&2, Me.St>, L.Does(Pl.Nxt(G.Late()), n, y), L.Does(G.Late(), n, Me.St{ds, bs}), Some{Me.St{zs, zb}}, Equal.sym(Maybe<&2, Me.St>, L.Does(G.Late(), n, Me.St{ds, bs}), L.Does(Pl.Nxt(G.Late()), n, y), Vd.set(G.Late.var(), G.K(0), Pl.Nxt(G.Late()), n, ds, bs, 0, {==})), e) : {L.Does(Pl.Nxt(G.Late()), n, y) == Some{Me.St{zs, zb}} : Maybe<&2, Me.St>}}
  Equal.trans(Mu(), Me.At(U32, zs, G.Late.var(), 0), Me.At(U32, C.St.vs(y), G.Late.var(), 0), Some{0}, (%V.from(Pl.Nxt(G.Late()), n, y, Me.St{zs, zb}, y, e2) : {Me.At(U32, C.St.vs(_), G.Late.var(), 0) == Me.At(U32, C.St.vs(y), G.Late.var(), 0) : Mu()}; Tl.keeps(Pl.Nxt(G.Late()), n, y, G.Late.var(), {==})),
    Le.knows([Le.Known{G.Late.var(), 0}], ds, G.Late.var(), 0, r, {==}, {==}))

# behind the code before the jump
def quiet.not(-X: Type, +n: U32, +y: Me.St, +zs: Vs(), +zb: Mm.Buffers, +ly: Tl.Long(y), +la: L.Var(y, G.Late.var(), 1), +e: {L.Does(L.Before.code(), n, y) == Some{Me.St{zs, zb}} : Maybe<&2, Me.St>}, +lz: S.Vars.has(zs, G.Late.var(), 0), q: {Kd.Late(n, Kd.Keys(n, y), Kd.Before(n, y)) == False{} : Bool}) -> X:
  +k = Kd.Keys(n, y)
  +lk = {Equal.trans(Mu(), Me.At(U32, C.St.vs(k), G.Late.var(), 0), Me.At(U32, C.St.vs(y), G.Late.var(), 0), Some{1}, Tl.keeps(L.Keys.code(), n, y, G.Late.var(), {==}), la) : L.Var(k, G.Late.var(), 1)}
  +b = {V.from(L.Before.code(), n, y, Me.St{zs, zb}, y, e) : {Kd.Before(n, y) == Me.St{zs, zb} : Me.St}}
  +i1 = {bit(n, k, True{}, Tl.len(L.Keys.code(), n, y, ly), lk) : {L.Is(G.V(G.Late.var()), n, k) == True{} : Bool}}
  +i2 = {bit(n, Kd.Before(n, y), False{}, Tl.len(L.Before.code(), n, y, ly), (%Equal.sym(Me.St, Kd.Before(n, y), Me.St{zs, zb}, b) : L.Var(_, G.Late.var(), 0); lz)) : {L.Is(G.V(G.Late.var()), n, Kd.Before(n, y)) == False{} : Bool}}
  K.ft(X, (%i2 : {True{} && Bool.not(_) == False{} : Bool}; (%i1 : {_ && Bool.not(L.Is(G.V(G.Late.var()), n, Kd.Before(n, y))) == False{} : Bool}; q)))

def Fetched.ok(+i: U32) -> Bool:
  Nm.Never(L.Fetch.code(), i) && Nm.Never(G.Group.op(Vd.To()), i)

def keep(+n: U32, +x: Me.St, +i: U32, +w: Yes(Fetched.ok(i))) -> {Me.At(U32, C.St.vs(Mark(n, Kd.Fetched(n, x))), i, 0) == Me.At(U32, C.St.vs(x), i, 0) : Mu()}:
  kept(n, x, i, K.and.l(Nm.Never(L.Fetch.code(), i), Nm.Never(G.Group.op(Vd.To()), i), w), K.and.r(Nm.Never(L.Fetch.code(), i), Nm.Never(G.Group.op(Vd.To()), i), w))

# The frame and the buffers stay at the marks
# -------------------------------------------
# With a mark the jump itself does not run

def Ms() -> Data:
  Maybe<&2, Me.St>

def Mine() -> Sh.Code:
  G.Group.op(Vd.To())

def Flags() -> Sh.Code:
  Pl.Then(Pl.Nxt(Mine()))

def Leap() -> Sh.Code:
  Pl.More(Pl.Nxt(Mine()))

def Stood(+m: Ms(), +x: Me.St) -> Data:
  Gc.And({Me.At(U32, C.St.vs(L.From(m, x)), Ma.Fp(), 0) == Me.At(U32, C.St.vs(x), Ma.Fp(), 0) : Mu()}, {C.St.bs(L.From(m, x)) == C.St.bs(x) : Mm.Buffers})

def Marks(+n: U32, +m: Ms(), +x: Me.St) -> Data:
  {L.Is(G.V(G.Goes()), n, L.From(m, x)) == True{} : Bool}

def then.end(m: Ms()) -> {Me.St.then(m, ws => ds => Some{Me.St{ws, ds}}) == m : Ms()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

# the jump itself
def leap.runs(+n: U32, +ss: Vs(), +sb: Mm.Buffers, +g: U32, +ev: Kn.Ev(Pl.At(n, Nil{}, ss, sb), Pl.Cond(Leap()), Me.Bit(U32.is_eq(g, 0))), +q: {U32.is_eq(g, 0) == True{} : Bool}) -> {L.Does(Leap(), n, Me.St{ss, sb}) == L.Does(Pl.Then(Leap()), n, Me.St{ss, sb}) : Ms()}:
  +A = L.Does(Pl.Then(Leap()), n, Me.St{ss, sb})
  +ev1 = {(%q : {Vd.On(Pl.Cond(Leap()), n, Me.St{ss, sb}) == Some{Me.Bit(_)} : Mu()}; ev) : {Vd.On(Pl.Cond(Leap()), n, Me.St{ss, sb}) == Some{1} : Mu()}}
  %Equal.sym(Mu(), Vd.On(Pl.Cond(Leap()), n, Me.St{ss, sb}), Some{1}, ev1) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Ms(), U32.is_ne(x, 0), A, Some{Me.St{ss, sb}}), ws => cs => Some{Me.St{ws, cs}})) == A : Ms()}
  then.end(A)

# the mark is 0: the jump runs, and the mark stays 0
def leap.ran(m: Ms(), +n: U32, +x: Me.St, +s: Me.St, +ls: Tl.Long(s), +e: {L.Does(Pl.Then(Leap()), n, s) == m : Ms()}, +g: L.Var(s, G.Goes(), 0), h: Marks(n, m, x)) -> Stood(m, x):
  match m e h:
    case None{} _ _:
      ({==}, {==})
    case Some{+y} +e +h:
      +b = {V.from(Pl.Then(Leap()), n, s, y, s, e) : {L.From(L.Does(Pl.Then(Leap()), n, s), s) == y : Me.St}}
      +ly = {(%b : Tl.Long(_); Tl.len(Pl.Then(Leap()), n, s, ls)) : Tl.Long(y)}
      +gy = {(%b : L.Var(_, G.Goes(), 0); Equal.trans(Mu(), Me.At(U32, C.St.vs(L.From(L.Does(Pl.Then(Leap()), n, s), s)), G.Goes(), 0), Me.At(U32, C.St.vs(s), G.Goes(), 0), Some{0}, Tl.keeps(Pl.Then(Leap()), n, s, G.Goes(), {==}), g)) : L.Var(y, G.Goes(), 0)}
      K.ff(Stood(Some{y}, x), (%Vd.bit(G.V(G.Goes()), n, y, False{}, ly, gy) : {_ == True{} : Bool}; h))

def leap.ev(+n: U32, +ss: Vs(), +sb: Mm.Buffers, +g: U32, +hg: S.Vars.has(ss, G.Goes(), g)) -> Kn.Ev(Pl.At(n, Nil{}, ss, sb), Pl.Cond(Leap()), Me.Bit(U32.is_eq(g, 0))):
  Kn.op(Pl.At(n, Nil{}, ss, sb), Sh.Bin.eq{}, G.V(G.Goes()), Ma.K(0), g, 0, Me.Bit(U32.is_eq(g, 0)), hg, {==}, {==})

def leap.in(b: Bool, +n: U32, +x: Me.St, +ss: Vs(), +sb: Mm.Buffers, +ls: Tl.Long(Me.St{ss, sb}), +g: U32, +hg: S.Vars.has(ss, G.Goes(), g), +q: {U32.is_eq(g, 0) == b : Bool}, +f: {Me.At(U32, ss, Ma.Fp(), 0) == Me.At(U32, C.St.vs(x), Ma.Fp(), 0) : Mu()}, +w: {sb == C.St.bs(x) : Mm.Buffers}, h: Marks(n, L.Does(Leap(), n, Me.St{ss, sb}), x)) -> Stood(L.Does(Leap(), n, Me.St{ss, sb}), x):
  match b q h:
    case False{} +q _:
      %Equal.sym(Ms(), L.Does(Leap(), n, Me.St{ss, sb}), Some{Me.St{ss, sb}}, Kn.ask(False{}, Pl.Cond(Leap()), Pl.Sl(Pl.Then(Leap())), Ma.End(), Pl.At(n, Nil{}, ss, sb), Me.Bit(U32.is_eq(g, 0)), Pl.At(n, Nil{}, ss, sb), (T.room(ss, ls), ({==}, Unit{})), leap.ev(n, ss, sb, g, hg), (%Equal.sym(Bool, U32.is_eq(g, 0), False{}, q) : {U32.is_ne(Me.Bit(_), 0) == False{} : Bool}; {==}), {==})) : Stood(_, x)
      (f, w)
    case True{} +q h:
      +t = {leap.runs(n, ss, sb, g, leap.ev(n, ss, sb, g, hg), q) : {L.Does(Leap(), n, Me.St{ss, sb}) == L.Does(Pl.Then(Leap()), n, Me.St{ss, sb}) : Ms()}}
      %Equal.sym(Ms(), L.Does(Leap(), n, Me.St{ss, sb}), L.Does(Pl.Then(Leap()), n, Me.St{ss, sb}), t) : Stood(_, x)
      leap.ran(L.Does(Pl.Then(Leap()), n, Me.St{ss, sb}), n, x, Me.St{ss, sb}, ls, {==}, (%Q.eq.of(g, 0, q) : S.Vars.has(ss, G.Goes(), _); hg), (%t : Marks(n, _, x); h))

# behind the flags
def flags.ran(m: Ms(), +n: U32, +x: Me.St, +ss: Vs(), +sb: Mm.Buffers, +ls: Tl.Long(Me.St{ss, sb}), +f: {Me.At(U32, ss, Ma.Fp(), 0) == Me.At(U32, C.St.vs(x), Ma.Fp(), 0) : Mu()}, +w: {sb == C.St.bs(x) : Mm.Buffers}, +e: {L.Does(Flags(), n, Me.St{ss, sb}) == m : Ms()}, h: Marks(n, Me.St.then(m, ws => ds => L.Does(Leap(), n, Me.St{ws, ds})), x)) -> Stood(Me.St.then(m, ws => ds => L.Does(Leap(), n, Me.St{ws, ds})), x):
  match m e h:
    case None{} _ _:
      ({==}, {==})
    case Some{Me.St{+ws, +ds}} +e h:
      +s = {Me.St{ss, sb} : Me.St}
      +b = {V.from(Flags(), n, s, Me.St{ws, ds}, s, e) : {L.From(L.Does(Flags(), n, s), s) == Me.St{ws, ds} : Me.St}}
      +lw = {(%b : Tl.Long(_); Tl.len(Flags(), n, s, ls)) : Tl.Long(Me.St{ws, ds})}
      leap.in(U32.is_eq(T.D(ws, G.Goes()), 0), n, x, ws, ds, lw, T.D(ws, G.Goes()), T.held(ws, G.Goes(), T.room(ws, lw), {==}), {==},
        (%b : {Me.At(U32, C.St.vs(_), Ma.Fp(), 0) == Me.At(U32, C.St.vs(x), Ma.Fp(), 0) : Mu()}; Equal.trans(Mu(), Me.At(U32, C.St.vs(L.From(L.Does(Flags(), n, s), s)), Ma.Fp(), 0), Me.At(U32, ss, Ma.Fp(), 0), Me.At(U32, C.St.vs(x), Ma.Fp(), 0), Tl.keeps(Flags(), n, s, Ma.Fp(), {==}), f)), Equal.trans(Mm.Buffers, ds, sb, C.St.bs(x), Np.does(Flags(), n, s, Me.St{ws, ds}, {==}, e), w), h)

def mine.ran(m: Mu(), +n: U32, +vs: Vs(), +bs: Mm.Buffers, +l: Tl.Long(Me.St{vs, bs}), h: Marks(n, Maybe.bind(&2, U32, Me.St, m, g => L.Does(Pl.Nxt(Mine()), n, Me.St{Me.With(U32, vs, G.Goes(), 0, g), bs})), Me.St{vs, bs})) -> Stood(Maybe.bind(&2, U32, Me.St, m, g => L.Does(Pl.Nxt(Mine()), n, Me.St{Me.With(U32, vs, G.Goes(), 0, g), bs})), Me.St{vs, bs}):
  match m h:
    case None{} _:
      ({==}, {==})
    case Some{+g} h:
      +ss = {Le.Puts([Le.Known{G.Goes(), g}], vs) : Vs()}
      +ls = {Jo.long.sets(vs, ss, [G.Goes()], l, ([Le.Known{G.Goes(), g}], ({==}, ({==}, {==})))) : Tl.Long(Me.St{ss, bs})}
      flags.ran(L.Does(Flags(), n, Me.St{ss, bs}), n, Me.St{vs, bs}, ss, bs, ls, Le.with.other(vs, G.Goes(), Ma.Fp(), 0, g, {==}), {==}, {==}, h)

def fp.at(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +l: Tl.Long(Me.St{vs, bs}), h: {L.Is(G.V(G.Goes()), n, Mark(n, Me.St{vs, bs})) == True{} : Bool}) -> Stood(Maybe.bind(&2, U32, Me.St, Vd.On(Pl.Val(Mine()), n, Me.St{vs, bs}), g => L.Does(Pl.Nxt(Mine()), n, Me.St{Me.With(U32, vs, G.Goes(), 0, g), bs})), Me.St{vs, bs}):
  mine.ran(Vd.On(Pl.Val(Mine()), n, Me.St{vs, bs}), n, vs, bs, l, h)

# LEMMA
def fp.stays(+n: U32, x: Me.St, +l: Tl.Long(x), h: {L.Is(G.V(G.Goes()), n, Mark(n, x)) == True{} : Bool}) -> Gc.And({Me.At(U32, C.St.vs(Mark(n, x)), Ma.Fp(), 0) == Me.At(U32, C.St.vs(x), Ma.Fp(), 0) : Mu()}, {C.St.bs(Mark(n, x)) == C.St.bs(x) : Mm.Buffers}):
  match x l h:
    case Me.St{+vs, +bs} +l h:
      fp.at(n, vs, bs, l, h)

# the words that Late reads are those of the start of the pass
def far(+us: Le.Sets(), +y: Me.St, +x: Me.St, +i: U32, +r: Le.Room(C.St.vs(y)), +g: Le.Yes(Le.Sets.ok(us)), +e: {Le.Look(us, C.St.vs(y), i) == Me.At(U32, C.St.vs(y), i, 0) : Mu()}, +h: {Me.At(U32, C.St.vs(y), i, 0) == Me.At(U32, C.St.vs(x), i, 0) : Mu()}) -> {Me.At(U32, Le.Puts(us, C.St.vs(y)), i, 0) == Me.At(U32, C.St.vs(x), i, 0) : Mu()}:
  Equal.trans(Mu(), Me.At(U32, Le.Puts(us, C.St.vs(y)), i, 0), Le.Look(us, C.St.vs(y), i), Me.At(U32, C.St.vs(x), i, 0), Le.look(us, C.St.vs(y), i, r, g), Equal.trans(Mu(), Le.Look(us, C.St.vs(y), i), Me.At(U32, C.St.vs(y), i, 0), Me.At(U32, C.St.vs(x), i, 0), e, h))

def read.v0(+n: U32, +x: Me.St, +xl: U32, +yl: U32, +yh: U32, +yb: Mm.Buffers, +r: Le.Room(C.St.vs(Mark(n, Kd.Fetched(n, x))))) -> {Me.At(U32, Le.Puts(Joined(xl, yl, yh), C.St.vs(Mark(n, Kd.Fetched(n, x)))), G.Rel(), 0) == Me.At(U32, C.St.vs(x), G.Rel(), 0) : Mu()}:
  far(Joined(xl, yl, yh), Mark(n, Kd.Fetched(n, x)), x, G.Rel(), r, {==}, {==}, keep(n, x, G.Rel(), {==}))

def read.v1(+n: U32, +x: Me.St, +xl: U32, +yl: U32, +yh: U32, +yb: Mm.Buffers, +r: Le.Room(C.St.vs(Mark(n, Kd.Fetched(n, x))))) -> {Me.At(U32, Le.Puts(Joined(xl, yl, yh), C.St.vs(Mark(n, Kd.Fetched(n, x)))), G.Base(), 0) == Me.At(U32, C.St.vs(x), G.Base(), 0) : Mu()}:
  far(Joined(xl, yl, yh), Mark(n, Kd.Fetched(n, x)), x, G.Base(), r, {==}, {==}, keep(n, x, G.Base(), {==}))

def read.v2(+n: U32, +x: Me.St, +xl: U32, +yl: U32, +yh: U32, +yb: Mm.Buffers, +r: Le.Room(C.St.vs(Mark(n, Kd.Fetched(n, x))))) -> {Me.At(U32, Le.Puts(Joined(xl, yl, yh), C.St.vs(Mark(n, Kd.Fetched(n, x)))), G.Fc(), 0) == Me.At(U32, C.St.vs(x), G.Fc(), 0) : Mu()}:
  far(Joined(xl, yl, yh), Mark(n, Kd.Fetched(n, x)), x, G.Fc(), r, {==}, {==}, keep(n, x, G.Fc(), {==}))

def read.v3(+n: U32, +x: Me.St, +xl: U32, +yl: U32, +yh: U32, +yb: Mm.Buffers, +r: Le.Room(C.St.vs(Mark(n, Kd.Fetched(n, x))))) -> {Me.At(U32, Le.Puts(Joined(xl, yl, yh), C.St.vs(Mark(n, Kd.Fetched(n, x)))), G.Ready(), 0) == Me.At(U32, C.St.vs(x), G.Ready(), 0) : Mu()}:
  far(Joined(xl, yl, yh), Mark(n, Kd.Fetched(n, x)), x, G.Ready(), r, {==}, {==}, keep(n, x, G.Ready(), {==}))

def read.v4(+n: U32, +x: Me.St, +xl: U32, +yl: U32, +yh: U32, +yb: Mm.Buffers, +r: Le.Room(C.St.vs(Mark(n, Kd.Fetched(n, x))))) -> {Me.At(U32, Le.Puts(Joined(xl, yl, yh), C.St.vs(Mark(n, Kd.Fetched(n, x)))), G.Phase(), 0) == Me.At(U32, C.St.vs(x), G.Phase(), 0) : Mu()}:
  far(Joined(xl, yl, yh), Mark(n, Kd.Fetched(n, x)), x, G.Phase(), r, {==}, {==}, keep(n, x, G.Phase(), {==}))

def read.v5(+n: U32, +x: Me.St, +xl: U32, +yl: U32, +yh: U32, +yb: Mm.Buffers, +r: Le.Room(C.St.vs(Mark(n, Kd.Fetched(n, x)))), +fp: {Me.At(U32, C.St.vs(Mark(n, Kd.Fetched(n, x))), Ma.Fp(), 0) == Me.At(U32, C.St.vs(x), Ma.Fp(), 0) : Mu()}) -> {Me.At(U32, Le.Puts(Joined(xl, yl, yh), C.St.vs(Mark(n, Kd.Fetched(n, x)))), Ma.Fp(), 0) == Me.At(U32, C.St.vs(x), Ma.Fp(), 0) : Mu()}:
  far(Joined(xl, yl, yh), Mark(n, Kd.Fetched(n, x)), x, Ma.Fp(), r, {==}, {==}, fp)

def reads(+n: U32, +x: Me.St, +xl: U32, +yl: U32, +yh: U32, +yb: Mm.Buffers, +r: Le.Room(C.St.vs(Mark(n, Kd.Fetched(n, x)))), +fp: {Me.At(U32, C.St.vs(Mark(n, Kd.Fetched(n, x))), Ma.Fp(), 0) == Me.At(U32, C.St.vs(x), Ma.Fp(), 0) : Mu()}) -> Bs.Same(Bs.Reads(), Me.St{Le.Puts(Joined(xl, yl, yh), C.St.vs(Mark(n, Kd.Fetched(n, x)))), yb}, x):
  (read.v0(n, x, xl, yl, yh, yb, r), (read.v1(n, x, xl, yl, yh, yb, r), (read.v2(n, x, xl, yl, yh, yb, r), (read.v3(n, x, xl, yl, yh, yb, r), (read.v4(n, x, xl, yl, yh, yb, r), (read.v5(n, x, xl, yl, yh, yb, r, fp), Unit{}))))))

def got.at(+ys: Vs(), +yb: Mm.Buffers, +n: U32, +x1: Me.St, +i: U32, +lx: Tl.Long(x1), +ey: {Me.St{ys, yb} == Mark(n, x1) : Me.St}, +o: Le.Yes(Le.Ok(i)), +w: Yes(Nm.Never(G.Group.op(Vd.To()), i))) -> S.Vars.has(ys, i, Vd.D(x1, i)):
  %Equal.sym(Me.St, Me.St{ys, yb}, Mark(n, x1), ey) : L.Var(_, i, Vd.D(x1, i))
  got(n, x1, i, lx, o, w)

# y: behind the marks; its keys lead to the join that the lane waits for
def ended(-X: Type, +n: U32, +x: Me.St, +x1: Me.St, +ys: Vs(), +yb: Mm.Buffers, +ly: Tl.Long(Me.St{ys, yb}), +lx: Tl.Long(x1), +ey: {Me.St{ys, yb} == Mark(n, x1) : Me.St}, +la: L.Var(Me.St{ys, yb}, G.Late.var(), 1), +fl: L.Var(Me.St{ys, yb}, G.Fail(), 0), +hj: L.Var(Me.St{ys, yb}, G.Join(), 0), +hw: L.Var(Me.St{ys, yb}, G.Watch(), Vd.D(x1, Ma.YL())), +hp: L.Var(Me.St{ys, yb}, G.Phase(), 1), +sp: L.Var(Me.St{ys, yb}, Ma.Sp(), 1), +hc: L.Var(Me.St{ys, yb}, Ma.Code(), J.Goto()),
  +f: Vd.Facts(yb, Vd.D(x1, Ma.XL()), Vd.D(x1, Ma.XHi()), Vd.D(x1, Ma.YL()), Vd.D(x1, Ma.YHi()), Vd.D(x1, G.Watch())), +q: {Kd.Late(n, Kd.Keys(n, Me.St{ys, yb}), Kd.Before(n, Me.St{ys, yb})) == False{} : Bool},
  z: Hp.Ex(Me.St, z => {L.Does(G.Late(), n, Me.St{Le.Puts(Joined(Vd.D(x1, Ma.XL()), Vd.D(x1, Ma.YL()), Vd.D(x1, Ma.YHi())), ys), yb}) == Some{z} : Maybe<&2, Me.St>})) -> X:
  match f z:
    case Tuple{+fr, Tuple{_, Tuple{+rd, Tuple{+no, +nb}}}} Tuple{Me.St{+zs, +zb}, +e}:
      +xl = {Vd.D(x1, Ma.XL()) : U32}
      +yl = {Vd.D(x1, Ma.YL()) : U32}
      +yh = {Vd.D(x1, Ma.YHi()) : U32}
      +us = {Joined(xl, yl, yh) : Le.Sets()}
      +ds = {Le.Puts(us, ys) : Vs()}
      +r = {T.room(ys, ly) : Le.Room(ys)}
      +ld = {Jo.long.sets(ys, ds, [G.Join(), G.Goes(), G.KF(), G.KH(), G.KL(), G.Taken()], ly, (us, ({==}, ({==}, {==})))) : Tl.Long(Me.St{ds, yb})}
      +rs = {T.room(ds, ld) : Le.Room(ds)}
      quiet.not(X, n, Me.St{ys, yb}, zs, zb, ly, la,
        Pl.before(n, ys, yb, xl, Vd.D(x1, Ma.XHi()), yl, yh, T.D(ys, Ma.PD()), Vd.D(x1, G.On()), Vd.D(x1, Ma.Left()), ds, Pl.At(n, Nil{}, zs, zb), r, hc, got.at(ys, yb, n, x1, Ma.XL(), lx, ey, {==}, {==}), got.at(ys, yb, n, x1, Ma.XHi(), lx, ey, {==}, {==}), got.at(ys, yb, n, x1, Ma.YL(), lx, ey, {==}, {==}), got.at(ys, yb, n, x1, Ma.YHi(), lx, ey, {==}, {==}), T.held(ys, Ma.PD(), r, {==}), sp, got.at(ys, yb, n, x1, G.On(), lx, ey, {==}, {==}), got.at(ys, yb, n, x1, Ma.Left(), lx, ey, {==}, {==}), 1, {==}, la, no, nb, fr, rd,
          back(n, ys, yb, xl, yl, yh, r, hj, hw, hp), Pl.lates(n, ds, yb, Pl.At(n, Nil{}, zs, zb), rs, Le.knows(us, ys, G.Goes(), 1, r, {==}, {==}), Le.knows(us, ys, G.Taken(), 0, r, {==}, {==}), Le.knows(us, ys, G.Fail(), 0, r, {==}, fl), Le.knows(us, ys, G.Late.var(), 1, r, {==}, la), e)),
        late.end(n, ds, yb, zs, zb, rs, e), q)

def eta(y: Me.St) -> {Me.St{C.St.vs(y), C.St.bs(y)} == y : Me.St}:
  match y:
    case Me.St{_, _}:
      {==}

def learned(-X: Type, run: Bs.Runs.law(), +h: L.Here, +x: Me.St, +lx: Tl.Long(x), right: M.Right(L.Here.t(h)), +bd: Lc.Bound(h), wk: L.Works(h, x), +fl: L.Var(x, G.Fail(), 0), +e: {L.Deed.of(L.Here.n(h), x) == L.Deed.joins{} : L.Deed}, +la: L.Var(x, G.Late.var(), 1), dv: Vd.Deeds(5n, L.Here.n(h), x)) -> X:
  match dv:
    case Tuple{_, Tuple{Tuple{+hc, +f}, Tuple{+ph, Tuple{+go, Tuple{+sa, Tuple{_, Tuple{_, Tuple{_, +q}}}}}}}}:
      +n = L.Here.n(h)
      +x1 = Kd.Fetched(n, x)
      +y = Mark(n, x1)
      +l1 = {Lo.long.of(n, x, lx) : Tl.Long(x1)}
      +ly = {Vd.len.op(Vd.To(), n, x1, l1) : Tl.Long(y)}
      +sd = {fp.stays(n, x1, l1, go) : Gc.And({Me.At(U32, C.St.vs(y), Ma.Fp(), 0) == Me.At(U32, C.St.vs(x1), Ma.Fp(), 0) : Mu()}, {C.St.bs(y) == C.St.bs(x1) : Mm.Buffers})}
      +by = {Equal.trans(Mm.Buffers, C.St.bs(y), C.St.bs(x1), C.St.bs(x), K.p2.snd({Me.At(U32, C.St.vs(y), Ma.Fp(), 0) == Me.At(U32, C.St.vs(x1), Ma.Fp(), 0) : Mu()}, {C.St.bs(y) == C.St.bs(x1) : Mm.Buffers}, sd), Np.from(L.Fetch.code(), n, x, {==})) : {C.St.bs(y) == C.St.bs(x) : Mm.Buffers}}
      +wa = {K.p2.fst({Vd.D(x1, Ma.YL()) == Vd.D(x1, G.Watch()) : U32}, Gc.And({Me.Read(C.St.bs(y), 1, U32.shrn(Vd.D(x1, Ma.YL()), 2n)) == Some{Vd.D(x1, Ma.XL())} : Mu()}, Gc.And({U32.is_eq(Vd.D(x1, Ma.XHi()), 1920) == False{} : Bool}, {U32.is_eq(Vd.D(x1, Ma.YL()), G.Bottom.bytes()) == False{} : Bool})),
        K.p2.snd({J.Jump.is_frame(Vd.D(x1, Ma.YHi())) == True{} : Bool}, Gc.And({Vd.D(x1, Ma.YL()) == Vd.D(x1, G.Watch()) : U32}, Gc.And({Me.Read(C.St.bs(y), 1, U32.shrn(Vd.D(x1, Ma.YL()), 2n)) == Some{Vd.D(x1, Ma.XL())} : Mu()}, Gc.And({U32.is_eq(Vd.D(x1, Ma.XHi()), 1920) == False{} : Bool}, {U32.is_eq(Vd.D(x1, Ma.YL()), G.Bottom.bytes()) == False{} : Bool}))), f)) : {Vd.D(x1, Ma.YL()) == Vd.D(x1, G.Watch()) : U32}}
      +us = {Joined(Vd.D(x1, Ma.XL()), Vd.D(x1, Ma.YL()), Vd.D(x1, Ma.YHi())) : Le.Sets()}
      +ds = {Le.Puts(us, C.St.vs(y)) : Vs()}
      +ld = {Jo.long.sets(C.St.vs(y), ds, [G.Join(), G.Goes(), G.KF(), G.KH(), G.KL(), G.Taken()], ly, (us, ({==}, ({==}, {==})))) : Tl.Long(Me.St{ds, C.St.bs(y)})}
      ended(X, n, x, x1, C.St.vs(y), C.St.bs(y), ly, l1, eta(y), had(n, x, G.Late.var(), 1, keep(n, x, G.Late.var(), {==}), la), had(n, x, G.Fail(), 0, keep(n, x, G.Fail(), {==}), fl),
        (%Equal.trans(U32, Vd.D(x, G.Join()), T.D(C.St.vs(x), G.Join()), 0, {==}, Lo.joins(n, x, lx, e)) : L.Var(y, G.Join(), _); had(n, x, G.Join(), Vd.D(x, G.Join()), keep(n, x, G.Join(), {==}), Tl.has(x, G.Join(), lx, {==}))),
        (%Equal.sym(U32, Vd.D(x1, Ma.YL()), Vd.D(x1, G.Watch()), wa) : L.Var(y, G.Watch(), _); got(n, x1, G.Watch(), l1, {==}, {==})),
        (%Q.eq.of(Vd.D(x1, G.Phase()), 1, ph) : L.Var(y, G.Phase(), _); got(n, x1, G.Phase(), l1, {==}, {==})),
        (%Q.eq.of(Vd.D(y, Ma.Sp()), 1, Vd.is.eq(Ma.Sp(), 1, n, y, ly, {==}, True{}, sa)) : L.Var(y, Ma.Sp(), _); Tl.has(y, Ma.Sp(), ly, {==})),
        (%hc : L.Var(y, Ma.Code(), _); got(n, x1, Ma.Code(), l1, {==}, {==})), f, (%Equal.sym(Me.St, Me.St{C.St.vs(y), C.St.bs(y)}, y, eta(y)) : {Kd.Late(n, Kd.Keys(n, _), Kd.Before(n, _)) == False{} : Bool}; q),
        run(h)(x)(Me.St{ds, C.St.bs(y)})(right)(bd)(wk)(la)(ld)(by)(reads(n, x, Vd.D(x1, Ma.XL()), Vd.D(x1, Ma.YL()), Vd.D(x1, Ma.YHi()), C.St.bs(y), T.room(C.St.vs(y), ly), Equal.trans(Mu(), Me.At(U32, C.St.vs(y), Ma.Fp(), 0), Me.At(U32, C.St.vs(x1), Ma.Fp(), 0), Me.At(U32, C.St.vs(x), Ma.Fp(), 0), K.p2.fst({Me.At(U32, C.St.vs(y), Ma.Fp(), 0) == Me.At(U32, C.St.vs(x1), Ma.Fp(), 0) : Mu()}, {C.St.bs(y) == C.St.bs(x1) : Mm.Buffers}, sd), Tl.keeps(L.Fetch.code(), n, x, Ma.Fp(), {==})))))

# the phase of a join is not 0
def phase.not(-X: Type, +n: U32, +x: Me.St, +lx: Tl.Long(x), +e: {Vd.D(x, G.Phase()) == 0 : U32}, dv: Vd.Deeds(5n, n, x)) -> X:
  match dv:
    case Tuple{_, Tuple{_, Tuple{+ph, _}}}:
      K.ff(X, (%e : {U32.is_eq(_, 1) == True{} : Bool}; (%Vd.stay(L.Fetch.code(), n, x, G.Phase(), {==}) : {U32.is_eq(_, 1) == True{} : Bool}; ph)))

def cases(run: Bs.Runs.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +lx: Tl.Long(Me.St{vs, bs}), right: M.Right(L.Here.t(h)), +bd: Lc.Bound(h), wk: L.Works(h, Me.St{vs, bs}), +fl: S.Vars.has(vs, G.Fail(), 0), +e: {L.Deed.of(L.Here.n(h), Me.St{vs, bs}) == L.Deed.joins{} : L.Deed}, +ph: L.Stays(L.Phase.code(), L.Here.n(h), Me.St{vs, bs}), le: L.Learns(Me.St{vs, bs})) -> S.Vars.has(vs, G.Late.var(), 0):
  match le:
    case Inl{+a}:
      a
    case Inr{Inl{+a}}:
      learned(S.Vars.has(vs, G.Late.var(), 0), run, h, Me.St{vs, bs}, lx, right, bd, wk, fl, e, a, Vd.joins(L.Here.n(h), Me.St{vs, bs}, lx, e))
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{+en, _}}}}}:
      phase.not(S.Vars.has(vs, G.Late.var(), 0), L.Here.n(h), Me.St{vs, bs}, lx, Em.phase(L.Here.n(h), vs, bs, lx, Ns.known(vs, G.Ent(), 0, en), ph), Vd.joins(L.Here.n(h), Me.St{vs, bs}, lx, e))

# LEMMA
def joins(run: Bs.Runs.law(), +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +lx: Tl.Long(Me.St{vs, bs}), right: M.Right(L.Here.t(h)), +bd: Lc.Bound(h), wk: L.Works(h, Me.St{vs, bs}), +e: {L.Deed.of(L.Here.n(h), Me.St{vs, bs}) == L.Deed.joins{} : L.Deed}) -> S.Vars.has(vs, G.Late.var(), 0):
  match wk:
    case Tuple{Tuple{+a1, Tuple{+a2, Tuple{Tuple{+k1, Tuple{+k2, Tuple{+k3, Tuple{+fl, Tuple{+k5, Tuple{+k6, Tuple{+le, Tuple{+k8, Tuple{+ph, +k9}}}}}}}}}, +a4}}}, sv}:
      cases(run, h, vs, bs, lx, right, bd, ((a1, (a2, ((k1, (k2, (k3, (fl, (k5, (k6, (le, (k8, (ph, k9))))))))), a4))), sv), fl, e, ph, le)
