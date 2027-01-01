# The mark of a return that Jumps does
# ====================================
#
# G.Marked of ../../Machine/group.bend, for goto_one. The variable Goes is 0 where the turn begins. So when the operation as the lane has it leaves it set, the operation did nothing else than to set it: LEMMA mark. Such a mark has two reasons: the lane has something to do anyway,
# or the frame has a fork. In the second case the lane reads the flags of the frame, and when they are not there, the operation has no end and Goes stays 0.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../shared/word.bend as Wo
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_asks_plain.bend as As
import ./lanes_call_mark.bend as Cm
import ./lanes_calls_late.bend as Cl
import ./lanes_joins.bend as Jo
import ./lanes_jumps.bend as J
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_on_view.bend as V
import ./lanes_pass_behind.bend as Bh
import ./lanes_pops_turn.bend as Pt
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_turn_marked.bend as Tm
import ./lanes_value_deed.bend as Vd
import ./lanes_value_met.bend as Vm

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Op() -> Ma.Op:
  Ma.Op.goto_one{}

def Back() -> Bh.Jump:
  Bh.Jump.goto{}

def Goal(+xs: Vs(), +v: Mm.Buffers) -> Data:
  Cm.Marks(Back(), xs, v)

def Fork() -> Sh.Code:
  Cl.Fork(Ma.Y(), Ma.YH())

def Last() -> Sh.Code:
  Cl.Last(Op())

def Asks() -> Sh.Exp:
  Ma.And(G.IsFrame(Ma.YH()), Ma.Eq(G.V(G.Goes()), G.K(0)))

def Takes() -> Sh.Code:
  Ma.Let(G.Goes(), Ma.And(G.Flags(Ma.Y()), G.K(1)), Ma.End())

# the lane has Goes set after the operation
def Goes(+n: U32, +x: Me.St) -> Data:
  {L.Is(G.V(G.Goes()), n, Kd.Op(Op(), n, x)) == True{} : Bool}

# where the flags of the frame yl are
def At(+yl: U32) -> U32:
  U32.add(U32.shrn(yl, 2n), 1)

# The ends that have Goes 0
# -------------------------

def ended.no(-A: Data, e: End(), +n: U32, +x: Me.St, +l: Tl.Long(x), +h: L.Var(x, G.Goes(), 0), +q: {L.Does(G.Group.op(Op()), n, x) == e : End()}, a: @+z: Me.St -> {e == Some{z} : End()} -> L.Var(z, G.Goes(), 0), go: {L.Is(G.V(G.Goes()), n, L.From(e, x)) == True{} : Bool}) -> A:
  match e:
    case None{}:
      Cl.clash(A, L.Is(G.V(G.Goes()), n, x), go, Cl.goes.val(n, x, 0, l, h))
    case Some{+z}:
      Cl.clash(A, L.Is(G.V(G.Goes()), n, z), go, Cl.goes.val(n, z, 0, Cl.longs(G.Group.op(Op()), n, x, z, l, q), a(z)({==})))

def long.on(+xs: Vs(), +g: U32, +l: Pt.Long(xs)) -> Pt.Long(Pt.On(xs, g)):
  Jo.long.sets(xs, Pt.On(xs, g), [G.Goes()], l, Pt.on(xs, g))

# the mark has the value 0: the operation is what comes after it
def no.mark(+n: U32, +xs: Vs(), +b1: Mm.Buffers, +e: Cl.Said(Pt.Mark(), n, xs, b1, 0)) -> {Cl.Go(G.Group.op(Op()), n, xs, b1) == Cl.Go(G.Seq(Fork(), Last()), n, Pt.On(xs, 0), b1) : End()}:
  %Equal.sym(Mu(), Vd.On(Pt.Mark(), n, Me.St{xs, b1}), Some{0}, e) : {Maybe.bind(&2, U32, Me.St, _, x => Cl.Go(G.Seq(Fork(), Last()), n, Pt.On(xs, x), b1)) == Cl.Go(G.Seq(Fork(), Last()), n, Pt.On(xs, 0), b1) : End()}
  {==}

# The flags are not there
# -----------------------

def high(+n: U32, +us: Vs(), +b1: Mm.Buffers, +yh: U32, +hy: S.Vars.has(us, Ma.YHi(), yh)) -> Cl.Said(G.IsFrame(Ma.YH()), n, us, b1, Me.Bit(J.Jump.is_frame(yh))):
  Sc.eval.op(Sh.Bin.eq{}, Ma.Shr(Ma.YH(), 7), G.K(Wo.Kind.frame()), n, us, b1, U32.shrn(yh, 7n), Wo.Kind.frame(), Me.Bit(J.Jump.is_frame(yh)), Sc.eval.op(Sh.Bin.shr{}, Ma.YH(), G.K(7), n, us, b1, yh, 7, U32.shrn(yh, 7n), hy, {==}, T.shr7(yh)), {==}, {==})

def asked(+n: U32, +us: Vs(), +b1: Mm.Buffers, +yh: U32, +fr: {J.Jump.is_frame(yh) == True{} : Bool}, +hy: S.Vars.has(us, Ma.YHi(), yh), +h0: S.Vars.has(us, G.Goes(), 0)) -> Cl.Said(Asks(), n, us, b1, 1):
  Sc.eval.op(Sh.Bin.and{}, G.IsFrame(Ma.YH()), Ma.Eq(G.V(G.Goes()), G.K(0)), n, us, b1, 1, 1, 1,
    (%fr : Cl.Said(G.IsFrame(Ma.YH()), n, us, b1, Me.Bit(_)); high(n, us, b1, yh, hy)),
    Sc.eval.op(Sh.Bin.eq{}, G.V(G.Goes()), G.K(0), n, us, b1, 0, 0, 1, h0, {==}, {==}), {==})

def place(+n: U32, +us: Vs(), +b1: Mm.Buffers, +yl: U32, +h: S.Vars.has(us, Ma.YL(), yl)) -> Cl.Said(Ma.Add(Ma.Shr(Ma.Y(), 2), G.K(1)), n, us, b1, At(yl)):
  Sc.eval.op(Sh.Bin.add{}, Ma.Shr(Ma.Y(), 2), G.K(1), n, us, b1, U32.shrn(yl, 2n), 1, At(yl), Sc.eval.op(Sh.Bin.shr{}, Ma.Y(), G.K(2), n, us, b1, yl, 2, U32.shrn(yl, 2n), h, {==}, T.shr(yl)), {==}, {==})

def takes.none(+n: U32, +us: Vs(), +b1: Mm.Buffers, +yl: U32, +h: S.Vars.has(us, Ma.YL(), yl), +e: {Me.Read(b1, 1, At(yl)) == None{} : Mu()}) -> {Cl.Go(Takes(), n, us, b1) == None{} : End()}:
  %Equal.sym(Mu(), Vd.On(Ma.Add(Ma.Shr(Ma.Y(), 2), G.K(1)), n, Me.St{us, b1}), Some{At(yl)}, place(n, us, b1, yl, h)) : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, i => Me.Read(b1, 1, i)), a => Me.Bin.eval(Sh.Bin.and{}, a, 1)), x => Some{Me.St{Pt.On(us, x), b1}}) == None{} : End()}
  %Equal.sym(Mu(), Me.Read(b1, 1, At(yl)), None{}, e) : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.and{}, a, 1)), x => Some{Me.St{Pt.On(us, x), b1}}) == None{} : End()}
  {==}

def none.end(+n: U32, +us: Vs(), +b1: Mm.Buffers, +e: {Cl.Go(Fork(), n, us, b1) == None{} : End()}) -> {Cl.Go(G.Seq(Fork(), Last()), n, us, b1) == None{} : End()}:
  %Equal.sym(End(), Cl.Go(Fork(), n, us, b1), None{}, e) : {Me.St.then(_, zs => cs => Cl.Go(Last(), n, zs, cs)) == None{} : End()}
  {==}

def no.flags(+n: U32, +xs: Vs(), +b1: Mm.Buffers, +yl: U32, +yh: U32, +l: Pt.Long(xs), +m0: Cl.Said(Pt.Mark(), n, xs, b1, 0), +hl: S.Vars.has(xs, Ma.YL(), yl), +hh: S.Vars.has(xs, Ma.YHi(), yh), +fr: {J.Jump.is_frame(yh) == True{} : Bool}, +e: {Me.Read(b1, 1, At(yl)) == None{} : Mu()}) -> {Cl.Go(G.Group.op(Op()), n, xs, b1) == None{} : End()}:
  +us = {Pt.On(xs, 0) : Vs()}
  Equal.trans(End(), Cl.Go(G.Group.op(Op()), n, xs, b1), Cl.Go(G.Seq(Fork(), Last()), n, us, b1), None{}, no.mark(n, xs, b1, m0),
    none.end(n, us, b1, Equal.trans(End(), Cl.Go(Fork(), n, us, b1), Cl.Go(Takes(), n, us, b1), None{},
      Cl.yes(Asks(), Takes(), Ma.End(), n, us, b1, 1, asked(n, us, b1, yh, fr, Cm.put(xs, 0, Ma.YHi(), yh, {==}, hh), Le.with.same(xs, G.Goes(), 0, 0, Le.there(xs, G.Goes(), T.room(xs, l), {==}))), {==}),
      takes.none(n, us, b1, yl, Cm.put(xs, 0, Ma.YL(), yl, {==}, hl), e))))

# The flags are there
# -------------------

def bit.on(b: Bool, +e: {b == True{} : Bool}) -> {Me.Bit(b) == 1 : U32}:
  Equal.cong(Bool, U32, x => Me.Bit(x), b, True{}, e)

def sees.on(+xs: Vs(), +v: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +g: U32, s: V.Sees(xs, v, b1, start, size)) -> V.Sees(Pt.On(xs, g), v, b1, start, size):
  (f, (b, w)) = s
  (f, (Sc.base.set(xs, G.Goes(), g, start, {==}, b), w))

def zero.goes(+xs: Vs(), +l: Pt.Long(xs)) -> {U32.is_eq(T.D(Pt.On(xs, 0), G.Goes()), 0) == True{} : Bool}:
  %Equal.sym(U32, T.D(Pt.On(xs, 0), G.Goes()), 0, K.some.inj(U32, T.D(Pt.On(xs, 0), G.Goes()), 0, Equal.trans(Mu(), Some{T.D(Pt.On(xs, 0), G.Goes())}, Me.At(U32, Pt.On(xs, 0), G.Goes(), 0), Some{0}, Equal.sym(Mu(), Me.At(U32, Pt.On(xs, 0), G.Goes(), 0), Some{T.D(Pt.On(xs, 0), G.Goes())}, T.held(Pt.On(xs, 0), G.Goes(), T.room(Pt.On(xs, 0), long.on(xs, 0, l)), {==})), Le.with.same(xs, G.Goes(), 0, 0, Le.there(xs, G.Goes(), T.room(xs, l), {==}))))) : {U32.is_eq(_, 0) == True{} : Bool}
  {==}

# the whole operation when the frame has a fork
def fork.run(+xs: Vs(), +v: Mm.Buffers, +yl: U32, +yh: U32, +f: U32, +l: Pt.Long(xs), +m0: R.Is(Pt.Mark(), xs, v, 0), +hl: S.Vars.has(xs, Ma.YL(), yl), +hh: S.Vars.has(xs, Ma.YHi(), yh), +fr: {J.Jump.is_frame(yh) == True{} : Bool}, +rf: {Me.Read(v, 1, At(yl)) == Some{f} : Mu()}, +e: {Uw.Bit(f) == True{} : Bool}) -> J.Runs(G.Group.op(Op()), xs, v, Pt.On(xs, 1), v):
  +r = {T.room(xs, l) : Le.Room(xs)}
  +ys = {Pt.On(xs, 0) : Vs()}
  R.set(q => {q == Some{Me.St{Pt.On(xs, 1), v}} : R.End()}, G.Goes(), Pt.Mark(), G.Seq(Fork(), Last()), 0, 0, xs, v, 0, m0,
    Gt.both(Fork(), Last(), 0, 0, ys, v, Pt.On(xs, 1), v, Pt.On(xs, 1), v,
      (%bit.on(Uw.Bit(f), e) : Gt.Runs(Fork(), 0, 0, ys, v, Pt.On(xs, _), v); Cm.flagged(Ma.YL(), Ma.YHi(), xs, v, yl, yh, f, r, Le.with.same(xs, G.Goes(), 0, 0, Le.there(xs, G.Goes(), r, {==})), Cm.put(xs, 0, Ma.YL(), yl, {==}, hl), Cm.put(xs, 0, Ma.YHi(), yh, {==}, hh), fr, rf)),
      Gt.leave(Ma.Eq(G.V(G.Goes()), G.K(0)), Ma.Op.code(Op()), 0, 0, Pt.On(xs, 1), v, 0, Cm.goes(xs, v, 1, r), {==})))

# the lane's own run up to the last test, when the frame has none
def plain.ends(+n: U32, +xs: Vs(), +b1: Mm.Buffers, +v: Mm.Buffers, +start: U32, +size: Nat, +l: Pt.Long(xs), +m0: Cl.Said(Pt.Mark(), n, xs, b1, 0), h: V.Ended(Fork(), n, Pt.On(xs, 0), b1, Pt.On(xs, 0), v, start, size), +z: Me.St, +q: {Cl.Go(G.Group.op(Op()), n, xs, b1) == Some{z} : End()}) -> L.Var(z, G.Goes(), 0):
  (+b2, (+a, _)) = h
  +us = {Pt.On(xs, 0) : Vs()}
  +e = {(%Equal.sym(End(), Cl.Go(Fork(), n, us, b1), Some{Me.St{us, b2}}, a) : {Me.St.then(_, zs => cs => Cl.Go(Last(), n, zs, cs)) == Cl.Go(Last(), n, us, b2) : End()}; {==}) : {Cl.Go(G.Seq(Fork(), Last()), n, us, b1) == Cl.Go(Last(), n, us, b2) : End()}}
  +w = {Equal.trans(End(), Cl.Go(Last(), n, us, b2), Cl.Go(G.Group.op(Op()), n, xs, b1), Some{z}, Equal.sym(End(), Cl.Go(G.Group.op(Op()), n, xs, b1), Cl.Go(Last(), n, us, b2), Equal.trans(End(), Cl.Go(G.Group.op(Op()), n, xs, b1), Cl.Go(G.Seq(Fork(), Last()), n, us, b1), Cl.Go(Last(), n, us, b2), no.mark(n, xs, b1, m0), e)), q) : {Cl.Go(Last(), n, us, b2) == Some{z} : End()}}
  Cl.last.yes(Op(), n, us, b2, z, long.on(xs, 0, l), {==}, zero.goes(xs, l), w)

def bit.off(b: Bool, +e: {b == False{} : Bool}) -> {Me.Bit(b) == 0 : U32}:
  Equal.cong(Bool, U32, x => Me.Bit(x), b, False{}, e)

def fork.if(b: Bool, +n: U32, +xs: Vs(), +v: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +yl: U32, +yh: U32, +f: U32, +l: Pt.Long(xs), +s: V.Sees(xs, v, b1, start, size), +g0: S.Vars.has(xs, G.Goes(), 0), +go: Goes(n, Me.St{xs, b1}), +mr: Cl.Said(Pt.Mark(), n, xs, b1, 0), +m0: R.Is(Pt.Mark(), xs, v, 0), +hl: S.Vars.has(xs, Ma.YL(), yl), +hh: S.Vars.has(xs, Ma.YHi(), yh), +fr: {J.Jump.is_frame(yh) == True{} : Bool},
  +rf: {Me.Read(v, 1, At(yl)) == Some{f} : Mu()}, +e: {Uw.Bit(f) == b : Bool}) -> Goal(xs, v):
  match b:
    case True{}:
      (1, (fork.run(xs, v, yl, yh, f, l, m0, hl, hh, fr, rf, e), {==}))
    case False{}:
      +r = {T.room(xs, l) : Le.Room(xs)}
      +us = {Pt.On(xs, 0) : Vs()}
      +x = {Me.St{xs, b1} : Me.St}
      +h0 = {Le.with.same(xs, G.Goes(), 0, 0, Le.there(xs, G.Goes(), r, {==})) : S.Vars.has(us, G.Goes(), 0)}
      +run = {(%bit.off(Uw.Bit(f), e) : J.Runs(Fork(), us, v, Pt.On(xs, _), v); Cm.flagged(Ma.YL(), Ma.YHi(), xs, v, yl, yh, f, r, h0, Cm.put(xs, 0, Ma.YL(), yl, {==}, hl), Cm.put(xs, 0, Ma.YHi(), yh, {==}, hh), fr, rf)) : J.Runs(Fork(), us, v, us, v)}
      +en = {V.does(Fork(), n, us, v, b1, us, v, start, size, {==}, sees.on(xs, v, b1, start, size, 0, s), run) : V.Ended(Fork(), n, us, b1, us, v, start, size)}
      ended.no(Goal(xs, v), L.Does(G.Group.op(Op()), n, x), n, x, l, g0, {==}, +z => +q => plain.ends(n, xs, b1, v, start, size, l, mr, en, z, q), go)

def read.if(m: Mu(), +n: U32, +xs: Vs(), +v: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +yl: U32, +yh: U32, +l: Pt.Long(xs), +s: V.Sees(xs, v, b1, start, size), +g0: S.Vars.has(xs, G.Goes(), 0), +go: Goes(n, Me.St{xs, b1}), +mr: Cl.Said(Pt.Mark(), n, xs, b1, 0), +m0: R.Is(Pt.Mark(), xs, v, 0), +hl: S.Vars.has(xs, Ma.YL(), yl), +hh: S.Vars.has(xs, Ma.YHi(), yh), +fr: {J.Jump.is_frame(yh) == True{} : Bool},
  +e: {Me.Read(v, 1, At(yl)) == m : Mu()}) -> Goal(xs, v):
  match m:
    case Some{+f}:
      fork.if(Uw.Bit(f), n, xs, v, b1, start, size, yl, yh, f, l, s, g0, go, mr, m0, hl, hh, fr, e, {==})
    case None{}:
      +x = {Me.St{xs, b1} : Me.St}
      +e1 = {(%Vm.shared(xs, v, b1, start, size, s) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, At(yl))) == None{} : Mu()}; e) : {Me.Read(b1, 1, At(yl)) == None{} : Mu()}}
      +q = {no.flags(n, xs, b1, yl, yh, l, mr, hl, hh, fr, e1) : {L.Does(G.Group.op(Op()), n, x) == None{} : End()}}
      +go0 = {(%q : {L.Is(G.V(G.Goes()), n, L.From(_, x)) == True{} : Bool}; go) : {L.Is(G.V(G.Goes()), n, x) == True{} : Bool}}
      Cl.clash(Goal(xs, v), L.Is(G.V(G.Goes()), n, x), go0, Cl.goes.val(n, x, 0, l, g0))

def value.if(b: Bool, +n: U32, +xs: Vs(), +v: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +yl: U32, +yh: U32, +k: U32, +l: Pt.Long(xs), +s: V.Sees(xs, v, b1, start, size), +g0: S.Vars.has(xs, G.Goes(), 0), +go: Goes(n, Me.St{xs, b1}), +mr: Cl.Said(Pt.Mark(), n, xs, b1, k), +m0: R.Is(Pt.Mark(), xs, v, k), +hl: S.Vars.has(xs, Ma.YL(), yl), +hh: S.Vars.has(xs, Ma.YHi(), yh), +fr: {J.Jump.is_frame(yh) == True{} : Bool},
  +e: {U32.is_eq(k, 0) == b : Bool}) -> Goal(xs, v):
  match b:
    case True{}:
      +z = {Uw.u32.eq(k, 0, e) : {k == 0 : U32}}
      read.if(Me.Read(v, 1, At(yl)), n, xs, v, b1, start, size, yl, yh, l, s, g0, go, (%z : Cl.Said(Pt.Mark(), n, xs, b1, _); mr), (%z : R.Is(Pt.Mark(), xs, v, _); m0), hl, hh, fr, {==})
    case False{}:
      (k, (Vm.marked(xs, v, k, yh, T.room(xs, l), hh, m0, e), Cm.ne(k, e)))

def value.of(+n: U32, +xs: Vs(), +v: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +yl: U32, +yh: U32, +l: Pt.Long(xs), +s: V.Sees(xs, v, b1, start, size), +g0: S.Vars.has(xs, G.Goes(), 0), +go: Goes(n, Me.St{xs, b1}), +hl: S.Vars.has(xs, Ma.YL(), yl), +hh: S.Vars.has(xs, Ma.YHi(), yh), +fr: {J.Jump.is_frame(yh) == True{} : Bool}, h: As.Value(Pt.Mark(), n, xs, b1, v)) -> Goal(xs, v):
  (+k, (+a, +b)) = h
  value.if(U32.is_eq(k, 0), n, xs, v, b1, start, size, yl, yh, k, l, s, g0, go, a, b, hl, hh, fr, {==})

# LEMMA. xs: after the head; w: the count of the variables
def mark(+n: U32, +xs: Vs(), +v: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +yl: U32, +yh: U32, +w: U32, +l: Pt.Long(xs), +s: V.Sees(xs, v, b1, start, size), +hw: S.Vars.has(xs, G.Vars(), w), +g0: S.Vars.has(xs, G.Goes(), 0), +go: Goes(n, Me.St{xs, b1}), +hl: S.Vars.has(xs, Ma.YL(), yl), +hh: S.Vars.has(xs, Ma.YHi(), yh), +fr: {J.Jump.is_frame(yh) == True{} : Bool}) -> Goal(xs, v):
  value.of(n, xs, v, b1, start, size, yl, yh, l, s, g0, go, hl, hh, fr, As.value(Pt.Mark(), n, xs, b1, v, w, T.room(xs, l), hw, {==}))
