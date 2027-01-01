# The end of the pass behind a stop
# =================================
#
# Halt set other variables, also Next, so the end of the pass goes on at the place of the collection. LEMMA behind gives its run from the run without Halt (Ta.Goes of ./lanes_shows_tail.bend) and the run of Top: the operation is no test, so nothing between Halt and the last step writes Next.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/pass_end.bend as Pe
import ./lanes_lane_call.bend as Lc
import ./lanes_shows_late.bend as La
import ./lanes_shows_tail.bend as Ta
import ./lanes_shows_again.bend as Ag
import ./lanes_shows_quiet.bend as Sq
import ./lanes_more_vars.bend as Mv
import ./lanes_halts_test.bend as Ht

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The operation is no test
# ------------------------

def Far(+c: U32) -> Data:
  {U32.is_lt(U32.and(c, 127), 6) == False{} : Bool}

def bit(+c: U32, h: Far(c)) -> {Me.Bin.eval(Sh.Bin.lt{}, U32.and(c, 127), 6) == Some{0} : Mu()}:
  %Equal.sym(Bool, U32.is_lt(U32.and(c, 127), 6), False{}, h) : {Some{Me.Bit(_)} == Some{0} : Mu()}
  {==}

def asks(+vs: Vs(), +v: Mm.Buffers, +c: U32, +hc: Tw.Is(vs, Ma.Code(), c), +h: Far(c)) -> {Lv.Eval(Ma.Lt(Pe.Op(), G.K(6)), 0, vs, v) == Some{0} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, vs, Ma.Code(), 0), Some{c}, hc) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.and{}, a, 127)), a => Me.Bin.eval(Sh.Bin.lt{}, a, 6)) == Some{0} : Mu()}
  bit(c, h)

# The last step
# -------------

def Ends(+vs: Vs(), +v: Mm.Buffers, +y: U32) -> Data:
  Hp.Ex(Vs(), ws => Gc.And(Lv.Ran(Pe.Step(), 0, vs, v, ws, v), Gc.And(Tw.Is(ws, Ma.Pc(), y), Tw.Is(ws, Ma.Run(), 0))))

def Less() -> Sh.Code:
  Ma.Let(Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End())

def Off() -> Sh.Code:
  Ma.Let(Ma.Run(), G.K(0), Ma.End())

def On(+vs: Vs(), +y: U32) -> Vs():
  Me.With(U32, vs, Ma.Pc(), 0, y)

def less.run(+us: Vs(), +v: Mm.Buffers, +x: U32, +h: Tw.Is(us, Ma.Left(), x)) -> Lv.Ran(Less(), 0, us, v, Me.With(U32, us, Ma.Left(), 0, U32.sub(x, 1)), v):
  %Equal.sym(Mu(), Me.At(U32, us, Ma.Left(), 0), Some{x}, h) : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.sub{}, a, 1)), b => Some{Me.St{Me.With(U32, us, Ma.Left(), 0, b), v}}) == Some{Me.St{Me.With(U32, us, Ma.Left(), 0, U32.sub(x, 1)), v}} : Maybe<&2, Me.St>}
  {==}

def next.run(+vs: Vs(), +v: Mm.Buffers, +y: U32, +ws: Vs(), +h: Tw.Is(vs, Ma.Next(), y), +r: Lv.Ran(Ht.Lasts(), 0, On(vs, y), v, ws, v)) -> Lv.Ran(Pe.Step(), 0, vs, v, ws, v):
  Lv.bind(U32, Me.St, Me.At(U32, vs, Ma.Next(), 0), +a => Lv.Run(Ht.Lasts(), 0, On(vs, a), v), y, Some{Me.St{ws, v}}, h, r)

def last.if(q: Bool, +vs: Vs(), +v: Mm.Buffers, +y: U32, +x: U32, +e: {U32.is_ne(x, 0) == q : Bool}, +rm: Le.Room(vs), +hn: Tw.Is(vs, Ma.Next(), y), +h0: Tw.Is(vs, Ma.Run(), 0), +hx: Tw.Is(On(vs, y), Ma.Left(), x)) -> Ends(vs, v, y):
  match q e:
    case True{} +e:
      +us = On(vs, y)
      +r1 = {Tw.room(vs, Ma.Pc(), y, rm) : Le.Room(us)}
      +hp = {Tw.there(vs, Ma.Pc(), y, rm, {==}) : Tw.Is(us, Ma.Pc(), y)}
      +ws = Me.With(U32, us, Ma.Left(), 0, U32.sub(x, 1))
      +a = {less.run(us, v, x, hx) : Lv.Ran(Less(), 0, us, v, ws, v)}
      +r = {Ta.asked(G.V(Ma.Left()), Less(), Off(), Ma.End(), us, v, ws, v, ws, v, x, hx, (%Equal.sym(Bool, U32.is_ne(x, 0), True{}, e) : {Lv.Arm(_, Less(), Off(), 0, us, v) == Some{Me.St{ws, v}} : Maybe<&2, Me.St>}; a), {==}) : Lv.Ran(Ht.Lasts(), 0, us, v, ws, v)}
      (ws, (next.run(vs, v, y, ws, hn, r), (Lv.after(Less(), Lv.Fact.exp{G.V(Ma.Pc()), 0, v, Some{y}}, 0, us, v, ws, v, {==}, a, hp),
        Lv.after(Less(), Lv.Fact.exp{G.V(Ma.Run()), 0, v, Some{0}}, 0, us, v, ws, v, {==}, a, Lv.after(Ma.Let(Ma.Pc(), G.V(Ma.Next()), Ma.End()), Lv.Fact.exp{G.V(Ma.Run()), 0, v, Some{0}}, 0, vs, v, us, v, {==}, Lv.bind(U32, Me.St, Me.At(U32, vs, Ma.Next(), 0), +a => Some{Me.St{On(vs, a), v}}, y, Some{Me.St{us, v}}, hn, {==}), h0)))))
    case False{} +e:
      +us = On(vs, y)
      +r1 = {Tw.room(vs, Ma.Pc(), y, rm) : Le.Room(us)}
      +hp = {Tw.there(vs, Ma.Pc(), y, rm, {==}) : Tw.Is(us, Ma.Pc(), y)}
      +ws = Me.With(U32, us, Ma.Run(), 0, 0)
      +a = {{==} : Lv.Ran(Off(), 0, us, v, ws, v)}
      +r = {Ta.asked(G.V(Ma.Left()), Less(), Off(), Ma.End(), us, v, ws, v, ws, v, x, hx, (%Equal.sym(Bool, U32.is_ne(x, 0), False{}, e) : {Lv.Arm(_, Less(), Off(), 0, us, v) == Some{Me.St{ws, v}} : Maybe<&2, Me.St>}; a), {==}) : Lv.Ran(Ht.Lasts(), 0, us, v, ws, v)}
      (ws, (next.run(vs, v, y, ws, hn, r), (Lv.after(Off(), Lv.Fact.exp{G.V(Ma.Pc()), 0, v, Some{y}}, 0, us, v, ws, v, {==}, a, hp), Tw.there(us, Ma.Run(), 0, r1, {==}))))

def last.at(+vs: Vs(), +v: Mm.Buffers, +y: U32, +rm: Le.Room(vs), +hn: Tw.Is(vs, Ma.Next(), y), +h0: Tw.Is(vs, Ma.Run(), 0), h: Hp.Ex(U32, x => Tw.Is(On(vs, y), Ma.Left(), x))) -> Ends(vs, v, y):
  match h:
    case (+x, +hx):
      last.if(U32.is_ne(x, 0), vs, v, y, x, {==}, rm, hn, h0, hx)

# LEMMA: the last step, when it is known where the lane goes on
def last(+vs: Vs(), +v: Mm.Buffers, +y: U32, +rm: Le.Room(vs), +hn: Tw.Is(vs, Ma.Next(), y), +h0: Tw.Is(vs, Ma.Run(), 0)) -> Ends(vs, v, y):
  last.at(vs, v, y, rm, hn, h0, Ta.var(On(vs, y), Ma.Left(), Tw.room(vs, Ma.Pc(), y, rm), {==}))

# The part before it
# ------------------

def Mids(+zs: Vs(), +w: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), us => Lv.Ran(Ta.Inner(), 0, zs, w, us, u))

def less.same(+us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Tw.Step(Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End(), 0, us, v, ws, u)) -> {v == u : Mm.Buffers}:
  match h:
    case (+x, (_, +r)):
      Lv.end.bs(Me.With(U32, us, Ma.Left(), 0, x), v, ws, u, r)

def lasts.arm(o: Bool, +us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: {Lv.Arm(o, Less(), Off(), 0, us, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}) -> {v == u : Mm.Buffers}:
  match o:
    case True{}:
      less.same(us, v, ws, u, Tw.set.split(Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End(), 0, us, v, ws, u, h))
    case False{}:
      Lv.end.bs(Me.With(U32, us, Ma.Run(), 0, 0), v, ws, u, h)

def lasts.same(+us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Lv.Chose(G.V(Ma.Left()), Less(), Off(), Ma.End(), 0, us, v, ws, u)) -> {v == u : Mm.Buffers}:
  match h:
    case (+x, (+ys, (+ds, (_, (+a, +r))))):
      Equal.trans(Mm.Buffers, v, ds, u, lasts.arm(U32.is_ne(x, 0), us, v, ys, ds, a), Lv.end.bs(ys, ds, ws, u, r))

# the last step writes no word
def step.same(+us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Tw.Step(Ma.Pc(), G.V(Ma.Next()), Ht.Lasts(), 0, us, v, ws, u)) -> {v == u : Mm.Buffers}:
  match h:
    case (+x, (_, +r)):
      lasts.same(On(us, x), v, ws, u, Lv.chose(G.V(Ma.Left()), Less(), Off(), Ma.End(), 0, On(us, x), v, ws, u, r))

def second(+a: Sh.Code, +b: Sh.Code, +x: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +e: {x == 0 : U32}, +h: {Lv.Arm(U32.is_ne(x, 0), a, b, 0, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> Lv.Ran(b, 0, vs, bs, us, ds):
  (%e : {Lv.Arm(U32.is_ne(_, 0), a, b, 0, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}; h)

def mids.of(+zs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +c: U32, +hc: Tw.Is(zs, Ma.Code(), c), +far: Far(c), h: Lv.Chose(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Ta.Inner(), Pe.Step(), 0, zs, w, ws, u)) -> Mids(zs, w, u):
  match h:
    case (+x, (+us, (+ds, (+hx, (+a, +r))))):
      +i = {second(Pe.Test(), Ta.Inner(), x, zs, w, us, ds, Ht.same(Lv.Eval(Ma.Lt(Pe.Op(), G.K(6)), 0, zs, w), x, 0, hx, asks(zs, w, c, hc, far)), a) : Lv.Ran(Ta.Inner(), 0, zs, w, us, ds)}
      (us, (%step.same(us, ds, ws, u, Tw.set.split(Ma.Pc(), G.V(Ma.Next()), Ht.Lasts(), 0, us, ds, ws, u, r)) : Lv.Ran(Ta.Inner(), 0, zs, w, us, _); i))

# LEMMA: the values of the jump are written before the last step
def mids(+zs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +c: U32, +hc: Tw.Is(zs, Ma.Code(), c), +far: Far(c), +h: Lv.Ran(Ta.End.code(), 0, zs, w, ws, u)) -> Mids(zs, w, u):
  mids.of(zs, w, ws, u, c, hc, far, Lv.chose(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Ta.Inner(), Pe.Step(), 0, zs, w, ws, u, h))

# as Ag.end, for the part before the last step
def inner(+ut: Le.Sets(), +vs: Vs(), +zs: Vs(), +us: Vs(), +w: Mm.Buffers, +u: Mm.Buffers, +r: Le.Room(vs), +s: La.Sets(La.Late.vars(), vs, zs), +f: {Ta.Free(ut, Ta.Inner()) == True{} : Bool}, +h: Lv.Ran(Ta.Inner(), 0, zs, w, us, u)) -> Lv.Ran(Ta.Inner(), 0, Le.Puts(ut, vs), w, Le.Puts(ut, Le.Puts(Ag.Olds(La.Late.vars(), vs), us)), u):
  +os = Ag.Olds(La.Late.vars(), vs)
  Ta.free(ut, Ta.Inner(), 0, vs, w, Le.Puts(os, us), u, f, (%Ag.back(La.Late.vars(), vs, zs, r, {==}, s) : Lv.Ran(Ta.Inner(), 0, _, w, Le.Puts(os, us), u); Ta.free(os, Ta.Inner(), 0, zs, w, us, u, {==}, h)))

# The whole end
# -------------

def Behind(+xs: Vs(), +v: Mm.Buffers, +u: Mm.Buffers, +y: U32) -> Data:
  Hp.Ex(Vs(), ws => Gc.And(Lv.Ran(Lc.Quiet.code(), 0, xs, v, ws, u), Gc.And(Tw.Is(ws, Ma.Pc(), y), Tw.Is(ws, Ma.Run(), 0))))

def joined(+xs: Vs(), +v1: Mm.Buffers, +ys: Vs(), +w: Mm.Buffers, +ms: Vs(), +u: Mm.Buffers, +y: U32, +c: U32, +ag: Tw.Is(Ag.cleared(xs), G.Again(), 1), +t: Lv.Ran(G.Top(), 0, Ag.none(xs), v1, ys, w), +hc: Tw.Is(ys, Ma.Code(), c), +far: Far(c), +i: Lv.Ran(Ta.Inner(), 0, ys, w, ms, u), h: Ends(ms, u, y)) -> Behind(xs, v1, u, y):
  match h:
    case (+ws, (+r, +p)):
      (ws, (Ag.runs(xs, v1, ys, w, ws, u, ag, t, Ta.asked(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Ta.Inner(), Pe.Step(), ys, w, ms, u, ws, u, 0, asks(ys, w, c, hc, far), i, r)), p))

def behind.of(+vs: Vs(), +zs: Vs(), +us: Le.Sets(), +sh: Le.Sets(), +v1: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +y: U32, +c: U32, +r: Le.Room(vs), +s: La.Sets(La.Late.vars(), vs, zs), +f: {Ta.Free(Mv.All(us, sh), Ta.Inner()) == True{} : Bool}, +ag: Tw.Is(Ag.cleared(Le.Puts(sh, vs)), G.Again(), 1), +t: Lv.Ran(G.Top(), 0, Ag.none(Le.Puts(sh, vs)), v1, Mv.Topped(vs, us, sh), w),
  +hc: Tw.Is(Mv.Topped(vs, us, sh), Ma.Code(), c), +far: Far(c), +hn: Tw.Is(Mv.Topped(vs, us, sh), Ma.Next(), y), +h0: Tw.Is(Mv.Topped(vs, us, sh), Ma.Run(), 0), h: Mids(zs, w, u)) -> Behind(Le.Puts(sh, vs), v1, u, y):
  match h:
    case (+es, +h):
      +ys = Mv.Topped(vs, us, sh)
      +ms = Le.Puts(Mv.All(us, sh), Le.Puts(Ag.Olds(La.Late.vars(), vs), es))
      +i = {(%Mv.topped(vs, us, sh) : Lv.Ran(Ta.Inner(), 0, _, w, ms, u); inner(Mv.All(us, sh), vs, zs, es, w, u, r, s, f, h)) : Lv.Ran(Ta.Inner(), 0, ys, w, ms, u)}
      +ry = {Le.room.puts(us, Ag.none(Le.Puts(sh, vs)), Tw.room(Ag.cleared(Le.Puts(sh, vs)), G.Again(), 0, Tw.room(Le.Puts(sh, vs), G.Goes(), 0, Le.room.puts(sh, vs, r)))) : Le.Room(ys)}
      joined(Le.Puts(sh, vs), v1, ys, w, ms, u, y, c, ag, t, hc, far, i, last(ms, u, y, Pe.room(Ta.Inner(), 0, ys, w, ms, u, ry, i),
        Lv.after(Ta.Inner(), Lv.Fact.exp{G.V(Ma.Next()), 0, w, Some{y}}, 0, ys, w, ms, u, {==}, i, hn), Lv.after(Ta.Inner(), Lv.Fact.exp{G.V(Ma.Run()), 0, w, Some{0}}, 0, ys, w, ms, u, {==}, i, h0)))

# LEMMA. vs: behind the operation, sh: what Halt sets, us: what Top sets then; v1, w, u: the memory behind Halt, behind Top, and at the end. zs, ws: the run without Halt. y: where the collection goes on
def behind(+vs: Vs(), +zs: Vs(), +ws: Vs(), +us: Le.Sets(), +sh: Le.Sets(), +v1: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +y: U32, +c: U32, +r: Le.Room(vs), +s: La.Sets(La.Late.vars(), vs, zs), +f: {Ta.Free(Mv.All(us, sh), Ta.Inner()) == True{} : Bool}, +ag: Tw.Is(Ag.cleared(Le.Puts(sh, vs)), G.Again(), 1), +t: Lv.Ran(G.Top(), 0, Ag.none(Le.Puts(sh, vs)), v1, Mv.Topped(vs, us, sh), w),
  +h1: Tw.Is(vs, Ma.Code(), c), +hc: Tw.Is(Mv.Topped(vs, us, sh), Ma.Code(), c), +far: Far(c), +hn: Tw.Is(Mv.Topped(vs, us, sh), Ma.Next(), y), +h0: Tw.Is(Mv.Topped(vs, us, sh), Ma.Run(), 0), +h: Lv.Ran(Ta.End.code(), 0, zs, w, ws, u)) -> Behind(Le.Puts(sh, vs), v1, u, y):
  behind.of(vs, zs, us, sh, v1, w, u, y, c, r, s, f, ag, t, hc, far, hn, h0, mids(zs, w, ws, u, c, Sq.stays(La.Late.vars(), vs, zs, Ma.Code(), c, r, {==}, s, h1), far, h))
