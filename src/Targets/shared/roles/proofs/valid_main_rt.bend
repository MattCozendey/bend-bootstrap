# roles: the runtime of the main is valid
# =======================================
#
# A role has its own functions in place of the collections, of the first function that gets memory, and of those that a step starts
# and ends with.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../main.bend as Ma
import ../../../Pair/tuning.bend as Tu
import ../slots.bend as Ss
import ../collect.bend as Co
import ./valid_need.bend as N
import ./valid_fine.bend as F
import ./valid_grow.bend as G
import ./valid_role.bend as R
import ./valid_main_funs.bend as M
import ./valid_main_colls.bend as C

def Keep(f: Nt.Fun, +b: Nat, +s: Ss.Slots, +z: Rt.Layout) -> Nt.Fun:
  Co.Fun.keep(f, Ma.Code.collect(b), s, z, n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a))

def Keeps(fs: N.Funs(), +b: Nat, +s: Ss.Slots, +z: Rt.Layout) -> N.Funs():
  Co.Funs.keep(~(n => 0n), ~(c => Ma.Mark.off(c)), ~(u => n => a => Ma.Collect.on(u, n, a)), fs, Ma.Code.collect(b), s, z)

# what Runtime.role makes of a function
def Put(f: Nt.Fun, +b: Nat, +z: Rt.Layout) -> Nt.Fun:
  Ma.Fun.role(f, b, z, Tu.pays())

def Puts(fs: N.Funs(), +b: Nat, +s: Ss.Slots, +z: Rt.Layout) -> N.Funs():
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Put(Keep(f, b, s, z), b, z), Puts(rest, b, s, z)}

def role.con(+f: Nt.Fun, +rest: N.Funs(), +b: Nat, +z: Rt.Layout) -> {Ma.Runtime.role(Con{f, rest}, b, z, Tu.pays()) == Con{Put(f, b, z), Ma.Runtime.role(rest, b, z, Tu.pays())} : N.Funs()}:
  {==}

def role.puts(fs: N.Funs(), +b: Nat, +s: Ss.Slots, +z: Rt.Layout) -> {Ma.Runtime.role(Keeps(fs, b, s, z), b, z, Tu.pays()) == Puts(fs, b, s, z) : N.Funs()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +k = Keep(f, b, s, z)
      +g = Put(k, b, z)
      +ks = Keeps(rest, b, s, z)
      +rs = Ma.Runtime.role(ks, b, z, Tu.pays())
      Equal.trans(N.Funs(), Ma.Runtime.role(Con{k, ks}, b, z, Tu.pays()), Con{g, rs}, Con{g, Puts(rest, b, s, z)}, role.con(k, ks, b, z),
        Equal.cong(N.Funs(), N.Funs(), r => Con{g, r}, rs, Puts(rest, b, s, z), role.puts(rest, b, s, z)))

# One function
# ------------

# the collection i has a place, and its name is none of the others that change
def Apart(+i: Nat) -> Bool:
  +j = Sl.Rt.collect(i)
  Nat.is_lt(i, 41n) && Bool.not(Nat.is_eq(j, Rt.Rt.run())) && Bool.not(Nat.is_eq(j, Rt.Rt.output())) && Bool.not(Nat.is_eq(j, Rt.Rt.turn())) && Bool.not(Nat.is_eq(j, Sl.Rt.done()))

# e is the bound of the new function, which is Rt.run, Rt.output, Rt.turn or another one
def Test.role(ru: Bool, ou: Bool, tu: Bool, +e: Nat) -> Bool:
  match ru ou tu:
    case True{} _ _:
      Nat.is_eq(e, 14n)
    case False{} True{} _:
      Nat.is_eq(e, 7n)
    case False{} False{} True{}:
      Nat.is_eq(e, 14n)
    case False{} False{} False{}:
      True{}

def Test.coll(m: Maybe<&2, Nat>, r: Bool, +e: Nat) -> Bool:
  match m:
    case Some{+i}:
      Apart(i) && Nat.is_eq(e, 14n)
    case None{}:
      r

def Test(al: Bool, r: Bool, +e: Nat) -> Bool:
  match al:
    case True{}:
      Nat.is_eq(e, 6n)
    case False{}:
      r

def Goes.rt(+i: Nat, +e: Nat) -> Bool:
  Test(Nat.is_eq(i, Rt.Rt.alloc()), Test.coll(Co.Collect.find(41n, 0n, Nt.Fn.rt{i}), Test.role(Nat.is_eq(i, Rt.Rt.run()), Nat.is_eq(i, Rt.Rt.output()), Nat.is_eq(i, Rt.Rt.turn()), e), e), e)

def Goes(f: Nt.Fun, +e: Nat) -> Bool:
  match f:
    case Nt.Fun{Nt.Fn.rt{+i}, _, _}:
      Goes.rt(i, e)
    case Nt.Fun{Nt.Fn.def{_, _, _}, _, _}:
      False{}

def All.go(fs: N.Funs(), es: N.Nats()) -> Bool:
  match fs es:
    case Nil{} Nil{}:
      True{}
    case Con{f, rest} Con{+e, es}:
      Goes(f, e) && All.go(rest, es)
    case _ _:
      False{}

def coll.at(n: Nat, j: Nat, +i: Nat, +b: Nat, +s: Ss.Slots, +fs: N.Funs(), +ds: N.Nats(), h: C.Colls(n, i, b, s, fs, ds), l: V.T(Nat.is_lt(j, n))) -> N.Is(C.Coll(b, s, Nat.add(j, i)), 14n, fs, ds):
  match n j h l:
    case 0n +j _ l:
      K.lt.zero(N.Is(C.Coll(b, s, Nat.add(j, i)), 14n, fs, ds), j, l)
    case 1n+_ 0n Tuple{x, _} _:
      x
    case 1n+(+p) 1n+(+q) Tuple{_, h} l:
      %Equal.sym(Nat, 1n+Nat.add(q, i), Nat.add(q, 1n+i), G.add.succ(q, i)) : N.Is(C.Coll(b, s, _), 14n, fs, ds)
      coll.at(p, q, 1n+i, b, s, fs, ds, h, l)

# the new functions
def Has(+b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats()) -> Data:
  K.P2(N.Is(Co.Fun.start(Ma.Code.collect(b), z), 6n, fs, ds), K.P2(N.Is(Ma.Fun.run(b), 14n, fs, ds), K.P2(N.Is(Ma.Fun.output(b, z), 7n, fs, ds), K.P2(N.Is(Ma.Fun.turn(Tu.pays()), 14n, fs, ds), C.Colls(41n, 0n, b, s, fs, ds)))))

# what Fun.role makes of the function i, by what i is
def As(ru: Bool, ou: Bool, tu: Bool, dn: Bool, +i: Nat, +n: Nat, +c: Nt.Ins, +b: Nat, +z: Rt.Layout) -> Nt.Fun:
  Bool.pick(Nt.Fun, ru, Ma.Fun.run(b), Bool.pick(Nt.Fun, ou, Ma.Fun.output(b, z), Bool.pick(Nt.Fun, tu, Ma.Fun.turn(Tu.pays()), Nt.Fun{Nt.Fn.rt{i}, n, Bool.pick(Nt.Ins, dn, Ma.Mark.off(c), c)})))

def as.eq(+i: Nat, +n: Nat, +c: Nt.Ins, +b: Nat, +z: Rt.Layout) -> {As(Nat.is_eq(i, Rt.Rt.run()), Nat.is_eq(i, Rt.Rt.output()), Nat.is_eq(i, Rt.Rt.turn()), Nat.is_eq(i, Sl.Rt.done()), i, n, c, b, z) == Put(Nt.Fun{Nt.Fn.rt{i}, n, c}, b, z) : Nt.Fun}:
  {==}

def as.ok(ru: Bool, ou: Bool, tu: Bool, dn: Bool, +i: Nat, +n: Nat, +c: Nt.Ins, +e: Nat, +b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(), +t: V.T(Test.role(ru, ou, tu, e)), old: N.Is(Nt.Fun{Nt.Fn.rt{i}, n, c}, e, fs, ds), new: Has(b, s, z, fs, ds)) ->
  N.Is(As(ru, ou, tu, dn, i, n, c, b, z), e, fs, ds):
  match ru ou tu dn t old new:
    case True{} _ _ _ +t _ Tuple{_, Tuple{x, _}}:
      %Equal.sym(Nat, e, 14n, K.eq.nat(e, 14n, t)) : N.Is(Ma.Fun.run(b), _, fs, ds)
      x
    case False{} True{} _ _ +t _ Tuple{_, Tuple{_, Tuple{x, _}}}:
      %Equal.sym(Nat, e, 7n, K.eq.nat(e, 7n, t)) : N.Is(Ma.Fun.output(b, z), _, fs, ds)
      x
    case False{} False{} True{} _ +t _ Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}:
      %Equal.sym(Nat, e, 14n, K.eq.nat(e, 14n, t)) : N.Is(Ma.Fun.turn(Tu.pays()), _, fs, ds)
      x
    case False{} False{} False{} True{} _ old _:
      old
    case False{} False{} False{} False{} _ old _:
      old

def Of(al: Bool, m: Maybe<&2, Nat>, +f: Nt.Fun, +b: Nat, +s: Ss.Slots, +z: Rt.Layout) -> Nt.Fun:
  Bool.pick(Nt.Fun, al, Co.Fun.start(Ma.Code.collect(b), z), Co.Collect.or(m, Ma.Code.collect(b), s, n => 0n, c => Ma.Mark.off(c), u => n => a => Ma.Collect.on(u, n, a), f))

# a function with none of these numbers stays
def stay.if(ru: Bool, ou: Bool, tu: Bool, dn: Bool, +i: Nat, +n: Nat, +c: Nt.Ins, +e: Nat, +b: Nat, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(), +t: V.T(Bool.not(ru) && Bool.not(ou) && Bool.not(tu) && Bool.not(dn)), old: N.Is(Nt.Fun{Nt.Fn.rt{i}, n, c}, e, fs, ds)) ->
  N.Is(As(ru, ou, tu, dn, i, n, c, b, z), e, fs, ds):
  match ru ou tu dn t:
    case False{} False{} False{} False{} _:
      old
    case False{} False{} False{} True{} t:
      K.ff(N.Is(As(False{}, False{}, False{}, True{}, i, n, c, b, z), e, fs, ds), t)
    case False{} False{} True{} False{} t:
      K.ff(N.Is(As(False{}, False{}, True{}, False{}, i, n, c, b, z), e, fs, ds), t)
    case False{} False{} True{} True{} t:
      K.ff(N.Is(As(False{}, False{}, True{}, True{}, i, n, c, b, z), e, fs, ds), t)
    case False{} True{} False{} False{} t:
      K.ff(N.Is(As(False{}, True{}, False{}, False{}, i, n, c, b, z), e, fs, ds), t)
    case False{} True{} False{} True{} t:
      K.ff(N.Is(As(False{}, True{}, False{}, True{}, i, n, c, b, z), e, fs, ds), t)
    case False{} True{} True{} False{} t:
      K.ff(N.Is(As(False{}, True{}, True{}, False{}, i, n, c, b, z), e, fs, ds), t)
    case False{} True{} True{} True{} t:
      K.ff(N.Is(As(False{}, True{}, True{}, True{}, i, n, c, b, z), e, fs, ds), t)
    case True{} False{} False{} False{} t:
      K.ff(N.Is(As(True{}, False{}, False{}, False{}, i, n, c, b, z), e, fs, ds), t)
    case True{} False{} False{} True{} t:
      K.ff(N.Is(As(True{}, False{}, False{}, True{}, i, n, c, b, z), e, fs, ds), t)
    case True{} False{} True{} False{} t:
      K.ff(N.Is(As(True{}, False{}, True{}, False{}, i, n, c, b, z), e, fs, ds), t)
    case True{} False{} True{} True{} t:
      K.ff(N.Is(As(True{}, False{}, True{}, True{}, i, n, c, b, z), e, fs, ds), t)
    case True{} True{} False{} False{} t:
      K.ff(N.Is(As(True{}, True{}, False{}, False{}, i, n, c, b, z), e, fs, ds), t)
    case True{} True{} False{} True{} t:
      K.ff(N.Is(As(True{}, True{}, False{}, True{}, i, n, c, b, z), e, fs, ds), t)
    case True{} True{} True{} False{} t:
      K.ff(N.Is(As(True{}, True{}, True{}, False{}, i, n, c, b, z), e, fs, ds), t)
    case True{} True{} True{} True{} t:
      K.ff(N.Is(As(True{}, True{}, True{}, True{}, i, n, c, b, z), e, fs, ds), t)

def coll.code(f: Nt.Fun) -> Nt.Ins:
  match f:
    case Nt.Fun{_, _, c}:
      c

def first(+b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(), h: Has(b, s, z, fs, ds)) -> N.Is(Co.Fun.start(Ma.Code.collect(b), z), 6n, fs, ds):
  match h:
    case Tuple{x, _}:
      x

def colls(+b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(), h: Has(b, s, z, fs, ds)) -> C.Colls(41n, 0n, b, s, fs, ds):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}:
      x

def coll.ok(+i: Nat, +e: Nat, +b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(), +t: V.T(Apart(i) && Nat.is_eq(e, 14n)), h: C.Colls(41n, 0n, b, s, fs, ds)) -> N.Is(Put(C.Coll(b, s, i), b, z), e, fs, ds):
  +j = Sl.Rt.collect(i)
  +x1 = Nat.is_lt(i, 41n)
  +y2 = Bool.not(Nat.is_eq(j, Rt.Rt.run()))
  +y3 = Bool.not(Nat.is_eq(j, Rt.Rt.output()))
  +y4 = Bool.not(Nat.is_eq(j, Rt.Rt.turn()))
  +y5 = Bool.not(Nat.is_eq(j, Sl.Rt.done()))
  +a5 = {K.and.l(Apart(i), Nat.is_eq(e, 14n), t) : V.T(x1 && y2 && y3 && y4 && y5)}
  +a4 = {K.and.l(x1 && y2 && y3 && y4, y5, a5) : V.T(x1 && y2 && y3 && y4)}
  +a3 = {K.and.l(x1 && y2 && y3, y4, a4) : V.T(x1 && y2 && y3)}
  +a2 = {K.and.l(x1 && y2, y3, a3) : V.T(x1 && y2)}
  %Equal.sym(Nat, e, 14n, K.eq.nat(e, 14n, K.and.r(Apart(i), Nat.is_eq(e, 14n), t))) : N.Is(Put(C.Coll(b, s, i), b, z), _, fs, ds)
  stay.if(Nat.is_eq(j, Rt.Rt.run()), Nat.is_eq(j, Rt.Rt.output()), Nat.is_eq(j, Rt.Rt.turn()), Nat.is_eq(j, Sl.Rt.done()), j, 2n+i, coll.code(C.Coll(b, s, i)), 14n, b, z, fs, ds,
    K.and.i(y2 && y3 && y4, y5, K.and.i(y2 && y3, y4, K.and.i(y2, y3, K.and.r(x1, y2, a2), K.and.r(x1 && y2, y3, a3)), K.and.r(x1 && y2 && y3, y4, a4)), K.and.r(x1 && y2 && y3 && y4, y5, a5)),
    (%G.add.zero(i) : N.Is(C.Coll(b, s, _), 14n, fs, ds); coll.at(41n, i, 0n, b, s, fs, ds, h, K.and.l(x1, y2, a2))))

def coll.with(m: Maybe<&2, Nat>, +i: Nat, +n: Nat, +c: Nt.Ins, +e: Nat, +b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(),
  +t: V.T(Test.coll(m, Test.role(Nat.is_eq(i, Rt.Rt.run()), Nat.is_eq(i, Rt.Rt.output()), Nat.is_eq(i, Rt.Rt.turn()), e), e)), old: N.Is(Nt.Fun{Nt.Fn.rt{i}, n, c}, e, fs, ds), +new: Has(b, s, z, fs, ds)) ->
  N.Is(Put(Of(False{}, m, Nt.Fun{Nt.Fn.rt{i}, n, c}, b, s, z), b, z), e, fs, ds):
  match m t:
    case Some{+j} +t:
      coll.ok(j, e, b, s, z, fs, ds, t, colls(b, s, z, fs, ds, new))
    case None{} +t:
      as.ok(Nat.is_eq(i, Rt.Rt.run()), Nat.is_eq(i, Rt.Rt.output()), Nat.is_eq(i, Rt.Rt.turn()), Nat.is_eq(i, Sl.Rt.done()), i, n, c, e, b, s, z, fs, ds, t, old, new)

def one(al: Bool, +i: Nat, +n: Nat, +c: Nt.Ins, +e: Nat, +b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(),
  +t: V.T(Test(al, Test.coll(Co.Collect.find(41n, 0n, Nt.Fn.rt{i}), Test.role(Nat.is_eq(i, Rt.Rt.run()), Nat.is_eq(i, Rt.Rt.output()), Nat.is_eq(i, Rt.Rt.turn()), e), e), e)), old: N.Is(Nt.Fun{Nt.Fn.rt{i}, n, c}, e, fs, ds), +new: Has(b, s, z, fs, ds)) ->
  N.Is(Put(Of(al, Co.Collect.find(41n, 0n, Nt.Fn.rt{i}), Nt.Fun{Nt.Fn.rt{i}, n, c}, b, s, z), b, z), e, fs, ds):
  match al t:
    case True{} +t:
      %Equal.sym(Nat, e, 6n, K.eq.nat(e, 6n, t)) : N.Is(Put(Co.Fun.start(Ma.Code.collect(b), z), b, z), _, fs, ds)
      first(b, s, z, fs, ds, new)
    case False{} +t:
      coll.with(Co.Collect.find(41n, 0n, Nt.Fn.rt{i}), i, n, c, e, b, s, z, fs, ds, t, old, new)

def fun.ok(f: Nt.Fun, +e: Nat, +b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(), +t: V.T(Goes(f, e)), old: N.Is(f, e, fs, ds), +new: Has(b, s, z, fs, ds)) -> N.Is(Put(Keep(f, b, s, z), b, z), e, fs, ds):
  match f t old:
    case Nt.Fun{Nt.Fn.rt{+i}, +n, +c} +t old:
      one(Nat.is_eq(i, Rt.Rt.alloc()), i, n, c, e, b, s, z, fs, ds, t, old, new)
    case Nt.Fun{Nt.Fn.def{+x, +y, +k}, +n, +c} t _:
      K.ff(N.Is(Put(Keep(Nt.Fun{Nt.Fn.def{x, y, k}, n, c}, b, s, z), b, z), e, fs, ds), t)

def funs.ok(xs: N.Funs(), es: N.Nats(), +b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(), +t: V.T(All.go(xs, es)), old: N.Are(xs, es, fs, ds), +new: Has(b, s, z, fs, ds)) -> N.Are(Puts(xs, b, s, z), es, fs, ds):
  match xs es t old:
    case Nil{} Nil{} _ _:
      Unit{}
    case Con{+f, +rest} Con{+e, +more} +t Tuple{a, old}:
      (fun.ok(f, e, b, s, z, fs, ds, K.and.l(Goes(f, e), All.go(rest, more), t), a, new), funs.ok(rest, more, b, s, z, fs, ds, K.and.r(Goes(f, e), All.go(rest, more), t), old, new))
    case Nil{} Con{_, _} t _:
      K.ff(N.Are(Nil{}, es, fs, ds), t)
    case Con{+f, +rest} Nil{} t _:
      K.ff(Empty, t)

# The runtime
# -----------

def Funs(+b: Nat, +y: Rt.Layout) -> N.Funs():
  Ma.Runtime.role(Co.Runtime.funs(~(n => 0n), ~(c => Ma.Mark.off(c)), ~(u => n => a => Ma.Collect.on(u, n, a)), Ma.Code.collect(b), y), b, Ss.Layout.role(y), Tu.pays())

# the function at the place k is valid
def At(xs: N.Funs(), es: N.Nats(), k: Nat, +fs: N.Funs(), +ds: N.Nats()) -> Data:
  match xs es k:
    case Con{f, _} Con{+e, _} 0n:
      N.Is(f, e, fs, ds)
    case Con{_, rest} Con{_, more} 1n+p:
      At(rest, more, p, fs, ds)
    case _ _ _:
      Unit

def at(xs: N.Funs(), es: N.Nats(), k: Nat, +fs: N.Funs(), +ds: N.Nats(), h: N.Are(xs, es, fs, ds)) -> At(xs, es, k, fs, ds):
  match xs es k h:
    case Con{_, _} Con{_, _} 0n Tuple{x, _}:
      x
    case Con{_, +rest} Con{_, +more} 1n+(+p) Tuple{_, h}:
      at(rest, more, p, fs, ds, h)
    case Nil{} Nil{} _ _:
      Unit{}
    case Nil{} Con{_, _} _ _:
      Unit{}
    case Con{_, _} Nil{} _ _:
      Unit{}

# Rt.turn goes on as before, after the mark
def turn.ok(+z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(), h: N.Is(Rt.Fun.turn(), 14n, fs, ds)) -> N.Is(Ma.Fun.turn(Tu.pays()), 14n, fs, ds):
  match h:
    case Tuple{_, x}:
      ({==}, x)

def new.ok(+b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), +know: N.Know(M.Rows(b), fs, ds), old: N.Is(Rt.Fun.turn(), 14n, fs, ds)) -> Has(b, s, z, fs, ds):
  (M.start.ok(b, z, s, fine, fs, ds, know), (M.run.ok(b, z, s, fine, fs, ds, know), (M.output.ok(b, z, s, fine, fs, ds, know), (turn.ok(z, fs, ds, old), C.colls.ok(b, z, s, fine, fs, ds, know)))))

# it has the names of the one before
def same(+b: Nat, +y: Rt.Layout) -> V.T(R.are.same(Rt.Runtime.funs.of(Ss.Layout.role(y)), Funs(b, y))):
  {==}

# FACT: the functions of the runtime of a role are valid, where those of the runtime for its layout are
def ok(+b: Nat, +y: Rt.Layout, +fine: F.Fine(Ss.Layout.role(y), Ss.Slots.of(y)), +fs: N.Funs(), +ds: N.Nats(), +know: N.Know(M.Rows(b), fs, ds), +old: N.Are(Rt.Runtime.funs.of(Ss.Layout.role(y)), R.First(), fs, ds)) ->
  N.Are(Funs(b, y), R.First(), fs, ds):
  +z = Ss.Layout.role(y)
  +s = Ss.Slots.of(y)
  +r = Rt.Runtime.funs.of(z)
  %Equal.sym(N.Funs(), Ma.Runtime.role(Keeps(r, b, s, z), b, z, Tu.pays()), Puts(r, b, s, z), role.puts(r, b, s, z)) : N.Are(_, R.First(), fs, ds)
  funs.ok(r, R.First(), b, s, z, fs, ds, {==}, old, new.ok(b, s, z, fine, fs, ds, know, at(r, R.First(), 26n, fs, ds, old)))
