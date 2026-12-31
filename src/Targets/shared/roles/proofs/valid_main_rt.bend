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
import ../slots.bend as Ss
import ../collect.bend as Co
import ./valid_need.bend as N
import ./valid_fine.bend as F
import ./valid_grow.bend as G
import ./valid_role.bend as R
import ./valid_main_funs.bend as M
import ./valid_main_colls.bend as C

def Keep(f: Nt.Fun, +b: Nat, +s: Ss.Slots, +z: Rt.Layout) -> Nt.Fun:
  Co.Fun.keep(f, Ma.Code.collect(b), s, z, n => 0n, u => n => a => Co.Go.on(u, n, a))

def Keeps(fs: N.Funs(), +b: Nat, +s: Ss.Slots, +z: Rt.Layout) -> N.Funs():
  Co.Funs.keep(~(n => 0n), ~(u => n => a => Co.Go.on(u, n, a)), fs, Ma.Code.collect(b), s, z)

# what Runtime.role makes of a function
def Put(f: Nt.Fun, +b: Nat, +z: Rt.Layout) -> Nt.Fun:
  match f:
    case Nt.Fun{+g, n, c}:
      Bool.pick(Nt.Fun, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.run()}), Ma.Fun.run(b), Bool.pick(Nt.Fun, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.output()}), Ma.Fun.output(b, z), Nt.Fun{g, n, c}))

def Puts(fs: N.Funs(), +b: Nat, +s: Ss.Slots, +z: Rt.Layout) -> N.Funs():
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Put(Keep(f, b, s, z), b, z), Puts(rest, b, s, z)}

def role.con(f: Nt.Fun, +rest: N.Funs(), +b: Nat, +z: Rt.Layout) -> {Ma.Runtime.role(Con{f, rest}, b, z) == Con{Put(f, b, z), Ma.Runtime.role(rest, b, z)} : N.Funs()}:
  match f:
    case Nt.Fun{+g, +n, +c}:
      {==}

def role.puts(fs: N.Funs(), +b: Nat, +s: Ss.Slots, +z: Rt.Layout) -> {Ma.Runtime.role(Keeps(fs, b, s, z), b, z) == Puts(fs, b, s, z) : N.Funs()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +k = Keep(f, b, s, z)
      +g = Put(k, b, z)
      +ks = Keeps(rest, b, s, z)
      +rs = Ma.Runtime.role(ks, b, z)
      Equal.trans(N.Funs(), Ma.Runtime.role(Con{k, ks}, b, z), Con{g, rs}, Con{g, Puts(rest, b, s, z)}, role.con(k, ks, b, z),
        Equal.cong(N.Funs(), N.Funs(), r => Con{g, r}, rs, Puts(rest, b, s, z), role.puts(rest, b, s, z)))

# One function
# ------------

# the collection i has a place, and its name is none of the others that change
def Apart(+i: Nat) -> Bool:
  +f = {Nt.Fn.rt{Sl.Rt.collect(i)} : Nt.Fn}
  Nat.is_lt(i, 41n) && Bool.not(Nt.Fn.is_eq(f, Nt.Fn.rt{Rt.Rt.run()})) && Bool.not(Nt.Fn.is_eq(f, Nt.Fn.rt{Rt.Rt.output()}))

# e is the bound of the new function: al, ru, ou say which one it is, and m which collection
def Test(al: Bool, m: Maybe<&2, Nat>, ru: Bool, ou: Bool, +e: Nat) -> Bool:
  match al m ru ou:
    case True{} _ _ _:
      Nat.is_eq(e, 6n)
    case False{} Some{+i} _ _:
      Apart(i) && Nat.is_eq(e, 14n)
    case False{} None{} True{} _:
      Nat.is_eq(e, 14n)
    case False{} None{} False{} True{}:
      Nat.is_eq(e, 7n)
    case False{} None{} False{} False{}:
      True{}

def Goes(f: Nt.Fun, +e: Nat) -> Bool:
  match f:
    case Nt.Fun{+g, _, _}:
      Test(Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.alloc()}), Co.Collect.find(41n, 0n, g), Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.run()}), Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.output()}), e)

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
  K.P2(N.Is(Co.Fun.start(Ma.Code.collect(b), z), 6n, fs, ds), K.P2(N.Is(Ma.Fun.run(b), 14n, fs, ds), K.P2(N.Is(Ma.Fun.output(b, z), 7n, fs, ds), C.Colls(41n, 0n, b, s, fs, ds))))

def Of(al: Bool, m: Maybe<&2, Nat>, +f: Nt.Fun, +b: Nat, +s: Ss.Slots, +z: Rt.Layout) -> Nt.Fun:
  Bool.pick(Nt.Fun, al, Co.Fun.start(Ma.Code.collect(b), z), Co.Collect.or(m, Ma.Code.collect(b), s, n => 0n, u => n => a => Co.Go.on(u, n, a), f))

def coll.ok(+i: Nat, +e: Nat, +b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(), +t: V.T(Apart(i) && Nat.is_eq(e, 14n)), h: C.Colls(41n, 0n, b, s, fs, ds)) -> N.Is(Put(C.Coll(b, s, i), b, z), e, fs, ds):
  +f = {Nt.Fn.rt{Sl.Rt.collect(i)} : Nt.Fn}
  +x1 = Nat.is_lt(i, 41n)
  +y2 = Nt.Fn.is_eq(f, Nt.Fn.rt{Rt.Rt.run()})
  +y3 = Nt.Fn.is_eq(f, Nt.Fn.rt{Rt.Rt.output()})
  +ap = {K.and.l(Apart(i), Nat.is_eq(e, 14n), t) : V.T(x1 && Bool.not(y2) && Bool.not(y3))}
  +a2 = {K.and.l(x1 && Bool.not(y2), Bool.not(y3), ap) : V.T(x1 && Bool.not(y2))}
  %Equal.sym(Nat, e, 14n, K.eq.nat(e, 14n, K.and.r(Apart(i), Nat.is_eq(e, 14n), t))) : N.Is(Put(C.Coll(b, s, i), b, z), _, fs, ds)
  %Equal.sym(Bool, y2, False{}, K.not.t(y2, K.and.r(x1, Bool.not(y2), a2))) : N.Is(Bool.pick(Nt.Fun, _, Ma.Fun.run(b), Bool.pick(Nt.Fun, y3, Ma.Fun.output(b, z), C.Coll(b, s, i))), 14n, fs, ds)
  %Equal.sym(Bool, y3, False{}, K.not.t(y3, K.and.r(x1 && Bool.not(y2), Bool.not(y3), ap))) : N.Is(Bool.pick(Nt.Fun, _, Ma.Fun.output(b, z), C.Coll(b, s, i)), 14n, fs, ds)
  %G.add.zero(i) : N.Is(C.Coll(b, s, _), 14n, fs, ds)
  coll.at(41n, i, 0n, b, s, fs, ds, h, K.and.l(x1, Bool.not(y2), a2))

def one(al: Bool, m: Maybe<&2, Nat>, ru: Bool, ou: Bool, +g: Nt.Fn, +n: Nat, +c: Nt.Ins, +e: Nat, +b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(),
  +ea: {Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.alloc()}) == al : Bool}, +er: {Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.run()}) == ru : Bool}, +eo: {Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.output()}) == ou : Bool},
  +t: V.T(Test(al, m, ru, ou, e)), old: N.Is(Nt.Fun{g, n, c}, e, fs, ds), new: Has(b, s, z, fs, ds)) -> N.Is(Put(Of(al, m, Nt.Fun{g, n, c}, b, s, z), b, z), e, fs, ds):
  match al m ru ou ea er eo t old new:
    case True{} None{} True{} True{} _ _ _ +t _ Tuple{x, _}:
      %Equal.sym(Nat, e, 6n, K.eq.nat(e, 6n, t)) : N.Is(Put(Co.Fun.start(Ma.Code.collect(b), z), b, z), _, fs, ds)
      x
    case True{} None{} True{} False{} _ _ _ +t _ Tuple{x, _}:
      %Equal.sym(Nat, e, 6n, K.eq.nat(e, 6n, t)) : N.Is(Put(Co.Fun.start(Ma.Code.collect(b), z), b, z), _, fs, ds)
      x
    case True{} None{} False{} True{} _ _ _ +t _ Tuple{x, _}:
      %Equal.sym(Nat, e, 6n, K.eq.nat(e, 6n, t)) : N.Is(Put(Co.Fun.start(Ma.Code.collect(b), z), b, z), _, fs, ds)
      x
    case True{} None{} False{} False{} _ _ _ +t _ Tuple{x, _}:
      %Equal.sym(Nat, e, 6n, K.eq.nat(e, 6n, t)) : N.Is(Put(Co.Fun.start(Ma.Code.collect(b), z), b, z), _, fs, ds)
      x
    case True{} Some{_} True{} True{} _ _ _ +t _ Tuple{x, _}:
      %Equal.sym(Nat, e, 6n, K.eq.nat(e, 6n, t)) : N.Is(Put(Co.Fun.start(Ma.Code.collect(b), z), b, z), _, fs, ds)
      x
    case True{} Some{_} True{} False{} _ _ _ +t _ Tuple{x, _}:
      %Equal.sym(Nat, e, 6n, K.eq.nat(e, 6n, t)) : N.Is(Put(Co.Fun.start(Ma.Code.collect(b), z), b, z), _, fs, ds)
      x
    case True{} Some{_} False{} True{} _ _ _ +t _ Tuple{x, _}:
      %Equal.sym(Nat, e, 6n, K.eq.nat(e, 6n, t)) : N.Is(Put(Co.Fun.start(Ma.Code.collect(b), z), b, z), _, fs, ds)
      x
    case True{} Some{_} False{} False{} _ _ _ +t _ Tuple{x, _}:
      %Equal.sym(Nat, e, 6n, K.eq.nat(e, 6n, t)) : N.Is(Put(Co.Fun.start(Ma.Code.collect(b), z), b, z), _, fs, ds)
      x
    case False{} Some{+i} True{} True{} _ _ _ +t _ Tuple{_, Tuple{_, Tuple{_, x}}}:
      coll.ok(i, e, b, s, z, fs, ds, t, x)
    case False{} Some{+i} True{} False{} _ _ _ +t _ Tuple{_, Tuple{_, Tuple{_, x}}}:
      coll.ok(i, e, b, s, z, fs, ds, t, x)
    case False{} Some{+i} False{} True{} _ _ _ +t _ Tuple{_, Tuple{_, Tuple{_, x}}}:
      coll.ok(i, e, b, s, z, fs, ds, t, x)
    case False{} Some{+i} False{} False{} _ _ _ +t _ Tuple{_, Tuple{_, Tuple{_, x}}}:
      coll.ok(i, e, b, s, z, fs, ds, t, x)
    case False{} None{} True{} True{} _ +er _ +t _ Tuple{_, Tuple{x, _}}:
      %Equal.sym(Bool, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.run()}), True{}, er) : N.Is(Bool.pick(Nt.Fun, _, Ma.Fun.run(b), Bool.pick(Nt.Fun, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.output()}), Ma.Fun.output(b, z), Nt.Fun{g, n, c})), e, fs, ds)
      %Equal.sym(Nat, e, 14n, K.eq.nat(e, 14n, t)) : N.Is(Ma.Fun.run(b), _, fs, ds)
      x
    case False{} None{} True{} False{} _ +er _ +t _ Tuple{_, Tuple{x, _}}:
      %Equal.sym(Bool, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.run()}), True{}, er) : N.Is(Bool.pick(Nt.Fun, _, Ma.Fun.run(b), Bool.pick(Nt.Fun, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.output()}), Ma.Fun.output(b, z), Nt.Fun{g, n, c})), e, fs, ds)
      %Equal.sym(Nat, e, 14n, K.eq.nat(e, 14n, t)) : N.Is(Ma.Fun.run(b), _, fs, ds)
      x
    case False{} None{} False{} True{} _ +er +eo +t _ Tuple{_, Tuple{_, Tuple{x, _}}}:
      %Equal.sym(Bool, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.run()}), False{}, er) : N.Is(Bool.pick(Nt.Fun, _, Ma.Fun.run(b), Bool.pick(Nt.Fun, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.output()}), Ma.Fun.output(b, z), Nt.Fun{g, n, c})), e, fs, ds)
      %Equal.sym(Bool, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.output()}), True{}, eo) : N.Is(Bool.pick(Nt.Fun, _, Ma.Fun.output(b, z), Nt.Fun{g, n, c}), e, fs, ds)
      %Equal.sym(Nat, e, 7n, K.eq.nat(e, 7n, t)) : N.Is(Ma.Fun.output(b, z), _, fs, ds)
      x
    case False{} None{} False{} False{} _ +er +eo _ old _:
      %Equal.sym(Bool, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.run()}), False{}, er) : N.Is(Bool.pick(Nt.Fun, _, Ma.Fun.run(b), Bool.pick(Nt.Fun, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.output()}), Ma.Fun.output(b, z), Nt.Fun{g, n, c})), e, fs, ds)
      %Equal.sym(Bool, Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.output()}), False{}, eo) : N.Is(Bool.pick(Nt.Fun, _, Ma.Fun.output(b, z), Nt.Fun{g, n, c}), e, fs, ds)
      old

def fun.ok(f: Nt.Fun, +e: Nat, +b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fs: N.Funs(), +ds: N.Nats(), +t: V.T(Goes(f, e)), old: N.Is(f, e, fs, ds), new: Has(b, s, z, fs, ds)) -> N.Is(Put(Keep(f, b, s, z), b, z), e, fs, ds):
  match f t old:
    case Nt.Fun{+g, +n, +c} +t old:
      one(Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.alloc()}), Co.Collect.find(41n, 0n, g), Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.run()}), Nt.Fn.is_eq(g, Nt.Fn.rt{Rt.Rt.output()}), g, n, c, e, b, s, z, fs, ds, {==}, {==}, {==}, t, old, new)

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
  Ma.Runtime.role(Co.Runtime.funs(~(n => 0n), ~(u => n => a => Co.Go.on(u, n, a)), Ma.Code.collect(b), y), b, Ss.Layout.role(y))

def new.ok(+b: Nat, +s: Ss.Slots, +z: Rt.Layout, +fine: F.Fine(z, s), +fs: N.Funs(), +ds: N.Nats(), +know: N.Know(M.Rows(b), fs, ds)) -> Has(b, s, z, fs, ds):
  (M.start.ok(b, z, s, fine, fs, ds, know), (M.run.ok(b, z, s, fine, fs, ds, know), (M.output.ok(b, z, s, fine, fs, ds, know), C.colls.ok(b, z, s, fine, fs, ds, know))))

# it has the names of the one before
def same(+b: Nat, +y: Rt.Layout) -> V.T(R.are.same(Rt.Runtime.funs.of(Ss.Layout.role(y)), Funs(b, y))):
  {==}

# FACT: the functions of the runtime of a role are valid, where those of the runtime for its layout are
def ok(+b: Nat, +y: Rt.Layout, +fine: F.Fine(Ss.Layout.role(y), Ss.Slots.of(y)), +fs: N.Funs(), +ds: N.Nats(), +know: N.Know(M.Rows(b), fs, ds), old: N.Are(Rt.Runtime.funs.of(Ss.Layout.role(y)), R.First(), fs, ds)) ->
  N.Are(Funs(b, y), R.First(), fs, ds):
  +z = Ss.Layout.role(y)
  +s = Ss.Slots.of(y)
  +r = Rt.Runtime.funs.of(z)
  %Equal.sym(N.Funs(), Ma.Runtime.role(Keeps(r, b, s, z), b, z), Puts(r, b, s, z), role.puts(r, b, s, z)) : N.Are(_, R.First(), fs, ds)
  funs.ok(r, R.First(), b, s, z, fs, ds, {==}, old, new.ok(b, s, z, fine, fs, ds, know))
