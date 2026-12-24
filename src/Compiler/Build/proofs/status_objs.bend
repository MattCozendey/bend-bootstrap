# Object: how many bytes the functions of an object are
# =====================================================
#
# An object that Object makes of the functions fs has a function for each of them, with the
# bound on its code size (status_code.bend), its type, and few labels.

import Base
import ../../shared/wasm/kit.bend as Kt
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/proofs/out.bend as Ou
import ../../Link/proofs/object.bend as Oj
import ./kit.bend as K
import ./status_code.bend as Sc

# Functions
# ---------

# how many bytes the functions bs are, each one with its 8-byte header
def Bodies.room(bs: List<&2, Ob.Body>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(Lk.Body.room(b), Bodies.room(rest))

# whether the number of each type is less than n
def Bodies.low(bs: List<&2, Ob.Body>, +n: U32) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Ob.Body{t, _, _}, rest}:
      Bool.and(U32.is_lt(t, n), Bodies.low(rest, n))

# the same, and how often they name a label, for the functions fs of Emit
def Funs.room(fs: List<&2, Em.Body>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(16n+Sc.Fun.size(f), Funs.room(rest))

def Body.t_out(t: U32, xs: List<&2, Em.Instr>) -> U32:
  Ob.If.u32(U32.is_lt(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), 2147483648), u => t, u => 4294967295)

def Funs.low(fs: List<&2, Em.Body>, +n: U32) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Em.Body{t, _, xs}, rest}:
      Bool.and(U32.is_lt(Body.t_out(t, xs), n), Funs.low(rest, n))

def Funs.labs(fs: List<&2, Em.Body>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(Sc.Fun.labs(f), Funs.labs(rest))

# One function more
# -----------------

def with.room(o: Ob.Out, +t: U32, +n: Nat, +z: Nat, +bs: List<&2, Ob.Body>) -> {Bodies.room(Oj.Obj.bs(Ob.Obj.with(o, t, n, z, bs))) == Nat.add(16n+Ou.size(o), Bodies.room(bs)) : Nat}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

def with.count(o: Ob.Out, +t: U32, +n: Nat, +z: Nat, +bs: List<&2, Ob.Body>) -> {List.length(&2, Ob.Body, Oj.Obj.bs(Ob.Obj.with(o, t, n, z, bs))) == 1n+List.length(&2, Ob.Body, bs) : Nat}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

def with.low(o: Ob.Out, +t: U32, +n: Nat, +z: Nat, +bs: List<&2, Ob.Body>, +m: U32) -> {Bodies.low(Oj.Obj.bs(Ob.Obj.with(o, t, n, z, bs)), m) == Bool.and(U32.is_lt(t, m), Bodies.low(bs, m)) : Bool}:
  match o:
    case Ob.Out{_, _, _, _, _}:
      {==}

def add.room(b: Em.Body, o: Ob.Obj) -> Ou.Le(Bodies.room(Oj.Obj.bs(Ob.Obj.add(b, o))), Nat.add(16n+Sc.Fun.size(b), Bodies.room(Oj.Obj.bs(o)))):
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +z, +bs, +tb}:
      +b0 = {Em.Body{t, ls, xs} : Em.Body}
      +out = Sc.Fun.out(b0, tb)
      +to = Body.t_out(t, xs)
      %Equal.sym(Nat, Bodies.room(Oj.Obj.bs(Ob.Obj.with(out, to, n, z, bs))), Nat.add(16n+Ou.size(out), Bodies.room(bs)), with.room(out, to, n, z, bs)) : Ou.Le(_, Nat.add(16n+Sc.Fun.size(b0), Bodies.room(bs)))
      Sc.le.mono.l(16n+Ou.size(out), 16n+Sc.Fun.size(b0), Bodies.room(bs), Sc.fun.size(b0, tb))

def add.count(b: Em.Body, o: Ob.Obj) -> {List.length(&2, Ob.Body, Oj.Obj.bs(Ob.Obj.add(b, o))) == 1n+List.length(&2, Ob.Body, Oj.Obj.bs(o)) : Nat}:
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +z, +bs, +tb}:
      with.count(Sc.Fun.out(Em.Body{t, ls, xs}, tb), Body.t_out(t, xs), n, z, bs)

def add.labs(b: Em.Body, o: Ob.Obj) -> Ou.Le(Sc.Tabs.labs(Oj.Obj.tabs(Ob.Obj.add(b, o))), Nat.add(Sc.Fun.labs(b), Sc.Tabs.labs(Oj.Obj.tabs(o)))):
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+n, +z, +bs, +tb}:
      +to = Body.t_out(t, xs)
      %Equal.sym(Ob.Tables, Oj.Obj.tabs(Ob.Obj.with(Sc.Fun.out(Em.Body{t, ls, xs}, tb), to, n, z, bs)), Ou.tabs(Sc.Fun.out(Em.Body{t, ls, xs}, tb)), Oj.with.tabs(Sc.Fun.out(Em.Body{t, ls, xs}, tb), to, n, z, bs)) :
        Ou.Le(Sc.Tabs.labs(_), Nat.add(Sc.Code.labs(xs), Sc.Tabs.labs(tb)))
      Sc.fun.labs(Em.Body{t, ls, xs}, tb)

# All functions
# -------------

# FACT: at most how many bytes the functions fs are, after those of o
def adds.room(fs: List<&2, Em.Body>, +o: Ob.Obj) -> Ou.Le(Bodies.room(Oj.Obj.bs(Oj.adds(fs, o))), Nat.add(Funs.room(fs), Bodies.room(Oj.Obj.bs(o)))):
  match fs:
    case Nil{}:
      Kt.le.refl(Bodies.room(Oj.Obj.bs(o)))
    case Con{+f, +rest}:
      +n = {16n+Sc.Fun.size(f) : Nat}
      +m = Funs.room(rest)
      +a = Bodies.room(Oj.Obj.bs(o))
      +b = Bodies.room(Oj.Obj.bs(Ob.Obj.add(f, o)))
      Kt.le.trans(Bodies.room(Oj.Obj.bs(Oj.adds(rest, Ob.Obj.add(f, o)))), Nat.add(m, b), Nat.add(Nat.add(n, m), a), adds.room(rest, Ob.Obj.add(f, o)),
        (%Sc.swap(n, m, a) : Ou.Le(Nat.add(m, b), _); Kt.le.mono(m, b, Nat.add(n, a), add.room(f, o))))

# FACT: and how many functions there are
def adds.count(fs: List<&2, Em.Body>, +o: Ob.Obj) -> {List.length(&2, Ob.Body, Oj.Obj.bs(Oj.adds(fs, o))) == Nat.add(List.length(&2, Em.Body, fs), List.length(&2, Ob.Body, Oj.Obj.bs(o))) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      +n = List.length(&2, Em.Body, rest)
      +m = List.length(&2, Ob.Body, Oj.Obj.bs(o))
      Equal.trans(Nat, List.length(&2, Ob.Body, Oj.Obj.bs(Oj.adds(rest, Ob.Obj.add(f, o)))), Nat.add(n, List.length(&2, Ob.Body, Oj.Obj.bs(Ob.Obj.add(f, o)))), 1n+Nat.add(n, m), adds.count(rest, Ob.Obj.add(f, o)),
        (%Equal.sym(Nat, List.length(&2, Ob.Body, Oj.Obj.bs(Ob.Obj.add(f, o))), 1n+m, add.count(f, o)) : {Nat.add(n, _) == 1n+Nat.add(n, m) : Nat}; Kt.add.succ(n, m)))

def add.low(b: Em.Body, o: Ob.Obj, +n: U32, +rest: List<&2, Em.Body>, +h: {Funs.low(Con{b, rest}, n) == True{} : Bool}, g: {Bodies.low(Oj.Obj.bs(o), n) == True{} : Bool}) -> {Bodies.low(Oj.Obj.bs(Ob.Obj.add(b, o)), n) == True{} : Bool}:
  match b o:
    case Em.Body{+t, +ls, +xs} Ob.Obj{+k, +z, +bs, +tb}:
      +to = Body.t_out(t, xs)
      %Equal.sym(Bool, Bodies.low(Oj.Obj.bs(Ob.Obj.with(Sc.Fun.out(Em.Body{t, ls, xs}, tb), to, k, z, bs)), n), Bool.and(U32.is_lt(to, n), Bodies.low(bs, n)), with.low(Sc.Fun.out(Em.Body{t, ls, xs}, tb), to, k, z, bs, n)) : {_ == True{} : Bool}
      Kt.and.i(U32.is_lt(to, n), Bodies.low(bs, n), Kt.and.l(U32.is_lt(to, n), Funs.low(rest, n), h), g)

def low.rest(b: Em.Body, +rest: List<&2, Em.Body>, +n: U32, h: {Funs.low(Con{b, rest}, n) == True{} : Bool}) -> {Funs.low(rest, n) == True{} : Bool}:
  match b:
    case Em.Body{+t, _, +xs}:
      Kt.and.r(U32.is_lt(Body.t_out(t, xs), n), Funs.low(rest, n), h)

# FACT: the types stay below n
def adds.low(fs: List<&2, Em.Body>, +o: Ob.Obj, +n: U32, +h: {Funs.low(fs, n) == True{} : Bool}, g: {Bodies.low(Oj.Obj.bs(o), n) == True{} : Bool}) -> {Bodies.low(Oj.Obj.bs(Oj.adds(fs, o)), n) == True{} : Bool}:
  match fs:
    case Nil{}:
      g
    case Con{+f, +rest}:
      adds.low(rest, Ob.Obj.add(f, o), n, low.rest(f, rest, n, h), add.low(f, o, n, rest, h, g))

# FACT: at most how many labels are in the table
def adds.labs(fs: List<&2, Em.Body>, +o: Ob.Obj) -> Ou.Le(Sc.Tabs.labs(Oj.Obj.tabs(Oj.adds(fs, o))), Nat.add(Funs.labs(fs), Sc.Tabs.labs(Oj.Obj.tabs(o)))):
  match fs:
    case Nil{}:
      Kt.le.refl(Sc.Tabs.labs(Oj.Obj.tabs(o)))
    case Con{+f, +rest}:
      +n = Sc.Fun.labs(f)
      +m = Funs.labs(rest)
      +a = Sc.Tabs.labs(Oj.Obj.tabs(o))
      +b = Sc.Tabs.labs(Oj.Obj.tabs(Ob.Obj.add(f, o)))
      Kt.le.trans(Sc.Tabs.labs(Oj.Obj.tabs(Oj.adds(rest, Ob.Obj.add(f, o)))), Nat.add(m, b), Nat.add(Nat.add(n, m), a), adds.labs(rest, Ob.Obj.add(f, o)),
        (%Sc.swap(n, m, a) : Ou.Le(Nat.add(m, b), _); Kt.le.mono(m, b, Nat.add(n, a), add.labs(f, o))))
