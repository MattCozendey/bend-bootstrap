# selection: valid code, as types
# ===============================
#
# The tests of Native (Nt.Ins.is_valid) as types: a proof of one is a tuple of proofs
# for its parts.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Types
# -----

# how many calls each function of the runtime may be in
def Depths() -> List<&2, Nat>:
  [7n, 4n, 2n, 0n, 14n, 14n, 14n, 0n, 0n, 0n, 1n, 3n, 0n, 1n, 1n, 4n, 1n, 4n, 0n, 3n, 0n, 14n, 14n, 6n, 14n, 14n, 14n, 7n, 6n, 6n, 5n, 4n,
    14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 0n, 0n,
    14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n, 14n,
    0n, 0n, 0n, 1n, 1n, 0n, 3n, 1n, 2n, 1n, 1n, 2n, 2n, 2n, 1n, 0n, 0n, 0n, 0n, 0n, 1n,
    0n, 1n, 5n, 4n, 0n, 0n, 0n, 0n, 1n, 0n, 2n, 3n, 2n, 2n, 0n, 1n, 4n, 4n, 0n, 5n, 5n]

# the expression e, in a code that has bound n locals
def Exp.ok(e: Nt.Exp, +n: Nat) -> Data:
  match e:
    case Nt.Exp.loc{i}:
      T(Nat.is_lt(i, n))
    case Nt.Exp.imm{w}:
      T(Nt.Wd.is_const(w))
    case Nt.Exp.reg{i}:
      T(Nat.is_lt(i, 8n))
    case Nt.Exp.load{x, _}:
      Exp.ok(x, n)
    case Nt.Exp.field{_, x, _}:
      Exp.ok(x, n)
    case Nt.Exp.byte{x, y}:
      K.P2(Exp.ok(x, n), Exp.ok(y, n))
    case Nt.Exp.op{o, x, y}:
      K.P2(T(Nt.Op.is_valid(o)), K.P2(Exp.ok(x, n), Exp.ok(y, n)))
    case Nt.Exp.if{o, x, y, a, b}:
      K.P2(T(Nt.Test.is_valid(o)), K.P2(Exp.ok(x, n), K.P2(Exp.ok(y, n), K.P2(Exp.ok(a, n), Exp.ok(b, n)))))

def Exps.ok(es: List<&2, Nt.Exp>, +n: Nat) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      K.P2(Exp.ok(e, n), Exps.ok(rest, n))

# the function u of the runtime takes the words es, and may be called from a function of
# the largest bound
def Call.ok(u: Nat, es: List<&2, Nt.Exp>, fs: List<&2, Nt.Fun>) -> Data:
  T(Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Depths(), Nt.Call.limit()))

# the code c, which has bound n locals, in a function of the largest bound
def Ins.ok(c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>) -> Data:
  match c:
    case Nt.Ins.let{e, d}:
      K.P2(Exp.ok(e, n), Ins.ok(d, 1n+n, fs))
    case Nt.Ins.if{o, x, y, h, m}:
      K.P2(T(Nt.Test.is_valid(o)), K.P2(Exp.ok(x, n), K.P2(Exp.ok(y, n), K.P2(Ins.ok(h, n, fs), Ins.ok(m, n, fs)))))
    case Nt.Ins.cell{_, es, d}:
      K.P2(Exps.ok(es, n), Ins.ok(d, 1n+n, fs))
    case Nt.Ins.call{u, +es, d}:
      K.P2(Exps.ok(es, n), K.P2(Call.ok(u, es, fs), Ins.ok(d, 1n+n, fs)))
    case Nt.Ins.fix{o, x, y, a, u, +es, d}:
      K.P2(T(Nt.Test.is_valid(o)), K.P2(Exp.ok(x, n), K.P2(Exp.ok(y, n), K.P2(Exp.ok(a, n), K.P2(Exps.ok(es, n), K.P2(Call.ok(u, es, fs), Ins.ok(d, 1n+n, fs)))))))
    case Nt.Ins.store{a, _, e, d}:
      K.P2(Exp.ok(a, n), K.P2(Exp.ok(e, n), Ins.ok(d, n, fs)))
    case Nt.Ins.set{i, e, d}:
      K.P2(T(Nat.is_lt(i, 8n)), K.P2(Exp.ok(e, n), Ins.ok(d, n, fs)))
    case Nt.Ins.put{a, x, e, d}:
      K.P2(Exp.ok(a, n), K.P2(Exp.ok(x, n), K.P2(Exp.ok(e, n), Ins.ok(d, n, fs))))
    case Nt.Ins.grow{e, d}:
      K.P2(Exp.ok(e, n), Ins.ok(d, 1n+n, fs))
    case Nt.Ins.flat_get{e, d}:
      K.P2(Exp.ok(e, n), Ins.ok(d, 1n+n, fs))
    case Nt.Ins.flat_set{a, e, d}:
      K.P2(Exp.ok(a, n), K.P2(Exp.ok(e, n), Ins.ok(d, n, fs)))
    case Nt.Ins.flat_grow{e, d}:
      K.P2(Exp.ok(e, n), Ins.ok(d, 1n+n, fs))
    case Nt.Ins.jump{f, +es}:
      K.P2(Exps.ok(es, n), T(Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))))
    case Nt.Ins.goto{e, +es}:
      K.P2(Exp.ok(e, n), K.P2(Exps.ok(es, n), T(Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)))))
    case Nt.Ins.ret{e}:
      Exp.ok(e, n)
    case Nt.Ins.trap{}:
      Unit

# The tests
# ---------

def both(a: Bool, -b: Bool, h: T(a), g: T(b)) -> T(Bool.and(a, b)):
  K.and.i(a, b, h, g)

def exp.valid(e: Nt.Exp, +n: Nat, h: Exp.ok(e, n)) -> T(Nt.Exp.is_valid(e, n)):
  match e:
    case Nt.Exp.loc{_}:
      h
    case Nt.Exp.imm{_}:
      h
    case Nt.Exp.reg{_}:
      h
    case Nt.Exp.load{x, _}:
      exp.valid(x, n, h)
    case Nt.Exp.field{_, x, _}:
      exp.valid(x, n, h)
    case Nt.Exp.byte{+x, +y}:
      (a, b) = h
      both(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), exp.valid(x, n, a), exp.valid(y, n, b))
    case Nt.Exp.op{+o, +x, +y}:
      (a, (b, c)) = h
      both(Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), both(Nt.Op.is_valid(o), Nt.Exp.is_valid(x, n), a, exp.valid(x, n, b)), exp.valid(y, n, c))
    case Nt.Exp.if{+o, +x, +y, +u, +v}:
      (a, (b, (c, (d, e2)))) = h
      +t1 = Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n)
      +t2 = t1 && Nt.Exp.is_valid(y, n)
      +t3 = t2 && Nt.Exp.is_valid(u, n)
      both(t3, Nt.Exp.is_valid(v, n), both(t2, Nt.Exp.is_valid(u, n), both(t1, Nt.Exp.is_valid(y, n),
        both(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, n), a, exp.valid(x, n, b)), exp.valid(y, n, c)), exp.valid(u, n, d)), exp.valid(v, n, e2))

def exps.valid(es: List<&2, Nt.Exp>, +n: Nat, h: Exps.ok(es, n)) -> T(Nt.Exp.all_valid(es, n)):
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      (a, b) = h
      both(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), exp.valid(e, n, a), exps.valid(rest, n, b))

def min.le(a: Nat, b: Nat) -> Le(Nat.min(a, b), b):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.le(p, q)

def depth.le(f: Nt.Fn) -> Le(Nt.Fn.depth(f, Depths()), Nt.Call.limit()):
  match f:
    case Nt.Fn.rt{+u}:
      min.le(Maybe.default(&2, Nat, List.get(&2, Nat, Depths(), u), Nt.Call.limit()), Nt.Call.limit())
    case Nt.Fn.def{_, _, _}:
      {==}

def ins.valid(c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, h: Ins.ok(c, n, fs)) -> T(Nt.Ins.is_valid(c, n, fs, Depths(), Nt.Call.limit())):
  match c:
    case Nt.Ins.let{+e, +d}:
      (a, b) = h
      both(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(d, 1n+n, fs, Depths(), Nt.Call.limit()), exp.valid(e, n, a), ins.valid(d, 1n+n, fs, b))
    case Nt.Ins.if{+o, +x, +y, +u, +v}:
      (a, (b, (c2, (d, e)))) = h
      +t1 = Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n)
      +t2 = t1 && Nt.Exp.is_valid(y, n)
      +t3 = t2 && Nt.Ins.is_valid(u, n, fs, Depths(), Nt.Call.limit())
      both(t3, Nt.Ins.is_valid(v, n, fs, Depths(), Nt.Call.limit()), both(t2, Nt.Ins.is_valid(u, n, fs, Depths(), Nt.Call.limit()), both(t1, Nt.Exp.is_valid(y, n),
        both(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, n), a, exp.valid(x, n, b)), exp.valid(y, n, c2)), ins.valid(u, n, fs, d)), ins.valid(v, n, fs, e))
    case Nt.Ins.cell{_, +es, +d}:
      (a, b) = h
      both(Nt.Exp.all_valid(es, n), Nt.Ins.is_valid(d, 1n+n, fs, Depths(), Nt.Call.limit()), exps.valid(es, n, a), ins.valid(d, 1n+n, fs, b))
    case Nt.Ins.call{+u, +es, +d}:
      (a, (b, c2)) = h
      +t1 = Nt.Exp.all_valid(es, n)
      +t2 = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Depths(), Nt.Call.limit())
      both(t1 && t2, Nt.Ins.is_valid(d, 1n+n, fs, Depths(), Nt.Call.limit()), both(t1, t2, exps.valid(es, n, a), b), ins.valid(d, 1n+n, fs, c2))
    case Nt.Ins.fix{+o, +x, +y, +w, +u, +es, +d}:
      (a, (b, (c2, (d2, (e, (f, g)))))) = h
      +t1 = Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n)
      +t2 = t1 && Nt.Exp.is_valid(y, n)
      +t3 = t2 && Nt.Exp.is_valid(w, n)
      +t4 = t3 && Nt.Exp.all_valid(es, n)
      +t5 = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, Depths(), Nt.Call.limit())
      both(t4 && t5, Nt.Ins.is_valid(d, 1n+n, fs, Depths(), Nt.Call.limit()), both(t4, t5, both(t3, Nt.Exp.all_valid(es, n), both(t2, Nt.Exp.is_valid(w, n), both(t1, Nt.Exp.is_valid(y, n),
        both(Nt.Test.is_valid(o), Nt.Exp.is_valid(x, n), a, exp.valid(x, n, b)), exp.valid(y, n, c2)), exp.valid(w, n, d2)), exps.valid(es, n, e)), f), ins.valid(d, 1n+n, fs, g))
    case Nt.Ins.store{+x, _, +e, +d}:
      (a, (b, c2)) = h
      both(Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(d, n, fs, Depths(), Nt.Call.limit()),
        both(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), exp.valid(x, n, a), exp.valid(e, n, b)), ins.valid(d, n, fs, c2))
    case Nt.Ins.set{+i, +e, +d}:
      (a, (b, c2)) = h
      both(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(d, n, fs, Depths(), Nt.Call.limit()),
        both(Nat.is_lt(i, 8n), Nt.Exp.is_valid(e, n), a, exp.valid(e, n, b)), ins.valid(d, n, fs, c2))
    case Nt.Ins.put{+x, +y, +e, +d}:
      (a, (b, (c2, d2))) = h
      +t1 = Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n)
      both(t1 && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(d, n, fs, Depths(), Nt.Call.limit()),
        both(t1, Nt.Exp.is_valid(e, n), both(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), exp.valid(x, n, a), exp.valid(y, n, b)), exp.valid(e, n, c2)), ins.valid(d, n, fs, d2))
    case Nt.Ins.grow{+e, +d}:
      (a, b) = h
      both(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(d, 1n+n, fs, Depths(), Nt.Call.limit()), exp.valid(e, n, a), ins.valid(d, 1n+n, fs, b))
    case Nt.Ins.flat_get{+e, +d}:
      (a, b) = h
      both(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(d, 1n+n, fs, Depths(), Nt.Call.limit()), exp.valid(e, n, a), ins.valid(d, 1n+n, fs, b))
    case Nt.Ins.flat_set{+x, +e, +d}:
      (a, (b, c2)) = h
      both(Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(d, n, fs, Depths(), Nt.Call.limit()),
        both(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), exp.valid(x, n, a), exp.valid(e, n, b)), ins.valid(d, n, fs, c2))
    case Nt.Ins.flat_grow{+e, +d}:
      (a, b) = h
      both(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(d, 1n+n, fs, Depths(), Nt.Call.limit()), exp.valid(e, n, a), ins.valid(d, 1n+n, fs, b))
    case Nt.Ins.jump{+f, +es}:
      (a, b) = h
      +t1 = Nt.Exp.all_valid(es, n)
      +t2 = Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))
      both(t1 && t2, Nat.is_le(Nt.Fn.depth(f, Depths()), Nt.Call.limit()), both(t1, t2, exps.valid(es, n, a), b), depth.le(f))
    case Nt.Ins.goto{+e, +es}:
      (a, (b, c2)) = h
      +t1 = Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n)
      +t2 = Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es))
      both(t1 && t2, Nat.is_le(Nt.Call.limit(), Nt.Call.limit()), both(t1, t2, both(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(es, n), exp.valid(e, n, a), exps.valid(es, n, b)), c2), K.le.refl(Nt.Call.limit()))
    case Nt.Ins.ret{e}:
      exp.valid(e, n, h)
    case Nt.Ins.trap{}:
      {==}
