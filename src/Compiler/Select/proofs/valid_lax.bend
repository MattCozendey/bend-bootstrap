# selection: valid code, but for its numbers
# ==========================================
#
# The test of Native for a code (Nt.Ins.is_valid) without the question whether a number
# in it fits in a word, and the list of these numbers. Bend evaluates the first one for
# any layout of the memory; the numbers of the layout are too large to count up to.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./valid.bend as V

# Numbers
# -------

def Wd.is_num(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.num{_}:
      True{}
    case Nt.Wd.adr{_}:
      True{}
    case _:
      False{}

def Wd.nums(w: Nt.Wd) -> List<&2, Nat>:
  match w:
    case Nt.Wd.num{n}:
      [n]
    case Nt.Wd.adr{a}:
      [a]
    case _:
      Nil{}

def Nums.fit(ns: List<&2, Nat>) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{+n, rest}:
      K.P2(V.T(Nt.Nat.fits(n)), Nums.fit(rest))

def nums.fst(a: List<&2, Nat>, -b: List<&2, Nat>, h: Nums.fit(List.append(&2, Nat, a, b))) -> Nums.fit(a):
  match a:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      (x, r) = h
      (x, nums.fst(rest, b, r))

def nums.snd(a: List<&2, Nat>, -b: List<&2, Nat>, h: Nums.fit(List.append(&2, Nat, a, b))) -> Nums.fit(b):
  match a:
    case Nil{}:
      h
    case Con{_, rest}:
      (_, r) = h
      nums.snd(rest, b, r)

# Expressions
# -----------

def Exp.lax(e: Nt.Exp, +n: Nat) -> Bool:
  match e:
    case Nt.Exp.loc{i}:
      Nat.is_lt(i, n)
    case Nt.Exp.imm{+w}:
      Bool.or(Wd.is_num(w), Nt.Wd.is_const(w))
    case Nt.Exp.reg{i}:
      Nat.is_lt(i, 8n)
    case Nt.Exp.load{x, _}:
      Exp.lax(x, n)
    case Nt.Exp.field{_, x, _}:
      Exp.lax(x, n)
    case Nt.Exp.byte{x, y}:
      Exp.lax(x, n) && Exp.lax(y, n)
    case Nt.Exp.op{o, x, y}:
      Nt.Op.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n)
    case Nt.Exp.if{o, x, y, a, b}:
      Nt.Test.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n) && Exp.lax(a, n) && Exp.lax(b, n)

def Exp.nums(e: Nt.Exp) -> List<&2, Nat>:
  match e:
    case Nt.Exp.loc{_}:
      Nil{}
    case Nt.Exp.imm{w}:
      Wd.nums(w)
    case Nt.Exp.reg{_}:
      Nil{}
    case Nt.Exp.load{x, _}:
      Exp.nums(x)
    case Nt.Exp.field{_, x, _}:
      Exp.nums(x)
    case Nt.Exp.byte{x, y}:
      List.append(&2, Nat, Exp.nums(x), Exp.nums(y))
    case Nt.Exp.op{_, x, y}:
      List.append(&2, Nat, Exp.nums(x), Exp.nums(y))
    case Nt.Exp.if{_, x, y, a, b}:
      List.append(&2, Nat, Exp.nums(x), List.append(&2, Nat, Exp.nums(y), List.append(&2, Nat, Exp.nums(a), Exp.nums(b))))

def Exps.lax(es: List<&2, Nt.Exp>, +n: Nat) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      Exp.lax(e, n) && Exps.lax(rest, n)

def Exps.nums(es: List<&2, Nt.Exp>) -> List<&2, Nat>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      List.append(&2, Nat, Exp.nums(e), Exps.nums(rest))

def fit.some(b: Bool, w: Nt.Wd, h: V.T(b)) -> V.T(Maybe.is_some(&2, Nt.Wd, Nt.Op.fit(b, w))):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def wd.num(w: Nt.Wd, e: V.T(Wd.is_num(w)), g: Nums.fit(Wd.nums(w))) -> V.T(Nt.Wd.is_const(w)):
  match w:
    case Nt.Wd.num{+n}:
      (h, _) = g
      fit.some(Nt.Nat.fits(n), Nt.Wd.num{n}, h)
    case Nt.Wd.adr{+a}:
      (h, _) = g
      fit.some(Nt.Nat.fits(a), Nt.Wd.adr{a}, h)
    case Nt.Wd.ptr{+t, +d, +a, +uw1781}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.ptr{t, d, a, uw1781})), e)
    case Nt.Wd.ctor{+k}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.ctor{k})), e)
    case Nt.Wd.odd{+k}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.odd{k})), e)
    case Nt.Wd.lab{+k}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.lab{k})), e)
    case Nt.Wd.rfl{}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.rfl{})), e)
    case Nt.Wd.opq{}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.opq{})), e)
    case Nt.Wd.nil{}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.nil{})), e)
    case Nt.Wd.arr{+a, +s, +k, +uw1782}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.arr{a, s, k, uw1782})), e)
    case Nt.Wd.flat{+ws, +pages}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.flat{ws, pages})), e)
    case Nt.Wd.nat{+n}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.nat{n})), e)
    case Nt.Wd.word{+n, +x}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.word{n, x})), e)
    case Nt.Wd.u32{+x}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.u32{x})), e)
    case Nt.Wd.fun{+f}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.fun{f})), e)
    case Nt.Wd.exp{+f}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.exp{f})), e)
    case Nt.Wd.none{}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.none{})), e)
    case Nt.Wd.hdr{+n, +f}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.hdr{n, f})), e)
    case Nt.Wd.fwd{+a}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.fwd{a})), e)
    case Nt.Wd.slot{+a, +n}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.slot{a, n})), e)
    case Nt.Wd.raw{+bs}:
      K.ff(V.T(Nt.Wd.is_const(Nt.Wd.raw{bs})), e)

def wd.strict(b: Bool, +w: Nt.Wd, e: {Wd.is_num(w) == b : Bool}, h: V.T(Bool.or(b, Nt.Wd.is_const(w))), g: Nums.fit(Wd.nums(w))) -> V.T(Nt.Wd.is_const(w)):
  match b:
    case True{}:
      wd.num(w, e, g)
    case False{}:
      h

def exp.strict(e: Nt.Exp, +n: Nat, +h: V.T(Exp.lax(e, n)), +g: Nums.fit(Exp.nums(e))) -> V.T(Nt.Exp.is_valid(e, n)):
  match e:
    case Nt.Exp.loc{+i}:
      h
    case Nt.Exp.imm{+w}:
      wd.strict(Wd.is_num(w), w, {==}, h, g)
    case Nt.Exp.reg{+i}:
      h
    case Nt.Exp.load{+x, _}:
      exp.strict(x, n, h, g)
    case Nt.Exp.field{_, +x, _}:
      exp.strict(x, n, h, g)
    case Nt.Exp.byte{+x, +y}:
      +a1 = Exp.lax(x, n)
      +g1 = nums.snd(Exp.nums(x), Exp.nums(y), g)
      +s1 = Nt.Exp.is_valid(x, n)
      V.both(s1, Nt.Exp.is_valid(y, n), exp.strict(x, n, K.and.l(a1, Exp.lax(y, n), h), nums.fst(Exp.nums(x), Exp.nums(y), g)), exp.strict(y, n, K.and.r(a1, Exp.lax(y, n), h), g1))
    case Nt.Exp.op{+o, +x, +y}:
      +a1 = Nt.Op.is_valid(o)
      +a2 = a1 && Exp.lax(x, n)
      +h2 = K.and.l(a2, Exp.lax(y, n), h)
      +g1 = nums.snd(Exp.nums(x), Exp.nums(y), g)
      +s1 = Nt.Op.is_valid(o)
      +s2 = s1 && Nt.Exp.is_valid(x, n)
      V.both(s2, Nt.Exp.is_valid(y, n), V.both(s1, Nt.Exp.is_valid(x, n), K.and.l(a1, Exp.lax(x, n), h2), exp.strict(x, n, K.and.r(a1, Exp.lax(x, n), h2), nums.fst(Exp.nums(x), Exp.nums(y), g))), exp.strict(y, n, K.and.r(a2, Exp.lax(y, n), h), g1))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +a1 = Nt.Test.is_valid(o)
      +a2 = a1 && Exp.lax(x, n)
      +a3 = a2 && Exp.lax(y, n)
      +a4 = a3 && Exp.lax(a, n)
      +h4 = K.and.l(a4, Exp.lax(b, n), h)
      +h3 = K.and.l(a3, Exp.lax(a, n), h4)
      +h2 = K.and.l(a2, Exp.lax(y, n), h3)
      +g1 = nums.snd(Exp.nums(x), List.append(&2, Nat, Exp.nums(y), List.append(&2, Nat, Exp.nums(a), Exp.nums(b))), g)
      +g2 = nums.snd(Exp.nums(y), List.append(&2, Nat, Exp.nums(a), Exp.nums(b)), g1)
      +g3 = nums.snd(Exp.nums(a), Exp.nums(b), g2)
      +s1 = Nt.Test.is_valid(o)
      +s2 = s1 && Nt.Exp.is_valid(x, n)
      +s3 = s2 && Nt.Exp.is_valid(y, n)
      +s4 = s3 && Nt.Exp.is_valid(a, n)
      V.both(s4, Nt.Exp.is_valid(b, n), V.both(s3, Nt.Exp.is_valid(a, n), V.both(s2, Nt.Exp.is_valid(y, n), V.both(s1, Nt.Exp.is_valid(x, n), K.and.l(a1, Exp.lax(x, n), h2), exp.strict(x, n, K.and.r(a1, Exp.lax(x, n), h2), nums.fst(Exp.nums(x), List.append(&2, Nat, Exp.nums(y), List.append(&2, Nat, Exp.nums(a), Exp.nums(b))), g))), exp.strict(y, n, K.and.r(a2, Exp.lax(y, n), h3), nums.fst(Exp.nums(y), List.append(&2, Nat, Exp.nums(a), Exp.nums(b)), g1))), exp.strict(a, n, K.and.r(a3, Exp.lax(a, n), h4), nums.fst(Exp.nums(a), Exp.nums(b), g2))), exp.strict(b, n, K.and.r(a4, Exp.lax(b, n), h), g3))

def exps.strict(es: List<&2, Nt.Exp>, +n: Nat, +h: V.T(Exps.lax(es, n)), +g: Nums.fit(Exps.nums(es))) -> V.T(Nt.Exp.all_valid(es, n)):
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      V.both(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), exp.strict(e, n, K.and.l(Exp.lax(e, n), Exps.lax(rest, n), h), nums.fst(Exp.nums(e), Exps.nums(rest), g)),
        exps.strict(rest, n, K.and.r(Exp.lax(e, n), Exps.lax(rest, n), h), nums.snd(Exp.nums(e), Exps.nums(rest), g)))

# Instructions
# ------------

def Ins.lax(c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat) -> Bool:
  match c:
    case Nt.Ins.let{e, c}:
      Exp.lax(e, n) && Ins.lax(c, 1n+n, fs, ds, d)
    case Nt.Ins.if{o, x, y, u, v}:
      Nt.Test.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n) && Ins.lax(u, n, fs, ds, d) && Ins.lax(v, n, fs, ds, d)
    case Nt.Ins.cell{_, es, c}:
      Exps.lax(es, n) && Ins.lax(c, 1n+n, fs, ds, d)
    case Nt.Ins.call{u, +es, c}:
      Exps.lax(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d) && Ins.lax(c, 1n+n, fs, ds, d)
    case Nt.Ins.fix{o, x, y, a, u, +es, c}:
      Nt.Test.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n) && Exp.lax(a, n) && Exps.lax(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d) && Ins.lax(c, 1n+n, fs, ds, d)
    case Nt.Ins.store{a, _, e, c}:
      Exp.lax(a, n) && Exp.lax(e, n) && Ins.lax(c, n, fs, ds, d)
    case Nt.Ins.set{i, e, c}:
      Nat.is_lt(i, 8n) && Exp.lax(e, n) && Ins.lax(c, n, fs, ds, d)
    case Nt.Ins.put{a, x, e, c}:
      Exp.lax(a, n) && Exp.lax(x, n) && Exp.lax(e, n) && Ins.lax(c, n, fs, ds, d)
    case Nt.Ins.grow{e, c}:
      Exp.lax(e, n) && Ins.lax(c, 1n+n, fs, ds, d)
    case Nt.Ins.flat_get{e, c}:
      Exp.lax(e, n) && Ins.lax(c, 1n+n, fs, ds, d)
    case Nt.Ins.flat_set{a, e, c}:
      Exp.lax(a, n) && Exp.lax(e, n) && Ins.lax(c, n, fs, ds, d)
    case Nt.Ins.flat_grow{e, c}:
      Exp.lax(e, n) && Ins.lax(c, 1n+n, fs, ds, d)
    case Nt.Ins.jump{+f, +es}:
      Exps.lax(es, n) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)) && Nat.is_le(Nt.Fn.depth(f, ds), d)
    case Nt.Ins.goto{e, +es}:
      Exp.lax(e, n) && Exps.lax(es, n) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)) && Nat.is_le(Nt.Call.limit(), d)
    case Nt.Ins.ret{e}:
      Exp.lax(e, n)
    case Nt.Ins.trap{}:
      True{}

def Ins.nums(c: Nt.Ins) -> List<&2, Nat>:
  match c:
    case Nt.Ins.let{e, c}:
      List.append(&2, Nat, Exp.nums(e), Ins.nums(c))
    case Nt.Ins.if{_, x, y, u, v}:
      List.append(&2, Nat, Exp.nums(x), List.append(&2, Nat, Exp.nums(y), List.append(&2, Nat, Ins.nums(u), Ins.nums(v))))
    case Nt.Ins.cell{_, es, c}:
      List.append(&2, Nat, Exps.nums(es), Ins.nums(c))
    case Nt.Ins.call{_, es, c}:
      List.append(&2, Nat, Exps.nums(es), Ins.nums(c))
    case Nt.Ins.fix{_, x, y, a, _, es, c}:
      List.append(&2, Nat, Exp.nums(x), List.append(&2, Nat, Exp.nums(y), List.append(&2, Nat, Exp.nums(a), List.append(&2, Nat, Exps.nums(es), Ins.nums(c)))))
    case Nt.Ins.store{a, _, e, c}:
      List.append(&2, Nat, Exp.nums(a), List.append(&2, Nat, Exp.nums(e), Ins.nums(c)))
    case Nt.Ins.set{_, e, c}:
      List.append(&2, Nat, Exp.nums(e), Ins.nums(c))
    case Nt.Ins.put{a, x, e, c}:
      List.append(&2, Nat, Exp.nums(a), List.append(&2, Nat, Exp.nums(x), List.append(&2, Nat, Exp.nums(e), Ins.nums(c))))
    case Nt.Ins.grow{e, c}:
      List.append(&2, Nat, Exp.nums(e), Ins.nums(c))
    case Nt.Ins.flat_get{e, c}:
      List.append(&2, Nat, Exp.nums(e), Ins.nums(c))
    case Nt.Ins.flat_set{a, e, c}:
      List.append(&2, Nat, Exp.nums(a), List.append(&2, Nat, Exp.nums(e), Ins.nums(c)))
    case Nt.Ins.flat_grow{e, c}:
      List.append(&2, Nat, Exp.nums(e), Ins.nums(c))
    case Nt.Ins.jump{_, es}:
      Exps.nums(es)
    case Nt.Ins.goto{e, es}:
      List.append(&2, Nat, Exp.nums(e), Exps.nums(es))
    case Nt.Ins.ret{e}:
      Exp.nums(e)
    case Nt.Ins.trap{}:
      Nil{}

def ins.strict(c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +h: V.T(Ins.lax(c, n, fs, ds, d)), +g: Nums.fit(Ins.nums(c))) -> V.T(Nt.Ins.is_valid(c, n, fs, ds, d)):
  match c:
    case Nt.Ins.let{+e, +c}:
      +a1 = Exp.lax(e, n)
      +g1 = nums.snd(Exp.nums(e), Ins.nums(c), g)
      +s1 = Nt.Exp.is_valid(e, n)
      V.both(s1, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), exp.strict(e, n, K.and.l(a1, Ins.lax(c, 1n+n, fs, ds, d), h), nums.fst(Exp.nums(e), Ins.nums(c), g)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a1, Ins.lax(c, 1n+n, fs, ds, d), h), g1))
    case Nt.Ins.if{+o, +x, +y, +u, +v}:
      +a1 = Nt.Test.is_valid(o)
      +a2 = a1 && Exp.lax(x, n)
      +a3 = a2 && Exp.lax(y, n)
      +a4 = a3 && Ins.lax(u, n, fs, ds, d)
      +h4 = K.and.l(a4, Ins.lax(v, n, fs, ds, d), h)
      +h3 = K.and.l(a3, Ins.lax(u, n, fs, ds, d), h4)
      +h2 = K.and.l(a2, Exp.lax(y, n), h3)
      +g1 = nums.snd(Exp.nums(x), List.append(&2, Nat, Exp.nums(y), List.append(&2, Nat, Ins.nums(u), Ins.nums(v))), g)
      +g2 = nums.snd(Exp.nums(y), List.append(&2, Nat, Ins.nums(u), Ins.nums(v)), g1)
      +g3 = nums.snd(Ins.nums(u), Ins.nums(v), g2)
      +s1 = Nt.Test.is_valid(o)
      +s2 = s1 && Nt.Exp.is_valid(x, n)
      +s3 = s2 && Nt.Exp.is_valid(y, n)
      +s4 = s3 && Nt.Ins.is_valid(u, n, fs, ds, d)
      V.both(s4, Nt.Ins.is_valid(v, n, fs, ds, d), V.both(s3, Nt.Ins.is_valid(u, n, fs, ds, d), V.both(s2, Nt.Exp.is_valid(y, n), V.both(s1, Nt.Exp.is_valid(x, n), K.and.l(a1, Exp.lax(x, n), h2), exp.strict(x, n, K.and.r(a1, Exp.lax(x, n), h2), nums.fst(Exp.nums(x), List.append(&2, Nat, Exp.nums(y), List.append(&2, Nat, Ins.nums(u), Ins.nums(v))), g))), exp.strict(y, n, K.and.r(a2, Exp.lax(y, n), h3), nums.fst(Exp.nums(y), List.append(&2, Nat, Ins.nums(u), Ins.nums(v)), g1))), ins.strict(u, n, fs, ds, d, K.and.r(a3, Ins.lax(u, n, fs, ds, d), h4), nums.fst(Ins.nums(u), Ins.nums(v), g2))), ins.strict(v, n, fs, ds, d, K.and.r(a4, Ins.lax(v, n, fs, ds, d), h), g3))
    case Nt.Ins.cell{_, +es, +c}:
      +a1 = Exps.lax(es, n)
      +g1 = nums.snd(Exps.nums(es), Ins.nums(c), g)
      +s1 = Nt.Exp.all_valid(es, n)
      V.both(s1, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), exps.strict(es, n, K.and.l(a1, Ins.lax(c, 1n+n, fs, ds, d), h), nums.fst(Exps.nums(es), Ins.nums(c), g)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a1, Ins.lax(c, 1n+n, fs, ds, d), h), g1))
    case Nt.Ins.call{+u, +es, +c}:
      +a1 = Exps.lax(es, n)
      +a2 = a1 && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d)
      +h2 = K.and.l(a2, Ins.lax(c, 1n+n, fs, ds, d), h)
      +g1 = nums.snd(Exps.nums(es), Ins.nums(c), g)
      +s1 = Nt.Exp.all_valid(es, n)
      +s2 = s1 && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d)
      V.both(s2, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), V.both(s1, Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), exps.strict(es, n, K.and.l(a1, Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), h2), nums.fst(Exps.nums(es), Ins.nums(c), g)), K.and.r(a1, Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), h2)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a2, Ins.lax(c, 1n+n, fs, ds, d), h), g1))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c}:
      +a1 = Nt.Test.is_valid(o)
      +a2 = a1 && Exp.lax(x, n)
      +a3 = a2 && Exp.lax(y, n)
      +a4 = a3 && Exp.lax(a, n)
      +a5 = a4 && Exps.lax(es, n)
      +a6 = a5 && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d)
      +h6 = K.and.l(a6, Ins.lax(c, 1n+n, fs, ds, d), h)
      +h5 = K.and.l(a5, Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), h6)
      +h4 = K.and.l(a4, Exps.lax(es, n), h5)
      +h3 = K.and.l(a3, Exp.lax(a, n), h4)
      +h2 = K.and.l(a2, Exp.lax(y, n), h3)
      +g1 = nums.snd(Exp.nums(x), List.append(&2, Nat, Exp.nums(y), List.append(&2, Nat, Exp.nums(a), List.append(&2, Nat, Exps.nums(es), Ins.nums(c)))), g)
      +g2 = nums.snd(Exp.nums(y), List.append(&2, Nat, Exp.nums(a), List.append(&2, Nat, Exps.nums(es), Ins.nums(c))), g1)
      +g3 = nums.snd(Exp.nums(a), List.append(&2, Nat, Exps.nums(es), Ins.nums(c)), g2)
      +g4 = nums.snd(Exps.nums(es), Ins.nums(c), g3)
      +s1 = Nt.Test.is_valid(o)
      +s2 = s1 && Nt.Exp.is_valid(x, n)
      +s3 = s2 && Nt.Exp.is_valid(y, n)
      +s4 = s3 && Nt.Exp.is_valid(a, n)
      +s5 = s4 && Nt.Exp.all_valid(es, n)
      +s6 = s5 && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d)
      V.both(s6, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), V.both(s5, Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), V.both(s4, Nt.Exp.all_valid(es, n), V.both(s3, Nt.Exp.is_valid(a, n), V.both(s2, Nt.Exp.is_valid(y, n), V.both(s1, Nt.Exp.is_valid(x, n), K.and.l(a1, Exp.lax(x, n), h2), exp.strict(x, n, K.and.r(a1, Exp.lax(x, n), h2), nums.fst(Exp.nums(x), List.append(&2, Nat, Exp.nums(y), List.append(&2, Nat, Exp.nums(a), List.append(&2, Nat, Exps.nums(es), Ins.nums(c)))), g))), exp.strict(y, n, K.and.r(a2, Exp.lax(y, n), h3), nums.fst(Exp.nums(y), List.append(&2, Nat, Exp.nums(a), List.append(&2, Nat, Exps.nums(es), Ins.nums(c))), g1))), exp.strict(a, n, K.and.r(a3, Exp.lax(a, n), h4), nums.fst(Exp.nums(a), List.append(&2, Nat, Exps.nums(es), Ins.nums(c)), g2))), exps.strict(es, n, K.and.r(a4, Exps.lax(es, n), h5), nums.fst(Exps.nums(es), Ins.nums(c), g3))), K.and.r(a5, Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), h6)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a6, Ins.lax(c, 1n+n, fs, ds, d), h), g4))
    case Nt.Ins.store{+a, _, +e, +c}:
      +a1 = Exp.lax(a, n)
      +a2 = a1 && Exp.lax(e, n)
      +h2 = K.and.l(a2, Ins.lax(c, n, fs, ds, d), h)
      +g1 = nums.snd(Exp.nums(a), List.append(&2, Nat, Exp.nums(e), Ins.nums(c)), g)
      +g2 = nums.snd(Exp.nums(e), Ins.nums(c), g1)
      +s1 = Nt.Exp.is_valid(a, n)
      +s2 = s1 && Nt.Exp.is_valid(e, n)
      V.both(s2, Nt.Ins.is_valid(c, n, fs, ds, d), V.both(s1, Nt.Exp.is_valid(e, n), exp.strict(a, n, K.and.l(a1, Exp.lax(e, n), h2), nums.fst(Exp.nums(a), List.append(&2, Nat, Exp.nums(e), Ins.nums(c)), g)), exp.strict(e, n, K.and.r(a1, Exp.lax(e, n), h2), nums.fst(Exp.nums(e), Ins.nums(c), g1))), ins.strict(c, n, fs, ds, d, K.and.r(a2, Ins.lax(c, n, fs, ds, d), h), g2))
    case Nt.Ins.set{+i, +e, +c}:
      +a1 = Nat.is_lt(i, 8n)
      +a2 = a1 && Exp.lax(e, n)
      +h2 = K.and.l(a2, Ins.lax(c, n, fs, ds, d), h)
      +g1 = nums.snd(Exp.nums(e), Ins.nums(c), g)
      +s1 = Nat.is_lt(i, 8n)
      +s2 = s1 && Nt.Exp.is_valid(e, n)
      V.both(s2, Nt.Ins.is_valid(c, n, fs, ds, d), V.both(s1, Nt.Exp.is_valid(e, n), K.and.l(a1, Exp.lax(e, n), h2), exp.strict(e, n, K.and.r(a1, Exp.lax(e, n), h2), nums.fst(Exp.nums(e), Ins.nums(c), g))), ins.strict(c, n, fs, ds, d, K.and.r(a2, Ins.lax(c, n, fs, ds, d), h), g1))
    case Nt.Ins.put{+a, +x, +e, +c}:
      +a1 = Exp.lax(a, n)
      +a2 = a1 && Exp.lax(x, n)
      +a3 = a2 && Exp.lax(e, n)
      +h3 = K.and.l(a3, Ins.lax(c, n, fs, ds, d), h)
      +h2 = K.and.l(a2, Exp.lax(e, n), h3)
      +g1 = nums.snd(Exp.nums(a), List.append(&2, Nat, Exp.nums(x), List.append(&2, Nat, Exp.nums(e), Ins.nums(c))), g)
      +g2 = nums.snd(Exp.nums(x), List.append(&2, Nat, Exp.nums(e), Ins.nums(c)), g1)
      +g3 = nums.snd(Exp.nums(e), Ins.nums(c), g2)
      +s1 = Nt.Exp.is_valid(a, n)
      +s2 = s1 && Nt.Exp.is_valid(x, n)
      +s3 = s2 && Nt.Exp.is_valid(e, n)
      V.both(s3, Nt.Ins.is_valid(c, n, fs, ds, d), V.both(s2, Nt.Exp.is_valid(e, n), V.both(s1, Nt.Exp.is_valid(x, n), exp.strict(a, n, K.and.l(a1, Exp.lax(x, n), h2), nums.fst(Exp.nums(a), List.append(&2, Nat, Exp.nums(x), List.append(&2, Nat, Exp.nums(e), Ins.nums(c))), g)), exp.strict(x, n, K.and.r(a1, Exp.lax(x, n), h2), nums.fst(Exp.nums(x), List.append(&2, Nat, Exp.nums(e), Ins.nums(c)), g1))), exp.strict(e, n, K.and.r(a2, Exp.lax(e, n), h3), nums.fst(Exp.nums(e), Ins.nums(c), g2))), ins.strict(c, n, fs, ds, d, K.and.r(a3, Ins.lax(c, n, fs, ds, d), h), g3))
    case Nt.Ins.grow{+e, +c}:
      +a1 = Exp.lax(e, n)
      +g1 = nums.snd(Exp.nums(e), Ins.nums(c), g)
      +s1 = Nt.Exp.is_valid(e, n)
      V.both(s1, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), exp.strict(e, n, K.and.l(a1, Ins.lax(c, 1n+n, fs, ds, d), h), nums.fst(Exp.nums(e), Ins.nums(c), g)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a1, Ins.lax(c, 1n+n, fs, ds, d), h), g1))
    case Nt.Ins.flat_get{+e, +c}:
      +a1 = Exp.lax(e, n)
      +g1 = nums.snd(Exp.nums(e), Ins.nums(c), g)
      +s1 = Nt.Exp.is_valid(e, n)
      V.both(s1, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), exp.strict(e, n, K.and.l(a1, Ins.lax(c, 1n+n, fs, ds, d), h), nums.fst(Exp.nums(e), Ins.nums(c), g)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a1, Ins.lax(c, 1n+n, fs, ds, d), h), g1))
    case Nt.Ins.flat_set{+a, +e, +c}:
      +a1 = Exp.lax(a, n)
      +a2 = a1 && Exp.lax(e, n)
      +h2 = K.and.l(a2, Ins.lax(c, n, fs, ds, d), h)
      +g1 = nums.snd(Exp.nums(a), List.append(&2, Nat, Exp.nums(e), Ins.nums(c)), g)
      +g2 = nums.snd(Exp.nums(e), Ins.nums(c), g1)
      +s1 = Nt.Exp.is_valid(a, n)
      +s2 = s1 && Nt.Exp.is_valid(e, n)
      V.both(s2, Nt.Ins.is_valid(c, n, fs, ds, d), V.both(s1, Nt.Exp.is_valid(e, n), exp.strict(a, n, K.and.l(a1, Exp.lax(e, n), h2), nums.fst(Exp.nums(a), List.append(&2, Nat, Exp.nums(e), Ins.nums(c)), g)), exp.strict(e, n, K.and.r(a1, Exp.lax(e, n), h2), nums.fst(Exp.nums(e), Ins.nums(c), g1))), ins.strict(c, n, fs, ds, d, K.and.r(a2, Ins.lax(c, n, fs, ds, d), h), g2))
    case Nt.Ins.flat_grow{+e, +c}:
      +a1 = Exp.lax(e, n)
      +g1 = nums.snd(Exp.nums(e), Ins.nums(c), g)
      +s1 = Nt.Exp.is_valid(e, n)
      V.both(s1, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), exp.strict(e, n, K.and.l(a1, Ins.lax(c, 1n+n, fs, ds, d), h), nums.fst(Exp.nums(e), Ins.nums(c), g)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a1, Ins.lax(c, 1n+n, fs, ds, d), h), g1))
    case Nt.Ins.jump{+f, +es}:
      +a1 = Exps.lax(es, n)
      +a2 = a1 && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))
      +h2 = K.and.l(a2, Nat.is_le(Nt.Fn.depth(f, ds), d), h)
      +s1 = Nt.Exp.all_valid(es, n)
      +s2 = s1 && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))
      V.both(s2, Nat.is_le(Nt.Fn.depth(f, ds), d), V.both(s1, Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), exps.strict(es, n, K.and.l(a1, Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), h2), g), K.and.r(a1, Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), h2)), K.and.r(a2, Nat.is_le(Nt.Fn.depth(f, ds), d), h))
    case Nt.Ins.goto{+e, +es}:
      +a1 = Exp.lax(e, n)
      +a2 = a1 && Exps.lax(es, n)
      +a3 = a2 && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es))
      +h3 = K.and.l(a3, Nat.is_le(Nt.Call.limit(), d), h)
      +h2 = K.and.l(a2, Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), h3)
      +g1 = nums.snd(Exp.nums(e), Exps.nums(es), g)
      +s1 = Nt.Exp.is_valid(e, n)
      +s2 = s1 && Nt.Exp.all_valid(es, n)
      +s3 = s2 && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es))
      V.both(s3, Nat.is_le(Nt.Call.limit(), d), V.both(s2, Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), V.both(s1, Nt.Exp.all_valid(es, n), exp.strict(e, n, K.and.l(a1, Exps.lax(es, n), h2), nums.fst(Exp.nums(e), Exps.nums(es), g)), exps.strict(es, n, K.and.r(a1, Exps.lax(es, n), h2), g1)), K.and.r(a2, Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), h3)), K.and.r(a3, Nat.is_le(Nt.Call.limit(), d), h))
    case Nt.Ins.ret{+e}:
      exp.strict(e, n, h, g)
    case Nt.Ins.trap{}:
      h
