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
import ../../../Shared/proofs/split.bend as By
import ../../Wasm/Link/proofs/terms.bend as Te

# Numbers
# -------

def ff.Yes(-w: Nt.Wd, e: {False{} == True{} : Bool}) -> K.Yes(Nt.Wd.is_const(w)):
  K.ff(K.Yes(Nt.Wd.is_const(w)), e)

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
      K.P2(K.Yes(Nt.Nat.fits(n)), Nums.fit(rest))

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
      es
    case Con{e, rest}:
      List.append(&2, Nat, Exp.nums(e), Exps.nums(rest))

def fit.some(b: Bool, w: Nt.Wd, h: K.Yes(b)) -> K.Yes(Maybe.is_some(&2, Nt.Wd, Nt.Op.fit(b, w))):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def wd.num(w: Nt.Wd, e: K.Yes(Wd.is_num(w)), g: Nums.fit(Wd.nums(w))) -> K.Yes(Nt.Wd.is_const(w)):
  match w:
    case Nt.Wd.num{+n}:
      (h, _) = g
      fit.some(Nt.Nat.fits(n), w, h)
    case Nt.Wd.adr{+a}:
      (h, _) = g
      fit.some(Nt.Nat.fits(a), w, h)
    case Nt.Wd.ptr{_, _, _, _}:
      ff.Yes(w, e)
    case Nt.Wd.ctor{_}:
      ff.Yes(w, e)
    case Nt.Wd.odd{_}:
      ff.Yes(w, e)
    case Nt.Wd.lab{_}:
      ff.Yes(w, e)
    case Nt.Wd.rfl{}:
      ff.Yes(w, e)
    case Nt.Wd.opq{}:
      ff.Yes(w, e)
    case Nt.Wd.nil{}:
      ff.Yes(w, e)
    case Nt.Wd.arr{_, _, _, _}:
      ff.Yes(w, e)
    case Nt.Wd.flat{_, _}:
      ff.Yes(w, e)
    case Nt.Wd.nat{_}:
      ff.Yes(w, e)
    case Nt.Wd.word{_, _}:
      ff.Yes(w, e)
    case Nt.Wd.u32{_}:
      ff.Yes(w, e)
    case Nt.Wd.fun{_}:
      ff.Yes(w, e)
    case Nt.Wd.exp{_}:
      ff.Yes(w, e)
    case Nt.Wd.none{}:
      ff.Yes(w, e)
    case Nt.Wd.hdr{_, _}:
      ff.Yes(w, e)
    case Nt.Wd.fwd{_}:
      ff.Yes(w, e)
    case Nt.Wd.slot{_, _}:
      ff.Yes(w, e)
    case Nt.Wd.raw{_}:
      ff.Yes(w, e)

def exp.strict(e: Nt.Exp, +n: Nat, +h: K.Yes(Exp.lax(e, n)), +g: Nums.fit(Exp.nums(e))) -> K.Yes(Nt.Exp.is_valid(e, n)):
  match e:
    case Nt.Exp.loc{_}:
      h
    case Nt.Exp.imm{+w}:
      By.bool.of(Wd.is_num(w), b2 => @h5: K.Yes(Bool.or(b2, Nt.Wd.is_const(w))) -> K.Yes(Nt.Wd.is_const(w)), e2 => h5 => wd.num(w, e2, g), e2 => h5 => h5)(h)
    case Nt.Exp.reg{_}:
      h
    case Nt.Exp.load{+x, _}:
      exp.strict(x, n, h, g)
    case Nt.Exp.field{_, +x, _}:
      exp.strict(x, n, h, g)
    case Nt.Exp.byte{+x, +y}:
      +a1 = Exp.lax(x, n)
      +g1 = nums.snd(Exp.nums(x), Exp.nums(y), g)
      +s1 = Nt.Exp.is_valid(x, n)
      K.and.i(s1, Nt.Exp.is_valid(y, n), exp.strict(x, n, K.and.l(a1, Exp.lax(y, n), h), nums.fst(Exp.nums(x), Exp.nums(y), g)), exp.strict(y, n, K.and.r(a1, Exp.lax(y, n), h), g1))
    case Nt.Exp.op{+o, +x, +y}:
      +a1 = Nt.Op.is_valid(o)
      +a2 = a1 && Exp.lax(x, n)
      +h2 = K.and.l(a2, Exp.lax(y, n), h)
      +g1 = nums.snd(Exp.nums(x), Exp.nums(y), g)
      +s1 = Nt.Op.is_valid(o)
      +s2 = s1 && Nt.Exp.is_valid(x, n)
      K.and.i(s2, Nt.Exp.is_valid(y, n), K.and.i(s1, Nt.Exp.is_valid(x, n), K.and.l(a1, Exp.lax(x, n), h2), exp.strict(x, n, K.and.r(a1, Exp.lax(x, n), h2), nums.fst(Exp.nums(x), Exp.nums(y), g))), exp.strict(y, n, K.and.r(a2, Exp.lax(y, n), h), g1))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      -t1 = List.append(&2, Nat, Exp.nums(a), Exp.nums(b))
      +a1 = Nt.Test.is_valid(o)
      +a2 = a1 && Exp.lax(x, n)
      +a3 = a2 && Exp.lax(y, n)
      +a4 = a3 && Exp.lax(a, n)
      +h4 = K.and.l(a4, Exp.lax(b, n), h)
      +h3 = K.and.l(a3, Exp.lax(a, n), h4)
      +h2 = K.and.l(a2, Exp.lax(y, n), h3)
      +g1 = nums.snd(Exp.nums(x), List.append(&2, Nat, Exp.nums(y), t1), g)
      +g2 = nums.snd(Exp.nums(y), t1, g1)
      +g3 = nums.snd(Exp.nums(a), Exp.nums(b), g2)
      +s1 = Nt.Test.is_valid(o)
      +s2 = s1 && Nt.Exp.is_valid(x, n)
      +s3 = s2 && Nt.Exp.is_valid(y, n)
      +s4 = s3 && Nt.Exp.is_valid(a, n)
      K.and.i(s4, Nt.Exp.is_valid(b, n), K.and.i(s3, Nt.Exp.is_valid(a, n), K.and.i(s2, Nt.Exp.is_valid(y, n), K.and.i(s1, Nt.Exp.is_valid(x, n), K.and.l(a1, Exp.lax(x, n), h2), exp.strict(x, n, K.and.r(a1, Exp.lax(x, n), h2), nums.fst(Exp.nums(x), List.append(&2, Nat, Exp.nums(y), t1), g))), exp.strict(y, n, K.and.r(a2, Exp.lax(y, n), h3), nums.fst(Exp.nums(y), t1, g1))), exp.strict(a, n, K.and.r(a3, Exp.lax(a, n), h4), nums.fst(Exp.nums(a), Exp.nums(b), g2))), exp.strict(b, n, K.and.r(a4, Exp.lax(b, n), h), g3))

def exps.strict(es: List<&2, Nt.Exp>, +n: Nat, +h: K.Yes(Exps.lax(es, n)), +g: Nums.fit(Exps.nums(es))) -> K.Yes(Nt.Exp.all_valid(es, n)):
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      K.and.i(Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), exp.strict(e, n, K.and.l(Exp.lax(e, n), Exps.lax(rest, n), h), nums.fst(Exp.nums(e), Exps.nums(rest), g)), exps.strict(rest, n, K.and.r(Exp.lax(e, n), Exps.lax(rest, n), h), nums.snd(Exp.nums(e), Exps.nums(rest), g)))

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
      Exps.lax(es, n) && Te.of2.of2(u, es, fs, ds, d) && Ins.lax(c, 1n+n, fs, ds, d)
    case Nt.Ins.fix{o, x, y, a, u, +es, c}:
      Nt.Test.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n) && Exp.lax(a, n) && Exps.lax(es, n) && Te.of2.of2(u, es, fs, ds, d) && Ins.lax(c, 1n+n, fs, ds, d)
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
      Exp.lax(e, n) && Exps.lax(es, n) && Te.any_takes.of2(fs, es) && Nat.is_le(Nt.Call.limit(), d)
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

def ins.strict(c: Nt.Ins, +n: Nat, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +d: Nat, +h: K.Yes(Ins.lax(c, n, fs, ds, d)), +g: Nums.fit(Ins.nums(c))) -> K.Yes(Te.of3.of2(c, n, fs, ds, d)):
  match c:
    case Nt.Ins.let{+e, +c}:
      +a1 = Exp.lax(e, n)
      +g1 = nums.snd(Exp.nums(e), Ins.nums(c), g)
      +s1 = Nt.Exp.is_valid(e, n)
      K.and.i(s1, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), exp.strict(e, n, K.and.l(a1, Ins.lax(c, 1n+n, fs, ds, d), h), nums.fst(Exp.nums(e), Ins.nums(c), g)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a1, Ins.lax(c, 1n+n, fs, ds, d), h), g1))
    case Nt.Ins.if{+o, +x, +y, +u, +v}:
      +t2 = Ins.lax(u, n, fs, ds, d)
      -t1 = List.append(&2, Nat, Ins.nums(u), Ins.nums(v))
      +a1 = Nt.Test.is_valid(o)
      +a2 = a1 && Exp.lax(x, n)
      +a3 = a2 && Exp.lax(y, n)
      +a4 = a3 && t2
      +h4 = K.and.l(a4, Ins.lax(v, n, fs, ds, d), h)
      +h3 = K.and.l(a3, t2, h4)
      +h2 = K.and.l(a2, Exp.lax(y, n), h3)
      +g1 = nums.snd(Exp.nums(x), List.append(&2, Nat, Exp.nums(y), t1), g)
      +g2 = nums.snd(Exp.nums(y), t1, g1)
      +g3 = nums.snd(Ins.nums(u), Ins.nums(v), g2)
      +s1 = Nt.Test.is_valid(o)
      +s2 = s1 && Nt.Exp.is_valid(x, n)
      +s3 = s2 && Nt.Exp.is_valid(y, n)
      +s4 = s3 && Te.of3.of2(u, n, fs, ds, d)
      K.and.i(s4, Te.of3.of2(v, n, fs, ds, d), K.and.i(s3, Te.of3.of2(u, n, fs, ds, d), K.and.i(s2, Nt.Exp.is_valid(y, n), K.and.i(s1, Nt.Exp.is_valid(x, n), K.and.l(a1, Exp.lax(x, n), h2), exp.strict(x, n, K.and.r(a1, Exp.lax(x, n), h2), nums.fst(Exp.nums(x), List.append(&2, Nat, Exp.nums(y), t1), g))), exp.strict(y, n, K.and.r(a2, Exp.lax(y, n), h3), nums.fst(Exp.nums(y), t1, g1))), ins.strict(u, n, fs, ds, d, K.and.r(a3, t2, h4), nums.fst(Ins.nums(u), Ins.nums(v), g2))), ins.strict(v, n, fs, ds, d, K.and.r(a4, Ins.lax(v, n, fs, ds, d), h), g3))
    case Nt.Ins.cell{_, +es, +c}:
      +a1 = Exps.lax(es, n)
      +g1 = nums.snd(Exps.nums(es), Ins.nums(c), g)
      +s1 = Nt.Exp.all_valid(es, n)
      K.and.i(s1, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), exps.strict(es, n, K.and.l(a1, Ins.lax(c, 1n+n, fs, ds, d), h), nums.fst(Exps.nums(es), Ins.nums(c), g)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a1, Ins.lax(c, 1n+n, fs, ds, d), h), g1))
    case Nt.Ins.call{+u, +es, +c}:
      +t3 = Te.of2.of2(u, es, fs, ds, d)
      +a1 = Exps.lax(es, n)
      +a2 = a1 && t3
      +h2 = K.and.l(a2, Ins.lax(c, 1n+n, fs, ds, d), h)
      +g1 = nums.snd(Exps.nums(es), Ins.nums(c), g)
      +s1 = Nt.Exp.all_valid(es, n)
      +s2 = s1 && t3
      K.and.i(s2, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), K.and.i(s1, t3, exps.strict(es, n, K.and.l(a1, t3, h2), nums.fst(Exps.nums(es), Ins.nums(c), g)), K.and.r(a1, t3, h2)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a2, Ins.lax(c, 1n+n, fs, ds, d), h), g1))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c}:
      -t6 = List.append(&2, Nat, Exps.nums(es), Ins.nums(c))
      +t5 = Te.of2.of2(u, es, fs, ds, d)
      -t4 = List.append(&2, Nat, Exp.nums(a), t6)
      +a1 = Nt.Test.is_valid(o)
      +a2 = a1 && Exp.lax(x, n)
      +a3 = a2 && Exp.lax(y, n)
      +a4 = a3 && Exp.lax(a, n)
      +a5 = a4 && Exps.lax(es, n)
      +a6 = a5 && t5
      +h6 = K.and.l(a6, Ins.lax(c, 1n+n, fs, ds, d), h)
      +h5 = K.and.l(a5, t5, h6)
      +h4 = K.and.l(a4, Exps.lax(es, n), h5)
      +h3 = K.and.l(a3, Exp.lax(a, n), h4)
      +h2 = K.and.l(a2, Exp.lax(y, n), h3)
      +g1 = nums.snd(Exp.nums(x), List.append(&2, Nat, Exp.nums(y), t4), g)
      +g2 = nums.snd(Exp.nums(y), t4, g1)
      +g3 = nums.snd(Exp.nums(a), t6, g2)
      +g4 = nums.snd(Exps.nums(es), Ins.nums(c), g3)
      +s1 = Nt.Test.is_valid(o)
      +s2 = s1 && Nt.Exp.is_valid(x, n)
      +s3 = s2 && Nt.Exp.is_valid(y, n)
      +s4 = s3 && Nt.Exp.is_valid(a, n)
      +s5 = s4 && Nt.Exp.all_valid(es, n)
      +s6 = s5 && t5
      K.and.i(s6, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), K.and.i(s5, t5, K.and.i(s4, Nt.Exp.all_valid(es, n), K.and.i(s3, Nt.Exp.is_valid(a, n), K.and.i(s2, Nt.Exp.is_valid(y, n), K.and.i(s1, Nt.Exp.is_valid(x, n), K.and.l(a1, Exp.lax(x, n), h2), exp.strict(x, n, K.and.r(a1, Exp.lax(x, n), h2), nums.fst(Exp.nums(x), List.append(&2, Nat, Exp.nums(y), t4), g))), exp.strict(y, n, K.and.r(a2, Exp.lax(y, n), h3), nums.fst(Exp.nums(y), t4, g1))), exp.strict(a, n, K.and.r(a3, Exp.lax(a, n), h4), nums.fst(Exp.nums(a), t6, g2))), exps.strict(es, n, K.and.r(a4, Exps.lax(es, n), h5), nums.fst(Exps.nums(es), Ins.nums(c), g3))), K.and.r(a5, t5, h6)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a6, Ins.lax(c, 1n+n, fs, ds, d), h), g4))
    case Nt.Ins.store{+a, _, +e, +c}:
      -t7 = List.append(&2, Nat, Exp.nums(e), Ins.nums(c))
      +a1 = Exp.lax(a, n)
      +a2 = a1 && Exp.lax(e, n)
      +h2 = K.and.l(a2, Ins.lax(c, n, fs, ds, d), h)
      +g1 = nums.snd(Exp.nums(a), t7, g)
      +g2 = nums.snd(Exp.nums(e), Ins.nums(c), g1)
      +s1 = Nt.Exp.is_valid(a, n)
      +s2 = s1 && Nt.Exp.is_valid(e, n)
      K.and.i(s2, Te.of3.of2(c, n, fs, ds, d), K.and.i(s1, Nt.Exp.is_valid(e, n), exp.strict(a, n, K.and.l(a1, Exp.lax(e, n), h2), nums.fst(Exp.nums(a), t7, g)), exp.strict(e, n, K.and.r(a1, Exp.lax(e, n), h2), nums.fst(Exp.nums(e), Ins.nums(c), g1))), ins.strict(c, n, fs, ds, d, K.and.r(a2, Ins.lax(c, n, fs, ds, d), h), g2))
    case Nt.Ins.set{+i, +e, +c}:
      +a1 = Nat.is_lt(i, 8n)
      +a2 = a1 && Exp.lax(e, n)
      +h2 = K.and.l(a2, Ins.lax(c, n, fs, ds, d), h)
      +g1 = nums.snd(Exp.nums(e), Ins.nums(c), g)
      +s1 = Nat.is_lt(i, 8n)
      +s2 = s1 && Nt.Exp.is_valid(e, n)
      K.and.i(s2, Te.of3.of2(c, n, fs, ds, d), K.and.i(s1, Nt.Exp.is_valid(e, n), K.and.l(a1, Exp.lax(e, n), h2), exp.strict(e, n, K.and.r(a1, Exp.lax(e, n), h2), nums.fst(Exp.nums(e), Ins.nums(c), g))), ins.strict(c, n, fs, ds, d, K.and.r(a2, Ins.lax(c, n, fs, ds, d), h), g1))
    case Nt.Ins.put{+a, +x, +e, +c}:
      -t8 = List.append(&2, Nat, Exp.nums(e), Ins.nums(c))
      +a1 = Exp.lax(a, n)
      +a2 = a1 && Exp.lax(x, n)
      +a3 = a2 && Exp.lax(e, n)
      +h3 = K.and.l(a3, Ins.lax(c, n, fs, ds, d), h)
      +h2 = K.and.l(a2, Exp.lax(e, n), h3)
      +g1 = nums.snd(Exp.nums(a), List.append(&2, Nat, Exp.nums(x), t8), g)
      +g2 = nums.snd(Exp.nums(x), t8, g1)
      +g3 = nums.snd(Exp.nums(e), Ins.nums(c), g2)
      +s1 = Nt.Exp.is_valid(a, n)
      +s2 = s1 && Nt.Exp.is_valid(x, n)
      +s3 = s2 && Nt.Exp.is_valid(e, n)
      K.and.i(s3, Te.of3.of2(c, n, fs, ds, d), K.and.i(s2, Nt.Exp.is_valid(e, n), K.and.i(s1, Nt.Exp.is_valid(x, n), exp.strict(a, n, K.and.l(a1, Exp.lax(x, n), h2), nums.fst(Exp.nums(a), List.append(&2, Nat, Exp.nums(x), t8), g)), exp.strict(x, n, K.and.r(a1, Exp.lax(x, n), h2), nums.fst(Exp.nums(x), t8, g1))), exp.strict(e, n, K.and.r(a2, Exp.lax(e, n), h3), nums.fst(Exp.nums(e), Ins.nums(c), g2))), ins.strict(c, n, fs, ds, d, K.and.r(a3, Ins.lax(c, n, fs, ds, d), h), g3))
    case Nt.Ins.grow{+e, +c}:
      +a1 = Exp.lax(e, n)
      +g1 = nums.snd(Exp.nums(e), Ins.nums(c), g)
      +s1 = Nt.Exp.is_valid(e, n)
      K.and.i(s1, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), exp.strict(e, n, K.and.l(a1, Ins.lax(c, 1n+n, fs, ds, d), h), nums.fst(Exp.nums(e), Ins.nums(c), g)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a1, Ins.lax(c, 1n+n, fs, ds, d), h), g1))
    case Nt.Ins.flat_get{+e, +c}:
      +a1 = Exp.lax(e, n)
      +g1 = nums.snd(Exp.nums(e), Ins.nums(c), g)
      +s1 = Nt.Exp.is_valid(e, n)
      K.and.i(s1, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), exp.strict(e, n, K.and.l(a1, Ins.lax(c, 1n+n, fs, ds, d), h), nums.fst(Exp.nums(e), Ins.nums(c), g)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a1, Ins.lax(c, 1n+n, fs, ds, d), h), g1))
    case Nt.Ins.flat_set{+a, +e, +c}:
      -t9 = List.append(&2, Nat, Exp.nums(e), Ins.nums(c))
      +a1 = Exp.lax(a, n)
      +a2 = a1 && Exp.lax(e, n)
      +h2 = K.and.l(a2, Ins.lax(c, n, fs, ds, d), h)
      +g1 = nums.snd(Exp.nums(a), t9, g)
      +g2 = nums.snd(Exp.nums(e), Ins.nums(c), g1)
      +s1 = Nt.Exp.is_valid(a, n)
      +s2 = s1 && Nt.Exp.is_valid(e, n)
      K.and.i(s2, Te.of3.of2(c, n, fs, ds, d), K.and.i(s1, Nt.Exp.is_valid(e, n), exp.strict(a, n, K.and.l(a1, Exp.lax(e, n), h2), nums.fst(Exp.nums(a), t9, g)), exp.strict(e, n, K.and.r(a1, Exp.lax(e, n), h2), nums.fst(Exp.nums(e), Ins.nums(c), g1))), ins.strict(c, n, fs, ds, d, K.and.r(a2, Ins.lax(c, n, fs, ds, d), h), g2))
    case Nt.Ins.flat_grow{+e, +c}:
      +a1 = Exp.lax(e, n)
      +g1 = nums.snd(Exp.nums(e), Ins.nums(c), g)
      +s1 = Nt.Exp.is_valid(e, n)
      K.and.i(s1, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), exp.strict(e, n, K.and.l(a1, Ins.lax(c, 1n+n, fs, ds, d), h), nums.fst(Exp.nums(e), Ins.nums(c), g)), ins.strict(c, 1n+n, fs, ds, d, K.and.r(a1, Ins.lax(c, 1n+n, fs, ds, d), h), g1))
    case Nt.Ins.jump{+f, +es}:
      -t11 = Nat.is_le(Nt.Fn.depth(f, ds), d)
      +t10 = Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))
      +a1 = Exps.lax(es, n)
      +a2 = a1 && t10
      +h2 = K.and.l(a2, t11, h)
      +s1 = Nt.Exp.all_valid(es, n)
      +s2 = s1 && t10
      K.and.i(s2, t11, K.and.i(s1, t10, exps.strict(es, n, K.and.l(a1, t10, h2), g), K.and.r(a1, t10, h2)), K.and.r(a2, t11, h))
    case Nt.Ins.goto{+e, +es}:
      -t13 = Nat.is_le(Nt.Call.limit(), d)
      +t12 = Te.any_takes.of2(fs, es)
      +a1 = Exp.lax(e, n)
      +a2 = a1 && Exps.lax(es, n)
      +a3 = a2 && t12
      +h3 = K.and.l(a3, t13, h)
      +h2 = K.and.l(a2, t12, h3)
      +g1 = nums.snd(Exp.nums(e), Exps.nums(es), g)
      +s1 = Nt.Exp.is_valid(e, n)
      +s2 = s1 && Nt.Exp.all_valid(es, n)
      +s3 = s2 && t12
      K.and.i(s3, t13, K.and.i(s2, t12, K.and.i(s1, Nt.Exp.all_valid(es, n), exp.strict(e, n, K.and.l(a1, Exps.lax(es, n), h2), nums.fst(Exp.nums(e), Exps.nums(es), g)), exps.strict(es, n, K.and.r(a1, Exps.lax(es, n), h2), g1)), K.and.r(a2, t12, h3)), K.and.r(a3, t13, h))
    case Nt.Ins.ret{+e}:
      exp.strict(e, n, h, g)
    case Nt.Ins.trap{}:
      h
