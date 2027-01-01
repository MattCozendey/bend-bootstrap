# selection: valid code, but for its numbers
# ==========================================
#
# The test of Native for a code (Nt.Ins.is_valid) without the question whether a number
# in it fits in a word, and the list of these numbers. Bend evaluates the first one for
# any layout of the memory; the numbers of the layout are too large to count up to.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ./valid.bend as V
import ../../../Shared/proofs/nums.bend as Nu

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
  Nv.wd.at.f2(15n, Nu.n16(), Bool, w, u => Wd.is_num(u), _ => False{},
    u => b => V.T(b) -> Nums.fit(Wd.nums(u)) -> V.T(Nt.Wd.is_const(u)),
    +u => e0 => _ => K.ff(V.T(Nt.Wd.is_const(u)), e0),
    {==},
    +a => _ => \{Tuple: h => _ => fit.some(Nt.Nat.fits(a), Nt.Wd.adr{a}, h); \{}},
    +n => _ => \{Tuple: h => _ => fit.some(Nt.Nat.fits(n), Nt.Wd.num{n}, h); \{}})(e, g)

def wd.strict(b: Bool, +w: Nt.Wd, e: {Wd.is_num(w) == b : Bool}, h: V.T(Bool.or(b, Nt.Wd.is_const(w))), g: Nums.fit(Wd.nums(w))) -> V.T(Nt.Wd.is_const(w)):
  match b:
    case True{}:
      wd.num(w, e, g)
    case False{}:
      h

def and.map(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +h: V.T(a && b), fa: V.T(a) -> V.T(c), fb: V.T(b) -> V.T(d)) -> V.T(c && d):
  V.both(c, d, fa(K.and.l(a, b, h)), fb(K.and.r(a, b, h)))

def and.l(+a: Bool, +b: Bool, +c: Bool, +h: V.T(a && b), fa: V.T(a) -> V.T(c)) -> V.T(c && b):
  V.both(c, b, fa(K.and.l(a, b, h)), K.and.r(a, b, h))

def and.r(+a: Bool, +b: Bool, +d: Bool, +h: V.T(a && b), fb: V.T(b) -> V.T(d)) -> V.T(a && d):
  V.both(a, d, K.and.l(a, b, h), fb(K.and.r(a, b, h)))

def exp.strict(e: Nt.Exp, +n: Nat, +h: V.T(Exp.lax(e, n)), +g: Nums.fit(Exp.nums(e))) -> V.T(Nt.Exp.is_valid(e, n)):
  match e:
    case Nt.Exp.loc{_}:
      h
    case Nt.Exp.imm{+w}:
      wd.strict(Wd.is_num(w), w, {==}, h, g)
    case Nt.Exp.reg{_}:
      h
    case Nt.Exp.load{+x, _}:
      exp.strict(x, n, h, g)
    case Nt.Exp.field{_, +x, _}:
      exp.strict(x, n, h, g)
    case Nt.Exp.byte{+x, +y}:
      and.map(Exp.lax(x, n), Exp.lax(y, n), Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), h,
        hx => exp.strict(x, n, hx, nums.fst(Exp.nums(x), Exp.nums(y), g)),
        hy => exp.strict(y, n, hy, nums.snd(Exp.nums(x), Exp.nums(y), g)))
    case Nt.Exp.op{+o, +x, +y}:
      and.map(Nt.Op.is_valid(o) && Exp.lax(x, n), Exp.lax(y, n), Nt.Op.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), h,
        h1 => and.r(Nt.Op.is_valid(o), Exp.lax(x, n), Nt.Exp.is_valid(x, n), h1, hx => exp.strict(x, n, hx, nums.fst(Exp.nums(x), Exp.nums(y), g))),
        hy => exp.strict(y, n, hy, nums.snd(Exp.nums(x), Exp.nums(y), g)))
    case Nt.Exp.if{+o, +x, +y, +a, +b}:
      +ns1 = List.append(&2, Nat, Exp.nums(y), List.append(&2, Nat, Exp.nums(a), Exp.nums(b)))
      +g1 = nums.snd(Exp.nums(x), ns1, g)
      +ns2 = List.append(&2, Nat, Exp.nums(a), Exp.nums(b))
      +g2 = nums.snd(Exp.nums(y), ns2, g1)
      and.map(Nt.Test.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n) && Exp.lax(a, n), Exp.lax(b, n),
        Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(b, n), h,
        h3 => and.map(Nt.Test.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n), Exp.lax(a, n),
          Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), h3,
          h2 => and.map(Nt.Test.is_valid(o) && Exp.lax(x, n), Exp.lax(y, n),
            Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), h2,
            h1 => and.r(Nt.Test.is_valid(o), Exp.lax(x, n), Nt.Exp.is_valid(x, n), h1, hx => exp.strict(x, n, hx, nums.fst(Exp.nums(x), ns1, g))),
            hy => exp.strict(y, n, hy, nums.fst(Exp.nums(y), ns2, g1))),
          ha => exp.strict(a, n, ha, nums.fst(Exp.nums(a), Exp.nums(b), g2))),
        hb => exp.strict(b, n, hb, nums.snd(Exp.nums(a), Exp.nums(b), g2)))

def exps.strict(es: List<&2, Nt.Exp>, +n: Nat, +h: V.T(Exps.lax(es, n)), +g: Nums.fit(Exps.nums(es))) -> V.T(Nt.Exp.all_valid(es, n)):
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      and.map(Exp.lax(e, n), Exps.lax(rest, n), Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(rest, n), h,
        he => exp.strict(e, n, he, nums.fst(Exp.nums(e), Exps.nums(rest), g)),
        hr => exps.strict(rest, n, hr, nums.snd(Exp.nums(e), Exps.nums(rest), g)))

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
      and.map(Exp.lax(e, n), Ins.lax(c, 1n+n, fs, ds, d), Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c, 1n+n, fs, ds, d), h,
        he => exp.strict(e, n, he, nums.fst(Exp.nums(e), Ins.nums(c), g)),
        hc => ins.strict(c, 1n+n, fs, ds, d, hc, nums.snd(Exp.nums(e), Ins.nums(c), g)))
    case Nt.Ins.if{+o, +x, +y, +u, +v}:
      +ns1 = List.append(&2, Nat, Exp.nums(y), List.append(&2, Nat, Ins.nums(u), Ins.nums(v)))
      +g1 = nums.snd(Exp.nums(x), ns1, g)
      +ns2 = List.append(&2, Nat, Ins.nums(u), Ins.nums(v))
      +g2 = nums.snd(Exp.nums(y), ns2, g1)
      and.map(Nt.Test.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n) && Ins.lax(u, n, fs, ds, d), Ins.lax(v, n, fs, ds, d),
        Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Ins.is_valid(u, n, fs, ds, d), Nt.Ins.is_valid(v, n, fs, ds, d), h,
        h3 => and.map(Nt.Test.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n), Ins.lax(u, n, fs, ds, d),
          Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Ins.is_valid(u, n, fs, ds, d), h3,
          h2 => and.map(Nt.Test.is_valid(o) && Exp.lax(x, n), Exp.lax(y, n),
            Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), h2,
            h1 => and.r(Nt.Test.is_valid(o), Exp.lax(x, n), Nt.Exp.is_valid(x, n), h1, hx => exp.strict(x, n, hx, nums.fst(Exp.nums(x), ns1, g))),
            hy => exp.strict(y, n, hy, nums.fst(Exp.nums(y), ns2, g1))),
          hu => ins.strict(u, n, fs, ds, d, hu, nums.fst(Ins.nums(u), Ins.nums(v), g2))),
        hv => ins.strict(v, n, fs, ds, d, hv, nums.snd(Ins.nums(u), Ins.nums(v), g2)))
    case Nt.Ins.cell{_, +es, +c}:
      and.map(Exps.lax(es, n), Ins.lax(c, 1n+n, fs, ds, d), Nt.Exp.all_valid(es, n), Nt.Ins.is_valid(c, 1n+n, fs, ds, d), h,
        he => exps.strict(es, n, he, nums.fst(Exps.nums(es), Ins.nums(c), g)),
        hc => ins.strict(c, 1n+n, fs, ds, d, hc, nums.snd(Exps.nums(es), Ins.nums(c), g)))
    case Nt.Ins.call{+u, +es, +c}:
      +cv = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d)
      and.map(Exps.lax(es, n) && cv, Ins.lax(c, 1n+n, fs, ds, d), Nt.Exp.all_valid(es, n) && cv, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), h,
        h1 => and.l(Exps.lax(es, n), cv, Nt.Exp.all_valid(es, n), h1, he => exps.strict(es, n, he, nums.fst(Exps.nums(es), Ins.nums(c), g))),
        hc => ins.strict(c, 1n+n, fs, ds, d, hc, nums.snd(Exps.nums(es), Ins.nums(c), g)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +c}:
      +cv = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d)
      +ns3 = List.append(&2, Nat, Exps.nums(es), Ins.nums(c))
      +ns2 = List.append(&2, Nat, Exp.nums(a), ns3)
      +ns1 = List.append(&2, Nat, Exp.nums(y), ns2)
      +g1 = nums.snd(Exp.nums(x), ns1, g)
      +g2 = nums.snd(Exp.nums(y), ns2, g1)
      +g3 = nums.snd(Exp.nums(a), ns3, g2)
      and.map(Nt.Test.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n) && Exp.lax(a, n) && Exps.lax(es, n) && cv, Ins.lax(c, 1n+n, fs, ds, d),
        Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n) && cv, Nt.Ins.is_valid(c, 1n+n, fs, ds, d), h,
        h5 => and.l(Nt.Test.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n) && Exp.lax(a, n) && Exps.lax(es, n), cv,
          Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(es, n), h5,
          h4 => and.map(Nt.Test.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n) && Exp.lax(a, n), Exps.lax(es, n),
            Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n), Nt.Exp.all_valid(es, n), h4,
            h3 => and.map(Nt.Test.is_valid(o) && Exp.lax(x, n) && Exp.lax(y, n), Exp.lax(a, n),
              Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Exp.is_valid(a, n), h3,
              h2 => and.map(Nt.Test.is_valid(o) && Exp.lax(x, n), Exp.lax(y, n),
                Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(y, n), h2,
                h1 => and.r(Nt.Test.is_valid(o), Exp.lax(x, n), Nt.Exp.is_valid(x, n), h1, hx => exp.strict(x, n, hx, nums.fst(Exp.nums(x), ns1, g))),
                hy => exp.strict(y, n, hy, nums.fst(Exp.nums(y), ns2, g1))),
              ha => exp.strict(a, n, ha, nums.fst(Exp.nums(a), ns3, g2))),
            hes => exps.strict(es, n, hes, nums.fst(Exps.nums(es), Ins.nums(c), g3)))),
        hc => ins.strict(c, 1n+n, fs, ds, d, hc, nums.snd(Exps.nums(es), Ins.nums(c), g3)))
    case Nt.Ins.store{+a, _, +e, +c}:
      +ns1 = List.append(&2, Nat, Exp.nums(e), Ins.nums(c))
      +g1 = nums.snd(Exp.nums(a), ns1, g)
      and.map(Exp.lax(a, n) && Exp.lax(e, n), Ins.lax(c, n, fs, ds, d), Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c, n, fs, ds, d), h,
        h1 => and.map(Exp.lax(a, n), Exp.lax(e, n), Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), h1,
          ha => exp.strict(a, n, ha, nums.fst(Exp.nums(a), ns1, g)),
          he => exp.strict(e, n, he, nums.fst(Exp.nums(e), Ins.nums(c), g1))),
        hc => ins.strict(c, n, fs, ds, d, hc, nums.snd(Exp.nums(e), Ins.nums(c), g1)))
    case Nt.Ins.set{+i, +e, +c}:
      and.map(Nat.is_lt(i, 8n) && Exp.lax(e, n), Ins.lax(c, n, fs, ds, d), Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c, n, fs, ds, d), h,
        h1 => and.r(Nat.is_lt(i, 8n), Exp.lax(e, n), Nt.Exp.is_valid(e, n), h1, he => exp.strict(e, n, he, nums.fst(Exp.nums(e), Ins.nums(c), g))),
        hc => ins.strict(c, n, fs, ds, d, hc, nums.snd(Exp.nums(e), Ins.nums(c), g)))
    case Nt.Ins.put{+a, +x, +e, +c}:
      +ns2 = List.append(&2, Nat, Exp.nums(e), Ins.nums(c))
      +ns1 = List.append(&2, Nat, Exp.nums(x), ns2)
      +g1 = nums.snd(Exp.nums(a), ns1, g)
      +g2 = nums.snd(Exp.nums(x), ns2, g1)
      and.map(Exp.lax(a, n) && Exp.lax(x, n) && Exp.lax(e, n), Ins.lax(c, n, fs, ds, d),
        Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c, n, fs, ds, d), h,
        h2 => and.map(Exp.lax(a, n) && Exp.lax(x, n), Exp.lax(e, n), Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), h2,
          h1 => and.map(Exp.lax(a, n), Exp.lax(x, n), Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(x, n), h1,
            ha => exp.strict(a, n, ha, nums.fst(Exp.nums(a), ns1, g)),
            hx => exp.strict(x, n, hx, nums.fst(Exp.nums(x), ns2, g1))),
          he => exp.strict(e, n, he, nums.fst(Exp.nums(e), Ins.nums(c), g2))),
        hc => ins.strict(c, n, fs, ds, d, hc, nums.snd(Exp.nums(e), Ins.nums(c), g2)))
    case Nt.Ins.grow{+e, +c}:
      and.map(Exp.lax(e, n), Ins.lax(c, 1n+n, fs, ds, d), Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c, 1n+n, fs, ds, d), h,
        he => exp.strict(e, n, he, nums.fst(Exp.nums(e), Ins.nums(c), g)),
        hc => ins.strict(c, 1n+n, fs, ds, d, hc, nums.snd(Exp.nums(e), Ins.nums(c), g)))
    case Nt.Ins.flat_get{+e, +c}:
      and.map(Exp.lax(e, n), Ins.lax(c, 1n+n, fs, ds, d), Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c, 1n+n, fs, ds, d), h,
        he => exp.strict(e, n, he, nums.fst(Exp.nums(e), Ins.nums(c), g)),
        hc => ins.strict(c, 1n+n, fs, ds, d, hc, nums.snd(Exp.nums(e), Ins.nums(c), g)))
    case Nt.Ins.flat_set{+a, +e, +c}:
      +ns1 = List.append(&2, Nat, Exp.nums(e), Ins.nums(c))
      +g1 = nums.snd(Exp.nums(a), ns1, g)
      and.map(Exp.lax(a, n) && Exp.lax(e, n), Ins.lax(c, n, fs, ds, d), Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c, n, fs, ds, d), h,
        h1 => and.map(Exp.lax(a, n), Exp.lax(e, n), Nt.Exp.is_valid(a, n), Nt.Exp.is_valid(e, n), h1,
          ha => exp.strict(a, n, ha, nums.fst(Exp.nums(a), ns1, g)),
          he => exp.strict(e, n, he, nums.fst(Exp.nums(e), Ins.nums(c), g1))),
        hc => ins.strict(c, n, fs, ds, d, hc, nums.snd(Exp.nums(e), Ins.nums(c), g1)))
    case Nt.Ins.flat_grow{+e, +c}:
      and.map(Exp.lax(e, n), Ins.lax(c, 1n+n, fs, ds, d), Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c, 1n+n, fs, ds, d), h,
        he => exp.strict(e, n, he, nums.fst(Exp.nums(e), Ins.nums(c), g)),
        hc => ins.strict(c, 1n+n, fs, ds, d, hc, nums.snd(Exp.nums(e), Ins.nums(c), g)))
    case Nt.Ins.jump{+f, +es}:
      +fi = Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))
      and.l(Exps.lax(es, n) && fi, Nat.is_le(Nt.Fn.depth(f, ds), d), Nt.Exp.all_valid(es, n) && fi, h,
        h1 => and.l(Exps.lax(es, n), fi, Nt.Exp.all_valid(es, n), h1, he => exps.strict(es, n, he, g)))
    case Nt.Ins.goto{+e, +es}:
      +at = Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es))
      and.l(Exp.lax(e, n) && Exps.lax(es, n) && at, Nat.is_le(Nt.Call.limit(), d), Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n) && at, h,
        h2 => and.l(Exp.lax(e, n) && Exps.lax(es, n), at, Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(es, n), h2,
          h1 => and.map(Exp.lax(e, n), Exps.lax(es, n), Nt.Exp.is_valid(e, n), Nt.Exp.all_valid(es, n), h1,
            he => exp.strict(e, n, he, nums.fst(Exp.nums(e), Exps.nums(es), g)),
            hes => exps.strict(es, n, hes, nums.snd(Exp.nums(e), Exps.nums(es), g)))))
    case Nt.Ins.ret{+e}:
      exp.strict(e, n, h, g)
    case Nt.Ins.trap{}:
      h
