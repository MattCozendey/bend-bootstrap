# roles: the functions that write and read blocks are valid code
# =============================================================

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as B
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/head.bend as Nh
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../codec.bend as Cd
import ../names.bend as Nm
import ../block.bend as Bl
import ./names_spec.bend as Ns
import ./valid_block_spec.bend as S

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Funs() -> Data:
  List<&2, Nt.Fun>

# Types
# -----

# the tests of Native as a type: the tests on expressions, one for each instruction, and the calls. c has bound n locals, in a
# function of the bound d
def Ok(c: Nt.Ins, +n: Nat, +fs: Funs(), +ds: List<&2, Nat>, +d: Nat) -> Data:
  match c:
    case Nt.Ins.let{+e, +k}:
      K.P2(T(Nt.Exp.is_valid(e, n)), Ok(k, 1n+n, fs, ds, d))
    case Nt.Ins.cell{_, +es, +k}:
      K.P2(T(Nt.Exp.all_valid(es, n)), Ok(k, 1n+n, fs, ds, d))
    case Nt.Ins.store{+a, _, +e, +k}:
      K.P2(T(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n)), Ok(k, n, fs, ds, d))
    case Nt.Ins.set{+i, +e, +k}:
      K.P2(T(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, n)), Ok(k, n, fs, ds, d))
    case Nt.Ins.put{+a, +x, +e, +k}:
      K.P2(T(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n)), Ok(k, n, fs, ds, d))
    case Nt.Ins.if{+o, +x, +y, +p, +m}:
      K.P2(T(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n)), K.P2(Ok(p, n, fs, ds, d), Ok(m, n, fs, ds, d)))
    case Nt.Ins.call{+u, +es, +k}:
      K.P2(T(Nt.Exp.all_valid(es, n)), K.P2(T(Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d)), Ok(k, 1n+n, fs, ds, d)))
    case Nt.Ins.jump{+f, +es}:
      K.P2(T(Nt.Exp.all_valid(es, n)), T(Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)) && Nat.is_le(Nt.Fn.depth(f, ds), d)))
    case +c0:
      T(Nt.Ins.is_valid(c0, n, fs, ds, d))

def ok.valid(c: Nt.Ins, +n: Nat, +fs: Funs(), +ds: List<&2, Nat>, +d: Nat, h: Ok(c, n, fs, ds, d)) -> T(Nt.Ins.is_valid(c, n, fs, ds, d)):
  match c h:
    case Nt.Ins.let{+e, +k} Tuple{h1, h2}:
      K.and.i(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(k, 1n+n, fs, ds, d), h1, ok.valid(k, 1n+n, fs, ds, d, h2))
    case Nt.Ins.cell{_, +es, +k} Tuple{h1, h2}:
      K.and.i(Nt.Exp.all_valid(es, n), Nt.Ins.is_valid(k, 1n+n, fs, ds, d), h1, ok.valid(k, 1n+n, fs, ds, d, h2))
    case Nt.Ins.store{+a, _, +e, +k} Tuple{h1, h2}:
      K.and.i(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(k, n, fs, ds, d), h1, ok.valid(k, n, fs, ds, d, h2))
    case Nt.Ins.set{+i, +e, +k} Tuple{h1, h2}:
      K.and.i(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(k, n, fs, ds, d), h1, ok.valid(k, n, fs, ds, d, h2))
    case Nt.Ins.put{+a, +x, +e, +k} Tuple{h1, h2}:
      K.and.i(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(k, n, fs, ds, d), h1, ok.valid(k, n, fs, ds, d, h2))
    case Nt.Ins.if{+o, +x, +y, +p, +m} Tuple{h1, Tuple{h2, h3}}:
      +t = Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n)
      K.and.i(t && Nt.Ins.is_valid(p, n, fs, ds, d), Nt.Ins.is_valid(m, n, fs, ds, d), K.and.i(t, Nt.Ins.is_valid(p, n, fs, ds, d), h1, ok.valid(p, n, fs, ds, d, h2)), ok.valid(m, n, fs, ds, d, h3))
    case Nt.Ins.call{+u, +es, +k} Tuple{h1, Tuple{h2, h3}}:
      +t = Nt.Exp.all_valid(es, n)
      +v = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d)
      K.and.i(t && v, Nt.Ins.is_valid(k, 1n+n, fs, ds, d), K.and.i(t, v, h1, h2), ok.valid(k, 1n+n, fs, ds, d, h3))
    case Nt.Ins.jump{+f, +es} Tuple{h1, h2}:
      +t = Nt.Exp.all_valid(es, n)
      +v = Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))
      +l = Nat.is_le(Nt.Fn.depth(f, ds), d)
      %Equal.sym(Bool, Bool.and(Bool.and(t, v), l), Bool.and(t, Bool.and(v, l)), B.and.assoc(t, v, l)) : T(_)
      K.and.i(t, Bool.and(v, l), h1, h2)
    case Nt.Ins.fix{_, _, _, _, _, _, _} h:
      h
    case Nt.Ins.grow{_, _} h:
      h
    case Nt.Ins.flat_get{_, _} h:
      h
    case Nt.Ins.flat_set{_, _, _} h:
      h
    case Nt.Ins.flat_grow{_, _} h:
      h
    case Nt.Ins.goto{_, _} h:
      h
    case Nt.Ins.ret{_} h:
      h
    case Nt.Ins.trap{} h:
      h

# and back
def valid.ok(c: Nt.Ins, +n: Nat, +fs: Funs(), +ds: List<&2, Nat>, +d: Nat, +h: T(Nt.Ins.is_valid(c, n, fs, ds, d))) -> Ok(c, n, fs, ds, d):
  match c h:
    case Nt.Ins.let{+e, +k} +h:
      +t = Nt.Exp.is_valid(e, n)
      +v = Nt.Ins.is_valid(k, 1n+n, fs, ds, d)
      (K.and.l(t, v, h), valid.ok(k, 1n+n, fs, ds, d, K.and.r(t, v, h)))
    case Nt.Ins.cell{_, +es, +k} +h:
      +t = Nt.Exp.all_valid(es, n)
      +v = Nt.Ins.is_valid(k, 1n+n, fs, ds, d)
      (K.and.l(t, v, h), valid.ok(k, 1n+n, fs, ds, d, K.and.r(t, v, h)))
    case Nt.Ins.store{+a, _, +e, +k} +h:
      +t = Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n)
      +v = Nt.Ins.is_valid(k, n, fs, ds, d)
      (K.and.l(t, v, h), valid.ok(k, n, fs, ds, d, K.and.r(t, v, h)))
    case Nt.Ins.set{+i, +e, +k} +h:
      +t = Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, n)
      +v = Nt.Ins.is_valid(k, n, fs, ds, d)
      (K.and.l(t, v, h), valid.ok(k, n, fs, ds, d, K.and.r(t, v, h)))
    case Nt.Ins.put{+a, +x, +e, +k} +h:
      +t = Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n)
      +v = Nt.Ins.is_valid(k, n, fs, ds, d)
      (K.and.l(t, v, h), valid.ok(k, n, fs, ds, d, K.and.r(t, v, h)))
    case Nt.Ins.if{+o, +x, +y, +p, +m} +h:
      +t = Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n)
      +v = Nt.Ins.is_valid(p, n, fs, ds, d)
      +w = Nt.Ins.is_valid(m, n, fs, ds, d)
      (K.and.l(t, v, K.and.l(t && v, w, h)), (valid.ok(p, n, fs, ds, d, K.and.r(t, v, K.and.l(t && v, w, h))), valid.ok(m, n, fs, ds, d, K.and.r(t && v, w, h))))
    case Nt.Ins.call{+u, +es, +k} +h:
      +t = Nt.Exp.all_valid(es, n)
      +v = Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d)
      +w = Nt.Ins.is_valid(k, 1n+n, fs, ds, d)
      (K.and.l(t, v, K.and.l(t && v, w, h)), (K.and.r(t, v, K.and.l(t && v, w, h)), valid.ok(k, 1n+n, fs, ds, d, K.and.r(t && v, w, h))))
    case Nt.Ins.jump{+f, +es} +h:
      +t = Nt.Exp.all_valid(es, n)
      +v = Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es))
      +l = Nat.is_le(Nt.Fn.depth(f, ds), d)
      (K.and.l(t, v, K.and.l(t && v, l, h)), K.and.i(v, l, K.and.r(t, v, K.and.l(t && v, l, h)), K.and.r(t && v, l, h)))
    case Nt.Ins.fix{_, _, _, _, _, _, _} +h:
      h
    case Nt.Ins.grow{_, _} +h:
      h
    case Nt.Ins.flat_get{_, _} +h:
      h
    case Nt.Ins.flat_set{_, _, _} +h:
      h
    case Nt.Ins.flat_grow{_, _} +h:
      h
    case Nt.Ins.goto{_, _} +h:
      h
    case Nt.Ins.ret{_} +h:
      h
    case Nt.Ins.trap{} +h:
      h

# Functions
# ---------

# fs has the function u of the runtime, of n words, with the bound x
def Has(+u: Nat, +n: Nat, +x: Nat, +fs: Funs(), +ds: List<&2, Nat>) -> Data:
  K.P2(T(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, n)), {Nt.Fn.depth(Nt.Fn.rt{u}, ds) == x : Nat})

def is_in(+u: Nat, +n: Nat, +c: Nt.Ins, +fs: Funs(), h: {Nt.Fun.find(fs, Nt.Fn.rt{u}) == Some{Nt.Fun{Nt.Fn.rt{u}, n, c}} : Maybe<&2, Nt.Fun>}) -> T(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, n)):
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, Nt.Fn.rt{u}), Some{Nt.Fun{Nt.Fn.rt{u}, n, c}}, h) : T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(_, n)))
  %Equal.sym(Bool, Nat.is_eq(n, n), True{}, K.eq.refl(n)) : T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(_, c)))
  {==}

def jump(+u: Nat, +n: Nat, +x: Nat, +fs: Funs(), +ds: List<&2, Nat>, +d: Nat, h: Has(u, n, x, fs, ds), le: T(Nat.is_le(x, d))) -> T(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, n) && Nat.is_le(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d)):
  (a, e) = h
  K.and.i(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, n), Nat.is_le(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), a, (%Equal.sym(Nat, Nt.Fn.depth(Nt.Fn.rt{u}, ds), x, e) : T(Nat.is_le(_, d)); le))

def call(+u: Nat, +n: Nat, +x: Nat, +fs: Funs(), +ds: List<&2, Nat>, +d: Nat, h: Has(u, n, x, fs, ds), lt: T(Nat.is_lt(x, d))) -> T(Nt.Call.is_valid(u, n, fs, ds, d)):
  (a, e) = h
  K.and.i(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, n), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), a, (%Equal.sym(Nat, Nt.Fn.depth(Nt.Fn.rt{u}, ds), x, e) : T(Nat.is_lt(_, d)); lt))

# one function before the others
def con(+u: Nat, +n: Nat, +c: Nt.Ins, +rest: Funs(), +fs: Funs(), +ds: List<&2, Nat>, +d: Nat, e: {Nt.Fn.depth(Nt.Fn.rt{u}, ds) == d : Nat}, small: T(Nat.is_lt(n, Nt.Fun.limit())), hc: Ok(c, n, fs, ds, d),
  hr: T(Nt.Fun.all_valid(rest, fs, ds))) -> T(Nt.Fun.all_valid(Con{Nt.Fun{Nt.Fn.rt{u}, n, c}, rest}, fs, ds)):
  +f = {Nt.Fn.rt{u} : Nt.Fn}
  +a = Nat.is_lt(n, Nt.Fun.limit())
  +b = Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds))
  %Equal.sym(Bool, Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds), a && b && Nt.Fun.all_valid(rest, fs, ds), Nh.all.con(f, n, c, rest, fs, ds)) : T(_)
  K.and.i(a && b, Nt.Fun.all_valid(rest, fs, ds), K.and.i(a, b, small, (%Equal.sym(Nat, Nt.Fn.depth(f, ds), d, e) : T(Nt.Ins.is_valid(c, n, fs, ds, _)); ok.valid(c, n, fs, ds, d, hc))), hr)

# Expressions
# -----------

def Good(+e: Nt.Exp, +n: Nat) -> Data:
  T(Nt.Exp.is_valid(e, n))

def u32.ok(x: U32, +n: Nat) -> Good(Cd.Exp.u32(x), n):
  match x:
    case U32{_}:
      {==}

def byte.ok(+e: Nt.Exp, +n: Nat, h: Good(e, n)) -> Good(Cd.Byte.of(e), n):
  K.and.i(Nt.Exp.is_valid(e, n), True{}, h, {==})

def right.ok(+e: Nt.Exp, +i: Nat, +n: Nat, small: Good(Rt.W(Sl.Wd.of(Fl.Val.nat{i})), n), h: Good(e, n)) -> Good(Cd.Exp.right(e, i), n):
  K.and.i(Nt.Exp.is_valid(e, n), Nt.Exp.is_valid(Rt.W(Sl.Wd.of(Fl.Val.nat{i})), n), h, small)

def skip.ok(+x: Nt.Exp, +i: Nat, +n: Nat, small: Good(Rt.N(i), n), h: Good(x, n)) -> Good(Cd.Exp.skip(x, i), n):
  K.and.i(Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(Rt.N(i), n), h, small)

def put.ok(+n: Nat, +x: Nt.Exp, +e: Nt.Exp, h0: Good(Rt.L(0n), n), hx: Good(x, n), he: Good(e, n)) -> T(Nt.Exp.is_valid(Rt.L(0n), n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n)):
  K.and.i(Nt.Exp.is_valid(Rt.L(0n), n) && Nt.Exp.is_valid(x, n), Nt.Exp.is_valid(e, n), K.and.i(Nt.Exp.is_valid(Rt.L(0n), n), Nt.Exp.is_valid(x, n), h0, hx), he)

# the four bytes of e, of a word whose code is right
def half.ok(+x: Nt.Exp, +e: Nt.Exp, +c: Nt.Ins, +n: Nat, +fs: Funs(), +ds: List<&2, Nat>, +d: Nat, +h0: Good(Rt.L(0n), n), +hx: Good(x, n), +he: Good(e, n), hc: Ok(c, n, fs, ds, d)) ->
  Ok(Cd.Half.put(Rt.L(0n), x, e, c), n, fs, ds, d):
  (put.ok(n, x, Cd.Byte.of(e), h0, hx, byte.ok(e, n, he)),
    (put.ok(n, Cd.Exp.skip(x, 1n), Cd.Byte.of(Cd.Exp.right(e, 8n)), h0, skip.ok(x, 1n, n, {==}, hx), byte.ok(Cd.Exp.right(e, 8n), n, right.ok(e, 8n, n, {==}, he))),
      (put.ok(n, Cd.Exp.skip(x, 2n), Cd.Byte.of(Cd.Exp.right(e, 16n)), h0, skip.ok(x, 2n, n, {==}, hx), byte.ok(Cd.Exp.right(e, 16n), n, right.ok(e, 16n, n, {==}, he))),
        (put.ok(n, Cd.Exp.skip(x, 3n), Cd.Byte.of(Cd.Exp.right(e, 24n)), h0, skip.ok(x, 3n, n, {==}, hx), byte.ok(Cd.Exp.right(e, 24n), n, right.ok(e, 24n, n, {==}, he))), hc))))

def word.ok(+x: Nt.Exp, +lo: Nt.Exp, +hi: Nt.Exp, +c: Nt.Ins, +n: Nat, +fs: Funs(), +ds: List<&2, Nat>, +d: Nat, +h0: Good(Rt.L(0n), n), +hx: Good(x, n), +hl: Good(lo, n), +hh: Good(hi, n), hc: Ok(c, n, fs, ds, d)) ->
  Ok(Cd.Word.put(Rt.L(0n), x, lo, hi, c), n, fs, ds, d):
  half.ok(x, lo, Cd.Half.put(Rt.L(0n), Cd.Exp.skip(x, 4n), hi, c), n, fs, ds, d, h0, hx, hl, half.ok(Cd.Exp.skip(x, 4n), hi, c, n, fs, ds, d, h0, skip.ok(x, 4n, n, {==}, hx), hh, hc))

# The writer: its functions have the bound 2
# ------------------------------------------

def Next(+b: Nat, +fs: Funs(), +ds: List<&2, Nat>) -> Data:
  Has(b, 5n, 2n, fs, ds)

def Label(+b: Nat, +fs: Funs(), +ds: List<&2, Nat>) -> Data:
  Has(7n+b, 1n, 1n, fs, ds)

# with 6 + n locals
def leaf.at(+b: Nat, +x: Nt.Exp, +lo: Nt.Exp, +hi: Nt.Exp, +n: Nat, +fs: Funs(), +ds: List<&2, Nat>, h: Next(b, fs, ds), +hx: Good(x, 6n+n), +hl: Good(lo, 6n+n), +hh: Good(hi, 6n+n)) ->
  Ok(Bl.Leaf.at(b, x, lo, hi), 6n+n, fs, ds, 2n):
  word.ok(x, lo, hi, Rt.Go(Bl.Code.next(b), [Rt.L(0n), Cd.Exp.skip(x, 8n), Rt.L(5n), Rt.L(3n), Rt.L(4n)]), 6n+n, fs, ds, 2n, {==}, hx, hl, hh,
    (K.and.i(Nt.Exp.is_valid(Cd.Exp.skip(x, 8n), 6n+n), True{}, skip.ok(x, 8n, 6n+n, {==}, hx), {==}), jump(b, 5n, 2n, fs, ds, 2n, h, {==})))

def leaf(+b: Nat, +lo: Nt.Exp, +hi: Nt.Exp, +n: Nat, +fs: Funs(), +ds: List<&2, Nat>, h: Next(b, fs, ds), +hl: Good(lo, 6n+n), +hh: Good(hi, 6n+n)) -> Ok(Bl.Leaf(b, lo, hi), 6n+n, fs, ds, 2n):
  leaf.at(b, Rt.L(1n), lo, hi, n, fs, ds, h, {==}, hl, hh)

# with 6 + i locals, whose number of the label is the next one
def leaf.label(+b: Nat, +e: Nt.Exp, +hi: Nt.Exp, +i: Nat, +fs: Funs(), +ds: List<&2, Nat>, +h: Next(b, fs, ds), +l: Label(b, fs, ds), +he: Good(e, 6n+i), +own: Good(Rt.L(6n+i), 7n+i), +hh: Good(hi, 7n+i)) ->
  Ok(Bl.Leaf.label(b, e, 6n+i, hi), 6n+i, fs, ds, 2n):
  (K.and.i(Nt.Exp.is_valid(e, 6n+i), True{}, he, {==}), (call(7n+b, 1n, 1n, fs, ds, 2n, l, {==}),
    (K.and.i(Nt.Exp.is_valid(Rt.L(6n+i), 7n+i), True{}, own, {==}), ({==}, leaf(b, Rt.L(6n+i), hi, 1n+i, fs, ds, h, own, hh)))))

# the Word at the local 6 of 8, of fewer than p bits
def words(p: Nat, +b: Nat, +fs: Funs(), +ds: List<&2, Nat>, +small: T(Nat.is_le(p, 32n)), +h: Next(b, fs, ds)) -> Ok(Bl.Words.put(p, b, Rt.L(6n)), 8n, fs, ds, 2n):
  match p small:
    case 0n _:
      {==}
    case 1n++q +small:
      +le = {K.le.trans(q, 1n+q, 32n, K.le.right(1n, q), small) : T(Nat.is_le(q, 32n))}
      +l3 = {K.and.i(Nat.is_le(q, 32n) && True{}, True{}, K.and.i(Nat.is_le(q, 32n), True{}, le, {==}), {==}) : T(Nat.is_le(q, 32n) && True{} && True{})}
      (l3, (leaf(b, Bl.Low(Nt.Prim.word_u32{q}, Rt.L(6n)), Cd.Exp.u32(Bl.Tag.word(q)), 2n, fs, ds, h, l3, u32.ok(Bl.Tag.word(q), 8n)), words(q, b, fs, ds, le, h)))

def Fun.ins(d: Nt.Fun) -> Nt.Ins:
  match d:
    case Nt.Fun{_, _, c}:
      c

def next.ok(+b: Nat, +fs: Funs(), +ds: List<&2, Nat>, +nx: Next(b, fs, ds), +pu: Has(1n+b, 7n, 2n, fs, ds), +la: Has(2n+b, 7n, 2n, fs, ds), +lb: Label(b, fs, ds)) -> Ok(Fun.ins(Bl.Fun.next(b)), 5n, fs, ds, 2n):
  ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, (({==}, jump(2n+b, 7n, 2n, fs, ds, 2n, la, {==})),
    ({==}, (({==}, (leaf(b, Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.hole()), 2n, fs, ds, nx, {==}, {==}),
    ({==}, (({==}, ({==},
    ({==}, ({==},
    ({==}, ({==}, ({==}, ({==},
    ({==}, ({==}, jump(1n+b, 7n, 2n, fs, ds, 2n, pu, {==}))))))))))),
    ({==}, (leaf(b, Rt.L(6n), Cd.Exp.u32(Bl.Tag.u32()), 2n, fs, ds, nx, {==}, {==}),
    ({==}, (leaf(b, Bl.Low(Nt.Prim.u32_from_nat{}, Rt.L(6n)), Cd.Exp.u32(Bl.Tag.nat()), 2n, fs, ds, nx, {==}, {==}),
    ({==}, (leaf(b, Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.nil()), 2n, fs, ds, nx, {==}, {==}),
    ({==}, (leaf.label(b, Rt.L(6n), Cd.Exp.u32(Bl.Tag.lab()), 2n, fs, ds, nx, lb, {==}, {==}, {==}),
    ({==}, (words(32n, b, fs, ds, {==}, nx),
    ({==}, (leaf(b, Bl.Low(Nt.Prim.word_u32{32n}, Rt.L(6n)), Cd.Exp.u32(Bl.Tag.word(32n)), 2n, fs, ds, nx, {==}, {==}),
    ({==}, ({==},
    ({==}, (({==}, (leaf.label(b, Rt.Op1(Nt.Op.label{}, Rt.L(6n)), Cd.Exp.u32(Bl.Tag.ctor()), 2n, fs, ds, nx, lb, {==}, {==}, {==}),
    {==})),
    ({==}, (leaf(b, Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.rfl()), 2n, fs, ds, nx, {==}, {==}),
    ({==}, ({==},
    ({==}, ({==},
    leaf(b, Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.opq()), 2n, fs, ds, nx, {==}, {==}))))))))))))))))))))))))))),
    leaf(b, Rt.L(6n), Rt.Op1(Nt.Op.u32_of_num{}, Rt.Sub(Rt.L(7n), Rt.N(2n))), 2n, fs, ds, nx, {==}, {==}))))))))))

def push.ok(+b: Nat, +fs: Funs(), +ds: List<&2, Nat>, +nx: Next(b, fs, ds), +pu: Has(1n+b, 7n, 2n, fs, ds)) -> Ok(Fun.ins(Bl.Fun.push(b)), 7n, fs, ds, 2n):
  ({==}, (({==}, jump(b, 5n, 2n, fs, ds, 2n, nx, {==})),
    ({==}, ({==}, ({==}, ({==}, jump(1n+b, 7n, 2n, fs, ds, 2n, pu, {==})))))))

def last.ok(+b: Nat, +fs: Funs(), +ds: List<&2, Nat>, +nx: Next(b, fs, ds), +lb: Label(b, fs, ds)) -> Ok(Fun.ins(Bl.Fun.last(b)), 7n, fs, ds, 2n):
  ({==}, (({==}, (leaf(b, Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.con()), 1n, fs, ds, nx, {==}, {==}),
    word.ok(Rt.L(1n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.nil()), Cd.Word.put(Rt.L(0n), Cd.Exp.skip(Rt.L(1n), 8n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.con()), Bl.Leaf.at(b, Cd.Exp.skip(Rt.L(1n), 16n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.con()))), 7n, fs, ds, 2n, {==}, {==}, {==}, {==},
    word.ok(Cd.Exp.skip(Rt.L(1n), 8n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.con()), Bl.Leaf.at(b, Cd.Exp.skip(Rt.L(1n), 16n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.con())), 7n, fs, ds, 2n, {==}, {==}, {==}, {==},
      leaf.at(b, Cd.Exp.skip(Rt.L(1n), 16n), Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.con()), 1n, fs, ds, nx, {==}, {==}, {==}))))),
    ({==}, (({==}, (leaf(b, Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.pair(Bk.Quan.Q0{})), 1n, fs, ds, nx, {==}, {==}),
    ({==}, (leaf(b, Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.pair(Bk.Quan.Q1{})), 1n, fs, ds, nx, {==}, {==}),
    leaf(b, Cd.Exp.u32(0), Cd.Exp.u32(Bl.Tag.pair(Bk.Quan.Q2{})), 1n, fs, ds, nx, {==}, {==}))))),
    leaf.label(b, Rt.Op1(Nt.Op.label{}, Rt.L(6n)), Cd.Exp.add(Cd.Exp.u32(Bl.Tag.ctor()), Cd.Exp.mul(Cd.Exp.u32(256), Rt.Op1(Nt.Op.u32_of_num{}, Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{Rt.L(6n), 0n}, Rt.L(6n)}))), 1n, fs, ds, nx, lb, {==}, {==}, {==})))))

# The reader
# ----------

def read.ok(+b: Nat, +o: Nt.Ins, +fs: Funs(), +ds: List<&2, Nat>, +na: Has(3n+b, 1n, 1n, fs, ds), +re: Has(4n+b, 4n, 2n, fs, ds), +ct: Has(5n+b, 8n, 2n, fs, ds), +bi: Has(6n+b, 6n, 2n, fs, ds), of: Ok(o, 7n, fs, ds, 2n)) ->
  Ok(Fun.ins(Bl.Fun.read(b, o)), 4n, fs, ds, 2n):
  ({==}, ({==},
    ({==}, ({==}, ({==}, ({==}, (({==}, (call(3n+b, 1n, 1n, fs, ds, 2n, na, {==}), ({==}, ({==},
    ({==}, (({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))),
    ({==}, (({==}, jump(5n+b, 8n, 2n, fs, ds, 2n, ct, {==})),
    {==})))))))),
    ({==}, (({==}, (({==}, (({==}, (call(3n+b, 1n, 1n, fs, ds, 2n, na, {==}), ({==}, ({==},
    ({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))))))),
    ({==}, (({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))),
    ({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))))))),
    ({==}, (({==}, ({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==})))),
    ({==}, (({==}, ({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==})))),
    ({==}, ({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==})))))))))),
    ({==}, (({==}, (({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))),
    ({==}, (({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))),
    ({==}, jump(6n+b, 6n, 2n, fs, ds, 2n, bi, {==})))))),
    ({==}, (({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))),
    ({==}, (({==}, (({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))),
    ({==}, ({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==})))))),
    ({==}, (({==}, (call(3n+b, 1n, 1n, fs, ds, 2n, na, {==}), ({==}, ({==},
    ({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))))))),
    ({==}, (({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))),
    ({==}, (({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))),
    ({==}, (of,
    {==})))))))))))))))))))))))

def ctor.ok(+b: Nat, +fs: Funs(), +ds: List<&2, Nat>, +re: Has(4n+b, 4n, 2n, fs, ds), +ct: Has(5n+b, 8n, 2n, fs, ds)) -> Ok(Fun.ins(Bl.Fun.ctor(b)), 8n, fs, ds, 2n):
  ({==}, (({==}, ({==}, ({==}, jump(5n+b, 8n, 2n, fs, ds, 2n, ct, {==})))),
    ({==}, ({==}, ({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==})))))))

def bits.of(m: Nat, +b: Nat, +fs: Funs(), +ds: List<&2, Nat>, +re: Has(4n+b, 4n, 2n, fs, ds), +small: T(Nat.is_le(m, 33n))) -> Ok(Bl.Bits.tests(m, b), 6n, fs, ds, 2n):
  match m small:
    case 0n _:
      {==}
    case 1n++n +small:
      +l3 = {K.and.i(Nat.is_le(n, 32n) && True{}, True{}, K.and.i(Nat.is_le(n, 32n), True{}, small, {==}), {==}) : T(Nat.is_le(n, 32n) && True{} && True{})}
      (u32.ok(U32.from_nat(n), 6n), ((l3, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))), bits.of(n, b, fs, ds, re, K.le.trans(n, 1n+n, 33n, K.le.right(1n, n), small))))

def bits.ok(+b: Nat, +fs: Funs(), +ds: List<&2, Nat>, +re: Has(4n+b, 4n, 2n, fs, ds)) -> Ok(Fun.ins(Bl.Fun.bits(b)), 6n, fs, ds, 2n):
  ({==}, (({==}, ({==}, jump(4n+b, 4n, 2n, fs, ds, 2n, re, {==}))),
    bits.of(33n, b, fs, ds, re, {==})))

# the search of a name by its bits calls nothing
def names.ok(m: Nat, +bit: U32, ks: List<&2, Bl.Numbered>, +fs: Funs(), +ds: List<&2, Nat>, +d: Nat) -> Ok(Bl.Name.tests(m, bit, ks), 1n, fs, ds, d):
  match m ks:
    case 0n Nil{}:
      {==}
    case 0n Con{Bl.Numbered{+n, +k}, Nil{}}:
      (u32.ok(n, 1n), ({==}, {==}))
    case 1n+_ Nil{}:
      {==}
    case 1n+_ Con{Bl.Numbered{+n, +k}, Nil{}}:
      (u32.ok(n, 1n), ({==}, {==}))
    case 0n Con{Bl.Numbered{+n, +k}, Con{_, _}}:
      (u32.ok(n, 1n), ({==}, {==}))
    case 1n++p Con{+x, Con{+y, +rest}}:
      +more = {Con{x, Con{y, rest}} : List<&2, Bl.Numbered>}
      (K.and.i(Nt.Exp.is_valid(Cd.Exp.u32(bit), 1n), True{}, u32.ok(bit, 1n), {==}),
        (names.ok(p, U32.shl(bit), Bl.Numbered.with(more, bit, False{}), fs, ds, d), names.ok(p, U32.shl(bit), Bl.Numbered.with(more, bit, True{}), fs, ds, d)))

# The labels
# ----------

def Names() -> Data:
  List<&2, Nm.Name()>

# when names are left, the function u looks at them
def Need(ks: Names(), +u: Nat, +fs: Funs(), +ds: List<&2, Nat>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{_, _}:
      Has(u, 1n, 1n, fs, ds)

def tests.ok(n: Nat, ks: Names(), +ns: Nm.Names, +u: Nat, +fs: Funs(), +ds: List<&2, Nat>, h: Need(Bl.Names.drop(n, ks), u, fs, ds)) -> Ok(Bl.Label.tests(n, ks, ns, u), 1n, fs, ds, 1n):
  match n ks h:
    case 0n Nil{} _:
      {==}
    case 1n+_ Nil{} _:
      {==}
    case 0n Con{_, _} h:
      ({==}, jump(u, 1n, 1n, fs, ds, 1n, h, {==}))
    case 1n+p Con{+k, rest} h:
      ({==}, (u32.ok(Nm.Names.label(ns, k), 1n), tests.ok(p, rest, ns, u, fs, ds, h)))

def Len(ks: Names()) -> Nat:
  List.length(&2, Nm.Name(), ks)

def drop.len(n: Nat, ks: Names()) -> T(Nat.is_le(Len(Bl.Names.drop(n, ks)), Len(ks))):
  match n ks:
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 0n Con{+k, +rest}:
      K.le.refl(Len(Con{k, rest}))
    case 1n++p Con{_, +rest}:
      K.le.trans(Len(Bl.Names.drop(p, rest)), Len(rest), 1n+Len(rest), drop.len(p, rest), K.le.right(1n, Len(rest)))

def need.of(ks: Names(), left: Names(), +ns: Nm.Names, +u: Nat, +fs: Funs(), +ds: List<&2, Nat>, linked: Gc.Funs.in(Bl.Label.funs(left, ks, ns, u), fs), depths: S.Depths.at(S.ones(Bl.Label.funs(left, ks, ns, u)), u, ds), le: T(Nat.is_le(Len(ks), Len(left)))) -> Need(ks, u, fs, ds):
  match ks left linked depths le:
    case Nil{} _ _ _ _:
      Unit{}
    case Con{+k, +rest} Nil{} _ _ le:
      K.ff(Need(Con{k, rest}, u, fs, ds), le)
    case Con{+k, +rest} Con{_, +more} Tuple{h, _} Tuple{e, _} _:
      (is_in(u, 1n, Bl.Label.tests(Bl.Label.most(), Con{k, rest}, ns, 1n+u), fs, h), e)

def labels.ok(left: Names(), ks: Names(), +ns: Nm.Names, +u: Nat, +fs: Funs(), +ds: List<&2, Nat>, linked: Gc.Funs.in(Bl.Label.funs(left, ks, ns, u), fs), depths: S.Depths.at(S.ones(Bl.Label.funs(left, ks, ns, u)), u, ds), le: T(Nat.is_le(Len(ks), Len(left)))) ->
  T(Nt.Fun.all_valid(Bl.Label.funs(left, ks, ns, u), fs, ds)):
  match left ks linked depths le:
    case Nil{} _ _ _ _:
      {==}
    case Con{_, _} Nil{} _ _ _:
      {==}
    case Con{_, +more} Con{+k, +rest} Tuple{_, +hs} Tuple{e, +es} le:
      +all = {Con{k, rest} : Names()}
      +dk = Bl.Names.drop(Bl.Label.most(), all)
      +small = {K.le.trans(Len(dk), Len(rest), Len(more), drop.len(31n, rest), le) : T(Nat.is_le(Len(dk), Len(more)))}
      con(u, 1n, Bl.Label.tests(Bl.Label.most(), all, ns, 1n+u), Bl.Label.funs(more, dk, ns, 1n+u), fs, ds, 1n, e, {==},
        tests.ok(32n, all, ns, 1n+u, fs, ds, need.of(dk, more, ns, 1n+u, fs, ds, hs, es, small)), labels.ok(more, dk, ns, 1n+u, fs, ds, hs, es, small))

def label.has(ks: Names(), +ns: Nm.Names, +u: Nat, +fs: Funs(), +ds: List<&2, Nat>, some: T(Nat.is_le(1n, Len(ks))), linked: Gc.Funs.in(Bl.Label.all(ks, ns, u), fs), depths: S.Depths.at(S.ones(Bl.Label.all(ks, ns, u)), u, ds)) -> Has(u, 1n, 1n, fs, ds):
  match ks some linked depths:
    case Nil{} some _ _:
      K.ff(Has(u, 1n, 1n, fs, ds), some)
    case Con{+k, +rest} _ linked depths:
      need.of(Con{k, rest}, Con{k, rest}, ns, u, fs, ds, linked, depths, K.le.refl(Len(Con{k, rest})))

def all.labels(ks: Names(), +ns: Nm.Names, +u: Nat, +fs: Funs(), +ds: List<&2, Nat>, some: T(Nat.is_le(1n, Len(ks))), linked: Gc.Funs.in(Bl.Label.all(ks, ns, u), fs), depths: S.Depths.at(S.ones(Bl.Label.all(ks, ns, u)), u, ds)) -> T(Nt.Fun.all_valid(Bl.Label.all(ks, ns, u), fs, ds)):
  match ks some linked depths:
    case Nil{} some _ _:
      K.ff(T(Nt.Fun.all_valid(Bl.Label.all(Nil{}, ns, u), fs, ds)), some)
    case Con{+k, +rest} _ linked depths:
      labels.ok(Con{k, rest}, Con{k, rest}, ns, u, fs, ds, linked, depths, K.le.refl(Len(Con{k, rest})))

# All of them
# -----------

def all.ok(+b: Nat, +ns: Nm.Names, +ks: Names(), +o: Nt.Ins, +fs: Funs(), +ds: List<&2, Nat>, +some: T(Nat.is_le(1n, Len(ks))), linked: Gc.Funs.in(Con{Nt.Fun{Nt.Fn.rt{b}, 5n, Fun.ins(Bl.Fun.next(b))}, Con{Nt.Fun{Nt.Fn.rt{1n+b}, 7n, Fun.ins(Bl.Fun.push(b))}, Con{Nt.Fun{Nt.Fn.rt{2n+b}, 7n, Fun.ins(Bl.Fun.last(b))}, Con{Nt.Fun{Nt.Fn.rt{3n+b}, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns))}, Con{Nt.Fun{Nt.Fn.rt{4n+b}, 4n, Fun.ins(Bl.Fun.read(b, o))}, Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}}}}}}, fs),
  depths: S.Depths.at(Con{2n, Con{2n, Con{2n, Con{1n, Con{2n, Con{2n, Con{2n, S.ones(Bl.Label.all(ks, ns, 7n+b))}}}}}}}, b, ds), +offer: T(Nt.Ins.is_valid(o, 7n, fs, ds, Nt.Fn.depth(Nt.Fn.rt{4n+b}, ds)))) -> T(Nt.Fun.all_valid(Con{Nt.Fun{Nt.Fn.rt{b}, 5n, Fun.ins(Bl.Fun.next(b))}, Con{Nt.Fun{Nt.Fn.rt{1n+b}, 7n, Fun.ins(Bl.Fun.push(b))}, Con{Nt.Fun{Nt.Fn.rt{2n+b}, 7n, Fun.ins(Bl.Fun.last(b))}, Con{Nt.Fun{Nt.Fn.rt{3n+b}, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns))}, Con{Nt.Fun{Nt.Fn.rt{4n+b}, 4n, Fun.ins(Bl.Fun.read(b, o))}, Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}}}}}}, fs, ds)):
  match linked depths:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, +ls}}}}}}} Tuple{+e0, Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+e4, Tuple{+e5, Tuple{+e6, +es}}}}}}}:
      +nx = {(is_in(b, 5n, Fun.ins(Bl.Fun.next(b)), fs, h0), e0) : Has(b, 5n, 2n, fs, ds)}
      +pu = {(is_in(1n+b, 7n, Fun.ins(Bl.Fun.push(b)), fs, h1), e1) : Has(1n+b, 7n, 2n, fs, ds)}
      +la = {(is_in(2n+b, 7n, Fun.ins(Bl.Fun.last(b)), fs, h2), e2) : Has(2n+b, 7n, 2n, fs, ds)}
      +na = {(is_in(3n+b, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns)), fs, h3), e3) : Has(3n+b, 1n, 1n, fs, ds)}
      +re = {(is_in(4n+b, 4n, Fun.ins(Bl.Fun.read(b, o)), fs, h4), e4) : Has(4n+b, 4n, 2n, fs, ds)}
      +ct = {(is_in(5n+b, 8n, Fun.ins(Bl.Fun.ctor(b)), fs, h5), e5) : Has(5n+b, 8n, 2n, fs, ds)}
      +bi = {(is_in(6n+b, 6n, Fun.ins(Bl.Fun.bits(b)), fs, h6), e6) : Has(6n+b, 6n, 2n, fs, ds)}
      +lb = {label.has(ks, ns, 7n+b, fs, ds, some, ls, es) : Has(7n+b, 1n, 1n, fs, ds)}
      +of = {valid.ok(o, 7n, fs, ds, 2n, (%e4 : T(Nt.Ins.is_valid(o, 7n, fs, ds, _)); offer)) : Ok(o, 7n, fs, ds, 2n)}
      con(b, 5n, Fun.ins(Bl.Fun.next(b)), Con{Nt.Fun{Nt.Fn.rt{1n+b}, 7n, Fun.ins(Bl.Fun.push(b))}, Con{Nt.Fun{Nt.Fn.rt{2n+b}, 7n, Fun.ins(Bl.Fun.last(b))}, Con{Nt.Fun{Nt.Fn.rt{3n+b}, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns))}, Con{Nt.Fun{Nt.Fn.rt{4n+b}, 4n, Fun.ins(Bl.Fun.read(b, o))}, Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}}}}}, fs, ds, 2n, e0, {==}, next.ok(b, fs, ds, nx, pu, la, lb),
      con(1n+b, 7n, Fun.ins(Bl.Fun.push(b)), Con{Nt.Fun{Nt.Fn.rt{2n+b}, 7n, Fun.ins(Bl.Fun.last(b))}, Con{Nt.Fun{Nt.Fn.rt{3n+b}, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns))}, Con{Nt.Fun{Nt.Fn.rt{4n+b}, 4n, Fun.ins(Bl.Fun.read(b, o))}, Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}}}}, fs, ds, 2n, e1, {==}, push.ok(b, fs, ds, nx, pu),
      con(2n+b, 7n, Fun.ins(Bl.Fun.last(b)), Con{Nt.Fun{Nt.Fn.rt{3n+b}, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns))}, Con{Nt.Fun{Nt.Fn.rt{4n+b}, 4n, Fun.ins(Bl.Fun.read(b, o))}, Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}}}, fs, ds, 2n, e2, {==}, last.ok(b, fs, ds, nx, lb),
      con(3n+b, 1n, Bl.Name.tests(24n, 1, Bl.Names.numbered(ks, ns)), Con{Nt.Fun{Nt.Fn.rt{4n+b}, 4n, Fun.ins(Bl.Fun.read(b, o))}, Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}}, fs, ds, 1n, e3, {==}, names.ok(24n, 1, Bl.Names.numbered(ks, ns), fs, ds, 1n),
      con(4n+b, 4n, Fun.ins(Bl.Fun.read(b, o)), Con{Nt.Fun{Nt.Fn.rt{5n+b}, 8n, Fun.ins(Bl.Fun.ctor(b))}, Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}}, fs, ds, 2n, e4, {==}, read.ok(b, o, fs, ds, na, re, ct, bi, of),
      con(5n+b, 8n, Fun.ins(Bl.Fun.ctor(b)), Con{Nt.Fun{Nt.Fn.rt{6n+b}, 6n, Fun.ins(Bl.Fun.bits(b))}, Bl.Label.all(ks, ns, 7n+b)}, fs, ds, 2n, e5, {==}, ctor.ok(b, fs, ds, re, ct),
      con(6n+b, 6n, Fun.ins(Bl.Fun.bits(b)), Bl.Label.all(ks, ns, 7n+b), fs, ds, 2n, e6, {==}, bits.ok(b, fs, ds, re),
      all.labels(ks, ns, 7n+b, fs, ds, some, ls, es))))))))

def by.names(+b: Nat, ns: Nm.Names, +o: Nt.Ins, +some: Gc.Le(1n, Ns.Names.count(ns)), +fs: Funs(), +ds: List<&2, Nat>, +linked: Gc.Funs.in(Bl.Block.funs(b, ns, o), fs), +depths: S.Depths.at(S.Block.depths(ns, b), b, ds),
  +offer: T(Nt.Ins.is_valid(o, 7n, fs, ds, Nt.Fn.depth(Nt.Fn.rt{Bl.Code.read(b)}, ds)))) -> T(Nt.Fun.all_valid(Bl.Block.funs(b, ns, o), fs, ds)):
  match ns some linked depths:
    case Nm.Names{+lbs, +gs, +ks, +us} some linked depths:
      all.ok(b, Nm.Names{lbs, gs, ks, us}, ks, o, fs, ds, some, linked, depths, offer)

def S.block.valid(b, ns, o, some, fs, ds, linked, depths, offer):
  by.names(b, ns, o, some, fs, ds, linked, depths, offer)
