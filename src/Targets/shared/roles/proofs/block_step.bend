# roles: one word more in a row
# =============================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../codec.bend as Cd
import ../block.bend as Bl
import ./block_spec.bend as S
import ./block_row.bend as R
import ./block_put.bend as Pu

def Mem() -> Data:
  List<&2, Nt.Wd>

# The memory
# ----------

def Snoc(cs: B.Cells(), c: B.Cell) -> B.Cells():
  List.append(&2, B.Cell, cs, [c])

def Raw(+lo: Word(32n), +hi: Word(32n)) -> Nt.Wd:
  Nt.Wd.raw{Pu.Eight(lo, hi)}

def Rest(ws: Mem()) -> Mem():
  match ws:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def tail(-w: Nt.Wd, -v: Nt.Wd, -ws: Mem(), -vs: Mem(), h: {Con{w, ws} == Con{v, vs} : Mem()}) -> {ws == vs : Mem()}:
  Equal.cong(Mem(), Mem(), xs => Rest(xs), Con{w, ws}, Con{v, vs}, h)

# FACT: the word after a row makes it one word longer
def row.put(cs: B.Cells(), +m: Mem(), +a: Nat, +lo: Word(32n), +hi: Word(32n), +h: By.words(R.Row(cs), m, a)) ->
  By.words(R.Row(Snoc(cs, B.Cell{U32{lo}, U32{hi}})), Nt.Wds.set(m, Nat.add(R.len(cs), a), Raw(lo, hi)), a):
  match cs:
    case Nil{}:
      M.words.eq(Nt.Mem.get(Nt.Wds.set(m, a, Raw(lo, hi)), a), Raw(lo, hi), Nil{}, Nil{}, M.get.same(m, a, Raw(lo, hi)), {==})
    case Con{B.Cell{+l, +i}, +rest}:
      +w = Raw(lo, hi)
      +n = Nt.Byte.words(By.len(R.Row(rest)))
      +v = {Nt.Wd.raw{[R.Part(l, 0n), R.Part(l, 1n), R.Part(l, 2n), R.Part(l, 3n), R.Part(i, 0n), R.Part(i, 1n), R.Part(i, 2n), R.Part(i, 3n)]} : Nt.Wd}
      +e1 = {By.first(Nt.Bytes.words(R.Row(rest)), Hp.Mem.words(n, m, 1n+a), Nt.Mem.get(m, a), v, h) : {Nt.Mem.get(m, a) == v : Nt.Wd}}
      +e2 = {tail(Nt.Mem.get(m, a), v, Hp.Mem.words(n, m, 1n+a), Nt.Bytes.words(R.Row(rest)), h) : By.words(R.Row(rest), m, 1n+a)}
      +p = Nat.add(1n+R.len(rest), a)
      +cs1 = Snoc(rest, B.Cell{U32{lo}, U32{hi}})
      M.words.eq(Nt.Mem.get(Nt.Wds.set(m, p, w), a), v, Hp.Mem.words(Nt.Byte.words(By.len(R.Row(cs1))), Nt.Wds.set(m, p, w), 1n+a), Nt.Bytes.words(R.Row(cs1)),
        Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, p, w), a), Nt.Mem.get(m, a), v,
          Equal.cong(Mem(), Nt.Wd, ws => Nt.Mem.get(ws, 0n), Hp.Mem.words(1n, Nt.Wds.set(m, p, w), a), Hp.Mem.words(1n, m, a), M.words.low(1n, m, p, w, a, L.le.up(R.len(rest), a))), e1),
        (%K.add.succ(R.len(rest), a) : By.words(R.Row(cs1), Nt.Wds.set(m, _, w), 1n+a); row.put(rest, m, 1n+a, lo, hi, e2)))

def len.snoc(cs: B.Cells(), +c: B.Cell) -> {R.len(Snoc(cs, c)) == 1n+R.len(cs) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, R.len(Snoc(rest, c)), 1n+R.len(rest), len.snoc(rest, c))

# Expressions
# -----------

# a local is the same word in each memory
def loc(ms: List<&2, Mem()>, +i: Nat, +ls: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd, +e: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> Pu.Each(Rt.L(i), ls, ms, r, g, w):
  match ms:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (e, loc(rest, i, ls, r, g, w, e))

def num(ms: List<&2, Mem()>, +ls: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +w: Word(32n)) -> Pu.Each(Cd.Exp.u32(U32{w}), ls, ms, r, g, Nt.Wd.u32{w}):
  match ms:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      ({==}, num(rest, ls, r, g, w))

def skip(ms: List<&2, Mem()>, +x: Nt.Exp, +i: Nat, +ls: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +n: Nat, h: Pu.Each(x, ls, ms, r, g, Nt.Wd.num{n}), +fit: {Nt.Nat.fits(Nat.add(i, n)) == True{} : Bool}) -> Pu.Each(Cd.Exp.skip(x, i), ls, ms, r, g, Nt.Wd.num{Nat.add(i, n)}):
  match ms h:
    case Nil{} _:
      Unit{}
    case Con{+m, +rest} Tuple{e, k}:
      (Pu.skip(x, i, ls, m, r, g, n, e, fit), skip(rest, x, i, ls, r, g, n, k, fit))

# One word
# --------

# the memories that the 8 puts of a word at p see
def Mems(+m: Mem(), +p: Nat, +lo: Word(32n), +hi: Word(32n)) -> List<&2, Mem()>:
  List.append(&2, Mem(), Pu.Low.mems(m, p, lo), Pu.High.mems(m, p, lo, hi))

def each.low(+e: Nt.Exp, +ls: List<&2, Nt.Wd>, +m: Mem(), +p: Nat, +lo: Word(32n), +hi: Word(32n), +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd, h: Pu.Each(e, ls, Mems(m, p, lo, hi), r, g, w)) -> Pu.Each(e, ls, Pu.Low.mems(m, p, lo), r, g, w):
  (a, (b, (c, (d, _)))) = h
  (a, (b, (c, (d, Unit{}))))

def each.high(+e: Nt.Exp, +ls: List<&2, Nt.Wd>, +m: Mem(), +p: Nat, +lo: Word(32n), +hi: Word(32n), +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd, h: Pu.Each(e, ls, Mems(m, p, lo, hi), r, g, w)) -> Pu.Each(e, ls, Pu.High.mems(m, p, lo, hi), r, g, w):
  (_, (_, (_, (_, k)))) = h
  k

# FACT: Word.put puts the word lo, hi as the word k from a on, and the code c goes on
def word(+x: Nt.Exp, +le: Nt.Exp, +he: Nt.Exp, +c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +res: Nt.Res, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end),
  +m: Mem(), +a: Nat, +k: Nat, +lo: Word(32n), +hi: Word(32n), +two: Gc.Le(2n, a), +lt: Gc.Le(1n+Nat.add(k, a), end), +ea: {Nt.Wds.get(ls, 0n) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
  +ex: Pu.Each(x, ls, Mems(m, Nat.add(k, a), lo, hi), r, g, Nt.Wd.num{Pu.At(k, 0n)}), +el: Pu.Each(le, ls, Pu.Low.mems(m, Nat.add(k, a), lo), r, g, Nt.Wd.u32{lo}), +eh: Pu.Each(he, ls, Pu.High.mems(m, Nat.add(k, a), lo, hi), r, g, Nt.Wd.u32{hi}),
  h: Do.Does(c, q, ls, Hp.State.of(Nt.Wds.set(m, Nat.add(k, a), Raw(lo, hi)), r, g), fs, res)) -> Do.Does(Cd.Word.put(Rt.L(0n), x, le, he, c), q, ls, Hp.State.of(m, r, g), fs, res):
  +p = Nat.add(k, a)
  Pu.half.low(Rt.L(0n), x, le, Cd.Half.put(Rt.L(0n), Cd.Exp.skip(x, 4n), he, c), q, ls, fs, res, r, g, end, ge, cap, m, a, k, lo, two, lt, loc(Pu.Low.mems(m, p, lo), 0n, ls, r, g, Nt.Wd.adr{a}, ea), each.low(x, ls, m, p, lo, hi, r, g, Nt.Wd.num{Pu.At(k, 0n)}, ex), el,
    Pu.half.high(Rt.L(0n), Cd.Exp.skip(x, 4n), he, c, q, ls, fs, res, r, g, end, ge, cap, m, a, k, lo, hi, two, lt, loc(Pu.High.mems(m, p, lo, hi), 0n, ls, r, g, Nt.Wd.adr{a}, ea),
      skip(Pu.High.mems(m, p, lo, hi), x, 4n, ls, r, g, Pu.At(k, 0n), each.high(x, ls, m, p, lo, hi, r, g, Nt.Wd.num{Pu.At(k, 0n)}, ex), Pu.fits(k, 3n, a, end, cap, two, lt, {==})), eh, h))

# the words that Fun.next goes on with
def Args(+a: Nat, +k: Nat, +s: Nat, +z: Nat, +n: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{a}, Nt.Wd.num{Pu.At(k, 0n)}, Nt.Wd.adr{s}, Nt.Wd.adr{z}, Nt.Wd.num{n}]

def exps(-e0: Maybe<&2, Nt.Wd>, -e1: Maybe<&2, Nt.Wd>, -e2: Maybe<&2, Nt.Wd>, -e3: Maybe<&2, Nt.Wd>, -e4: Maybe<&2, Nt.Wd>, -w0: Nt.Wd, -w1: Nt.Wd, -w2: Nt.Wd, -w3: Nt.Wd, -w4: Nt.Wd,
  h0: {e0 == Some{w0} : Maybe<&2, Nt.Wd>}, h1: {e1 == Some{w1} : Maybe<&2, Nt.Wd>}, h2: {e2 == Some{w2} : Maybe<&2, Nt.Wd>}, h3: {e3 == Some{w3} : Maybe<&2, Nt.Wd>}, h4: {e4 == Some{w4} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.cons(e0, Nt.Wds.cons(e1, Nt.Wds.cons(e2, Nt.Wds.cons(e3, Nt.Wds.cons(e4, Some{Nil{}}))))) == Some{[w0, w1, w2, w3, w4]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, e0, Some{w0}, h0) : {Nt.Wds.cons(_, Nt.Wds.cons(e1, Nt.Wds.cons(e2, Nt.Wds.cons(e3, Nt.Wds.cons(e4, Some{Nil{}}))))) == Some{[w0, w1, w2, w3, w4]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, e1, Some{w1}, h1) : {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(_, Nt.Wds.cons(e2, Nt.Wds.cons(e3, Nt.Wds.cons(e4, Some{Nil{}}))))) == Some{[w0, w1, w2, w3, w4]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, e2, Some{w2}, h2) : {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(Some{w1}, Nt.Wds.cons(_, Nt.Wds.cons(e3, Nt.Wds.cons(e4, Some{Nil{}}))))) == Some{[w0, w1, w2, w3, w4]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, e3, Some{w3}, h3) : {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(Some{w1}, Nt.Wds.cons(Some{w2}, Nt.Wds.cons(_, Nt.Wds.cons(e4, Some{Nil{}}))))) == Some{[w0, w1, w2, w3, w4]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, e4, Some{w4}, h4) : {Nt.Wds.cons(Some{w0}, Nt.Wds.cons(Some{w1}, Nt.Wds.cons(Some{w2}, Nt.Wds.cons(Some{w3}, Nt.Wds.cons(_, Some{Nil{}}))))) == Some{[w0, w1, w2, w3, w4]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

# FACT: Leaf.at puts a word, and the writer goes on with the next entry
def leaf(+b: Nat, +x: Nt.Exp, +le: Nt.Exp, +he: Nt.Exp, +q: Nat, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +res: Nt.Res, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +ge: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end),
  +m: Mem(), +a: Nat, +k: Nat, +t: Nat, +z: Nat, +n: Nat, +lo: Word(32n), +hi: Word(32n), +two: Gc.Le(2n, a), +lt: Gc.Le(1n+Nat.add(k, a), end), +ea: {Nt.Wds.get(ls, 0n) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
  +e3: {Nt.Wds.get(ls, 3n) == Some{Nt.Wd.adr{z}} : Maybe<&2, Nt.Wd>}, +e4: {Nt.Wds.get(ls, 4n) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, +e5: {Nt.Wds.get(ls, 5n) == Some{Nt.Wd.adr{t}} : Maybe<&2, Nt.Wd>},
  +ex: Pu.Each(x, ls, Con{Nt.Wds.set(m, Nat.add(k, a), Raw(lo, hi)), Mems(m, Nat.add(k, a), lo, hi)}, r, g, Nt.Wd.num{Pu.At(k, 0n)}),
  +el: Pu.Each(le, ls, Pu.Low.mems(m, Nat.add(k, a), lo), r, g, Nt.Wd.u32{lo}), +eh: Pu.Each(he, ls, Pu.High.mems(m, Nat.add(k, a), lo, hi), r, g, Nt.Wd.u32{hi}),
  h: {Gc.Fn.run(q, Nt.Fn.rt{Bl.Code.next(b)}, Args(a, 1n+k, t, z, n), Hp.State.of(Nt.Wds.set(m, Nat.add(k, a), Raw(lo, hi)), r, g), fs) == res : Nt.Res}) -> Do.Does(Bl.Leaf.at(b, x, le, he), q, ls, Hp.State.of(m, r, g), fs, res):
  (+x1, +xs) = ex
  +m1 = Nt.Wds.set(m, Nat.add(k, a), Raw(lo, hi))
  +s1 = Hp.State.of(m1, r, g)
  word(x, le, he, Rt.Go(Bl.Code.next(b), [Rt.L(0n), Cd.Exp.skip(x, 8n), Rt.L(5n), Rt.L(3n), Rt.L(4n)]), q, ls, fs, res, r, g, end, ge, cap, m, a, k, lo, hi, two, lt, ea, xs, el, eh,
    (Args(a, 1n+k, t, z, n), (exps(Nt.State.exp(s1, Rt.L(0n), ls), Nt.State.exp(s1, Cd.Exp.skip(x, 8n), ls), Nt.State.exp(s1, Rt.L(5n), ls), Nt.State.exp(s1, Rt.L(3n), ls), Nt.State.exp(s1, Rt.L(4n), ls),
      Nt.Wd.adr{a}, Nt.Wd.num{Pu.At(1n+k, 0n)}, Nt.Wd.adr{t}, Nt.Wd.adr{z}, Nt.Wd.num{n}, ea, Pu.skip(x, 8n, ls, m1, r, g, Pu.At(k, 0n), x1, Pu.fits(k, 7n, a, end, cap, two, lt, {==})), e5, e3, e4), h)))
