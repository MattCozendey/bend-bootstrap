# How a main ends a turn: the runtime's functions, and the words that stay
# =======================================================================
#
# Rt.done and Rt.output read a value with Rt.strict, Rt.byte and Rt.ensure. A main has these as the program has them. Its low words and slots
# are the words Lw{a, k}, between the words of Rt.strict and the cells.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/done_later.bend as Dl
import ./closed.bend as Cl

# The functions
# -------------

# the helpers of any/fine.bend, then ensure, byte, bits, bit and strict
def Hs() -> Cl.Us():
  [1n, 2n, 3n, 18n, 19n, 20n, 40n, 41n, 69n, 70n, 71n, 72n, 73n, 74n, 75n, 76n, 77n, 78n, 79n, 80n, 81n, 82n, 83n, 84n, 85n, 86n, 87n, 88n, 89n, 90n, 91n, 96n, 99n, 100n, 102n, 104n, 105n, 106n, 107n, 108n, 109n, 110n, 8n, 28n, 29n, 30n, 31n]

# gs has them as the program x has them
def Same.funs(+gs: Cl.Funs(), +x: Ss.Fix) -> Data:
  Cl.Agree(Hs(), Hs(), Ss.Fix.fs(x), gs)

def helper(+gs: Cl.Funs(), +x: Ss.Fix, +ag: Same.funs(gs, x), +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +i: Cl.T(Cl.has(Hs(), u))) -> {Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, gs) == Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x)) : Nt.Res}:
  Equal.sym(Nt.Res, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x)), Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, gs), Cl.helper(n, u, Hs(), Ss.Fix.fs(x), gs, ag, ws, s, i))

def Runs(+gs: Cl.Funs(), +n: Nat, +e: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> Nt.Res:
  Nt.Ins.run(n, e, ls, Ss.Here.state(c), gs)

# The words that stay
# -------------------

type Lw is Data:
  Lw{a: Nat, k: Nat}

def Lw.at(l: Lw) -> Nat:
  match l:
    case Lw{a, _}:
      a

def Lw.count(l: Lw) -> Nat:
  match l:
    case Lw{_, k}:
      k

def Here.words(h: Ss.Here, l: Lw) -> List<&2, Nt.Wd>:
  match h l:
    case Ss.Here{m, _, _, _, _} Lw{a, k}:
      Hp.Mem.words(k, m, a)

# they are in k as in h
def Stay(+h: Ss.Here, +k: Ss.Here, +l: Lw) -> Data:
  {Here.words(k, l) == Here.words(h, l) : List<&2, Nt.Wd>}

def stay.trans(+h: Ss.Here, +i: Ss.Here, +k: Ss.Here, +l: Lw, a: Stay(h, i, l), b: Stay(i, k, l)) -> Stay(h, k, l):
  Equal.trans(List<&2, Nt.Wd>, Here.words(k, l), Here.words(i, l), Here.words(h, l), b, a)

# they are past the words of Rt.strict and below the cells' end
def Below(h: Ss.Here, l: Lw) -> Data:
  match h l:
    case Ss.Here{_, +r, _, _, _} Lw{+a, +k}:
      Gc.And(Gc.Le(24n, a), Gc.Le(Nat.add(k, a), Gc.Regs.hp(r)))

def below.apart(h: Ss.Here, l: Lw, b: Below(h, l)) -> Ds.Here.apart(h, Lw.at(l), Lw.count(l)):
  match h l:
    case Ss.Here{_, _, _, _, _} Lw{_, _}:
      Inr{b}

def ended.hp(r: Gc.Regs, -e: Nat) -> {Gc.Regs.hp(Hp.Regs.ended(r, e)) == Gc.Regs.hp(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def below.later(h: Ss.Here, +k: Ss.Here, l: Lw, later: Dl.Later(h, k), b: Below(h, l)) -> Below(k, l):
  match h l later:
    case Ss.Here{+m, +r, _, +new, +old} Lw{+a, +c} Tuple{+n, Tuple{+e, Tuple{+i, Tuple{ek, _}}}}:
      %Equal.sym(Ss.Here, k, Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, ek) : Below(_, Lw{a, c})
      %Equal.sym(Nat, Gc.Regs.hp(Hp.Regs.ended(r, e)), Gc.Regs.hp(r), ended.hp(r, e)) : Gc.And(Gc.Le(24n, a), Gc.Le(Nat.add(c, a), _))
      b

# they are below the address a, where the bytes go
def Under(l: Lw, +a: Nat) -> Data:
  match l:
    case Lw{b, k}:
      Gc.Le(Nat.add(k, b), a)

def below.under(h: Ss.Here, l: Lw, +a: Nat, past: Ds.Here.past(h, a), b: Below(h, l)) -> Under(l, a):
  match h l b:
    case Ss.Here{_, +r, _, _, _} Lw{+b1, +k} Tuple{_, le}:
      K.le.trans(Nat.add(k, b1), Gc.Regs.hp(r), a, le, K.le.trans(Gc.Regs.hp(r), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), a, L.le.up(Fl.Split.room(), Gc.Regs.hp(r)), past))

# The words of a run
# ------------------

def Res.mem(r: Nt.Res) -> List<&2, Nt.Wd>:
  match r:
    case Nt.Res.ret{_, Nt.State{m, _, _, _, _}}:
      m
    case _:
      Nil{}

def with.mem(h: Ss.Here, -m: List<&2, Nt.Wd>, -w: Nt.Wd) -> {Res.mem(Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m))}) == m : List<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def with.words(h: Ss.Here, l: Lw, +m: List<&2, Nt.Wd>, k: Ds.Here.keeps(h, m, Lw.at(l), Lw.count(l))) -> Stay(h, Ds.Here.with(h, m), l):
  match h l k:
    case Ss.Here{_, _, _, _, _} Lw{_, _} Tuple{_, Tuple{e, _}}:
      e

# a run that ends in one heap ends in no other
def with.one(+h: Ss.Here, +l: Lw, +r: Nt.Res, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +e: {r == Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m))} : Nt.Res}, +f: {r == Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, n))} : Nt.Res}, k: Ds.Here.keeps(h, n, Lw.at(l), Lw.count(l))) -> Stay(h, Ds.Here.with(h, m), l):
  +a = {Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, m))} : Nt.Res}
  +b = {Nt.Res.ret{w, Ss.Here.state(Ds.Here.with(h, n))} : Nt.Res}
  +same = Equal.trans(List<&2, Nt.Wd>, n, Res.mem(b), m, Equal.sym(List<&2, Nt.Wd>, Res.mem(b), n, with.mem(h, n, w)),
    Equal.trans(List<&2, Nt.Wd>, Res.mem(b), Res.mem(a), m, Equal.cong(Nt.Res, List<&2, Nt.Wd>, q => Res.mem(q), b, a, Equal.trans(Nt.Res, b, r, a, Equal.sym(Nt.Res, r, b, f), e)), with.mem(h, m, w)))
  %same : Stay(h, Ds.Here.with(h, _), l)
  with.words(h, l, n, k)

def with.stays(+h: Ss.Here, +l: Lw, +m: List<&2, Nt.Wd>, eh: {Ds.Here.with(h, m) == h : Ss.Here}) -> Stay(h, Ds.Here.with(h, m), l):
  %Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : Stay(h, _, l)
  {==}

# A later heap
# ------------

# the heap k is a later one than h (done_later.bend), and has the words l of h
def Later(+h: Ss.Here, +k: Ss.Here, +l: Lw) -> Data:
  Gc.And(Dl.Later(h, k), Stay(h, k, l))

def later.trans(+h: Ss.Here, +i: Ss.Here, +k: Ss.Here, +l: Lw, a: Later(h, i, l), b: Later(i, k, l)) -> Later(h, k, l):
  match a b:
    case Tuple{a1, a2} Tuple{b1, b2}:
      (Dl.later.trans(h, i, k, a1, b1), stay.trans(h, i, k, l, a2, b2))

def cells.refl(h: Ss.Here) -> Dl.Later(h, h):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      (m, (Gc.Regs.end(r), (g, (Equal.cong(Gc.Regs, Ss.Here, s => Ss.Here{m, s, g, new, old}, r, Hp.Regs.ended(r, Gc.Regs.end(r)), Dl.ended.self(r)), Ah.keeps.refl(m, new, old)))))

def later.refl(+h: Ss.Here, +l: Lw) -> Later(h, h, l):
  (cells.refl(h), {==})

def later.with(+h: Ss.Here, +m: List<&2, Nt.Wd>, -a: Nat, -k: Nat, +l: Lw, s: Gc.And(Ds.Here.keeps(h, m, a, k), Stay(h, Ds.Here.with(h, m), l))) -> Later(h, Ds.Here.with(h, m), l):
  (keeps, stay) = s
  (Dl.later.same(h, m, a, k, keeps), stay)

# a word at the address c, past the address a, is none of them
def set.words(l: Lw, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, +c: Nat, +v: Nt.Wd, un: Under(l, a), le: Gc.Le(a, c)) -> Stay(Ss.Here{m, r, g, new, old}, Ss.Here{Nt.Wds.set(m, c, v), r, g, new, old}, l):
  match l:
    case Lw{+b, +k}:
      M.words.low(k, m, c, v, b, K.le.trans(Nat.add(k, b), a, c, un, le))

# more memory changes no word
def ended.stays(l: Lw, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, -end: Nat, -i: Hp.Eng) -> Stay(Ss.Here{m, r, g, new, old}, Ss.Here{m, Hp.Regs.ended(r, end), i, new, old}, l):
  match l:
    case Lw{_, _}:
      {==}

# Any other heap with the same cells
# ----------------------------------

def Cells(h: Ss.Here, k: Ss.Here) -> Data:
  match h k:
    case Ss.Here{+m, _, _, +new, +old} Ss.Here{+n, _, _, +new2, +old2}:
      Ah.Keeps(m, new, old, n, new2, old2)

# what a word of h holds, it holds in k, and the words l are the same
def Kept(+h: Ss.Here, +k: Ss.Here, +l: Lw) -> Data:
  Gc.And(Cells(h, k), Stay(h, k, l))

def cells.trans(h: Ss.Here, i: Ss.Here, k: Ss.Here, a: Cells(h, i), b: Cells(i, k)) -> Cells(h, k):
  match h i k:
    case Ss.Here{+m, _, _, +new, +old} Ss.Here{+n, _, _, +new2, +old2} Ss.Here{+o, _, _, +new3, +old3}:
      Ah.keeps.trans(m, new, old, n, new2, old2, o, new3, old3, a, b)

def kept.trans(+h: Ss.Here, +i: Ss.Here, +k: Ss.Here, +l: Lw, a: Kept(h, i, l), b: Kept(i, k, l)) -> Kept(h, k, l):
  match a b:
    case Tuple{a1, a2} Tuple{b1, b2}:
      (cells.trans(h, i, k, a1, b1), stay.trans(h, i, k, l, a2, b2))

def cells.later(h: Ss.Here, +k: Ss.Here, later: Dl.Later(h, k)) -> Cells(h, k):
  match h later:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{+n, Tuple{+e, Tuple{+i, Tuple{ek, keep}}}}:
      %Equal.sym(Ss.Here, k, Ss.Here{n, Hp.Regs.ended(r, e), i, new, old}, ek) : Cells(Ss.Here{m, r, g, new, old}, _)
      keep

def kept.later(+h: Ss.Here, +k: Ss.Here, +l: Lw, later: Later(h, k, l)) -> Kept(h, k, l):
  (cells, stay) = later
  (cells.later(h, k, cells), stay)

# a word with a tree has it still
def cells.holds(h: Ss.Here, k: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, c: Cells(h, k), +holds: Ss.Here.holds(h, z, w)) -> Ss.Here.holds(k, z, w):
  match h k:
    case Ss.Here{+m, _, _, +new, +old} Ss.Here{+n, _, _, +new2, +old2}:
      Ah.keep(z, m, new, old, n, new2, old2, c, w, holds)
