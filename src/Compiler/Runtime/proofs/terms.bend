# names for the terms that the proofs of this area write again and again

import Base
import ../../Native/impl.bend as Im
import ../impl.bend as Im2

def mul.words(y: Im2.Layout) -> Nat:
  Nat.mul(Im2.Layout.grow(y), Im.Page.words())

def mul.of2(pages: Nat) -> Nat:
  Nat.mul(pages, Im.Page.words())

def goto.named(+fs: List<&2, Im.Fun>, x: Im.Wd, +ws: List<&2, Im.Wd>, q: Nat, s: Im.State) -> Im.Res:
  Im.Res.goto(Im.Fun.named(fs, Im.Wd.fn(x)), List.length(&2, Im.Wd, ws), b => Im.Ins.run(q, b, ws, s, fs))

def run.lt(z: Nat, a: Nat) -> Maybe<&2, Bool>:
  Im.Test.run(Im.Test.lt{}, Im.Wd.num{z}, Im.Wd.num{a})

def run.span2(a: Nat) -> Maybe<&2, Im.Wd>:
  Im.Op.run(Im.Op.span{}, Im.Wd.adr{a}, Im.Wd.adr{0n})

def of.set(+s: Im.State, a: Im.Exp, ls: List<&2, Im.Wd>, w: Im.Wd) -> Maybe<&2, Im.State>:
  Im.State.flat.of(Im.Flat.set(Im.State.flat(s), Im.State.exp(s, a, ls), w), s)

def sub.spare(+y: Im2.Layout) -> Nat:
  Nat.sub(Im2.Layout.nursery(y), Im2.Layout.spare(y))

def is_eq.of2(+n: Nat) -> Bool:
  Cmp.is_eq(Nat.cmp(U32.to_nat(U32.from_nat(n)), n))

def run.add(i: Nat) -> Maybe<&2, Im.Wd>:
  Im.Op.run(Im.Op.add{}, Im.Wd.num{i}, Im.Wd.num{1n})

def run.span(i: Nat, j: Nat) -> Maybe<&2, Im.Wd>:
  Im.Op.run(Im.Op.span{}, Im.Wd.adr{i}, Im.Wd.adr{j})

def run.adr(a: Nat, n: Nat) -> Maybe<&2, Im.Wd>:
  Im.Op.run(Im.Op.plus{}, Im.Wd.adr{a}, Im.Wd.num{n})

def ptr.ctor(k: List<&2, Word(8n)>, r: Nat, a: Nat, o: Bool) -> Im.Wd:
  Im.Wd.ptr{Im.Cell.ctor{k, r}, True{}, a, o}

def run.none(v: Im.Wd) -> Maybe<&2, Bool>:
  Im.Exp.test.run(Im.Test.none{}, Some{v}, Some{Im.Wd.none{}})

def run.plus(b: Nat) -> Maybe<&2, Im.Wd>:
  Im.Op.run(Im.Op.plus{}, Im.Wd.adr{0n}, Im.Wd.num{b})

def default.raw(m: List<&2, Im.Wd>) ->  Im.Wd:
  Maybe.default(&2, Im.Wd, Im.Wds.get(m, 1n), Im.Wd.raw{[]})

def run.snoc(p: Nat, d: Im.Ins, ws: List<&2, Im.Wd>, w3: Im.Wd, s: Im.State, fs: List<&2, Im.Fun>) -> Im.Res:
  Im.Ins.run(1n+p, d, Im.Wds.snoc(ws, w3), s, fs)

def code.find(fs: List<&2, Im.Fun>, u: Nat, us: List<&2, Im.Wd>) -> Maybe<&2, Im.Ins>:
  Im.Fun.code(Im.Fun.find(fs, Im.Fn.rt{u}), List.length(&2, Im.Wd, us))

def code.need(+fs: List<&2, Im.Fun>, u: Nat, +ws: List<&2, Im.Wd>, +q: Nat, s: Im.State, d: Im.Ins, ls: List<&2, Im.Wd>) -> Im.Res:
  Im.Res.code(code.find(fs, u, ws), b => Im.Res.need(Im.Ins.run(q, b, ws, s, fs), w => s2 => run.snoc(q, d, ls, w, s2, fs)))

