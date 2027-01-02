# names for the terms that the proofs of this area write again and again

import Base
import ../../../Native/impl.bend as Im
import ../../../Select/impl.bend as Im2
import ../../../Code/impl.bend as Im3
import ../../../Flat/impl.bend as Im4
import ../../../Flow/impl.bend as Im5
import ../../../../Book/impl.bend as Im6
import ../../../../Program/impl.bend as Im7
import ../../Emit/impl.bend as Im8

def code.levels(k: List<&2, Word(8n)>, +ds: List<&2, Bool>) -> Im5.Code:
  Im4.Args.code(k, ds, Im4.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))

def load.loc2() -> Im.Exp:
  Im.Exp.load{Im.Exp.loc{0n}, 1n}

def imm.fun(g: Im.Fn) -> Im5.Atom:
  Im5.Atom.imm{Im5.Val.fun{g, Im5.Val.nil{}}}

def of.imm(v: Im5.Val) -> Im4.Env():
  Im4.Env.of([Im5.Atom.imm{v}, Im5.Atom.loc{0n}])

def jump.rt(+n: Nat, p: Nat, f: Im.Fn) -> Im.Ins:
  Im.Ins.jump{Im.Fn.rt{Im2.Rt.collect(n)}, Im2.Exp.locs(n, 0n, [Im.Exp.imm{Im.Wd.num{1n+p}}, Im.Exp.imm{Im.Wd.hdr{0n, f}}])}

def seen.loc(tr: Im2.Tree, l: Nat) -> Im.Exp:
  Im2.Exp.seen(tr, Im.Exp.loc{l})

def of.loc() -> Im4.Env():
  Im4.Env.of([Im5.Atom.loc{1n}, Im5.Atom.loc{0n}])

def of.flat(env: Im4.Env(), as: List<&2, Im3.Atom>) -> Im4.Caps:
  Im4.Caps.of(Im4.Atoms.flat(env, as), 1n, [Im5.Atom.loc{0n}])

def get.packed(+t: U32, n: Nat, k: List<&2, Word(8n)>, ps: List<&2, Im8.Instr>) -> List<&2, Im8.Instr>:
  Im8.Put.get(t, Im8.Is.packed(Im8.Put.get(t, Im8.Is.cell(n, k, Im8.Put.either(Im8.Put.both(ps))))))

def con.cut(a: Im3.Atom, b: Im3.Atom, p0: Im3.Atom, p1: Im3.Atom, p03: List<&2, Im3.Atom>, p13: Im3.Code) -> Im3.Code:
  Im3.Code.con{a, b, Im3.Code.con{p0, p1, Im3.Code.cut{p03, p13}}}

def con.con(a: Im3.Atom, b: Im3.Atom, p0: Im3.Atom, p1: Im3.Atom, p2: Im3.Code) -> Im3.Code:
  Im3.Code.con{a, b, Im3.Code.con{p0, p1, p2}}

def add.term(x: Im6.Term, T: Im6.Term) -> Nat:
  Nat.add(Im7.Form.size.term(x), Im7.Form.size.term(T))

def push.push(env: Im4.Env(), +n: Nat) -> Im4.Env():
  Im4.Env.push(Im4.Env.push(env, Im4.Sym.atom{Im5.Atom.loc{n}}), Im4.Sym.atom{Im5.Atom.loc{1n+n}})

def flat.of(f: Im3.Code, o: Im4.Place, e2: List<&2, Im5.Atom>, n2: Nat, bs: List<&2, Im5.Block>, u: Nat) -> Im4.Flat:
  Im4.Code.flat(f, o, Im4.Env.of(e2), n2, bs, u)

def load.loc() -> Im.Exp:
  Im.Exp.load{Im.Exp.loc{1n}, 1n}

def if.count(j: List<&2, Word(8n)>, r: Nat, tr: Im2.Tree, l: Nat, ch: Im.Ins) -> Im.Ins:
  Im.Ins.if{Im.Test.count{j, r}, Im2.Exp.seen(tr, Im.Exp.loc{l}), Im2.Exp.any(), ch, Im2.Ins.stuck()}

def if.none(+nw: Nat, k: Im.Exp) -> Im.Ins:
  Im.Ins.if{Im.Test.none{}, Im.Exp.loc{nw}, Im2.Exp.any(), Im2.Ins.stuck(), Im2.Ins.give(Im.Exp.loc{nw}, k)}

