# names for the terms that the proofs of this area write again and again

import Base
import ../../Names/impl.bend as Im
import ../../Naive/impl.bend as Im2
import ../../../Book/impl.bend as Im3
import ../../Code/impl.bend as Im4
import ../../Flow/impl.bend as Im5
import ../../Native/impl.bend as Im6
import ../impl.bend as Im7
import ../../Face/impl.bend as Im8

def jump.tree(j: List<&2, Word(8n)>, a: Im5.Atom) -> Im5.Code:
  Im5.Code.jump{Im6.Fn.tree(j), [a]}

def def.call(k: List<&2, Word(8n)>) -> Im6.Home:
  Im6.Home.def{Im6.Side.call{}, k}

def def.tree2(k: List<&2, Word(8n)>) -> Im6.Home:
  Im6.Home.def{Im6.Side.tree{}, k}

def call.loc(rest: List<&2, Bool>, +n: Nat, k: List<&2, Word(8n)>, d: Bool, bs: List<&2, Im4.Atom>) -> Im4.Code:
  Im2.Spine.call(rest, Im4.Atom.loc{1n+n}, 2n+n, k, Con{Im2.Atom.flag(d), Con{Im4.Atom.loc{n}, bs}})

def flat.of(f: Im4.Code, h: Im6.Home, ns: Im.Trie<Im8.Info>, env3: List<&2, Im5.Atom>, n3: Nat, bs: List<&2, Im5.Block>, u: Nat) -> Im7.Flat:
  Im7.Code.flat(f, Im7.Place{h, ns}, Im7.Env.of(env3), n3, bs, u)

def then.next(X: Im4.Code) -> Im4.Code:
  Im2.Code.then(Im2.Spine.next(), X)

def Ops.bad() -> Im2.Ops:
  Im2.Ops{Nil{}, Im4.Atom.bad{}, 3n}

def push.push(env: Im7.Env(), x: Im7.Sym, y: Im7.Sym) -> Im7.Env():
  Im7.Env.push(Im7.Env.push(env, x), y)

def min.loc() -> Im4.Code:
  Im4.Code.min{Im4.Atom.loc{0n}, Im4.Atom.loc{1n}}

def flat.Place(c: Im4.Code, h: Im6.Home, ns: Im.Trie<Im8.Info>, env: Im7.Env(), n: Nat, bs: List<&2, Im5.Block>, u: Nat) -> Im7.Flat:
  Im7.Code.flat(c, Im7.Place{h, ns}, env, n, bs, u)

def con.flag(dead: Bool, n: Nat, c2: Im4.Code) -> Im4.Code:
  Im4.Code.con{Im2.Atom.flag(dead), Im4.Atom.loc{n}, c2}

def rfl.loc(cb: Im4.Code) -> Im4.Code:
  Im4.Code.rfl{Im4.Atom.loc{1n}, Im4.Code.cut{[Im2.Atom.e()], cb}}

def cut.e(c2: Im4.Code) -> Im4.Code:
  Im4.Code.cut{[Im2.Atom.e(), Im4.Atom.nil{}, Im4.Atom.nil{}], c2}

def split.is_dead(q: Im3.Quan, d2: Im4.Code) -> Im4.Code:
  Im4.Code.split{Im4.Quan.is_dead(q), Im4.Atom.loc{3n}, Im4.Code.con{Im4.Atom.loc{6n}, Im4.Atom.loc{4n}, Im4.Code.con{Im2.Atom.flag(False{}), Im4.Atom.loc{7n}, d2}}}

def entry.rank(s: List<&2, Bool>, i: Nat) -> Im2.Ops:
  Im2.Ops.entry(Im2.Mask.rank(s, i), Im2.Atom.e(), 3n, Nil{})

def value.lab(k: List<&2, Word(8n)>) -> Im2.Out:
  Im2.Out.value(Nil{}, Im4.Code.ret{Im4.Atom.lab{k}})

def push.atom(env: Im7.Env(), a: Im5.Atom) -> Im7.Env():
  Im7.Env.push(env, Im7.Sym.atom{a})

def add.of2(r: Nat, o: Nat) -> Nat:
  Nat.add(27n, Nat.add(Nat.mul(4n, r), Nat.mul(2n, o)))

def Block.value(+k: List<&2, Word(8n)>, +i: Nat, d: Bool, es: List<&2, Bool>, all: List<&2, Bool>) -> Im5.Block:
  Im5.Block{Im6.Fn.value(k, i), Im5.Way.fun{d}, 1n+i, Im7.Val.code(Im7.Bools.is_nil(es), k, i, all)}

def value.rfl() -> Im2.Out:
  Im2.Out.value(Nil{}, Im4.Code.ret{Im4.Atom.rfl{}})

def out.of3(sg: Im.Trie<Im2.Sig>, f: Im3.Term, tn: List<&2, Bool>, tk: Bool) -> Im2.Out:
  Im2.Term.out(sg, f, tn, None{}, Some{tk}, Nil{})

def rebuild.from(+n: Nat) -> Im2.Ops:
  Im2.Ops.rebuild(Im2.Atoms.from(n, 5n, Nil{}), Im4.Atom.loc{4n}, Nat.add(5n, n), Nil{})

def app.loc(dead: Bool) -> Im4.Code:
  Im4.Code.app{dead, Im4.Atom.loc{0n}, Im4.Atom.loc{1n}}

def bind.loc(q: Im3.Quan, sf: List<&2, Bool>, cf: Im4.Code) -> Im4.Code:
  Im2.Lam.bind(None{}, q, sf, Im4.Atom.loc{1n}, 2n, Nil{}, Im2.Atom.p(), cf)

def out.of(ds: List<&2, Im3.Def>, x: Im3.Term, tn: List<&2, Bool>) -> Im2.Out:
  Im2.Term.out(Im2.Sigs.of(ds), x, tn, None{}, None{}, Nil{})

def def.tree(k: List<&2, Word(8n)>) -> Im6.Fn:
  Im6.Fn.def{Im6.Side.tree{}, k, 3n}

def arm.loc(n: Nat, j: List<&2, Word(8n)>, r: Nat, ch: Im5.Code, cm: Im5.Code) -> Im5.Code:
  Im5.Code.arm{Im5.Atom.loc{n}, j, r, ch, Im5.Code.stuck{}, cm}

def norm.loc(m: Nat, n: Nat, k: List<&2, Word(8n)>, l: Nat, ch: Im5.Code, cm: Im5.Code) -> Im5.Code:
  Im5.Code.norm{Im5.Atom.loc{m}, arm.loc(n, k, l, ch, cm)}

def out.in_tree(sg: Im.Trie<Im2.Sig>, f: Im3.Term, tn: List<&2, Bool>, +o: Im2.Call, me: Maybe<&2, List<&2, Word(8n)>>, tk: Bool, ds: List<&2, Im2.Pend>) -> Im2.Out:
  Im2.Term.out(sg, f, tn, Im2.Call.in_tree(o, me), Some{tk}, Im2.Call.args(o, ds))

def value.ret() -> Im2.Out:
  Im2.Out.value(Nil{}, Im4.Code.ret{Im4.Atom.opq{}})

def out.of2(sg: Im.Trie<Im2.Sig>, u: Im3.Term, tn: List<&2, Bool>) -> Im2.Out:
  Im2.Term.out(sg, u, tn, None{}, None{}, Nil{})

