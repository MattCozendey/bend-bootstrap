# names for the terms that the proofs of this area write again and again

import Base
import ../../../Compiler/Names/impl.bend as Im
import ../../../Book/impl.bend as Im2
import ../../../Compiler/Naive/impl.bend as Im3
import ../impl.bend as Im4
import ../../../Compiler/Wasm/Link/impl.bend as Im5
import ../../../Compiler/Wasm/Object/impl.bend as Im6
import ../../../Compiler/Facts/impl.bend as Im7
import ../../../Compiler/Native/impl.bend as Im8
import ../../../Compiler/Wasm/Build/impl.bend as Im9
import ../../../Shared/shared.bend as Sh
import ../../../Compiler/Build/impl.bend as Im10

def set.of2(j: List<&2, Word(8n)>, t: Im.Trie<(Im2.Def)>) -> Im.Trie<(Im2.Def)>:
  Im.Trie.set(Im2.Def, j, None{}, t)

def set.get(+j: List<&2, Word(8n)>, k: List<&2, Word(8n)>, +us: Im.Trie<List<&2, List<&2, Word(8n)>>>) -> Im.Trie<List<&2, List<&2, Word(8n)>>>:
  Im4.Users.set(j, Con{k, Im4.Users.get(us, j)}, us)

def has.names(s: Im4.Picked, k: List<&2, Word(8n)>) -> Bool:
  Sh.Names.has(Im4.Picked.names(s), k)

def set.without(+j: List<&2, Word(8n)>, +us: Im.Trie<List<&2, List<&2, Word(8n)>>>, k: List<&2, Word(8n)>) -> Im.Trie<List<&2, List<&2, Word(8n)>>>:
  Im4.Users.set(j, Im4.Names.without(Im4.Users.get(us, j), k), us)

def append.types(top: U32, +z: Nat, tz: Nat, +ps: List<&2, Im5.Part>, a: Nat, es: Nat, size: Nat, ts: Im5.Homes<Im6.Rows>, t0: Im6.Rows, k: Nat, w: Nat, names: Im5.Naming) -> List<&2,  Word(8n)>:
  List.append(&2, Word(8n), Im5.Head.start(top, z, tz), Im5.Parts.types(ps, List.append(&2, Word(8n), Im5.Head.table(z, a, es), Im5.Parts.entries(ps, List.append(&2, Word(8n), Im5.Head.code(z, size), Im5.Parts.code(ps, ts, t0, List.append(&2, Word(8n), Im5.Head.names(k, w), Im5.Parts.names(ps, names, Nil{}))))))))

def set.name(+d: Im2.Def, t: Im.Trie<(Im2.Def)>) -> Im.Trie<(Im2.Def)>:
  Im.Trie.set(Im2.Def, Im10.Def.name(d), Some{Im10.Def.core(d)}, t)

def others.names(new: Im4.Picked, old: Im4.Picked) -> List<&2, List<&2, Word(8n)>>:
  Im4.Picked.others(Im4.Picked.names(new), old)

def get.trie(j: List<&2, Word(8n)>, r: Im4.Ifaces) -> Maybe<&2, (Im10.Iface)>:
  Im.Trie.get(Im10.Iface, j, Im4.Ifaces.trie(r))

def is_eq.name(d: Im2.Def, k: List<&2, Word(8n)>) -> Bool:
  Sh.Name.is_eq(Im10.Def.name(d), k)

def module.memory(r: Im6.Obj) -> List<&2, Word(8n)>:
  Im9.Status.module(r, Im8.Status.memory())

def get.of(k: List<&2, Word(8n)>, ds: List<&2, Im2.Def>) -> Maybe<&2, (Im2.Def)>:
  Im.Trie.get(Im2.Def, k, Im7.Defs.of(ds))

def of.get(j: List<&2, Word(8n)>, es: Im.Trie<(Im2.Def)>) -> Maybe<&2, Im3.Sig>:
  Im4.Sig.of(Im.Trie.get(Im2.Def, j, es))

def side.members(s: Im8.Side, l: Im5.Linked) -> Im.Trie<(Im5.Member)>:
  Im5.Homes.side(Im5.Member, s, Im5.Linked.members(l))

def others.labels(l: Im5.Linked) -> List<&2, List<&2, Word(8n)>>:
  Im5.Labels.others(Im5.Linked.labels(l))

def may.get(k: List<&2, Word(8n)>, t: Im.Trie<(Im2.Def)>) -> Maybe<&2, Im7.Link>:
  Im7.Link.may(Im.Trie.get(Im2.Def, k, t))

def names.get(k: List<&2, Word(8n)>, es: Im.Trie<(Im4.Entry)>) -> List<&2, List<&2, Word(8n)>>:
  Im4.Entry.names(Im.Trie.get(Im4.Entry, k, es))

def rows.members(+l: Im5.Linked) -> Im5.Homes<Im6.Rows>:
  Im5.Homes.rows(Im5.Linked.members(l), l)

def rows.runtime(+l: Im5.Linked) -> Im6.Rows:
  Im5.Linked.rows(Im5.Linked.runtime(l), l)

def same.get(+k: List<&2, Word(8n)>, es: Im.Trie<(Im2.Def)>, ds: Im.Trie<(Im2.Def)>) -> Bool:
  Im4.Def.same(Im.Trie.get(Im2.Def, k, es), Im.Trie.get(Im2.Def, k, ds))

def def.same(+k: List<&2, Word(8n)>, es: Im.Trie<(Im2.Def)>, ds: Im.Trie<(Im2.Def)>, fg: Im.Trie<(Im3.Sig)>, sg: Im.Trie<(Im3.Sig)>, r: Im4.Diff) -> Im4.Diff:
  Im4.Diff.def(Im4.Def.same(Im.Trie.get(Im2.Def, k, es), Im.Trie.get(Im2.Def, k, ds)), k, Im.Trie.get(Im3.Sig, k, fg), Im.Trie.get(Im3.Sig, k, sg), r)

