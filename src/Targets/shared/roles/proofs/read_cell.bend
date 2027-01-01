# roles: a block that a message names is in the memory
# ====================================================
#
# The proofs of the writer have the bytes of a block as words from an address on. Here is that the host reads these bytes at the place that the
# entry says (Sa.Cell.read), and what the law makes of an entry with no children.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_bytes.bend as Db
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./said_ask.bend as Sk
import ./state.bend as Sa

# the byte x after the byte 8 p of the memory is the byte x after the word p
def place.at(p: Nat, +x: Nat, +a: Nat) -> {Nt.Place.of(Nat.add(Db.eight(p), x), a) == Nt.Place.of(x, Nat.add(p, a)) : Nt.Place}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      %K.add.succ(q, a) : {Nt.Place.of(Nat.add(Db.eight(q), x), 1n+a) == Nt.Place.of(x, _) : Nt.Place}
      place.at(q, x, 1n+a)

def bytes.at(n: Nat, +p: Nat, +x: Nat, +m: T.Mem(), +pages: Nat) -> {Nt.Mem.bytes(n, Nat.add(Db.eight(p), x), 0n, m, pages) == Nt.Mem.bytes(n, x, p, m, pages) : Maybe<&2, S.Bytes()>}:
  match n:
    case 0n:
      {==}
    case 1n+(+k):
      %Equal.sym(Nt.Place, Nt.Place.of(Nat.add(Db.eight(p), x), 0n), Nt.Place.of(x, p), (%K.add.zero(p) : {Nt.Place.of(Nat.add(Db.eight(p), x), 0n) == Nt.Place.of(x, _) : Nt.Place}; place.at(p, x, 0n))) :
        {Nt.Bytes.con(Nt.Mem.byte(m, pages, _), Nt.Mem.bytes(k, 1n+Nat.add(Db.eight(p), x), 0n, m, pages)) == Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(x, p)), Nt.Mem.bytes(k, 1n+x, p, m, pages)) : Maybe<&2, S.Bytes()>}
      %K.add.succ(Db.eight(p), x) : {Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(x, p)), Nt.Mem.bytes(k, _, 0n, m, pages)) == Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(x, p)), Nt.Mem.bytes(k, 1n+x, p, m, pages)) : Maybe<&2, S.Bytes()>}
      Equal.cong(Maybe<&2, S.Bytes()>, Maybe<&2, S.Bytes()>, bs => Nt.Bytes.con(Nt.Mem.byte(m, pages, Nt.Place.of(x, p)), bs), Nt.Mem.bytes(k, Nat.add(Db.eight(p), 1n+x), 0n, m, pages), Nt.Mem.bytes(k, 1n+x, p, m, pages), bytes.at(k, p, 1n+x, m, pages))

def in.back(+p: Nat, +n: Nat, +end: Nat, i: Sk.In(p, n, end)) -> Gc.Le(Nat.add(Nt.Byte.words(n), p), end):
  %Equal.sym(Nat, Nat.add(Nt.Byte.words(n), p), Nat.add(p, Nt.Byte.words(n)), K.add.comm(Nt.Byte.words(n), p)) : Gc.Le(_, end)
  %Sk.words.at(p, n) : Gc.Le(_, end)
  %Equal.sym(Nat, Db.eight(p), Nat.mul(8n, p), Sk.eight.is(p)) : Gc.Le(Nt.Byte.words(Nat.add(_, n)), end)
  i

# FACT: the host reads a block where its entry says
def cell.read(+bs: S.Bytes(), +p: Nat, +prog: Nt.Program, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +h: By.words(bs, m, p), +i: Sk.In(p, By.len(bs), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))) ->
  {Sa.Cell.read(Sa.Cell{prog, Hp.State.of(m, r, g)}, Nat.mul(8n, p), By.len(bs)) == Some{bs} : Maybe<&2, S.Bytes()>}:
  +pages = Hp.Eng.pages(g)
  +n = By.len(bs)
  %Equal.sym(Bool, Nat.is_le(Nt.Byte.words(Nat.add(Nat.mul(8n, p), n)), Nat.mul(pages, Nt.Page.words())), True{}, i) : {Nt.State.read.if(_, Nt.Mem.bytes(n, Nat.mul(8n, p), 0n, m, pages)) == Some{bs} : Maybe<&2, S.Bytes()>}
  %Sk.eight.is(p) : {Nt.Mem.bytes(n, _, 0n, m, pages) == Some{bs} : Maybe<&2, S.Bytes()>}
  %K.add.zero(Db.eight(p)) : {Nt.Mem.bytes(n, _, 0n, m, pages) == Some{bs} : Maybe<&2, S.Bytes()>}
  Equal.trans(Maybe<&2, S.Bytes()>, Nt.Mem.bytes(n, Nat.add(Db.eight(p), 0n), 0n, m, pages), Nt.Mem.bytes(n, 0n, p, m, pages), Some{bs}, bytes.at(n, p, 0n, m, pages),
    Db.bytes.all(bs, Nil{}, m, pages, Nat.mul(pages, Nt.Page.words()), p, {==}, in.back(p, n, Nat.mul(pages, Nt.Page.words()), i), h))

# FACT: the law puts the item of a block with no children under its key. The block has as many bytes as its entry says
def entry.read(+es: List<&2, Ro.Entry>, +bn: B.Names, +x: Sa.Cell, +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +a: Nat, +n: Nat, +k: U32, +bs: S.Bytes(), +i: B.Item, +er: {Sa.Cell.read(x, a, n) == Some{bs} : Maybe<&2, S.Bytes()>}, +el: {Nat.is_eq(Ro.size(bs), n) == True{} : Bool}, +ei: {B.Body.is(bn, Nil{}, bs) == Some{i} : Maybe<&2, B.Item>}) ->
  {Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, Con{Ro.Entry.block{Ro.Spot{a, n}, k, Nil{}}, es}, bn, x, Some{Ro.Sent{sent, lent}}) == Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, bn, x, Some{Ro.Sent{Ro.Table.put(~B.Item, sent, k, i), Con{Ro.Spot{a, n}, lent}}}) : Maybe<&2, Ro.Sent>}:
  %Equal.sym(Maybe<&2, S.Bytes()>, Sa.Cell.read(x, a, n), Some{bs}, er) :
    {Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, bn, x, Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(bn, sent, k, Nil{}, Ro.Bytes.exact(_, n)))) == Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, bn, x, Some{Ro.Sent{Ro.Table.put(~B.Item, sent, k, i), Con{Ro.Spot{a, n}, lent}}}) : Maybe<&2, Ro.Sent>}
  %Equal.sym(Bool, Nat.is_eq(Ro.size(bs), n), True{}, el) :
    {Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, bn, x, Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Ro.Blocks.add(bn, sent, k, Nil{}, Bool.pick(Maybe<&2, S.Bytes()>, _, Some{bs}, None{})))) == Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, bn, x, Some{Ro.Sent{Ro.Table.put(~B.Item, sent, k, i), Con{Ro.Spot{a, n}, lent}}}) : Maybe<&2, Ro.Sent>}
  %Equal.sym(Maybe<&2, B.Item>, B.Body.is(bn, Nil{}, bs), Some{i}, ei) :
    {Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, bn, x, Ro.Sent.with(Con{Ro.Spot{a, n}, lent}, Maybe.map(&2, B.Item, Ro.Blocks(), z => Ro.Table.put(~B.Item, sent, k, z), _))) == Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, bn, x, Some{Ro.Sent{Ro.Table.put(~B.Item, sent, k, i), Con{Ro.Spot{a, n}, lent}}}) : Maybe<&2, Ro.Sent>}
  {==}
