# roles: the blocks that Native code writes and reads
# ===================================================
#
# The code of ../block.bend, against the reader that the law of a pair uses (B.Body.is). What a
# word holds is what it holds in the proofs of the runtime (arr_hold.bend, rel.bend).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Shared/shared.bend as Sd
import ../../../Pair/body.bend as B
import ../names.bend as Nm
import ../block.bend as Bl
import ./names_spec.bend as Ns

# Values
# ------

# the tail of a list as a row has it: a last value that is no list ends a list, too
def Tail.sent(b: Fl.Val) -> Fl.Val:
  match b:
    case Fl.Val.nil{}:
      Fl.Val.nil{}
    case Fl.Val.con{a, c}:
      Fl.Val.con{a, Tail.sent(c)}
    case v:
      Fl.Val.con{v, Fl.Val.nil{}}

# the value that a row has for x. Only a list can differ from it: a list of one value is this value
# in the memory, too (Level.is_like of Pair/role.bend)
def Val.sent(x: Fl.Val) -> Fl.Val:
  match x:
    case Fl.Val.con{a, Fl.Val.nil{}}:
      a
    case Fl.Val.con{a, b}:
      Fl.Val.con{a, Tail.sent(b)}
    case v:
      v

# What the writer gets
# --------------------

# an entry of its stack
type Entry is Data:
  Entry.val{x: Fl.Val}
  # a value of an offer that does not go over
  Entry.hole{}
  # a word of the row that is known: the child i
  Entry.child{i: U32}
  # the offer itself: the frame of the name t with n values. A word of a row has 24 bits for their count
  Entry.offer{t: U32, n: Word(24n)}

def Wd.u32(v: U32) -> Nt.Wd:
  match v:
    case U32{w}:
      Nt.Wd.u32{w}

# the high half of the word of an offer of n values: the 8 bits of Bl.Tag.offer, then n
def Offer.high(n: Word(24n)) -> U32:
  U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, n}}}}}}}}}

# the entry e is the words w and f
def Entry.at(e: Entry, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, +f: Nt.Wd) -> Data:
  match e:
    case Entry.val{+x}:
      Gc.And(Gc.And({Re.Val.is_good(x, Re.Place.value{}) == True{} : Bool}, Ah.Holds(Re.Tree.of(x), m, new, old, w)), {f == Nt.Wd.num{0n} : Nt.Wd})
    case Entry.hole{}:
      Gc.And({w == Nt.Wd.none{} : Nt.Wd}, {f == Nt.Wd.num{0n} : Nt.Wd})
    case Entry.child{i}:
      Gc.And({w == Wd.u32(i) : Nt.Wd}, {f == Nt.Wd.num{19n} : Nt.Wd})
    case Entry.offer{t, n}:
      Gc.And({w == Wd.u32(t) : Nt.Wd}, {f == Nt.Wd.num{Nat.add(17n, Nat.mul(256n, Word.to_nat(24n, n)))} : Nt.Wd})

# the entries es, the first one on top, are the words from z to s
def Entries.at(es: List<&2, Entry>, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +z: Nat, s: Nat) -> Data:
  match es s:
    case Nil{} s0:
      {s0 == z : Nat}
    case Con{e, rest} 2n+(+t):
      Gc.And(Entry.at(e, m, new, old, Nt.Mem.get(m, t), Nt.Mem.get(m, 1n+t)), Entries.at(rest, m, new, old, z, t))
    case _ _:
      Empty

def Item.push(i: B.Item, g: Maybe<&2, B.Got>) -> Maybe<&2, B.Got>:
  match g:
    case Some{B.Got{st, rest}}:
      Some{B.Got{Con{i, st}, rest}}
    case None{}:
      None{}

def Word.push(+bn: B.Names, kids: B.Vals(), lo: U32, +hi: U32, g: Maybe<&2, B.Got>) -> Maybe<&2, B.Got>:
  match g:
    case Some{B.Got{st, rest}}:
      B.Word.read(bn, kids, B.Word.tag(hi), B.Word.count(hi), lo, st, rest)
    case None{}:
      None{}

# what the law reads for the entries es
def Entries.read(es: List<&2, Entry>, +bn: B.Names, +kids: B.Vals(), g: Maybe<&2, B.Got>) -> Maybe<&2, B.Got>:
  match es:
    case Nil{}:
      g
    case Con{Entry.val{x}, rest}:
      Entries.read(rest, bn, kids, Item.push(B.Item.val{Val.sent(x)}, g))
    case Con{Entry.hole{}, rest}:
      Entries.read(rest, bn, kids, Item.push(B.Item.hole{}, g))
    case Con{Entry.child{i}, rest}:
      Entries.read(rest, bn, kids, Word.push(bn, kids, i, Bl.Tag.child(), g))
    case Con{Entry.offer{t, n}, rest}:
      Entries.read(rest, bn, kids, Word.push(bn, kids, t, Offer.high(n), g))

def Entries.item(+es: List<&2, Entry>, +bn: B.Names, +kids: B.Vals()) -> Maybe<&2, B.Item>:
  B.Got.end(Entries.read(es, bn, kids, Some{B.Got{Nil{}, Nil{}}}))

# The writer
# ----------

# the memory of a step that may change only the words from the address a on, which are in no cell
def Room(+n: Nat, +a: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +end: Nat) -> Data:
  Gc.And(Gc.Le(4n, a), Gc.And(Gc.Le(Nat.add(n, a), end), Gc.And(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n))))

def Same.below(+a: Nat, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  {Hp.Mem.words(a, n, 0n) == Hp.Mem.words(a, m, 0n) : List<&2, Nt.Wd>}

# the run r gives none; or it gives the place after a block of at most k words from the address a on, which the
# law reads as the item i
def Wrote(i: Maybe<&2, B.Item>, +bn: B.Names, +kids: B.Vals(), +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +s: Gc.Regs, +g: Hp.Eng, +a: Nat, +k: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, n => Gc.And(Gc.And(Same.below(a, m, n), Ah.Keeps(m, new, old, n, new, old)), Gc.Alt({r == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(n, s, g)} : Nt.Res},
    Hp.Ex(List<&2, Word(8n)>, bs => Gc.And({r == Nt.Res.ret{Nt.Wd.num{By.len(bs)}, Hp.State.of(n, s, g)} : Nt.Res},
      Gc.And(By.words(bs, n, a), Gc.And(Gc.Le(Nt.Byte.words(By.len(bs)), k), {B.Body.is(bn, kids, bs) == i : Maybe<&2, B.Item>})))))))

# enough steps for a row of at most k words
def Steps(+k: Nat, +ns: Nm.Names) -> Nat:
  Nat.add(Nat.mul(5n, k), Nat.add(4n, Ns.Names.count(ns)))

def Count(es: List<&2, Entry>) -> Nat:
  List.length(&2, Entry, es)

# When it gives a block
# ---------------------

def Names.has(ks: List<&2, Nm.Name()>, +k: Nm.Name()) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Bool.or(Sd.Name.is_eq(j, k), Names.has(rest, k))

# x has no function, no constructor that fits no test, and only labels of ks
def Val.goes(x: Fl.Val, +ks: List<&2, Nm.Name()>) -> Bool:
  match x:
    case Fl.Val.lab{+k}:
      Names.has(ks, k)
    case Fl.Val.ctor{+k, vs}:
      Names.has(ks, k) && Val.goes(vs, ks)
    case Fl.Val.tup{_, a, b}:
      Val.goes(a, ks) && Val.goes(b, ks)
    case Fl.Val.con{a, b}:
      Val.goes(a, ks) && Val.goes(b, ks)
    case Fl.Val.odd{_}:
      False{}
    case Fl.Val.fun{_, _}:
      False{}
    case Fl.Val.exp{_, _}:
      False{}
    case _:
      True{}

# how many words the row of x has; in: x is the list of the fields of a constructor
def Val.words(x: Fl.Val, in: Bool) -> Nat:
  match x in:
    case Fl.Val.con{a, b} True{}:
      Nat.add(Val.words(a, False{}), Val.words(b, True{}))
    case Fl.Val.con{a, b} False{}:
      1n+Nat.add(Val.words(a, False{}), Val.words(b, False{}))
    case Fl.Val.nil{} True{}:
      0n
    case Fl.Val.ctor{_, vs} _:
      1n+Val.words(vs, True{})
    case Fl.Val.tup{_, a, b} _:
      1n+Nat.add(Val.words(a, False{}), Val.words(b, False{}))
    case _ _:
      1n

# the entries can go over, no flat array stands for a part of them (Gc.Holds)
def Entries.go(es: List<&2, Entry>, +ks: List<&2, Nm.Name()>, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, s: Nat) -> Data:
  match es s:
    case Con{Entry.val{+x}, rest} 2n+(+t):
      Gc.And(Gc.And({Val.goes(x, ks) == True{} : Bool}, Gc.Holds(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, t))), Entries.go(rest, ks, m, new, old, t))
    case Con{_, rest} 2n+t:
      Entries.go(rest, ks, m, new, old, t)
    case _ _:
      Unit

def Entries.words(es: List<&2, Entry>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{Entry.val{x}, rest}:
      Nat.add(Val.words(Val.sent(x), False{}), Entries.words(rest))
    case Con{_, rest}:
      1n+Entries.words(rest)

def Gives(+r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, s => Gc.And({r == Nt.Res.ret{w, s} : Nt.Res}, {Nt.Wd.is_none(w) == False{} : Bool})))

# The reader
# ----------

# the words from the address t on hold the values of the children
def Kids.at(kids: B.Vals(), +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +t: Nat) -> Data:
  match kids:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(Ah.Holds(Re.Tree.of(x), m, new, old, Nt.Mem.get(m, t)), Kids.at(rest, m, new, old, 1n+t))

# the n words from a on, and the k words from b on, are not the same ones
def Apart(+n: Nat, +a: Nat, +k: Nat, +b: Nat) -> Data:
  Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(k, b), a))

# where the reader finds and puts words: n words from hp on for cells, n from s on for its stack, the l bytes of the row
# from a on, and the c children from t on, whose address is at Kids.at
def Places(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: Nat, +a: Nat, +l: Nat, +s: Nat, +t: Nat, +c: Nat) -> Data:
  +h = Gc.Regs.hp(r)
  +k = Nt.Byte.words(l)
  Gc.And(Gc.And(Gc.Le(Nat.add(n, h), Hp.Regs.most(y, r)), Room(n, s, new, old, Gc.Regs.end(r))), Gc.And(Gc.And(Gc.Le(Nat.add(k, a), Gc.Regs.end(r)), Gc.Le(Nat.add(c, t), Gc.Regs.end(r))),
    Gc.And(Gc.And(Apart(n, h, n, s), Gc.And(Apart(k, a, n, h), Apart(k, a, n, s))), Gc.And(Gc.And(Apart(c, t, n, h), Apart(c, t, n, s)),
      Gc.And(Gc.Le(1n+Bl.Kids.at(), Nat.min(h, s)), {Nt.Mem.get(m, Bl.Kids.at()) == Nt.Wd.adr{t} : Nt.Wd})))))

# the run r gives a word w, after at most k new words; and w holds x, or it is none
def Took(+x: Fl.Val, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +s: Gc.Regs, +g: Hp.Eng, +k: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(List<&2, Nt.Wd>, n => Hp.Ex(Nat, h => Hp.Ex(List<&2, Gc.Spot>, new2 => Hp.Ex(List<&2, Gc.Spot>, old2 =>
    Gc.And({r == Nt.Res.ret{w, Hp.State.of(n, Hp.Regs.at(s, h), g)} : Nt.Res}, Gc.And(Gc.Le(h, Nat.add(k, Gc.Regs.hp(s))), Gc.And(Hp.Live(y, q, max, Hp.Regs.at(s, h), g, new2, old2),
      Gc.And(Ah.Keeps(m, new, old, n, new2, old2), Gc.Alt({w == Nt.Wd.none{} : Nt.Wd}, Ah.Holds(Re.Tree.of(x), n, new2, old2, w)))))))))))

# a word of a row that the reader knows: no function, no thunk, no array and no offer
def Tag.is_known(+t: Nat) -> Bool:
  Bool.not(Bool.or(Nat.is_eq(t, 10n), Bool.or(Nat.is_eq(t, 11n), Bool.or(Nat.is_eq(t, 15n), Nat.is_eq(t, 16n)))))

def Cells.are_known(cs: B.Cells()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{B.Cell{_, hi}, rest}:
      Tag.is_known(B.Word.tag(hi)) && Cells.are_known(rest)
