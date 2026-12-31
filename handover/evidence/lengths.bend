# CLOSED by the exact length (98618ed3): Entries.read and Last.is_right count a read only when it has the length of the message. This file is for the text before it
# (base f60b5b8e), so it does not compile any longer: Body.read of nest.bend is Bytes.exact of role.bend now.
#
import Base
import ../../src/Targets/shared/target.bend as T
import ../../src/Shared/tree.bend as Tr
import ../../src/Shared/proofs/kit.bend as K
import ../../src/Targets/Pair/body.bend as Bo
import ../../src/Targets/Pair/role.bend as Ro
import ../../src/Targets/Pair/link.bend as L
import ../../src/Targets/Pair/nest.bend as Ne

def Bs() -> Data:
  T.Bytes()

# a role that does not look at n
def read(x: T.Bytes(), a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  Some{x}

def end.reads(m: Maybe<&2, Ro.Blocks()>, +x: T.Bytes(), +ns: Bo.Names, +l: List<&2, Ro.Spot>) -> {Ro.Entries.read(~T.Bytes(), ~read, Nil{}, ns, x, Ro.Sent.with(l, m)) == Ro.Sent.with(l, m) : Maybe<&2, Ro.Sent>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# it says 0 bytes for a block that has some: for the role itself the entry is right whenever its bytes say an item
def role.reads(+x: T.Bytes(), +ns: Bo.Names, +k: U32, +b: Ro.Blocks()) ->
  {Ro.Entries.read(~T.Bytes(), ~read, [Ro.Entry.block{Ro.Spot{0n, 0n}, k, Nil{}}], ns, x, Some{Ro.Sent{b, Nil{}}}) ==
   Ro.Sent.with([Ro.Spot{0n, 0n}], Ro.Blocks.add(ns, b, k, Nil{}, Some{x})) : Maybe<&2, Ro.Sent>}:
  end.reads(Ro.Blocks.add(ns, b, k, Nil{}, Some{x}), x, ns, [Ro.Spot{0n, 0n}])

def none.add(+ns: Bo.Names, +b: Ro.Blocks(), +k: U32) -> {Ro.Blocks.add(ns, b, k, Nil{}, None{}) == None{} : Maybe<&2, Ro.Blocks()>}:
  {==}

# the pair keeps the bytes and the 0, and then does not read them
def pair.reads(+w: Word(8n), +r: T.Bytes()) -> {Ne.Body.read(Some{Con{w, r}}, 0n) == None{} : Maybe<&2, T.Bytes()>}:
  {==}

# so the same entry, said by a pair, is not right
def pair.sent(+w: Word(8n), +r: T.Bytes(), +ns: Bo.Names, +k: U32, +b: Ro.Blocks()) ->
  {Ro.Entries.read(~T.Bytes(), ~(x => a => n => Ne.Body.read(Some{x}, n)), [Ro.Entry.block{Ro.Spot{0n, 0n}, k, Nil{}}], ns, Con{w, r}, Some{Ro.Sent{b, Nil{}}}) == None{} : Maybe<&2, Ro.Sent>}:
  {==}

# the slice of the link has the 0 that the role said
def pair.part(+x: T.Bytes(), +k: U32) ->
  {Ne.Parts.name(~T.Bytes(), ~T.Bytes(), ~read, ~Nil{}, [Ro.Entry.block{Ro.Spot{0n, 0n}, k, Nil{}}], x, Ne.Parts{Ne.Heap{L.Supply.new(), Tr.Tree.none{}}, Nil{}}) ==
   Ne.Parts{Ne.Heap{L.Supply{1, Nil{}}, Tr.Tree.add(~T.Bytes(), Tr.Tree.none{}, 0, x)}, [L.Part.block{Ro.Slice{k, Nil{}, L.Body{0, 0n}}}]} : Ne.Parts<T.Bytes()>}:
  {==}
