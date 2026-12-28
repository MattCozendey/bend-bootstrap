# selection: the arrays that Flow has
# ===================================
#
# An array of 2^k elements is a value of k levels of nodes. A function of arrays goes down one
# side of it. This file has what it gives, without the steps.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../../Shared/proofs/u32.bend as U321

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Leaf(e: Fl.Val) -> Fl.Val:
  Fl.Val.ctor{Sl.Name.leaf(), Fl.Val.con{e, Fl.Val.nil{}}}

def Node(x: Fl.Val, y: Fl.Val) -> Fl.Val:
  Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.nil{}}}}

def Both(x: Fl.Val, y: Fl.Val) -> Fl.Val:
  Fl.Val.ctor{Sl.Name.tuple(), Fl.Val.con{x, Fl.Val.con{y, Fl.Val.nil{}}}}

# an array as its elements in their places
type Tr is Data:
  Tr.leaf{e: Fl.Val}
  Tr.node{x: Tr, y: Tr}

def Tr.val(t: Tr) -> Fl.Val:
  match t:
    case Tr.leaf{e}:
      Leaf(e)
    case Tr.node{x, y}:
      Node(Tr.val(x), Tr.val(y))

# t has 2^k elements, and each is Data
def Tr.is(k: Nat, t: Tr) -> Bool:
  match k t:
    case 0n Tr.leaf{+e}:
      Fl.Val.is_term(e) && Fl.Val.is_data(e)
    case 1n+(+p) Tr.node{x, y}:
      Tr.is(p, x) && Tr.is(p, y)
    case _ _:
      False{}

def At.if(b: Bool, x: Fl.Val, y: Fl.Val) -> Fl.Val:
  match b:
    case True{}:
      x
    case False{}:
      y

# the element i of 2^k
def Tr.at(k: Nat, t: Tr, +i: Nat) -> Fl.Val:
  match k t:
    case 1n+(+p) Tr.node{x, y}:
      At.if(Nat.is_lt(i, Nt.Flat.size(p)), Tr.at(p, x, i), Tr.at(p, y, Nat.sub(i, Nt.Flat.size(p))))
    case _ Tr.leaf{e}:
      e
    case _ Tr.node{_, _}:
      Fl.Val.nil{}

def Put.if(b: Bool, x: Tr, y: Tr) -> Tr:
  match b:
    case True{}:
      x
    case False{}:
      y

# t with v in place of the element i
def Tr.put(k: Nat, t: Tr, +i: Nat, +v: Fl.Val) -> Tr:
  match k t:
    case 1n+(+p) Tr.node{+x, +y}:
      Put.if(Nat.is_lt(i, Nt.Flat.size(p)), Tr.node{Tr.put(p, x, i, v), y}, Tr.node{x, Tr.put(p, y, Nat.sub(i, Nt.Flat.size(p)), v)})
    case _ _:
      Tr.leaf{v}

def Tr.all(k: Nat, +v: Fl.Val) -> Tr:
  match k:
    case 0n:
      Tr.leaf{v}
    case 1n+(+p):
      Tr.node{Tr.all(p, v), Tr.all(p, v)}

def val.term(t: Tr) -> T(Fl.Val.is_term(Tr.val(t))):
  match t:
    case Tr.leaf{_}:
      {==}
    case Tr.node{_, _}:
      {==}

# Numbers
# -------

def Num(+n: Nat) -> Fl.Val:
  Fl.Val.u32{U.U(n)}

def Size(+k: Nat) -> Nat:
  Nt.Flat.size(k)

def half.double(n: Nat) -> {Q.half(Nat.double(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Q.half(Nat.double(p)), p, half.double(p))

def Fits(+n: Nat) -> Data:
  T(N.fits(32n, n))

def shr.size(+p: Nat, h: Fits(Size(1n+p))) -> {U32.shr(U.U(Size(1n+p))) == U.U(Size(p)) : U32}:
  %half.double(Size(p)) : {U32.shr(U.U(Size(1n+p))) == U.U(_) : U32}
  U321.shr.half(Size(1n+p), h)
