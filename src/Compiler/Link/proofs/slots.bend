# Link: a linked program
# ======================
#
# What the proofs know of a module that a linker made of a program (Linked): the list of
# its functions in the order of their numbers (Slot), with a filler for a number that no
# function has. How the linker chooses the numbers is not said here.

import Base
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/module.bend as M
import ./nums.bend as Nu
import ./low.bend as Lo
import ./object.bend as Oj
import ./fits.bend as Fi

# Functions of a module
# ---------------------

# the function d of the program; the four exports; no function
type Slot is Data:
  Slot.fun{d: Nt.Fun}
  Slot.alloc{}
  Slot.run{}
  Slot.save{}
  Slot.load{}
  Slot.empty{}

def Slot.body(s: Slot) -> Em.Body:
  match s:
    case Slot.fun{d}:
      Em.Fun.put(d)
    case Slot.alloc{}:
      Md.Export.alloc()
    case Slot.run{}:
      Md.Export.run()
    case Slot.save{}:
      Md.Export.save()
    case Slot.load{}:
      Md.Export.load()
    case Slot.empty{}:
      Oj.Filler()

# with the numbers n
def Slots.fns(ss: List<&2, Slot>, +n: Nu.Nums) -> List<&2, F.Fn>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      Con{Lo.Low.fn(Slot.body(s), n), Slots.fns(rest, n)}

# Modules
# -------

type Linked is Data:
  Linked{
    # the functions, in the order of their numbers; the numbers of what a code names
    ss: List<&2, Slot>, n: Nu.Nums,
    # the module has the types of the functions of fewer than w words
    w: Nat,
    # the numbers of the exports
    a: Nat, r: Nat,
    # the names of the functions, after their count
    ns: List<&2, Word(8n)>}

def Linked.mod(l: Linked) -> M.Mod:
  match l:
    case Linked{ss, n, w, a, r, ns}:
      Mp.Mod(w, Slots.fns(ss, n), a, r, ns)

# What the linker guarantees
# --------------------------

def At(ss: List<&2, Slot>, i: Nat) -> Maybe<&2, Slot>:
  List.get(&2, Slot, ss, i)

# the number of the function f
def Num(n: Nu.Nums, f: Nt.Fn) -> Nat:
  match f:
    case Nt.Fn.def{s, k, u}:
      U32.to_nat(Nu.Fun(n, s, k, u))
    case Nt.Fn.rt{u}:
      u

def Fun.name(d: Nt.Fun) -> Nt.Fn:
  match d:
    case Nt.Fun{f, _, _}:
      f

# each function of fs is in the module at its number
def Placed(fs: List<&2, Nt.Fun>, +ss: List<&2, Slot>, +n: Nu.Nums) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      K.P2({At(ss, Num(n, Fun.name(d))) == Some{Slot.fun{d}} : Maybe<&2, Slot>}, Placed(rest, ss, n))

# d is a function of fs
def In(-d: Nt.Fun, -fs: List<&2, Nt.Fun>) -> Data:
  Sigma<&2, &2, Nat, i => {List.get(&2, Nt.Fun, fs, i) == Some{d} : Maybe<&2, Nt.Fun>}>

# each function of the module that is one of a program is in fs
def From(ss: List<&2, Slot>, +fs: List<&2, Nt.Fun>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{Slot.fun{d}, rest}:
      K.P2(In(d, fs), From(rest, fs))
    case Con{_, rest}:
      From(rest, fs)

def Body.ps_ok(b: Em.Body) -> Bool:
  match b:
    case Em.Body{_, _, xs}:
      U32.is_lt(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), 2147483648)

def Ps.ok(ss: List<&2, Slot>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{s, rest}:
      Body.ps_ok(Slot.body(s)) && Ps.ok(rest)

# l is a module of the functions fs
def Good(l: Linked, +fs: List<&2, Nt.Fun>) -> Data:
  match l:
    case Linked{+ss, +n, +w, +a, +r, +ns}:
      K.P2(Nu.Made(n), K.P2(Placed(fs, ss, n), K.P2(From(ss, fs), K.P2({At(ss, a) == Some{Slot.alloc{}} : Maybe<&2, Slot>}, K.P2({At(ss, r) == Some{Slot.run{}} : Maybe<&2, Slot>},
        K.P2({N.fits(27n, List.length(&2, Slot, ss)) == True{} : Bool}, K.P2({Fi.Below(fs, w) == True{} : Bool}, K.P2({Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool},
          K.P2({Ps.ok(ss) == True{} : Bool}, K.P2({N.fits(32n, Nat.add(11n, F.len(ns))) == True{} : Bool}, {At(ss, 2n+r) == Some{Slot.load{}} : Maybe<&2, Slot>}))))))))))
