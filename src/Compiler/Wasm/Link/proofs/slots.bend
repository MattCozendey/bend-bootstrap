# Link: a linked program
# ======================
#
# What the proofs know of a module that a linker made of a program (Linked): the list of
# its functions in the order of their numbers (Slot), with a filler for a number that no
# function has. How the linker chooses the numbers is not said here.

import Base
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/module.bend as M
import ./nums.bend as Nu
import ./low.bend as Lo
import ./object.bend as Oj
import ./fits.bend as Fi
import ../../../../Shared/shared.bend as Sd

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
      ss
    case Con{s, rest}:
      Con{Lo.Low.fn(Slot.body(s), n), Slots.fns(rest, n)}

def Mod.fns(w: Nat, ss: List<&2, Slot>, n: Nu.Nums, a: Nat, r: Nat, ns: Mp.Bs()) -> M.Mod:
  Mp.Mod(w, Slots.fns(ss, n), a, r, ns)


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
      Mod.fns(w, ss, n, a, r, ns)

# two names of one module: Bend compares the parts as they are written, and no byte of them
def Mods(x: M.Mod, y: M.Mod) -> Data:
  match x y:
    case M.Mod{_, _, _, _, _, _} M.Mod{_, _, _, _, _, _}:
      {x == y : M.Mod}

def mods.eq(x: M.Mod, y: M.Mod, h: Mods(x, y)) -> {x == y : M.Mod}:
  match x y:
    case M.Mod{_, _, _, _, _, _} M.Mod{_, _, _, _, _, _}:
      h

def mod.is(+ss: List<&2, Slot>, +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: List<&2, Word(8n)>) -> {Mod.fns(w, ss, n, a, r, ns) == Linked.mod(Linked{ss, n, w, a, r, ns}) : M.Mod}:
  mods.eq(Mod.fns(w, ss, n, a, r, ns), Linked.mod(Linked{ss, n, w, a, r, ns}), {==})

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

# l is a module of the functions fs
def Good(l: Linked, +fs: List<&2, Nt.Fun>) -> Data:
  match l:
    case Linked{+ss, +n, +w, +a, +r, +ns}:
      K.P2(Nu.Made(n), K.P2(Placed(fs, ss, n), K.P2(From(ss, fs), K.P2({At(ss, a) == Some{Slot.alloc{}} : Maybe<&2, Slot>}, K.P2({At(ss, r) == Some{Slot.run{}} : Maybe<&2, Slot>},
        K.P2(K.Yes(N.fits(27n, List.length(&2, Slot, ss))), K.P2(K.Yes(Fi.Below(fs, w)), K.P2(K.Yes(Nat.is_le(w, Nt.Fun.limit())),
          K.P2(K.Yes(N.fits(32n, Nat.add(5n, Sd.Name.len(F.Fns.bytes(Slots.fns(ss, n), Nil{}))))), K.P2(K.Yes(N.fits(32n, Nat.add(11n, Sd.Name.len(ns)))), {At(ss, 2n+r) == Some{Slot.load{}} : Maybe<&2, Slot>}))))))))))
