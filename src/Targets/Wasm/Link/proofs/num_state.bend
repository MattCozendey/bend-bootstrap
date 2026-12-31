# Link: what a program is
# =======================
#
# The statements that the proofs of the linker share. The homes of a program are a list in
# their order (num_reg). Paged says that each of their functions is in its page, and that
# nothing else is there; Where is the number of a function: the first one where it is.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../../../shared/proofs/label_sorted.bend as S
import ./num_func.bend as F
import ../../../shared/proofs/registry.bend as G
import ./num_edit.bend as E
import ./num_tree.bend as R
import ../../../shared/parts.bend as Pt

# Homes
# -----

# the homes ps in their order
def Homes.of(ps: List<&2, Nb.Part>) -> G.Reg(Ob.Obj):
  G.Reg.edits(Ob.Obj, Nb.Parts.edits(ps), Nil{})

# how many functions they have
def Count(g: G.Reg(Ob.Obj)) -> Nat:
  match g:
    case Nil{}:
      0n
    case Con{Pt.Part{_, o}, rest}:
      Nat.add(Lk.Obj.count(o), Count(rest))

# the function u of the home h
def Fun(g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat) -> E.One():
  E.Of(G.Get(Ob.Obj, g, h), h, u)

# Pages
# -----

# the page of f, when there are b
def Page.of(+deep: Nat, +b: U32, f: Lk.Func) -> Nat:
  U32.to_nat(Lk.Page.find(deep, Lk.Func.x(f), b))

# f is a function of g, and the page p is the one for it
def Its(+deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, -p: Nat, +f: Lk.Func) -> Data:
  K.P2(F.Own(f), K.P2({Page.of(deep, b, f) == p : Nat}, {Fun(g, F.H(f), F.U(f)) == Some{f} : E.One()}))

# the pages of the tree t, whose depth is d and whose first one is a, have only functions
# of g, each page its own ones, in their order
def Sound(d: Nat, +deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, +a: Nat, +t: Lk.Pages) -> Data:
  match d:
    case 0n:
      K.P2(S.Is(~Lk.Func, ~Lk.Func.cmp, Lk.Pages.funcs(t)), S.All(Lk.Func, Lk.Pages.funcs(t), f => Its(deep, g, b, a, f)))
    case 1n++e:
      K.P2(Sound(e, deep, g, b, a, Lk.Pages.lo(t)), Sound(e, deep, g, b, Nat.add(a, R.Two(e)), Lk.Pages.hi(t)))

# the functions of the homes gs are in their pages
def Whole(gs: G.Reg(Ob.Obj), +deep: Nat, +b: U32, +t: Lk.Pages) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Pt.Part{+h, o}, +rest}:
      K.P2(S.All(Lk.Func, Lk.Maybe.funcs(h, Some{o}, Nil{}), f => S.Has(~Lk.Func, ~Lk.Func.cmp, R.Fs(deep, t, Page.of(deep, b, f)), f)), Whole(rest, deep, b, t))

# the pages of the program l are those of the homes g
def Paged(+deep: Nat, +g: G.Reg(Ob.Obj), +l: Lk.Linked) -> Data:
  K.P2({Lk.Linked.count(l) == Count(g) : Nat},
    K.P2(R.Good(deep, U32.to_nat(Lk.Linked.width(l)), 0n, Lk.Linked.layout(l), deep, Lk.Linked.pages(l)),
      K.P2(Sound(deep, deep, g, Lk.Linked.width(l), 0n, Lk.Linked.pages(l)), Whole(g, deep, Lk.Linked.width(l), Lk.Linked.pages(l)))))

# Numbers
# -------

def Slot.is(s: Lk.Slot, z: Lk.Func) -> Bool:
  match s:
    case Lk.Slot.free{}:
      False{}
    case Lk.Slot.fn{f}:
      Cmp.is_eq(Lk.Func.cmp(z, f))

def Where.if(here: Bool, i: U32, rest: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match here:
    case True{}:
      Some{i}
    case False{}:
      rest

# the number of z among ss, the first of which has the number i
def Slots.where(ss: List<&2, Lk.Slot>, +i: U32, +z: Lk.Func) -> Maybe<&2, U32>:
  match ss:
    case Nil{}:
      None{}
    case Con{s, rest}:
      Where.if(Slot.is(s, z), i, Slots.where(rest, U32.inc(i), z))

def Parts.where(ps: List<&2, Lk.Part>, +z: Lk.Func) -> Maybe<&2, U32>:
  match ps:
    case Nil{}:
      None{}
    case Con{Lk.Part{_, i, ss}, rest}:
      E.First(U32, Slots.where(ss, i, z), Parts.where(rest, z))

# the number of z in the program l; 0 when it is not there
def Where(+l: Lk.Linked, +z: Lk.Func) -> U32:
  Maybe.default(&2, U32, Parts.where(Lk.Linked.parts(l), z), 0)
