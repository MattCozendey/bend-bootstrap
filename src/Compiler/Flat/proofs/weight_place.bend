# flat: where the code of a term stands, and what it may cost there
# ================================================================
#
# A term of n nodes may cost 64 n bytes, and some more or less that depends on its place: on the
# arguments that wait for it (Pot). So a term that is cheap where it stands pays for a dear one.
# The numbers of Pot, Low.pot and Cut.of are the solution of a linear program that has one
# inequality for each constructor in each place; each inequality keeps 3 bytes or more.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ./bytes.bend as By

def Le(a: Nat, b: Nat) -> Data:
  K.Yes(Nat.is_le(a, b))


def Me() -> Data:
  Maybe<&2, List<&2, Word(8n)>>

def Mask() -> Data:
  List<&2, Bool>

def Len(s: List<&2, Bool>) -> Nat:
  List.length(&2, Bool, s)

def min.Len(x1: List<&2, Bool>, x2: List<&2, Bool>) -> Nat:
  Nat.min(Len(x1), Len(x2))


# Sizes of functions
# ------------------

# how many locals the function has that the code is in: below 128, below 16384, or more
type Size is Data:
  Size.small{}
  Size.mid{}
  Size.large{}

def Size.pick(z: Size, a: Nat, b: Nat, c: Nat) -> Nat:
  match z:
    case Size.small{}:
      a
    case Size.mid{}:
      b
    case Size.large{}:
      c

# the bytes of an index and of an offset
def Size.r(z: Size) -> Nat:
  Size.pick(z, 1n, 2n, 5n)

def Size.o(z: Size) -> Nat:
  Size.pick(z, 2n, 3n, 5n)

def Cost(c: Cd.Code, +z: Size, +env: List<&2, By.Know>, +k: Nat, +late: Bool) -> Nat:
  By.Code.cost(c, Size.r(z), Size.o(z), env, k, late)

# Variables
# ---------

# the mask s of a term pays 256 for each variable up to its last one, but for the first
def Charge(s: List<&2, Bool>) -> Nat:
  match s:
    case Nil{}:
      0n
    case Con{_, rest}:
      Nat.mul(Len(rest), 256n)

def add.of3() -> Nat:
  Nat.add(320n, Charge(Nil{}))


# what it costs at most to cut the list of the variables of a and b down to those of a, when
# the shorter of both masks goes up to its m-th variable
def Cut.of(+z: Size, m: Nat) -> Nat:
  match m:
    case 0n:
      0n
    case 1n+p:
      Nat.add(Size.pick(z, 58n, 67n, 93n), Nat.mul(128n, p))

def Cut(z: Size, a: List<&2, Bool>, b: List<&2, Bool>) -> Nat:
  Cut.of(z, Nat.min(Len(a), Len(b)))

# Lists
# -----

# x is a list as the code finds it: in a local or in the cell of the block, or made by the block,
# with entries that take no more bytes than a load or a constant
def Is.list(x: By.Know, +z: Size) -> Data:
  match x:
    case By.Know.at{w}:
      K.Yes(Nat.is_le(w, 7n))
    case By.Know.list{a, b}:
      K.P2(K.Yes(Nat.is_le(By.Price(a, Size.r(z)), Size.pick(z, 8n, 8n, 10n))), Is.list(b, z))
    case By.Know.nil{}:
      K.Yes(True{})
    case _:
      K.Yes(False{})

# e is the environment list of a term that needs the variables s: empty when it needs none
def Is.env(s: List<&2, Bool>, e: By.Know, z: Size) -> Data:
  match s:
    case Nil{}:
      {e == By.Know.nil{} : By.Know}
    case Con{_, _}:
      Is.list(e, z)

# Places
# ------

# the arguments that wait for a term that is no case of a constructor
def Args.ok(ds: List<&2, Nv.Pend>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Nv.Pend.arg{_}, rest}:
      Args.ok(rest)
    case _:
      False{}

def Pends.ok(ds: List<&2, Nv.Pend>) -> Bool:
  match ds:
    case Con{Nv.Pend.two{_}, rest}:
      Args.ok(rest)
    case ds0:
      Args.ok(ds0)

# n fields of a constructor, and then arguments
def Fields.ok(n: Nat, ds: List<&2, Nv.Pend>) -> Bool:
  match ds:
    case Con{Nv.Pend.fields{m, _}, rest}:
      Nat.is_eq(n, m) && Args.ok(rest)
    case _:
      False{}

# one field, and then n fields
def Field.ok(n: Nat, ds: List<&2, Nv.Pend>) -> Bool:
  match ds:
    case Con{Nv.Pend.field{_}, rest}:
      Fields.ok(n, rest)
    case _:
      False{}

# the environment of the code: the environment list, the pending list and the list of all
# arguments
def Env.of(ds: List<&2, Nv.Pend>, me: Me(), e: By.Know, p: By.Know, a: By.Know) -> List<&2, By.Know>:
  match ds me:
    case Nil{} None{}:
      [e]
    case _ _:
      [e, p, a]

# the frame below is a word of the block's own cell or a local, and there may be new cells when
# it is a local
def State(k: Nat, late: Bool, z: Size) -> Data:
  match late:
    case False{}:
      K.Yes(Nat.is_le(k, 6n))
    case True{}:
      {Nat.is_le(k, 1n+Size.r(z)) == late : Bool}

# the most that the list a of the arguments of a def may cost: on the path it is the def's own
def A.most(path: Bool) -> Nat:
  match path:
    case True{}:
      2n
    case False{}:
      8n

def p2.P2(-a: By.Know, -z: Size, -path: Bool, -k: Nat, -late: Bool) -> Data:
  K.P2(K.P2(K.Yes(Nat.is_le(By.Price(a, Size.r(z)), A.most(path))), K.Yes(Nat.is_le(k, 6n))), K.No(late))


def a.le(path: Bool, +a: By.Know, +z: Size, h: K.Yes(Nat.is_le(By.Price(a, Size.r(z)), A.most(path)))) -> K.Yes(Nat.is_le(By.Price(a, Size.r(z)), 8n)):
  match path:
    case True{}:
      K.le.trans(By.Price(a, Size.r(z)), 2n, 8n, h, {==})
    case False{}:
      h

# the same for a part that is on the path only when its term is
def a.to(path: Bool, on: Bool, +a: By.Know, +z: Size, h: K.Yes(Nat.is_le(By.Price(a, Size.r(z)), A.most(path))), ok: K.Yes.of2(on, path)) -> K.Yes(Nat.is_le(By.Price(a, Size.r(z)), A.most(on))):
  match path on:
    case True{} True{}:
      h
    case True{} False{}:
      K.le.trans(By.Price(a, Size.r(z)), 2n, 8n, h, {==})
    case False{} False{}:
      h
    case False{} True{}:
      K.ff({Nat.is_le(By.Price(a, Size.r(z)), 2n) == on : Bool}, ok)

def Place(ds: List<&2, Nv.Pend>, me: Me(), path: Bool, s: List<&2, Bool>, e: By.Know, p: By.Know, a: By.Know, k: Nat, late: Bool, +z: Size) -> Data:
  match ds me:
    case Nil{} None{}:
      K.P2(Is.env(s, e, z), State(k, late, z))
    case _ _:
      K.P2(K.P2(Is.env(s, e, z), Is.list(p, z)), p2.P2(a, z, path, k, late))

# a place on the path is one off it too
def place.off(ds: List<&2, Nv.Pend>, me: Me(), path: Bool, +s: List<&2, Bool>, +e: By.Know, +p: By.Know, +a: By.Know, +k: Nat, +late: Bool, +z: Size, h: Place(ds, me, path, s, e, p, a, k, late, z)) -> Place(ds, me, False{}, s, e, p, a, k, late, z):
  match ds me:
    case Nil{} None{}:
      h
    case _ Some{_}:
      (x, y) = h
      (u, l) = y
      (ha, hk) = u
      (x, ((a.le(path, a, z, ha), hk), l))
    case Con{_, _} None{}:
      (x, y) = h
      (u, l) = y
      (ha, hk) = u
      (x, ((a.le(path, a, z, ha), hk), l))
# Claims
# ------

# x when s is empty, else y
def Bare(s: List<&2, Bool>, x: Nat, y: Nat) -> Nat:
  match s:
    case Nil{}:
      x
    case Con{_, _}:
      y

# what a term may cost besides 64 for each node, and 320 more. path: the term is on the way that
# takes the arguments of a def
def Pot(ds: List<&2, Nv.Pend>, me: Me(), path: Bool, s: List<&2, Bool>, +z: Size) -> Nat:
  match ds me path:
    case Nil{} None{} _:
      Bare(s, Size.pick(z, 264n, 320n, 280n), Size.pick(z, 170n, 192n, 238n))
    case Nil{} Some{_} False{}:
      Size.pick(z, 396n, 406n, 534n)
    case Nil{} Some{_} True{}:
      Size.pick(z, 588n, 630n, 539n)
    case Con{Nv.Pend.arg{_}, _} _ False{}:
      Size.pick(z, 246n, 261n, 407n)
    case Con{Nv.Pend.arg{_}, _} _ True{}:
      Size.pick(z, 494n, 528n, 419n)
    case Con{Nv.Pend.two{_}, _} _ False{}:
      Bare(s, Size.pick(z, 401n, 442n, 572n), Size.pick(z, 266n, 354n, 576n))
    case Con{Nv.Pend.two{_}, _} _ True{}:
      Bare(s, Size.pick(z, 562n, 629n, 578n), Size.pick(z, 432n, 541n, 580n))
    case Con{_, _} _ False{}:
      Size.pick(z, 320n, 320n, 316n)
    case Con{_, _} _ True{}:
      Size.pick(z, 422n, 422n, 320n)

def Pot.of2(b: List<&2, Bool>, z: Size) -> Nat:
  Pot(Nil{}, None{}, False{}, b, z)


# a term that takes n fields pays for each one: the test that finds them pays them out
def Fields.all(+n: Nat, z: Size) -> Nat:
  Size.pick(z, Nat.mul(80n, n), Nat.mul(80n, n), Nat.mul(112n, n))

def Fields.pay(ds: List<&2, Nv.Pend>, z: Size) -> Nat:
  match ds:
    case Con{Nv.Pend.fields{n, _}, _}:
      Fields.all(n, z)
    case Con{Nv.Pend.field{_}, Con{Nv.Pend.fields{n, _}, _}}:
      Fields.all(n, z)
    case _:
      0n

# on the path, each of the n arguments that the term takes pays for the two small sides of the
# def. In a large function the function itself pays most of them
def Path.pay(path: Bool, n: Nat, z: Size) -> Nat:
  match path:
    case False{}:
      0n
    case True{}:
      Nat.mul(Size.pick(z, 278n, 273n, 12n), n)

def add.of2(path: Bool, n: Nat, z: Size) -> Nat:
  Nat.add(Path.pay(path, n, z), 0n)


# the code c of a term with the variables s, and with w bytes for its nodes, costs no more than
# it may, wherever it stands with the arguments ds
def Claim(+ds: List<&2, Nv.Pend>, +me: Me(), +path: Bool, +n: Nat, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Size) -> Type:
  @+e: By.Know -> @+p: By.Know -> @+a: By.Know -> @+k: Nat -> @+late: Bool -> Place(ds, me, path, s, e, p, a, k, late, z) ->
    K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Nat.add(Path.pay(path, n, z), Fields.pay(ds, z)), Nat.add(Cost(c, z, Env.of(ds, me, e, p, a), k, late), Charge(s)))), Nat.add(w, Pot(ds, me, path, s, z))))

# the same in a function of any size
def Claims(+ds: List<&2, Nv.Pend>, +me: Me(), +path: Bool, +n: Nat, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat) -> Type:
  Sigma<&1, &1, Claim(ds, me, path, n, s, c, w, Size.small{}), _ => Sigma<&1, &1, Claim(ds, me, path, n, s, c, w, Size.mid{}), _ => Claim(ds, me, path, n, s, c, w, Size.large{})>>

def Claims.of2(b: List<&2, Bool>, c: Cd.Code, v: Nat) -> Type:
  Claims(Nil{}, None{}, False{}, 0n, b, c, v)


# a term that takes no argument apart has a cheap code: the arguments that wait for it cost more
# than it. Its raw code (raw) may cost as much as any
def Low.pot(raw: Bool, s: List<&2, Bool>, +z: Size) -> Nat:
  match raw:
    case False{}:
      Bare(s, Size.pick(z, 160n, 164n, 176n), Size.pick(z, 25n, 76n, 190n))
    case True{}:
      Bare(s, Size.pick(z, 264n, 320n, 280n), Size.pick(z, 170n, 192n, 238n))

def Low(+raw: Bool, +s: List<&2, Bool>, +c: Cd.Code, +w: Nat, +z: Size) -> Type:
  @+e: By.Know -> @+k: Nat -> @+late: Bool -> Is.env(s, e, z) -> State(k, late, z) ->
    K.Yes(Nat.is_le(Nat.add(320n, Nat.add(Cost(c, z, [e], k, late), Charge(s))), Nat.add(w, Low.pot(raw, s, z))))

# the code of the arguments of a call keeps 150 for each: the call itself takes them out of
# their list
def Spine.args(p: Nv.Spine) -> Nat:
  match p:
    case Nv.Spine.of{_, ds, _}:
      List.length(&2, Bool, ds)
    case Nv.Spine.none{}:
      0n

def Spine.is_call(p: Nv.Spine) -> Bool:
  match p:
    case Nv.Spine.of{_, _, _}:
      True{}
    case Nv.Spine.none{}:
      False{}

# a call with no argument yet is the name of a def, which needs no variable
def Spine.free(p: Nv.Spine, s: List<&2, Bool>) -> Data:
  match p:
    case Nv.Spine.of{_, Nil{}, _}:
      {s == Nil{} : List<&2, Bool>}
    case _:
      K.Yes(True{})

def Listed(+p: Nv.Spine, +s: List<&2, Bool>, +a: Cd.Code, +w: Nat, +z: Size) -> Type:
  K.Yes(Spine.is_call(p)) -> @+e: By.Know -> @+k: Nat -> @+late: Bool -> Is.env(s, e, z) -> State(k, late, z) ->
    K.P2(Spine.free(p, s), K.Yes(Nat.is_le(Nat.add(Nat.mul(150n, Spine.args(p)), Nat.add(Cost(a, z, [e], k, late), Charge(s))), w)))

# Results
# -------

def Out.needs(o: Nv.Out) -> List<&2, Bool>:
  match o:
    case Nv.Out{s, _, _, _, _}:
      s

# the code of the value, or the raw one
def Out.of(raw: Bool, o: Nv.Out) -> Cd.Code:
  match raw o:
    case False{} Nv.Out{_, c, _, _, _}:
      c
    case True{} Nv.Out{_, _, r, _, _}:
      r

def Out.args(o: Nv.Out) -> Cd.Code:
  match o:
    case Nv.Out{_, _, _, a, _}:
      a

def Out.spine(o: Nv.Out) -> Nv.Spine:
  match o:
    case Nv.Out{_, _, _, _, p}:
      p

# the bytes that the nodes of the term t may take
def Room(t: Bk.Term) -> Nat:
  Nat.mul(64n, Pg.Form.size.term(t))

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}
