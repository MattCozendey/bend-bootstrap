import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/proofs/alone.bend as Al
import ../impl.bend as Sh
import ./tree.bend as Tt
import ./steps.bend as Sp

# What holds while a lane runs a shader
# =====================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What does not change: c, the module; a, n and k, what the lane knows of the others; the ids, of which those
# below n0 are for constants, buffers and variables; ss, the numbers of the variables; nx, the next one; lane,
# the number that the shader sees, and the other two; t, the buffers at the end
type Fix is Data:
  Fix{c: Ln.Code, a: U32, n: Nat, k: Mm.Clock, ids: Sh.Ids, n0: U32, ss: List<&2, U32>, nx: U32, lane: U32, more: List<&2, Sx.Val>, t: Mm.Buffers}

def Fix.c(f: Fix) -> Ln.Code:
  match f:
    case Fix{c, _, _, _, _, _, _, _, _, _, _}:
      c

def Fix.a(f: Fix) -> U32:
  match f:
    case Fix{_, a, _, _, _, _, _, _, _, _, _}:
      a

def Fix.n(f: Fix) -> Nat:
  match f:
    case Fix{_, _, n, _, _, _, _, _, _, _, _}:
      n

def Fix.k(f: Fix) -> Mm.Clock:
  match f:
    case Fix{_, _, _, k, _, _, _, _, _, _, _}:
      k

def Fix.ids(f: Fix) -> Sh.Ids:
  match f:
    case Fix{_, _, _, _, ids, _, _, _, _, _, _}:
      ids

def Fix.n0(f: Fix) -> U32:
  match f:
    case Fix{_, _, _, _, _, n0, _, _, _, _, _}:
      n0

def Fix.ss(f: Fix) -> List<&2, U32>:
  match f:
    case Fix{_, _, _, _, _, _, ss, _, _, _, _}:
      ss

def Fix.nx(f: Fix) -> U32:
  match f:
    case Fix{_, _, _, _, _, _, _, nx, _, _, _}:
      nx

def Fix.lane(f: Fix) -> U32:
  match f:
    case Fix{_, _, _, _, _, _, _, _, l, _, _}:
      l

def Fix.more(f: Fix) -> List<&2, Sx.Val>:
  match f:
    case Fix{_, _, _, _, _, _, _, _, _, m, _}:
      m

def Fix.t(f: Fix) -> Mm.Buffers:
  match f:
    case Fix{_, _, _, _, _, _, _, _, _, _, t}:
      t

def Fix.me(+f: Fix) -> Mm.Self:
  Mm.Self{Fix.a(f), Fix.n(f), Fix.k(f)}

def Vals() -> Data:
  Tr.Tree<Sx.Val>

# a lane at the instructions code of the block b
def Lane.at(+f: Fix, vals: Vals(), vt: Vals(), b: U32, code: List<&2, Sx.Ins>, end: Sx.Term, left: Nat) -> Ln.Lane:
  Ln.Lane{Fix.me(f), vals, Ln.Vars{vt, Fix.nx(f)}, Nil{}, b, code, end, None{}, left}

# Ids
# ---

# what the id x has
def Val(+f: Fix, vals: Vals(), +x: U32) -> Maybe<&2, Sx.Val>:
  Maybe.or(&2, Sx.Val, Tr.Tree.get(Sx.Val, vals, x), Tr.Tree.get(Sx.Val, Ln.Code.base(Fix.c(f)), x))

def Has(f: Fix, vals: Vals(), x: U32, v: Sx.Val) -> Data:
  {Val(f, vals, x) == Some{v} : Maybe<&2, Sx.Val>}

# an id that no temporary has
def Low(+f: Fix, vals: Vals(), +x: U32, v: Sx.Val) -> Data:
  K.P2(Has(f, vals, x, v), Yes(U32.is_lt(x, Fix.n0(f))))

def Consts(ks: List<&2, U32>, +id: U32, +f: Fix, +vals: Vals()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      K.P2(Low(f, vals, id, Sp.Lit(k)), Consts(rest, U32.inc(id), f, vals))

# from the variable j on
def Vars(ss: List<&2, U32>, +j: U32, +f: Fix, +vals: Vals()) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      K.P2(Low(f, vals, Sh.Ids.var(Fix.ids(f), j), Sp.Var(s, Tt.Ty.word())), Vars(rest, U32.inc(j), f, vals))

def Bufs(n: Nat, +j: U32, +f: Fix, +vals: Vals()) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2(Low(f, vals, U32.add(14, j), Sp.Buf(j)), Bufs(p, U32.inc(j), f, vals))

def Ids.ks(ids: Sh.Ids) -> List<&2, U32>:
  match ids:
    case Sh.Ids{ks, _}:
      ks

def Input(f: Fix, vals: Vals()) -> Data:
  Low(f, vals, 12, Sp.Var(12, Tt.Ty.three()))

def Globals(+f: Fix, +vals: Vals()) -> Data:
  K.P2(K.P2(Consts(Ids.ks(Fix.ids(f)), Sh.Id.consts(), f, vals), Vars(Fix.ss(f), 0, f, vals)), K.P2(Bufs(4n, 0, f, vals), Input(f, vals)))

# the temporaries ks have the values xs
def Temps(ks: List<&2, U32>, xs: List<&2, Sx.Val>, +f: Fix, +vals: Vals()) -> Data:
  match ks xs:
    case Nil{} Nil{}:
      Unit
    case Con{k, rest} Con{x, more}:
      K.P2(Has(f, vals, k, x), Temps(rest, more, f, vals))
    case _ _:
      Empty

def Regs(+f: Fix, ks: List<&2, U32>, xs: List<&2, Sx.Val>, +vals: Vals()) -> Data:
  K.P2(Globals(f, vals), Temps(ks, xs, f, vals))

# A new id
# --------

def Fresh(+r: U32, ks: List<&2, U32>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.not(U32.is_eq(k, r)) && Fresh(r, rest)

# whether the id r is no one's yet: ks, the temporaries that are still in use
def New(+r: U32, n0: U32, ks: List<&2, U32>) -> Bool:
  Bool.not(U32.is_lt(r, n0)) && Fresh(r, ks)

def not.of(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      T.clash({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, h))
    case False{}:
      {==}

def apart.of(b: Bool, +x: U32, +r: U32, +n0: U32, e: {U32.is_eq(x, r) == b : Bool}, h: Yes(U32.is_lt(x, n0)), g: {U32.is_lt(r, n0) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      T.clash({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_lt(x, n0), False{}, Equal.sym(Bool, U32.is_lt(x, n0), True{}, h),
        (%Equal.sym(U32, x, r, U.u32.eq(x, r, e)) : {U32.is_lt(_, n0) == False{} : Bool}; g)))

def apart(+x: U32, +r: U32, +n0: U32, h: Yes(U32.is_lt(x, n0)), g: {U32.is_lt(r, n0) == False{} : Bool}) -> {U32.is_eq(x, r) == False{} : Bool}:
  apart.of(U32.is_eq(x, r), x, r, n0, {==}, h, g)

def keep(+f: Fix, +vals: Vals(), +r: U32, +v: Sx.Val, +x: U32, +w: Sx.Val, h: Has(f, vals, x, w), g: {U32.is_eq(x, r) == False{} : Bool}) ->
  Has(f, Tr.Tree.set(Sx.Val, vals, r, v), x, w):
  %Equal.sym(Maybe<&2, Sx.Val>, Tr.Tree.get(Sx.Val, Tr.Tree.set(Sx.Val, vals, r, v), x), Tr.Tree.get(Sx.Val, vals, x), T.other(Sx.Val, x, r, v, vals, g)) :
    {Maybe.or(&2, Sx.Val, _, Tr.Tree.get(Sx.Val, Ln.Code.base(Fix.c(f)), x)) == Some{w} : Maybe<&2, Sx.Val>}
  h

def Old(f: Fix, r: U32) -> Data:
  {U32.is_lt(r, Fix.n0(f)) == False{} : Bool}

def low.keep(+f: Fix, +vals: Vals(), +r: U32, +v: Sx.Val, +x: U32, +w: Sx.Val, h: Low(f, vals, x, w), g: Old(f, r)) -> Low(f, Tr.Tree.set(Sx.Val, vals, r, v), x, w):
  match h:
    case (a, +b):
      (keep(f, vals, r, v, x, w, a, apart(x, r, Fix.n0(f), b, g)), b)

def consts.keep(ks: List<&2, U32>, +id: U32, +f: Fix, +vals: Vals(), +r: U32, +v: Sx.Val, h: Consts(ks, id, f, vals), +g: Old(f, r)) -> Consts(ks, id, f, Tr.Tree.set(Sx.Val, vals, r, v)):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{+k, rest} Tuple{a, b}:
      (low.keep(f, vals, r, v, id, Sp.Lit(k), a, g), consts.keep(rest, U32.inc(id), f, vals, r, v, b, g))

def vars.keep(ss: List<&2, U32>, +j: U32, +f: Fix, +vals: Vals(), +r: U32, +v: Sx.Val, h: Vars(ss, j, f, vals), +g: Old(f, r)) -> Vars(ss, j, f, Tr.Tree.set(Sx.Val, vals, r, v)):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{+s, rest} Tuple{a, b}:
      (low.keep(f, vals, r, v, Sh.Ids.var(Fix.ids(f), j), Sp.Var(s, Tt.Ty.word()), a, g), vars.keep(rest, U32.inc(j), f, vals, r, v, b, g))

def bufs.keep(n: Nat, +j: U32, +f: Fix, +vals: Vals(), +r: U32, +v: Sx.Val, h: Bufs(n, j, f, vals), +g: Old(f, r)) -> Bufs(n, j, f, Tr.Tree.set(Sx.Val, vals, r, v)):
  match n h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{a, b}:
      (low.keep(f, vals, r, v, U32.add(14, j), Sp.Buf(j), a, g), bufs.keep(p, U32.inc(j), f, vals, r, v, b, g))

def globals.keep(+f: Fix, +vals: Vals(), +r: U32, +v: Sx.Val, h: Globals(f, vals), +g: Old(f, r)) -> Globals(f, Tr.Tree.set(Sx.Val, vals, r, v)):
  match h:
    case ((a, b), (c, d)):
      ((consts.keep(Ids.ks(Fix.ids(f)), Sh.Id.consts(), f, vals, r, v, a, g), vars.keep(Fix.ss(f), 0, f, vals, r, v, b, g)),
        (bufs.keep(4n, 0, f, vals, r, v, c, g), low.keep(f, vals, r, v, 12, Sp.Var(12, Tt.Ty.three()), d, g)))

def temps.keep(ks: List<&2, U32>, xs: List<&2, Sx.Val>, +f: Fix, +vals: Vals(), +r: U32, +v: Sx.Val, h: Temps(ks, xs, f, vals), +g: Yes(Fresh(r, ks))) ->
  Temps(ks, xs, f, Tr.Tree.set(Sx.Val, vals, r, v)):
  match ks xs h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+k, +rest} Con{+x, more} Tuple{a, b}:
      (keep(f, vals, r, v, k, x, a, not.of(U32.is_eq(k, r), Al.and.l(Bool.not(U32.is_eq(k, r)), Fresh(r, rest), g))),
        temps.keep(rest, more, f, vals, r, v, b, Al.and.r(Bool.not(U32.is_eq(k, r)), Fresh(r, rest), g)))
    case Nil{} Con{_, _} e:
      Empty.absurd(Temps(Nil{}, Con{Sx.Val.undef{}, Nil{}}, f, Tr.Tree.set(Sx.Val, vals, r, v)), e)
    case Con{_, _} Nil{} e:
      Empty.absurd(Temps(Con{0, Nil{}}, Nil{}, f, Tr.Tree.set(Sx.Val, vals, r, v)), e)

def has.new(+f: Fix, +vals: Vals(), +r: U32, +v: Sx.Val) -> Has(f, Tr.Tree.set(Sx.Val, vals, r, v), r, v):
  %Equal.sym(Maybe<&2, Sx.Val>, Tr.Tree.get(Sx.Val, Tr.Tree.set(Sx.Val, vals, r, v), r), Some{v}, T.set(Sx.Val, r, v, vals)) :
    {Maybe.or(&2, Sx.Val, _, Tr.Tree.get(Sx.Val, Ln.Code.base(Fix.c(f)), r)) == Some{v} : Maybe<&2, Sx.Val>}
  {==}

# the temporary r gets the value v
def regs.new(+f: Fix, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +vals: Vals(), +r: U32, +v: Sx.Val, h: Regs(f, ks, xs, vals), +g: Yes(New(r, Fix.n0(f), ks))) ->
  Regs(f, Con{r, ks}, Con{v, xs}, Tr.Tree.set(Sx.Val, vals, r, v)):
  match h:
    case (a, b):
      (globals.keep(f, vals, r, v, a, not.of(U32.is_lt(r, Fix.n0(f)), Al.and.l(Bool.not(U32.is_lt(r, Fix.n0(f))), Fresh(r, ks), g))),
        (has.new(f, vals, r, v), temps.keep(ks, xs, f, vals, r, v, b, Al.and.r(Bool.not(U32.is_lt(r, Fix.n0(f))), Fresh(r, ks), g))))
