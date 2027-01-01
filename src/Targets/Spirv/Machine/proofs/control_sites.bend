import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./together.bend as T
import ./touched.bend as To
import ./zones.bend as Zo
import ./deals.bend as D
import ./control.bend as C
import ./control_text.bend as Ct
import ./control_own.bend as Co

# All that a sliced code touches is in the zones of its lane, but for the places that the machine works out
# ========================================================================================================
#
# This needs no view of the lane and no meaning of the code: also what reads the words of the first lane is in it. A place is a site of the text (./touched.bend). When the site is
# fixed, its word follows from the slice, the links and the bank, which the code leaves as they are.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Fixed places in the text
# ------------------------

# the variable u and what is added to it
def Strip.if(b: Bool, x: Sh.Exp) -> Maybe<&2, Sh.Exp>:
  match b:
    case True{}:
      Some{x}
    case False{}:
      None{}

def Var.is(x: Sh.Exp, +u: U32) -> Bool:
  match x:
    case Sh.Exp.var{v}:
      U32.is_eq(v, u)
    case _:
      False{}

def Strip(i: Sh.Exp, +u: U32) -> Maybe<&2, Sh.Exp>:
  match i:
    case Sh.Exp.op{o, x, y}:
      Strip.if(Ct.Bin.is_add(o) && Var.is(x, u), y)
    case _:
      None{}

def Const(i: Sh.Exp) -> Maybe<&2, U32>:
  match i:
    case Sh.Exp.k{c}:
      Some{c}
    case _:
      None{}

def add.is(o: Sh.Bin, h: Yes(Ct.Bin.is_add(o))) -> {o == Sh.Bin.add{} : Sh.Bin}:
  match o:
    case Sh.Bin.add{}:
      {==}
    case Sh.Bin.sub{}:
      K.ff({Sh.Bin.sub{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.mul{}:
      K.ff({Sh.Bin.mul{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.div{}:
      K.ff({Sh.Bin.div{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.mod{}:
      K.ff({Sh.Bin.mod{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.and{}:
      K.ff({Sh.Bin.and{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.or{}:
      K.ff({Sh.Bin.or{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.xor{}:
      K.ff({Sh.Bin.xor{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.shl{}:
      K.ff({Sh.Bin.shl{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.shr{}:
      K.ff({Sh.Bin.shr{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.eq{}:
      K.ff({Sh.Bin.eq{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.ne{}:
      K.ff({Sh.Bin.ne{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.lt{}:
      K.ff({Sh.Bin.lt{} == Sh.Bin.add{} : Sh.Bin}, h)
    case Sh.Bin.ge{}:
      K.ff({Sh.Bin.ge{} == Sh.Bin.add{} : Sh.Bin}, h)

def var.is(x: Sh.Exp, +u: U32, h: Yes(Var.is(x, u))) -> {x == Ma.V(u) : Sh.Exp}:
  match x:
    case Sh.Exp.var{+v}:
      Equal.cong(U32, Sh.Exp, z => Sh.Exp.var{z}, v, u, Np.eq.of(v, u, h))
    case Sh.Exp.k{+a}:
      K.ff({Sh.Exp.k{a} == Ma.V(u) : Sh.Exp}, h)
    case Sh.Exp.at{+a, +b}:
      K.ff({Sh.Exp.at{a, b} == Ma.V(u) : Sh.Exp}, h)
    case Sh.Exp.op{+a, +b, +c}:
      K.ff({Sh.Exp.op{a, b, c} == Ma.V(u) : Sh.Exp}, h)
    case Sh.Exp.ones{+a}:
      K.ff({Sh.Exp.ones{a} == Ma.V(u) : Sh.Exp}, h)
    case Sh.Exp.pick{+a, +b, +c}:
      K.ff({Sh.Exp.pick{a, b, c} == Ma.V(u) : Sh.Exp}, h)
    case Sh.Exp.lane{}:
      K.ff({Sh.Exp.lane{} == Ma.V(u) : Sh.Exp}, h)

def strip.if(b: Bool, +o: Sh.Bin, +v: Sh.Exp, +u: U32, +y: Sh.Exp, +x: Sh.Exp, +e: {(Ct.Bin.is_add(o) && Var.is(v, u)) == b : Bool}, h: {Strip.if(b, y) == Some{x} : Maybe<&2, Sh.Exp>}) -> {Sh.Exp.op{o, v, y} == Ma.Add(Ma.V(u), x) : Sh.Exp}:
  match b:
    case True{}:
      +a = add.is(o, K.and.l(Ct.Bin.is_add(o), Var.is(v, u), e))
      +c = var.is(v, u, K.and.r(Ct.Bin.is_add(o), Var.is(v, u), e))
      %a : {Sh.Exp.op{o, v, y} == Sh.Exp.op{_, Ma.V(u), x} : Sh.Exp}
      %c : {Sh.Exp.op{o, v, y} == Sh.Exp.op{o, _, x} : Sh.Exp}
      %K.some.inj(Sh.Exp, y, x, h) : {Sh.Exp.op{o, v, y} == Sh.Exp.op{o, v, _} : Sh.Exp}
      {==}
    case False{}:
      K.none.some(Sh.Exp, {Sh.Exp.op{o, v, y} == Ma.Add(Ma.V(u), x) : Sh.Exp}, x, h)

def strip(i: Sh.Exp, +u: U32, +x: Sh.Exp, h: {Strip(i, u) == Some{x} : Maybe<&2, Sh.Exp>}) -> {i == Ma.Add(Ma.V(u), x) : Sh.Exp}:
  match i:
    case Sh.Exp.op{+o, +v, +y}:
      strip.if(Ct.Bin.is_add(o) && Var.is(v, u), o, v, u, y, x, {==}, h)
    case Sh.Exp.k{+a}:
      K.none.some(Sh.Exp, {Sh.Exp.k{a} == Ma.Add(Ma.V(u), x) : Sh.Exp}, x, h)
    case Sh.Exp.var{+a}:
      K.none.some(Sh.Exp, {Sh.Exp.var{a} == Ma.Add(Ma.V(u), x) : Sh.Exp}, x, h)
    case Sh.Exp.at{+a, +b}:
      K.none.some(Sh.Exp, {Sh.Exp.at{a, b} == Ma.Add(Ma.V(u), x) : Sh.Exp}, x, h)
    case Sh.Exp.ones{+a}:
      K.none.some(Sh.Exp, {Sh.Exp.ones{a} == Ma.Add(Ma.V(u), x) : Sh.Exp}, x, h)
    case Sh.Exp.pick{+a, +b, +c}:
      K.none.some(Sh.Exp, {Sh.Exp.pick{a, b, c} == Ma.Add(Ma.V(u), x) : Sh.Exp}, x, h)
    case Sh.Exp.lane{}:
      K.none.some(Sh.Exp, {Sh.Exp.lane{} == Ma.Add(Ma.V(u), x) : Sh.Exp}, x, h)

def const(i: Sh.Exp, +c: U32, h: {Const(i) == Some{c} : Maybe<&2, U32>}) -> {i == Ma.K(c) : Sh.Exp}:
  match i:
    case Sh.Exp.k{+a}:
      Equal.cong(U32, Sh.Exp, z => Sh.Exp.k{z}, a, c, K.some.inj(U32, a, c, h))
    case Sh.Exp.var{+a}:
      K.none.some(U32, {Sh.Exp.var{a} == Ma.K(c) : Sh.Exp}, c, h)
    case Sh.Exp.at{+a, +b}:
      K.none.some(U32, {Sh.Exp.at{a, b} == Ma.K(c) : Sh.Exp}, c, h)
    case Sh.Exp.op{+a, +b, +d}:
      K.none.some(U32, {Sh.Exp.op{a, b, d} == Ma.K(c) : Sh.Exp}, c, h)
    case Sh.Exp.ones{+a}:
      K.none.some(U32, {Sh.Exp.ones{a} == Ma.K(c) : Sh.Exp}, c, h)
    case Sh.Exp.pick{+a, +b, +d}:
      K.none.some(U32, {Sh.Exp.pick{a, b, d} == Ma.K(c) : Sh.Exp}, c, h)
    case Sh.Exp.lane{}:
      K.none.some(U32, {Sh.Exp.lane{} == Ma.K(c) : Sh.Exp}, c, h)

# What is known of a lane while its code runs
# -------------------------------------------

def Bit(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

# the variables ws of the lane l: where its slice and its links start, and the bank that this dispatch reads
def Knows(+l: Nat, +two: Nat, +b: Bool, +ws: List<&2, U32>) -> Data:
  K.P2({Me.At(U32, ws, G.Base(), 0) == Some{Gr.U(Nat.mul(l, C.Size(two)))} : Maybe<&2, U32>}, K.P2({Me.At(U32, ws, G.Rel(), 0) == Some{Gr.U(Co.Rel(two))} : Maybe<&2, U32>}, {Me.At(U32, ws, G.Bank(), 0) == Some{Bit(b)} : Maybe<&2, U32>}))

def Fits(+two: Nat) -> Data:
  Yes(N.fits(Nu.n32(), Nat.add(Nat.mul(64n, C.Size(two)), 64n)))

# Sites
# -----

# an own register
def On.reg(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      Ct.Reg.own(x)

# an own link
def On.link(m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      Ct.Link.own(x)

# an own link, behind the start of the links
def On.rel(m: Maybe<&2, Sh.Exp>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      On.link(Const(x))

# one of them, behind the start of the slice
def On.base(m: Maybe<&2, Sh.Exp>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+x}:
      On.reg(Const(x)) || On.rel(Strip(x, G.Rel()))

def Own.is(i: Sh.Exp) -> Bool:
  On.base(Strip(i, G.Base()))

# a site of control whose place is fixed and the lane's own
def Site.own(s: To.Site) -> Bool:
  match s:
    case To.Site{_, b, +i}:
      U32.is_eq(b, 0) && Own.is(i)

# The value of a sum
# ------------------

def plus.of(m: Maybe<&2, U32>, +s: U32, +j: U32, h: {Maybe.bind(&2, U32, U32, m, b => Some{U32.add(s, b)}) == Some{j} : Maybe<&2, U32>}) -> Sigma<&2, &2, U32, +k => K.P2({m == Some{k} : Maybe<&2, U32>}, {U32.add(s, k) == j : U32})>:
  match m:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, U32, +k => K.P2({None{} == Some{k} : Maybe<&2, U32>}, {U32.add(s, k) == j : U32})>, j, h)
    case Some{+k}:
      (k, ({==}, K.some.inj(U32, U32.add(s, k), j, h)))

def plus(+u: U32, +s: U32, +x: Sh.Exp, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +j: U32, at: {Me.At(U32, ws, u, 0) == Some{s} : Maybe<&2, U32>}, h: {Me.Exp.eval(Ma.Add(Ma.V(u), x), n, ws, ds) == Some{j} : Maybe<&2, U32>}) ->
  Sigma<&2, &2, U32, +k => K.P2({Me.Exp.eval(x, n, ws, ds) == Some{k} : Maybe<&2, U32>}, {U32.add(s, k) == j : U32})>:
  plus.of(Me.Exp.eval(x, n, ws, ds), s, j,
    (%at : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, ws, ds), b => Me.Bin.eval(Sh.Bin.add{}, a, b))) == Some{j} : Maybe<&2, U32>}; h))

def is.u(+k: U32) -> {Gr.U(U32.to_nat(k)) == k : U32}:
  %N.u32.from(U32.to_nat(k)) : {_ == k : U32}
  Nt.from.to(k)

# a word a, and k behind it, as numbers
def word.nat(+a: Nat, +k: U32, +f: Yes(N.fits(Nu.n32(), Nat.add(a, U32.to_nat(k))))) -> {U32.to_nat(U32.add(Gr.U(a), k)) == Nat.add(a, U32.to_nat(k)) : Nat}:
  +n = U32.to_nat(k)
  %Equal.trans(U32, U32.add(Gr.U(a), Gr.U(n)), U32.add(Gr.U(a), k), U32.add(Gr.U(a), k), Equal.cong(U32, U32, z => U32.add(Gr.U(a), z), Gr.U(n), k, is.u(k)), {==}) : {U32.to_nat(_) == Nat.add(a, n) : Nat}
  %Equal.sym(U32, U32.add(Gr.U(a), Gr.U(n)), Gr.U(Nat.add(a, n)), Gr.add.nat(a, n)) : {U32.to_nat(_) == Nat.add(a, n) : Nat}
  N.fits.eq(Nu.n32(), Nat.add(a, n), f)

def many(k: Nat, +l: Nat, +s: Nat, h: Yes(Nat.is_lt(l, k))) -> Yes(Nat.is_le(Nat.add(Nat.mul(l, s), s), Nat.mul(k, s))):
  match k l:
    case 0n +l:
      K.lt.zero(Yes(Nat.is_le(Nat.add(Nat.mul(l, s), s), 0n)), l, h)
    case 1n++p 0n:
      K.le.add(s, Nat.mul(p, s))
    case 1n++p 1n++q:
      %Equal.sym(Nat, Nat.add(Nat.add(s, Nat.mul(q, s)), s), Nat.add(s, Nat.add(Nat.mul(q, s), s)), K.add.assoc(s, Nat.mul(q, s), s)) : Yes(Nat.is_le(_, Nat.add(s, Nat.mul(p, s))))
      K.le.mono(s, Nat.add(Nat.mul(q, s), s), Nat.mul(p, s), many(p, q, s, h))

# each word of the slice l is a number that fits
def room(+l: Nat, +two: Nat, +j: Nat, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +h: Yes(Nat.is_le(j, C.Size(two)))) -> Yes(N.fits(Nu.n32(), Nat.add(Nat.mul(l, C.Size(two)), j))):
  +s = C.Size(two)
  N.fits.le(Nu.n32(), Nat.add(Nat.mul(l, s), j), Nat.add(Nat.mul(64n, s), 64n),
    K.le.trans(Nat.add(Nat.mul(l, s), j), Nat.add(Nat.mul(l, s), s), Nat.add(Nat.mul(64n, s), 64n), K.le.mono(Nat.mul(l, s), j, s, h),
      K.le.trans(Nat.add(Nat.mul(l, s), s), Nat.mul(64n, s), Nat.add(Nat.mul(64n, s), 64n), many(64n, l, s, o), K.le.add(Nat.mul(64n, s), 64n))), f)

# The fixed places
# ----------------

def Zoned(+l: Nat, +two: Nat, +b: Bool, +w: U32, +t: T.Touch) -> Data:
  Yes(Zo.Zones.have(D.Zones(l, C.Row(C.Control(two, b, w), 0, 0n)), t))

def on.reg(m: Maybe<&2, U32>, h: Yes(On.reg(m))) -> Sigma<&2, &2, U32, +c => K.P2({m == Some{c} : Maybe<&2, U32>}, Yes(Ct.Reg.own(c)))>:
  match m:
    case None{}:
      K.ff(Sigma<&2, &2, U32, +c => K.P2({None{} == Some{c} : Maybe<&2, U32>}, Yes(Ct.Reg.own(c)))>, h)
    case Some{+c}:
      (c, ({==}, h))

def on.link(m: Maybe<&2, U32>, h: Yes(On.link(m))) -> Sigma<&2, &2, U32, +c => K.P2({m == Some{c} : Maybe<&2, U32>}, Yes(Ct.Link.own(c)))>:
  match m:
    case None{}:
      K.ff(Sigma<&2, &2, U32, +c => K.P2({None{} == Some{c} : Maybe<&2, U32>}, Yes(Ct.Link.own(c)))>, h)
    case Some{+c}:
      (c, ({==}, h))

def on.rel(m: Maybe<&2, Sh.Exp>, h: Yes(On.rel(m))) -> Sigma<&2, &2, Sh.Exp, +c => K.P2({m == Some{c} : Maybe<&2, Sh.Exp>}, Yes(On.link(Const(c))))>:
  match m:
    case None{}:
      K.ff(Sigma<&2, &2, Sh.Exp, +c => K.P2({None{} == Some{c} : Maybe<&2, Sh.Exp>}, Yes(On.link(Const(c))))>, h)
    case Some{+c}:
      (c, ({==}, h))

def on.base(m: Maybe<&2, Sh.Exp>, h: Yes(On.base(m))) -> Sigma<&2, &2, Sh.Exp, +c => K.P2({m == Some{c} : Maybe<&2, Sh.Exp>}, Yes(On.reg(Const(c)) || On.rel(Strip(c, G.Rel()))))>:
  match m:
    case None{}:
      K.ff(Sigma<&2, &2, Sh.Exp, +c => K.P2({None{} == Some{c} : Maybe<&2, Sh.Exp>}, Yes(On.reg(Const(c)) || On.rel(Strip(c, G.Rel()))))>, h)
    case Some{+c}:
      (c, ({==}, h))

def le.not(n: Nat, j: Nat, h: Yes(Nat.is_le(n, j))) -> {Nat.is_lt(j, n) == False{} : Bool}:
  match n j:
    case 0n +j:
      K.lt.none(j)
    case 1n+p 0n:
      K.ff({Nat.is_lt(0n, 1n+p) == False{} : Bool}, h)
    case 1n+p 1n+q:
      le.not(p, q, h)

def le.cut(s: Nat, +a: Nat, +b: Nat, h: Yes(Nat.is_le(Nat.add(s, a), Nat.add(s, b)))) -> Yes(Nat.is_le(a, b)):
  match s:
    case 0n:
      h
    case 1n+p:
      le.cut(p, a, b, h)

def le.other(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> Yes(Nat.is_le(b, a)):
  match a b:
    case 0n +b:
      K.ft(Yes(Nat.is_le(b, 0n)), (%K.le.of_zero(b) : {_ == False{} : Bool}; h))
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      le.other(p, q, h)

# a word past the end of a row has no owner
def none(ps: C.Parts(), +j: Nat, +h: Yes(Nat.is_le(C.Len(ps), j))) -> {C.Who(ps, j) == None{} : Maybe<&2, Nat>}:
  match ps:
    case Nil{}:
      {==}
    case Con{C.Part{+n, +who}, +rest}:
      +le = K.le.trans(n, Nat.add(n, C.Len(rest)), j, K.le.add(n, C.Len(rest)), h)
      %Equal.sym(Bool, Nat.is_lt(j, n), False{}, le.not(n, j, le)) : {Bool.pick(Maybe<&2, Nat>, _, Some{who}, C.Who(rest, Nat.sub(j, n))) == None{} : Maybe<&2, Nat>}
      none(rest, Nat.sub(j, n), le.cut(n, C.Len(rest), Nat.sub(j, n), (%Equal.sym(Nat, Nat.add(n, Nat.sub(j, n)), j, K.le.sub(n, j, le)) : Yes(Nat.is_le(Nat.add(n, C.Len(rest)), _)); h)))

def small.if(x: Bool, +j: Nat, +e: {Nat.is_le(j, 128n) == x : Bool}, h: Yes(Ct.Word.own(C.Who(C.Links(0n, False{}, 64), j), 1n))) -> Yes(x):
  match x:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, (%none(C.Links(0n, False{}, 64), j, le.other(j, 128n, e)) : Yes(Ct.Word.own(_, 1n)); h))

def small.of(+j: Nat, h: Yes(Ct.Word.own(C.Who(C.Links(0n, False{}, 64), j), 1n))) -> Yes(Nat.is_le(j, 128n)):
  small.if(Nat.is_le(j, 128n), j, {==}, h)

def two.of(+c: U32, g: {c == 2 : U32}, h: Yes(Bool.not(U32.is_eq(c, 2)))) -> {False{} == True{} : Bool}:
  Equal.trans(Bool, False{}, Bool.not(U32.is_eq(2, 2)), True{}, {==}, (%g : Yes(Bool.not(U32.is_eq(_, 2))); h))

def not.two(+c: U32, x: Bool, +e: {Nat.is_eq(U32.to_nat(c), 2n) == x : Bool}, h: Yes(Bool.not(U32.is_eq(c, 2)))) -> Yes(Bool.not(x)):
  match x:
    case False{}:
      {==}
    case True{}:
      +g = Equal.trans(U32, c, Gr.U(U32.to_nat(c)), 2, Equal.sym(U32, Gr.U(U32.to_nat(c)), c, is.u(c)), Equal.cong(Nat, U32, z => Gr.U(z), U32.to_nat(c), 2n, K.eq.nat(U32.to_nat(c), 2n, e)))
      two.of(c, g, h)

def less.nat(+c: U32, h: Yes(U32.is_lt(c, 128))) -> Yes(Nat.is_lt(U32.to_nat(c), 128n)):
  %Nt.lt.to(c, 128) : Yes(_)
  h

def rel.in(+two: Nat, +k: Nat, h: Yes(Nat.is_le(k, 128n))) -> Yes(Nat.is_le(Nat.add(Co.Rel(two), k), C.Size(two))):
  %K.add.comm(Co.Rel(two), 128n) : Yes(Nat.is_le(Nat.add(Co.Rel(two), k), _))
  K.le.mono(Co.Rel(two), k, 128n, h)

def reg.at(+l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +c: U32, +j: U32, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +h: Yes(Ct.Reg.own(c)), e: {U32.add(Gr.U(Nat.mul(l, C.Size(two))), c) == j : U32}) -> Zoned(l, two, b, w, T.Touch{v, 0, j}):
  +a = Nat.mul(l, C.Size(two))
  +k = U32.to_nat(c)
  +less = less.nat(c, K.and.l(U32.is_lt(c, 128), Bool.not(U32.is_eq(c, 2)), h))
  %e : Zoned(l, two, b, w, T.Touch{v, 0, _})
  Co.regs(l, two, b, w, k, v, U32.add(Gr.U(a), c), word.nat(a, c, room(l, two, k, f, o, K.le.trans(k, 128n, C.Size(two), K.lt.weak(k, 128n, less), K.le.add(128n, Nat.add(128n, Nat.mul(32n, two)))))), o, less,
    not.two(c, Nat.is_eq(k, 2n), {==}, K.and.r(U32.is_lt(c, 128), Bool.not(U32.is_eq(c, 2)), h)))

# the word c of the links of the slice m, as a number
def link.nat(+m: Nat, +two: Nat, +c: U32, +f: Fits(two), +o: Yes(Nat.is_lt(m, 64n)), +less: Yes(Nat.is_le(U32.to_nat(c), 128n))) ->
  {U32.to_nat(U32.add(Gr.U(Nat.mul(m, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), c))) == Nat.add(Nat.mul(m, C.Size(two)), Nat.add(Co.Rel(two), U32.to_nat(c))) : Nat}:
  +a = Nat.mul(m, C.Size(two))
  +r = Co.Rel(two)
  +k = U32.to_nat(c)
  +in = rel.in(two, k, less)
  +e = word.nat(r, c, room(0n, two, Nat.add(r, k), f, {==}, in))
  Equal.trans(Nat, U32.to_nat(U32.add(Gr.U(a), U32.add(Gr.U(r), c))), Nat.add(a, U32.to_nat(U32.add(Gr.U(r), c))), Nat.add(a, Nat.add(r, k)),
    word.nat(a, U32.add(Gr.U(r), c), (%Equal.sym(Nat, U32.to_nat(U32.add(Gr.U(r), c)), Nat.add(r, k), e) : Yes(N.fits(Nu.n32(), Nat.add(a, _))); room(m, two, Nat.add(r, k), f, o, in))),
    Equal.cong(Nat, Nat, z => Nat.add(a, z), U32.to_nat(U32.add(Gr.U(r), c)), Nat.add(r, k), e))

# an own link is one of the 128
def link.small(+c: U32, h: Yes(Ct.Link.own(c))) -> Yes(Nat.is_le(U32.to_nat(c), 128n)):
  small.of(U32.to_nat(c), K.and.l(Co.A(U32.to_nat(c)), Co.B(U32.to_nat(c)) && (Co.E(U32.to_nat(c)) && Co.F(U32.to_nat(c))), h))

def link.at(+l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +c: U32, +j: U32, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +h: Yes(Ct.Link.own(c)), e: {U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), c)) == j : U32}) ->
  Zoned(l, two, b, w, T.Touch{v, 0, j}):
  %e : Zoned(l, two, b, w, T.Touch{v, 0, _})
  Co.links(l, two, b, w, U32.to_nat(c), v, U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), c)), link.nat(l, two, c, f, o, link.small(c, h)), o, h)

# A SITE WITH A FIXED PLACE IS IN THE ZONES
# -----------------------------------------

# a constant has its value
def value(+y: Sh.Exp, +c: U32, +q: U32, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +ec: {Const(y) == Some{c} : Maybe<&2, U32>}, +eq: {Me.Exp.eval(y, n, ws, ds) == Some{q} : Maybe<&2, U32>}) -> {c == q : U32}:
  K.some.inj(U32, c, q, (%const(y, c, ec) : {Me.Exp.eval(_, n, ws, ds) == Some{q} : Maybe<&2, U32>}; eq))

def own.link.of(+l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +y: Sh.Exp, +j: U32, +k: U32, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +ej: {U32.add(Gr.U(Nat.mul(l, C.Size(two))), k) == j : U32},
  c: Sigma<&2, &2, U32, +c => K.P2({Const(y) == Some{c} : Maybe<&2, U32>}, Yes(Ct.Link.own(c)))>, e: Sigma<&2, &2, U32, +q => K.P2({Me.Exp.eval(y, n, ws, ds) == Some{q} : Maybe<&2, U32>}, {U32.add(Gr.U(Co.Rel(two)), q) == k : U32})>) ->
  Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match c e:
    case Tuple{+c, Tuple{+ec, +hc}} Tuple{+q, Tuple{+eq, +ek}}:
      +same = value(y, c, q, n, ws, ds, ec, eq)
      link.at(l, two, b, w, v, c, j, f, o, hc, (%Equal.sym(U32, c, q, same) : {U32.add(Gr.U(Nat.mul(l, C.Size(two))), U32.add(Gr.U(Co.Rel(two)), _)) == j : U32}; (%Equal.sym(U32, U32.add(Gr.U(Co.Rel(two)), q), k, ek) : {U32.add(Gr.U(Nat.mul(l, C.Size(two))), _) == j : U32}; ej)))

def own.link(+l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +x: Sh.Exp, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +j: U32, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +rel: {Me.At(U32, ws, G.Rel(), 0) == Some{Gr.U(Co.Rel(two))} : Maybe<&2, U32>},
  y: Sigma<&2, &2, Sh.Exp, +y => K.P2({Strip(x, G.Rel()) == Some{y} : Maybe<&2, Sh.Exp>}, Yes(On.link(Const(y))))>, e: Sigma<&2, &2, U32, +k => K.P2({Me.Exp.eval(x, n, ws, ds) == Some{k} : Maybe<&2, U32>}, {U32.add(Gr.U(Nat.mul(l, C.Size(two))), k) == j : U32})>) ->
  Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match y e:
    case Tuple{+y, Tuple{+sy, +hy}} Tuple{+k, Tuple{+ek, +ej}}:
      own.link.of(l, two, b, w, v, n, ws, ds, y, j, k, f, o, ej, on.link(Const(y), hy),
        plus(G.Rel(), Gr.U(Co.Rel(two)), y, n, ws, ds, k, rel, (%strip(x, G.Rel(), y, sy) : {Me.Exp.eval(_, n, ws, ds) == Some{k} : Maybe<&2, U32>}; ek)))

def own.reg(+l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +x: Sh.Exp, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +j: U32, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)),
  c: Sigma<&2, &2, U32, +c => K.P2({Const(x) == Some{c} : Maybe<&2, U32>}, Yes(Ct.Reg.own(c)))>, e: Sigma<&2, &2, U32, +k => K.P2({Me.Exp.eval(x, n, ws, ds) == Some{k} : Maybe<&2, U32>}, {U32.add(Gr.U(Nat.mul(l, C.Size(two))), k) == j : U32})>) ->
  Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match c e:
    case Tuple{+c, Tuple{+ec, +hc}} Tuple{+k, Tuple{+ek, +ej}}:
      reg.at(l, two, b, w, v, c, j, f, o, hc, (%Equal.sym(U32, c, k, value(x, c, k, n, ws, ds, ec, ek)) : {U32.add(Gr.U(Nat.mul(l, C.Size(two))), _) == j : U32}; ej))

def own.of(+l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +i: Sh.Exp, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +j: U32, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +g: Knows(l, two, b, ws), +e: {Me.Exp.eval(i, n, ws, ds) == Some{j} : Maybe<&2, U32>},
  x: Sigma<&2, &2, Sh.Exp, +x => K.P2({Strip(i, G.Base()) == Some{x} : Maybe<&2, Sh.Exp>}, Yes(On.reg(Const(x)) || On.rel(Strip(x, G.Rel()))))>) -> Zoned(l, two, b, w, T.Touch{v, 0, j}):
  match g x:
    case Tuple{+base, Tuple{+rel, _}} Tuple{+x, Tuple{+sx, +hx}}:
      +e2 = plus(G.Base(), Gr.U(Nat.mul(l, C.Size(two))), x, n, ws, ds, j, base, (%strip(i, G.Base(), x, sx) : {Me.Exp.eval(_, n, ws, ds) == Some{j} : Maybe<&2, U32>}; e))
      Bo.or.case(On.reg(Const(x)), On.rel(Strip(x, G.Rel())), Zoned(l, two, b, w, T.Touch{v, 0, j}), hx, r => own.reg(l, two, b, w, v, x, n, ws, ds, j, f, o, on.reg(Const(x), r), e2),
        r => own.link(l, two, b, w, v, x, n, ws, ds, j, f, o, rel, on.rel(Strip(x, G.Rel()), r), e2))

# LAW: what a site with a fixed place touches is in the zones of the lane
def own(+l: Nat, +two: Nat, +b: Bool, +w: U32, +v: Bool, +i: Sh.Exp, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +j: U32, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +g: Knows(l, two, b, ws), +e: {Me.Exp.eval(i, n, ws, ds) == Some{j} : Maybe<&2, U32>},
  +h: Yes(Own.is(i))) -> Zoned(l, two, b, w, T.Touch{v, 0, j}):
  own.of(l, two, b, w, v, i, n, ws, ds, j, f, o, g, e, on.base(Strip(i, G.Base()), h))

# All touches of a code
# ---------------------

# the sites whose place is not fixed: what the machine works out, and the other buffers
def Left(ss: To.Sites()) -> To.Sites():
  match ss:
    case Nil{}:
      Nil{}
    case Con{+s, +rest}:
      Bool.pick(To.Sites(), Site.own(s), Left(rest), Con{s, Left(rest)})

def Said(+l: Nat, +two: Nat, +b: Bool, +w: U32, +ss: To.Sites(), +t: T.Touch, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers) -> Data:
  Either<&2, &2, Zoned(l, two, b, w, t), To.One.of(Left(ss), t, n, ws, ds)>

def here(s: To.Site, t: T.Touch, +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +g: Knows(l, two, b, ws), +h: Yes(Site.own(s)), e: To.Is(t, s, n, ws, ds)) -> Zoned(l, two, b, w, t):
  match s t e:
    case To.Site{+v, +c, +i} T.Touch{+u, +d, +j} Tuple{Tuple{_, +ec}, +ev}:
      +z = Equal.trans(U32, d, c, 0, ec, Np.eq.of(c, 0, K.and.l(U32.is_eq(c, 0), Own.is(i), h)))
      %Equal.sym(U32, d, 0, z) : Zoned(l, two, b, w, T.Touch{u, _, j})
      own(l, two, b, w, u, i, n, ws, ds, j, f, o, g, ev, K.and.r(U32.is_eq(c, 0), Own.is(i), h))

def said.if(x: Bool, +s: To.Site, +ex: {Site.own(s) == x : Bool}, +rest: To.Sites(), +t: T.Touch, +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +g: Knows(l, two, b, ws),
  e: To.Is(t, s, n, ws, ds)) -> Either<&2, &2, Zoned(l, two, b, w, t), To.One.of(Bool.pick(To.Sites(), x, Left(rest), Con{s, Left(rest)}), t, n, ws, ds)>:
  match x:
    case True{}:
      Inl{here(s, t, l, two, b, w, n, ws, ds, f, o, g, ex, e)}
    case False{}:
      Inr{Inl{e}}

def said.more(x: Bool, +s: To.Site, +rest: To.Sites(), +t: T.Touch, +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, e: Said(l, two, b, w, rest, t, n, ws, ds)) ->
  Either<&2, &2, Zoned(l, two, b, w, t), To.One.of(Bool.pick(To.Sites(), x, Left(rest), Con{s, Left(rest)}), t, n, ws, ds)>:
  match x e:
    case _ Inl{z}:
      Inl{z}
    case True{} Inr{z}:
      Inr{z}
    case False{} Inr{z}:
      Inr{Inr{z}}

def said(ss: To.Sites(), +t: T.Touch, +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +g: Knows(l, two, b, ws), e: To.One.of(ss, t, n, ws, ds)) -> Said(l, two, b, w, ss, t, n, ws, ds):
  match ss e:
    case Nil{} z:
      Empty.absurd(Said(l, two, b, w, Nil{}, t, n, ws, ds), z)
    case Con{+s, +rest} Inl{z}:
      said.if(Site.own(s), s, {==}, rest, t, l, two, b, w, n, ws, ds, f, o, g, z)
    case Con{+s, +rest} Inr{z}:
      said.more(Site.own(s), s, rest, t, l, two, b, w, n, ws, ds, said(rest, t, l, two, b, w, n, ws, ds, f, o, g, z))

# what the code never sets
def Fixed() -> List<&2, U32>:
  [G.Base(), G.Rel(), G.Bank()]

def knows(+l: Nat, +two: Nat, +b: Bool, +vs: List<&2, U32>, +ws: List<&2, U32>, g: Knows(l, two, b, vs), h: To.Kept(Fixed(), vs, ws)) -> Knows(l, two, b, ws):
  match g h:
    case Tuple{g1, Tuple{g2, g3}} Tuple{+h1, Tuple{+h2, Tuple{+h3, _}}}:
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, G.Base(), 0), Me.At(U32, vs, G.Base(), 0), Some{Gr.U(Nat.mul(l, C.Size(two)))}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Base(), 0), Me.At(U32, ws, G.Base(), 0), h1), g1),
        (Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, G.Rel(), 0), Me.At(U32, vs, G.Rel(), 0), Some{Gr.U(Co.Rel(two))}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Rel(), 0), Me.At(U32, ws, G.Rel(), 0), h2), g2),
          Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, G.Bank(), 0), Me.At(U32, vs, G.Bank(), 0), Some{Bit(b)}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Bank(), 0), Me.At(U32, ws, G.Bank(), 0), h3), g3)))

# each touch is in the zones of control of the lane l, or is at one of the sites ss, with variables that know the same as vs
def All.said(ts: T.Touches(), +l: Nat, +two: Nat, +b: Bool, +w: U32, +ss: To.Sites(), +n: U32, +vs: List<&2, U32>) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, rest}:
      K.P2(Either<&2, &2, Zoned(l, two, b, w, t), To.Reached(t, ss, Fixed(), n, vs)>, All.said(rest, l, two, b, w, ss, n, vs))

def all.one(+t: T.Touch, +ss: To.Sites(), +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +vs: List<&2, U32>, +ws: List<&2, U32>, +ds: Mm.Buffers, +k: To.Kept(Fixed(), vs, ws), e: Said(l, two, b, w, ss, t, n, ws, ds)) ->
  Either<&2, &2, Zoned(l, two, b, w, t), To.Reached(t, Left(ss), Fixed(), n, vs)>:
  match e:
    case Inl{z}:
      Inl{z}
    case Inr{z}:
      Inr{(ws, (ds, (k, z)))}

def all.said(ts: T.Touches(), +ss: To.Sites(), +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +vs: List<&2, U32>, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +g: Knows(l, two, b, vs), h: To.All.reached(ts, ss, Fixed(), n, vs)) ->
  All.said(ts, l, two, b, w, Left(ss), n, vs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, +rest} Tuple{Tuple{+ws, Tuple{+ds, Tuple{+k, e}}}, r}:
      (all.one(t, ss, l, two, b, w, n, vs, ws, ds, k, said(ss, t, l, two, b, w, n, ws, ds, f, o, knows(l, two, b, vs, ws, g, k), e)), all.said(rest, ss, l, two, b, w, n, vs, f, o, g, r))

# LAW: all that a code of the lane l touches is in its zones of control, but for the sites that Left names. c: a code after Group.slice, that sets neither the slice, nor the links, nor the
# bank. It needs no run that ends, and it holds for each content of the buffers
def code(+c: Sh.Code, +l: Nat, +two: Nat, +b: Bool, +w: U32, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +f: Fits(two), +o: Yes(Nat.is_lt(l, 64n)), +g: Knows(l, two, b, vs), +h: Yes(To.Code.leaves(c, Fixed()))) ->
  All.said(T.Code.touches(c, n, k, i, vs, m), l, two, b, w, Left(To.Code.sites(c, Nil{})), n, vs):
  all.said(T.Code.touches(c, n, k, i, vs, m), To.Code.sites(c, Nil{}), l, two, b, w, n, vs, f, o, g, To.code(c, Nil{}, n, k, i, Fixed(), vs, vs, m, h, To.kept.all(Fixed(), vs)))
