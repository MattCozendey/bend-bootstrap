# flat: the bounds of constants and of calls
# ==========================================
#
# Flat writes a constant and the list of the arguments of a call with one instruction for each
# pair and each argument, and gives the rest of the code as a function (Fa.Lit.code,
# Fa.Atoms.list).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/lin.bend as Li
import ../../Build/proofs/status_code.bend as Sc
import ../../Build/proofs/status_most.bend as Sm
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ../../../../Compiler/Flat/proofs/bytes_walk.bend as Bw
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ./bytes_step.bend as St
import ./bytes_flat.bend as Ft
import ./bytes_state.bend as Sa
import ./bytes_ends.bend as Ed
import ../../../../Shared/proofs/nums.bend as Nu

def Words() -> Data:
  List<&2, Nt.Exp>

# Codes with a bound
# ------------------

# g has the bound b. The code that a function gives cannot be used twice, so it comes too
def Has(+g: Sl.Gen, +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +b: Nat) -> Data:
  Sigma<&2, &2, Sl.Gen, x => K.P2({x == g : Sl.Gen}, Fi.Gen.fits(x, z, l, t, w, p, s, b))>

def has.of(g: Sl.Gen, -z: Fi.Cls, -l: Nat, -t: U32, -w: Pi.Reg, -p: Nat, -s: Nat, -b: Nat, h: Fi.Gen.fits(g, z, l, t, w, p, s, b)) -> Has(g, z, l, t, w, p, s, b):
  (g, ({==}, h))

def has.get(-g: Sl.Gen, -z: Fi.Cls, -l: Nat, -t: U32, -w: Pi.Reg, -p: Nat, -s: Nat, -b: Nat, h: Has(g, z, l, t, w, p, s, b)) -> Fi.Gen.fits(g, z, l, t, w, p, s, b):
  (_, q) = h
  (e, f) = q
  %e : Fi.Gen.fits(_, z, l, t, w, p, s, b)
  f

def has.up(-g: Sl.Gen, +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +b: Nat, +c: Nat, h: Has(g, z, l, t, w, p, s, b), i: {Nat.is_le(b, c) == True{} : Bool}) -> Has(g, z, l, t, w, p, s, c):
  (+x, q) = h
  (e, f) = q
  (x, (e, Fi.gen.up(x, z, l, t, w, p, s, b, c, f, i)))

# the prices of a list and of a pair
def List.price(+z: Fi.Cls, +late: Bool, +a: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.add(6n, Nat.mul(2n, Fi.Cls.r(z))), Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(a, b)))

def Pair.price(+z: Fi.Cls, +a: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.add(Nu.n37(), Nat.add(Nat.mul(6n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(a, b))

def has.con(-g: Sl.Gen, +z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +c: Nat, +x: Nt.Exp, +y: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +hx: En.Near(x, a, l, Fi.Cls.r(z)), +hy: En.Near(y, b, l, Fi.Cls.r(z)), h: Has(g, z, 1n+l, t, w, 0n, s, c)) ->
  Has(Sl.Gen.with(g, 2n, d => St.Pre.ins(St.Pre.cons{x, y}, d)), z, l, t, w, p, s, Nat.add(List.price(z, late, a, b), c)):
  (+i, q) = h
  (e, f) = q
  (Sl.Gen.with(i, 2n, d => St.Pre.ins(St.Pre.cons{x, y}, d)), (Equal.cong(Sl.Gen, Sl.Gen, u => Sl.Gen.with(u, 2n, d => St.Pre.ins(St.Pre.cons{x, y}, d)), i, g, e),
    St.pre.fits(i, St.Pre.cons{x, y}, 2n, z, l, 1n+l, t, w, p, 0n, s, List.price(z, late, a, b), c, f, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), j => {==}, j => St.step.cons(z, late, l, t, w, p, x, y, a, b, cs, hx, hy, j))))

def has.tup(-g: Sl.Gen, +z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +c: Nat, +u: Bk.Quan, +x: Nt.Exp, +y: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +hx: En.Near(x, a, l, Fi.Cls.r(z)), +hy: En.Near(y, b, l, Fi.Cls.r(z)), h: Has(g, z, 1n+l, t, w, Nat.add(p, Nu.n16()), s, c)) ->
  Has(Sl.Gen.with(g, 2n, d => St.Pre.ins(St.Pre.tup{u, x, y}, d)), z, l, t, w, p, s, Nat.add(Pair.price(z, a, b), c)):
  (+i, q) = h
  (e, f) = q
  (Sl.Gen.with(i, 2n, d => St.Pre.ins(St.Pre.tup{u, x, y}, d)), (Equal.cong(Sl.Gen, Sl.Gen, v => Sl.Gen.with(v, 2n, d => St.Pre.ins(St.Pre.tup{u, x, y}, d)), i, g, e),
    St.pre.fits(i, St.Pre.tup{u, x, y}, 2n, z, l, 1n+l, t, w, p, Nat.add(p, Nu.n16()), s, Pair.price(z, a, b), c, f, Li.lin([l], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, {==}, {==}), j => {==}, j => St.step.tup(z, late, l, t, w, p, u, x, y, a, b, cs, hx, hy, j))))

# new cells: none after a call, and 16 bytes more
def cells.none(+l: Nat) -> Fi.Cells(False{}, l, 0n):
  ({==}, K.le.of_zero(Nat.mul(Nu.n24(), l)))

def cells.more(-late: Bool, +l: Nat, +p: Nat, cs: Fi.Cells(late, l, p)) -> Fi.Cells(True{}, 1n+l, Nat.add(p, Nu.n16())):
  (_, h) = cs
  (Unit{}, Li.lin([p, l], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{Nu.n24(), Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{Nu.n16()}}, Li.Ex.mul{Nu.n24(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (h, {==})))

# Values that stay
# ----------------

# c bytes push the atom a
def Kept(a: Fl.Atom, +c: Nat, +n: Nat, +es: Words(), +l: Nat, +r: Nat) -> Data:
  match a:
    case Fl.Atom.loc{+i}:
      K.P2(En.Lt(i, n), En.Near(Bw.At(n, es, i), c, l, r))
    case Fl.Atom.imm{v}:
      {Nat.is_le(En.Imm(v), c) == True{} : Bool}

def kept.near(a: Fl.Atom, -c: Nat, -n: Nat, -es: Words(), -l: Nat, -r: Nat, h: Kept(a, c, n, es, l, r)) -> En.Near(Ft.Wd(n, es, a), c, l, r):
  match a:
    case Fl.Atom.loc{_}:
      (_, b) = h
      b
    case Fl.Atom.imm{_}:
      h

# with a new local on top
def kept.up(a: Fl.Atom, +c: Nat, +n: Nat, +es: Words(), +l: Nat, +r: Nat, h: Kept(a, c, n, es, l, r)) -> Kept(a, c, 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, r):
  match a:
    case Fl.Atom.loc{+i}:
      En.at.up(i, c, n, es, Nt.Exp.loc{l}, l, 1n+l, r, Sa.next(l), h)
    case Fl.Atom.imm{_}:
      h

def kept.last(+n: Nat, +es: Words(), +l: Nat, +r: Nat) -> Kept(Fl.Atom.loc{n}, 1n+r, 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, r):
  Sa.last(n, es, Nt.Exp.loc{l}, 1n+r, 1n+l, r, En.near.loc(l, r))

type Old is Data:
  Old{a: Fl.Atom, c: Nat}

def Olds(os: List<&2, Old>, +n: Nat, +es: Words(), +l: Nat, +r: Nat) -> Data:
  match os:
    case Nil{}:
      Unit
    case Con{Old{a, c}, rest}:
      K.P2(Kept(a, c, n, es, l, r), Olds(rest, n, es, l, r))

def olds.up(os: List<&2, Old>, +n: Nat, +es: Words(), +l: Nat, +r: Nat, h: Olds(os, n, es, l, r)) -> Olds(os, 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, r):
  match os:
    case Nil{}:
      Unit{}
    case Con{Old{+a, +c}, +rest}:
      (x, y) = h
      (kept.up(a, c, n, es, l, r, x), olds.up(rest, n, es, l, r, y))

# Constants
# ---------

# a constant that Flat knows as one word has at most 11 bytes
def Most(m: Maybe<&2, Fl.Val>) -> Data:
  match m:
    case Some{v}:
      {Nat.is_le(En.Imm(v), 11n) == True{} : Bool}
    case None{}:
      Unit

def flat.most(v: Fl.Val) -> Most(Fc.Val.flat(v)):
  match v:
    case Fl.Val.nat{+n}:
      Li.lin([Sc.Sleb.room(10n, Em.Hi(Em.Kind.nat(), Em.Flag.data()), U32.from_nat(n))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.k{11n}, {==}, (Sm.sleb.le(10n, Em.Hi(Em.Kind.nat(), Em.Flag.data()), U32.from_nat(n)), {==}))
    case Fl.Val.word{+n, +w}:
      Li.lin([Sc.Sleb.room(10n, Em.Hi(Em.Kind.word(n), Em.Flag.data()), U32{Sd.Word.resize(n, Nu.n32(), w)})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.k{11n}, {==}, (Sm.sleb.le(10n, Em.Hi(Em.Kind.word(n), Em.Flag.data()), U32{Sd.Word.resize(n, Nu.n32(), w)}), {==}))
    case Fl.Val.u32{U32{+w}}:
      Li.lin([Sc.Sleb.room(10n, Em.Hi(Em.Kind.u32(), Em.Flag.data()), U32{w})], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{10n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.k{11n}, {==}, (Sm.sleb.le(10n, Em.Hi(Em.Kind.u32(), Em.Flag.data()), U32{w}), {==}))
    case Fl.Val.ctor{_, Fl.Val.nil{}}:
      {==}
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.con{_, _}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      Unit{}
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      Unit{}
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def bind.most(m: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>) -> Most(Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs)))):
  match m:
    case Some{+vs}:
      flat.most(Fl.Val.pack(k, vs))
    case None{}:
      Unit{}

def const.most(q: Bk.Quan, +k: List<&2, Word(8n)>, +b: Cd.Val) -> Most(Fc.Lit.const(Cd.Val.tup{q, Cd.Val.lab{k}, b}, False{})):
  match q:
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q1{}:
      bind.most(Fc.Lit.const(b, True{}), k)
    case Bk.Quan.Q2{}:
      Unit{}

def number.if(s: Nt.Special, +v: Cd.Val, h: Most(Fc.Lit.const(v, False{}))) -> Most(Fc.Lit.number.if(s, u => Fc.Lit.const(v, False{}))):
  match s:
    case Nt.Special.zero{}:
      h
    case Nt.Special.succ{}:
      h
    case Nt.Special.wnil{}:
      h
    case Nt.Special.wcon{}:
      h
    case Nt.Special.u32{}:
      h
    case Nt.Special.none{}:
      Unit{}

def number.most(+q: Bk.Quan, a: Cd.Val, +b: Cd.Val) -> Most(Fc.Lit.number(Cd.Val.tup{q, a, b})):
  match a:
    case Cd.Val.lab{+k}:
      number.if(Nt.Special.of(k), Cd.Val.tup{q, Cd.Val.lab{k}, b}, const.most(q, k, b))
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

# what may come after a constant: go takes the word a, of c bytes, after n values
def Rest(go: Fl.Atom -> Nat -> Fl.Code, +os: List<&2, Old>, +z: Fi.Cls, +t: U32, +w: Pi.Reg, +s: Nat, +k: Nt.Exp, +nk: Nat, +x: Nat) -> Type:
  @+n: Nat -> @+es: Words() -> @+l: Nat -> @+p: Nat -> @+late: Bool -> @+a: Fl.Atom -> @+c: Nat -> Olds(os, n, es, l, Fi.Cls.r(z)) -> Kept(a, c, n, es, l, Fi.Cls.r(z)) -> En.Near(k, nk, l, Fi.Cls.r(z)) -> Fi.Cells(late, l, p) ->
    Has(Sl.Code.gen(go(a, n), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(c, x), s))

def r.five(z: Fi.Cls) -> {Nat.is_le(Fi.Cls.r(z), 5n) == True{} : Bool}:
  match z:
    case Fi.Cls.small{}:
      {==}
    case Fi.Cls.mid{}:
      {==}
    case Fi.Cls.large{}:
      {==}

# a number is one word; else rest makes a pair
def number.or(m: Maybe<&2, Fl.Val>, most: Most(m), -go: Fl.Atom -> Nat -> Fl.Code, -rest: (Fl.Atom -> Nat -> Fl.Code) -> Fl.Code, +os: List<&2, Old>, +z: Fi.Cls, +t: U32, +w: Pi.Reg, +s: Nat, +k: Nt.Exp, +nk: Nat, +x: Nat, +y: Nat, +n: Nat, +es: Words(), +l: Nat, +p: Nat, +late: Bool,
  old: Olds(os, n, es, l, Fi.Cls.r(z)), hk: En.Near(k, nk, l, Fi.Cls.r(z)), cs: Fi.Cells(late, l, p), +room: {Nat.is_le(Nat.add(Nat.add(11n, x), s), y) == True{} : Bool}, h: Rest(go, os, z, t, w, s, k, nk, x),
  pair: Olds(os, n, es, l, Fi.Cls.r(z)) -> En.Near(k, nk, l, Fi.Cls.r(z)) -> Fi.Cells(late, l, p) -> Rest(go, os, z, t, w, s, k, nk, x) -> Has(Sl.Code.gen(rest(go), Sl.Env{n, es}, k, l), z, l, t, w, p, s, y)) ->
  Has(Sl.Code.gen(Fa.Lit.or(m, n, go, rest), Sl.Env{n, es}, k, l), z, l, t, w, p, s, y):
  match m:
    case Some{+v}:
      has.up(Sl.Code.gen(go(Fl.Atom.imm{v}, n), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(11n, x), s), y, h(n, es, l, p, late, Fl.Atom.imm{v}, 11n, old, most, hk, cs), room)
    case None{}:
      pair(old, hk, cs, h)

# the pair of two words, then the rest
def pair.has(-go: Fl.Atom -> Nat -> Fl.Code, +os: List<&2, Old>, +z: Fi.Cls, +t: U32, +w: Pi.Reg, +s: Nat, +k: Nt.Exp, +nk: Nat, +x: Nat, +q: Bk.Quan, +u: Fl.Atom, +y: Fl.Atom, +c: Nat, +c2: Nat, +n: Nat, +es: Words(), +l: Nat, +p: Nat, +late: Bool,
  hy: Kept(y, c2, n, es, l, Fi.Cls.r(z)), hk: En.Near(k, nk, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), old: Olds(Con{Old{u, c}, os}, n, es, l, Fi.Cls.r(z)), h: Rest(go, os, z, t, w, s, k, nk, x)) ->
  Has(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, u, y}, go(Fl.Atom.loc{n}, 1n+n)}, Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(c2, Nat.add(Nat.add(Nu.n38(), Nat.add(Nat.mul(7n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(c, x))), s)):
  (hu, old1) = old
  +r = Fi.Cls.r(z)
  +o = Fi.Cls.o(z)
  +b = Nat.add(Nat.add(1n+r, x), s)
  has.up(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, u, y}, go(Fl.Atom.loc{n}, 1n+n)}, Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Pair.price(z, c, c2), b), Nat.add(Nat.add(c2, Nat.add(Nat.add(Nu.n38(), Nat.add(Nat.mul(7n, r), Nat.mul(4n, o))), Nat.add(c, x))), s),
    has.tup(Sl.Code.gen(go(Fl.Atom.loc{n}, 1n+n), Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), z, late, l, t, w, p, s, b, q, Ft.Wd(n, es, u), Ft.Wd(n, es, y), c, c2, cs, kept.near(u, c, n, es, l, r, hu), kept.near(y, c2, n, es, l, r, hy),
      h(1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, Nat.add(p, Nu.n16()), True{}, Fl.Atom.loc{n}, 1n+r, olds.up(os, n, es, l, r, old1), kept.last(n, es, l, r), En.near.up(k, nk, l, 1n+l, r, Sa.next(l), hk), cells.more(late, l, p, cs))),
    Li.lin([r, o, c, c2, x, s], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n37()}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n38()}, Li.Ex.add{Li.Ex.mul{7n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, {==}, {==}))

def lit.at(v: Cd.Val, -go: Fl.Atom -> Nat -> Fl.Code, +os: List<&2, Old>, +z: Fi.Cls, +t: U32, +w: Pi.Reg, +s: Nat, +k: Nt.Exp, +nk: Nat, +x: Nat, +n: Nat, +es: Words(), +l: Nat, +p: Nat, +late: Bool,
  old: Olds(os, n, es, l, Fi.Cls.r(z)), hk: En.Near(k, nk, l, Fi.Cls.r(z)), cs: Fi.Cells(late, l, p), h: Rest(go, os, z, t, w, s, k, nk, x)) ->
  Has(Sl.Code.gen(Fa.Lit.code(v, n, go), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(By.Lit.cost(v, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(8n, x)), s)):
  match v:
    case Cd.Val.lab{+j}:
      h(n, es, l, p, late, Fl.Atom.imm{Fl.Val.lab{j}}, 8n, old, {==}, hk, cs)
    case Cd.Val.tup{+q, +a, +b}:
      +r = Fi.Cls.r(z)
      +o = Fi.Cls.o(z)
      +la = By.Lit.cost(a, r, o)
      +lb = By.Lit.cost(b, r, o)
      number.or(Fc.Lit.number(Cd.Val.tup{q, a, b}), number.most(q, a, b), go, go2 => Fa.Lit.code(a, n, u => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, u, y}, go2(Fl.Atom.loc{n3}, 1n+n3)})), os, z, t, w, s, k, nk, x,
        Nat.add(Nat.add(Nat.add(Nat.add(Nu.n53(), Nat.add(Nat.mul(6n, r), Nat.mul(4n, o))), Nat.add(la, lb)), Nat.add(8n, x)), s), n, es, l, p, late, old, hk, cs, Li.lin([x, s, r, o, la, lb], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{11n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n53()}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{2n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, {==}, {==}), h,
        old0 => hk0 => cs0 => h0 =>
          +xa = Nat.add(Nat.add(lb, Nat.add(Nu.n46(), Nat.add(Nat.mul(7n, r), Nat.mul(4n, o)))), x)
          has.up(Sl.Code.gen(Fa.Lit.code(a, n, u => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, u, y}, go(Fl.Atom.loc{n3}, 1n+n3)})), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(la, Nat.add(8n, xa)), s), Nat.add(Nat.add(Nat.add(Nat.add(Nu.n53(), Nat.add(Nat.mul(6n, r), Nat.mul(4n, o))), Nat.add(la, lb)), Nat.add(8n, x)), s),
            lit.at(a, u => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, u, y}, go(Fl.Atom.loc{n3}, 1n+n3)}), os, z, t, w, s, k, nk, xa, n, es, l, p, late, old0, hk0, cs0,
              +n1 => +es1 => +l1 => +p1 => +late1 => +u => +c => old1 => hu => hk1 => cs1 =>
                +xb = Nat.add(Nat.add(Nu.n38(), Nat.add(Nat.mul(7n, r), Nat.mul(4n, o))), Nat.add(c, x))
                has.up(Sl.Code.gen(Fa.Lit.code(b, n1, y => +n3 => Fl.Code.op{Fl.Op.tup{q, u, y}, go(Fl.Atom.loc{n3}, 1n+n3)}), Sl.Env{n1, es1}, k, l1), z, l1, t, w, p1, s, Nat.add(Nat.add(lb, Nat.add(8n, xb)), s), Nat.add(Nat.add(c, xa), s),
                  lit.at(b, y => +n3 => Fl.Code.op{Fl.Op.tup{q, u, y}, go(Fl.Atom.loc{n3}, 1n+n3)}, Con{Old{u, c}, os}, z, t, w, s, k, nk, xb, n1, es1, l1, p1, late1, (hu, old1), hk1, cs1,
                    +n2 => +es2 => +l2 => +p2 => +late2 => +y => +c2 => old2 => hy => hk2 => +cs2 =>
                      pair.has(go, os, z, t, w, s, k, nk, x, q, u, y, c, c2, n2, es2, l2, p2, late2, hy, hk2, cs2, old2, h0)),
                  Li.lin([lb, r, o, c, x, s], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n38()}, Li.Ex.add{Li.Ex.mul{7n, Li.Ex.v{1n}}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.add{Li.Ex.mul{7n, Li.Ex.v{1n}}, Li.Ex.mul{4n, Li.Ex.v{2n}}}}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==}, {==}))),
            Li.lin([r, la, lb, o, x, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{Nu.n46()}, Li.Ex.add{Li.Ex.mul{7n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n53()}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.v{0n}}, Li.Ex.mul{4n, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}, {==}, (r.five(z), {==}))))
    case Cd.Val.rfl{}:
      h(n, es, l, p, late, Fl.Atom.imm{Fl.Val.rfl{}}, 8n, old, {==}, hk, cs)
    case Cd.Val.opq{}:
      h(n, es, l, p, late, Fl.Atom.imm{Fl.Val.rfl{}}, 8n, old, {==}, hk, cs)
    case Cd.Val.fun{_, _, _}:
      h(n, es, l, p, late, Fl.Atom.imm{Fl.Val.rfl{}}, 8n, old, {==}, hk, cs)
    case Cd.Val.exp{_, _}:
      h(n, es, l, p, late, Fl.Atom.imm{Fl.Val.rfl{}}, 8n, old, {==}, hk, cs)
    case Cd.Val.pap{_, _, _}:
      h(n, es, l, p, late, Fl.Atom.imm{Fl.Val.rfl{}}, 8n, old, {==}, hk, cs)
    case Cd.Val.nil{}:
      h(n, es, l, p, late, Fl.Atom.imm{Fl.Val.rfl{}}, 8n, old, {==}, hk, cs)
    case Cd.Val.con{_, _}:
      h(n, es, l, p, late, Fl.Atom.imm{Fl.Val.rfl{}}, 8n, old, {==}, hk, cs)

# at the end the word is given back
def give.rest(+z: Fi.Cls, +t: U32, +w: Pi.Reg, +s: Nat, +k: Nt.Exp, +nk: Nat) -> Rest(a => m => Fl.Code.ret{a}, Nil{}, z, t, w, s, k, nk, Nat.add(13n, Nat.add(Nat.add(Fi.Cls.r(z), Fi.Cls.o(z)), Nat.mul(2n, nk)))):
  +r = Fi.Cls.r(z)
  +o = Fi.Cls.o(z)
  +n => +es => +l => +p => +late => +a => +c => _ => ha => hk => cs =>
    +e = Ft.Wd(n, es, a)
    +g = {Sl.Gen{Sl.Ins.give(e, k), 0n} : Sl.Gen}
    +lt = By.Late(late, r, o)
    has.up(g, z, l, t, w, p, s, Nat.add(Nat.add(8n, Nat.add(lt, Nat.add(Nat.mul(2n, nk), c))), s), Nat.add(Nat.add(c, Nat.add(13n, Nat.add(Nat.add(r, o), Nat.mul(2n, nk)))), s),
      has.of(g, z, l, t, w, p, s, Nat.add(Nat.add(8n, Nat.add(lt, Nat.add(Nat.mul(2n, nk), c))), s), Ed.give(z, late, l, t, w, p, s, e, k, c, nk, cs, kept.near(a, c, n, es, l, r, ha), hk)),
      Li.lin([lt, r, o, nk, c, s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.mul{2n, Li.Ex.v{3n}}}}}, Li.Ex.v{5n}}, {==}, (Ft.late.le(late, r, o), {==})))

# FACT: a constant fits its price. env: By.Code.cost does not look at the environment here
def lit(+v: Cd.Val, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +kn: List<&2, By.Know>, +s: Nat, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Code.gen(Fa.Lit.code(v, n, a => m => Fl.Code.ret{a}), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(By.Code.cost(Cd.Code.lit{v}, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), s)):
  +r = Fi.Cls.r(z)
  +o = Fi.Cls.o(z)
  +g = Sl.Code.gen(Fa.Lit.code(v, n, a => m => Fl.Code.ret{a}), Sl.Env{n, es}, k, l)
  +c = By.Lit.cost(v, r, o)
  +x = Nat.add(13n, Nat.add(Nat.add(r, o), Nat.mul(2n, nk)))
  has.get(g, z, l, t, w, p, s, Nat.add(By.Code.cost(Cd.Code.lit{v}, r, o, kn, nk, late), s), has.up(g, z, l, t, w, p, s, Nat.add(Nat.add(c, Nat.add(8n, x)), s), Nat.add(Nat.add(Nat.add(Nu.n21(), Nat.add(r, o)), Nat.add(Nat.mul(2n, nk), c)), s),
    lit.at(v, a => m => Fl.Code.ret{a}, Nil{}, z, t, w, s, k, nk, x, n, es, l, p, late, Unit{}, hk, cs, give.rest(z, t, w, s, k, nk)),
    Li.lin([c, r, o, nk, s], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.mul{2n, Li.Ex.v{3n}}}}}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{Nu.n21()}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.v{0n}}}, Li.Ex.v{4n}}, {==}, {==})))

# The arguments of a call
# -----------------------

# c bytes push all the atoms as
def Sum(as: List<&2, Fl.Atom>, +c: Nat, +n: Nat, +es: Words(), +l: Nat, +r: Nat) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{a, rest}:
      Sigma<&2, &2, Nat, x => Sigma<&2, &2, Nat, y => K.P2(En.Near(Ft.Wd(n, es, a), x, l, r), K.P2(Sum(rest, y, n, es, l, r), {Nat.is_le(Nat.add(x, y), c) == True{} : Bool}))>>

def sum.args(as: List<&2, Cd.Atom>, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: Words(), +l: Nat, +r: Nat, +st: Sa.Is(env, kn, n, es, l, r)) -> Sum(Fa.Atoms.flat(env, as), By.Args.cost(as, kn, r), n, es, l, r):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +rest}:
      (By.Atom.price(a, kn, r), (By.Args.cost(rest, kn, r), (Sa.atom.near(a, env, kn, n, es, l, r, st), (sum.args(rest, env, kn, n, es, l, r, st),
        Li.lin([By.Atom.price(a, kn, r), By.Args.cost(rest, kn, r), r], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.mul{3n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, {==}, {==})))))

# the same for the live ones alone, when Flat finds them
def Opt(m: Maybe<&2, List<&2, Fl.Atom>>, +c: Nat, +n: Nat, +es: Words(), +l: Nat, +r: Nat) -> Data:
  match m:
    case Some{as}:
      Sum(as, c, n, es, l, r)
    case None{}:
      Unit

def fit.con(ok: Bool, m: Maybe<&2, List<&2, Fl.Atom>>, +a: Fl.Atom, +x: Nat, +y: Nat, +c: Nat, +n: Nat, +es: Words(), +l: Nat, +r: Nat, h: En.Near(Ft.Wd(n, es, a), x, l, r), o: Opt(m, y, n, es, l, r), e: {Nat.is_le(Nat.add(x, y), c) == True{} : Bool}) -> Opt(Fa.Atoms.fit.con(ok, a, m), c, n, es, l, r):
  match ok m:
    case True{} Some{_}:
      (x, (y, (h, (o, e))))
    case True{} None{}:
      Unit{}
    case False{} Some{_}:
      Unit{}
    case False{} None{}:
      Unit{}

def fit.sum(ds: List<&2, Bool>, as: List<&2, Fl.Atom>, +c: Nat, +n: Nat, +es: Words(), +l: Nat, +r: Nat, h: Sum(as, c, n, es, l, r)) -> Opt(Fa.Atoms.fit(ds, as), c, n, es, l, r):
  match ds as:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{_, _}:
      Unit{}
    case Con{_, _} Nil{}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.loc{_}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.rfl{}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.opq{}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.nil{}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.odd{_}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.tup{_, _, _}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.fun{_, _}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.exp{_, _}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.con{_, _}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.ctor{_, _}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.nat{_}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.u32{_}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.word{_, _}}, _}:
      Unit{}
    case Con{_, _} Con{Fl.Atom.imm{Fl.Val.lab{_}}, Nil{}}:
      Unit{}
    case Con{+d, +dr} Con{Fl.Atom.imm{Fl.Val.lab{+q}}, Con{+a, +rest}}:
      (+x0, h1) = h
      (+y0, h2) = h1
      (_, h3) = h2
      (h4, e0) = h3
      (+x, h5) = h4
      (+y, h6) = h5
      (ha, h7) = h6
      (hr, e) = h7
      fit.con(Sd.Name.is_eq(q, Cd.Name.quan(d)), Fa.Atoms.fit(dr, rest), a, x, y, c, n, es, l, r, ha, fit.sum(dr, rest, y, n, es, l, r, hr), Li.lin([x0, y0, c, x, y], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{2n}, {==}, (e0, (e, {==}))))

# so are the bytes of all the words, with the frame k
def one.more(+a: Nat, +b: Nat, +x: Nat, +y: Nat, +c: Nat, +m: Nat, h: {Nat.is_le(a, Nat.add(x, b)) == True{} : Bool}, i: {Nat.is_le(b, Nat.add(y, m)) == True{} : Bool}, e: {Nat.is_le(Nat.add(x, y), c) == True{} : Bool}) -> {Nat.is_le(a, Nat.add(c, m)) == True{} : Bool}:
  Li.lin([a, x, b, y, m, c], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, Li.Ex.v{5n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{4n}}, {==}, (h, (i, (e, {==}))))

def puts.le(as: List<&2, Fl.Atom>, +c: Nat, +n: Nat, +es: Words(), +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: Nt.Exp, +nk: Nat, +xs: Pi.Is(), +g: Fi.Ok(Fi.Go(z, l, t, w)), +hk: Pi.Cheap(k, nk), h: Sum(as, c, n, es, l, Fi.Cls.r(z))) ->
  {Nat.is_le(In.Z(Em.Exp.puts(Sl.Atom.exps.then(Sl.Env{n, es}, as, [k]), Pi.Here(t, w, p), xs)), Nat.add(c, Nat.add(nk, In.Z(xs)))) == True{} : Bool}:
  match as:
    case Nil{}:
      K.le.trans(In.Z(Em.Exp.put(k, Pi.Here(t, w, p), xs)), Nat.add(nk, In.Z(xs)), Nat.add(c, Nat.add(nk, In.Z(xs))), Pi.exp.put(k, nk, Pi.Here(t, w, p), xs, hk), Sa.more.i(c, Nat.add(nk, In.Z(xs))))
    case Con{+a, +rest}:
      (+x, h1) = h
      (+y, h2) = h1
      (ha, h3) = h2
      (hr, e) = h3
      +e0 = Ft.Wd(n, es, a)
      +ps = Em.Exp.puts(Sl.Atom.exps.then(Sl.Env{n, es}, rest, [k]), Pi.Here(t, w, p), xs)
      one.more(In.Z(Em.Exp.put(e0, Pi.Here(t, w, p), ps)), In.Z(ps), x, y, c, Nat.add(nk, In.Z(xs)), Pi.exp.put(e0, x, Pi.Here(t, w, p), ps, En.real(e0, x, l, z, l, t, w, g, K.le.refl(l), ha)), puts.le(rest, y, n, es, z, l, t, w, p, k, nk, xs, g, hk, hr), e)

def jump.sum(+a: Nat, +b: Nat, +lt: Nat, +c: Nat, +nk: Nat, h: {Nat.is_le(a, Nat.add(lt, b)) == True{} : Bool}, i: {Nat.is_le(b, Nat.add(c, Nat.add(nk, 5n))) == True{} : Bool}) -> {Nat.is_le(a, Nat.add(5n, Nat.add(lt, Nat.add(c, nk)))) == True{} : Bool}:
  Li.lin([a, lt, b, c, nk], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{5n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==}, (h, (i, {==})))

def jump.le(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +j: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +c: Nat, +n: Nat, +es: Words(), +k: Nt.Exp, +nk: Nat, cx: In.Ctx(Fi.Cls.r(z), Fi.Cls.o(z), late, t, w, p), +g: Fi.Ok(Fi.Go(z, l, t, w)), hk: En.Near(k, nk, l, Fi.Cls.r(z)), h: Sum(as, c, n, es, l, Fi.Cls.r(z))) ->
  {Nat.is_le(In.Z(Em.Ins.put(Nt.Ins.jump{Nt.Fn.call(j), Sl.Atom.exps.then(Sl.Env{n, es}, as, [k])}, U32.from_nat(l), Pi.Here(t, w, p))), Nat.add(5n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(c, nk)))) == True{} : Bool}:
  (_, c1) = cx
  (reg, c2) = c1
  (some, pend) = c2
  +xs = {Con{Em.Instr.jump{Nt.Fn.call(j)}, Nil{}} : Pi.Is()}
  +ps = Em.Exp.puts(Sl.Atom.exps.then(Sl.Env{n, es}, as, [k]), Pi.Here(t, w, p), xs)
  jump.sum(In.Z(Em.Hp.save(Pi.Reg.hp(w, p), ps)), In.Z(ps), By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), c, nk, Pi.save.put(w, Fi.Cls.r(z), Fi.Cls.o(z), late, p, ps, reg, some, pend),
    puts.le(as, c, n, es, z, l, t, w, p, k, nk, xs, g, En.real(k, nk, l, z, l, t, w, g, K.le.refl(l), hk), h))

# a jump with the live arguments
def jumps(+z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +j: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +c: Nat, +n: Nat, +es: Words(), +k: Nt.Exp, +nk: Nat, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z)), +h: Sum(as, c, n, es, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Gen{Nt.Ins.jump{Nt.Fn.call(j), Sl.Atom.exps.then(Sl.Env{n, es}, as, [k])}, 0n}, z, l, t, w, p, s, Nat.add(Nat.add(5n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(c, nk))), s)):
  Fi.end.fits(Nt.Ins.jump{Nt.Fn.call(j), Sl.Atom.exps.then(Sl.Env{n, es}, as, [k])}, z, l, t, w, p, s, Nat.add(5n, Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(c, nk))), {==},
    +g => jump.le(z, late, l, t, w, p, j, as, c, n, es, k, nk, Fi.ctx(z, late, l, l, t, w, p, g, K.le.refl(l), cs), g, hk, h))

# The list of the arguments
# -------------------------

# what may come after the list, or a part of it: go takes the list a, of c bytes, after n values
def Goes(go: Fl.Atom -> Nat -> Fl.Code, +env: Fa.Env(), +kn: List<&2, By.Know>, +z: Fi.Cls, +t: U32, +w: Pi.Reg, +s: Nat, +k: Nt.Exp, +nk: Nat, +x: Nat) -> Type:
  @+n: Nat -> @+es: Words() -> @+l: Nat -> @+p: Nat -> @+late: Bool -> @+a: Fl.Atom -> @+c: Nat -> Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)) -> En.Near(Ft.Wd(n, es, a), c, l, Fi.Cls.r(z)) -> En.Near(k, nk, l, Fi.Cls.r(z)) -> Fi.Cells(late, l, p) ->
    Has(Sl.Code.gen(go(a, n), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(c, x)), s))

# one argument more, in front of the list q
def cons.has(-go: Fl.Atom -> Nat -> Fl.Code, +env: Fa.Env(), +kn: List<&2, By.Know>, +z: Fi.Cls, +t: U32, +w: Pi.Reg, +s: Nat, +k: Nt.Exp, +nk: Nat, +x: Nat, +a: Cd.Atom, +q: Fl.Atom, +c: Nat, +n: Nat, +es: Words(), +l: Nat, +p: Nat, +late: Bool,
  +st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), hq: En.Near(Ft.Wd(n, es, q), c, l, Fi.Cls.r(z)), hk: En.Near(k, nk, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), h: Goes(go, env, kn, z, t, w, s, k, nk, x)) ->
  Has(Sl.Code.gen(Fl.Code.op{Fl.Op.con{Fa.Atom.flat(env, a), q}, go(Fl.Atom.loc{n}, 1n+n)}, Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(c, Nat.add(Nat.add(7n, Nat.mul(3n, Fi.Cls.r(z))), Nat.add(By.Atom.price(a, kn, Fi.Cls.r(z)), x)))), s)):
  +r = Fi.Cls.r(z)
  +o = Fi.Cls.o(z)
  +lt = By.Late(late, r, o)
  +pa = By.Atom.price(a, kn, r)
  +b = Nat.add(Nat.add(0n, Nat.add(1n+r, x)), s)
  has.up(Sl.Code.gen(Fl.Code.op{Fl.Op.con{Fa.Atom.flat(env, a), q}, go(Fl.Atom.loc{n}, 1n+n)}, Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(List.price(z, late, pa, c), b), Nat.add(Nat.add(lt, Nat.add(c, Nat.add(Nat.add(7n, Nat.mul(3n, r)), Nat.add(pa, x)))), s),
    has.con(Sl.Code.gen(go(Fl.Atom.loc{n}, 1n+n), Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), z, late, l, t, w, p, s, b, Ft.Wd(n, es, Fa.Atom.flat(env, a)), Ft.Wd(n, es, q), pa, c, cs, Sa.atom.near(a, env, kn, n, es, l, r, st), hq,
      h(1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, 0n, False{}, Fl.Atom.loc{n}, 1n+r, Sa.word(env, kn, n, es, Nt.Exp.loc{l}, l, 1n+l, r, Sa.next(l), st), kept.near(Fl.Atom.loc{n}, 1n+r, 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, r, kept.last(n, es, l, r)), En.near.up(k, nk, l, 1n+l, r, Sa.next(l), hk), cells.none(1n+l))),
    Li.lin([r, lt, pa, c, x, s], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{6n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.mul{3n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}}, Li.Ex.v{5n}}, {==}, {==}))

def list.at(as: List<&2, Cd.Atom>, -go: Fl.Atom -> Nat -> Fl.Code, +env: Fa.Env(), +kn: List<&2, By.Know>, +z: Fi.Cls, +t: U32, +w: Pi.Reg, +s: Nat, +k: Nt.Exp, +nk: Nat, +x: Nat, +n: Nat, +es: Words(), +l: Nat, +p: Nat, +late: Bool,
  st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), hk: En.Near(k, nk, l, Fi.Cls.r(z)), cs: Fi.Cells(late, l, p), h: Goes(go, env, kn, z, t, w, s, k, nk, x)) ->
  Has(Sl.Code.gen(Fa.Atoms.list(Fa.Atoms.flat(env, as), n, go), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z)), Nat.add(8n, Nat.add(By.Args.cost(as, kn, Fi.Cls.r(z)), x))), s)):
  match as:
    case Nil{}:
      h(n, es, l, p, late, Fl.Atom.imm{Fl.Val.nil{}}, 8n, st, {==}, hk, cs)
    case Con{+a, +rest}:
      +r = Fi.Cls.r(z)
      +o = Fi.Cls.o(z)
      +lt = By.Late(late, r, o)
      +pa = By.Atom.price(a, kn, r)
      +ps = By.Args.cost(rest, kn, r)
      +y = Nat.add(Nat.add(7n, Nat.mul(3n, r)), Nat.add(pa, x))
      has.up(Sl.Code.gen(Fa.Atoms.list(Fa.Atoms.flat(env, rest), n, q => +m => Fl.Code.op{Fl.Op.con{Fa.Atom.flat(env, a), q}, go(Fl.Atom.loc{m}, 1n+m)}), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(lt, Nat.add(8n, Nat.add(ps, y))), s), Nat.add(Nat.add(lt, Nat.add(8n, Nat.add(Nat.add(Nat.add(7n, Nat.mul(3n, r)), Nat.add(pa, ps)), x))), s),
        list.at(rest, q => +m => Fl.Code.op{Fl.Op.con{Fa.Atom.flat(env, a), q}, go(Fl.Atom.loc{m}, 1n+m)}, env, kn, z, t, w, s, k, nk, y, n, es, l, p, late, st, hk, cs,
          +n1 => +es1 => +l1 => +p1 => +late1 => +q => +c => st1 => hq => hk1 => cs1 => cons.has(go, env, kn, z, t, w, s, k, nk, x, a, q, c, n1, es1, l1, p1, late1, st1, hq, hk1, cs1, h)),
        Li.lin([lt, ps, r, pa, x, s], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.mul{3n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.mul{3n, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}}}}, Li.Ex.v{5n}}, {==}, {==}))

# at the end comes the call of the tree function
def tree.goes(+j: List<&2, Word(8n)>, +env: Fa.Env(), +kn: List<&2, By.Know>, +z: Fi.Cls, +t: U32, +w: Pi.Reg, +s: Nat, +k: Nt.Exp, +nk: Nat) -> Goes(a => m => Fl.Code.jump{Nt.Fn.tree(j), [a]}, env, kn, z, t, w, s, k, nk, Nat.add(5n, nk)):
  +n => +es => +l => +p => +late => +a => +c => _ => ha => hk => cs =>
    +lt = By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))
    +g = {Sl.Gen{Nt.Ins.jump{Nt.Fn.tree(j), [Ft.Wd(n, es, a), k]}, 0n} : Sl.Gen}
    has.up(g, z, l, t, w, p, s, Nat.add(Nat.add(5n, Nat.add(lt, Nat.add(c, nk))), s), Nat.add(Nat.add(lt, Nat.add(c, Nat.add(5n, nk))), s),
      has.of(g, z, l, t, w, p, s, Nat.add(Nat.add(5n, Nat.add(lt, Nat.add(c, nk))), s), Ed.jump1(z, late, l, t, w, p, s, Nt.Side.tree{}, j, 0n, Ft.Wd(n, es, a), k, c, nk, cs, ha, hk)),
      Li.lin([lt, c, nk, s], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, {==}, {==}))

def call.by(m: Maybe<&2, List<&2, Fl.Atom>>, +j: List<&2, Word(8n)>, +as: List<&2, Cd.Atom>, +env: Fa.Env(), +kn: List<&2, By.Know>, +z: Fi.Cls, +late: Bool, +n: Nat, +es: Words(), +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +s: Nat,
  opt: Opt(m, By.Args.cost(as, kn, Fi.Cls.r(z)), n, es, l, Fi.Cls.r(z)), st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), cs: Fi.Cells(late, l, p), hk: En.Near(k, nk, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Code.gen(Fa.Call.code(m, j, Fa.Atoms.flat(env, as), n), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(By.Code.cost(Cd.Code.call{j, as}, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), s)):
  match m:
    case Some{+xs}:
      +lt = By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))
      +ps = By.Args.cost(as, kn, Fi.Cls.r(z))
      Fi.gen.up(Sl.Gen{Nt.Ins.jump{Nt.Fn.call(j), Sl.Atom.exps.then(Sl.Env{n, es}, xs, [k])}, 0n}, z, l, t, w, p, s, Nat.add(Nat.add(5n, Nat.add(lt, Nat.add(ps, nk))), s), Nat.add(Nat.add(13n, Nat.add(lt, Nat.add(nk, ps))), s),
        jumps(z, late, l, t, w, p, s, j, xs, ps, n, es, k, nk, cs, hk, opt), Li.lin([lt, ps, nk, s], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}}, Li.Ex.v{3n}}, {==}, {==}))
    case None{}:
      +lt = By.Late(late, Fi.Cls.r(z), Fi.Cls.o(z))
      +ps = By.Args.cost(as, kn, Fi.Cls.r(z))
      +g = Sl.Code.gen(Fa.Atoms.list(Fa.Atoms.flat(env, as), n, a => m1 => Fl.Code.jump{Nt.Fn.tree(j), [a]}), Sl.Env{n, es}, k, l)
      has.get(g, z, l, t, w, p, s, Nat.add(Nat.add(13n, Nat.add(lt, Nat.add(nk, ps))), s), has.up(g, z, l, t, w, p, s, Nat.add(Nat.add(lt, Nat.add(8n, Nat.add(ps, Nat.add(5n, nk)))), s), Nat.add(Nat.add(13n, Nat.add(lt, Nat.add(nk, ps))), s),
        list.at(as, a => m1 => Fl.Code.jump{Nt.Fn.tree(j), [a]}, env, kn, z, t, w, s, k, nk, Nat.add(5n, nk), n, es, l, p, late, st, hk, cs, tree.goes(j, env, kn, z, t, w, s, k, nk)),
        Li.lin([lt, ps, nk, s], Nil{}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{2n}}}}}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}}, Li.Ex.v{3n}}, {==}, {==})))

# FACT: so does a call, with its list of arguments or with the live ones alone
def call(+j: List<&2, Word(8n)>, +as: List<&2, Cd.Atom>, +o: Fa.Place, +env: Fa.Env(), +kn: List<&2, By.Know>, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +s: Nat,
  +st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Code.gen(Fa.Call.code(Fa.Atoms.fit(Fa.Place.args(o, j), Fa.Atoms.flat(env, as)), j, Fa.Atoms.flat(env, as), n), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(By.Code.cost(Cd.Code.call{j, as}, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), s)):
  call.by(Fa.Atoms.fit(Fa.Place.args(o, j), Fa.Atoms.flat(env, as)), j, as, env, kn, z, late, n, es, k, l, t, w, p, nk, s,
    fit.sum(Fa.Place.args(o, j), Fa.Atoms.flat(env, as), By.Args.cost(as, kn, Fi.Cls.r(z)), n, es, l, Fi.Cls.r(z), sum.args(as, env, kn, n, es, l, Fi.Cls.r(z), st)), st, cs, hk)
