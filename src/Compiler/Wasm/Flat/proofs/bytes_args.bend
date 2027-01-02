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
import ../../../Code/impl.bend as Cd
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Face/impl.bend as Fc
import ../../../Select/impl.bend as Sl
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/lin.bend as L
import ../../Build/proofs/status_code.bend as Sc
import ../../Build/proofs/status_most.bend as Sm
import ../../../Flat/impl.bend as Fa
import ../../../Flat/proofs/bytes.bend as By
import ./bytes_env.bend as En
import ./bytes_piece.bend as Pi
import ./bytes_ins.bend as In
import ./bytes_fits.bend as Fi
import ./bytes_step.bend as St
import ./bytes_flat.bend as Ft
import ./bytes_state.bend as Sa
import ./bytes_ends.bend as Ed
import ../../../../Shared/proofs/split.bend as Sz
import ../../../../Shared/proofs/arith.bend as A
import ../../../Drive/proofs/terms.bend as Te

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

def has.up(-g: Sl.Gen, +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +b: Nat, +c: Nat, h: Has(g, z, l, t, w, p, s, b), i: K.Yes(Nat.is_le(b, c))) -> Has(g, z, l, t, w, p, s, c):
  (+x, q) = h
  (e, f) = q
  (x, (e, Fi.gen.up(x, z, l, t, w, p, s, b, c, f, i)))

# the prices of a list and of a pair
def List.price(+z: Fi.Cls, +late: Bool, +a: Nat, +b: Nat) -> Nat:
  Nat.add(Fi.add.of2(z), Fi.add.of3(late, z, a, b))

def Pair.price(+z: Fi.Cls, +a: Nat, +b: Nat) -> Nat:
  Nat.add(Fi.add.o2(z), Nat.add(a, b))

def has.con(-g: Sl.Gen, +z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +c: Nat, +x: Nt.Exp, +y: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +hx: En.Near(x, a, l, Fi.Cls.r(z)), +hy: En.Near(y, b, l, Fi.Cls.r(z)), h: Has(g, z, 1n+l, t, w, 0n, s, c)) ->
  Has(Sl.Gen.with(g, 2n, d => St.Pre.ins(St.Pre.cons{x, y}, d)), z, l, t, w, p, s, Nat.add(List.price(z, late, a, b), c)):
  (+i, q) = h
  (e, f) = q
  (Sl.Gen.with(i, 2n, d => St.Pre.ins(St.Pre.cons{x, y}, d)), (Equal.cong(Sl.Gen, Sl.Gen, u => Sl.Gen.with(u, 2n, d => St.Pre.ins(St.Pre.cons{x, y}, d)), i, g, e),
    St.pre.fits(i, St.Pre.cons{x, y}, 2n, z, l, 1n+l, t, w, p, 0n, s, List.price(z, late, a, b), c, f, L.le([l], Nil{}, L.P{L.C{2n}, L.M{32n, L.V{0n}}}, L.m.P(), {==}), j => {==}, j => St.step.cons(z, late, l, t, w, p, x, y, a, b, cs, hx, hy, j))))

def has.tup(-g: Sl.Gen, +z: Fi.Cls, +late: Bool, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +s: Nat, +c: Nat, +u: Bk.Quan, +x: Nt.Exp, +y: Nt.Exp, +a: Nat, +b: Nat, +cs: Fi.Cells(late, l, p), +hx: En.Near(x, a, l, Fi.Cls.r(z)), +hy: En.Near(y, b, l, Fi.Cls.r(z)), h: Has(g, z, 1n+l, t, w, Nat.add(p, 16n), s, c)) ->
  Has(Sl.Gen.with(g, 2n, d => St.Pre.ins(St.Pre.tup{u, x, y}, d)), z, l, t, w, p, s, Nat.add(Pair.price(z, a, b), c)):
  (+i, q) = h
  (e, f) = q
  (Sl.Gen.with(i, 2n, d => St.Pre.ins(St.Pre.tup{u, x, y}, d)), (Equal.cong(Sl.Gen, Sl.Gen, v => Sl.Gen.with(v, 2n, d => St.Pre.ins(St.Pre.tup{u, x, y}, d)), i, g, e),
    St.pre.fits(i, St.Pre.tup{u, x, y}, 2n, z, l, 1n+l, t, w, p, Nat.add(p, 16n), s, Pair.price(z, a, b), c, f, L.le([l], Nil{}, L.P{L.C{2n}, L.M{32n, L.V{0n}}}, L.m.P(), {==}), j => {==}, j => St.step.tup(z, late, l, t, w, p, u, x, y, a, b, cs, hx, hy, j))))

def cells.more(-late: Bool, +l: Nat, +p: Nat, cs: Fi.Cells(late, l, p)) -> Fi.Cells(True{}, 1n+l, Nat.add(p, 16n)):
  (_, h) = cs
  (Unit{}, L.le([p, l], [L.F{L.V{0n}, L.M{24n, L.V{1n}}}], L.P{L.V{0n}, L.C{16n}}, L.M{24n, L.P{L.C{1n}, L.V{1n}}}, (h, {==})))

# Values that stay
# ----------------

# c bytes push the atom a
def Kept(a: Fl.Atom, +c: Nat, +n: Nat, +es: Words(), +l: Nat, +r: Nat) -> Data:
  match a:
    case Fl.Atom.loc{+i}:
      K.P2(En.Lt(i, n), En.Near(En.At(n, es, i), c, l, r))
    case Fl.Atom.imm{v}:
      K.Yes(Nat.is_le(En.Imm(v), c))

def kept.near(a: Fl.Atom, -c: Nat, -n: Nat, -es: Words(), -l: Nat, -r: Nat, h: Kept(a, c, n, es, l, r)) -> En.Near(Ft.Wd(n, es, a), c, l, r):
  match a:
    case Fl.Atom.loc{_}:
      (_, b) = h
      b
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
      ({\{Fl.Atom.loc: i => h2 => En.at.up(i, c, n, es, Nt.Exp.loc{l}, l, 1n+l, r, A.le.next(l), h2); \{Fl.Atom.imm: _ => h2 => h2; \{}}} : @a2: Fl.Atom -> @h2: Kept(a2, c, n, es, l, r) -> Kept(a2, c, 1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, r)}(a, x), olds.up(rest, n, es, l, r, y))

# Constants
# ---------

# a constant that Flat knows as one word has at most 11 bytes
def Most(m: Maybe<&2, Fl.Val>) -> Data:
  match m:
    case Some{v}:
      K.Yes(Nat.is_le(En.Imm(v), 11n))
    case None{}:
      Unit

def flat.most(v: Fl.Val) -> Most(Fc.Val.flat(v)):
  match v:
    case Fl.Val.nat{+n}:
      L.le([Sc.Sleb.room(10n, Em.Hi(Em.Kind.nat(), Em.Flag.data()), U32.from_nat(n))], [L.F{L.V{0n}, L.C{10n}}], L.p.C5(), L.C{11n}, (Sm.sleb.le(10n, Em.Hi(Em.Kind.nat(), Em.Flag.data()), U32.from_nat(n)), {==}))
    case Fl.Val.word{+n, +w}:
      L.le([Sc.Sleb.room(10n, Em.Hi(Em.Kind.word(n), Em.Flag.data()), U32{Sd.Word.resize(n, 32n, w)})], [L.F{L.V{0n}, L.C{10n}}], L.p.C5(), L.C{11n}, (Sm.sleb.le(10n, Em.Hi(Em.Kind.word(n), Em.Flag.data()), U32{Sd.Word.resize(n, 32n, w)}), {==}))
    case Fl.Val.u32{U32{+w}}:
      L.le([Sc.Sleb.room(10n, Em.Hi(Em.Kind.u32(), Em.Flag.data()), U32{w})], [L.F{L.V{0n}, L.C{10n}}], L.p.C5(), L.C{11n}, (Sm.sleb.le(10n, Em.Hi(Em.Kind.u32(), Em.Flag.data()), U32{w}), {==}))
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

def const.most(q: Bk.Quan, +k: List<&2, Word(8n)>, +b: Cd.Val) -> Most(Fc.Lit.const(Te.tup.lab(q, k, b), False{})):
  match q:
    case Bk.Quan.Q0{}:
      Unit{}
    case Bk.Quan.Q1{}:
      Sz.maybe(Fl.Val, Fc.Lit.const(b, True{}), m => Most(Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs)))), Unit{}, vs => flat.most(Fl.Val.pack(k, vs)))
    case Bk.Quan.Q2{}:
      Unit{}

def number.most(+q: Bk.Quan, a: Cd.Val, +b: Cd.Val) -> Most(Fc.Lit.number(Cd.Val.tup{q, a, b})):
  match a:
    case Cd.Val.lab{+k}:
      +t1 = const.most(q, k, b)
      {\{Nt.Special.zero: t1; \{Nt.Special.succ: t1; \{Nt.Special.wnil: t1; \{Nt.Special.wcon: t1; \{Nt.Special.u32: t1; \{Nt.Special.none: Unit{}; \{}}}}}}} : @s2: Nt.Special -> Most(Fc.Lit.number.if(s2, u => Fc.Lit.const(Cd.Val.tup{q, a, b}, False{})))}(Nt.Special.of(k))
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

def r.five(z: Fi.Cls) -> K.Yes(Nat.is_le(Fi.Cls.r(z), 5n)):
  match z:
    case Fi.Cls.small{}:
      {==}
    case Fi.Cls.mid{}:
      {==}
    case Fi.Cls.large{}:
      {==}

# the pair of two words, then the rest
def pair.has(-go: Fl.Atom -> Nat -> Fl.Code, +os: List<&2, Old>, +z: Fi.Cls, +t: U32, +w: Pi.Reg, +s: Nat, +k: Nt.Exp, +nk: Nat, +x: Nat, +q: Bk.Quan, +u: Fl.Atom, +y: Fl.Atom, +c: Nat, +c2: Nat, +n: Nat, +es: Words(), +l: Nat, +p: Nat, +late: Bool,
  hy: Kept(y, c2, n, es, l, Fi.Cls.r(z)), hk: En.Near(k, nk, l, Fi.Cls.r(z)), +cs: Fi.Cells(late, l, p), old: Olds(Con{Old{u, c}, os}, n, es, l, Fi.Cls.r(z)), h: Rest(go, os, z, t, w, s, k, nk, x)) ->
  Has(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, u, y}, go(Fl.Atom.loc{n}, 1n+n)}, Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(c2, Nat.add(Nat.add(38n, Nat.add(Nat.mul(7n, Fi.Cls.r(z)), Nat.mul(4n, Fi.Cls.o(z)))), Nat.add(c, x))), s)):
  (hu, old1) = old
  +r = Fi.Cls.r(z)
  +o = Fi.Cls.o(z)
  +b = Nat.add(Nat.add(1n+r, x), s)
  has.up(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, u, y}, go(Fl.Atom.loc{n}, 1n+n)}, Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Pair.price(z, c, c2), b), Nat.add(Nat.add(c2, Nat.add(Nat.add(38n, Nat.add(Nat.mul(7n, r), Nat.mul(4n, o))), Nat.add(c, x))), s),
    has.tup(Sl.Code.gen(go(Fl.Atom.loc{n}, 1n+n), Sl.Env{1n+n, Con{Nt.Exp.loc{l}, es}}, k, 1n+l), z, late, l, t, w, p, s, b, q, Ft.Wd(n, es, u), Ft.Wd(n, es, y), c, c2, cs, kept.near(u, c, n, es, l, r, hu), kept.near(y, c2, n, es, l, r, hy),
      h(1n+n, Con{Nt.Exp.loc{l}, es}, 1n+l, Nat.add(p, 16n), True{}, Fl.Atom.loc{n}, 1n+r, olds.up(os, n, es, l, r, old1), kept.last(n, es, l, r), En.near.up(k, nk, l, 1n+l, r, A.le.next(l), hk), cells.more(late, l, p, cs))),
    L.le([r, o, c, c2, x, s], Nil{}, L.P{L.P{L.P{L.C{37n}, L.P{L.M{6n, L.V{0n}}, L.M{4n, L.V{1n}}}}, L.P{L.V{2n}, L.V{3n}}}, L.P{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{4n}}, L.V{5n}}}, L.P{L.P{L.V{3n}, L.P{L.P{L.C{38n}, L.P{L.M{7n, L.V{0n}}, L.M{4n, L.V{1n}}}}, L.P{L.V{2n}, L.V{4n}}}}, L.V{5n}}, {==}))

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
      {\{Some: +v2 => most2 => has.up(Sl.Code.gen(go(Fl.Atom.imm{v2}, n), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(11n, x), s), Nat.add(Nat.add(Nat.add(Nat.add(53n, Nat.add(Nat.mul(6n, r), Nat.mul(4n, o))), Nat.add(la, lb)), Nat.add(8n, x)), s), h(n, es, l, p, late, Fl.Atom.imm{v2}, 11n, old, most2, hk, cs), L.le([x, s, r, o, la, lb], Nil{}, L.P{L.P{L.C{11n}, L.V{0n}}, L.V{1n}}, L.P{L.P{L.P{L.P{L.C{53n}, L.P{L.M{6n, L.V{2n}}, L.M{4n, L.V{3n}}}}, L.P{L.V{4n}, L.V{5n}}}, L.P{L.C{8n}, L.V{0n}}}, L.V{1n}}, {==})); \{None: most2 => (+xa = Nat.add(Nat.add(lb, Nat.add(46n, Nat.add(Nat.mul(7n, r), Nat.mul(4n, o)))), x); has.up(Sl.Code.gen(Fa.Lit.code(a, n, u => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, u, y}, go(Fl.Atom.loc{n3}, 1n+n3)})), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(la, Nat.add(8n, xa)), s), Nat.add(Nat.add(Nat.add(Nat.add(53n, Nat.add(Nat.mul(6n, r), Nat.mul(4n, o))), Nat.add(la, lb)), Nat.add(8n, x)), s), lit.at(a, u => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, u, y}, go(Fl.Atom.loc{n3}, 1n+n3)}), os, z, t, w, s, k, nk, xa, n, es, l, p, late, old, hk, cs, +n1 => +es1 => +l1 => +p1 => late1 => +u => +c => old1 => hu => hk1 => cs1 => (+xb = Nat.add(Nat.add(38n, Nat.add(Nat.mul(7n, r), Nat.mul(4n, o))), Nat.add(c, x)); has.up(Sl.Code.gen(Fa.Lit.code(b, n1, y => +n3 => Fl.Code.op{Fl.Op.tup{q, u, y}, go(Fl.Atom.loc{n3}, 1n+n3)}), Sl.Env{n1, es1}, k, l1), z, l1, t, w, p1, s, Nat.add(Nat.add(lb, Nat.add(8n, xb)), s), Nat.add(Nat.add(c, xa), s), lit.at(b, y => +n3 => Fl.Code.op{Fl.Op.tup{q, u, y}, go(Fl.Atom.loc{n3}, 1n+n3)}, Con{Old{u, c}, os}, z, t, w, s, k, nk, xb, n1, es1, l1, p1, late1, (hu, old1), hk1, cs1, n2 => es2 => l2 => p2 => late2 => y => c2 => old2 => hy => hk2 => cs2 => pair.has(go, os, z, t, w, s, k, nk, x, q, u, y, c, c2, n2, es2, l2, p2, late2, hy, hk2, cs2, old2, h)), L.le([lb, r, o, c, x, s], Nil{}, L.P{L.P{L.V{0n}, L.P{L.C{8n}, L.P{L.P{L.C{38n}, L.P{L.M{7n, L.V{1n}}, L.M{4n, L.V{2n}}}}, L.P{L.V{3n}, L.V{4n}}}}}, L.V{5n}}, L.P{L.P{L.V{3n}, L.P{L.P{L.V{0n}, L.P{L.C{46n}, L.P{L.M{7n, L.V{1n}}, L.M{4n, L.V{2n}}}}}, L.V{4n}}}, L.V{5n}}, {==})))), L.le([r, la, lb, o, x, s], [L.F{L.V{0n}, L.C{5n}}], L.P{L.P{L.V{1n}, L.P{L.C{8n}, L.P{L.P{L.V{2n}, L.P{L.C{46n}, L.P{L.M{7n, L.V{0n}}, L.M{4n, L.V{3n}}}}}, L.V{4n}}}}, L.V{5n}}, L.P{L.P{L.P{L.P{L.C{53n}, L.P{L.M{6n, L.V{0n}}, L.M{4n, L.V{3n}}}}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.C{8n}, L.V{4n}}}, L.V{5n}}, (r.five(z), {==})))); \{}}} : @m2: Maybe<&2, Fl.Val> -> @most2: Most(m2) -> Has(Sl.Code.gen(Fa.Lit.or(m2, n, go, go2 => Fa.Lit.code(a, n, u => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, u, y}, go2(Fl.Atom.loc{n3}, 1n+n3)}))), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(Nat.add(Nat.add(53n, Nat.add(Nat.mul(6n, r), Nat.mul(4n, o))), Nat.add(la, lb)), Nat.add(8n, x)), s))}(Fc.Lit.number(v), number.most(q, a, b))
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

# FACT: a constant fits its price. env: By.Code.cost does not look at the environment here
def lit(+v: Cd.Val, +z: Fi.Cls, +late: Bool, +n: Nat, +es: List<&2, Nt.Exp>, +k: Nt.Exp, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +nk: Nat, +kn: List<&2, By.Know>, +s: Nat, +cs: Fi.Cells(late, l, p), +hk: En.Near(k, nk, l, Fi.Cls.r(z))) ->
  Fi.Gen.fits(Sl.Code.gen(Fa.Lit.code(v, n, a => m => Fl.Code.ret{a}), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(By.Code.cost(Cd.Code.lit{v}, Fi.Cls.r(z), Fi.Cls.o(z), kn, nk, late), s)):
  +r = Fi.Cls.r(z)
  +o = Fi.Cls.o(z)
  +g = Sl.Code.gen(Fa.Lit.code(v, n, a => m => Fl.Code.ret{a}), Sl.Env{n, es}, k, l)
  +c = By.Lit.cost(v, r, o)
  +x = Nat.add(13n, Nat.add(Nat.add(r, o), Nat.mul(2n, nk)))
  has.get(g, z, l, t, w, p, s, Nat.add(By.Code.cost(Cd.Code.lit{v}, r, o, kn, nk, late), s), has.up(g, z, l, t, w, p, s, Nat.add(Nat.add(c, Nat.add(8n, x)), s), Nat.add(Nat.add(Nat.add(21n, Nat.add(r, o)), Nat.add(Nat.mul(2n, nk), c)), s),
    lit.at(v, a => m => Fl.Code.ret{a}, Nil{}, z, t, w, s, k, nk, x, n, es, l, p, late, Unit{}, hk, cs, (+r = Fi.Cls.r(z); +o = Fi.Cls.o(z); n => es => l => p => late => a => c => _ => ha => hk => cs => +e = Ft.Wd(n, es, a); +g = {Sl.Gen{Sl.Ins.give(e, k), 0n} : Sl.Gen}; +lt = By.Late(late, r, o); has.up(g, z, l, t, w, p, s, Nat.add(Nat.add(8n, Nat.add(lt, Nat.add(Nat.mul(2n, nk), c))), s), Nat.add(Nat.add(c, Nat.add(13n, Nat.add(Nat.add(r, o), Nat.mul(2n, nk)))), s), has.of(g, z, l, t, w, p, s, Nat.add(Nat.add(8n, Nat.add(lt, Nat.add(Nat.mul(2n, nk), c))), s), Ed.give(z, late, l, t, w, p, s, e, k, c, nk, cs, kept.near(a, c, n, es, l, r, ha), hk)), L.le([lt, r, o, nk, c, s], [L.F{L.V{0n}, L.P{L.C{5n}, L.P{L.V{1n}, L.V{2n}}}}], L.P{L.P{L.C{8n}, L.P{L.V{0n}, L.P{L.M{2n, L.V{3n}}, L.V{4n}}}}, L.V{5n}}, L.P{L.P{L.V{4n}, L.P{L.C{13n}, L.P{L.P{L.V{1n}, L.V{2n}}, L.M{2n, L.V{3n}}}}}, L.V{5n}}, (Ft.late.le(late, r, o), {==}))))),
    L.le([c, r, o, nk, s], Nil{}, L.P{L.P{L.V{0n}, L.P{L.C{8n}, L.P{L.C{13n}, L.P{L.P{L.V{1n}, L.V{2n}}, L.M{2n, L.V{3n}}}}}}, L.V{4n}}, L.P{L.P{L.P{L.C{21n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.M{2n, L.V{3n}}, L.V{0n}}}, L.V{4n}}, {==})))

# The arguments of a call
# -----------------------

# c bytes push all the atoms as
def Sum(as: List<&2, Fl.Atom>, +c: Nat, +n: Nat, +es: Words(), +l: Nat, +r: Nat) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{a, rest}:
      Sigma<&2, &2, Nat, x => Sigma<&2, &2, Nat, y => K.P2(En.Near(Ft.Wd(n, es, a), x, l, r), K.P2(Sum(rest, y, n, es, l, r), K.Yes.of6(x, y, c)))>>

def sum.args(as: List<&2, Cd.Atom>, +env: Fa.Env(), +kn: List<&2, By.Know>, +n: Nat, +es: Words(), +l: Nat, +r: Nat, +st: Sa.Is(env, kn, n, es, l, r)) -> Sum(Fa.Atoms.flat(env, as), By.Args.cost(as, kn, r), n, es, l, r):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +rest}:
      (By.Atom.price(a, kn, r), (By.Args.cost(rest, kn, r), (Sa.atom.near(a, env, kn, n, es, l, r, st), (sum.args(rest, env, kn, n, es, l, r, st),
        L.le([By.Atom.price(a, kn, r), By.Args.cost(rest, kn, r), r], Nil{}, L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.C{7n}, L.M{3n, L.V{2n}}}, L.P{L.V{0n}, L.V{1n}}}, {==})))))

# the same for the live ones alone, when Flat finds them
def Opt(m: Maybe<&2, List<&2, Fl.Atom>>, +c: Nat, +n: Nat, +es: Words(), +l: Nat, +r: Nat) -> Data:
  match m:
    case Some{as}:
      Sum(as, c, n, es, l, r)
    case None{}:
      Unit

def fit.sum(ds: List<&2, Bool>, as: List<&2, Fl.Atom>, +c: Nat, +n: Nat, +es: Words(), +l: Nat, +r: Nat, h: Sum(as, c, n, es, l, r)) -> Opt(Fa.Atoms.fit(ds, as), c, n, es, l, r):
  match ds as:
    case _ Nil{}:
      Unit{}
    case Nil{} Con{_, _}:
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
      +t1 = Fa.Atoms.fit(dr, rest)
      Sz.bool(Sd.Name.is_eq(q, Cd.Name.quan(d)), ok => @o: Opt(t1, y, n, es, l, r) -> Opt(Fa.Atoms.fit.con(ok, a, t1), c, n, es, l, r), Sz.maybe(List<&2, Fl.Atom>, t1, m => @o: Opt(m, y, n, es, l, r) -> Opt(Fa.Atoms.fit.con(True{}, a, m), c, n, es, l, r), o => Unit{}, _ => o => (x, (y, (ha, (o, L.le([x0, y0, c, x, y], [L.f.P2(), L.F{L.P{L.V{3n}, L.V{4n}}, L.V{1n}}], L.P{L.V{3n}, L.V{4n}}, L.V{2n}, (e0, (e, {==})))))))), Sz.maybe(List<&2, Fl.Atom>, t1, m => @o: Opt(m, y, n, es, l, r) -> Opt(Fa.Atoms.fit.con(False{}, a, m), c, n, es, l, r), o => Unit{}, _ => o => Unit{}))(fit.sum(dr, rest, y, n, es, l, r, hr))

def puts.le(as: List<&2, Fl.Atom>, +c: Nat, +n: Nat, +es: Words(), +z: Fi.Cls, +l: Nat, +t: U32, +w: Pi.Reg, +p: Nat, +k: Nt.Exp, +nk: Nat, +xs: Pi.Is(), +g: K.Yes(Fi.Go(z, l, t, w)), +hk: Pi.Cheap(k, nk), h: Sum(as, c, n, es, l, Fi.Cls.r(z))) ->
  K.Yes(Nat.is_le(In.Z(Em.Exp.puts(Sl.Atom.exps.then(Sl.Env{n, es}, as, [k]), Pi.Here(t, w, p), xs)), Nat.add(c, Nat.add(nk, In.Z(xs))))):
  match as:
    case Nil{}:
      K.le.trans(In.Z(Em.Exp.put(k, Pi.Here(t, w, p), xs)), Nat.add(nk, In.Z(xs)), Nat.add(c, Nat.add(nk, In.Z(xs))), Pi.exp.put(k, nk, Pi.Here(t, w, p), xs, hk), L.le.up(c, Nat.add(nk, In.Z(xs))))
    case Con{+a, +rest}:
      (+x, h1) = h
      (+y, h2) = h1
      (ha, h3) = h2
      (hr, e) = h3
      +e0 = Ft.Wd(n, es, a)
      +ps = Em.Exp.puts(Sl.Atom.exps.then(Sl.Env{n, es}, rest, [k]), Pi.Here(t, w, p), xs)
      L.le([In.Z(Em.Exp.put(e0, Pi.Here(t, w, p), ps)), x, In.Z(ps), y, Nat.add(nk, In.Z(xs)), c], [L.f.V2(), L.F{L.V{2n}, L.P{L.V{3n}, L.V{4n}}}, L.F{L.P{L.V{1n}, L.V{3n}}, L.V{5n}}], L.V{0n}, L.P{L.V{5n}, L.V{4n}}, (Pi.exp.put(e0, x, Pi.Here(t, w, p), ps, En.real(e0, x, l, z, l, t, w, g, K.le.refl(l), ha)), (puts.le(rest, y, n, es, z, l, t, w, p, k, nk, xs, g, hk, hr), (e, {==}))))

# The list of the arguments
# -------------------------

# what may come after the list, or a part of it: go takes the list a, of c bytes, after n values
def Goes(go: Fl.Atom -> Nat -> Fl.Code, +env: Fa.Env(), +kn: List<&2, By.Know>, +z: Fi.Cls, +t: U32, +w: Pi.Reg, +s: Nat, +k: Nt.Exp, +nk: Nat, +x: Nat) -> Type:
  @+n: Nat -> @+es: Words() -> @+l: Nat -> @+p: Nat -> @+late: Bool -> @+a: Fl.Atom -> @+c: Nat -> Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)) -> En.Near(Ft.Wd(n, es, a), c, l, Fi.Cls.r(z)) -> En.Near(k, nk, l, Fi.Cls.r(z)) -> Fi.Cells(late, l, p) ->
    Has(Sl.Code.gen(go(a, n), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Fi.add.of3(late, z, c, x), s))

def list.at(as: List<&2, Cd.Atom>, -go: Fl.Atom -> Nat -> Fl.Code, +env: Fa.Env(), +kn: List<&2, By.Know>, +z: Fi.Cls, +t: U32, +w: Pi.Reg, +s: Nat, +k: Nt.Exp, +nk: Nat, +x: Nat, +n: Nat, +es: Words(), +l: Nat, +p: Nat, +late: Bool,
  st: Sa.Is(env, kn, n, es, l, Fi.Cls.r(z)), hk: En.Near(k, nk, l, Fi.Cls.r(z)), cs: Fi.Cells(late, l, p), h: Goes(go, env, kn, z, t, w, s, k, nk, x)) ->
  Has(Sl.Code.gen(Fa.Atoms.list(Fa.Atoms.flat(env, as), n, go), Sl.Env{n, es}, k, l), z, l, t, w, p, s, Nat.add(Nat.add(Fi.Late.r(late, z), Nat.add(8n, Nat.add(By.Args.cost(as, kn, Fi.Cls.r(z)), x))), s)):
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
          +n1 => +es1 => +l1 => +p1 => +late1 => +q => +c => +st1 => hq => hk1 => cs1 => (+r2 = Fi.Cls.r(z); +o2 = Fi.Cls.o(z); +lt2 = By.Late(late1, r2, o2); +pa2 = By.Atom.price(a, kn, r2); +b = Nat.add(Nat.add(0n, Nat.add(1n+r2, x)), s); has.up(Sl.Code.gen(Fl.Code.op{Fl.Op.con{Fa.Atom.flat(env, a), q}, go(Fl.Atom.loc{n1}, 1n+n1)}, Sl.Env{n1, es1}, k, l1), z, l1, t, w, p1, s, Nat.add(List.price(z, late1, pa2, c), b), Nat.add(Nat.add(lt2, Nat.add(c, Nat.add(Nat.add(7n, Nat.mul(3n, r2)), Nat.add(pa2, x)))), s), has.con(Sl.Code.gen(go(Fl.Atom.loc{n1}, 1n+n1), Sl.Env{1n+n1, Con{Nt.Exp.loc{l1}, es1}}, k, 1n+l1), z, late1, l1, t, w, p1, s, b, Ft.wd.flat(n1, es1, env, a), Ft.Wd(n1, es1, q), pa2, c, cs1, Sa.atom.near(a, env, kn, n1, es1, l1, r2, st1), hq, h(1n+n1, Con{Nt.Exp.loc{l1}, es1}, 1n+l1, 0n, False{}, Fl.Atom.loc{n1}, 1n+r2, Sa.word(env, kn, n1, es1, Nt.Exp.loc{l1}, l1, 1n+l1, r2, A.le.next(l1), st1), kept.near(Fl.Atom.loc{n1}, 1n+r2, 1n+n1, Con{Nt.Exp.loc{l1}, es1}, 1n+l1, r2, kept.last(n1, es1, l1, r2)), En.near.up(k, nk, l1, 1n+l1, r2, A.le.next(l1), hk1), ({==}, K.of_zero.of2(l1)))), L.le([r2, lt2, pa2, c, x, s], Nil{}, L.P{L.P{L.P{L.C{6n}, L.M{2n, L.V{0n}}}, L.p.V3()}, L.P{L.P{L.C{0n}, L.P{L.P{L.C{1n}, L.V{0n}}, L.V{4n}}}, L.V{5n}}}, L.P{L.P{L.V{1n}, L.P{L.V{3n}, L.P{L.P{L.C{7n}, L.M{3n, L.V{0n}}}, L.P{L.V{2n}, L.V{4n}}}}}, L.V{5n}}, {==})))),
        L.le([lt, ps, r, pa, x, s], Nil{}, L.P{L.P{L.V{0n}, L.P{L.C{8n}, L.P{L.V{1n}, L.P{L.P{L.C{7n}, L.M{3n, L.V{2n}}}, L.P{L.V{3n}, L.V{4n}}}}}}, L.V{5n}}, L.P{L.P{L.V{0n}, L.P{L.C{8n}, L.P{L.P{L.P{L.C{7n}, L.M{3n, L.V{2n}}}, L.P{L.V{3n}, L.V{1n}}}, L.V{4n}}}}, L.V{5n}}, {==}))
