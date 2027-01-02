# Calls: arithmetic
# =================
#
# What the optimizer knows of a def that is arithmetic (Fc.Arith) comes from the
# primitive that Prims recognizes. The laws of Prims say what Eval gives for a call on
# numbers. calls.bend brings this to K, and here is that it is what the optimizer
# computes (Does.val).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/bytes.bend as By
import ../../Native/impl.bend as Nt
import ../../Prims/spec.bend as Ps
import ../../Face/impl.bend as Fc
import ./den.bend as D
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/order.bend as Zorder
import ./terms.bend as Te

# Numbers as terms
# ----------------

# LT{}, EQ{} and GT{} in K

def Cmp.val(c: Cmp) -> Cd.Val:
  D.K.ctor(Ps.Name.cmp(c), Cd.Val.nil{})

# the pair of two values
def Pair.of(+a: Cd.Val, +b: Cd.Val) -> Cd.Val:
  D.K.ctor(Nt.Name.tuple(), Te.con.con(a, b))

def of.nat(+a: Nat, +m: Nat) -> Cd.Val:
  Pair.of(D.K.nat(Nat.div(a, 1n+m)), D.K.nat(Nat.mod(a, 1n+m)))


def n(a: Nat) -> Nt.Number:
  Nt.Number.nat{a}

def val.nat(n: Nat) -> {Sp.Val.of(Ps.T.nat(n)) == D.K.nat(n) : Cd.Val}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Cd.Val, Cd.Val, z => D.K.ctor(Nt.Name.succ(), D.K.one(z)), Sp.Val.of(Ps.T.nat(p)), D.K.nat(p), val.nat(p))

def val.bool(b: Bool) -> {Sp.Val.of(Ps.T.bool(b)) == D.K.bool(b) : Cd.Val}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def val.cmp(c: Cmp) -> {Sp.Val.of(Ps.T.cmp(c)) == Cmp.val(c) : Cd.Val}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def val.both(+a: Nat, +b: Nat) -> {Sp.Val.of(Ps.T.both(Ps.T.nat(a), Ps.T.nat(b))) == Pair.of(D.K.nat(a), D.K.nat(b)) : Cd.Val}:
  -t1 = Sp.Val.of(Ps.T.both(Ps.T.nat(a), Ps.T.nat(b)))
  %val.nat(a) : {t1 == Pair.of(_, D.K.nat(b)) : Cd.Val}
  %val.nat(b) : {t1 == Pair.of(Sp.Val.of(Ps.T.nat(a)), _) : Cd.Val}
  {==}

def val.word(n: Nat, w: Word(n)) -> {Sp.Val.of(Ps.T.word(n, w)) == D.K.word(n, w) : Cd.Val}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          %val.bool(b) : {Sp.Val.of(Ps.T.word(1n+p, w)) == D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{_, D.K.one(D.K.word(p, t))}) : Cd.Val}
          %val.word(p, t) : {Sp.Val.of(Ps.T.word(1n+p, w)) == D.K.ctor(Pg.Program.name.wcon(), Cd.Val.con{Sp.Val.of(Ps.T.bool(b)), D.K.one(_)}) : Cd.Val}
          {==}

def val.u32(x: U32) -> {Sp.Val.of(Ps.T.u32(x)) == D.K.u32(x) : Cd.Val}:
  match x:
    case U32{+w}:
      Equal.cong(Cd.Val, Cd.Val, z => D.K.ctor(Nt.Name.u32(), D.K.one(z)), Sp.Val.of(Ps.T.word(32n, w)), D.K.word(32n, w), val.word(32n, w))

# they are Data of Q1 pairs
def is_q1(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Tup{Bk.Quan.Q1{}, a, b}:
      is_q1(a) && is_q1(b)
    case _:
      False{}

def Dat(-t: Bk.Term) -> Data:
  K1.Yes(is_q1(t))

def dat.isd(t: Bk.Term, +h: Dat(t)) -> K1.Yes(By.isd(t)):
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      %Equal.sym(Bool, By.isd(a), True{}, dat.isd(a, K1.and.l(is_q1(a), is_q1(b), h))) : K1.Yes(_ && By.isd(b))
      dat.isd(b, K1.and.r(is_q1(a), is_q1(b), h))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Var{_}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Ref{_}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Ann{_, _}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Let{_, _, _}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Typ{_}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Min{_, _}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.All{_, _, _}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Lam{_, _}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.App{_, _, _}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Sig{_, _, _}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Prj{_}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Enu{_}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Mat{_, _, _}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Efq{}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Eql{_, _, _}:
      K1.ff(K1.Yes(By.isd(t)), h)
    case Bk.Term.Rwt{_, _, _}:
      K1.ff(K1.Yes(By.isd(t)), h)

def dat.nat(n: Nat) -> Dat(Ps.T.nat(n)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Bool, is_q1(Ps.T.nat(p)), True{}, dat.nat(p)) : K1.Yes(_ && True{})
      {==}

def dat.bool(b: Bool) -> Dat(Ps.T.bool(b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def dat.cmp(c: Cmp) -> Dat(Ps.T.cmp(c)):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def dat.both(+a: Nat, +b: Nat) -> Dat(Ps.T.both(Ps.T.nat(a), Ps.T.nat(b))):
  %Equal.sym(Bool, is_q1(Ps.T.nat(a)), True{}, dat.nat(a)) : K1.Yes(_ && (is_q1(Ps.T.nat(b)) && True{}))
  %Equal.sym(Bool, is_q1(Ps.T.nat(b)), True{}, dat.nat(b)) : K1.Yes(_ && True{})
  {==}

def dat.word(n: Nat, w: Word(n)) -> Dat(Ps.T.word(n, w)):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          %Equal.sym(Bool, is_q1(Ps.T.bool(b)), True{}, dat.bool(b)) : K1.Yes(_ && (is_q1(Ps.T.word(p, t)) && True{}))
          %Equal.sym(Bool, is_q1(Ps.T.word(p, t)), True{}, dat.word(p, t)) : K1.Yes(True{} && (_ && True{}))
          {==}

def dat.u32(x: U32) -> Dat(Ps.T.u32(x)):
  match x:
    case U32{+w}:
      %Equal.sym(Bool, is_q1(Ps.T.word(32n, w)), True{}, dat.word(32n, w)) : K1.Yes(_ && True{})
      {==}

# Comparisons
# -----------

# 2 A + x
def tn(x: Bool, A: Nat) -> Nat:
  match x:
    case True{}:
      1n+Nat.double(A)
    case False{}:
      Nat.double(A)

def tn.eq(-p: Nat, x: Bool, -t: Word(p)) -> {Word.to_nat(1n+p, WCon{x, t}) == tn(x, Word.to_nat(p, t)) : Nat}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def cmp.tn(x: Bool, y: Bool, A: Nat, B: Nat) -> {Nat.cmp(tn(x, A), tn(y, B)) == Word.cmp.fin(x, y, Nat.cmp(A, B)) : Cmp}:
  match x y A B:
    case _ True{} 0n 0n:
      {==}
    case _ True{} 0n 1n+_:
      {==}
    case _ True{} 1n+_ 0n:
      {==}
    case True{} True{} 1n++a 1n++b:
      cmp.tn(x, x, a, b)
    case _ False{} 0n 0n:
      {==}
    case _ False{} 0n 1n+_:
      {==}
    case _ False{} 1n+_ 0n:
      {==}
    case True{} False{} 1n++a 1n++b:
      cmp.tn(x, y, a, b)
    case False{} True{} 1n++a 1n++b:
      cmp.tn(x, y, a, b)
    case False{} False{} 1n++a 1n++b:
      cmp.tn(x, x, a, b)

# words compare as their numbers
def word.nat(n: Nat, a: Word(n), b: Word(n)) -> {Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)) == Word.cmp(n, a, b) : Cmp}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{+x, +s} WCon{+y, +t}:
          %Equal.sym(Nat, Word.to_nat(1n+p, a), tn(x, Word.to_nat(p, s)), tn.eq(p, x, s)) : {Nat.cmp(_, Word.to_nat(1n+p, b)) == Word.cmp.fin(x, y, Word.cmp(p, s, t)) : Cmp}
          %Equal.sym(Nat, Word.to_nat(1n+p, b), tn(y, Word.to_nat(p, t)), tn.eq(p, y, t)) : {Nat.cmp(tn(x, Word.to_nat(p, s)), _) == Word.cmp.fin(x, y, Word.cmp(p, s, t)) : Cmp}
          %word.nat(p, s, t) : {Nat.cmp(tn(x, Word.to_nat(p, s)), tn(y, Word.to_nat(p, t))) == Word.cmp.fin(x, y, _) : Cmp}
          cmp.tn(x, y, Word.to_nat(p, s), Word.to_nat(p, t))

# What the optimizer computes
# ---------------------------

def Num.val(z: Maybe<&2, Nt.Number>) -> Maybe<&2, Cd.Val>:
  match z:
    case Some{z0}:
      Some{D.K.num(z0)}
    case None{}:
      z

def u(a: U32) -> Nt.Number:
  Nt.Number.u32{a}

# u when the test says yes, v when it says no
def Pick.val(c: Maybe<&2, Bool>, u: Cd.Val, v: Cd.Val) -> Maybe<&2, Cd.Val>:
  match c:
    case Some{True{}}:
      Some{u}
    case Some{False{}}:
      Some{v}
    case None{}:
      c

def Rel.val(flip: Bool, r: Nt.Rel, +neg: Bool, x: Nt.Number, y: Nt.Number) -> Maybe<&2, Cd.Val>:
  match flip:
    case False{}:
      Pick.val(Nt.Rel.run(r, x, y), D.K.bool(Bool.not(neg)), D.K.bool(neg))
    case True{}:
      Pick.val(Nt.Rel.run(r, y, x), D.K.bool(Bool.not(neg)), D.K.bool(neg))

def Name.val(k: List<&2, Word(8n)>) -> Cd.Val:
  D.K.ctor(k, Cd.Val.nil{})

# LT{} when lt says yes, else z
def Less.val(z: Maybe<&2, Cd.Val>, lt: Maybe<&2, Bool>) -> Maybe<&2, Cd.Val>:
  match z:
    case Some{z0}:
      Pick.val(lt, Name.val(Nt.Name.lt()), z0)
    case None{}:
      z

# the pair of two values, if both are there
def Pair.val(x: Maybe<&2, Cd.Val>, y: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match x y:
    case Some{a} Some{b}:
      Some{Pair.of(a, b)}
    case _ _:
      None{}

# the value that the operation d gives for the numbers x and y (Dr.Does.named)
def Does.val(d: Fc.Does, +x: Nt.Number, +y: Nt.Number) -> Maybe<&2, Cd.Val>:
  match d:
    case Fc.Does.prim{p}:
      Num.val(Nt.Prim.run(p, x, y))
    case Fc.Does.rel{r, flip, neg}:
      Rel.val(flip, r, neg, x, y)
    case Fc.Does.cmp{}:
      Less.val(Pick.val(Nt.Rel.run(Nt.Rel.eq{}, x, y), Name.val(Nt.Name.eq()), Name.val(Nt.Name.gt())), Nt.Rel.run(Nt.Rel.lt{}, x, y))
    case Fc.Does.zero{}:
      Rel.val(False{}, Nt.Rel.eq{}, False{}, x, Nt.Number.u32{0})
    case Fc.Does.max{}:
      Pick.val(Nt.Rel.run(Nt.Rel.lt{}, x, y), D.K.num(y), D.K.num(x))
    case Fc.Does.min{}:
      Pick.val(Nt.Rel.run(Nt.Rel.lt{}, x, y), D.K.num(x), D.K.num(y))
    case Fc.Does.divmod{}:
      Pair.val(Num.val(Nt.Prim.run(Nt.Prim.nat_div{}, x, y)), Num.val(Nt.Prim.run(Nt.Prim.nat_mod{}, x, y)))

# the same for the arguments xs of a call
def Does.args(d: Fc.Does, xs: List<&2, Nt.Number>) -> Maybe<&2, Cd.Val>:
  match xs:
    case Con{+x, Nil{}}:
      Does.val(d, x, x)
    case Con{x, Con{y, Nil{}}}:
      Does.val(d, x, y)
    case _:
      None{}

# what the arithmetic a gives for the arguments xs
def Arith.val(a: Fc.Arith, xs: List<&2, Nt.Number>) -> Maybe<&2, Cd.Val>:
  match a xs:
    case Fc.Arith{_, d} ys:
      Does.args(d, ys)
    case Fc.Arith.word{d} Con{Nt.Number.nat{_}, ys}:
      Does.args(d, ys)
    case Fc.Arith.nat{} Con{Nt.Number.nat{n}, ys}:
      Does.args(Fc.Does.prim{Nt.Prim.word_nat{n}}, ys)
    case _ _:
      None{}

# the numbers xs are of the kinds ts
def Kinds(ts: List<&2, Nt.Num>, xs: List<&2, Nt.Number>) -> Bool:
  match ts xs:
    case Nil{} Nil{}:
      True{}
    case Con{t, ts2} Con{x, xs2}:
      Nt.Num.is_eq(Nt.Num.of(x), t) && Kinds(ts2, xs2)
    case _ _:
      False{}

# they are what the arithmetic a asks for
def Arith.fits(a: Fc.Arith, xs: List<&2, Nt.Number>) -> Bool:
  match a xs:
    case Fc.Arith{ts, _} ys:
      Kinds(ts, ys)
    case Fc.Arith.word{_} Con{Nt.Number.nat{+n}, ys}:
      Kinds([Nt.Num.word{n}, Nt.Num.word{n}], ys)
    case Fc.Arith.nat{} Con{Nt.Number.nat{n}, ys}:
      Kinds([Nt.Num.word{n}], ys)
    case _ _:
      False{}

# Tests
# -----

def pick.yes(b: Bool) -> {Pick.val(Some{b}, D.K.bool(True{}), D.K.bool(False{})) == Some{D.K.bool(b)} : Maybe<&2, Cd.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.not(b: Bool) -> {Pick.val(Some{b}, D.K.bool(False{}), D.K.bool(True{})) == Some{D.K.bool(Bool.not(b))} : Maybe<&2, Cd.Val>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.le(c: Cmp) -> {Pick.val(Some{Cmp.is_lt(Zorder.flip(c))}, D.K.bool(False{}), D.K.bool(True{})) == Some{D.K.bool(Cmp.is_le(c))} : Maybe<&2, Cd.Val>}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def pick.gt(c: Cmp) -> {Pick.val(Some{Cmp.is_lt(Zorder.flip(c))}, D.K.bool(True{}), D.K.bool(False{})) == Some{D.K.bool(Cmp.is_gt(c))} : Maybe<&2, Cd.Val>}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def pick.ge(c: Cmp) -> {Pick.val(Some{Cmp.is_lt(c)}, D.K.bool(False{}), D.K.bool(True{})) == Some{D.K.bool(Cmp.is_ge(c))} : Maybe<&2, Cd.Val>}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def pick.cmp(c: Cmp) -> {Less.val(Pick.val(Some{Cmp.is_eq(c)}, Name.val(Nt.Name.eq()), Name.val(Nt.Name.gt())), Some{Cmp.is_lt(c)}) == Some{Cmp.val(c)} : Maybe<&2, Cd.Val>}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def pick.s(c: Bool, -a: Nat, -b: Nat) -> {1n+Bool.pick(Nat, c, a, b) == Bool.pick(Nat, c, 1n+a, 1n+b) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def nat.min(a: Nat, b: Nat) -> {Nat.min(a, b) == Bool.pick(Nat, Nat.is_lt(a, b), a, b) : Nat}:
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n++p 1n++q:
      %pick.s(Nat.is_lt(p, q), p, q) : {1n+Nat.min(p, q) == _ : Nat}
      %nat.min(p, q) : {1n+Nat.min(p, q) == 1n+_ : Nat}
      {==}

def nat.max(a: Nat, b: Nat) -> {Nat.max(a, b) == Bool.pick(Nat, Nat.is_lt(a, b), b, a) : Nat}:
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n++p 1n++q:
      %pick.s(Nat.is_lt(p, q), q, p) : {1n+Nat.max(p, q) == _ : Nat}
      %nat.max(p, q) : {1n+Nat.max(p, q) == 1n+_ : Nat}
      {==}

def pick.nat(c: Bool, -a: Nat, -b: Nat) -> {Pick.val(Some{c}, D.K.nat(a), D.K.nat(b)) == Some{D.K.nat(Bool.pick(Nat, c, a, b))} : Maybe<&2, Cd.Val>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.u32(c: Bool, -a: U32, -b: U32) -> {Pick.val(Some{c}, D.K.u32(a), D.K.u32(b)) == Some{D.K.u32(Bool.pick(U32, c, a, b))} : Maybe<&2, Cd.Val>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def same(n: Nat) -> K1.Yes(Nat.is_eq(n, n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      same(p)

# What the primitives give
# ------------------------

def Pr(-d: Fc.Does, -x: Nt.Number, -y: Nt.Number, -r: Cd.Val) -> Data:
  {Does.val(d, x, y) == Some{r} : Maybe<&2, Cd.Val>}

def r.u32_min(a: U32, b: U32) -> Pr(Fc.Does.min{}, u(a), u(b), D.K.u32(U32.min(a, b))):
  match a b:
    case U32{+x} U32{+y}:
      pick.u32(U32.is_lt(a, b), a, b)

def r.u32_max(a: U32, b: U32) -> Pr(Fc.Does.max{}, u(a), u(b), D.K.u32(U32.max(a, b))):
  match a b:
    case U32{+x} U32{+y}:
      pick.u32(U32.is_lt(a, b), b, a)
# The bits of a U32, then a U32
# -----------------------------


def dat.parts(+v: Word(32n), +u: U32) -> Dat(Ps.T.both(Ps.T.word(32n, v), Ps.T.u32(u))):
  %Equal.sym(Bool, is_q1(Ps.T.word(32n, v)), True{}, dat.word(32n, v)) : K1.Yes(_ && (is_q1(Ps.T.u32(u)) && True{}))
  %Equal.sym(Bool, is_q1(Ps.T.u32(u)), True{}, dat.u32(u)) : K1.Yes(_ && True{})
  {==}

def r.u32_is_zero(+a: U32) -> Pr(Fc.Does.zero{}, u(a), u(a), D.K.bool(U32.is_zero(a))):
  pick.yes(U32.is_eq(a, 0))

def r.word_to_nat(+m: Nat, +w: Word(m)) -> Pr(Fc.Does.prim{Nt.Prim.word_nat{m}}, Nt.Number.word{m, w}, Nt.Number.word{m, w}, D.K.nat(Word.to_nat(m, w))):
  %Equal.sym(Bool, Nat.is_eq(m, m), True{}, same(m)) : {Num.val(Nt.Number.if(_, Nt.Number.nat{Word.to_nat(m, w)})) == Some{D.K.nat(Word.to_nat(m, w))} : Maybe<&2, Cd.Val>}
  {==}
