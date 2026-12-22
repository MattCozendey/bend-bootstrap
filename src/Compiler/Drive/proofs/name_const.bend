# Drive: a constructor that is a constant
# =======================================
#
# When the fields of a constructor are constants, the constructor can be one too: a
# number, or a label with no fields.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_kit.bend as K
import ./val_pack.bend as P

# Lists of constants
# ------------------

# what the list vs of constants stands for
def Imms.den(+kd: List<&2, Cd.Def>, vs: Fl.Val) -> Maybe<&2, Cd.Val>:
  match vs:
    case Fl.Val.con{a, b}:
      Cd.Atom.vals.con(D.Imm.den(kd, a), Imms.den(kd, b))
    case Fl.Val.nil{}:
      Some{Cd.Val.nil{}}
    case _:
      None{}

def vals.con(m: Maybe<&2, Fl.Val>, +v: Fl.Val, -vs: Fl.Val, h: {Dr.Syms.vals.con(v, m) == Some{vs} : Maybe<&2, Fl.Val>}) ->
  Sigma<&2, &2, Fl.Val, us => R.P2({m == Some{us} : Maybe<&2, Fl.Val>}, {Fl.Val.con{v, us} == vs : Fl.Val})>:
  match m:
    case Some{+us}:
      (us, ({==}, K.some.inj(Fl.Val, Fl.Val.con{v, us}, vs, h)))
    case None{}:
      K.none.some(Fl.Val, Sigma<&2, &2, Fl.Val, us => R.P2({None{} == Some{us} : Maybe<&2, Fl.Val>}, {Fl.Val.con{v, us} == vs : Fl.Val})>, vs, h)

def syms.con(-rest: List<&2, Dr.Sym>, -kd: List<&2, Cd.Def>, -r: D.Rho(), -v: Fl.Val, -vs: Fl.Val, h: Sigma<&2, &2, Fl.Val, us => R.P2({Dr.Syms.vals(rest) == Some{us} : Maybe<&2, Fl.Val>}, {Fl.Val.con{v, us} == vs : Fl.Val})>,
  f: @+us: Fl.Val -> {Dr.Syms.vals(rest) == Some{us} : Maybe<&2, Fl.Val>} -> {D.Syms.den(kd, r, rest) == Imms.den(kd, us) : Maybe<&2, Cd.Val>}) ->
  {Cd.Atom.vals.con(D.Imm.den(kd, v), D.Syms.den(kd, r, rest)) == Imms.den(kd, vs) : Maybe<&2, Cd.Val>}:
  (us, a) = h
  (e, g) = a
  %g : {Cd.Atom.vals.con(D.Imm.den(kd, v), D.Syms.den(kd, r, rest)) == Imms.den(kd, _) : Maybe<&2, Cd.Val>}
  Equal.cong(Maybe<&2, Cd.Val>, Maybe<&2, Cd.Val>, m => Cd.Atom.vals.con(D.Imm.den(kd, v), m), D.Syms.den(kd, r, rest), Imms.den(kd, us), f(us, e))

# the symbols ss are the constants vs
def syms.vals(ss: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +vs: Fl.Val, h: {Dr.Syms.vals(ss) == Some{vs} : Maybe<&2, Fl.Val>}) ->
  {D.Syms.den(kd, r, ss) == Imms.den(kd, vs) : Maybe<&2, Cd.Val>}:
  match ss:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, h) : {D.Syms.den(kd, r, Nil{}) == Imms.den(kd, _) : Maybe<&2, Cd.Val>}
      {==}
    case Con{Dr.Sym.imm{+v}, +rest}:
      syms.con(rest, kd, r, v, vs, vals.con(Dr.Syms.vals(rest), v, vs, h), us => e => syms.vals(rest, kd, r, us, e))
    case Con{Dr.Sym.nam{+i}, +rest}:
      K.none.some(Fl.Val, {D.Syms.den(kd, r, Con{Dr.Sym.nam{i}, rest}) == Imms.den(kd, vs) : Maybe<&2, Cd.Val>}, vs, h)
    case Con{Dr.Sym.con{+a, +b}, +rest}:
      K.none.some(Fl.Val, {D.Syms.den(kd, r, Con{Dr.Sym.con{a, b}, rest}) == Imms.den(kd, vs) : Maybe<&2, Cd.Val>}, vs, h)

# Constructors
# ------------

# the constant v is the constructor that the view w says
def Shown(w: Maybe<&2, Fl.View>, -kd: List<&2, Cd.Def>, -v: Fl.Val) -> Data:
  match w:
    case Some{Fl.View{k, vs}}:
      {D.Imm.den(kd, v) == D.Val.map(Imms.den(kd, vs), ys => D.K.ctor(k, ys)) : Maybe<&2, Cd.Val>}
    case None{}:
      Unit

def nat.shown(n: Nat, -kd: List<&2, Cd.Def>) -> Shown(Fl.Val.view(Fl.Val.nat{n}), kd, Fl.Val.nat{n}):
  match n:
    case 0n:
      {==}
    case 1n+np:
      {==}

def word.shown(n: Nat, w: Word(n), -kd: List<&2, Cd.Def>) -> Shown(Fl.Val.view(Fl.Val.word{n, w}), kd, Fl.Val.word{n, w}):
  match n:
    case 0n:
      {==}
    case 1n+np:
      match w:
        case WCon{head, tail}:
          {==}

def u32.shown(x: U32, -kd: List<&2, Cd.Def>) -> Shown(Fl.Val.view(Fl.Val.u32{x}), kd, Fl.Val.u32{x}):
  match x:
    case U32{data}:
      {==}

def ctor.shown(+k: List<&2, Word(8n)>, vs: Fl.Val, -kd: List<&2, Cd.Def>, -v: Fl.Val, h: {Fc.Val.flat(Fl.Val.ctor{k, vs}) == Some{v} : Maybe<&2, Fl.Val>}) -> Shown(Fl.Val.view(Fl.Val.ctor{k, vs}), kd, v):
  match vs:
    case Fl.Val.nil{}:
      %K.some.inj(Fl.Val, Fl.Val.ctor{k, Fl.Val.nil{}}, v, h) : Shown(Some{Fl.View{k, Fl.Val.nil{}}}, kd, _)
      {==}
    case Fl.Val.lab{+r0}:
      K.none.some(Fl.Val, Shown(Some{Fl.View{k, Fl.Val.lab{r0}}}, kd, v), v, h)
    case Fl.Val.rfl{}:
      K.none.some(Fl.Val, Shown(Some{Fl.View{k, Fl.Val.rfl{}}}, kd, v), v, h)
    case Fl.Val.opq{}:
      K.none.some(Fl.Val, Shown(Some{Fl.View{k, Fl.Val.opq{}}}, kd, v), v, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.none.some(Fl.Val, Shown(Some{Fl.View{k, Fl.Val.tup{r0, r1, r2}}}, kd, v), v, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.none.some(Fl.Val, Shown(Some{Fl.View{k, Fl.Val.ctor{r0, r1}}}, kd, v), v, h)
    case Fl.Val.nat{+r0}:
      K.none.some(Fl.Val, Shown(Some{Fl.View{k, Fl.Val.nat{r0}}}, kd, v), v, h)
    case Fl.Val.u32{+r0}:
      K.none.some(Fl.Val, Shown(Some{Fl.View{k, Fl.Val.u32{r0}}}, kd, v), v, h)
    case Fl.Val.word{+r0, +r1}:
      K.none.some(Fl.Val, Shown(Some{Fl.View{k, Fl.Val.word{r0, r1}}}, kd, v), v, h)
    case Fl.Val.odd{+r0}:
      K.none.some(Fl.Val, Shown(Some{Fl.View{k, Fl.Val.odd{r0}}}, kd, v), v, h)
    case Fl.Val.fun{+r0, +r1}:
      K.none.some(Fl.Val, Shown(Some{Fl.View{k, Fl.Val.fun{r0, r1}}}, kd, v), v, h)
    case Fl.Val.exp{+r0, +r1}:
      K.none.some(Fl.Val, Shown(Some{Fl.View{k, Fl.Val.exp{r0, r1}}}, kd, v), v, h)
    case Fl.Val.con{+r0, +r1}:
      K.none.some(Fl.Val, Shown(Some{Fl.View{k, Fl.Val.con{r0, r1}}}, kd, v), v, h)

# a value that is flat is the constructor that it shows
def flat.shown(p: Fl.Val, -kd: List<&2, Cd.Def>, -v: Fl.Val, h: {Fc.Val.flat(p) == Some{v} : Maybe<&2, Fl.Val>}) -> Shown(Fl.Val.view(p), kd, v):
  match p:
    case Fl.Val.nat{+n}:
      %K.some.inj(Fl.Val, Fl.Val.nat{n}, v, h) : Shown(Fl.Val.view(Fl.Val.nat{n}), kd, _)
      nat.shown(n, kd)
    case Fl.Val.u32{+x}:
      %K.some.inj(Fl.Val, Fl.Val.u32{x}, v, h) : Shown(Fl.Val.view(Fl.Val.u32{x}), kd, _)
      u32.shown(x, kd)
    case Fl.Val.word{+n, +w}:
      %K.some.inj(Fl.Val, Fl.Val.word{n, w}, v, h) : Shown(Fl.Val.view(Fl.Val.word{n, w}), kd, _)
      word.shown(n, w, kd)
    case Fl.Val.ctor{+k, +vs}:
      ctor.shown(k, vs, kd, v, h)
    case Fl.Val.lab{+r0}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{+r0, +r1, +r2}:
      Unit{}
    case Fl.Val.odd{+r0}:
      Unit{}
    case Fl.Val.fun{+r0, +r1}:
      Unit{}
    case Fl.Val.exp{+r0, +r1}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{+r0, +r1}:
      Unit{}

def shown.move(-w: Maybe<&2, Fl.View>, -u: Maybe<&2, Fl.View>, -kd: List<&2, Cd.Def>, -v: Fl.Val, e: {w == u : Maybe<&2, Fl.View>}, h: Shown(w, kd, v)) -> Shown(u, kd, v):
  %e : Shown(_, kd, v)
  h

# the constant v that the constructor k with the constants vs is
def flat.pack(+k: List<&2, Word(8n)>, +vs: Fl.Val, +kd: List<&2, Cd.Def>, -v: Fl.Val, -ys: Cd.Val, h: {Fc.Val.flat(Fl.Val.pack(k, vs)) == Some{v} : Maybe<&2, Fl.Val>},
  d: R.Is(Imms.den(kd, vs), ys)) -> R.Is(D.Imm.den(kd, v), D.K.ctor(k, ys)):
  Equal.trans(Maybe<&2, Cd.Val>, D.Imm.den(kd, v), D.Val.map(Imms.den(kd, vs), xs => D.K.ctor(k, xs)), Some{D.K.ctor(k, ys)},
    shown.move(Fl.Val.view(Fl.Val.pack(k, vs)), Some{Fl.View{k, vs}}, kd, v, P.pack.view(k, vs), flat.shown(Fl.Val.pack(k, vs), kd, v, h)),
    Equal.cong(Maybe<&2, Cd.Val>, Maybe<&2, Cd.Val>, m => D.Val.map(m, xs => D.K.ctor(k, xs)), Imms.den(kd, vs), Some{ys}, d))
