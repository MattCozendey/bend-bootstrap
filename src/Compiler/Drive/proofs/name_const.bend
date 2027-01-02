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
import ../../../Shared/proofs/split.bend as By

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

# the symbols ss are the constants vs
def syms.vals(ss: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +vs: Fl.Val, h: {Dr.Syms.vals(ss) == Some{vs} : Maybe<&2, Fl.Val>}) ->
  {D.Syms.den(kd, r, ss) == Imms.den(kd, vs) : Maybe<&2, Cd.Val>}:
  match ss:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, h) : {D.Syms.den(kd, r, ss) == Imms.den(kd, _) : Maybe<&2, Cd.Val>}
      {==}
    case Con{Dr.Sym.imm{+v}, +rest}:
      {\{Tuple: us3 => \{Tuple: e2 => g => (%g : {Cd.Atom.vals.con(D.Imm.den(kd, v), D.Syms.den(kd, r, rest)) == Imms.den(kd, _) : Maybe<&2, Cd.Val>}; Equal.cong(Maybe<&2, Cd.Val>, Maybe<&2, Cd.Val>, m2 => Cd.Atom.vals.con(D.Imm.den(kd, v), m2), D.Syms.den(kd, r, rest), Imms.den(kd, us3), syms.vals(rest, kd, r, us3, e2))); \{}}; \{}} : @h3: Sigma<&2, &2, Fl.Val, us4 => R.P2({Dr.Syms.vals(rest) == Some{us4} : Maybe<&2, Fl.Val>}, {Fl.Val.con{v, us4} == vs : Fl.Val})> -> {Cd.Atom.vals.con(D.Imm.den(kd, v), D.Syms.den(kd, r, rest)) == Imms.den(kd, vs) : Maybe<&2, Cd.Val>}}(By.maybe(Fl.Val, Dr.Syms.vals(rest), m => @h2: {Dr.Syms.vals.con(v, m) == Some{vs} : Maybe<&2, Fl.Val>} -> Sigma<&2, &2, Fl.Val, us2 => R.P2({m == Some{us2} : Maybe<&2, Fl.Val>}, {Fl.Val.con{v, us2} == vs : Fl.Val})>, h2 => K.none.some(Fl.Val, Sigma<&2, &2, Fl.Val, us2 => R.P2({None{} == Some{us2} : Maybe<&2, Fl.Val>}, {Fl.Val.con{v, us2} == vs : Fl.Val})>, vs, h2), +us2 => h2 => (us2, ({==}, K.some.inj(Fl.Val, Fl.Val.con{v, us2}, vs, h2))))(h))
    case Con{Dr.Sym.nam{+i}, +rest}:
      K.none.some(Fl.Val, {D.Syms.den(kd, r, ss) == Imms.den(kd, vs) : Maybe<&2, Cd.Val>}, vs, h)
    case Con{Dr.Sym.con{+a, +b}, +rest}:
      K.none.some(Fl.Val, {D.Syms.den(kd, r, ss) == Imms.den(kd, vs) : Maybe<&2, Cd.Val>}, vs, h)

# Constructors
# ------------

# the constant v is the constructor that the view w says
def Shown(w: Maybe<&2, Fl.View>, -kd: List<&2, Cd.Def>, -v: Fl.Val) -> Data:
  match w:
    case Some{Fl.View{k, vs}}:
      {D.Imm.den(kd, v) == D.Val.map(Imms.den(kd, vs), ys => D.K.ctor(k, ys)) : Maybe<&2, Cd.Val>}
    case None{}:
      Unit

# the constant v that the constructor k with the constants vs is
def flat.pack(+k: List<&2, Word(8n)>, +vs: Fl.Val, +kd: List<&2, Cd.Def>, -v: Fl.Val, -ys: Cd.Val, h: {Fc.Val.flat(Fl.Val.pack(k, vs)) == Some{v} : Maybe<&2, Fl.Val>},
  d: R.Is(Imms.den(kd, vs), ys)) -> R.Is(D.Imm.den(kd, v), D.K.ctor(k, ys)):
  Equal.trans(Maybe<&2, Cd.Val>, D.Imm.den(kd, v), D.Val.map(Imms.den(kd, vs), xs => D.K.ctor(k, xs)), Some{D.K.ctor(k, ys)},
    (%P.pack.view(k, vs) : Shown(_, kd, v); {\{Fl.Val.nat: +n => h2 => (%K.some.inj(Fl.Val, Fl.Val.nat{n}, v, h2) : Shown(Fl.Val.view(Fl.Val.nat{n}), kd, _); By.nat(n, n2 => Shown(Fl.Val.view(Fl.Val.nat{n2}), kd, Fl.Val.nat{n2}), {==}, np => {==})); \{Fl.Val.u32: +x => h2 => (%K.some.inj(Fl.Val, Fl.Val.u32{x}, v, h2) : Shown(Fl.Val.view(Fl.Val.u32{x}), kd, _); {\{U32: _ => {==}; \{}} : @x2: U32 -> Shown(Fl.Val.view(Fl.Val.u32{x2}), kd, Fl.Val.u32{x2})}(x)); \{Fl.Val.word: +n => +w => h2 => (%K.some.inj(Fl.Val, Fl.Val.word{n, w}, v, h2) : Shown(Fl.Val.view(Fl.Val.word{n, w}), kd, _); {\{Zero: w2 => {==}; \{Succ: np2 => \{WCon: _ => _ => {==}; \{}}; \{}}} : @n3: Nat -> @w2: Word(n3) -> Shown(Fl.Val.view(Fl.Val.word{n3, w2}), kd, Fl.Val.word{n3, w2})}(n, w)); \{Fl.Val.ctor: +k2 => \{Fl.Val.nil: h2 => (%K.some.inj(Fl.Val, Fl.Val.ctor{k2, Fl.Val.nil{}}, v, h2) : Shown(Some{Fl.View{k2, Fl.Val.nil{}}}, kd, _); {==}); \{Fl.Val.lab: +r0 => h2 => K.none.some(Fl.Val, Shown(Some{Fl.View{k2, Fl.Val.lab{r0}}}, kd, v), v, h2); \{Fl.Val.rfl: h2 => K.none.some(Fl.Val, Shown(Some{Fl.View{k2, Fl.Val.rfl{}}}, kd, v), v, h2); \{Fl.Val.opq: h2 => K.none.some(Fl.Val, Shown(Some{Fl.View{k2, Fl.Val.opq{}}}, kd, v), v, h2); \{Fl.Val.tup: +r0 => +r1 => +r2 => h2 => K.none.some(Fl.Val, Shown(Some{Fl.View{k2, Fl.Val.tup{r0, r1, r2}}}, kd, v), v, h2); \{Fl.Val.ctor: +r0 => +r1 => h2 => K.none.some(Fl.Val, Shown(Some{Fl.View{k2, Fl.Val.ctor{r0, r1}}}, kd, v), v, h2); \{Fl.Val.nat: +r0 => h2 => K.none.some(Fl.Val, Shown(Some{Fl.View{k2, Fl.Val.nat{r0}}}, kd, v), v, h2); \{Fl.Val.u32: +r0 => h2 => K.none.some(Fl.Val, Shown(Some{Fl.View{k2, Fl.Val.u32{r0}}}, kd, v), v, h2); \{Fl.Val.word: +r0 => +r1 => h2 => K.none.some(Fl.Val, Shown(Some{Fl.View{k2, Fl.Val.word{r0, r1}}}, kd, v), v, h2); \{Fl.Val.odd: +r0 => h2 => K.none.some(Fl.Val, Shown(Some{Fl.View{k2, Fl.Val.odd{r0}}}, kd, v), v, h2); \{Fl.Val.fun: +r0 => +r1 => h2 => K.none.some(Fl.Val, Shown(Some{Fl.View{k2, Fl.Val.fun{r0, r1}}}, kd, v), v, h2); \{Fl.Val.exp: +r0 => +r1 => h2 => K.none.some(Fl.Val, Shown(Some{Fl.View{k2, Fl.Val.exp{r0, r1}}}, kd, v), v, h2); \{Fl.Val.con: +r0 => +r1 => h2 => K.none.some(Fl.Val, Shown(Some{Fl.View{k2, Fl.Val.con{r0, r1}}}, kd, v), v, h2); \{}}}}}}}}}}}}}}; \{Fl.Val.lab: _ => h2 => Unit{}; \{Fl.Val.rfl: h2 => Unit{}; \{Fl.Val.opq: h2 => Unit{}; \{Fl.Val.tup: _ => _ => _ => h2 => Unit{}; \{Fl.Val.odd: _ => h2 => Unit{}; \{Fl.Val.fun: _ => _ => h2 => Unit{}; \{Fl.Val.exp: _ => _ => h2 => Unit{}; \{Fl.Val.nil: h2 => Unit{}; \{Fl.Val.con: _ => _ => h2 => Unit{}; \{}}}}}}}}}}}}}} : @p2: Fl.Val -> @h2: {Fc.Val.flat(p2) == Some{v} : Maybe<&2, Fl.Val>} -> Shown(Fl.Val.view(p2), kd, v)}(Fl.Val.pack(k, vs), h)),
    Equal.cong(Maybe<&2, Cd.Val>, Maybe<&2, Cd.Val>, m => D.Val.map(m, xs => D.K.ctor(k, xs)), Imms.den(kd, vs), Some{ys}, d))
