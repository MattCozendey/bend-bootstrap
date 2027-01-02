# Drive: templates that compare equal are equal
# =============================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./rel.bend as R
import ./val_kit.bend as K
import ./val_num.bend as N
import ./name_eq.bend as Q
import ./run_spec.bend as W

# Small types
# -----------

def bool.eq(a: Bool, b: Bool, h: R.True(Nt.Bool.is_eq(a, b))) -> {a == b : Bool}:
  match a:
    case False{}:
      match b:
        case False{}:
          {==}
        case True{}:
          h
    case True{}:
      match b:
        case False{}:
          Equal.sym(Bool, b, a, h)
        case True{}:
          {==}

def quan.eq(a: Bk.Quan, b: Bk.Quan, h: R.True(Nt.Quan.is_eq(a, b))) -> {a == b : Bk.Quan}:
  match a:
    case Bk.Quan.Q0{}:
      match b:
        case Bk.Quan.Q0{}:
          {==}
        case Bk.Quan.Q1{}:
          Empty.absurd({a == b : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Bk.Quan.Q2{}:
          Empty.absurd({a == b : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Bk.Quan.Q1{}:
      match b:
        case Bk.Quan.Q0{}:
          Empty.absurd({a == b : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Bk.Quan.Q1{}:
          {==}
        case Bk.Quan.Q2{}:
          Empty.absurd({a == b : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Bk.Quan.Q2{}:
      match b:
        case Bk.Quan.Q0{}:
          Empty.absurd({a == b : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Bk.Quan.Q1{}:
          Empty.absurd({a == b : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Bk.Quan.Q2{}:
          {==}

def mark.eq(a: Dr.Mark, b: Dr.Mark, h: R.True(Dr.Mark.is_eq(a, b))) -> {a == b : Dr.Mark}:
  match a:
    case Dr.Mark.one{}:
      match b:
        case Dr.Mark.one{}:
          {==}
        case Dr.Mark.some{}:
          Empty.absurd({a == b : Dr.Mark}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Dr.Mark.two{}:
          Empty.absurd({a == b : Dr.Mark}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Dr.Mark.some{}:
      match b:
        case Dr.Mark.one{}:
          Empty.absurd({a == b : Dr.Mark}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Dr.Mark.some{}:
          {==}
        case Dr.Mark.two{}:
          Empty.absurd({a == b : Dr.Mark}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Dr.Mark.two{}:
      match b:
        case Dr.Mark.one{}:
          Empty.absurd({a == b : Dr.Mark}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Dr.Mark.some{}:
          Empty.absurd({a == b : Dr.Mark}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Dr.Mark.two{}:
          {==}

def way.eq(a: Fl.Way, b: Fl.Way, h: R.True(Fl.Way.is_eq(a, b))) -> {a == b : Fl.Way}:
  match a:
    case Fl.Way.run{}:
      match b:
        case Fl.Way.run{}:
          {==}
        case Fl.Way.fun{_}:
          Empty.absurd({a == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.exp{}:
          Empty.absurd({a == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.frame{}:
          Empty.absurd({a == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Fl.Way.fun{d}:
      match d:
        case False{}:
          match b:
            case Fl.Way.run{}:
              Empty.absurd({a == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case Fl.Way.fun{d}:
              match d:
                case False{}:
                  {==}
                case True{}:
                  Empty.absurd({Fl.Way.fun{False{}} == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case Fl.Way.exp{}:
              Empty.absurd({Fl.Way.fun{False{}} == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case Fl.Way.frame{}:
              Empty.absurd({Fl.Way.fun{False{}} == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case True{}:
          match b:
            case Fl.Way.run{}:
              Empty.absurd({Fl.Way.fun{d} == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case Fl.Way.fun{d}:
              match d:
                case False{}:
                  Empty.absurd({Fl.Way.fun{True{}} == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
                case True{}:
                  {==}
            case Fl.Way.exp{}:
              Empty.absurd({Fl.Way.fun{True{}} == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case Fl.Way.frame{}:
              Empty.absurd({Fl.Way.fun{True{}} == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Fl.Way.exp{}:
      match b:
        case Fl.Way.run{}:
          Empty.absurd({a == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.fun{_}:
          Empty.absurd({a == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.exp{}:
          {==}
        case Fl.Way.frame{}:
          Empty.absurd({a == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Fl.Way.frame{}:
      match b:
        case Fl.Way.run{}:
          Empty.absurd({a == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.fun{_}:
          Empty.absurd({a == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.exp{}:
          Empty.absurd({a == b : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.frame{}:
          {==}

def sort.eq(a: Dr.Sort, b: Dr.Sort, +h: R.True(Dr.Sort.is_eq(a, b))) -> {a == b : Dr.Sort}:
  match a:
    case Dr.Sort.any{}:
      match b:
        case Dr.Sort.any{}:
          {==}
        case Dr.Sort.free{}:
          K.ff({a == b : Dr.Sort}, h)
        case Dr.Sort.data{}:
          K.ff({a == b : Dr.Sort}, h)
        case Dr.Sort.num{_}:
          K.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.free{}:
      match b:
        case Dr.Sort.any{}:
          K.ff({a == b : Dr.Sort}, h)
        case Dr.Sort.free{}:
          {==}
        case Dr.Sort.data{}:
          K.ff({a == b : Dr.Sort}, h)
        case Dr.Sort.num{_}:
          K.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.data{}:
      match b:
        case Dr.Sort.any{}:
          K.ff({a == b : Dr.Sort}, h)
        case Dr.Sort.free{}:
          K.ff({a == b : Dr.Sort}, h)
        case Dr.Sort.data{}:
          {==}
        case Dr.Sort.num{_}:
          K.ff({a == b : Dr.Sort}, h)
    case Dr.Sort.num{+xt}:
      match b:
        case Dr.Sort.any{}:
          K.ff({a == b : Dr.Sort}, h)
        case Dr.Sort.free{}:
          K.ff({a == b : Dr.Sort}, h)
        case Dr.Sort.data{}:
          K.ff({a == b : Dr.Sort}, h)
        case Dr.Sort.num{+yt}:
          %N.num.eq(xt, yt, h) : {a == Dr.Sort.num{_} : Dr.Sort}
          {==}

def up.eq.g1(
  +value: Nat,
  +value1: Nat,
  +x: Cmp,
  +hx: {x == Nat.cmp(value, value1) : Cmp},
  +h: {Cmp.is_eq(x) == True{} : Bool}) ->
  {Some{value} == Some{value1} : Maybe<&2, Nat>}:
  match value:
    case 0n:
      match value1:
        case 0n:
          {==}
        case 1n+p:
          match x:
            case LT{}:
              Empty.absurd({Some{0n} == Some{1n+p} : Maybe<&2, Nat>}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case EQ{}:
              Empty.absurd({Some{0n} == Some{1n+p} : Maybe<&2, Nat>}, {(%hx : {\{LT: Empty; \{EQ: Unit; \{GT: Unit; \{}}}} : Cmp -> Type}(_); Unit{}) : Empty})
            case GT{}:
              Empty.absurd({Some{0n} == Some{1n+p} : Maybe<&2, Nat>}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case 1n+p:
      match value1:
        case 0n:
          match x:
            case LT{}:
              Empty.absurd({Some{1n+p} == Some{0n} : Maybe<&2, Nat>}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case EQ{}:
              Empty.absurd({Some{1n+p} == Some{0n} : Maybe<&2, Nat>}, {(%hx : {\{LT: Unit; \{EQ: Unit; \{GT: Empty; \{}}}} : Cmp -> Type}(_); Unit{}) : Empty})
            case GT{}:
              Empty.absurd({Some{1n+p} == Some{0n} : Maybe<&2, Nat>}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case 1n+p1:
          %{(%Equal.sym(Maybe<&2, Nat>, Some{p}, Some{p1}, up.eq.g1(p, p1, x, hx, h)) : {\{None: Unit; \{Some: f0 => {f0 == p1 : Nat}; \{}}} : Maybe<&2, Nat> -> Type}(_); {==}) : {p == p1 : Nat}} :
            {Some{1n+p} == Some{1n+_} : Maybe<&2, Nat>}
          {==}

def up.eq(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, h: R.True(Dr.Nat.maybe_eq(a, b))) -> {a == b : Maybe<&2, Nat>}:
  match a:
    case None{}:
      match b:
        case None{}:
          {==}
        case Some{value}:
          Empty.absurd({a == Some{value} : Maybe<&2, Nat>}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Some{value}:
      match b:
        case None{}:
          Empty.absurd({Some{value} == b : Maybe<&2, Nat>}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Some{value1}:
          +value = value
          +value1 = value1
          up.eq.g1(value, value1, Nat.cmp(value, value1), {==}, h)

def at.eq(a: Maybe<&2, Fl.Atom>, b: Maybe<&2, Fl.Atom>, +h: R.True(Dr.Atom.at_eq(a, b))) -> {a == b : Maybe<&2, Fl.Atom>}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{Fl.Atom.loc{_}}:
      K.ff({a == b : Maybe<&2, Fl.Atom>}, h)
    case None{} Some{Fl.Atom.imm{_}}:
      K.ff({a == b : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.loc{_}} None{}:
      K.ff({a == b : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.loc{+x}} Some{Fl.Atom.loc{+y}}:
      %N.eq.nat(x, y, h) : {a == Some{Fl.Atom.loc{_}} : Maybe<&2, Fl.Atom>}
      {==}
    case Some{Fl.Atom.loc{_}} Some{Fl.Atom.imm{_}}:
      K.ff({a == b : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.imm{_}} None{}:
      K.ff({a == b : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.imm{_}} Some{Fl.Atom.loc{_}}:
      K.ff({a == b : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.imm{+x}} Some{Fl.Atom.imm{+y}}:
      %Q.val.eq(x, y, h) : {a == Some{Fl.Atom.imm{_}} : Maybe<&2, Fl.Atom>}
      {==}

# Codes
# -----

def atom.eq(a: Cd.Atom, b: Cd.Atom, +h: R.True(Dr.Atom.is_eq(a, b))) -> {a == b : Cd.Atom}:
  match a:
    case Cd.Atom.loc{+xi}:
      match b:
        case Cd.Atom.loc{+yi}:
          %N.eq.nat(xi, yi, h) : {a == Cd.Atom.loc{_} : Cd.Atom}
          {==}
        case Cd.Atom.lab{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.glo{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K.ff({a == b : Cd.Atom}, h)
    case Cd.Atom.lab{+xk}:
      match b:
        case Cd.Atom.loc{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.lab{+yk}:
          %K.same.eq(xk, yk, h) : {a == Cd.Atom.lab{_} : Cd.Atom}
          {==}
        case Cd.Atom.rfl{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.glo{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K.ff({a == b : Cd.Atom}, h)
    case Cd.Atom.rfl{}:
      match b:
        case Cd.Atom.loc{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.lab{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          {==}
        case Cd.Atom.opq{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.glo{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K.ff({a == b : Cd.Atom}, h)
    case Cd.Atom.opq{}:
      match b:
        case Cd.Atom.loc{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.lab{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          {==}
        case Cd.Atom.nil{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.glo{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K.ff({a == b : Cd.Atom}, h)
    case Cd.Atom.nil{}:
      match b:
        case Cd.Atom.loc{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.lab{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          {==}
        case Cd.Atom.glo{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K.ff({a == b : Cd.Atom}, h)
    case Cd.Atom.glo{+xk}:
      match b:
        case Cd.Atom.loc{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.lab{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.glo{+yk}:
          %K.same.eq(xk, yk, h) : {a == Cd.Atom.glo{_} : Cd.Atom}
          {==}
        case Cd.Atom.bad{}:
          K.ff({a == b : Cd.Atom}, h)
    case Cd.Atom.bad{}:
      match b:
        case Cd.Atom.loc{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.lab{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.glo{_}:
          K.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          {==}

def atoms.eq(as: List<&2, Cd.Atom>, bs: List<&2, Cd.Atom>, +h: R.True(Dr.Atoms.is_eq(as, bs))) -> {as == bs : List<&2, Cd.Atom>}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({as == bs : List<&2, Cd.Atom>}, h)
    case Con{_, _} Nil{}:
      K.ff({as == bs : List<&2, Cd.Atom>}, h)
    case Con{+xa, +xr} Con{+ya, +yr}:
      +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Atoms.is_eq(xr, yr), h)
      %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Atoms.is_eq(xr, yr), h)) : {as == Con{_, yr} : List<&2, Cd.Atom>}
      %atoms.eq(xr, yr, h1) : {as == Con{xa, _} : List<&2, Cd.Atom>}
      {==}

def lit.eq(a: Cd.Val, b: Cd.Val, +h: R.True(Dr.Lit.is_eq(a, b))) -> {a == b : Cd.Val}:
  match a:
    case Cd.Val.lab{+xk}:
      match b:
        case Cd.Val.lab{+yk}:
          %K.same.eq(xk, yk, h) : {a == Cd.Val.lab{_} : Cd.Val}
          {==}
        case Cd.Val.rfl{}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.opq{}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.tup{_, _, _}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.fun{_, _, _}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.exp{_, _}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.pap{_, _, _}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.nil{}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.con{_, _}:
          K.ff({a == b : Cd.Val}, h)
    case Cd.Val.rfl{}:
      match b:
        case Cd.Val.lab{_}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.rfl{}:
          {==}
        case Cd.Val.opq{}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.tup{_, _, _}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.fun{_, _, _}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.exp{_, _}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.pap{_, _, _}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.nil{}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.con{_, _}:
          K.ff({a == b : Cd.Val}, h)
    case Cd.Val.opq{}:
      K.ff({a == b : Cd.Val}, h)
    case Cd.Val.tup{+xq, +xa, +xb}:
      match b:
        case Cd.Val.lab{_}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.rfl{}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.opq{}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.tup{+yq, +ya, +yb}:
          +h1 = Q.all.r(Nt.Quan.is_eq(xq, yq), u => Dr.Bool.all(Dr.Lit.is_eq(xa, ya), u => Dr.Lit.is_eq(xb, yb)), h)
          +h2 = Q.all.r(Dr.Lit.is_eq(xa, ya), u => Dr.Lit.is_eq(xb, yb), h1)
          %quan.eq(xq, yq, Q.all.l(Nt.Quan.is_eq(xq, yq), u => Dr.Bool.all(Dr.Lit.is_eq(xa, ya), u => Dr.Lit.is_eq(xb, yb)), h)) : {a == Cd.Val.tup{_, ya, yb} : Cd.Val}
          %lit.eq(xa, ya, Q.all.l(Dr.Lit.is_eq(xa, ya), u => Dr.Lit.is_eq(xb, yb), h1)) : {a == Cd.Val.tup{xq, _, yb} : Cd.Val}
          %lit.eq(xb, yb, h2) : {a == Cd.Val.tup{xq, xa, _} : Cd.Val}
          {==}
        case Cd.Val.fun{_, _, _}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.exp{_, _}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.pap{_, _, _}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.nil{}:
          K.ff({a == b : Cd.Val}, h)
        case Cd.Val.con{_, _}:
          K.ff({a == b : Cd.Val}, h)
    case Cd.Val.fun{_, _, _}:
      K.ff({a == b : Cd.Val}, h)
    case Cd.Val.exp{_, _}:
      K.ff({a == b : Cd.Val}, h)
    case Cd.Val.pap{_, _, _}:
      K.ff({a == b : Cd.Val}, h)
    case Cd.Val.nil{}:
      K.ff({a == b : Cd.Val}, h)
    case Cd.Val.con{_, _}:
      K.ff({a == b : Cd.Val}, h)

def code.eq(a: Cd.Code, b: Cd.Code, +h: R.True(Dr.Code.is_eq(a, b))) -> {a == b : Cd.Code}:
  match a:
    case Cd.Code.ret{+xa}:
      match b:
        case Cd.Code.ret{+ya}:
          %atom.eq(xa, ya, h) : {a == Cd.Code.ret{_} : Cd.Code}
          {==}
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.lit{+xv}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          %lit.eq(xv, yv, h) : {a == Cd.Code.lit{_} : Cd.Code}
          {==}
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.eval{+xa}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          %atom.eq(xa, ya, h) : {a == Cd.Code.eval{_} : Cd.Code}
          {==}
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.app{+xd, +xf, +xa}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya)), h)
          +h2 = Q.all.r(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya), h1)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya)), h)) : {a == Cd.Code.app{_, yf, ya} : Cd.Code}
          %atom.eq(xf, yf, Q.all.l(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya), h1)) : {a == Cd.Code.app{xd, _, ya} : Cd.Code}
          %atom.eq(xa, ya, h2) : {a == Cd.Code.app{xd, xf, _} : Cd.Code}
          {==}
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.apply{+xd, +xf, +xa}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya)), h)
          +h2 = Q.all.r(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya), h1)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya)), h)) : {a == Cd.Code.apply{_, yf, ya} : Cd.Code}
          %atom.eq(xf, yf, Q.all.l(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya), h1)) : {a == Cd.Code.apply{xd, _, ya} : Cd.Code}
          %atom.eq(xa, ya, h2) : {a == Cd.Code.apply{xd, xf, _} : Cd.Code}
          {==}
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.call{+xk, +xw}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          +h1 = Q.all.r(Nm.Name.same(xk, yk), u => Dr.Atoms.is_eq(xw, yw), h)
          %K.same.eq(xk, yk, Q.all.l(Nm.Name.same(xk, yk), u => Dr.Atoms.is_eq(xw, yw), h)) : {a == Cd.Code.call{_, yw} : Cd.Code}
          %atoms.eq(xw, yw, h1) : {a == Cd.Code.call{xk, _} : Cd.Code}
          {==}
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.jump{+xk}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          %K.same.eq(xk, yk, h) : {a == Cd.Code.jump{_} : Cd.Code}
          {==}
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.push{+xf, +xw, +xc}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          +h1 = Q.all.r(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc)), h)
          +h2 = Q.all.r(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc), h1)
          %atoms.eq(xw, yw, Q.all.l(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc)), h)) : {a == Cd.Code.push{yf, _, yc} : Cd.Code}
          %code.eq(xf, yf, Q.all.l(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc), h1)) : {a == Cd.Code.push{_, xw, yc} : Cd.Code}
          %code.eq(xc, yc, h2) : {a == Cd.Code.push{xf, xw, _} : Cd.Code}
          {==}
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.tup{+xq, +xa, +xb, +xc}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          +h1 = Q.all.r(Nt.Quan.is_eq(xq, yq), u => Dr.Bool.all(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc))), h)
          +h2 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc)), h1)
          +h3 = Q.all.r(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc), h2)
          %quan.eq(xq, yq, Q.all.l(Nt.Quan.is_eq(xq, yq), u => Dr.Bool.all(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc))), h)) : {a == Cd.Code.tup{_, ya, yb, yc} : Cd.Code}
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc)), h1)) : {a == Cd.Code.tup{xq, _, yb, yc} : Cd.Code}
          %atom.eq(xb, yb, Q.all.l(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc), h2)) : {a == Cd.Code.tup{xq, xa, _, yc} : Cd.Code}
          %code.eq(xc, yc, h3) : {a == Cd.Code.tup{xq, xa, xb, _} : Cd.Code}
          {==}
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.con{+xa, +xb, +xc}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc)), h)
          +h2 = Q.all.r(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc), h1)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc)), h)) : {a == Cd.Code.con{_, yb, yc} : Cd.Code}
          %atom.eq(xb, yb, Q.all.l(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc), h1)) : {a == Cd.Code.con{xa, _, yc} : Cd.Code}
          %code.eq(xc, yc, h2) : {a == Cd.Code.con{xa, xb, _} : Cd.Code}
          {==}
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.clo{+xd, +xf, +xw, +xc}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc))), h)
          +h2 = Q.all.r(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc)), h1)
          +h3 = Q.all.r(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc), h2)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc))), h)) : {a == Cd.Code.clo{_, yf, yw, yc} : Cd.Code}
          %atoms.eq(xw, yw, Q.all.l(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc)), h1)) : {a == Cd.Code.clo{xd, yf, _, yc} : Cd.Code}
          %code.eq(xf, yf, Q.all.l(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc), h2)) : {a == Cd.Code.clo{xd, _, xw, yc} : Cd.Code}
          %code.eq(xc, yc, h3) : {a == Cd.Code.clo{xd, xf, xw, _} : Cd.Code}
          {==}
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.exp{+xf, +xw, +xc}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          +h1 = Q.all.r(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc)), h)
          +h2 = Q.all.r(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc), h1)
          %atoms.eq(xw, yw, Q.all.l(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc)), h)) : {a == Cd.Code.exp{yf, _, yc} : Cd.Code}
          %code.eq(xf, yf, Q.all.l(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc), h1)) : {a == Cd.Code.exp{_, xw, yc} : Cd.Code}
          %code.eq(xc, yc, h2) : {a == Cd.Code.exp{xf, xw, _} : Cd.Code}
          {==}
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.pap{+xk, +xd, +xa, +xc}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc))), h)
          +h2 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc)), h1)
          +h3 = Q.all.r(Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc), h2)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc))), h)) : {a == Cd.Code.pap{yk, _, ya, yc} : Cd.Code}
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc)), h1)) : {a == Cd.Code.pap{yk, xd, _, yc} : Cd.Code}
          %K.same.eq(xk, yk, Q.all.l(Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc), h2)) : {a == Cd.Code.pap{_, xd, xa, yc} : Cd.Code}
          %code.eq(xc, yc, h3) : {a == Cd.Code.pap{xk, xd, xa, _} : Cd.Code}
          {==}
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.open{+xa, +xc}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)) : {a == Cd.Code.open{_, yc} : Cd.Code}
          %code.eq(xc, yc, h1) : {a == Cd.Code.open{xa, _} : Cd.Code}
          {==}
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.split{+xd, +xa, +xc}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc)), h)
          +h2 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h1)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc)), h)) : {a == Cd.Code.split{_, ya, yc} : Cd.Code}
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h1)) : {a == Cd.Code.split{xd, _, yc} : Cd.Code}
          %code.eq(xc, yc, h2) : {a == Cd.Code.split{xd, xa, _} : Cd.Code}
          {==}
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.unpair{+xa, +xc}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)) : {a == Cd.Code.unpair{_, yc} : Cd.Code}
          %code.eq(xc, yc, h1) : {a == Cd.Code.unpair{xa, _} : Cd.Code}
          {==}
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.data{+xa, +xc}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)) : {a == Cd.Code.data{_, yc} : Cd.Code}
          %code.eq(xc, yc, h1) : {a == Cd.Code.data{xa, _} : Cd.Code}
          {==}
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.mat{+xa, +xk, +xh, +xm}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym))), h)
          +h2 = Q.all.r(Nm.Name.same(xk, yk), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)), h1)
          +h3 = Q.all.r(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym), h2)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym))), h)) : {a == Cd.Code.mat{_, yk, yh, ym} : Cd.Code}
          %K.same.eq(xk, yk, Q.all.l(Nm.Name.same(xk, yk), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)), h1)) : {a == Cd.Code.mat{xa, _, yh, ym} : Cd.Code}
          %code.eq(xh, yh, Q.all.l(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym), h2)) : {a == Cd.Code.mat{xa, xk, _, ym} : Cd.Code}
          %code.eq(xm, ym, h3) : {a == Cd.Code.mat{xa, xk, xh, _} : Cd.Code}
          {==}
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.case{+xa, +xk, +xn, +xh, +xm}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Bool.all(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)))), h)
          +h2 = Q.all.r(Nm.Name.same(xk, yk), u => Dr.Bool.all(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym))), h1)
          +h3 = Q.all.r(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)), h2)
          +h4 = Q.all.r(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym), h3)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Bool.all(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)))), h)) : {a == Cd.Code.case{_, yk, yn, yh, ym} : Cd.Code}
          %K.same.eq(xk, yk, Q.all.l(Nm.Name.same(xk, yk), u => Dr.Bool.all(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym))), h1)) : {a == Cd.Code.case{xa, _, yn, yh, ym} : Cd.Code}
          %N.eq.nat(xn, yn, Q.all.l(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)), h2)) : {a == Cd.Code.case{xa, xk, _, yh, ym} : Cd.Code}
          %code.eq(xh, yh, Q.all.l(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym), h3)) : {a == Cd.Code.case{xa, xk, xn, _, ym} : Cd.Code}
          %code.eq(xm, ym, h4) : {a == Cd.Code.case{xa, xk, xn, xh, _} : Cd.Code}
          {==}
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.rfl{+xa, +xc}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)) : {a == Cd.Code.rfl{_, yc} : Cd.Code}
          %code.eq(xc, yc, h1) : {a == Cd.Code.rfl{xa, _} : Cd.Code}
          {==}
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.min{+xa, +xb}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Atom.is_eq(xb, yb), h)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Atom.is_eq(xb, yb), h)) : {a == Cd.Code.min{_, yb} : Cd.Code}
          %atom.eq(xb, yb, h1) : {a == Cd.Code.min{xa, _} : Cd.Code}
          {==}
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.cut{+xw, +xc}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          +h1 = Q.all.r(Dr.Atoms.is_eq(xw, yw), u => Dr.Code.is_eq(xc, yc), h)
          %atoms.eq(xw, yw, Q.all.l(Dr.Atoms.is_eq(xw, yw), u => Dr.Code.is_eq(xc, yc), h)) : {a == Cd.Code.cut{_, yc} : Cd.Code}
          %code.eq(xc, yc, h1) : {a == Cd.Code.cut{xw, _} : Cd.Code}
          {==}
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.more{+xa, +xh, +xm}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)), h)
          +h2 = Q.all.r(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym), h1)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)), h)) : {a == Cd.Code.more{_, yh, ym} : Cd.Code}
          %code.eq(xh, yh, Q.all.l(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym), h1)) : {a == Cd.Code.more{xa, _, ym} : Cd.Code}
          %code.eq(xm, ym, h2) : {a == Cd.Code.more{xa, xh, _} : Cd.Code}
          {==}
        case Cd.Code.stuck{}:
          K.ff({a == b : Cd.Code}, h)
    case Cd.Code.stuck{}:
      match b:
        case Cd.Code.ret{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.lit{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.eval{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.app{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.apply{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.call{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.jump{_}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.push{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.tup{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.con{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.clo{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.exp{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.pap{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.open{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.split{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.unpair{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.data{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.mat{_, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.case{_, _, _, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.rfl{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.min{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.cut{_, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.more{_, _, _}:
          K.ff({a == b : Cd.Code}, h)
        case Cd.Code.stuck{}:
          {==}

# Tables
# ------

def node.eq(a: Dr.Node, b: Dr.Node, +h: R.True(Dr.Node.is_eq(a, b))) -> {a == b : Dr.Node}:
  match a:
    case Dr.Node.any{}:
      match b:
        case Dr.Node.any{}:
          {==}
        case Dr.Node.tup{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.row{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.ctor{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.norm{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.view{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.two{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.fun{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pap{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.exp{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.part{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.rest{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tail{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.open{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.prim{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pick{_, _, _, _, _}:
          K.ff({a == b : Dr.Node}, h)
    case Dr.Node.tup{+xq, +xa, +xb}:
      match b:
        case Dr.Node.any{}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tup{+yq, +ya, +yb}:
          +h1 = Q.all.r(Nt.Quan.is_eq(xq, yq), u => Dr.Bool.all(Dr.Sym.is_eq(xa, ya), u => Dr.Sym.is_eq(xb, yb)), h)
          +h2 = Q.all.r(Dr.Sym.is_eq(xa, ya), u => Dr.Sym.is_eq(xb, yb), h1)
          %quan.eq(xq, yq, Q.all.l(Nt.Quan.is_eq(xq, yq), u => Dr.Bool.all(Dr.Sym.is_eq(xa, ya), u => Dr.Sym.is_eq(xb, yb)), h)) : {a == Dr.Node.tup{_, ya, yb} : Dr.Node}
          %Q.sym.eq(xa, ya, Q.all.l(Dr.Sym.is_eq(xa, ya), u => Dr.Sym.is_eq(xb, yb), h1)) : {a == Dr.Node.tup{xq, _, yb} : Dr.Node}
          %Q.sym.eq(xb, yb, h2) : {a == Dr.Node.tup{xq, xa, _} : Dr.Node}
          {==}
        case Dr.Node.row{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.ctor{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.norm{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.view{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.two{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.fun{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pap{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.exp{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.part{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.rest{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tail{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.open{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.prim{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pick{_, _, _, _, _}:
          K.ff({a == b : Dr.Node}, h)
    case Dr.Node.row{+xw}:
      match b:
        case Dr.Node.any{}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tup{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.row{+yw}:
          %Q.syms.eq(xw, yw, h) : {a == Dr.Node.row{_} : Dr.Node}
          {==}
        case Dr.Node.ctor{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.norm{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.view{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.two{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.fun{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pap{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.exp{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.part{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.rest{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tail{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.open{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.prim{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pick{_, _, _, _, _}:
          K.ff({a == b : Dr.Node}, h)
    case Dr.Node.ctor{+xk, +xw}:
      match b:
        case Dr.Node.any{}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tup{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.row{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.ctor{+yk, +yw}:
          +h1 = Q.all.r(Nm.Name.same(xk, yk), u => Dr.Syms.is_eq(xw, yw), h)
          %K.same.eq(xk, yk, Q.all.l(Nm.Name.same(xk, yk), u => Dr.Syms.is_eq(xw, yw), h)) : {a == Dr.Node.ctor{_, yw} : Dr.Node}
          %Q.syms.eq(xw, yw, h1) : {a == Dr.Node.ctor{xk, _} : Dr.Node}
          {==}
        case Dr.Node.norm{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.view{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.two{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.fun{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pap{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.exp{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.part{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.rest{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tail{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.open{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.prim{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pick{_, _, _, _, _}:
          K.ff({a == b : Dr.Node}, h)
    case Dr.Node.norm{_}:
      K.ff({a == b : Dr.Node}, h)
    case Dr.Node.view{_, _}:
      K.ff({a == b : Dr.Node}, h)
    case Dr.Node.two{_, _, _}:
      K.ff({a == b : Dr.Node}, h)
    case Dr.Node.fun{+xd, +xf, +xw}:
      match b:
        case Dr.Node.any{}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tup{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.row{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.ctor{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.norm{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.view{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.two{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.fun{+yd, +yf, +yw}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf)), h)
          +h2 = Q.all.r(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf), h1)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf)), h)) : {a == Dr.Node.fun{_, yf, yw} : Dr.Node}
          %Q.syms.eq(xw, yw, Q.all.l(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf), h1)) : {a == Dr.Node.fun{xd, yf, _} : Dr.Node}
          %code.eq(xf, yf, h2) : {a == Dr.Node.fun{xd, _, xw} : Dr.Node}
          {==}
        case Dr.Node.pap{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.exp{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.part{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.rest{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tail{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.open{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.prim{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pick{_, _, _, _, _}:
          K.ff({a == b : Dr.Node}, h)
    case Dr.Node.pap{+xk, +xd, +xa}:
      match b:
        case Dr.Node.any{}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tup{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.row{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.ctor{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.norm{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.view{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.two{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.fun{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pap{+yk, +yd, +ya}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Sym.is_eq(xa, ya)), h)
          +h2 = Q.all.r(Nm.Name.same(xk, yk), u => Dr.Sym.is_eq(xa, ya), h1)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Sym.is_eq(xa, ya)), h)) : {a == Dr.Node.pap{yk, _, ya} : Dr.Node}
          %K.same.eq(xk, yk, Q.all.l(Nm.Name.same(xk, yk), u => Dr.Sym.is_eq(xa, ya), h1)) : {a == Dr.Node.pap{_, xd, ya} : Dr.Node}
          %Q.sym.eq(xa, ya, h2) : {a == Dr.Node.pap{xk, xd, _} : Dr.Node}
          {==}
        case Dr.Node.exp{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.part{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.rest{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tail{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.open{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.prim{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pick{_, _, _, _, _}:
          K.ff({a == b : Dr.Node}, h)
    case Dr.Node.exp{+xf, +xw}:
      match b:
        case Dr.Node.any{}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tup{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.row{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.ctor{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.norm{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.view{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.two{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.fun{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pap{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.exp{+yf, +yw}:
          +h1 = Q.all.r(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf), h)
          %Q.syms.eq(xw, yw, Q.all.l(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf), h)) : {a == Dr.Node.exp{yf, _} : Dr.Node}
          %code.eq(xf, yf, h1) : {a == Dr.Node.exp{_, xw} : Dr.Node}
          {==}
        case Dr.Node.part{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.rest{_, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.tail{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.open{_}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.prim{_, _, _}:
          K.ff({a == b : Dr.Node}, h)
        case Dr.Node.pick{_, _, _, _, _}:
          K.ff({a == b : Dr.Node}, h)
    case Dr.Node.part{_, _, _}:
      K.ff({a == b : Dr.Node}, h)
    case Dr.Node.rest{_, _}:
      K.ff({a == b : Dr.Node}, h)
    case Dr.Node.tail{_, _, _}:
      K.ff({a == b : Dr.Node}, h)
    case Dr.Node.open{_}:
      K.ff({a == b : Dr.Node}, h)
    case Dr.Node.prim{_, _, _}:
      K.ff({a == b : Dr.Node}, h)
    case Dr.Node.pick{_, _, _, _, _}:
      K.ff({a == b : Dr.Node}, h)

def ent.eq(a: Dr.Ent, b: Dr.Ent, +h: R.True(Dr.Ent.is_eq(a, b))) -> {a == b : Dr.Ent}:
  match a b:
    case Dr.Ent{+xa, +xn, +xs, +xu} Dr.Ent{+ya, +yn, +ys, +yu}:
      +h1 = Q.all.r(Dr.Sort.is_eq(xs, ys), u => Dr.Bool.all(Dr.Atom.at_eq(xa, ya), u => Dr.Bool.all(Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn))), h)
      +h2 = Q.all.r(Dr.Atom.at_eq(xa, ya), u => Dr.Bool.all(Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn)), h1)
      +h3 = Q.all.r(Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn), h2)
      %sort.eq(xs, ys, Q.all.l(Dr.Sort.is_eq(xs, ys), u => Dr.Bool.all(Dr.Atom.at_eq(xa, ya), u => Dr.Bool.all(Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn))), h)) : {a == Dr.Ent{ya, yn, _, yu} : Dr.Ent}
      %at.eq(xa, ya, Q.all.l(Dr.Atom.at_eq(xa, ya), u => Dr.Bool.all(Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn)), h1)) : {a == Dr.Ent{_, yn, xs, yu} : Dr.Ent}
      %up.eq(xu, yu, Q.all.l(Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn), h2)) : {a == Dr.Ent{xa, yn, xs, _} : Dr.Ent}
      %node.eq(xn, yn, h3) : {a == Dr.Ent{xa, _, xs, xu} : Dr.Ent}
      {==}

def maybe.eq(a: Maybe<&2, Dr.Ent>, b: Maybe<&2, Dr.Ent>, +h: R.True(Dr.Ent.maybe_eq(a, b))) -> {a == b : Maybe<&2, Dr.Ent>}:
  match a b:
    case Some{+x} Some{+y}:
      Equal.cong(Dr.Ent, Maybe<&2, Dr.Ent>, z => Some{z}, x, y, ent.eq(x, y, h))
    case None{} None{}:
      {==}
    case Some{_} None{}:
      K.ff({a == b : Maybe<&2, Dr.Ent>}, h)
    case None{} Some{_}:
      K.ff({a == b : Maybe<&2, Dr.Ent>}, h)

def ents.eq(as: Dr.Ix, bs: Dr.Ix, +h: R.True(Dr.Ents.is_eq(as, bs))) -> {as == bs : Dr.Ix}:
  match as bs:
    case Dr.Ix.tip{} Dr.Ix.tip{}:
      {==}
    case Dr.Ix.tip{} Dr.Ix.bin{_, _, _}:
      K.ff({as == bs : Dr.Ix}, h)
    case Dr.Ix.bin{_, _, _} Dr.Ix.tip{}:
      K.ff({as == bs : Dr.Ix}, h)
    case Dr.Ix.bin{+xe, +xl, +xr} Dr.Ix.bin{+ye, +yl, +yr}:
      +h1 = Q.all.r(Dr.Ent.maybe_eq(xe, ye), u => Dr.Bool.all(Dr.Ents.is_eq(xl, yl), u => Dr.Ents.is_eq(xr, yr)), h)
      +h2 = Q.all.r(Dr.Ents.is_eq(xl, yl), u => Dr.Ents.is_eq(xr, yr), h1)
      %maybe.eq(xe, ye, Q.all.l(Dr.Ent.maybe_eq(xe, ye), u => Dr.Bool.all(Dr.Ents.is_eq(xl, yl), u => Dr.Ents.is_eq(xr, yr)), h)) : {as == Dr.Ix.bin{_, yl, yr} : Dr.Ix}
      %ents.eq(xl, yl, Q.all.l(Dr.Ents.is_eq(xl, yl), u => Dr.Ents.is_eq(xr, yr), h1)) : {as == Dr.Ix.bin{xe, _, yr} : Dr.Ix}
      %ents.eq(xr, yr, h2) : {as == Dr.Ix.bin{xe, xl, _} : Dr.Ix}
      {==}

def tab.eq(a: Dr.Tab, b: Dr.Tab, +h: R.True(Dr.Tab.is_eq(a, b))) -> {a == b : Dr.Tab}:
  match a b:
    case Dr.Tab{+xe, +xm, +xn} Dr.Tab{+ye, +ym, +yn}:
      +h1 = Q.all.r(Nat.is_eq(xm, ym), u => Dr.Bool.all(Nat.is_eq(xn, yn), u => Dr.Ents.is_eq(xe, ye)), h)
      +h2 = Q.all.r(Nat.is_eq(xn, yn), u => Dr.Ents.is_eq(xe, ye), h1)
      %N.eq.nat(xm, ym, Q.all.l(Nat.is_eq(xm, ym), u => Dr.Bool.all(Nat.is_eq(xn, yn), u => Dr.Ents.is_eq(xe, ye)), h)) : {a == Dr.Tab{ye, _, yn} : Dr.Tab}
      %N.eq.nat(xn, yn, Q.all.l(Nat.is_eq(xn, yn), u => Dr.Ents.is_eq(xe, ye), h1)) : {a == Dr.Tab{ye, xm, _} : Dr.Tab}
      %ents.eq(xe, ye, h2) : {a == Dr.Tab{_, xm, xn} : Dr.Tab}
      {==}

# Templates
# ---------

def frs.eq(as: List<&2, Dr.Fr>, bs: List<&2, Dr.Fr>, +h: R.True(Dr.Frs.is_eq(as, bs))) -> {as == bs : List<&2, Dr.Fr>}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{Dr.Fr{_, _, _}, _}:
      K.ff({as == bs : List<&2, Dr.Fr>}, h)
    case Con{Dr.Fr{_, _, _}, _} Nil{}:
      K.ff({as == bs : List<&2, Dr.Fr>}, h)
    case Con{Dr.Fr{+xf, +xw, +xk}, +xr} Con{Dr.Fr{+yf, +yw, +yk}, +yr}:
      +h1 = Q.all.r(Dr.Mark.is_eq(xk, yk), u => Dr.Bool.all(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf))), h)
      +h2 = Q.all.r(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf)), h1)
      +h3 = Q.all.r(Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf), h2)
      %mark.eq(xk, yk, Q.all.l(Dr.Mark.is_eq(xk, yk), u => Dr.Bool.all(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf))), h)) : {as == Con{Dr.Fr{yf, yw, _}, yr} : List<&2, Dr.Fr>}
      %Q.syms.eq(xw, yw, Q.all.l(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf)), h1)) : {as == Con{Dr.Fr{yf, _, xk}, yr} : List<&2, Dr.Fr>}
      %frs.eq(xr, yr, Q.all.l(Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf), h2)) : {as == Con{Dr.Fr{yf, xw, xk}, _} : List<&2, Dr.Fr>}
      %code.eq(xf, yf, h3) : {as == Con{Dr.Fr{_, xw, xk}, xr} : List<&2, Dr.Fr>}
      {==}

def body.eq(a: Dr.Body, b: Dr.Body, +h: R.True(Dr.Body.is_eq(a, b))) -> {a == b : Dr.Body}:
  match a:
    case Dr.Body.fun{+xf, +xw}:
      match b:
        case Dr.Body.fun{+yf, +yw}:
          +h1 = Q.all.r(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf), h)
          %Q.syms.eq(xw, yw, Q.all.l(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf), h)) : {a == Dr.Body.fun{yf, _} : Dr.Body}
          %code.eq(xf, yf, h1) : {a == Dr.Body.fun{_, xw} : Dr.Body}
          {==}
        case Dr.Body.pap{_, _, _}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.args{_, _}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.frs{_}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.go{_, _, _, _}:
          K.ff({a == b : Dr.Body}, h)
    case Dr.Body.pap{+xk, +xd, +xa}:
      match b:
        case Dr.Body.fun{_, _}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.pap{+yk, +yd, +ya}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk)), h)
          +h2 = Q.all.r(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk), h1)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk)), h)) : {a == Dr.Body.pap{yk, _, ya} : Dr.Body}
          %Q.sym.eq(xa, ya, Q.all.l(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk), h1)) : {a == Dr.Body.pap{yk, xd, _} : Dr.Body}
          %K.same.eq(xk, yk, h2) : {a == Dr.Body.pap{_, xd, xa} : Dr.Body}
          {==}
        case Dr.Body.args{_, _}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.frs{_}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.go{_, _, _, _}:
          K.ff({a == b : Dr.Body}, h)
    case Dr.Body.args{+xk, +xa}:
      match b:
        case Dr.Body.fun{_, _}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.pap{_, _, _}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.args{+yk, +ya}:
          %Q.sym.eq(xa, ya, Q.all.l(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk), h)) : {a == Dr.Body.args{yk, _} : Dr.Body}
          %K.same.eq(xk, yk, Q.all.r(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk), h)) : {a == Dr.Body.args{_, xa} : Dr.Body}
          {==}
        case Dr.Body.frs{_}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.go{_, _, _, _}:
          K.ff({a == b : Dr.Body}, h)
    case Dr.Body.frs{+xr}:
      match b:
        case Dr.Body.fun{_, _}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.pap{_, _, _}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.args{_, _}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.frs{+yr}:
          %frs.eq(xr, yr, h) : {a == Dr.Body.frs{_} : Dr.Body}
          {==}
        case Dr.Body.go{_, _, _, _}:
          K.ff({a == b : Dr.Body}, h)
    case Dr.Body.go{+xc, +xw, +xr, +xn}:
      match b:
        case Dr.Body.fun{_, _}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.pap{_, _, _}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.args{_, _}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.frs{_}:
          K.ff({a == b : Dr.Body}, h)
        case Dr.Body.go{+yc, +yw, +yr, +yn}:
          +h1 = Q.all.r(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr))), h)
          +h2 = Q.all.r(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr)), h1)
          +h3 = Q.all.r(Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr), h2)
          %N.eq.nat(xn, yn, Q.all.l(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr))), h)) : {a == Dr.Body.go{yc, yw, yr, _} : Dr.Body}
          %Q.syms.eq(xw, yw, Q.all.l(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr)), h1)) : {a == Dr.Body.go{yc, _, yr, xn} : Dr.Body}
          %code.eq(xc, yc, Q.all.l(Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr), h2)) : {a == Dr.Body.go{_, xw, yr, xn} : Dr.Body}
          %frs.eq(xr, yr, h3) : {a == Dr.Body.go{xc, xw, _, xn} : Dr.Body}
          {==}

def tpl.eq(a: Dr.Tpl, b: Dr.Tpl, +h: R.True(Dr.Tpl.is_eq(a, b))) -> {a == b : Dr.Tpl}:
  match a b:
    case Dr.Tpl{+xw, +xb, +xt, +xs} Dr.Tpl{+yw, +yb, +yt, +ys}:
      +h1 = Q.all.r(Nt.Bool.is_eq(xs, ys), u => Dr.Bool.all(Fl.Way.is_eq(xw, yw), u => Dr.Bool.all(Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb))), h)
      +h2 = Q.all.r(Fl.Way.is_eq(xw, yw), u => Dr.Bool.all(Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb)), h1)
      +h3 = Q.all.r(Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb), h2)
      %bool.eq(xs, ys, Q.all.l(Nt.Bool.is_eq(xs, ys), u => Dr.Bool.all(Fl.Way.is_eq(xw, yw), u => Dr.Bool.all(Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb))), h)) : {a == Dr.Tpl{yw, yb, yt, _} : Dr.Tpl}
      %way.eq(xw, yw, Q.all.l(Fl.Way.is_eq(xw, yw), u => Dr.Bool.all(Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb)), h1)) : {a == Dr.Tpl{_, yb, yt, xs} : Dr.Tpl}
      %tab.eq(xt, yt, Q.all.l(Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb), h2)) : {a == Dr.Tpl{xw, yb, _, xs} : Dr.Tpl}
      %body.eq(xb, yb, h3) : {a == Dr.Tpl{xw, _, xt, xs} : Dr.Tpl}
      {==}

def W.tpl.same(a, b, h):
  tpl.eq(a, b, h)
