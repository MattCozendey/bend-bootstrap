# Drive: templates that compare equal are equal
# =============================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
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
          Equal.sym(Bool, False{}, True{}, h)
        case True{}:
          {==}

def quan.eq(a: Bk.Quan, b: Bk.Quan, h: R.True(Nt.Quan.is_eq(a, b))) -> {a == b : Bk.Quan}:
  match a:
    case Bk.Quan.Q0{}:
      match b:
        case Bk.Quan.Q0{}:
          {==}
        case Bk.Quan.Q1{}:
          Empty.absurd({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Bk.Quan.Q2{}:
          Empty.absurd({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Bk.Quan.Q1{}:
      match b:
        case Bk.Quan.Q0{}:
          Empty.absurd({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Bk.Quan.Q1{}:
          {==}
        case Bk.Quan.Q2{}:
          Empty.absurd({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Bk.Quan.Q2{}:
      match b:
        case Bk.Quan.Q0{}:
          Empty.absurd({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Bk.Quan.Q1{}:
          Empty.absurd({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Bk.Quan.Q2{}:
          {==}

def mark.eq(a: Dr.Mark, b: Dr.Mark, h: R.True(Dr.Mark.is_eq(a, b))) -> {a == b : Dr.Mark}:
  match a:
    case Dr.Mark.one{}:
      match b:
        case Dr.Mark.one{}:
          {==}
        case Dr.Mark.some{}:
          Empty.absurd({Dr.Mark.one{} == Dr.Mark.some{} : Dr.Mark}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Dr.Mark.two{}:
          Empty.absurd({Dr.Mark.one{} == Dr.Mark.two{} : Dr.Mark}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Dr.Mark.some{}:
      match b:
        case Dr.Mark.one{}:
          Empty.absurd({Dr.Mark.some{} == Dr.Mark.one{} : Dr.Mark}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Dr.Mark.some{}:
          {==}
        case Dr.Mark.two{}:
          Empty.absurd({Dr.Mark.some{} == Dr.Mark.two{} : Dr.Mark}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Dr.Mark.two{}:
      match b:
        case Dr.Mark.one{}:
          Empty.absurd({Dr.Mark.two{} == Dr.Mark.one{} : Dr.Mark}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Dr.Mark.some{}:
          Empty.absurd({Dr.Mark.two{} == Dr.Mark.some{} : Dr.Mark}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Dr.Mark.two{}:
          {==}

def way.eq(a: Fl.Way, b: Fl.Way, h: R.True(Fl.Way.is_eq(a, b))) -> {a == b : Fl.Way}:
  match a:
    case Fl.Way.run{}:
      match b:
        case Fl.Way.run{}:
          {==}
        case Fl.Way.fun{d}:
          Empty.absurd({Fl.Way.run{} == Fl.Way.fun{d} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.exp{}:
          Empty.absurd({Fl.Way.run{} == Fl.Way.exp{} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.frame{}:
          Empty.absurd({Fl.Way.run{} == Fl.Way.frame{} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Fl.Way.fun{d}:
      match d:
        case False{}:
          match b:
            case Fl.Way.run{}:
              Empty.absurd({Fl.Way.fun{False{}} == Fl.Way.run{} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case Fl.Way.fun{d}:
              match d:
                case False{}:
                  {==}
                case True{}:
                  Empty.absurd({Fl.Way.fun{False{}} == Fl.Way.fun{True{}} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case Fl.Way.exp{}:
              Empty.absurd({Fl.Way.fun{False{}} == Fl.Way.exp{} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case Fl.Way.frame{}:
              Empty.absurd({Fl.Way.fun{False{}} == Fl.Way.frame{} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case True{}:
          match b:
            case Fl.Way.run{}:
              Empty.absurd({Fl.Way.fun{True{}} == Fl.Way.run{} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case Fl.Way.fun{d}:
              match d:
                case False{}:
                  Empty.absurd({Fl.Way.fun{True{}} == Fl.Way.fun{False{}} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
                case True{}:
                  {==}
            case Fl.Way.exp{}:
              Empty.absurd({Fl.Way.fun{True{}} == Fl.Way.exp{} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
            case Fl.Way.frame{}:
              Empty.absurd({Fl.Way.fun{True{}} == Fl.Way.frame{} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Fl.Way.exp{}:
      match b:
        case Fl.Way.run{}:
          Empty.absurd({Fl.Way.exp{} == Fl.Way.run{} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.fun{d}:
          Empty.absurd({Fl.Way.exp{} == Fl.Way.fun{d} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.exp{}:
          {==}
        case Fl.Way.frame{}:
          Empty.absurd({Fl.Way.exp{} == Fl.Way.frame{} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Fl.Way.frame{}:
      match b:
        case Fl.Way.run{}:
          Empty.absurd({Fl.Way.frame{} == Fl.Way.run{} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.fun{d}:
          Empty.absurd({Fl.Way.frame{} == Fl.Way.fun{d} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.exp{}:
          Empty.absurd({Fl.Way.frame{} == Fl.Way.exp{} : Fl.Way}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Fl.Way.frame{}:
          {==}

def sort.eq(a: Dr.Sort, b: Dr.Sort, h: R.True(Dr.Sort.is_eq(a, b))) -> {a == b : Dr.Sort}:
  ?TODO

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
          Empty.absurd({None{} == Some{value} : Maybe<&2, Nat>}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Some{value}:
      match b:
        case None{}:
          Empty.absurd({Some{value} == None{} : Maybe<&2, Nat>}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Some{value1}:
          +value = value
          +value1 = value1
          up.eq.g1(value, value1, Nat.cmp(value, value1), {==}, h)

def at.eq(a: Maybe<&2, Fl.Atom>, b: Maybe<&2, Fl.Atom>, h: R.True(Dr.Atom.at_eq(a, b))) -> {a == b : Maybe<&2, Fl.Atom>}:
  ?TODO

# Codes
# -----

def atom.eq(a: Cd.Atom, b: Cd.Atom, h: R.True(Dr.Atom.is_eq(a, b))) -> {a == b : Cd.Atom}:
  ?TODO

def atoms.eq(as: List<&2, Cd.Atom>, bs: List<&2, Cd.Atom>, +h: R.True(Dr.Atoms.is_eq(as, bs))) -> {as == bs : List<&2, Cd.Atom>}:
  ?TODO

def lit.eq(a: Cd.Val, b: Cd.Val, +h: R.True(Dr.Lit.is_eq(a, b))) -> {a == b : Cd.Val}:
  ?TODO
