# Drive: templates that compare equal are equal
# =============================================

import Base
import ../../../Shared/tree.bend as Tr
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

def sort.eq(a: Dr.Sort, b: Dr.Sort, +h: R.True(Dr.Sort.is_eq(a, b))) -> {a == b : Dr.Sort}:
  match a:
    case Dr.Sort.any{}:
      match b:
        case Dr.Sort.any{}:
          {==}
        case Dr.Sort.free{}:
          K.ff({Dr.Sort.any{} == Dr.Sort.free{} : Dr.Sort}, h)
        case Dr.Sort.data{}:
          K.ff({Dr.Sort.any{} == Dr.Sort.data{} : Dr.Sort}, h)
        case Dr.Sort.num{+yt}:
          K.ff({Dr.Sort.any{} == Dr.Sort.num{yt} : Dr.Sort}, h)
    case Dr.Sort.free{}:
      match b:
        case Dr.Sort.any{}:
          K.ff({Dr.Sort.free{} == Dr.Sort.any{} : Dr.Sort}, h)
        case Dr.Sort.free{}:
          {==}
        case Dr.Sort.data{}:
          K.ff({Dr.Sort.free{} == Dr.Sort.data{} : Dr.Sort}, h)
        case Dr.Sort.num{+yt}:
          K.ff({Dr.Sort.free{} == Dr.Sort.num{yt} : Dr.Sort}, h)
    case Dr.Sort.data{}:
      match b:
        case Dr.Sort.any{}:
          K.ff({Dr.Sort.data{} == Dr.Sort.any{} : Dr.Sort}, h)
        case Dr.Sort.free{}:
          K.ff({Dr.Sort.data{} == Dr.Sort.free{} : Dr.Sort}, h)
        case Dr.Sort.data{}:
          {==}
        case Dr.Sort.num{+yt}:
          K.ff({Dr.Sort.data{} == Dr.Sort.num{yt} : Dr.Sort}, h)
    case Dr.Sort.num{+xt}:
      match b:
        case Dr.Sort.any{}:
          K.ff({Dr.Sort.num{xt} == Dr.Sort.any{} : Dr.Sort}, h)
        case Dr.Sort.free{}:
          K.ff({Dr.Sort.num{xt} == Dr.Sort.free{} : Dr.Sort}, h)
        case Dr.Sort.data{}:
          K.ff({Dr.Sort.num{xt} == Dr.Sort.data{} : Dr.Sort}, h)
        case Dr.Sort.num{+yt}:
          %N.num.eq(xt, yt, h) : {Dr.Sort.num{xt} == Dr.Sort.num{_} : Dr.Sort}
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
          Empty.absurd({None{} == Some{value} : Maybe<&2, Nat>}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Some{value}:
      match b:
        case None{}:
          Empty.absurd({Some{value} == None{} : Maybe<&2, Nat>}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Some{value1}:
          +value = value
          +value1 = value1
          up.eq.g1(value, value1, Nat.cmp(value, value1), {==}, h)

def at.eq(a: Maybe<&2, Fl.Atom>, b: Maybe<&2, Fl.Atom>, +h: R.True(Dr.Atom.at_eq(a, b))) -> {a == b : Maybe<&2, Fl.Atom>}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{Fl.Atom.loc{+y}}:
      K.ff({None{} == Some{Fl.Atom.loc{y}} : Maybe<&2, Fl.Atom>}, h)
    case None{} Some{Fl.Atom.imm{+y}}:
      K.ff({None{} == Some{Fl.Atom.imm{y}} : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.loc{+x}} None{}:
      K.ff({Some{Fl.Atom.loc{x}} == None{} : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.loc{+x}} Some{Fl.Atom.loc{+y}}:
      %N.eq.nat(x, y, h) : {Some{Fl.Atom.loc{x}} == Some{Fl.Atom.loc{_}} : Maybe<&2, Fl.Atom>}
      {==}
    case Some{Fl.Atom.loc{+x}} Some{Fl.Atom.imm{+y}}:
      K.ff({Some{Fl.Atom.loc{x}} == Some{Fl.Atom.imm{y}} : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.imm{+x}} None{}:
      K.ff({Some{Fl.Atom.imm{x}} == None{} : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.imm{+x}} Some{Fl.Atom.loc{+y}}:
      K.ff({Some{Fl.Atom.imm{x}} == Some{Fl.Atom.loc{y}} : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.imm{+x}} Some{Fl.Atom.imm{+y}}:
      %Q.val.eq(x, y, h) : {Some{Fl.Atom.imm{x}} == Some{Fl.Atom.imm{_}} : Maybe<&2, Fl.Atom>}
      {==}

# Codes
# -----

def atom.eq(a: Cd.Atom, b: Cd.Atom, +h: R.True(Dr.Atom.is_eq(a, b))) -> {a == b : Cd.Atom}:
  match a:
    case Cd.Atom.loc{+xi}:
      match b:
        case Cd.Atom.loc{+yi}:
          %N.eq.nat(xi, yi, h) : {Cd.Atom.loc{xi} == Cd.Atom.loc{_} : Cd.Atom}
          {==}
        case Cd.Atom.lab{+yk}:
          K.ff({Cd.Atom.loc{xi} == Cd.Atom.lab{yk} : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K.ff({Cd.Atom.loc{xi} == Cd.Atom.rfl{} : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K.ff({Cd.Atom.loc{xi} == Cd.Atom.opq{} : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K.ff({Cd.Atom.loc{xi} == Cd.Atom.nil{} : Cd.Atom}, h)
        case Cd.Atom.glo{+yk}:
          K.ff({Cd.Atom.loc{xi} == Cd.Atom.glo{yk} : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K.ff({Cd.Atom.loc{xi} == Cd.Atom.bad{} : Cd.Atom}, h)
    case Cd.Atom.lab{+xk}:
      match b:
        case Cd.Atom.loc{+yi}:
          K.ff({Cd.Atom.lab{xk} == Cd.Atom.loc{yi} : Cd.Atom}, h)
        case Cd.Atom.lab{+yk}:
          %K.same.eq(xk, yk, h) : {Cd.Atom.lab{xk} == Cd.Atom.lab{_} : Cd.Atom}
          {==}
        case Cd.Atom.rfl{}:
          K.ff({Cd.Atom.lab{xk} == Cd.Atom.rfl{} : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K.ff({Cd.Atom.lab{xk} == Cd.Atom.opq{} : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K.ff({Cd.Atom.lab{xk} == Cd.Atom.nil{} : Cd.Atom}, h)
        case Cd.Atom.glo{+yk}:
          K.ff({Cd.Atom.lab{xk} == Cd.Atom.glo{yk} : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K.ff({Cd.Atom.lab{xk} == Cd.Atom.bad{} : Cd.Atom}, h)
    case Cd.Atom.rfl{}:
      match b:
        case Cd.Atom.loc{+yi}:
          K.ff({Cd.Atom.rfl{} == Cd.Atom.loc{yi} : Cd.Atom}, h)
        case Cd.Atom.lab{+yk}:
          K.ff({Cd.Atom.rfl{} == Cd.Atom.lab{yk} : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          {==}
        case Cd.Atom.opq{}:
          K.ff({Cd.Atom.rfl{} == Cd.Atom.opq{} : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K.ff({Cd.Atom.rfl{} == Cd.Atom.nil{} : Cd.Atom}, h)
        case Cd.Atom.glo{+yk}:
          K.ff({Cd.Atom.rfl{} == Cd.Atom.glo{yk} : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K.ff({Cd.Atom.rfl{} == Cd.Atom.bad{} : Cd.Atom}, h)
    case Cd.Atom.opq{}:
      match b:
        case Cd.Atom.loc{+yi}:
          K.ff({Cd.Atom.opq{} == Cd.Atom.loc{yi} : Cd.Atom}, h)
        case Cd.Atom.lab{+yk}:
          K.ff({Cd.Atom.opq{} == Cd.Atom.lab{yk} : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K.ff({Cd.Atom.opq{} == Cd.Atom.rfl{} : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          {==}
        case Cd.Atom.nil{}:
          K.ff({Cd.Atom.opq{} == Cd.Atom.nil{} : Cd.Atom}, h)
        case Cd.Atom.glo{+yk}:
          K.ff({Cd.Atom.opq{} == Cd.Atom.glo{yk} : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K.ff({Cd.Atom.opq{} == Cd.Atom.bad{} : Cd.Atom}, h)
    case Cd.Atom.nil{}:
      match b:
        case Cd.Atom.loc{+yi}:
          K.ff({Cd.Atom.nil{} == Cd.Atom.loc{yi} : Cd.Atom}, h)
        case Cd.Atom.lab{+yk}:
          K.ff({Cd.Atom.nil{} == Cd.Atom.lab{yk} : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K.ff({Cd.Atom.nil{} == Cd.Atom.rfl{} : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K.ff({Cd.Atom.nil{} == Cd.Atom.opq{} : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          {==}
        case Cd.Atom.glo{+yk}:
          K.ff({Cd.Atom.nil{} == Cd.Atom.glo{yk} : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K.ff({Cd.Atom.nil{} == Cd.Atom.bad{} : Cd.Atom}, h)
    case Cd.Atom.glo{+xk}:
      match b:
        case Cd.Atom.loc{+yi}:
          K.ff({Cd.Atom.glo{xk} == Cd.Atom.loc{yi} : Cd.Atom}, h)
        case Cd.Atom.lab{+yk}:
          K.ff({Cd.Atom.glo{xk} == Cd.Atom.lab{yk} : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K.ff({Cd.Atom.glo{xk} == Cd.Atom.rfl{} : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K.ff({Cd.Atom.glo{xk} == Cd.Atom.opq{} : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K.ff({Cd.Atom.glo{xk} == Cd.Atom.nil{} : Cd.Atom}, h)
        case Cd.Atom.glo{+yk}:
          %K.same.eq(xk, yk, h) : {Cd.Atom.glo{xk} == Cd.Atom.glo{_} : Cd.Atom}
          {==}
        case Cd.Atom.bad{}:
          K.ff({Cd.Atom.glo{xk} == Cd.Atom.bad{} : Cd.Atom}, h)
    case Cd.Atom.bad{}:
      match b:
        case Cd.Atom.loc{+yi}:
          K.ff({Cd.Atom.bad{} == Cd.Atom.loc{yi} : Cd.Atom}, h)
        case Cd.Atom.lab{+yk}:
          K.ff({Cd.Atom.bad{} == Cd.Atom.lab{yk} : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K.ff({Cd.Atom.bad{} == Cd.Atom.rfl{} : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K.ff({Cd.Atom.bad{} == Cd.Atom.opq{} : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K.ff({Cd.Atom.bad{} == Cd.Atom.nil{} : Cd.Atom}, h)
        case Cd.Atom.glo{+yk}:
          K.ff({Cd.Atom.bad{} == Cd.Atom.glo{yk} : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          {==}

def atoms.eq(as: List<&2, Cd.Atom>, bs: List<&2, Cd.Atom>, +h: R.True(Dr.Atoms.is_eq(as, bs))) -> {as == bs : List<&2, Cd.Atom>}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+ya, +yr}:
      K.ff({Nil{} == Con{ya, yr} : List<&2, Cd.Atom>}, h)
    case Con{+xa, +xr} Nil{}:
      K.ff({Con{xa, xr} == Nil{} : List<&2, Cd.Atom>}, h)
    case Con{+xa, +xr} Con{+ya, +yr}:
      +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Atoms.is_eq(xr, yr), h)
      %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Atoms.is_eq(xr, yr), h)) : {Con{xa, xr} == Con{_, yr} : List<&2, Cd.Atom>}
      %atoms.eq(xr, yr, h1) : {Con{xa, xr} == Con{xa, _} : List<&2, Cd.Atom>}
      {==}

def lit.eq(a: Cd.Val, b: Cd.Val, +h: R.True(Dr.Lit.is_eq(a, b))) -> {a == b : Cd.Val}:
  match a:
    case Cd.Val.lab{+xk}:
      match b:
        case Cd.Val.lab{+yk}:
          %K.same.eq(xk, yk, h) : {Cd.Val.lab{xk} == Cd.Val.lab{_} : Cd.Val}
          {==}
        case Cd.Val.rfl{}:
          K.ff({Cd.Val.lab{xk} == Cd.Val.rfl{} : Cd.Val}, h)
        case Cd.Val.opq{}:
          K.ff({Cd.Val.lab{xk} == Cd.Val.opq{} : Cd.Val}, h)
        case Cd.Val.tup{+yq, +ya, +yb}:
          K.ff({Cd.Val.lab{xk} == Cd.Val.tup{yq, ya, yb} : Cd.Val}, h)
        case Cd.Val.fun{+yd, +yf, +yw}:
          K.ff({Cd.Val.lab{xk} == Cd.Val.fun{yd, yf, yw} : Cd.Val}, h)
        case Cd.Val.exp{+yf, +yw}:
          K.ff({Cd.Val.lab{xk} == Cd.Val.exp{yf, yw} : Cd.Val}, h)
        case Cd.Val.pap{+yk, +yd, +yw}:
          K.ff({Cd.Val.lab{xk} == Cd.Val.pap{yk, yd, yw} : Cd.Val}, h)
        case Cd.Val.nil{}:
          K.ff({Cd.Val.lab{xk} == Cd.Val.nil{} : Cd.Val}, h)
        case Cd.Val.con{+ya, +yb}:
          K.ff({Cd.Val.lab{xk} == Cd.Val.con{ya, yb} : Cd.Val}, h)
    case Cd.Val.rfl{}:
      match b:
        case Cd.Val.lab{+yk}:
          K.ff({Cd.Val.rfl{} == Cd.Val.lab{yk} : Cd.Val}, h)
        case Cd.Val.rfl{}:
          {==}
        case Cd.Val.opq{}:
          K.ff({Cd.Val.rfl{} == Cd.Val.opq{} : Cd.Val}, h)
        case Cd.Val.tup{+yq, +ya, +yb}:
          K.ff({Cd.Val.rfl{} == Cd.Val.tup{yq, ya, yb} : Cd.Val}, h)
        case Cd.Val.fun{+yd, +yf, +yw}:
          K.ff({Cd.Val.rfl{} == Cd.Val.fun{yd, yf, yw} : Cd.Val}, h)
        case Cd.Val.exp{+yf, +yw}:
          K.ff({Cd.Val.rfl{} == Cd.Val.exp{yf, yw} : Cd.Val}, h)
        case Cd.Val.pap{+yk, +yd, +yw}:
          K.ff({Cd.Val.rfl{} == Cd.Val.pap{yk, yd, yw} : Cd.Val}, h)
        case Cd.Val.nil{}:
          K.ff({Cd.Val.rfl{} == Cd.Val.nil{} : Cd.Val}, h)
        case Cd.Val.con{+ya, +yb}:
          K.ff({Cd.Val.rfl{} == Cd.Val.con{ya, yb} : Cd.Val}, h)
    case Cd.Val.opq{}:
      K.ff({Cd.Val.opq{} == b : Cd.Val}, h)
    case Cd.Val.tup{+xq, +xa, +xb}:
      match b:
        case Cd.Val.lab{+yk}:
          K.ff({Cd.Val.tup{xq, xa, xb} == Cd.Val.lab{yk} : Cd.Val}, h)
        case Cd.Val.rfl{}:
          K.ff({Cd.Val.tup{xq, xa, xb} == Cd.Val.rfl{} : Cd.Val}, h)
        case Cd.Val.opq{}:
          K.ff({Cd.Val.tup{xq, xa, xb} == Cd.Val.opq{} : Cd.Val}, h)
        case Cd.Val.tup{+yq, +ya, +yb}:
          +h1 = Q.all.r(Nt.Quan.is_eq(xq, yq), u => Dr.Bool.all(Dr.Lit.is_eq(xa, ya), u => Dr.Lit.is_eq(xb, yb)), h)
          +h2 = Q.all.r(Dr.Lit.is_eq(xa, ya), u => Dr.Lit.is_eq(xb, yb), h1)
          %quan.eq(xq, yq, Q.all.l(Nt.Quan.is_eq(xq, yq), u => Dr.Bool.all(Dr.Lit.is_eq(xa, ya), u => Dr.Lit.is_eq(xb, yb)), h)) : {Cd.Val.tup{xq, xa, xb} == Cd.Val.tup{_, ya, yb} : Cd.Val}
          %lit.eq(xa, ya, Q.all.l(Dr.Lit.is_eq(xa, ya), u => Dr.Lit.is_eq(xb, yb), h1)) : {Cd.Val.tup{xq, xa, xb} == Cd.Val.tup{xq, _, yb} : Cd.Val}
          %lit.eq(xb, yb, h2) : {Cd.Val.tup{xq, xa, xb} == Cd.Val.tup{xq, xa, _} : Cd.Val}
          {==}
        case Cd.Val.fun{+yd, +yf, +yw}:
          K.ff({Cd.Val.tup{xq, xa, xb} == Cd.Val.fun{yd, yf, yw} : Cd.Val}, h)
        case Cd.Val.exp{+yf, +yw}:
          K.ff({Cd.Val.tup{xq, xa, xb} == Cd.Val.exp{yf, yw} : Cd.Val}, h)
        case Cd.Val.pap{+yk, +yd, +yw}:
          K.ff({Cd.Val.tup{xq, xa, xb} == Cd.Val.pap{yk, yd, yw} : Cd.Val}, h)
        case Cd.Val.nil{}:
          K.ff({Cd.Val.tup{xq, xa, xb} == Cd.Val.nil{} : Cd.Val}, h)
        case Cd.Val.con{+ya, +yb}:
          K.ff({Cd.Val.tup{xq, xa, xb} == Cd.Val.con{ya, yb} : Cd.Val}, h)
    case Cd.Val.fun{+xd, +xf, +xw}:
      K.ff({Cd.Val.fun{xd, xf, xw} == b : Cd.Val}, h)
    case Cd.Val.exp{+xf, +xw}:
      K.ff({Cd.Val.exp{xf, xw} == b : Cd.Val}, h)
    case Cd.Val.pap{+xk, +xd, +xw}:
      K.ff({Cd.Val.pap{xk, xd, xw} == b : Cd.Val}, h)
    case Cd.Val.nil{}:
      K.ff({Cd.Val.nil{} == b : Cd.Val}, h)
    case Cd.Val.con{+xa, +xb}:
      K.ff({Cd.Val.con{xa, xb} == b : Cd.Val}, h)

def code.eq(a: Cd.Code, b: Cd.Code, +h: R.True(Dr.Code.is_eq(a, b))) -> {a == b : Cd.Code}:
  match a:
    case Cd.Code.ret{+xa}:
      match b:
        case Cd.Code.ret{+ya}:
          %atom.eq(xa, ya, h) : {Cd.Code.ret{xa} == Cd.Code.ret{_} : Cd.Code}
          {==}
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.ret{xa} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.lit{+xv}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          %lit.eq(xv, yv, h) : {Cd.Code.lit{xv} == Cd.Code.lit{_} : Cd.Code}
          {==}
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.lit{xv} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.eval{+xa}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          %atom.eq(xa, ya, h) : {Cd.Code.eval{xa} == Cd.Code.eval{_} : Cd.Code}
          {==}
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.eval{xa} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.app{+xd, +xf, +xa}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya)), h)
          +h2 = Q.all.r(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya), h1)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya)), h)) : {Cd.Code.app{xd, xf, xa} == Cd.Code.app{_, yf, ya} : Cd.Code}
          %atom.eq(xf, yf, Q.all.l(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya), h1)) : {Cd.Code.app{xd, xf, xa} == Cd.Code.app{xd, _, ya} : Cd.Code}
          %atom.eq(xa, ya, h2) : {Cd.Code.app{xd, xf, xa} == Cd.Code.app{xd, xf, _} : Cd.Code}
          {==}
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.app{xd, xf, xa} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.apply{+xd, +xf, +xa}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya)), h)
          +h2 = Q.all.r(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya), h1)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya)), h)) : {Cd.Code.apply{xd, xf, xa} == Cd.Code.apply{_, yf, ya} : Cd.Code}
          %atom.eq(xf, yf, Q.all.l(Dr.Atom.is_eq(xf, yf), u => Dr.Atom.is_eq(xa, ya), h1)) : {Cd.Code.apply{xd, xf, xa} == Cd.Code.apply{xd, _, ya} : Cd.Code}
          %atom.eq(xa, ya, h2) : {Cd.Code.apply{xd, xf, xa} == Cd.Code.apply{xd, xf, _} : Cd.Code}
          {==}
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.apply{xd, xf, xa} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.call{+xk, +xw}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          +h1 = Q.all.r(Nm.Name.same(xk, yk), u => Dr.Atoms.is_eq(xw, yw), h)
          %K.same.eq(xk, yk, Q.all.l(Nm.Name.same(xk, yk), u => Dr.Atoms.is_eq(xw, yw), h)) : {Cd.Code.call{xk, xw} == Cd.Code.call{_, yw} : Cd.Code}
          %atoms.eq(xw, yw, h1) : {Cd.Code.call{xk, xw} == Cd.Code.call{xk, _} : Cd.Code}
          {==}
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.call{xk, xw} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.jump{+xk}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          %K.same.eq(xk, yk, h) : {Cd.Code.jump{xk} == Cd.Code.jump{_} : Cd.Code}
          {==}
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.jump{xk} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.push{+xf, +xw, +xc}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          +h1 = Q.all.r(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc)), h)
          +h2 = Q.all.r(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc), h1)
          %atoms.eq(xw, yw, Q.all.l(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc)), h)) : {Cd.Code.push{xf, xw, xc} == Cd.Code.push{yf, _, yc} : Cd.Code}
          %code.eq(xf, yf, Q.all.l(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc), h1)) : {Cd.Code.push{xf, xw, xc} == Cd.Code.push{_, xw, yc} : Cd.Code}
          %code.eq(xc, yc, h2) : {Cd.Code.push{xf, xw, xc} == Cd.Code.push{xf, xw, _} : Cd.Code}
          {==}
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.push{xf, xw, xc} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.tup{+xq, +xa, +xb, +xc}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          +h1 = Q.all.r(Nt.Quan.is_eq(xq, yq), u => Dr.Bool.all(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc))), h)
          +h2 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc)), h1)
          +h3 = Q.all.r(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc), h2)
          %quan.eq(xq, yq, Q.all.l(Nt.Quan.is_eq(xq, yq), u => Dr.Bool.all(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc))), h)) : {Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.tup{_, ya, yb, yc} : Cd.Code}
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc)), h1)) : {Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.tup{xq, _, yb, yc} : Cd.Code}
          %atom.eq(xb, yb, Q.all.l(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc), h2)) : {Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.tup{xq, xa, _, yc} : Cd.Code}
          %code.eq(xc, yc, h3) : {Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.tup{xq, xa, xb, _} : Cd.Code}
          {==}
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.tup{xq, xa, xb, xc} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.con{+xa, +xb, +xc}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc)), h)
          +h2 = Q.all.r(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc), h1)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc)), h)) : {Cd.Code.con{xa, xb, xc} == Cd.Code.con{_, yb, yc} : Cd.Code}
          %atom.eq(xb, yb, Q.all.l(Dr.Atom.is_eq(xb, yb), u => Dr.Code.is_eq(xc, yc), h1)) : {Cd.Code.con{xa, xb, xc} == Cd.Code.con{xa, _, yc} : Cd.Code}
          %code.eq(xc, yc, h2) : {Cd.Code.con{xa, xb, xc} == Cd.Code.con{xa, xb, _} : Cd.Code}
          {==}
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.con{xa, xb, xc} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.clo{+xd, +xf, +xw, +xc}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc))), h)
          +h2 = Q.all.r(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc)), h1)
          +h3 = Q.all.r(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc), h2)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc))), h)) : {Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.clo{_, yf, yw, yc} : Cd.Code}
          %atoms.eq(xw, yw, Q.all.l(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc)), h1)) : {Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.clo{xd, yf, _, yc} : Cd.Code}
          %code.eq(xf, yf, Q.all.l(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc), h2)) : {Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.clo{xd, _, xw, yc} : Cd.Code}
          %code.eq(xc, yc, h3) : {Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.clo{xd, xf, xw, _} : Cd.Code}
          {==}
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.clo{xd, xf, xw, xc} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.exp{+xf, +xw, +xc}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          +h1 = Q.all.r(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc)), h)
          +h2 = Q.all.r(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc), h1)
          %atoms.eq(xw, yw, Q.all.l(Dr.Atoms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc)), h)) : {Cd.Code.exp{xf, xw, xc} == Cd.Code.exp{yf, _, yc} : Cd.Code}
          %code.eq(xf, yf, Q.all.l(Dr.Code.is_eq(xf, yf), u => Dr.Code.is_eq(xc, yc), h1)) : {Cd.Code.exp{xf, xw, xc} == Cd.Code.exp{_, xw, yc} : Cd.Code}
          %code.eq(xc, yc, h2) : {Cd.Code.exp{xf, xw, xc} == Cd.Code.exp{xf, xw, _} : Cd.Code}
          {==}
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.exp{xf, xw, xc} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.pap{+xk, +xd, +xa, +xc}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc))), h)
          +h2 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc)), h1)
          +h3 = Q.all.r(Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc), h2)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc))), h)) : {Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.pap{yk, _, ya, yc} : Cd.Code}
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc)), h1)) : {Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.pap{yk, xd, _, yc} : Cd.Code}
          %K.same.eq(xk, yk, Q.all.l(Nm.Name.same(xk, yk), u => Dr.Code.is_eq(xc, yc), h2)) : {Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.pap{_, xd, xa, yc} : Cd.Code}
          %code.eq(xc, yc, h3) : {Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.pap{xk, xd, xa, _} : Cd.Code}
          {==}
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.pap{xk, xd, xa, xc} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.open{+xa, +xc}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)) : {Cd.Code.open{xa, xc} == Cd.Code.open{_, yc} : Cd.Code}
          %code.eq(xc, yc, h1) : {Cd.Code.open{xa, xc} == Cd.Code.open{xa, _} : Cd.Code}
          {==}
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.open{xa, xc} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.split{+xd, +xa, +xc}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc)), h)
          +h2 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h1)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc)), h)) : {Cd.Code.split{xd, xa, xc} == Cd.Code.split{_, ya, yc} : Cd.Code}
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h1)) : {Cd.Code.split{xd, xa, xc} == Cd.Code.split{xd, _, yc} : Cd.Code}
          %code.eq(xc, yc, h2) : {Cd.Code.split{xd, xa, xc} == Cd.Code.split{xd, xa, _} : Cd.Code}
          {==}
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.split{xd, xa, xc} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.unpair{+xa, +xc}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)) : {Cd.Code.unpair{xa, xc} == Cd.Code.unpair{_, yc} : Cd.Code}
          %code.eq(xc, yc, h1) : {Cd.Code.unpair{xa, xc} == Cd.Code.unpair{xa, _} : Cd.Code}
          {==}
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.unpair{xa, xc} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.data{+xa, +xc}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)) : {Cd.Code.data{xa, xc} == Cd.Code.data{_, yc} : Cd.Code}
          %code.eq(xc, yc, h1) : {Cd.Code.data{xa, xc} == Cd.Code.data{xa, _} : Cd.Code}
          {==}
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.data{xa, xc} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.mat{+xa, +xk, +xh, +xm}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym))), h)
          +h2 = Q.all.r(Nm.Name.same(xk, yk), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)), h1)
          +h3 = Q.all.r(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym), h2)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym))), h)) : {Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.mat{_, yk, yh, ym} : Cd.Code}
          %K.same.eq(xk, yk, Q.all.l(Nm.Name.same(xk, yk), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)), h1)) : {Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.mat{xa, _, yh, ym} : Cd.Code}
          %code.eq(xh, yh, Q.all.l(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym), h2)) : {Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.mat{xa, xk, _, ym} : Cd.Code}
          %code.eq(xm, ym, h3) : {Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.mat{xa, xk, xh, _} : Cd.Code}
          {==}
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.mat{xa, xk, xh, xm} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.case{+xa, +xk, +xn, +xh, +xm}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Bool.all(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)))), h)
          +h2 = Q.all.r(Nm.Name.same(xk, yk), u => Dr.Bool.all(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym))), h1)
          +h3 = Q.all.r(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)), h2)
          +h4 = Q.all.r(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym), h3)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Bool.all(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)))), h)) : {Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.case{_, yk, yn, yh, ym} : Cd.Code}
          %K.same.eq(xk, yk, Q.all.l(Nm.Name.same(xk, yk), u => Dr.Bool.all(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym))), h1)) : {Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.case{xa, _, yn, yh, ym} : Cd.Code}
          %N.eq.nat(xn, yn, Q.all.l(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)), h2)) : {Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.case{xa, xk, _, yh, ym} : Cd.Code}
          %code.eq(xh, yh, Q.all.l(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym), h3)) : {Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.case{xa, xk, xn, _, ym} : Cd.Code}
          %code.eq(xm, ym, h4) : {Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.case{xa, xk, xn, xh, _} : Cd.Code}
          {==}
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.case{xa, xk, xn, xh, xm} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.rfl{+xa, +xc}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Code.is_eq(xc, yc), h)) : {Cd.Code.rfl{xa, xc} == Cd.Code.rfl{_, yc} : Cd.Code}
          %code.eq(xc, yc, h1) : {Cd.Code.rfl{xa, xc} == Cd.Code.rfl{xa, _} : Cd.Code}
          {==}
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.rfl{xa, xc} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.min{+xa, +xb}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Atom.is_eq(xb, yb), h)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Atom.is_eq(xb, yb), h)) : {Cd.Code.min{xa, xb} == Cd.Code.min{_, yb} : Cd.Code}
          %atom.eq(xb, yb, h1) : {Cd.Code.min{xa, xb} == Cd.Code.min{xa, _} : Cd.Code}
          {==}
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.min{xa, xb} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.cut{+xw, +xc}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          +h1 = Q.all.r(Dr.Atoms.is_eq(xw, yw), u => Dr.Code.is_eq(xc, yc), h)
          %atoms.eq(xw, yw, Q.all.l(Dr.Atoms.is_eq(xw, yw), u => Dr.Code.is_eq(xc, yc), h)) : {Cd.Code.cut{xw, xc} == Cd.Code.cut{_, yc} : Cd.Code}
          %code.eq(xc, yc, h1) : {Cd.Code.cut{xw, xc} == Cd.Code.cut{xw, _} : Cd.Code}
          {==}
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.cut{xw, xc} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.more{+xa, +xh, +xm}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          +h1 = Q.all.r(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)), h)
          +h2 = Q.all.r(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym), h1)
          %atom.eq(xa, ya, Q.all.l(Dr.Atom.is_eq(xa, ya), u => Dr.Bool.all(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym)), h)) : {Cd.Code.more{xa, xh, xm} == Cd.Code.more{_, yh, ym} : Cd.Code}
          %code.eq(xh, yh, Q.all.l(Dr.Code.is_eq(xh, yh), u => Dr.Code.is_eq(xm, ym), h1)) : {Cd.Code.more{xa, xh, xm} == Cd.Code.more{xa, _, ym} : Cd.Code}
          %code.eq(xm, ym, h2) : {Cd.Code.more{xa, xh, xm} == Cd.Code.more{xa, xh, _} : Cd.Code}
          {==}
        case Cd.Code.stuck{}:
          K.ff({Cd.Code.more{xa, xh, xm} == Cd.Code.stuck{} : Cd.Code}, h)
    case Cd.Code.stuck{}:
      match b:
        case Cd.Code.ret{+ya}:
          K.ff({Cd.Code.stuck{} == Cd.Code.ret{ya} : Cd.Code}, h)
        case Cd.Code.lit{+yv}:
          K.ff({Cd.Code.stuck{} == Cd.Code.lit{yv} : Cd.Code}, h)
        case Cd.Code.eval{+ya}:
          K.ff({Cd.Code.stuck{} == Cd.Code.eval{ya} : Cd.Code}, h)
        case Cd.Code.app{+yd, +yf, +ya}:
          K.ff({Cd.Code.stuck{} == Cd.Code.app{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.apply{+yd, +yf, +ya}:
          K.ff({Cd.Code.stuck{} == Cd.Code.apply{yd, yf, ya} : Cd.Code}, h)
        case Cd.Code.call{+yk, +yw}:
          K.ff({Cd.Code.stuck{} == Cd.Code.call{yk, yw} : Cd.Code}, h)
        case Cd.Code.jump{+yk}:
          K.ff({Cd.Code.stuck{} == Cd.Code.jump{yk} : Cd.Code}, h)
        case Cd.Code.push{+yf, +yw, +yc}:
          K.ff({Cd.Code.stuck{} == Cd.Code.push{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.tup{+yq, +ya, +yb, +yc}:
          K.ff({Cd.Code.stuck{} == Cd.Code.tup{yq, ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.con{+ya, +yb, +yc}:
          K.ff({Cd.Code.stuck{} == Cd.Code.con{ya, yb, yc} : Cd.Code}, h)
        case Cd.Code.clo{+yd, +yf, +yw, +yc}:
          K.ff({Cd.Code.stuck{} == Cd.Code.clo{yd, yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.exp{+yf, +yw, +yc}:
          K.ff({Cd.Code.stuck{} == Cd.Code.exp{yf, yw, yc} : Cd.Code}, h)
        case Cd.Code.pap{+yk, +yd, +ya, +yc}:
          K.ff({Cd.Code.stuck{} == Cd.Code.pap{yk, yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.open{+ya, +yc}:
          K.ff({Cd.Code.stuck{} == Cd.Code.open{ya, yc} : Cd.Code}, h)
        case Cd.Code.split{+yd, +ya, +yc}:
          K.ff({Cd.Code.stuck{} == Cd.Code.split{yd, ya, yc} : Cd.Code}, h)
        case Cd.Code.unpair{+ya, +yc}:
          K.ff({Cd.Code.stuck{} == Cd.Code.unpair{ya, yc} : Cd.Code}, h)
        case Cd.Code.data{+ya, +yc}:
          K.ff({Cd.Code.stuck{} == Cd.Code.data{ya, yc} : Cd.Code}, h)
        case Cd.Code.mat{+ya, +yk, +yh, +ym}:
          K.ff({Cd.Code.stuck{} == Cd.Code.mat{ya, yk, yh, ym} : Cd.Code}, h)
        case Cd.Code.case{+ya, +yk, +yn, +yh, +ym}:
          K.ff({Cd.Code.stuck{} == Cd.Code.case{ya, yk, yn, yh, ym} : Cd.Code}, h)
        case Cd.Code.rfl{+ya, +yc}:
          K.ff({Cd.Code.stuck{} == Cd.Code.rfl{ya, yc} : Cd.Code}, h)
        case Cd.Code.min{+ya, +yb}:
          K.ff({Cd.Code.stuck{} == Cd.Code.min{ya, yb} : Cd.Code}, h)
        case Cd.Code.cut{+yw, +yc}:
          K.ff({Cd.Code.stuck{} == Cd.Code.cut{yw, yc} : Cd.Code}, h)
        case Cd.Code.more{+ya, +yh, +ym}:
          K.ff({Cd.Code.stuck{} == Cd.Code.more{ya, yh, ym} : Cd.Code}, h)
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
        case Dr.Node.tup{+yq, +ya, +yb}:
          K.ff({Dr.Node.any{} == Dr.Node.tup{yq, ya, yb} : Dr.Node}, h)
        case Dr.Node.row{+yw}:
          K.ff({Dr.Node.any{} == Dr.Node.row{yw} : Dr.Node}, h)
        case Dr.Node.ctor{+yk, +yw}:
          K.ff({Dr.Node.any{} == Dr.Node.ctor{yk, yw} : Dr.Node}, h)
        case Dr.Node.norm{+ya}:
          K.ff({Dr.Node.any{} == Dr.Node.norm{ya} : Dr.Node}, h)
        case Dr.Node.view{+yk, +yw}:
          K.ff({Dr.Node.any{} == Dr.Node.view{yk, yw} : Dr.Node}, h)
        case Dr.Node.two{+yl, +ya, +yb}:
          K.ff({Dr.Node.any{} == Dr.Node.two{yl, ya, yb} : Dr.Node}, h)
        case Dr.Node.fun{+yd, +yf, +yw}:
          K.ff({Dr.Node.any{} == Dr.Node.fun{yd, yf, yw} : Dr.Node}, h)
        case Dr.Node.pap{+yk, +yd, +ya}:
          K.ff({Dr.Node.any{} == Dr.Node.pap{yk, yd, ya} : Dr.Node}, h)
        case Dr.Node.exp{+yf, +yw}:
          K.ff({Dr.Node.any{} == Dr.Node.exp{yf, yw} : Dr.Node}, h)
        case Dr.Node.part{+ya, +yd, +yj}:
          K.ff({Dr.Node.any{} == Dr.Node.part{ya, yd, yj} : Dr.Node}, h)
        case Dr.Node.rest{+ya, +yi}:
          K.ff({Dr.Node.any{} == Dr.Node.rest{ya, yi} : Dr.Node}, h)
        case Dr.Node.tail{+ya, +yi, +yw}:
          K.ff({Dr.Node.any{} == Dr.Node.tail{ya, yi, yw} : Dr.Node}, h)
        case Dr.Node.open{+yi}:
          K.ff({Dr.Node.any{} == Dr.Node.open{yi} : Dr.Node}, h)
        case Dr.Node.prim{+yp, +ya, +yb}:
          K.ff({Dr.Node.any{} == Dr.Node.prim{yp, ya, yb} : Dr.Node}, h)
        case Dr.Node.pick{+yr, +ya, +yb, +yc, +yd}:
          K.ff({Dr.Node.any{} == Dr.Node.pick{yr, ya, yb, yc, yd} : Dr.Node}, h)
    case Dr.Node.tup{+xq, +xa, +xb}:
      match b:
        case Dr.Node.any{}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.any{} : Dr.Node}, h)
        case Dr.Node.tup{+yq, +ya, +yb}:
          +h1 = Q.all.r(Nt.Quan.is_eq(xq, yq), u => Dr.Bool.all(Dr.Sym.is_eq(xa, ya), u => Dr.Sym.is_eq(xb, yb)), h)
          +h2 = Q.all.r(Dr.Sym.is_eq(xa, ya), u => Dr.Sym.is_eq(xb, yb), h1)
          %quan.eq(xq, yq, Q.all.l(Nt.Quan.is_eq(xq, yq), u => Dr.Bool.all(Dr.Sym.is_eq(xa, ya), u => Dr.Sym.is_eq(xb, yb)), h)) : {Dr.Node.tup{xq, xa, xb} == Dr.Node.tup{_, ya, yb} : Dr.Node}
          %Q.sym.eq(xa, ya, Q.all.l(Dr.Sym.is_eq(xa, ya), u => Dr.Sym.is_eq(xb, yb), h1)) : {Dr.Node.tup{xq, xa, xb} == Dr.Node.tup{xq, _, yb} : Dr.Node}
          %Q.sym.eq(xb, yb, h2) : {Dr.Node.tup{xq, xa, xb} == Dr.Node.tup{xq, xa, _} : Dr.Node}
          {==}
        case Dr.Node.row{+yw}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.row{yw} : Dr.Node}, h)
        case Dr.Node.ctor{+yk, +yw}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.ctor{yk, yw} : Dr.Node}, h)
        case Dr.Node.norm{+ya}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.norm{ya} : Dr.Node}, h)
        case Dr.Node.view{+yk, +yw}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.view{yk, yw} : Dr.Node}, h)
        case Dr.Node.two{+yl, +ya, +yb}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.two{yl, ya, yb} : Dr.Node}, h)
        case Dr.Node.fun{+yd, +yf, +yw}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.fun{yd, yf, yw} : Dr.Node}, h)
        case Dr.Node.pap{+yk, +yd, +ya}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.pap{yk, yd, ya} : Dr.Node}, h)
        case Dr.Node.exp{+yf, +yw}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.exp{yf, yw} : Dr.Node}, h)
        case Dr.Node.part{+ya, +yd, +yj}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.part{ya, yd, yj} : Dr.Node}, h)
        case Dr.Node.rest{+ya, +yi}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.rest{ya, yi} : Dr.Node}, h)
        case Dr.Node.tail{+ya, +yi, +yw}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.tail{ya, yi, yw} : Dr.Node}, h)
        case Dr.Node.open{+yi}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.open{yi} : Dr.Node}, h)
        case Dr.Node.prim{+yp, +ya, +yb}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.prim{yp, ya, yb} : Dr.Node}, h)
        case Dr.Node.pick{+yr, +ya, +yb, +yc, +yd}:
          K.ff({Dr.Node.tup{xq, xa, xb} == Dr.Node.pick{yr, ya, yb, yc, yd} : Dr.Node}, h)
    case Dr.Node.row{+xw}:
      match b:
        case Dr.Node.any{}:
          K.ff({Dr.Node.row{xw} == Dr.Node.any{} : Dr.Node}, h)
        case Dr.Node.tup{+yq, +ya, +yb}:
          K.ff({Dr.Node.row{xw} == Dr.Node.tup{yq, ya, yb} : Dr.Node}, h)
        case Dr.Node.row{+yw}:
          %Q.syms.eq(xw, yw, h) : {Dr.Node.row{xw} == Dr.Node.row{_} : Dr.Node}
          {==}
        case Dr.Node.ctor{+yk, +yw}:
          K.ff({Dr.Node.row{xw} == Dr.Node.ctor{yk, yw} : Dr.Node}, h)
        case Dr.Node.norm{+ya}:
          K.ff({Dr.Node.row{xw} == Dr.Node.norm{ya} : Dr.Node}, h)
        case Dr.Node.view{+yk, +yw}:
          K.ff({Dr.Node.row{xw} == Dr.Node.view{yk, yw} : Dr.Node}, h)
        case Dr.Node.two{+yl, +ya, +yb}:
          K.ff({Dr.Node.row{xw} == Dr.Node.two{yl, ya, yb} : Dr.Node}, h)
        case Dr.Node.fun{+yd, +yf, +yw}:
          K.ff({Dr.Node.row{xw} == Dr.Node.fun{yd, yf, yw} : Dr.Node}, h)
        case Dr.Node.pap{+yk, +yd, +ya}:
          K.ff({Dr.Node.row{xw} == Dr.Node.pap{yk, yd, ya} : Dr.Node}, h)
        case Dr.Node.exp{+yf, +yw}:
          K.ff({Dr.Node.row{xw} == Dr.Node.exp{yf, yw} : Dr.Node}, h)
        case Dr.Node.part{+ya, +yd, +yj}:
          K.ff({Dr.Node.row{xw} == Dr.Node.part{ya, yd, yj} : Dr.Node}, h)
        case Dr.Node.rest{+ya, +yi}:
          K.ff({Dr.Node.row{xw} == Dr.Node.rest{ya, yi} : Dr.Node}, h)
        case Dr.Node.tail{+ya, +yi, +yw}:
          K.ff({Dr.Node.row{xw} == Dr.Node.tail{ya, yi, yw} : Dr.Node}, h)
        case Dr.Node.open{+yi}:
          K.ff({Dr.Node.row{xw} == Dr.Node.open{yi} : Dr.Node}, h)
        case Dr.Node.prim{+yp, +ya, +yb}:
          K.ff({Dr.Node.row{xw} == Dr.Node.prim{yp, ya, yb} : Dr.Node}, h)
        case Dr.Node.pick{+yr, +ya, +yb, +yc, +yd}:
          K.ff({Dr.Node.row{xw} == Dr.Node.pick{yr, ya, yb, yc, yd} : Dr.Node}, h)
    case Dr.Node.ctor{+xk, +xw}:
      match b:
        case Dr.Node.any{}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.any{} : Dr.Node}, h)
        case Dr.Node.tup{+yq, +ya, +yb}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.tup{yq, ya, yb} : Dr.Node}, h)
        case Dr.Node.row{+yw}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.row{yw} : Dr.Node}, h)
        case Dr.Node.ctor{+yk, +yw}:
          +h1 = Q.all.r(Nm.Name.same(xk, yk), u => Dr.Syms.is_eq(xw, yw), h)
          %K.same.eq(xk, yk, Q.all.l(Nm.Name.same(xk, yk), u => Dr.Syms.is_eq(xw, yw), h)) : {Dr.Node.ctor{xk, xw} == Dr.Node.ctor{_, yw} : Dr.Node}
          %Q.syms.eq(xw, yw, h1) : {Dr.Node.ctor{xk, xw} == Dr.Node.ctor{xk, _} : Dr.Node}
          {==}
        case Dr.Node.norm{+ya}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.norm{ya} : Dr.Node}, h)
        case Dr.Node.view{+yk, +yw}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.view{yk, yw} : Dr.Node}, h)
        case Dr.Node.two{+yl, +ya, +yb}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.two{yl, ya, yb} : Dr.Node}, h)
        case Dr.Node.fun{+yd, +yf, +yw}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.fun{yd, yf, yw} : Dr.Node}, h)
        case Dr.Node.pap{+yk, +yd, +ya}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.pap{yk, yd, ya} : Dr.Node}, h)
        case Dr.Node.exp{+yf, +yw}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.exp{yf, yw} : Dr.Node}, h)
        case Dr.Node.part{+ya, +yd, +yj}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.part{ya, yd, yj} : Dr.Node}, h)
        case Dr.Node.rest{+ya, +yi}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.rest{ya, yi} : Dr.Node}, h)
        case Dr.Node.tail{+ya, +yi, +yw}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.tail{ya, yi, yw} : Dr.Node}, h)
        case Dr.Node.open{+yi}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.open{yi} : Dr.Node}, h)
        case Dr.Node.prim{+yp, +ya, +yb}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.prim{yp, ya, yb} : Dr.Node}, h)
        case Dr.Node.pick{+yr, +ya, +yb, +yc, +yd}:
          K.ff({Dr.Node.ctor{xk, xw} == Dr.Node.pick{yr, ya, yb, yc, yd} : Dr.Node}, h)
    case Dr.Node.norm{+xa}:
      K.ff({Dr.Node.norm{xa} == b : Dr.Node}, h)
    case Dr.Node.view{+xk, +xw}:
      K.ff({Dr.Node.view{xk, xw} == b : Dr.Node}, h)
    case Dr.Node.two{+xl, +xa, +xb}:
      K.ff({Dr.Node.two{xl, xa, xb} == b : Dr.Node}, h)
    case Dr.Node.fun{+xd, +xf, +xw}:
      match b:
        case Dr.Node.any{}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.any{} : Dr.Node}, h)
        case Dr.Node.tup{+yq, +ya, +yb}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.tup{yq, ya, yb} : Dr.Node}, h)
        case Dr.Node.row{+yw}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.row{yw} : Dr.Node}, h)
        case Dr.Node.ctor{+yk, +yw}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.ctor{yk, yw} : Dr.Node}, h)
        case Dr.Node.norm{+ya}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.norm{ya} : Dr.Node}, h)
        case Dr.Node.view{+yk, +yw}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.view{yk, yw} : Dr.Node}, h)
        case Dr.Node.two{+yl, +ya, +yb}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.two{yl, ya, yb} : Dr.Node}, h)
        case Dr.Node.fun{+yd, +yf, +yw}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf)), h)
          +h2 = Q.all.r(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf), h1)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf)), h)) : {Dr.Node.fun{xd, xf, xw} == Dr.Node.fun{_, yf, yw} : Dr.Node}
          %Q.syms.eq(xw, yw, Q.all.l(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf), h1)) : {Dr.Node.fun{xd, xf, xw} == Dr.Node.fun{xd, yf, _} : Dr.Node}
          %code.eq(xf, yf, h2) : {Dr.Node.fun{xd, xf, xw} == Dr.Node.fun{xd, _, xw} : Dr.Node}
          {==}
        case Dr.Node.pap{+yk, +yd, +ya}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.pap{yk, yd, ya} : Dr.Node}, h)
        case Dr.Node.exp{+yf, +yw}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.exp{yf, yw} : Dr.Node}, h)
        case Dr.Node.part{+ya, +yd, +yj}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.part{ya, yd, yj} : Dr.Node}, h)
        case Dr.Node.rest{+ya, +yi}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.rest{ya, yi} : Dr.Node}, h)
        case Dr.Node.tail{+ya, +yi, +yw}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.tail{ya, yi, yw} : Dr.Node}, h)
        case Dr.Node.open{+yi}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.open{yi} : Dr.Node}, h)
        case Dr.Node.prim{+yp, +ya, +yb}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.prim{yp, ya, yb} : Dr.Node}, h)
        case Dr.Node.pick{+yr, +ya, +yb, +yc, +yd}:
          K.ff({Dr.Node.fun{xd, xf, xw} == Dr.Node.pick{yr, ya, yb, yc, yd} : Dr.Node}, h)
    case Dr.Node.pap{+xk, +xd, +xa}:
      match b:
        case Dr.Node.any{}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.any{} : Dr.Node}, h)
        case Dr.Node.tup{+yq, +ya, +yb}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.tup{yq, ya, yb} : Dr.Node}, h)
        case Dr.Node.row{+yw}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.row{yw} : Dr.Node}, h)
        case Dr.Node.ctor{+yk, +yw}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.ctor{yk, yw} : Dr.Node}, h)
        case Dr.Node.norm{+ya}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.norm{ya} : Dr.Node}, h)
        case Dr.Node.view{+yk, +yw}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.view{yk, yw} : Dr.Node}, h)
        case Dr.Node.two{+yl, +ya, +yb}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.two{yl, ya, yb} : Dr.Node}, h)
        case Dr.Node.fun{+yd, +yf, +yw}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.fun{yd, yf, yw} : Dr.Node}, h)
        case Dr.Node.pap{+yk, +yd, +ya}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Sym.is_eq(xa, ya)), h)
          +h2 = Q.all.r(Nm.Name.same(xk, yk), u => Dr.Sym.is_eq(xa, ya), h1)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Nm.Name.same(xk, yk), u => Dr.Sym.is_eq(xa, ya)), h)) : {Dr.Node.pap{xk, xd, xa} == Dr.Node.pap{yk, _, ya} : Dr.Node}
          %K.same.eq(xk, yk, Q.all.l(Nm.Name.same(xk, yk), u => Dr.Sym.is_eq(xa, ya), h1)) : {Dr.Node.pap{xk, xd, xa} == Dr.Node.pap{_, xd, ya} : Dr.Node}
          %Q.sym.eq(xa, ya, h2) : {Dr.Node.pap{xk, xd, xa} == Dr.Node.pap{xk, xd, _} : Dr.Node}
          {==}
        case Dr.Node.exp{+yf, +yw}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.exp{yf, yw} : Dr.Node}, h)
        case Dr.Node.part{+ya, +yd, +yj}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.part{ya, yd, yj} : Dr.Node}, h)
        case Dr.Node.rest{+ya, +yi}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.rest{ya, yi} : Dr.Node}, h)
        case Dr.Node.tail{+ya, +yi, +yw}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.tail{ya, yi, yw} : Dr.Node}, h)
        case Dr.Node.open{+yi}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.open{yi} : Dr.Node}, h)
        case Dr.Node.prim{+yp, +ya, +yb}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.prim{yp, ya, yb} : Dr.Node}, h)
        case Dr.Node.pick{+yr, +ya, +yb, +yc, +yd}:
          K.ff({Dr.Node.pap{xk, xd, xa} == Dr.Node.pick{yr, ya, yb, yc, yd} : Dr.Node}, h)
    case Dr.Node.exp{+xf, +xw}:
      match b:
        case Dr.Node.any{}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.any{} : Dr.Node}, h)
        case Dr.Node.tup{+yq, +ya, +yb}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.tup{yq, ya, yb} : Dr.Node}, h)
        case Dr.Node.row{+yw}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.row{yw} : Dr.Node}, h)
        case Dr.Node.ctor{+yk, +yw}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.ctor{yk, yw} : Dr.Node}, h)
        case Dr.Node.norm{+ya}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.norm{ya} : Dr.Node}, h)
        case Dr.Node.view{+yk, +yw}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.view{yk, yw} : Dr.Node}, h)
        case Dr.Node.two{+yl, +ya, +yb}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.two{yl, ya, yb} : Dr.Node}, h)
        case Dr.Node.fun{+yd, +yf, +yw}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.fun{yd, yf, yw} : Dr.Node}, h)
        case Dr.Node.pap{+yk, +yd, +ya}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.pap{yk, yd, ya} : Dr.Node}, h)
        case Dr.Node.exp{+yf, +yw}:
          +h1 = Q.all.r(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf), h)
          %Q.syms.eq(xw, yw, Q.all.l(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf), h)) : {Dr.Node.exp{xf, xw} == Dr.Node.exp{yf, _} : Dr.Node}
          %code.eq(xf, yf, h1) : {Dr.Node.exp{xf, xw} == Dr.Node.exp{_, xw} : Dr.Node}
          {==}
        case Dr.Node.part{+ya, +yd, +yj}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.part{ya, yd, yj} : Dr.Node}, h)
        case Dr.Node.rest{+ya, +yi}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.rest{ya, yi} : Dr.Node}, h)
        case Dr.Node.tail{+ya, +yi, +yw}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.tail{ya, yi, yw} : Dr.Node}, h)
        case Dr.Node.open{+yi}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.open{yi} : Dr.Node}, h)
        case Dr.Node.prim{+yp, +ya, +yb}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.prim{yp, ya, yb} : Dr.Node}, h)
        case Dr.Node.pick{+yr, +ya, +yb, +yc, +yd}:
          K.ff({Dr.Node.exp{xf, xw} == Dr.Node.pick{yr, ya, yb, yc, yd} : Dr.Node}, h)
    case Dr.Node.part{+xa, +xd, +xj}:
      K.ff({Dr.Node.part{xa, xd, xj} == b : Dr.Node}, h)
    case Dr.Node.rest{+xa, +xi}:
      K.ff({Dr.Node.rest{xa, xi} == b : Dr.Node}, h)
    case Dr.Node.tail{+xa, +xi, +xw}:
      K.ff({Dr.Node.tail{xa, xi, xw} == b : Dr.Node}, h)
    case Dr.Node.open{+xi}:
      K.ff({Dr.Node.open{xi} == b : Dr.Node}, h)
    case Dr.Node.prim{+xp, +xa, +xb}:
      K.ff({Dr.Node.prim{xp, xa, xb} == b : Dr.Node}, h)
    case Dr.Node.pick{+xr, +xa, +xb, +xc, +xd}:
      K.ff({Dr.Node.pick{xr, xa, xb, xc, xd} == b : Dr.Node}, h)

def ent.eq(a: Dr.Ent, b: Dr.Ent, +h: R.True(Dr.Ent.is_eq(a, b))) -> {a == b : Dr.Ent}:
  match a b:
    case Dr.Ent{+xa, +xn, +xs, +xu} Dr.Ent{+ya, +yn, +ys, +yu}:
      +h1 = Q.all.r(Dr.Sort.is_eq(xs, ys), u => Dr.Bool.all(Dr.Atom.at_eq(xa, ya), u => Dr.Bool.all(Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn))), h)
      +h2 = Q.all.r(Dr.Atom.at_eq(xa, ya), u => Dr.Bool.all(Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn)), h1)
      +h3 = Q.all.r(Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn), h2)
      %sort.eq(xs, ys, Q.all.l(Dr.Sort.is_eq(xs, ys), u => Dr.Bool.all(Dr.Atom.at_eq(xa, ya), u => Dr.Bool.all(Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn))), h)) : {Dr.Ent{xa, xn, xs, xu} == Dr.Ent{ya, yn, _, yu} : Dr.Ent}
      %at.eq(xa, ya, Q.all.l(Dr.Atom.at_eq(xa, ya), u => Dr.Bool.all(Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn)), h1)) : {Dr.Ent{xa, xn, xs, xu} == Dr.Ent{_, yn, xs, yu} : Dr.Ent}
      %up.eq(xu, yu, Q.all.l(Dr.Nat.maybe_eq(xu, yu), u => Dr.Node.is_eq(xn, yn), h2)) : {Dr.Ent{xa, xn, xs, xu} == Dr.Ent{xa, yn, xs, _} : Dr.Ent}
      %node.eq(xn, yn, h3) : {Dr.Ent{xa, xn, xs, xu} == Dr.Ent{xa, _, xs, xu} : Dr.Ent}
      {==}

def maybe.eq(a: Maybe<&2, Dr.Ent>, b: Maybe<&2, Dr.Ent>, +h: R.True(Dr.Ent.maybe_eq(a, b))) -> {a == b : Maybe<&2, Dr.Ent>}:
  match a b:
    case Some{+x} Some{+y}:
      Equal.cong(Dr.Ent, Maybe<&2, Dr.Ent>, z => Some{z}, x, y, ent.eq(x, y, h))
    case None{} None{}:
      {==}
    case Some{+x} None{}:
      K.ff({Some{x} == None{} : Maybe<&2, Dr.Ent>}, h)
    case None{} Some{+y}:
      K.ff({None{} == Some{y} : Maybe<&2, Dr.Ent>}, h)

def ents.eq(as: Tr.Tree<Maybe<&2, Dr.Ent>>, bs: Tr.Tree<Maybe<&2, Dr.Ent>>, +h: R.True(Dr.Ents.is_eq(as, bs))) -> {as == bs : Tr.Tree<Maybe<&2, Dr.Ent>>}:
  match as bs:
    case Tr.Tree.none{} Tr.Tree.none{}:
      {==}
    case Tr.Tree.none{} Tr.Tree.node{+ye, +yl, +yr}:
      K.ff({Tr.Tree.none{} == Tr.Tree.node{ye, yl, yr} : Tr.Tree<Maybe<&2, Dr.Ent>>}, h)
    case Tr.Tree.node{+xe, +xl, +xr} Tr.Tree.none{}:
      K.ff({Tr.Tree.node{xe, xl, xr} == Tr.Tree.none{} : Tr.Tree<Maybe<&2, Dr.Ent>>}, h)
    case Tr.Tree.node{+xe, +xl, +xr} Tr.Tree.node{+ye, +yl, +yr}:
      +h1 = Q.all.r(Dr.Ent.maybe_eq(xe, ye), u => Dr.Bool.all(Dr.Ents.is_eq(xl, yl), u => Dr.Ents.is_eq(xr, yr)), h)
      +h2 = Q.all.r(Dr.Ents.is_eq(xl, yl), u => Dr.Ents.is_eq(xr, yr), h1)
      %maybe.eq(xe, ye, Q.all.l(Dr.Ent.maybe_eq(xe, ye), u => Dr.Bool.all(Dr.Ents.is_eq(xl, yl), u => Dr.Ents.is_eq(xr, yr)), h)) : {Tr.Tree.node{xe, xl, xr} == Tr.Tree.node{_, yl, yr} : Tr.Tree<Maybe<&2, Dr.Ent>>}
      %ents.eq(xl, yl, Q.all.l(Dr.Ents.is_eq(xl, yl), u => Dr.Ents.is_eq(xr, yr), h1)) : {Tr.Tree.node{xe, xl, xr} == Tr.Tree.node{xe, _, yr} : Tr.Tree<Maybe<&2, Dr.Ent>>}
      %ents.eq(xr, yr, h2) : {Tr.Tree.node{xe, xl, xr} == Tr.Tree.node{xe, xl, _} : Tr.Tree<Maybe<&2, Dr.Ent>>}
      {==}

def tab.eq(a: Dr.Tab, b: Dr.Tab, +h: R.True(Dr.Tab.is_eq(a, b))) -> {a == b : Dr.Tab}:
  match a b:
    case Dr.Tab{+xe, +xm, +xn} Dr.Tab{+ye, +ym, +yn}:
      +h1 = Q.all.r(Nat.is_eq(xm, ym), u => Dr.Bool.all(Nat.is_eq(xn, yn), u => Dr.Ents.is_eq(xe, ye)), h)
      +h2 = Q.all.r(Nat.is_eq(xn, yn), u => Dr.Ents.is_eq(xe, ye), h1)
      %N.eq.nat(xm, ym, Q.all.l(Nat.is_eq(xm, ym), u => Dr.Bool.all(Nat.is_eq(xn, yn), u => Dr.Ents.is_eq(xe, ye)), h)) : {Dr.Tab{xe, xm, xn} == Dr.Tab{ye, _, yn} : Dr.Tab}
      %N.eq.nat(xn, yn, Q.all.l(Nat.is_eq(xn, yn), u => Dr.Ents.is_eq(xe, ye), h1)) : {Dr.Tab{xe, xm, xn} == Dr.Tab{ye, xm, _} : Dr.Tab}
      %ents.eq(xe, ye, h2) : {Dr.Tab{xe, xm, xn} == Dr.Tab{_, xm, xn} : Dr.Tab}
      {==}

# Templates
# ---------

def frs.eq(as: List<&2, Dr.Fr>, bs: List<&2, Dr.Fr>, +h: R.True(Dr.Frs.is_eq(as, bs))) -> {as == bs : List<&2, Dr.Fr>}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{Dr.Fr{+yf, +yw, +yk}, +yr}:
      K.ff({Nil{} == Con{Dr.Fr{yf, yw, yk}, yr} : List<&2, Dr.Fr>}, h)
    case Con{Dr.Fr{+xf, +xw, +xk}, +xr} Nil{}:
      K.ff({Con{Dr.Fr{xf, xw, xk}, xr} == Nil{} : List<&2, Dr.Fr>}, h)
    case Con{Dr.Fr{+xf, +xw, +xk}, +xr} Con{Dr.Fr{+yf, +yw, +yk}, +yr}:
      +h1 = Q.all.r(Dr.Mark.is_eq(xk, yk), u => Dr.Bool.all(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf))), h)
      +h2 = Q.all.r(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf)), h1)
      +h3 = Q.all.r(Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf), h2)
      %mark.eq(xk, yk, Q.all.l(Dr.Mark.is_eq(xk, yk), u => Dr.Bool.all(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf))), h)) : {Con{Dr.Fr{xf, xw, xk}, xr} == Con{Dr.Fr{yf, yw, _}, yr} : List<&2, Dr.Fr>}
      %Q.syms.eq(xw, yw, Q.all.l(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf)), h1)) : {Con{Dr.Fr{xf, xw, xk}, xr} == Con{Dr.Fr{yf, _, xk}, yr} : List<&2, Dr.Fr>}
      %frs.eq(xr, yr, Q.all.l(Dr.Frs.is_eq(xr, yr), u => Dr.Code.is_eq(xf, yf), h2)) : {Con{Dr.Fr{xf, xw, xk}, xr} == Con{Dr.Fr{yf, xw, xk}, _} : List<&2, Dr.Fr>}
      %code.eq(xf, yf, h3) : {Con{Dr.Fr{xf, xw, xk}, xr} == Con{Dr.Fr{_, xw, xk}, xr} : List<&2, Dr.Fr>}
      {==}

def body.eq(a: Dr.Body, b: Dr.Body, +h: R.True(Dr.Body.is_eq(a, b))) -> {a == b : Dr.Body}:
  match a:
    case Dr.Body.fun{+xf, +xw}:
      match b:
        case Dr.Body.fun{+yf, +yw}:
          +h1 = Q.all.r(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf), h)
          %Q.syms.eq(xw, yw, Q.all.l(Dr.Syms.is_eq(xw, yw), u => Dr.Code.is_eq(xf, yf), h)) : {Dr.Body.fun{xf, xw} == Dr.Body.fun{yf, _} : Dr.Body}
          %code.eq(xf, yf, h1) : {Dr.Body.fun{xf, xw} == Dr.Body.fun{_, xw} : Dr.Body}
          {==}
        case Dr.Body.pap{+yk, +yd, +ya}:
          K.ff({Dr.Body.fun{xf, xw} == Dr.Body.pap{yk, yd, ya} : Dr.Body}, h)
        case Dr.Body.args{+yk, +ya}:
          K.ff({Dr.Body.fun{xf, xw} == Dr.Body.args{yk, ya} : Dr.Body}, h)
        case Dr.Body.frs{+yr}:
          K.ff({Dr.Body.fun{xf, xw} == Dr.Body.frs{yr} : Dr.Body}, h)
        case Dr.Body.go{+yc, +yw, +yr, +yn}:
          K.ff({Dr.Body.fun{xf, xw} == Dr.Body.go{yc, yw, yr, yn} : Dr.Body}, h)
    case Dr.Body.pap{+xk, +xd, +xa}:
      match b:
        case Dr.Body.fun{+yf, +yw}:
          K.ff({Dr.Body.pap{xk, xd, xa} == Dr.Body.fun{yf, yw} : Dr.Body}, h)
        case Dr.Body.pap{+yk, +yd, +ya}:
          +h1 = Q.all.r(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk)), h)
          +h2 = Q.all.r(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk), h1)
          %bool.eq(xd, yd, Q.all.l(Nt.Bool.is_eq(xd, yd), u => Dr.Bool.all(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk)), h)) : {Dr.Body.pap{xk, xd, xa} == Dr.Body.pap{yk, _, ya} : Dr.Body}
          %Q.sym.eq(xa, ya, Q.all.l(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk), h1)) : {Dr.Body.pap{xk, xd, xa} == Dr.Body.pap{yk, xd, _} : Dr.Body}
          %K.same.eq(xk, yk, h2) : {Dr.Body.pap{xk, xd, xa} == Dr.Body.pap{_, xd, xa} : Dr.Body}
          {==}
        case Dr.Body.args{+yk, +ya}:
          K.ff({Dr.Body.pap{xk, xd, xa} == Dr.Body.args{yk, ya} : Dr.Body}, h)
        case Dr.Body.frs{+yr}:
          K.ff({Dr.Body.pap{xk, xd, xa} == Dr.Body.frs{yr} : Dr.Body}, h)
        case Dr.Body.go{+yc, +yw, +yr, +yn}:
          K.ff({Dr.Body.pap{xk, xd, xa} == Dr.Body.go{yc, yw, yr, yn} : Dr.Body}, h)
    case Dr.Body.args{+xk, +xa}:
      match b:
        case Dr.Body.fun{+yf, +yw}:
          K.ff({Dr.Body.args{xk, xa} == Dr.Body.fun{yf, yw} : Dr.Body}, h)
        case Dr.Body.pap{+yk, +yd, +ya}:
          K.ff({Dr.Body.args{xk, xa} == Dr.Body.pap{yk, yd, ya} : Dr.Body}, h)
        case Dr.Body.args{+yk, +ya}:
          %Q.sym.eq(xa, ya, Q.all.l(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk), h)) : {Dr.Body.args{xk, xa} == Dr.Body.args{yk, _} : Dr.Body}
          %K.same.eq(xk, yk, Q.all.r(Dr.Sym.is_eq(xa, ya), u => Nm.Name.same(xk, yk), h)) : {Dr.Body.args{xk, xa} == Dr.Body.args{_, xa} : Dr.Body}
          {==}
        case Dr.Body.frs{+yr}:
          K.ff({Dr.Body.args{xk, xa} == Dr.Body.frs{yr} : Dr.Body}, h)
        case Dr.Body.go{+yc, +yw, +yr, +yn}:
          K.ff({Dr.Body.args{xk, xa} == Dr.Body.go{yc, yw, yr, yn} : Dr.Body}, h)
    case Dr.Body.frs{+xr}:
      match b:
        case Dr.Body.fun{+yf, +yw}:
          K.ff({Dr.Body.frs{xr} == Dr.Body.fun{yf, yw} : Dr.Body}, h)
        case Dr.Body.pap{+yk, +yd, +ya}:
          K.ff({Dr.Body.frs{xr} == Dr.Body.pap{yk, yd, ya} : Dr.Body}, h)
        case Dr.Body.args{+yk, +ya}:
          K.ff({Dr.Body.frs{xr} == Dr.Body.args{yk, ya} : Dr.Body}, h)
        case Dr.Body.frs{+yr}:
          %frs.eq(xr, yr, h) : {Dr.Body.frs{xr} == Dr.Body.frs{_} : Dr.Body}
          {==}
        case Dr.Body.go{+yc, +yw, +yr, +yn}:
          K.ff({Dr.Body.frs{xr} == Dr.Body.go{yc, yw, yr, yn} : Dr.Body}, h)
    case Dr.Body.go{+xc, +xw, +xr, +xn}:
      match b:
        case Dr.Body.fun{+yf, +yw}:
          K.ff({Dr.Body.go{xc, xw, xr, xn} == Dr.Body.fun{yf, yw} : Dr.Body}, h)
        case Dr.Body.pap{+yk, +yd, +ya}:
          K.ff({Dr.Body.go{xc, xw, xr, xn} == Dr.Body.pap{yk, yd, ya} : Dr.Body}, h)
        case Dr.Body.args{+yk, +ya}:
          K.ff({Dr.Body.go{xc, xw, xr, xn} == Dr.Body.args{yk, ya} : Dr.Body}, h)
        case Dr.Body.frs{+yr}:
          K.ff({Dr.Body.go{xc, xw, xr, xn} == Dr.Body.frs{yr} : Dr.Body}, h)
        case Dr.Body.go{+yc, +yw, +yr, +yn}:
          +h1 = Q.all.r(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr))), h)
          +h2 = Q.all.r(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr)), h1)
          +h3 = Q.all.r(Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr), h2)
          %N.eq.nat(xn, yn, Q.all.l(Nat.is_eq(xn, yn), u => Dr.Bool.all(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr))), h)) : {Dr.Body.go{xc, xw, xr, xn} == Dr.Body.go{yc, yw, yr, _} : Dr.Body}
          %Q.syms.eq(xw, yw, Q.all.l(Dr.Syms.is_eq(xw, yw), u => Dr.Bool.all(Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr)), h1)) : {Dr.Body.go{xc, xw, xr, xn} == Dr.Body.go{yc, _, yr, xn} : Dr.Body}
          %code.eq(xc, yc, Q.all.l(Dr.Code.is_eq(xc, yc), u => Dr.Frs.is_eq(xr, yr), h2)) : {Dr.Body.go{xc, xw, xr, xn} == Dr.Body.go{_, xw, yr, xn} : Dr.Body}
          %frs.eq(xr, yr, h3) : {Dr.Body.go{xc, xw, xr, xn} == Dr.Body.go{xc, xw, _, xn} : Dr.Body}
          {==}

def tpl.eq(a: Dr.Tpl, b: Dr.Tpl, +h: R.True(Dr.Tpl.is_eq(a, b))) -> {a == b : Dr.Tpl}:
  match a b:
    case Dr.Tpl{+xw, +xb, +xt, +xs} Dr.Tpl{+yw, +yb, +yt, +ys}:
      +h1 = Q.all.r(Nt.Bool.is_eq(xs, ys), u => Dr.Bool.all(Fl.Way.is_eq(xw, yw), u => Dr.Bool.all(Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb))), h)
      +h2 = Q.all.r(Fl.Way.is_eq(xw, yw), u => Dr.Bool.all(Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb)), h1)
      +h3 = Q.all.r(Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb), h2)
      %bool.eq(xs, ys, Q.all.l(Nt.Bool.is_eq(xs, ys), u => Dr.Bool.all(Fl.Way.is_eq(xw, yw), u => Dr.Bool.all(Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb))), h)) : {Dr.Tpl{xw, xb, xt, xs} == Dr.Tpl{yw, yb, yt, _} : Dr.Tpl}
      %way.eq(xw, yw, Q.all.l(Fl.Way.is_eq(xw, yw), u => Dr.Bool.all(Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb)), h1)) : {Dr.Tpl{xw, xb, xt, xs} == Dr.Tpl{_, yb, yt, xs} : Dr.Tpl}
      %tab.eq(xt, yt, Q.all.l(Dr.Tab.is_eq(xt, yt), u => Dr.Body.is_eq(xb, yb), h2)) : {Dr.Tpl{xw, xb, xt, xs} == Dr.Tpl{xw, yb, _, xs} : Dr.Tpl}
      %body.eq(xb, yb, h3) : {Dr.Tpl{xw, xb, xt, xs} == Dr.Tpl{xw, _, xt, xs} : Dr.Tpl}
      {==}

def W.tpl.same(a, b, h):
  tpl.eq(a, b, h)
