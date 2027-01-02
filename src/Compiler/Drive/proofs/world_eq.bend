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
import ./name_eq.bend as Q
import ./tab_right.bend as T
import ./run_spec.bend as W
import ../../../Shared/proofs/cases.bend as Z
import ../../../Shared/proofs/eqs.bend as E
import ../../Code/proofs/code_cases.bend as Cc
import ./node_cases.bend as Nc
import ../../../Shared/proofs/kit.bend as K1

# Small types
# -----------

def bool.eq(a: Bool, b: Bool, h: K1.Yes(Sd.Bool.is_eq(a, b))) -> {a == b : Bool}:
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

def quan.eq(a: Bk.Quan, b: Bk.Quan, h: K1.Yes(Nt.Quan.is_eq(a, b))) -> {a == b : Bk.Quan}:
  match a b:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K1.ff({a == b : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K1.ff({a == b : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K1.ff({a == b : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K1.ff({a == b : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K1.ff({a == b : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K1.ff({a == b : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def way.eq(a: Fl.Way, b: Fl.Way, h: K1.Yes(Fl.Way.is_eq(a, b))) -> {a == b : Fl.Way}:
  match a:
    case Fl.Way.run{}:
      match b:
        case Fl.Way.run{}:
          {==}
        case Fl.Way.fun{_}:
          K1.ff({a == b : Fl.Way}, h)
        case Fl.Way.exp{}:
          K1.ff({a == b : Fl.Way}, h)
        case Fl.Way.frame{}:
          K1.ff({a == b : Fl.Way}, h)
    case Fl.Way.fun{d}:
      match d:
        case False{}:
          match b:
            case Fl.Way.run{}:
              K1.ff({a == b : Fl.Way}, h)
            case Fl.Way.fun{d}:
              match d:
                case False{}:
                  {==}
                case True{}:
                  K1.ff({Fl.Way.fun{False{}} == b : Fl.Way}, h)
            case Fl.Way.exp{}:
              K1.ff({Fl.Way.fun{False{}} == b : Fl.Way}, h)
            case Fl.Way.frame{}:
              K1.ff({Fl.Way.fun{False{}} == b : Fl.Way}, h)
        case True{}:
          match b:
            case Fl.Way.run{}:
              K1.ff({Fl.Way.fun{d} == b : Fl.Way}, h)
            case Fl.Way.fun{d}:
              match d:
                case False{}:
                  K1.ff({Fl.Way.fun{True{}} == b : Fl.Way}, h)
                case True{}:
                  {==}
            case Fl.Way.exp{}:
              K1.ff({Fl.Way.fun{True{}} == b : Fl.Way}, h)
            case Fl.Way.frame{}:
              K1.ff({Fl.Way.fun{True{}} == b : Fl.Way}, h)
    case Fl.Way.exp{}:
      match b:
        case Fl.Way.run{}:
          K1.ff({a == b : Fl.Way}, h)
        case Fl.Way.fun{_}:
          K1.ff({a == b : Fl.Way}, h)
        case Fl.Way.exp{}:
          {==}
        case Fl.Way.frame{}:
          K1.ff({a == b : Fl.Way}, h)
    case Fl.Way.frame{}:
      match b:
        case Fl.Way.run{}:
          K1.ff({a == b : Fl.Way}, h)
        case Fl.Way.fun{_}:
          K1.ff({a == b : Fl.Way}, h)
        case Fl.Way.exp{}:
          K1.ff({a == b : Fl.Way}, h)
        case Fl.Way.frame{}:
          {==}

def up.eq(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>, h: K1.Yes(Dr.Nat.maybe_eq(a, b))) -> {a == b : Maybe<&2, Nat>}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{_}:
      K1.ff({a == b : Maybe<&2, Nat>}, h)
    case Some{_} None{}:
      K1.ff({a == b : Maybe<&2, Nat>}, h)
    case Some{+x} Some{+y}:
      %K1.eq.nat(x, y, h) : {Some{x} == Some{_} : Maybe<&2, Nat>}
      {==}

def at.eq(a: Maybe<&2, Fl.Atom>, b: Maybe<&2, Fl.Atom>, +h: K1.Yes(Dr.Atom.at_eq(a, b))) -> {a == b : Maybe<&2, Fl.Atom>}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{Fl.Atom.loc{_}}:
      K1.ff({a == b : Maybe<&2, Fl.Atom>}, h)
    case None{} Some{Fl.Atom.imm{_}}:
      K1.ff({a == b : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.loc{_}} None{}:
      K1.ff({a == b : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.loc{+x}} Some{Fl.Atom.loc{+y}}:
      %K1.eq.nat(x, y, h) : {a == Some{Fl.Atom.loc{_}} : Maybe<&2, Fl.Atom>}
      {==}
    case Some{Fl.Atom.loc{_}} Some{Fl.Atom.imm{_}}:
      K1.ff({a == b : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.imm{_}} None{}:
      K1.ff({a == b : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.imm{_}} Some{Fl.Atom.loc{_}}:
      K1.ff({a == b : Maybe<&2, Fl.Atom>}, h)
    case Some{Fl.Atom.imm{+x}} Some{Fl.Atom.imm{+y}}:
      %Q.val.eq(x, y, h) : {a == Some{Fl.Atom.imm{_}} : Maybe<&2, Fl.Atom>}
      {==}

# Codes
# -----

def atom.eq(a: Cd.Atom, b: Cd.Atom, +h: K1.Yes(Dr.Atom.is_eq(a, b))) -> {a == b : Cd.Atom}:
  match a:
    case Cd.Atom.loc{+xi}:
      match b:
        case Cd.Atom.loc{+yi}:
          %K1.eq.nat(xi, yi, h) : {a == Cd.Atom.loc{_} : Cd.Atom}
          {==}
        case Cd.Atom.lab{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.glo{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K1.ff({a == b : Cd.Atom}, h)
    case Cd.Atom.lab{+xk}:
      match b:
        case Cd.Atom.loc{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.lab{+yk}:
          %K.same.eq(xk, yk, h) : {a == Cd.Atom.lab{_} : Cd.Atom}
          {==}
        case Cd.Atom.rfl{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.glo{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K1.ff({a == b : Cd.Atom}, h)
    case Cd.Atom.rfl{}:
      match b:
        case Cd.Atom.loc{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.lab{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          {==}
        case Cd.Atom.opq{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.glo{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K1.ff({a == b : Cd.Atom}, h)
    case Cd.Atom.opq{}:
      match b:
        case Cd.Atom.loc{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.lab{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          {==}
        case Cd.Atom.nil{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.glo{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K1.ff({a == b : Cd.Atom}, h)
    case Cd.Atom.nil{}:
      match b:
        case Cd.Atom.loc{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.lab{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          {==}
        case Cd.Atom.glo{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          K1.ff({a == b : Cd.Atom}, h)
    case Cd.Atom.glo{+xk}:
      match b:
        case Cd.Atom.loc{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.lab{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.glo{+yk}:
          %K.same.eq(xk, yk, h) : {a == Cd.Atom.glo{_} : Cd.Atom}
          {==}
        case Cd.Atom.bad{}:
          K1.ff({a == b : Cd.Atom}, h)
    case Cd.Atom.bad{}:
      match b:
        case Cd.Atom.loc{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.lab{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.rfl{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.opq{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.nil{}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.glo{_}:
          K1.ff({a == b : Cd.Atom}, h)
        case Cd.Atom.bad{}:
          {==}

def atoms.eq(as: List<&2, Cd.Atom>, bs: List<&2, Cd.Atom>, +h: K1.Yes(Dr.Atoms.is_eq(as, bs))) -> {as == bs : List<&2, Cd.Atom>}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K1.ff({as == bs : List<&2, Cd.Atom>}, h)
    case Con{_, _} Nil{}:
      K1.ff({as == bs : List<&2, Cd.Atom>}, h)
    case Con{+xa, +xr} Con{+ya, +yr}:
      E.sound(E.Eqs.and{Cd.Atom, xa, ya, Dr.Atom.is_eq(xa, ya), he => atom.eq(xa, ya, he), E.Eqs.and{List<&2, Cd.Atom>, xr, yr, Dr.Atoms.is_eq(xr, yr), he => atoms.eq(xr, yr, he), E.Eqs.end{}}}, List<&2, Cd.Atom>, xa => xr => Con{xa, xr}, h)

def lit.eq(a: Cd.Val, b: Cd.Val, +h: K1.Yes(Dr.Lit.is_eq(a, b))) -> {a == b : Cd.Val}:
  match a:
    case Cd.Val.lab{+xk}:
      match b:
        case Cd.Val.lab{+yk}:
          %K.same.eq(xk, yk, h) : {a == Cd.Val.lab{_} : Cd.Val}
          {==}
        case Cd.Val.rfl{}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.opq{}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.tup{_, _, _}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.fun{_, _, _}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.exp{_, _}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.pap{_, _, _}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.nil{}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.con{_, _}:
          K1.ff({a == b : Cd.Val}, h)
    case Cd.Val.rfl{}:
      match b:
        case Cd.Val.lab{_}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.rfl{}:
          {==}
        case Cd.Val.opq{}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.tup{_, _, _}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.fun{_, _, _}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.exp{_, _}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.pap{_, _, _}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.nil{}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.con{_, _}:
          K1.ff({a == b : Cd.Val}, h)
    case Cd.Val.opq{}:
      K1.ff({a == b : Cd.Val}, h)
    case Cd.Val.tup{+xq, +xa, +xb}:
      match b:
        case Cd.Val.lab{_}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.rfl{}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.opq{}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.tup{+yq, +ya, +yb}:
          E.sound(E.Eqs.and{Bk.Quan, xq, yq, Nt.Quan.is_eq(xq, yq), he => quan.eq(xq, yq, he), E.Eqs.and{Cd.Val, xa, ya, Dr.Lit.is_eq(xa, ya), he => lit.eq(xa, ya, he), E.Eqs.and{Cd.Val, xb, yb, Dr.Lit.is_eq(xb, yb), he => lit.eq(xb, yb, he), E.Eqs.end{}}}}, Cd.Val, xq => xa => xb => Cd.Val.tup{xq, xa, xb}, h)
        case Cd.Val.fun{_, _, _}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.exp{_, _}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.pap{_, _, _}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.nil{}:
          K1.ff({a == b : Cd.Val}, h)
        case Cd.Val.con{_, _}:
          K1.ff({a == b : Cd.Val}, h)
    case Cd.Val.fun{_, _, _}:
      K1.ff({a == b : Cd.Val}, h)
    case Cd.Val.exp{_, _}:
      K1.ff({a == b : Cd.Val}, h)
    case Cd.Val.pap{_, _, _}:
      K1.ff({a == b : Cd.Val}, h)
    case Cd.Val.nil{}:
      K1.ff({a == b : Cd.Val}, h)
    case Cd.Val.con{_, _}:
      K1.ff({a == b : Cd.Val}, h)

def code.eq(a: Cd.Code, +b: Cd.Code, +hh: K1.Yes(Dr.Code.is_eq(a, b))) -> {a == b : Cd.Code}:
  match a:
    case Cd.Code.ret{+x}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.ret{x}, 0n, b, Cc.off(Z.Off.ff{}, [0n]), +x2 => hk => E.sound(E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.end{}}, Cd.Code, x => Cd.Code.ret{x}, hk), hh)
    case Cd.Code.lit{+x}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.lit{x}, 1n, b, Cc.off(Z.Off.ff{}, [1n]), +x2 => hk => E.sound(E.Eqs.and{Cd.Val, x, x2, Dr.Lit.is_eq(x, x2), he => lit.eq(x, x2, he), E.Eqs.end{}}, Cd.Code, x => Cd.Code.lit{x}, hk), hh)
    case Cd.Code.eval{+x}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.eval{x}, 2n, b, Cc.off(Z.Off.ff{}, [2n]), +x2 => hk => E.sound(E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.end{}}, Cd.Code, x => Cd.Code.eval{x}, hk), hh)
    case Cd.Code.app{+d, +f, +x}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.app{d, f, x}, 3n, b, Cc.off(Z.Off.ff{}, [3n]), +d2 => +f2 => +x2 => hk => E.sound(E.Eqs.and{Bool, d, d2, Sd.Bool.is_eq(d, d2), he => bool.eq(d, d2, he), E.Eqs.and{Cd.Atom, f, f2, Dr.Atom.is_eq(f, f2), he => atom.eq(f, f2, he), E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.end{}}}}, Cd.Code, d => f => x => Cd.Code.app{d, f, x}, hk), hh)
    case Cd.Code.apply{+d, +f, +x}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.apply{d, f, x}, 4n, b, Cc.off(Z.Off.ff{}, [4n]), +d2 => +f2 => +x2 => hk => E.sound(E.Eqs.and{Bool, d, d2, Sd.Bool.is_eq(d, d2), he => bool.eq(d, d2, he), E.Eqs.and{Cd.Atom, f, f2, Dr.Atom.is_eq(f, f2), he => atom.eq(f, f2, he), E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.end{}}}}, Cd.Code, d => f => x => Cd.Code.apply{d, f, x}, hk), hh)
    case Cd.Code.call{+k, +as}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.call{k, as}, 5n, b, Cc.off(Z.Off.ff{}, [5n]), +k2 => +as2 => hk => E.sound(E.Eqs.and{List<&2, Word(8n)>, k, k2, Nm.Name.same(k, k2), he => K.same.eq(k, k2, he), E.Eqs.and{List<&2, Cd.Atom>, as, as2, Dr.Atoms.is_eq(as, as2), he => atoms.eq(as, as2, he), E.Eqs.end{}}}, Cd.Code, k => as => Cd.Code.call{k, as}, hk), hh)
    case Cd.Code.jump{+k}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.jump{k}, 6n, b, Cc.off(Z.Off.ff{}, [6n]), +k2 => hk => E.sound(E.Eqs.and{List<&2, Word(8n)>, k, k2, Nm.Name.same(k, k2), he => K.same.eq(k, k2, he), E.Eqs.end{}}, Cd.Code, k => Cd.Code.jump{k}, hk), hh)
    case Cd.Code.pap{+k, +d, +x, +c}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.pap{k, d, x, c}, 12n, b, Cc.off(Z.Off.ff{}, [12n]), +k2 => +d2 => +x2 => +c2 => hk => E.sound(E.Eqs.and{Bool, d, d2, Sd.Bool.is_eq(d, d2), he => bool.eq(d, d2, he), E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.and{List<&2, Word(8n)>, k, k2, Nm.Name.same(k, k2), he => K.same.eq(k, k2, he), E.Eqs.and{Cd.Code, c, c2, Dr.Code.is_eq(c, c2), he => code.eq(c, c2, he), E.Eqs.end{}}}}}, Cd.Code, d => x => k => c => Cd.Code.pap{k, d, x, c}, hk), hh)
    case Cd.Code.more{+x, +h, +m}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.more{x, h, m}, 22n, b, Cc.off(Z.Off.ff{}, [22n]), +x2 => +h2 => +m2 => hk => E.sound(E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.and{Cd.Code, h, h2, Dr.Code.is_eq(h, h2), he => code.eq(h, h2, he), E.Eqs.and{Cd.Code, m, m2, Dr.Code.is_eq(m, m2), he => code.eq(m, m2, he), E.Eqs.end{}}}}, Cd.Code, x => h => m => Cd.Code.more{x, h, m}, hk), hh)
    case Cd.Code.push{+f, +as, +c}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.push{f, as, c}, 7n, b, Cc.off(Z.Off.ff{}, [7n]), +f2 => +as2 => +c2 => hk => E.sound(E.Eqs.and{List<&2, Cd.Atom>, as, as2, Dr.Atoms.is_eq(as, as2), he => atoms.eq(as, as2, he), E.Eqs.and{Cd.Code, f, f2, Dr.Code.is_eq(f, f2), he => code.eq(f, f2, he), E.Eqs.and{Cd.Code, c, c2, Dr.Code.is_eq(c, c2), he => code.eq(c, c2, he), E.Eqs.end{}}}}, Cd.Code, as => f => c => Cd.Code.push{f, as, c}, hk), hh)
    case Cd.Code.tup{+q, +x, +y, +c}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.tup{q, x, y, c}, 8n, b, Cc.off(Z.Off.ff{}, [8n]), +q2 => +x2 => +y2 => +c2 => hk => E.sound(E.Eqs.and{Bk.Quan, q, q2, Nt.Quan.is_eq(q, q2), he => quan.eq(q, q2, he), E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.and{Cd.Atom, y, y2, Dr.Atom.is_eq(y, y2), he => atom.eq(y, y2, he), E.Eqs.and{Cd.Code, c, c2, Dr.Code.is_eq(c, c2), he => code.eq(c, c2, he), E.Eqs.end{}}}}}, Cd.Code, q => x => y => c => Cd.Code.tup{q, x, y, c}, hk), hh)
    case Cd.Code.con{+x, +y, +c}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.con{x, y, c}, 9n, b, Cc.off(Z.Off.ff{}, [9n]), +x2 => +y2 => +c2 => hk => E.sound(E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.and{Cd.Atom, y, y2, Dr.Atom.is_eq(y, y2), he => atom.eq(y, y2, he), E.Eqs.and{Cd.Code, c, c2, Dr.Code.is_eq(c, c2), he => code.eq(c, c2, he), E.Eqs.end{}}}}, Cd.Code, x => y => c => Cd.Code.con{x, y, c}, hk), hh)
    case Cd.Code.clo{+q, +f, +as, +c}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.clo{q, f, as, c}, 10n, b, Cc.off(Z.Off.ff{}, [10n]), +q2 => +f2 => +as2 => +c2 => hk => E.sound(E.Eqs.and{Bool, q, q2, Sd.Bool.is_eq(q, q2), he => bool.eq(q, q2, he), E.Eqs.and{List<&2, Cd.Atom>, as, as2, Dr.Atoms.is_eq(as, as2), he => atoms.eq(as, as2, he), E.Eqs.and{Cd.Code, f, f2, Dr.Code.is_eq(f, f2), he => code.eq(f, f2, he), E.Eqs.and{Cd.Code, c, c2, Dr.Code.is_eq(c, c2), he => code.eq(c, c2, he), E.Eqs.end{}}}}}, Cd.Code, q => as => f => c => Cd.Code.clo{q, f, as, c}, hk), hh)
    case Cd.Code.exp{+f, +as, +c}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.exp{f, as, c}, 11n, b, Cc.off(Z.Off.ff{}, [11n]), +f2 => +as2 => +c2 => hk => E.sound(E.Eqs.and{List<&2, Cd.Atom>, as, as2, Dr.Atoms.is_eq(as, as2), he => atoms.eq(as, as2, he), E.Eqs.and{Cd.Code, f, f2, Dr.Code.is_eq(f, f2), he => code.eq(f, f2, he), E.Eqs.and{Cd.Code, c, c2, Dr.Code.is_eq(c, c2), he => code.eq(c, c2, he), E.Eqs.end{}}}}, Cd.Code, as => f => c => Cd.Code.exp{f, as, c}, hk), hh)
    case Cd.Code.open{+x, +c}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.open{x, c}, 13n, b, Cc.off(Z.Off.ff{}, [13n]), +x2 => +c2 => hk => E.sound(E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.and{Cd.Code, c, c2, Dr.Code.is_eq(c, c2), he => code.eq(c, c2, he), E.Eqs.end{}}}, Cd.Code, x => c => Cd.Code.open{x, c}, hk), hh)
    case Cd.Code.split{+q, +x, +c}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.split{q, x, c}, 14n, b, Cc.off(Z.Off.ff{}, [14n]), +q2 => +x2 => +c2 => hk => E.sound(E.Eqs.and{Bool, q, q2, Sd.Bool.is_eq(q, q2), he => bool.eq(q, q2, he), E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.and{Cd.Code, c, c2, Dr.Code.is_eq(c, c2), he => code.eq(c, c2, he), E.Eqs.end{}}}}, Cd.Code, q => x => c => Cd.Code.split{q, x, c}, hk), hh)
    case Cd.Code.unpair{+x, +c}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.unpair{x, c}, 15n, b, Cc.off(Z.Off.ff{}, [15n]), +x2 => +c2 => hk => E.sound(E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.and{Cd.Code, c, c2, Dr.Code.is_eq(c, c2), he => code.eq(c, c2, he), E.Eqs.end{}}}, Cd.Code, x => c => Cd.Code.unpair{x, c}, hk), hh)
    case Cd.Code.data{+x, +c}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.data{x, c}, 16n, b, Cc.off(Z.Off.ff{}, [16n]), +x2 => +c2 => hk => E.sound(E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.and{Cd.Code, c, c2, Dr.Code.is_eq(c, c2), he => code.eq(c, c2, he), E.Eqs.end{}}}, Cd.Code, x => c => Cd.Code.data{x, c}, hk), hh)
    case Cd.Code.mat{+x, +k, +h, +m}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.mat{x, k, h, m}, 17n, b, Cc.off(Z.Off.ff{}, [17n]), +x2 => +k2 => +h2 => +m2 => hk => E.sound(E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.and{List<&2, Word(8n)>, k, k2, Nm.Name.same(k, k2), he => K.same.eq(k, k2, he), E.Eqs.and{Cd.Code, h, h2, Dr.Code.is_eq(h, h2), he => code.eq(h, h2, he), E.Eqs.and{Cd.Code, m, m2, Dr.Code.is_eq(m, m2), he => code.eq(m, m2, he), E.Eqs.end{}}}}}, Cd.Code, x => k => h => m => Cd.Code.mat{x, k, h, m}, hk), hh)
    case Cd.Code.case{+x, +k, +r, +h, +m}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.case{x, k, r, h, m}, 18n, b, Cc.off(Z.Off.ff{}, [18n]), +x2 => +k2 => +r2 => +h2 => +m2 => hk => E.sound(E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.and{List<&2, Word(8n)>, k, k2, Nm.Name.same(k, k2), he => K.same.eq(k, k2, he), E.Eqs.and{Nat, r, r2, Nat.is_eq(r, r2), he => K1.eq.nat(r, r2, he), E.Eqs.and{Cd.Code, h, h2, Dr.Code.is_eq(h, h2), he => code.eq(h, h2, he), E.Eqs.and{Cd.Code, m, m2, Dr.Code.is_eq(m, m2), he => code.eq(m, m2, he), E.Eqs.end{}}}}}}, Cd.Code, x => k => r => h => m => Cd.Code.case{x, k, r, h, m}, hk), hh)
    case Cd.Code.rfl{+x, +c}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.rfl{x, c}, 19n, b, Cc.off(Z.Off.ff{}, [19n]), +x2 => +c2 => hk => E.sound(E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.and{Cd.Code, c, c2, Dr.Code.is_eq(c, c2), he => code.eq(c, c2, he), E.Eqs.end{}}}, Cd.Code, x => c => Cd.Code.rfl{x, c}, hk), hh)
    case Cd.Code.min{+x, +y}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.min{x, y}, 20n, b, Cc.off(Z.Off.ff{}, [20n]), +x2 => +y2 => hk => E.sound(E.Eqs.and{Cd.Atom, x, x2, Dr.Atom.is_eq(x, x2), he => atom.eq(x, x2, he), E.Eqs.and{Cd.Atom, y, y2, Dr.Atom.is_eq(y, y2), he => atom.eq(y, y2, he), E.Eqs.end{}}}, Cd.Code, x => y => Cd.Code.min{x, y}, hk), hh)
    case Cd.Code.cut{+as, +c}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.cut{as, c}, 21n, b, Cc.off(Z.Off.ff{}, [21n]), +as2 => +c2 => hk => E.sound(E.Eqs.and{List<&2, Cd.Atom>, as, as2, Dr.Atoms.is_eq(as, as2), he => atoms.eq(as, as2, he), E.Eqs.and{Cd.Code, c, c2, Dr.Code.is_eq(c, c2), he => code.eq(c, c2, he), E.Eqs.end{}}}, Cd.Code, as => c => Cd.Code.cut{as, c}, hk), hh)
    case Cd.Code.stuck{}:
      Cc.eq((v => w => Dr.Code.is_eq(v, w)), Cd.Code.stuck{}, 23n, b, Cc.off(Z.Off.ff{}, [23n]), _ => {==}, hh)

def node.eq(a: Dr.Node, +b: Dr.Node, +hh: K1.Yes(Dr.Node.is_eq(a, b))) -> {a == b : Dr.Node}:
  match a:
    case Dr.Node.any{}:
      Nc.eq((v => w => Dr.Node.is_eq(v, w)), Dr.Node.any{}, 0n, b, Nc.off(Z.Off.ff{}, [0n]), _ => {==}, hh)
    case Dr.Node.tup{+q, +x, +y}:
      Nc.eq((v => w => Dr.Node.is_eq(v, w)), Dr.Node.tup{q, x, y}, 1n, b, Nc.off(Z.Off.ff{}, [1n]), +q2 => +x2 => +y2 => hk => E.sound(E.Eqs.and{Bk.Quan, q, q2, Nt.Quan.is_eq(q, q2), he => quan.eq(q, q2, he), E.Eqs.and{Dr.Sym, x, x2, Dr.Sym.is_eq(x, x2), he => Q.sym.eq(x, x2, he), E.Eqs.and{Dr.Sym, y, y2, Dr.Sym.is_eq(y, y2), he => Q.sym.eq(y, y2, he), E.Eqs.end{}}}}, Dr.Node, q => x => y => Dr.Node.tup{q, x, y}, hk), hh)
    case Dr.Node.row{+as}:
      Nc.eq((v => w => Dr.Node.is_eq(v, w)), Dr.Node.row{as}, 2n, b, Nc.off(Z.Off.ff{}, [2n]), +as2 => hk => E.sound(E.Eqs.and{List<&2, Dr.Sym>, as, as2, Dr.Syms.is_eq(as, as2), he => Q.syms.eq(as, as2, he), E.Eqs.end{}}, Dr.Node, as => Dr.Node.row{as}, hk), hh)
    case Dr.Node.ctor{+k, +as}:
      Nc.eq((v => w => Dr.Node.is_eq(v, w)), Dr.Node.ctor{k, as}, 3n, b, Nc.off(Z.Off.ff{}, [3n]), +k2 => +as2 => hk => E.sound(E.Eqs.and{List<&2, Word(8n)>, k, k2, Nm.Name.same(k, k2), he => K.same.eq(k, k2, he), E.Eqs.and{List<&2, Dr.Sym>, as, as2, Dr.Syms.is_eq(as, as2), he => Q.syms.eq(as, as2, he), E.Eqs.end{}}}, Dr.Node, k => as => Dr.Node.ctor{k, as}, hk), hh)
    case Dr.Node.pap{+k, +d, +p}:
      Nc.eq((v => w => Dr.Node.is_eq(v, w)), Dr.Node.pap{k, d, p}, 8n, b, Nc.off(Z.Off.ff{}, [8n]), +k2 => +d2 => +p2 => hk => E.sound(E.Eqs.and{Bool, d, d2, Sd.Bool.is_eq(d, d2), he => bool.eq(d, d2, he), E.Eqs.and{List<&2, Word(8n)>, k, k2, Nm.Name.same(k, k2), he => K.same.eq(k, k2, he), E.Eqs.and{Dr.Sym, p, p2, Dr.Sym.is_eq(p, p2), he => Q.sym.eq(p, p2, he), E.Eqs.end{}}}}, Dr.Node, d => k => p => Dr.Node.pap{k, d, p}, hk), hh)
    case Dr.Node.fun{+d, +f, +vs}:
      Nc.eq((v => w => Dr.Node.is_eq(v, w)), Dr.Node.fun{d, f, vs}, 7n, b, Nc.off(Z.Off.ff{}, [7n]), +d2 => +f2 => +vs2 => hk => E.sound(E.Eqs.and{Bool, d, d2, Sd.Bool.is_eq(d, d2), he => bool.eq(d, d2, he), E.Eqs.and{List<&2, Dr.Sym>, vs, vs2, Dr.Syms.is_eq(vs, vs2), he => Q.syms.eq(vs, vs2, he), E.Eqs.and{Cd.Code, f, f2, Dr.Code.is_eq(f, f2), he => code.eq(f, f2, he), E.Eqs.end{}}}}, Dr.Node, d => vs => f => Dr.Node.fun{d, f, vs}, hk), hh)
    case Dr.Node.exp{+f, +vs}:
      Nc.eq((v => w => Dr.Node.is_eq(v, w)), Dr.Node.exp{f, vs}, 9n, b, Nc.off(Z.Off.ff{}, [9n]), +f2 => +vs2 => hk => E.sound(E.Eqs.and{List<&2, Dr.Sym>, vs, vs2, Dr.Syms.is_eq(vs, vs2), he => Q.syms.eq(vs, vs2, he), E.Eqs.and{Cd.Code, f, f2, Dr.Code.is_eq(f, f2), he => code.eq(f, f2, he), E.Eqs.end{}}}, Dr.Node, vs => f => Dr.Node.exp{f, vs}, hk), hh)
    case Dr.Node.norm{_}:
      K1.ff({a == b : Dr.Node}, hh)
    case Dr.Node.view{_, _}:
      K1.ff({a == b : Dr.Node}, hh)
    case Dr.Node.two{_, _, _}:
      K1.ff({a == b : Dr.Node}, hh)
    case Dr.Node.part{_, _, _}:
      K1.ff({a == b : Dr.Node}, hh)
    case Dr.Node.rest{_, _}:
      K1.ff({a == b : Dr.Node}, hh)
    case Dr.Node.tail{_, _, _}:
      K1.ff({a == b : Dr.Node}, hh)
    case Dr.Node.open{_}:
      K1.ff({a == b : Dr.Node}, hh)
    case Dr.Node.prim{_, _, _}:
      K1.ff({a == b : Dr.Node}, hh)
    case Dr.Node.pick{_, _, _, _, _}:
      K1.ff({a == b : Dr.Node}, hh)

def ent.eq(a: Dr.Ent, b: Dr.Ent, +h: K1.Yes(Dr.Ent.is_eq(a, b))) -> {a == b : Dr.Ent}:
  match a b:
    case Dr.Ent{+xa, +xn, +xs, +xu} Dr.Ent{+ya, +yn, +ys, +yu}:
      E.sound(E.Eqs.and{Dr.Sort, xs, ys, Dr.Sort.is_eq(xs, ys), he => T.sort.eq(xs, ys, he), E.Eqs.and{Maybe<&2, Fl.Atom>, xa, ya, Dr.Atom.at_eq(xa, ya), he => at.eq(xa, ya, he), E.Eqs.and{Maybe<&2, Nat>, xu, yu, Dr.Nat.maybe_eq(xu, yu), he => up.eq(xu, yu, he), E.Eqs.and{Dr.Node, xn, yn, Dr.Node.is_eq(xn, yn), he => node.eq(xn, yn, he), E.Eqs.end{}}}}}, Dr.Ent, xs => xa => xu => xn => Dr.Ent{xa, xn, xs, xu}, h)

def maybe.eq(a: Maybe<&2, Dr.Ent>, b: Maybe<&2, Dr.Ent>, +h: K1.Yes(Dr.Ent.maybe_eq(a, b))) -> {a == b : Maybe<&2, Dr.Ent>}:
  match a b:
    case Some{+x} Some{+y}:
      %ent.eq(x, y, h) : {Some{x} == Some{_} : Maybe<&2, Dr.Ent>}
      {==}
    case None{} None{}:
      {==}
    case Some{_} None{}:
      K1.ff({a == b : Maybe<&2, Dr.Ent>}, h)
    case None{} Some{_}:
      K1.ff({a == b : Maybe<&2, Dr.Ent>}, h)

def ents.eq(as: Dr.Ix, bs: Dr.Ix, +h: K1.Yes(Dr.Ents.is_eq(as, bs))) -> {as == bs : Dr.Ix}:
  match as bs:
    case Dr.Ix.tip{} Dr.Ix.tip{}:
      {==}
    case Dr.Ix.tip{} Dr.Ix.bin{_, _, _}:
      K1.ff({as == bs : Dr.Ix}, h)
    case Dr.Ix.bin{_, _, _} Dr.Ix.tip{}:
      K1.ff({as == bs : Dr.Ix}, h)
    case Dr.Ix.bin{+xe, +xl, +xr} Dr.Ix.bin{+ye, +yl, +yr}:
      E.sound(E.Eqs.and{Maybe<&2, Dr.Ent>, xe, ye, Dr.Ent.maybe_eq(xe, ye), he => maybe.eq(xe, ye, he), E.Eqs.and{Dr.Ix, xl, yl, Dr.Ents.is_eq(xl, yl), he => ents.eq(xl, yl, he), E.Eqs.and{Dr.Ix, xr, yr, Dr.Ents.is_eq(xr, yr), he => ents.eq(xr, yr, he), E.Eqs.end{}}}}, Dr.Ix, xe => xl => xr => Dr.Ix.bin{xe, xl, xr}, h)

def tab.eq(a: Dr.Tab, b: Dr.Tab, +h: K1.Yes(Dr.Tab.is_eq(a, b))) -> {a == b : Dr.Tab}:
  match a b:
    case Dr.Tab{+xe, +xm, +xn} Dr.Tab{+ye, +ym, +yn}:
      E.sound(E.Eqs.and{Nat, xm, ym, Nat.is_eq(xm, ym), he => K1.eq.nat(xm, ym, he), E.Eqs.and{Nat, xn, yn, Nat.is_eq(xn, yn), he => K1.eq.nat(xn, yn, he), E.Eqs.and{Dr.Ix, xe, ye, Dr.Ents.is_eq(xe, ye), he => ents.eq(xe, ye, he), E.Eqs.end{}}}}, Dr.Tab, xm => xn => xe => Dr.Tab{xe, xm, xn}, h)

# Templates
# ---------

def mark.eq(a: Dr.Mark, b: Dr.Mark, h: K1.Yes(Dr.Mark.is_eq(a, b))) -> {a == b : Dr.Mark}:
  match a b:
    case Dr.Mark.one{} Dr.Mark.one{}:
      {==}
    case Dr.Mark.one{} Dr.Mark.some{}:
      K1.ff({a == b : Dr.Mark}, h)
    case Dr.Mark.one{} Dr.Mark.two{}:
      K1.ff({a == b : Dr.Mark}, h)
    case Dr.Mark.some{} Dr.Mark.one{}:
      K1.ff({a == b : Dr.Mark}, h)
    case Dr.Mark.some{} Dr.Mark.some{}:
      {==}
    case Dr.Mark.some{} Dr.Mark.two{}:
      K1.ff({a == b : Dr.Mark}, h)
    case Dr.Mark.two{} Dr.Mark.one{}:
      K1.ff({a == b : Dr.Mark}, h)
    case Dr.Mark.two{} Dr.Mark.some{}:
      K1.ff({a == b : Dr.Mark}, h)
    case Dr.Mark.two{} Dr.Mark.two{}:
      {==}

def frs.eq(as: List<&2, Dr.Fr>, bs: List<&2, Dr.Fr>, +h: K1.Yes(Dr.Frs.is_eq(as, bs))) -> {as == bs : List<&2, Dr.Fr>}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{Dr.Fr{_, _, _}, _}:
      K1.ff({as == bs : List<&2, Dr.Fr>}, h)
    case Con{Dr.Fr{_, _, _}, _} Nil{}:
      K1.ff({as == bs : List<&2, Dr.Fr>}, h)
    case Con{Dr.Fr{+xf, +xw, +xk}, +xr} Con{Dr.Fr{+yf, +yw, +yk}, +yr}:
      E.sound(E.Eqs.and{Dr.Mark, xk, yk, Dr.Mark.is_eq(xk, yk), he => mark.eq(xk, yk, he), E.Eqs.and{List<&2, Dr.Sym>, xw, yw, Dr.Syms.is_eq(xw, yw), he => Q.syms.eq(xw, yw, he), E.Eqs.and{List<&2, Dr.Fr>, xr, yr, Dr.Frs.is_eq(xr, yr), he => frs.eq(xr, yr, he), E.Eqs.and{Cd.Code, xf, yf, Dr.Code.is_eq(xf, yf), he => code.eq(xf, yf, he), E.Eqs.end{}}}}}, List<&2, Dr.Fr>, xk => xw => xr => xf => Con{Dr.Fr{xf, xw, xk}, xr}, h)

def body.eq(a: Dr.Body, b: Dr.Body, +h: K1.Yes(Dr.Body.is_eq(a, b))) -> {a == b : Dr.Body}:
  match a:
    case Dr.Body.fun{+xf, +xw}:
      match b:
        case Dr.Body.fun{+yf, +yw}:
          E.sound(E.Eqs.and{List<&2, Dr.Sym>, xw, yw, Dr.Syms.is_eq(xw, yw), he => Q.syms.eq(xw, yw, he), E.Eqs.and{Cd.Code, xf, yf, Dr.Code.is_eq(xf, yf), he => code.eq(xf, yf, he), E.Eqs.end{}}}, Dr.Body, xw => xf => Dr.Body.fun{xf, xw}, h)
        case Dr.Body.pap{_, _, _}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.args{_, _}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.frs{_}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.go{_, _, _, _}:
          K1.ff({a == b : Dr.Body}, h)
    case Dr.Body.pap{+xk, +xd, +xa}:
      match b:
        case Dr.Body.fun{_, _}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.pap{+yk, +yd, +ya}:
          E.sound(E.Eqs.and{Bool, xd, yd, Sd.Bool.is_eq(xd, yd), he => bool.eq(xd, yd, he), E.Eqs.and{Dr.Sym, xa, ya, Dr.Sym.is_eq(xa, ya), he => Q.sym.eq(xa, ya, he), E.Eqs.and{List<&2, Word(8n)>, xk, yk, Nm.Name.same(xk, yk), he => K.same.eq(xk, yk, he), E.Eqs.end{}}}}, Dr.Body, xd => xa => xk => Dr.Body.pap{xk, xd, xa}, h)
        case Dr.Body.args{_, _}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.frs{_}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.go{_, _, _, _}:
          K1.ff({a == b : Dr.Body}, h)
    case Dr.Body.args{+xk, +xa}:
      match b:
        case Dr.Body.fun{_, _}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.pap{_, _, _}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.args{+yk, +ya}:
          E.sound(E.Eqs.and{Dr.Sym, xa, ya, Dr.Sym.is_eq(xa, ya), he => Q.sym.eq(xa, ya, he), E.Eqs.and{List<&2, Word(8n)>, xk, yk, Nm.Name.same(xk, yk), he => K.same.eq(xk, yk, he), E.Eqs.end{}}}, Dr.Body, xa => xk => Dr.Body.args{xk, xa}, h)
        case Dr.Body.frs{_}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.go{_, _, _, _}:
          K1.ff({a == b : Dr.Body}, h)
    case Dr.Body.frs{+xr}:
      match b:
        case Dr.Body.fun{_, _}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.pap{_, _, _}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.args{_, _}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.frs{+yr}:
          %frs.eq(xr, yr, h) : {a == Dr.Body.frs{_} : Dr.Body}
          {==}
        case Dr.Body.go{_, _, _, _}:
          K1.ff({a == b : Dr.Body}, h)
    case Dr.Body.go{+xc, +xw, +xr, +xn}:
      match b:
        case Dr.Body.fun{_, _}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.pap{_, _, _}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.args{_, _}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.frs{_}:
          K1.ff({a == b : Dr.Body}, h)
        case Dr.Body.go{+yc, +yw, +yr, +yn}:
          E.sound(E.Eqs.and{Nat, xn, yn, Nat.is_eq(xn, yn), he => K1.eq.nat(xn, yn, he), E.Eqs.and{List<&2, Dr.Sym>, xw, yw, Dr.Syms.is_eq(xw, yw), he => Q.syms.eq(xw, yw, he), E.Eqs.and{Cd.Code, xc, yc, Dr.Code.is_eq(xc, yc), he => code.eq(xc, yc, he), E.Eqs.and{List<&2, Dr.Fr>, xr, yr, Dr.Frs.is_eq(xr, yr), he => frs.eq(xr, yr, he), E.Eqs.end{}}}}}, Dr.Body, xn => xw => xc => xr => Dr.Body.go{xc, xw, xr, xn}, h)

def tpl.eq(a: Dr.Tpl, b: Dr.Tpl, +h: K1.Yes(Dr.Tpl.is_eq(a, b))) -> {a == b : Dr.Tpl}:
  match a b:
    case Dr.Tpl{+xw, +xb, +xt, +xs} Dr.Tpl{+yw, +yb, +yt, +ys}:
      E.sound(E.Eqs.and{Bool, xs, ys, Sd.Bool.is_eq(xs, ys), he => bool.eq(xs, ys, he), E.Eqs.and{Fl.Way, xw, yw, Fl.Way.is_eq(xw, yw), he => way.eq(xw, yw, he), E.Eqs.and{Dr.Tab, xt, yt, Dr.Tab.is_eq(xt, yt), he => tab.eq(xt, yt, he), E.Eqs.and{Dr.Body, xb, yb, Dr.Body.is_eq(xb, yb), he => body.eq(xb, yb, he), E.Eqs.end{}}}}}, Dr.Tpl, xs => xw => xt => xb => Dr.Tpl{xw, xb, xt, xs}, h)

def W.tpl.same(a, b, h):
  tpl.eq(a, b, h)
