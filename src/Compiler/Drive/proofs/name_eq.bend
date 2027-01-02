# Drive: symbols that compare equal are equal
# ===========================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/cases.bend as Z
import ../../Flow/proofs/val_cases.bend as Vc
import ../impl.bend as Dr
import ./rel.bend as R
import ./val_kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo

# Booleans
# --------

# Words
# -----

def half(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n:
      0n
    case 2n+p:
      1n+half(p)

def half.even(n: Nat) -> {half(Nat.double(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      %Equal.sym(Nat, half(Nat.double(np)), np, half.even(np)) :
        {1n+_ == 1n+np : Nat}
      {==}

def half.odd(n: Nat) -> {half(1n+Nat.double(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      %Equal.sym(Nat, half(1n+Nat.double(np)), np, half.odd(np)) :
        {1n+_ == 1n+np : Nat}
      {==}

def odd.odd(n: Nat) -> K1.Yes(Q.odd(1n+Nat.double(n))):
  match n:
    case 0n:
      {==}
    case 1n+np:
      odd.odd(np)

def word.bit(+n: Nat, b: Bool, +t: Word(n)) -> {Q.odd(Word.to_nat(1n+n, WCon{b, t})) == b : Bool}:
  match b:
    case False{}:
      Q.bit.odd(False{}, Word.to_nat(n, t))
    case True{}:
      odd.odd(Word.to_nat(n, t))

def word.rest(+n: Nat, b: Bool, +t: Word(n)) -> {half(Word.to_nat(1n+n, WCon{b, t})) == Word.to_nat(n, t) : Nat}:
  match b:
    case False{}:
      half.even(Word.to_nat(n, t))
    case True{}:
      half.odd(Word.to_nat(n, t))

# a Word is the only one of its number
def word.inj(n: Nat, v: Word(n), w: Word(n), +h: {Word.to_nat(n, v) == Word.to_nat(n, w) : Nat}) -> {v == w : Word(n)}:
  match n:
    case 0n:
      match v w:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match v w:
        case WCon{+b, +t} WCon{+c, +u}:
          +m = Word.to_nat(1n+p, v)
          +k = Word.to_nat(1n+p, w)
          %Equal.trans(Bool, b, Q.odd(k), c, (%word.bit(p, b, t) : {_ == Q.odd(k) : Bool}; %h : {Q.odd(m) == Q.odd(_) : Bool}; {==}), word.bit(p, c, u)) :
            {v == WCon{_, u} : Word(1n+p)}
          %word.inj(p, t, u, (%word.rest(p, c, u) : {Word.to_nat(p, t) == _ : Nat}; %word.rest(p, b, t) : {_ == half(k) : Nat}; %h : {half(m) == half(_) : Nat}; {==})) :
            {v == WCon{b, _} : Word(1n+p)}
          {==}

def fn.eq(f: Nt.Fn, g: Nt.Fn, +h: K1.Yes(Nt.Fn.is_eq(f, g))) -> {f == g : Nt.Fn}:
  match f g:
    case Nt.Fn.def{+s, +k, +i} Nt.Fn.def{+t, +j, +l}:
      +a = Nt.Side.is_eq(s, t)
      +b = Sd.Name.is_eq(k, j)
      +c = Nat.is_eq(i, l)
      %{\{Nt.Side.call: \{Nt.Side.call: h2 => {==}; \{Nt.Side.value: h2 => Empty.absurd({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, {(%h2 : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty}); \{Nt.Side.tree: h2 => Empty.absurd({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, {(%h2 : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty}); \{}}}}; \{Nt.Side.value: \{Nt.Side.call: h2 => Empty.absurd({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, {(%h2 : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty}); \{Nt.Side.value: h2 => {==}; \{Nt.Side.tree: h2 => Empty.absurd({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, {(%h2 : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty}); \{}}}}; \{Nt.Side.tree: \{Nt.Side.call: h2 => Empty.absurd({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, {(%h2 : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty}); \{Nt.Side.value: h2 => Empty.absurd({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, {(%h2 : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty}); \{Nt.Side.tree: h2 => {==}; \{}}}}; \{}}}} : @s2: Nt.Side -> @t2: Nt.Side -> @h2: K1.Yes(Nt.Side.is_eq(s2, t2)) -> {s2 == t2 : Nt.Side}}(s, t, K1.and.l(a, b, K1.and.l(Bool.and(a, b), c, h))) : {f == Nt.Fn.def{_, j, l} : Nt.Fn}
      %K.name.eq(k, j, K1.and.r(a, b, K1.and.l(Bool.and(a, b), c, h))) : {f == Nt.Fn.def{s, _, l} : Nt.Fn}
      %K1.eq.nat(i, l, K1.and.r(Bool.and(a, b), c, h)) : {f == Nt.Fn.def{s, k, _} : Nt.Fn}
      {==}
    case Nt.Fn.rt{+i} Nt.Fn.rt{+j}:
      %K1.eq.nat(i, j, h) : {f == Nt.Fn.rt{_} : Nt.Fn}
      {==}
    case Nt.Fn.def{_, _, _} Nt.Fn.rt{_}:
      K1.ff({f == g : Nt.Fn}, h)
    case Nt.Fn.rt{_} Nt.Fn.def{_, _, _}:
      K1.ff({f == g : Nt.Fn}, h)

# constants that compare equal are equal
def val.eq(a: Fl.Val, +b: Fl.Val, +h: K1.Yes(Dr.Val.is_eq(a, b))) -> {a == b : Fl.Val}:
  match a:
    case Fl.Val.lab{+k}:
      Vc.eq((v => w => Dr.Val.is_eq(v, w)), Fl.Val.lab{k}, 0n, b, Vc.off(Z.Off.ff{}, [0n]), y => h2 => (%K.same.eq(k, y, h2) : {Fl.Val.lab{k} == Fl.Val.lab{_} : Fl.Val}; {==}), h)
    case Fl.Val.nat{+m}:
      Vc.eq((v => w => Dr.Val.is_eq(v, w)), Fl.Val.nat{m}, 5n, b, Vc.off(Z.Off.ff{}, [5n]), +y => h2 => Equal.cong(Nat, Fl.Val, z => Fl.Val.nat{z}, m, y, K1.eq.nat(m, y, h2)), h)
    case Fl.Val.u32{+x}:
      Vc.eq((v => w => Dr.Val.is_eq(v, w)), Fl.Val.u32{x}, 6n, b, Vc.off(Z.Off.ff{}, [6n]), +y => h2 => Equal.cong(U32, Fl.Val, z => Fl.Val.u32{z}, x, y, Q.eq.of(x, y, h2)), h)
    case Fl.Val.rfl{}:
      Vc.eq((v => w => Dr.Val.is_eq(v, w)), Fl.Val.rfl{}, 1n, b, Vc.off(Z.Off.ff{}, [1n]), _ => {==}, h)
    case Fl.Val.opq{}:
      Vc.eq((v => w => Dr.Val.is_eq(v, w)), Fl.Val.opq{}, 2n, b, Vc.off(Z.Off.ff{}, [2n]), _ => {==}, h)
    case Fl.Val.nil{}:
      Vc.eq((v => w => Dr.Val.is_eq(v, w)), Fl.Val.nil{}, 11n, b, Vc.off(Z.Off.ff{}, [11n]), _ => {==}, h)
    case Fl.Val.word{+m, +v}:
      Vc.eq((v => w => Dr.Val.is_eq(v, w)), Fl.Val.word{m, v}, 7n, b, Vc.off(Z.Off.ff{}, [7n]), n => w => h2 => (-t1 = Nat.is_eq(Word.to_nat(m, v), Word.to_nat(n, w)); {(%K1.eq.nat(m, n, Bo.then.l(Nat.is_eq(m, n), u => t1, h2)) : @+w2: Word(_) -> @h22: K1.Yes(Nat.is_eq(Word.to_nat(m, v), Word.to_nat(_, w2))) -> {Fl.Val.word{m, v} == Fl.Val.word{_, w2} : Fl.Val}; w2 => h22 => Equal.cong(Word(m), Fl.Val, u => Fl.Val.word{m, u}, v, w2, word.inj(m, v, w2, K1.eq.nat(Word.to_nat(m, v), Word.to_nat(m, w2), h22)))) : @+w2: Word(n) -> @h22: K1.Yes(Nat.is_eq(Word.to_nat(m, v), Word.to_nat(n, w2))) -> {Fl.Val.word{m, v} == Fl.Val.word{n, w2} : Fl.Val}}(w, Bo.then.r(Nat.is_eq(m, n), u => t1, h2))), h)
    case Fl.Val.ctor{+k, +vs}:
      Vc.only(vs, u => K1.Yes(Dr.Val.is_eq(Fl.Val.ctor{k, u}, b)), u => {Fl.Val.ctor{k, u} == b : Fl.Val}, [11n], Vc.off(Z.Off.ff{}, [11n]), (+h1 =>
        Vc.eq((v => w => Dr.Val.is_eq(v, w)), Fl.Val.ctor{k, Fl.Val.nil{}}, 4n, b, Vc.off(Z.Off.ff{}, [4n]), +y => us => +h2 =>
          Vc.only(us, u => K1.Yes(Dr.Val.is_eq(Fl.Val.ctor{k, Fl.Val.nil{}}, Fl.Val.ctor{y, u})), u => {Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{y, u} : Fl.Val}, [11n], Vc.off(Z.Off.ff{}, [11n]), (h3 => Equal.cong(List<&2, Word(8n)>, Fl.Val, z => Fl.Val.ctor{z, Fl.Val.nil{}}, k, y, K.same.eq(k, y, h3)), Unit{}), h2), h1), Unit{}), h)
    case Fl.Val.fun{+f, +vs}:
      Vc.only(vs, u => K1.Yes(Dr.Val.is_eq(Fl.Val.fun{f, u}, b)), u => {Fl.Val.fun{f, u} == b : Fl.Val}, [11n], Vc.off(Z.Off.ff{}, [11n]), (+h1 =>
        Vc.eq((v => w => Dr.Val.is_eq(v, w)), Fl.Val.fun{f, Fl.Val.nil{}}, 9n, b, Vc.off(Z.Off.ff{}, [9n]), +y => us => +h2 =>
          Vc.only(us, u => K1.Yes(Dr.Val.is_eq(Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Val.fun{y, u})), u => {Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{y, u} : Fl.Val}, [11n], Vc.off(Z.Off.ff{}, [11n]), (h3 => Equal.cong(Nt.Fn, Fl.Val, z => Fl.Val.fun{z, Fl.Val.nil{}}, f, y, fn.eq(f, y, h3)), Unit{}), h2), h1), Unit{}), h)
    case Fl.Val.exp{+f, +vs}:
      Vc.only(vs, u => K1.Yes(Dr.Val.is_eq(Fl.Val.exp{f, u}, b)), u => {Fl.Val.exp{f, u} == b : Fl.Val}, [11n], Vc.off(Z.Off.ff{}, [11n]), (+h1 =>
        Vc.eq((v => w => Dr.Val.is_eq(v, w)), Fl.Val.exp{f, Fl.Val.nil{}}, 10n, b, Vc.off(Z.Off.ff{}, [10n]), +y => us => +h2 =>
          Vc.only(us, u => K1.Yes(Dr.Val.is_eq(Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Val.exp{y, u})), u => {Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{y, u} : Fl.Val}, [11n], Vc.off(Z.Off.ff{}, [11n]), (h3 => Equal.cong(Nt.Fn, Fl.Val, z => Fl.Val.exp{z, Fl.Val.nil{}}, f, y, fn.eq(f, y, h3)), Unit{}), h2), h1), Unit{}), h)
    case Fl.Val.tup{_, _, _}:
      K1.ff({a == b : Fl.Val}, h)
    case Fl.Val.odd{_}:
      K1.ff({a == b : Fl.Val}, h)
    case Fl.Val.con{_, _}:
      K1.ff({a == b : Fl.Val}, h)

# Symbols
# -------

def sym.eq(a: Dr.Sym, b: Dr.Sym, +h: K1.Yes(Dr.Sym.is_eq(a, b))) -> {a == b : Dr.Sym}:
  match a b:
    case Dr.Sym.nam{+i} Dr.Sym.nam{+j}:
      %K1.eq.nat(i, j, h) : {a == Dr.Sym.nam{_} : Dr.Sym}
      {==}
    case Dr.Sym.imm{+v} Dr.Sym.imm{+w}:
      %val.eq(v, w, h) : {a == Dr.Sym.imm{_} : Dr.Sym}
      {==}
    case Dr.Sym.con{+x, +y} Dr.Sym.con{+z, +w}:
      %sym.eq(x, z, Bo.then.l(Dr.Sym.is_eq(x, z), u => Dr.Sym.is_eq(y, w), h)) : {a == Dr.Sym.con{_, w} : Dr.Sym}
      %sym.eq(y, w, Bo.then.r(Dr.Sym.is_eq(x, z), u => Dr.Sym.is_eq(y, w), h)) : {a == Dr.Sym.con{x, _} : Dr.Sym}
      {==}
    case Dr.Sym.nam{_} Dr.Sym.imm{_}:
      K1.ff({a == b : Dr.Sym}, h)
    case Dr.Sym.nam{_} Dr.Sym.con{_, _}:
      K1.ff({a == b : Dr.Sym}, h)
    case Dr.Sym.imm{_} Dr.Sym.nam{_}:
      K1.ff({a == b : Dr.Sym}, h)
    case Dr.Sym.imm{_} Dr.Sym.con{_, _}:
      K1.ff({a == b : Dr.Sym}, h)
    case Dr.Sym.con{_, _} Dr.Sym.nam{_}:
      K1.ff({a == b : Dr.Sym}, h)
    case Dr.Sym.con{_, _} Dr.Sym.imm{_}:
      K1.ff({a == b : Dr.Sym}, h)

# symbols that compare equal are equal
def syms.eq(as: List<&2, Dr.Sym>, bs: List<&2, Dr.Sym>, +h: K1.Yes(Dr.Syms.is_eq(as, bs))) -> {as == bs : List<&2, Dr.Sym>}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      %sym.eq(a, b, Bo.then.l(Dr.Sym.is_eq(a, b), u => Dr.Syms.is_eq(r, s), h)) : {as == Con{_, s} : List<&2, Dr.Sym>}
      %syms.eq(r, s, Bo.then.r(Dr.Sym.is_eq(a, b), u => Dr.Syms.is_eq(r, s), h)) : {as == Con{a, _} : List<&2, Dr.Sym>}
      {==}
    case Nil{} Con{_, _}:
      K1.ff({as == bs : List<&2, Dr.Sym>}, h)
    case Con{_, _} Nil{}:
      K1.ff({as == bs : List<&2, Dr.Sym>}, h)
