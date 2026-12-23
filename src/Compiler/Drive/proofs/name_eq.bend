# Drive: symbols that compare equal are equal
# ===========================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./rel.bend as R
import ./val_kit.bend as K
import ./val_num.bend as N

# Booleans
# --------

def all.l(a: Bool, -b: Unit -> Bool, h: R.True(Dr.Bool.all(a, b))) -> R.True(a):
  match a:
    case False{}:
      h
    case True{}:
      {==}

def all.r(a: Bool, -b: Unit -> Bool, h: R.True(Dr.Bool.all(a, b))) -> R.True(b(Unit{})):
  match a:
    case False{}:
      Empty.absurd(R.True(b(Unit{})), {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case True{}:
      h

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

def is_odd(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n:
      True{}
    case 2n+p:
      is_odd(p)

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

def odd.even(n: Nat) -> {is_odd(Nat.double(n)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      odd.even(np)

def odd.odd(n: Nat) -> {is_odd(1n+Nat.double(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      odd.odd(np)

def word.bit(+n: Nat, b: Bool, +t: Word(n)) -> {is_odd(Word.to_nat(1n+n, WCon{b, t})) == b : Bool}:
  match b:
    case False{}:
      odd.even(Word.to_nat(n, t))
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
          +m = Word.to_nat(1n+p, WCon{b, t})
          +k = Word.to_nat(1n+p, WCon{c, u})
          %Equal.trans(Bool, b, is_odd(k), c, Equal.trans(Bool, b, is_odd(m), is_odd(k), Equal.sym(Bool, is_odd(m), b, word.bit(p, b, t)), Equal.cong(Nat, Bool, x => is_odd(x), m, k, h)), word.bit(p, c, u)) :
            {WCon{b, t} == WCon{_, u} : Word(1n+p)}
          %word.inj(p, t, u, Equal.trans(Nat, Word.to_nat(p, t), half(k), Word.to_nat(p, u),
            Equal.trans(Nat, Word.to_nat(p, t), half(m), half(k), Equal.sym(Nat, half(m), Word.to_nat(p, t), word.rest(p, b, t)), Equal.cong(Nat, Nat, x => half(x), m, k, h)), word.rest(p, c, u))) :
            {WCon{b, t} == WCon{b, _} : Word(1n+p)}
          {==}

def u32.eq(a: U32, b: U32, h: R.True(U32.is_eq(a, b))) -> {a == b : U32}:
  match a:
    case U32{data}:
      match b:
        case U32{data1}:
          (%K.word.eq(32n, data, data1, h) : {U32{data} == U32{_} : U32}; {==})

# Functions
# ---------

def side.eq(s: Nt.Side, t: Nt.Side, h: R.True(Nt.Side.is_eq(s, t))) -> {s == t : Nt.Side}:
  match s:
    case Nt.Side.call{}:
      match t:
        case Nt.Side.call{}:
          {==}
        case Nt.Side.value{}:
          Empty.absurd({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Nt.Side.tree{}:
          Empty.absurd({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Nt.Side.value{}:
      match t:
        case Nt.Side.call{}:
          Empty.absurd({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Nt.Side.value{}:
          {==}
        case Nt.Side.tree{}:
          Empty.absurd({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case Nt.Side.tree{}:
      match t:
        case Nt.Side.call{}:
          Empty.absurd({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Nt.Side.value{}:
          Empty.absurd({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case Nt.Side.tree{}:
          {==}

def fn.eq(f: Nt.Fn, g: Nt.Fn, +h: R.True(Nt.Fn.is_eq(f, g))) -> {f == g : Nt.Fn}:
  match f g:
    case Nt.Fn.def{+s, +k, +i} Nt.Fn.def{+t, +j, +l}:
      +a = Nt.Side.is_eq(s, t)
      +b = Sd.Name.is_eq(k, j)
      +c = Nat.is_eq(i, l)
      %side.eq(s, t, K.and.l(a, b, K.and.l(Bool.and(a, b), c, h))) : {Nt.Fn.def{s, k, i} == Nt.Fn.def{_, j, l} : Nt.Fn}
      %K.name.eq(k, j, K.and.r(a, b, K.and.l(Bool.and(a, b), c, h))) : {Nt.Fn.def{s, k, i} == Nt.Fn.def{s, _, l} : Nt.Fn}
      %N.eq.nat(i, l, K.and.r(Bool.and(a, b), c, h)) : {Nt.Fn.def{s, k, i} == Nt.Fn.def{s, k, _} : Nt.Fn}
      {==}
    case Nt.Fn.rt{+i} Nt.Fn.rt{+j}:
      %N.eq.nat(i, j, h) : {Nt.Fn.rt{i} == Nt.Fn.rt{_} : Nt.Fn}
      {==}
    case Nt.Fn.def{+s, +k, +i} Nt.Fn.rt{+j}:
      K.ff({Nt.Fn.def{s, k, i} == Nt.Fn.rt{j} : Nt.Fn}, h)
    case Nt.Fn.rt{+i} Nt.Fn.def{+t, +j, +l}:
      K.ff({Nt.Fn.rt{i} == Nt.Fn.def{t, j, l} : Nt.Fn}, h)

# Constants
# ---------

def lab.eq(+k: List<&2, Word(8n)>, b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.lab{k}, b))) -> {Fl.Val.lab{k} == b : Fl.Val}:
  match b:
    case Fl.Val.lab{+l}:
      %K.same.eq(k, l, h) : {Fl.Val.lab{k} == Fl.Val.lab{_} : Fl.Val}
      {==}
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.lab{k} == Fl.Val.rfl{} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.lab{k} == Fl.Val.opq{} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.lab{k} == Fl.Val.tup{r0, r1, r2} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.lab{k} == Fl.Val.ctor{r0, r1} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.lab{k} == Fl.Val.nat{r0} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.lab{k} == Fl.Val.u32{r0} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.lab{k} == Fl.Val.word{r0, r1} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.lab{k} == Fl.Val.odd{r0} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.lab{k} == Fl.Val.fun{r0, r1} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.lab{k} == Fl.Val.exp{r0, r1} : Fl.Val}, h)
    case Fl.Val.nil{}:
      K.ff({Fl.Val.lab{k} == Fl.Val.nil{} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.lab{k} == Fl.Val.con{r0, r1} : Fl.Val}, h)

def rfl.eq(b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.rfl{}, b))) -> {Fl.Val.rfl{} == b : Fl.Val}:
  match b:
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.rfl{} == Fl.Val.lab{r0} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.rfl{} == Fl.Val.opq{} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.rfl{} == Fl.Val.tup{r0, r1, r2} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.rfl{} == Fl.Val.ctor{r0, r1} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.rfl{} == Fl.Val.nat{r0} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.rfl{} == Fl.Val.u32{r0} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.rfl{} == Fl.Val.word{r0, r1} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.rfl{} == Fl.Val.odd{r0} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.rfl{} == Fl.Val.fun{r0, r1} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.rfl{} == Fl.Val.exp{r0, r1} : Fl.Val}, h)
    case Fl.Val.nil{}:
      K.ff({Fl.Val.rfl{} == Fl.Val.nil{} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.rfl{} == Fl.Val.con{r0, r1} : Fl.Val}, h)

def opq.eq(b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.opq{}, b))) -> {Fl.Val.opq{} == b : Fl.Val}:
  match b:
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.opq{} == Fl.Val.lab{r0} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.opq{} == Fl.Val.rfl{} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.opq{} == Fl.Val.tup{r0, r1, r2} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.opq{} == Fl.Val.ctor{r0, r1} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.opq{} == Fl.Val.nat{r0} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.opq{} == Fl.Val.u32{r0} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.opq{} == Fl.Val.word{r0, r1} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.opq{} == Fl.Val.odd{r0} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.opq{} == Fl.Val.fun{r0, r1} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.opq{} == Fl.Val.exp{r0, r1} : Fl.Val}, h)
    case Fl.Val.nil{}:
      K.ff({Fl.Val.opq{} == Fl.Val.nil{} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.opq{} == Fl.Val.con{r0, r1} : Fl.Val}, h)

def nil.eq(b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.nil{}, b))) -> {Fl.Val.nil{} == b : Fl.Val}:
  match b:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.nil{} == Fl.Val.lab{r0} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.nil{} == Fl.Val.rfl{} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.nil{} == Fl.Val.opq{} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.nil{} == Fl.Val.tup{r0, r1, r2} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.nil{} == Fl.Val.ctor{r0, r1} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.nil{} == Fl.Val.nat{r0} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.nil{} == Fl.Val.u32{r0} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.nil{} == Fl.Val.word{r0, r1} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.nil{} == Fl.Val.odd{r0} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.nil{} == Fl.Val.fun{r0, r1} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.nil{} == Fl.Val.exp{r0, r1} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.nil{} == Fl.Val.con{r0, r1} : Fl.Val}, h)

def nat.eq(+m: Nat, b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.nat{m}, b))) -> {Fl.Val.nat{m} == b : Fl.Val}:
  match b:
    case Fl.Val.nat{+n}:
      %N.eq.nat(m, n, h) : {Fl.Val.nat{m} == Fl.Val.nat{_} : Fl.Val}
      {==}
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.nat{m} == Fl.Val.lab{r0} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.nat{m} == Fl.Val.rfl{} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.nat{m} == Fl.Val.opq{} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.nat{m} == Fl.Val.tup{r0, r1, r2} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.nat{m} == Fl.Val.ctor{r0, r1} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.nat{m} == Fl.Val.u32{r0} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.nat{m} == Fl.Val.word{r0, r1} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.nat{m} == Fl.Val.odd{r0} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.nat{m} == Fl.Val.fun{r0, r1} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.nat{m} == Fl.Val.exp{r0, r1} : Fl.Val}, h)
    case Fl.Val.nil{}:
      K.ff({Fl.Val.nat{m} == Fl.Val.nil{} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.nat{m} == Fl.Val.con{r0, r1} : Fl.Val}, h)

def u32v.eq(+x: U32, b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.u32{x}, b))) -> {Fl.Val.u32{x} == b : Fl.Val}:
  match b:
    case Fl.Val.u32{+y}:
      %u32.eq(x, y, h) : {Fl.Val.u32{x} == Fl.Val.u32{_} : Fl.Val}
      {==}
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.u32{x} == Fl.Val.lab{r0} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.u32{x} == Fl.Val.rfl{} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.u32{x} == Fl.Val.opq{} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.u32{x} == Fl.Val.tup{r0, r1, r2} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.u32{x} == Fl.Val.ctor{r0, r1} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.u32{x} == Fl.Val.nat{r0} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.u32{x} == Fl.Val.word{r0, r1} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.u32{x} == Fl.Val.odd{r0} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.u32{x} == Fl.Val.fun{r0, r1} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.u32{x} == Fl.Val.exp{r0, r1} : Fl.Val}, h)
    case Fl.Val.nil{}:
      K.ff({Fl.Val.u32{x} == Fl.Val.nil{} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.u32{x} == Fl.Val.con{r0, r1} : Fl.Val}, h)

# the Words v of m bits and w of n
def word.same(+m: Nat, -n: Nat, e: {m == n : Nat}) -> @+v: Word(m) -> @+w: Word(n) -> @h: R.True(Nat.is_eq(Word.to_nat(m, v), Word.to_nat(n, w))) -> {Fl.Val.word{m, v} == Fl.Val.word{n, w} : Fl.Val}:
  %e : @+v: Word(m) -> @+w: Word(_) -> @h: R.True(Nat.is_eq(Word.to_nat(m, v), Word.to_nat(_, w))) -> {Fl.Val.word{m, v} == Fl.Val.word{_, w} : Fl.Val}
  +v => +w => h => Equal.cong(Word(m), Fl.Val, u => Fl.Val.word{m, u}, v, w, word.inj(m, v, w, N.eq.nat(Word.to_nat(m, v), Word.to_nat(m, w), h)))

def word.eq(+m: Nat, +v: Word(m), b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.word{m, v}, b))) -> {Fl.Val.word{m, v} == b : Fl.Val}:
  match b:
    case Fl.Val.word{+n, +w}:
      +a = Nat.is_eq(m, n)
      word.same(m, n, N.eq.nat(m, n, all.l(a, u => Nat.is_eq(Word.to_nat(m, v), Word.to_nat(n, w)), h)))(v, w, all.r(a, u => Nat.is_eq(Word.to_nat(m, v), Word.to_nat(n, w)), h))
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.word{m, v} == Fl.Val.lab{r0} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.word{m, v} == Fl.Val.rfl{} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.word{m, v} == Fl.Val.opq{} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.word{m, v} == Fl.Val.tup{r0, r1, r2} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.word{m, v} == Fl.Val.ctor{r0, r1} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.word{m, v} == Fl.Val.nat{r0} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.word{m, v} == Fl.Val.u32{r0} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.word{m, v} == Fl.Val.odd{r0} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.word{m, v} == Fl.Val.fun{r0, r1} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.word{m, v} == Fl.Val.exp{r0, r1} : Fl.Val}, h)
    case Fl.Val.nil{}:
      K.ff({Fl.Val.word{m, v} == Fl.Val.nil{} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.word{m, v} == Fl.Val.con{r0, r1} : Fl.Val}, h)

def ctor.nil(+k: List<&2, Word(8n)>, +l: List<&2, Word(8n)>, us: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.ctor{k, Fl.Val.nil{}}, Fl.Val.ctor{l, us}))) -> {Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, us} : Fl.Val}:
  match us:
    case Fl.Val.nil{}:
      %K.same.eq(k, l, h) : {Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{_, Fl.Val.nil{}} : Fl.Val}
      {==}
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, Fl.Val.lab{r0}} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, Fl.Val.rfl{}} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, Fl.Val.opq{}} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, Fl.Val.tup{r0, r1, r2}} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, Fl.Val.ctor{r0, r1}} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, Fl.Val.nat{r0}} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, Fl.Val.u32{r0}} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, Fl.Val.word{r0, r1}} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, Fl.Val.odd{r0}} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, Fl.Val.fun{r0, r1}} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, Fl.Val.exp{r0, r1}} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.ctor{l, Fl.Val.con{r0, r1}} : Fl.Val}, h)

def ctor.eq.nil(+k: List<&2, Word(8n)>, b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.ctor{k, Fl.Val.nil{}}, b))) -> {Fl.Val.ctor{k, Fl.Val.nil{}} == b : Fl.Val}:
  match b:
    case Fl.Val.ctor{+l, +us}:
      ctor.nil(k, l, us, h)
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.lab{r0} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.rfl{} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.opq{} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.tup{r0, r1, r2} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.nat{r0} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.u32{r0} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.word{r0, r1} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.odd{r0} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.fun{r0, r1} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.exp{r0, r1} : Fl.Val}, h)
    case Fl.Val.nil{}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.nil{} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nil{}} == Fl.Val.con{r0, r1} : Fl.Val}, h)

def ctor.eq(+k: List<&2, Word(8n)>, vs: Fl.Val, +b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.ctor{k, vs}, b))) -> {Fl.Val.ctor{k, vs} == b : Fl.Val}:
  match vs:
    case Fl.Val.nil{}:
      ctor.eq.nil(k, b, h)
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.ctor{k, Fl.Val.lab{r0}} == b : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.ctor{k, Fl.Val.rfl{}} == b : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.ctor{k, Fl.Val.opq{}} == b : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.ctor{k, Fl.Val.tup{r0, r1, r2}} == b : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.ctor{r0, r1}} == b : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.ctor{k, Fl.Val.nat{r0}} == b : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.ctor{k, Fl.Val.u32{r0}} == b : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.word{r0, r1}} == b : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.ctor{k, Fl.Val.odd{r0}} == b : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.fun{r0, r1}} == b : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.exp{r0, r1}} == b : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.ctor{k, Fl.Val.con{r0, r1}} == b : Fl.Val}, h)

def fun.nil(+f: Nt.Fn, +g: Nt.Fn, us: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.fun{f, Fl.Val.nil{}}, Fl.Val.fun{g, us}))) -> {Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, us} : Fl.Val}:
  match us:
    case Fl.Val.nil{}:
      %fn.eq(f, g, h) : {Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{_, Fl.Val.nil{}} : Fl.Val}
      {==}
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, Fl.Val.lab{r0}} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, Fl.Val.rfl{}} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, Fl.Val.opq{}} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, Fl.Val.tup{r0, r1, r2}} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, Fl.Val.ctor{r0, r1}} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, Fl.Val.nat{r0}} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, Fl.Val.u32{r0}} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, Fl.Val.word{r0, r1}} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, Fl.Val.odd{r0}} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, Fl.Val.fun{r0, r1}} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, Fl.Val.exp{r0, r1}} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.fun{g, Fl.Val.con{r0, r1}} : Fl.Val}, h)

def fun.eq.nil(+f: Nt.Fn, b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.fun{f, Fl.Val.nil{}}, b))) -> {Fl.Val.fun{f, Fl.Val.nil{}} == b : Fl.Val}:
  match b:
    case Fl.Val.fun{+g, +us}:
      fun.nil(f, g, us, h)
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.lab{r0} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.rfl{} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.opq{} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.tup{r0, r1, r2} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.ctor{r0, r1} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.nat{r0} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.u32{r0} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.word{r0, r1} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.odd{r0} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.exp{r0, r1} : Fl.Val}, h)
    case Fl.Val.nil{}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.nil{} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.nil{}} == Fl.Val.con{r0, r1} : Fl.Val}, h)

def fun.eq(+f: Nt.Fn, vs: Fl.Val, +b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.fun{f, vs}, b))) -> {Fl.Val.fun{f, vs} == b : Fl.Val}:
  match vs:
    case Fl.Val.nil{}:
      fun.eq.nil(f, b, h)
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.fun{f, Fl.Val.lab{r0}} == b : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.fun{f, Fl.Val.rfl{}} == b : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.fun{f, Fl.Val.opq{}} == b : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.fun{f, Fl.Val.tup{r0, r1, r2}} == b : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.ctor{r0, r1}} == b : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.fun{f, Fl.Val.nat{r0}} == b : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.fun{f, Fl.Val.u32{r0}} == b : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.word{r0, r1}} == b : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.fun{f, Fl.Val.odd{r0}} == b : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.fun{r0, r1}} == b : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.exp{r0, r1}} == b : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.fun{f, Fl.Val.con{r0, r1}} == b : Fl.Val}, h)

def exp.nil(+f: Nt.Fn, +g: Nt.Fn, us: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.exp{f, Fl.Val.nil{}}, Fl.Val.exp{g, us}))) -> {Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, us} : Fl.Val}:
  match us:
    case Fl.Val.nil{}:
      %fn.eq(f, g, h) : {Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{_, Fl.Val.nil{}} : Fl.Val}
      {==}
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, Fl.Val.lab{r0}} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, Fl.Val.rfl{}} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, Fl.Val.opq{}} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, Fl.Val.tup{r0, r1, r2}} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, Fl.Val.ctor{r0, r1}} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, Fl.Val.nat{r0}} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, Fl.Val.u32{r0}} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, Fl.Val.word{r0, r1}} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, Fl.Val.odd{r0}} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, Fl.Val.fun{r0, r1}} : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, Fl.Val.exp{r0, r1}} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.exp{g, Fl.Val.con{r0, r1}} : Fl.Val}, h)

def exp.eq.nil(+f: Nt.Fn, b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.exp{f, Fl.Val.nil{}}, b))) -> {Fl.Val.exp{f, Fl.Val.nil{}} == b : Fl.Val}:
  match b:
    case Fl.Val.exp{+g, +us}:
      exp.nil(f, g, us, h)
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.lab{r0} : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.rfl{} : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.opq{} : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.tup{r0, r1, r2} : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.ctor{r0, r1} : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.nat{r0} : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.u32{r0} : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.word{r0, r1} : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.odd{r0} : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.fun{r0, r1} : Fl.Val}, h)
    case Fl.Val.nil{}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.nil{} : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.nil{}} == Fl.Val.con{r0, r1} : Fl.Val}, h)

def exp.eq(+f: Nt.Fn, vs: Fl.Val, +b: Fl.Val, +h: R.True(Dr.Val.is_eq(Fl.Val.exp{f, vs}, b))) -> {Fl.Val.exp{f, vs} == b : Fl.Val}:
  match vs:
    case Fl.Val.nil{}:
      exp.eq.nil(f, b, h)
    case Fl.Val.lab{+r0}:
      K.ff({Fl.Val.exp{f, Fl.Val.lab{r0}} == b : Fl.Val}, h)
    case Fl.Val.rfl{}:
      K.ff({Fl.Val.exp{f, Fl.Val.rfl{}} == b : Fl.Val}, h)
    case Fl.Val.opq{}:
      K.ff({Fl.Val.exp{f, Fl.Val.opq{}} == b : Fl.Val}, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff({Fl.Val.exp{f, Fl.Val.tup{r0, r1, r2}} == b : Fl.Val}, h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.ctor{r0, r1}} == b : Fl.Val}, h)
    case Fl.Val.nat{+r0}:
      K.ff({Fl.Val.exp{f, Fl.Val.nat{r0}} == b : Fl.Val}, h)
    case Fl.Val.u32{+r0}:
      K.ff({Fl.Val.exp{f, Fl.Val.u32{r0}} == b : Fl.Val}, h)
    case Fl.Val.word{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.word{r0, r1}} == b : Fl.Val}, h)
    case Fl.Val.odd{+r0}:
      K.ff({Fl.Val.exp{f, Fl.Val.odd{r0}} == b : Fl.Val}, h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.fun{r0, r1}} == b : Fl.Val}, h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.exp{r0, r1}} == b : Fl.Val}, h)
    case Fl.Val.con{+r0, +r1}:
      K.ff({Fl.Val.exp{f, Fl.Val.con{r0, r1}} == b : Fl.Val}, h)

# constants that compare equal are equal
def val.eq(a: Fl.Val, +b: Fl.Val, +h: R.True(Dr.Val.is_eq(a, b))) -> {a == b : Fl.Val}:
  match a:
    case Fl.Val.lab{+k}:
      lab.eq(k, b, h)
    case Fl.Val.rfl{}:
      rfl.eq(b, h)
    case Fl.Val.opq{}:
      opq.eq(b, h)
    case Fl.Val.nil{}:
      nil.eq(b, h)
    case Fl.Val.nat{+m}:
      nat.eq(m, b, h)
    case Fl.Val.u32{+x}:
      u32v.eq(x, b, h)
    case Fl.Val.word{+m, +v}:
      word.eq(m, v, b, h)
    case Fl.Val.ctor{+k, +vs}:
      ctor.eq(k, vs, b, h)
    case Fl.Val.fun{+f, +vs}:
      fun.eq(f, vs, b, h)
    case Fl.Val.exp{+f, +vs}:
      exp.eq(f, vs, b, h)
    case Fl.Val.tup{+q, +x, +y}:
      K.ff({Fl.Val.tup{q, x, y} == b : Fl.Val}, h)
    case Fl.Val.odd{+k}:
      K.ff({Fl.Val.odd{k} == b : Fl.Val}, h)
    case Fl.Val.con{+x, +y}:
      K.ff({Fl.Val.con{x, y} == b : Fl.Val}, h)

# Symbols
# -------

def sym.eq(a: Dr.Sym, b: Dr.Sym, +h: R.True(Dr.Sym.is_eq(a, b))) -> {a == b : Dr.Sym}:
  match a b:
    case Dr.Sym.nam{+i} Dr.Sym.nam{+j}:
      %N.eq.nat(i, j, h) : {Dr.Sym.nam{i} == Dr.Sym.nam{_} : Dr.Sym}
      {==}
    case Dr.Sym.imm{+v} Dr.Sym.imm{+w}:
      %val.eq(v, w, h) : {Dr.Sym.imm{v} == Dr.Sym.imm{_} : Dr.Sym}
      {==}
    case Dr.Sym.con{+x, +y} Dr.Sym.con{+z, +w}:
      %sym.eq(x, z, all.l(Dr.Sym.is_eq(x, z), u => Dr.Sym.is_eq(y, w), h)) : {Dr.Sym.con{x, y} == Dr.Sym.con{_, w} : Dr.Sym}
      %sym.eq(y, w, all.r(Dr.Sym.is_eq(x, z), u => Dr.Sym.is_eq(y, w), h)) : {Dr.Sym.con{x, y} == Dr.Sym.con{x, _} : Dr.Sym}
      {==}
    case Dr.Sym.nam{+i} Dr.Sym.imm{+w}:
      K.ff({Dr.Sym.nam{i} == Dr.Sym.imm{w} : Dr.Sym}, h)
    case Dr.Sym.nam{+i} Dr.Sym.con{+z, +w}:
      K.ff({Dr.Sym.nam{i} == Dr.Sym.con{z, w} : Dr.Sym}, h)
    case Dr.Sym.imm{+v} Dr.Sym.nam{+j}:
      K.ff({Dr.Sym.imm{v} == Dr.Sym.nam{j} : Dr.Sym}, h)
    case Dr.Sym.imm{+v} Dr.Sym.con{+z, +w}:
      K.ff({Dr.Sym.imm{v} == Dr.Sym.con{z, w} : Dr.Sym}, h)
    case Dr.Sym.con{+x, +y} Dr.Sym.nam{+j}:
      K.ff({Dr.Sym.con{x, y} == Dr.Sym.nam{j} : Dr.Sym}, h)
    case Dr.Sym.con{+x, +y} Dr.Sym.imm{+w}:
      K.ff({Dr.Sym.con{x, y} == Dr.Sym.imm{w} : Dr.Sym}, h)

# symbols that compare equal are equal
def syms.eq(as: List<&2, Dr.Sym>, bs: List<&2, Dr.Sym>, +h: R.True(Dr.Syms.is_eq(as, bs))) -> {as == bs : List<&2, Dr.Sym>}:
  match as bs:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +r} Con{+b, +s}:
      %sym.eq(a, b, all.l(Dr.Sym.is_eq(a, b), u => Dr.Syms.is_eq(r, s), h)) : {Con{a, r} == Con{_, s} : List<&2, Dr.Sym>}
      %syms.eq(r, s, all.r(Dr.Sym.is_eq(a, b), u => Dr.Syms.is_eq(r, s), h)) : {Con{a, r} == Con{a, _} : List<&2, Dr.Sym>}
      {==}
    case Nil{} Con{+b, +s}:
      K.ff({Nil{} == Con{b, s} : List<&2, Dr.Sym>}, h)
    case Con{+a, +r} Nil{}:
      K.ff({Con{a, r} == Nil{} : List<&2, Dr.Sym>}, h)
