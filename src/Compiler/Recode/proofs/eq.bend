# recode: when a test says that two things are the same, they are
# =============================================================

import Base
import ../../../Shared/f32.bend as F32
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Rc
import ../../../Shared/proofs/u32.bend as U321
import ../../Native/proofs/same.bend as Sam

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# Values
# ------

# the value with these parts
def Token.val(t: Rc.Token) -> Fl.Val:
  match t:
    case Rc.Token{0n, k, _, _, _}:
      Fl.Val.lab{k}
    case Rc.Token{1n, _, _, _, _}:
      Fl.Val.rfl{}
    case Rc.Token{2n, _, _, _, _}:
      Fl.Val.opq{}
    case Rc.Token{3n, _, _, _, _}:
      Fl.Val.nil{}
    case Rc.Token{4n, k, _, _, _}:
      Fl.Val.ctor{k, Fl.Val.nil{}}
    case Rc.Token{5n, k, _, _, _}:
      Fl.Val.odd{k}
    case Rc.Token{6n, _, n, _, _}:
      Fl.Val.nat{n}
    case Rc.Token{7n, _, _, x, _}:
      Fl.Val.u32{x}
    case Rc.Token{8n, _, _, _, f}:
      Fl.Val.fun{f, Fl.Val.nil{}}
    case Rc.Token{_, _, _, _, f}:
      Fl.Val.exp{f, Fl.Val.nil{}}

def Got(m: Maybe<&2, Rc.Token>, +v: Fl.Val) -> Data:
  match m:
    case Some{t}:
      {Token.val(t) == v : Fl.Val}
    case None{}:
      Unit

def back(v: Fl.Val) -> Got(Rc.Val.token(v), v):
  match v:
    case Fl.Val.lab{+a0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+a0, +a1, +a2}:
      Unit{}
    case Fl.Val.ctor{+a, Fl.Val.lab{+b0}}:
      Unit{}
    case Fl.Val.ctor{+a, Fl.Val.rfl{}}:
      Unit{}
    case Fl.Val.ctor{+a, Fl.Val.opq{}}:
      Unit{}
    case Fl.Val.ctor{+a, Fl.Val.tup{+b0, +b1, +b2}}:
      Unit{}
    case Fl.Val.ctor{+a, Fl.Val.ctor{+b0, +b1}}:
      Unit{}
    case Fl.Val.ctor{+a, Fl.Val.nat{+b0}}:
      Unit{}
    case Fl.Val.ctor{+a, Fl.Val.u32{+b0}}:
      Unit{}
    case Fl.Val.ctor{+a, Fl.Val.word{+b0, +b1}}:
      Unit{}
    case Fl.Val.ctor{+a, Fl.Val.odd{+b0}}:
      Unit{}
    case Fl.Val.ctor{+a, Fl.Val.fun{+b0, +b1}}:
      Unit{}
    case Fl.Val.ctor{+a, Fl.Val.exp{+b0, +b1}}:
      Unit{}
    case Fl.Val.ctor{+a, Fl.Val.nil{}}:
      {==}
    case Fl.Val.ctor{+a, Fl.Val.con{+b0, +b1}}:
      Unit{}
    case Fl.Val.nat{+a0}:
      {==}
    case Fl.Val.u32{+a0}:
      {==}
    case Fl.Val.word{+a0, +a1}:
      Unit{}
    case Fl.Val.odd{+a0}:
      {==}
    case Fl.Val.fun{+a, Fl.Val.lab{+b0}}:
      Unit{}
    case Fl.Val.fun{+a, Fl.Val.rfl{}}:
      Unit{}
    case Fl.Val.fun{+a, Fl.Val.opq{}}:
      Unit{}
    case Fl.Val.fun{+a, Fl.Val.tup{+b0, +b1, +b2}}:
      Unit{}
    case Fl.Val.fun{+a, Fl.Val.ctor{+b0, +b1}}:
      Unit{}
    case Fl.Val.fun{+a, Fl.Val.nat{+b0}}:
      Unit{}
    case Fl.Val.fun{+a, Fl.Val.u32{+b0}}:
      Unit{}
    case Fl.Val.fun{+a, Fl.Val.word{+b0, +b1}}:
      Unit{}
    case Fl.Val.fun{+a, Fl.Val.odd{+b0}}:
      Unit{}
    case Fl.Val.fun{+a, Fl.Val.fun{+b0, +b1}}:
      Unit{}
    case Fl.Val.fun{+a, Fl.Val.exp{+b0, +b1}}:
      Unit{}
    case Fl.Val.fun{+a, Fl.Val.nil{}}:
      {==}
    case Fl.Val.fun{+a, Fl.Val.con{+b0, +b1}}:
      Unit{}
    case Fl.Val.exp{+a, Fl.Val.lab{+b0}}:
      Unit{}
    case Fl.Val.exp{+a, Fl.Val.rfl{}}:
      Unit{}
    case Fl.Val.exp{+a, Fl.Val.opq{}}:
      Unit{}
    case Fl.Val.exp{+a, Fl.Val.tup{+b0, +b1, +b2}}:
      Unit{}
    case Fl.Val.exp{+a, Fl.Val.ctor{+b0, +b1}}:
      Unit{}
    case Fl.Val.exp{+a, Fl.Val.nat{+b0}}:
      Unit{}
    case Fl.Val.exp{+a, Fl.Val.u32{+b0}}:
      Unit{}
    case Fl.Val.exp{+a, Fl.Val.word{+b0, +b1}}:
      Unit{}
    case Fl.Val.exp{+a, Fl.Val.odd{+b0}}:
      Unit{}
    case Fl.Val.exp{+a, Fl.Val.fun{+b0, +b1}}:
      Unit{}
    case Fl.Val.exp{+a, Fl.Val.exp{+b0, +b1}}:
      Unit{}
    case Fl.Val.exp{+a, Fl.Val.nil{}}:
      {==}
    case Fl.Val.exp{+a, Fl.Val.con{+b0, +b1}}:
      Unit{}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{+a0, +a1}:
      Unit{}

def token.eq(a: Rc.Token, b: Rc.Token, h: T(Rc.Token.same(Some{a}, Some{b}))) -> {a == b : Rc.Token}:
  match a b:
    case Rc.Token{+t, +k, +n, +x, +f} Rc.Token{+u, +j, +m, +y, +g}:
      +h1 = {h : T(Nat.is_eq(t, u) && (Nm.Name.same(k, j) && (Nat.is_eq(n, m) && (U32.is_eq(x, y) && Nt.Fn.is_eq(f, g)))))}
      +r1 = {K.and.r(Nat.is_eq(t, u), Nm.Name.same(k, j) && (Nat.is_eq(n, m) && (U32.is_eq(x, y) && Nt.Fn.is_eq(f, g))), h1) : T(Nm.Name.same(k, j) && (Nat.is_eq(n, m) && (U32.is_eq(x, y) && Nt.Fn.is_eq(f, g))))}
      +r2 = {K.and.r(Nm.Name.same(k, j), Nat.is_eq(n, m) && (U32.is_eq(x, y) && Nt.Fn.is_eq(f, g)), r1) : T(Nat.is_eq(n, m) && (U32.is_eq(x, y) && Nt.Fn.is_eq(f, g)))}
      +r3 = {K.and.r(Nat.is_eq(n, m), U32.is_eq(x, y) && Nt.Fn.is_eq(f, g), r2) : T(U32.is_eq(x, y) && Nt.Fn.is_eq(f, g))}
      %K.eq.nat(t, u, K.and.l(Nat.is_eq(t, u), Nm.Name.same(k, j) && (Nat.is_eq(n, m) && (U32.is_eq(x, y) && Nt.Fn.is_eq(f, g))), h1)) : {Rc.Token{t, k, n, x, f} == Rc.Token{_, j, m, y, g} : Rc.Token}
      %Np.same.eq(k, j, K.and.l(Nm.Name.same(k, j), Nat.is_eq(n, m) && (U32.is_eq(x, y) && Nt.Fn.is_eq(f, g)), r1)) : {Rc.Token{t, k, n, x, f} == Rc.Token{t, _, m, y, g} : Rc.Token}
      %K.eq.nat(n, m, K.and.l(Nat.is_eq(n, m), U32.is_eq(x, y) && Nt.Fn.is_eq(f, g), r2)) : {Rc.Token{t, k, n, x, f} == Rc.Token{t, k, _, y, g} : Rc.Token}
      %U321.u32.eq(x, y, K.and.l(U32.is_eq(x, y), Nt.Fn.is_eq(f, g), r3)) : {Rc.Token{t, k, n, x, f} == Rc.Token{t, k, n, _, g} : Rc.Token}
      %Sam.fn.eq(f, g, K.and.r(U32.is_eq(x, y), Nt.Fn.is_eq(f, g), r3)) : {Rc.Token{t, k, n, x, f} == Rc.Token{t, k, n, x, _} : Rc.Token}
      {==}

def val.go(a: Maybe<&2, Rc.Token>, b: Maybe<&2, Rc.Token>, +v: Fl.Val, +w: Fl.Val, p: Got(a, v), q: Got(b, w), h: T(Rc.Token.same(a, b))) -> {v == w : Fl.Val}:
  match a b:
    case Some{+t} Some{+u}:
      %p : {_ == w : Fl.Val}
      %q : {Token.val(t) == _ : Fl.Val}
      Equal.cong(Rc.Token, Fl.Val, z => Token.val(z), t, u, token.eq(t, u, h))
    case None{} _:
      K.ff({v == w : Fl.Val}, h)
    case Some{Rc.Token{_, _, _, _, _}} None{}:
      K.ff({v == w : Fl.Val}, h)

def val.eq(+v: Fl.Val, +w: Fl.Val, h: T(Rc.Val.same(v, w))) -> {v == w : Fl.Val}:
  val.go(Rc.Val.token(v), Rc.Val.token(w), v, w, back(v), back(w), h)

# Operations
# ----------

def Count.of(n: Nat) -> Nt.Count:
  match n:
    case 0n:
      Nt.Count.ones{}
    case 1n:
      Nt.Count.zeros{}
    case _:
      Nt.Count.log{}

def count.of(c: Nt.Count) -> {Count.of(Rc.Count.tag(c)) == c : Nt.Count}:
  match c:
    case Nt.Count.ones{}:
      {==}
    case Nt.Count.zeros{}:
      {==}
    case Nt.Count.log{}:
      {==}

def Flo.of(n: Nat) -> F32.Flo:
  match n:
    case 0n:
      F32.Flo.add{}
    case 1n:
      F32.Flo.sub{}
    case 2n:
      F32.Flo.mul{}
    case 3n:
      F32.Flo.div{}
    case 4n:
      F32.Flo.sqrt{}
    case 5n:
      F32.Flo.floor{}
    case 6n:
      F32.Flo.ceil{}
    case 7n:
      F32.Flo.trunc{}
    case _:
      F32.Flo.convert{}

def flo.of(o: F32.Flo) -> {Flo.of(Rc.Flo.tag(o)) == o : F32.Flo}:
  match o:
    case F32.Flo.add{}:
      {==}
    case F32.Flo.sub{}:
      {==}
    case F32.Flo.mul{}:
      {==}
    case F32.Flo.div{}:
      {==}
    case F32.Flo.sqrt{}:
      {==}
    case F32.Flo.floor{}:
      {==}
    case F32.Flo.ceil{}:
      {==}
    case F32.Flo.trunc{}:
      {==}
    case F32.Flo.convert{}:
      {==}

def Prim.of(t: Nat, n: Nat) -> Nt.Prim:
  match t:
    case 0n:
      Nt.Prim.nat_add{}
    case 1n:
      Nt.Prim.nat_sub{}
    case 2n:
      Nt.Prim.nat_mul{}
    case 3n:
      Nt.Prim.nat_double{}
    case 4n:
      Nt.Prim.nat_pred{}
    case 5n:
      Nt.Prim.nat_div{}
    case 6n:
      Nt.Prim.nat_mod{}
    case 7n:
      Nt.Prim.u32_add{}
    case 8n:
      Nt.Prim.u32_sub{}
    case 9n:
      Nt.Prim.u32_mul{}
    case 10n:
      Nt.Prim.u32_div{}
    case 11n:
      Nt.Prim.u32_mod{}
    case 12n:
      Nt.Prim.u32_and{}
    case 13n:
      Nt.Prim.u32_or{}
    case 14n:
      Nt.Prim.u32_xor{}
    case 15n:
      Nt.Prim.u32_not{}
    case 16n:
      Nt.Prim.u32_inc{}
    case 17n:
      Nt.Prim.u32_shl{}
    case 18n:
      Nt.Prim.u32_shr{}
    case 19n:
      Nt.Prim.u32_shln{}
    case 20n:
      Nt.Prim.u32_shrn{}
    case 21n:
      Nt.Prim.u32_to_nat{}
    case 22n:
      Nt.Prim.u32_count{Count.of(n)}
    case 23n:
      Nt.Prim.u32_from_nat{}
    case 24n:
      Nt.Prim.u32_fit{n}
    case 25n:
      Nt.Prim.word_u32{n}
    case 26n:
      Nt.Prim.word_nat{n}
    case 27n:
      Nt.Prim.u32_word{}
    case 28n:
      Nt.Prim.word_tail{n}
    case _:
      Nt.Prim.f32{Flo.of(n)}

def prim.of(p: Nt.Prim) -> {Prim.of(Rc.Prim.tag(p), Rc.Prim.arg(p)) == p : Nt.Prim}:
  match p:
    case Nt.Prim.nat_add{}:
      {==}
    case Nt.Prim.nat_sub{}:
      {==}
    case Nt.Prim.nat_mul{}:
      {==}
    case Nt.Prim.nat_double{}:
      {==}
    case Nt.Prim.nat_pred{}:
      {==}
    case Nt.Prim.nat_div{}:
      {==}
    case Nt.Prim.nat_mod{}:
      {==}
    case Nt.Prim.u32_add{}:
      {==}
    case Nt.Prim.u32_sub{}:
      {==}
    case Nt.Prim.u32_mul{}:
      {==}
    case Nt.Prim.u32_div{}:
      {==}
    case Nt.Prim.u32_mod{}:
      {==}
    case Nt.Prim.u32_and{}:
      {==}
    case Nt.Prim.u32_or{}:
      {==}
    case Nt.Prim.u32_xor{}:
      {==}
    case Nt.Prim.u32_not{}:
      {==}
    case Nt.Prim.u32_inc{}:
      {==}
    case Nt.Prim.u32_shl{}:
      {==}
    case Nt.Prim.u32_shr{}:
      {==}
    case Nt.Prim.u32_shln{}:
      {==}
    case Nt.Prim.u32_shrn{}:
      {==}
    case Nt.Prim.u32_to_nat{}:
      {==}
    case Nt.Prim.u32_count{+n}:
      Equal.cong(Nt.Count, Nt.Prim, z => Nt.Prim.u32_count{z}, Count.of(Rc.Count.tag(n)), n, count.of(n))
    case Nt.Prim.u32_from_nat{}:
      {==}
    case Nt.Prim.u32_fit{+n}:
      {==}
    case Nt.Prim.word_u32{+n}:
      {==}
    case Nt.Prim.word_nat{+n}:
      {==}
    case Nt.Prim.u32_word{}:
      {==}
    case Nt.Prim.word_tail{+n}:
      {==}
    case Nt.Prim.f32{+o}:
      Equal.cong(F32.Flo, Nt.Prim, z => Nt.Prim.f32{z}, Flo.of(Rc.Flo.tag(o)), o, flo.of(o))

def prim.eq(+p: Nt.Prim, +q: Nt.Prim, +h: T(Rc.Prim.same(p, q))) -> {p == q : Nt.Prim}:
  %prim.of(p) : {_ == q : Nt.Prim}
  %prim.of(q) : {Prim.of(Rc.Prim.tag(p), Rc.Prim.arg(p)) == _ : Nt.Prim}
  %K.eq.nat(Rc.Prim.tag(p), Rc.Prim.tag(q), K.and.l(Nat.is_eq(Rc.Prim.tag(p), Rc.Prim.tag(q)), Nat.is_eq(Rc.Prim.arg(p), Rc.Prim.arg(q)), h)) : {Prim.of(Rc.Prim.tag(p), Rc.Prim.arg(p)) == Prim.of(_, Rc.Prim.arg(q)) : Nt.Prim}
  %K.eq.nat(Rc.Prim.arg(p), Rc.Prim.arg(q), K.and.r(Nat.is_eq(Rc.Prim.tag(p), Rc.Prim.tag(q)), Nat.is_eq(Rc.Prim.arg(p), Rc.Prim.arg(q)), h)) : {Prim.of(Rc.Prim.tag(p), Rc.Prim.arg(p)) == Prim.of(Rc.Prim.tag(p), _) : Nt.Prim}
  {==}

def rel.eq(a: Nt.Rel, b: Nt.Rel, h: T(Rc.Rel.same(a, b))) -> {a == b : Nt.Rel}:
  match a b:
    case Nt.Rel.eq{} Nt.Rel.eq{}:
      {==}
    case Nt.Rel.eq{} Nt.Rel.lt{}:
      K.ff({Nt.Rel.eq{} == Nt.Rel.lt{} : Nt.Rel}, h)
    case Nt.Rel.eq{} Nt.Rel.bit{}:
      K.ff({Nt.Rel.eq{} == Nt.Rel.bit{} : Nt.Rel}, h)
    case Nt.Rel.lt{} Nt.Rel.eq{}:
      K.ff({Nt.Rel.lt{} == Nt.Rel.eq{} : Nt.Rel}, h)
    case Nt.Rel.lt{} Nt.Rel.lt{}:
      {==}
    case Nt.Rel.lt{} Nt.Rel.bit{}:
      K.ff({Nt.Rel.lt{} == Nt.Rel.bit{} : Nt.Rel}, h)
    case Nt.Rel.bit{} Nt.Rel.eq{}:
      K.ff({Nt.Rel.bit{} == Nt.Rel.eq{} : Nt.Rel}, h)
    case Nt.Rel.bit{} Nt.Rel.lt{}:
      K.ff({Nt.Rel.bit{} == Nt.Rel.lt{} : Nt.Rel}, h)
    case Nt.Rel.bit{} Nt.Rel.bit{}:
      {==}

def bool.eq(a: Bool, b: Bool, h: T(Nt.Bool.is_eq(a, b))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)
    case False{} False{}:
      {==}

def quan.eq(a: Bk.Quan, b: Bk.Quan, h: T(Nt.Quan.is_eq(a, b))) -> {a == b : Bk.Quan}:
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

def num.eq(a: Nt.Num, b: Nt.Num, h: T(Nt.Num.is_eq(a, b))) -> {a == b : Nt.Num}:
  match a b:
    case Nt.Num.nat{} Nt.Num.nat{}:
      {==}
    case Nt.Num.u32{} Nt.Num.u32{}:
      {==}
    case Nt.Num.word{+m} Nt.Num.word{+n}:
      Equal.cong(Nat, Nt.Num, i => Nt.Num.word{i}, m, n, K.eq.nat(m, n, h))
    case Nt.Num.nat{} Nt.Num.u32{}:
      K.ff({Nt.Num.nat{} == Nt.Num.u32{} : Nt.Num}, h)
    case Nt.Num.nat{} Nt.Num.word{n}:
      K.ff({Nt.Num.nat{} == Nt.Num.word{n} : Nt.Num}, h)
    case Nt.Num.u32{} Nt.Num.nat{}:
      K.ff({Nt.Num.u32{} == Nt.Num.nat{} : Nt.Num}, h)
    case Nt.Num.u32{} Nt.Num.word{n}:
      K.ff({Nt.Num.u32{} == Nt.Num.word{n} : Nt.Num}, h)
    case Nt.Num.word{m} Nt.Num.nat{}:
      K.ff({Nt.Num.word{m} == Nt.Num.nat{} : Nt.Num}, h)
    case Nt.Num.word{m} Nt.Num.u32{}:
      K.ff({Nt.Num.word{m} == Nt.Num.u32{} : Nt.Num}, h)
