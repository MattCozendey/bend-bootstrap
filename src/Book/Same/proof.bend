import Base
import ../../Shared/shared.bend as Sd
import ../impl.bend as Bk
import ../proofs/view_term.bend as Vt
import ../../Compiler/Names/proof.bend as Np
import ../../Compiler/Build/proofs/kit.bend as K
import ./impl.bend as Sm

# Terms that are the same are equal
# =================================

def nat.eq(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.ff({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, p, q, nat.eq(p, q, h))

def then.l(a: Bool, -b: Unit -> Bool, h: {Sm.Bool.then(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      {==}

def then.r(a: Bool, -b: Unit -> Bool, h: {Sm.Bool.then(a, b) == True{} : Bool}) -> {b(Unit{}) == True{} : Bool}:
  match a:
    case False{}:
      K.ff({b(Unit{}) == True{} : Bool}, h)
    case True{}:
      h

def bool.eq(x: Bool, y: Bool, +h: {Sm.Bool.same(x, y) == True{} : Bool}) -> {x == y : Bool}:
  match x y:
    case True{} True{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)
    case False{} False{}:
      {==}

def quan.eq(x: Bk.Quan, y: Bk.Quan, +h: {Sm.Quan.same(x, y) == True{} : Bool}) -> {x == y : Bk.Quan}:
  match x y:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.ff({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.ff({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)

def eq2(-A: Data, -B: Data, -R: Data, -mk: A -> B -> R, +a0: A, +a1: A, +b0: B, +b1: B, +p: Bool, -q: Unit -> Bool, +h: {Sm.Bool.then(p, q) == True{} : Bool},
  e0: @+z: {p == True{} : Bool} -> {a0 == a1 : A}, e1: @+z: {q(Unit{}) == True{} : Bool} -> {b0 == b1 : B}) -> {mk(a0, b0) == mk(a1, b1) : R}:
  %e0(then.l(p, q, h)) : {mk(a0, b0) == mk(_, b1) : R}
  %e1(then.r(p, q, h)) : {mk(a0, b0) == mk(a0, _) : R}
  {==}

def eq3(-A: Data, -B: Data, -C: Data, -R: Data, -mk: A -> B -> C -> R, +a0: A, +a1: A, +b0: B, +b1: B, +c0: C, +c1: C, +p: Bool, +q: Bool, -r: Unit -> Bool,
  +h: {Sm.Bool.then(p, _ => Sm.Bool.then(q, r)) == True{} : Bool},
  e0: @+z: {p == True{} : Bool} -> {a0 == a1 : A}, e1: @+z: {q == True{} : Bool} -> {b0 == b1 : B}, e2: @+z: {r(Unit{}) == True{} : Bool} -> {c0 == c1 : C}) -> {mk(a0, b0, c0) == mk(a1, b1, c1) : R}:
  +h1 = {then.r(p, _ => Sm.Bool.then(q, r), h) : {Sm.Bool.then(q, r) == True{} : Bool}}
  %e0(then.l(p, _ => Sm.Bool.then(q, r), h)) : {mk(a0, b0, c0) == mk(_, b1, c1) : R}
  %e1(then.l(q, r, h1)) : {mk(a0, b0, c0) == mk(a0, _, c1) : R}
  %e2(then.r(q, r, h1)) : {mk(a0, b0, c0) == mk(a0, b0, _) : R}
  {==}

def names.eq(x: List<&2, List<&2, Word(8n)>>, y: List<&2, List<&2, Word(8n)>>, +h: {Sm.Names.same(x, y) == True{} : Bool}) -> {x == y : List<&2, List<&2, Word(8n)>>}:
  match x y:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{d0, d1}:
      K.ff({Nil{} == Con{d0, d1} : List<&2, List<&2, Word(8n)>>}, h)
    case Con{+a0, +a1} Con{+b0, +b1}:
      eq2(List<&2, Word(8n)>, List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, u => v => Con{u, v}, a0, b0, a1, b1,
        Sd.Name.is_eq(a0, b0), _ => Sm.Names.same(a1, b1), h, z => Np.name.eq(a0, b0, z), z => names.eq(a1, b1, z))
    case Con{c0, c1} Nil{}:
      K.ff({Con{c0, c1} == Nil{} : List<&2, List<&2, Word(8n)>>}, h)

def at(+idx: Nat, +x: Bk.Term, y: Bk.Term,
  e: {Vt.term.mask_f(idx, Bool, y0 => Sm.Term.same(x, y0), _ => False{}) == Vt.term.def_f(Bool, _ => False{}) : Bk.Term -> Bool},
  hit: Vt.Term.HitF(idx, Bool, y0 => Sm.Term.same(x, y0), y0 => r => @+z: {r == True{} : Bool} -> {x == y0 : Bk.Term}),
  +h: {Sm.Term.same(x, y) == True{} : Bool}) -> {x == y : Bk.Term}:
  Vt.term.at.f(idx, Bool, y, y0 => Sm.Term.same(x, y0), _ => False{},
    y0 => r => @+z: {r == True{} : Bool} -> {x == y0 : Bk.Term},
    y0 => +h0 => K.ff({x == y0 : Bk.Term}, h0), e, hit)(h)

def term.eq(x: Bk.Term, y: Bk.Term, +h: {Sm.Term.same(x, y) == True{} : Bool}) -> {x == y : Bk.Term}:
  match x:
    case Bk.Term.Var{+a0}:
      at(0n, Bk.Term.Var{a0}, y, {==}, +b0 => +h0 => Equal.cong(Nat, Bk.Term, u => Bk.Term.Var{u}, a0, b0, nat.eq(a0, b0, h0)), h)
    case Bk.Term.Ref{+a0}:
      at(1n, Bk.Term.Ref{a0}, y, {==}, +b0 => +h0 => Equal.cong(List<&2, Word(8n)>, Bk.Term, u => Bk.Term.Ref{u}, a0, b0, Np.name.eq(a0, b0, h0)), h)
    case Bk.Term.Ann{+a0, +a1}:
      at(2n, Bk.Term.Ann{a0, a1}, y, {==}, +b0 => +b1 => +h0 =>
        eq2(Bk.Term, Bk.Term, Bk.Term, u => v => Bk.Term.Ann{u, v}, a0, b0, a1, b1, Sm.Term.same(a0, b0), _ => Sm.Term.same(a1, b1), h0, z => term.eq(a0, b0, z), z => term.eq(a1, b1, z)), h)
    case Bk.Term.Let{+a0, +a1, +a2}:
      at(3n, Bk.Term.Let{a0, a1, a2}, y, {==}, +b0 => +b1 => +b2 => +h0 =>
        eq3(Bk.Quan, Bk.Term, Bk.Term, Bk.Term, u => v => w => Bk.Term.Let{u, v, w}, a0, b0, a1, b1, a2, b2, Sm.Quan.same(a0, b0), Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h0, z => quan.eq(a0, b0, z), z => term.eq(a1, b1, z), z => term.eq(a2, b2, z)), h)
    case Bk.Term.Typ{+a0}:
      at(4n, Bk.Term.Typ{a0}, y, {==}, +b0 => +h0 => Equal.cong(Bk.Term, Bk.Term, u => Bk.Term.Typ{u}, a0, b0, term.eq(a0, b0, h0)), h)
    case Bk.Term.Min{+a0, +a1}:
      at(5n, Bk.Term.Min{a0, a1}, y, {==}, +b0 => +b1 => +h0 =>
        eq2(Bk.Term, Bk.Term, Bk.Term, u => v => Bk.Term.Min{u, v}, a0, b0, a1, b1, Sm.Term.same(a0, b0), _ => Sm.Term.same(a1, b1), h0, z => term.eq(a0, b0, z), z => term.eq(a1, b1, z)), h)
    case Bk.Term.All{+a0, +a1, +a2}:
      at(6n, Bk.Term.All{a0, a1, a2}, y, {==}, +b0 => +b1 => +b2 => +h0 =>
        eq3(Bk.Quan, Bk.Term, Bk.Term, Bk.Term, u => v => w => Bk.Term.All{u, v, w}, a0, b0, a1, b1, a2, b2, Sm.Quan.same(a0, b0), Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h0, z => quan.eq(a0, b0, z), z => term.eq(a1, b1, z), z => term.eq(a2, b2, z)), h)
    case Bk.Term.Lam{+a0, +a1}:
      at(7n, Bk.Term.Lam{a0, a1}, y, {==}, +b0 => +b1 => +h0 =>
        eq2(Bk.Quan, Bk.Term, Bk.Term, u => v => Bk.Term.Lam{u, v}, a0, b0, a1, b1, Sm.Quan.same(a0, b0), _ => Sm.Term.same(a1, b1), h0, z => quan.eq(a0, b0, z), z => term.eq(a1, b1, z)), h)
    case Bk.Term.App{+a0, +a1, +a2}:
      at(8n, Bk.Term.App{a0, a1, a2}, y, {==}, +b0 => +b1 => +b2 => +h0 =>
        eq3(Bk.Quan, Bk.Term, Bk.Term, Bk.Term, u => v => w => Bk.Term.App{u, v, w}, a0, b0, a1, b1, a2, b2, Sm.Quan.same(a0, b0), Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h0, z => quan.eq(a0, b0, z), z => term.eq(a1, b1, z), z => term.eq(a2, b2, z)), h)
    case Bk.Term.Sig{+a0, +a1, +a2}:
      at(9n, Bk.Term.Sig{a0, a1, a2}, y, {==}, +b0 => +b1 => +b2 => +h0 =>
        eq3(Bk.Quan, Bk.Term, Bk.Term, Bk.Term, u => v => w => Bk.Term.Sig{u, v, w}, a0, b0, a1, b1, a2, b2, Sm.Quan.same(a0, b0), Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h0, z => quan.eq(a0, b0, z), z => term.eq(a1, b1, z), z => term.eq(a2, b2, z)), h)
    case Bk.Term.Tup{+a0, +a1, +a2}:
      at(10n, Bk.Term.Tup{a0, a1, a2}, y, {==}, +b0 => +b1 => +b2 => +h0 =>
        eq3(Bk.Quan, Bk.Term, Bk.Term, Bk.Term, u => v => w => Bk.Term.Tup{u, v, w}, a0, b0, a1, b1, a2, b2, Sm.Quan.same(a0, b0), Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h0, z => quan.eq(a0, b0, z), z => term.eq(a1, b1, z), z => term.eq(a2, b2, z)), h)
    case Bk.Term.Prj{+a0}:
      at(11n, Bk.Term.Prj{a0}, y, {==}, +b0 => +h0 => Equal.cong(Bk.Term, Bk.Term, u => Bk.Term.Prj{u}, a0, b0, term.eq(a0, b0, h0)), h)
    case Bk.Term.Enu{+a0}:
      at(12n, Bk.Term.Enu{a0}, y, {==}, +b0 => +h0 => Equal.cong(List<&2, List<&2, Word(8n)>>, Bk.Term, u => Bk.Term.Enu{u}, a0, b0, names.eq(a0, b0, h0)), h)
    case Bk.Term.Lab{+a0}:
      at(13n, Bk.Term.Lab{a0}, y, {==}, +b0 => +h0 => Equal.cong(List<&2, Word(8n)>, Bk.Term, u => Bk.Term.Lab{u}, a0, b0, Np.name.eq(a0, b0, h0)), h)
    case Bk.Term.Mat{+a0, +a1, +a2}:
      at(14n, Bk.Term.Mat{a0, a1, a2}, y, {==}, +b0 => +b1 => +b2 => +h0 =>
        eq3(List<&2, Word(8n)>, Bk.Term, Bk.Term, Bk.Term, u => v => w => Bk.Term.Mat{u, v, w}, a0, b0, a1, b1, a2, b2, Sd.Name.is_eq(a0, b0), Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h0, z => Np.name.eq(a0, b0, z), z => term.eq(a1, b1, z), z => term.eq(a2, b2, z)), h)
    case Bk.Term.Efq{}:
      at(15n, Bk.Term.Efq{}, y, {==}, +h0 => {==}, h)
    case Bk.Term.Eql{+a0, +a1, +a2}:
      at(16n, Bk.Term.Eql{a0, a1, a2}, y, {==}, +b0 => +b1 => +b2 => +h0 =>
        eq3(Bk.Term, Bk.Term, Bk.Term, Bk.Term, u => v => w => Bk.Term.Eql{u, v, w}, a0, b0, a1, b1, a2, b2, Sm.Term.same(a0, b0), Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h0, z => term.eq(a0, b0, z), z => term.eq(a1, b1, z), z => term.eq(a2, b2, z)), h)
    case Bk.Term.Rfl{}:
      at(17n, Bk.Term.Rfl{}, y, {==}, +h0 => {==}, h)
    case Bk.Term.Rwt{+a0, +a1, +a2}:
      at(18n, Bk.Term.Rwt{a0, a1, a2}, y, {==}, +b0 => +b1 => +b2 => +h0 =>
        eq3(Bk.Term, Bk.Term, Bk.Term, Bk.Term, u => v => w => Bk.Term.Rwt{u, v, w}, a0, b0, a1, b1, a2, b2, Sm.Term.same(a0, b0), Sm.Term.same(a1, b1), _ => Sm.Term.same(a2, b2), h0, z => term.eq(a0, b0, z), z => term.eq(a1, b1, z), z => term.eq(a2, b2, z)), h)

def def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

def def.eq_body(d: Bk.Def, e: Bk.Def, +h: {Sm.Def.same_body(d, e) == True{} : Bool}, ek: {def.name(d) == def.name(e) : List<&2, Word(8n)>}) -> {d == e : Bk.Def}:
  match d e:
    case Bk.Def{+k, +T, +v, +o} Bk.Def{+j, +U, +w, +p}:
      %ek : {Bk.Def{k, T, v, o} == Bk.Def{_, U, w, p} : Bk.Def}
      eq3(Bool, Bk.Term, Bk.Term, Bk.Def, o0 => v0 => T0 => Bk.Def{k, T0, v0, o0}, o, p, v, w, T, U,
        Sm.Bool.same(o, p), Sm.Term.same(v, w), _ => Sm.Term.same(T, U), h,
        z => bool.eq(o, p, z), z => term.eq(v, w, z), z => term.eq(T, U, z))

def def.eq(d: Bk.Def, e: Bk.Def, +h: {Sm.Def.same(d, e) == True{} : Bool}) -> {d == e : Bk.Def}:
  match d e:
    case Bk.Def{+k, +T, +v, +o} Bk.Def{+j, +U, +w, +p}:
      +h1 = {then.r(Sm.Bool.same(o, p), _ => Sm.Bool.then(Sm.Term.same(v, w), _ => Sm.Bool.then(Sm.Term.same(T, U), _ => Sd.Name.is_eq(k, j))), h) : {Sm.Bool.then(Sm.Term.same(v, w), _ => Sm.Bool.then(Sm.Term.same(T, U), _ => Sd.Name.is_eq(k, j))) == True{} : Bool}}
      %bool.eq(o, p, then.l(Sm.Bool.same(o, p), _ => Sm.Bool.then(Sm.Term.same(v, w), _ => Sm.Bool.then(Sm.Term.same(T, U), _ => Sd.Name.is_eq(k, j))), h)) : {Bk.Def{k, T, v, o} == Bk.Def{j, U, w, _} : Bk.Def}
      eq3(Bk.Term, Bk.Term, List<&2, Word(8n)>, Bk.Def, v0 => T0 => k0 => Bk.Def{k0, T0, v0, o}, v, w, T, U, k, j,
        Sm.Term.same(v, w), Sm.Term.same(T, U), _ => Sd.Name.is_eq(k, j), h1,
        z => term.eq(v, w, z), z => term.eq(T, U, z), z => Np.name.eq(k, j, z))
