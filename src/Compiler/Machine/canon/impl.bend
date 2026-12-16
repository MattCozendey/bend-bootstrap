# compiler: layer B5, the proofs of canon/spec.bend
# =================================================
#
# One def per law of canon/spec.bend. The route for the open ones: a relation
# Rel(d, t, u) (the same shape; a variable bound below d + e is the same in
# both; above, both are free), kept by Term.shift, Term.subst, Env.sub,
# Eval.walk, Eval.vals, Eval.callWalk, Eval.redex and Eval.step; and
# Canon.term(t, d) = Canon.term(u, d) iff Rel(d, t, u).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ./spec.bend as C

# Kit
# ---

def canon.bool.t(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def canon.ff(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%e : canon.bool.t(_); Unit{}))

def canon.and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def canon.and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      canon.ff({b == True{} : Bool}, h)

def canon.split2(a: Bool, -b: Bool, -R: Type, h: {Bool.and(a, b) == True{} : Bool},
  k: {a == True{} : Bool} -> {b == True{} : Bool} -> R) -> R:
  match a:
    case True{}:
      k({==}, h)
    case False{}:
      canon.ff(R, h)

def canon.split3(+a: Bool, +b: Bool, -c: Bool, -R: Type,
  h: {Bool.and(Bool.and(a, b), c) == True{} : Bool},
  k: {a == True{} : Bool} -> {b == True{} : Bool} -> {c == True{} : Bool} -> R) -> R:
  canon.split2(Bool.and(a, b), c, R, h,
    hab => hc => canon.split2(a, b, R, hab, ha => hb => k(ha, hb, hc)))

def canon.nat.is_eq.ok(a: Nat, b: Nat, e: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      canon.ff({0n == 1n+q : Nat}, e)
    case 1n+p 0n:
      canon.ff({1n+p == 0n : Nat}, e)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, n => 1n+n, p, q, canon.nat.is_eq.ok(p, q, e))

def canon.quan.is_eq.ok(p: Bk.Quan, q: Bk.Quan, e: {C.Quan.is_eq(p, q) == True{} : Bool}) -> {p == q : Bk.Quan}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      canon.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, e)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      canon.ff({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, e)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      canon.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, e)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      canon.ff({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, e)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      canon.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, e)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      canon.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, e)

def canon.fin.ft(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def canon.fin.tf(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def canon.fin.ff(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def canon.fin.tt(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def canon.word.cmp.ok(+n: Nat, +a: Word(n), +b: Word(n), e: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))),
            True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)),
              canon.fin.ff(Word.cmp(p, at, bt))), e)
          Equal.cong(Word(p), Word(1n+p), t => WCon{False{}, t}, at, bt, canon.word.cmp.ok(p, at, bt, ht))
        case WCon{False{}, +at} WCon{True{}, +bt}:
          canon.ff({WCon{False{}, at} == WCon{True{}, bt} : Word(1n+p)},
            Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), False{},
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), True{}, e), canon.fin.ft(Word.cmp(p, at, bt)))))
        case WCon{True{}, +at} WCon{False{}, +bt}:
          canon.ff({WCon{True{}, at} == WCon{False{}, bt} : Word(1n+p)},
            Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), False{},
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), True{}, e), canon.fin.tf(Word.cmp(p, at, bt)))))
        case WCon{True{}, +at} WCon{True{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))),
            True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)),
              canon.fin.tt(Word.cmp(p, at, bt))), e)
          Equal.cong(Word(p), Word(1n+p), t => WCon{True{}, t}, at, bt, canon.word.cmp.ok(p, at, bt, ht))

def canon.word.cmp.refl(+n: Nat, +w: Word(n)) -> {Cmp.is_eq(Word.cmp(n, w, w)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, t, t))),
            Cmp.is_eq(Word.cmp(p, t, t)), True{}, canon.fin.ff(Word.cmp(p, t, t)), canon.word.cmp.refl(p, t))
        case WCon{True{}, +t}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t, t))),
            Cmp.is_eq(Word.cmp(p, t, t)), True{}, canon.fin.tt(Word.cmp(p, t, t)), canon.word.cmp.refl(p, t))

def canon.name.is_eq.ok(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(a, b) == True{} : Bool}) -> {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      +hx = canon.and.l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), e)
      +hxs = canon.and.r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), e)
      +ex = canon.word.cmp.ok(8n, x, y, hx)
      +hrest = canon.name.is_eq.ok(xs, ys, hxs)
      Equal.trans(List<&2, Word(8n)>, Con{x, xs}, Con{y, xs}, Con{y, ys},
        Equal.cong(Word(8n), List<&2, Word(8n)>, z => Con{z, xs}, x, y, ex),
        Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, z => Con{y, z}, xs, ys, hrest))
    case Nil{} Con{y, ys}:
      canon.ff({Nil{} == Con{y, ys} : List<&2, Word(8n)>}, e)
    case Con{x, xs} Nil{}:
      canon.ff({Con{x, xs} == Nil{} : List<&2, Word(8n)>}, e)

def canon.names.is_eq.ok(+a: List<&2, List<&2, Word(8n)>>, +b: List<&2, List<&2, Word(8n)>>,
  +e: {C.Names.is_eq(a, b) == True{} : Bool}) -> {a == b : List<&2, List<&2, Word(8n)>>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      +hx = canon.and.l(Sd.Name.is_eq(x, y), C.Names.is_eq(xs, ys), e)
      +hxs = canon.and.r(Sd.Name.is_eq(x, y), C.Names.is_eq(xs, ys), e)
      +ex = canon.name.is_eq.ok(x, y, hx)
      +hrest = canon.names.is_eq.ok(xs, ys, hxs)
      Equal.trans(List<&2, List<&2, Word(8n)>>, Con{x, xs}, Con{y, xs}, Con{y, ys},
        Equal.cong(List<&2, Word(8n)>, List<&2, List<&2, Word(8n)>>, z => Con{z, xs}, x, y, ex),
        Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, z => Con{y, z}, xs, ys, hrest))
    case Nil{} Con{y, ys}:
      canon.ff({Nil{} == Con{y, ys} : List<&2, List<&2, Word(8n)>>}, e)
    case Con{x, xs} Nil{}:
      canon.ff({Con{x, xs} == Nil{} : List<&2, List<&2, Word(8n)>>}, e)

def C.term.is_eq_ok(a, b, e):
  match a:
    case Bk.Term.Var{i}:
      match b:
        case Bk.Term.Var{j}:
          Equal.cong(Nat, Bk.Term, z => Bk.Term.Var{z}, i, j, canon.nat.is_eq.ok(i, j, e))
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Var{i} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Ref{k}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{j}:
          Equal.cong(List<&2, Word(8n)>, Bk.Term, z => Bk.Term.Ref{z}, k, j, canon.name.is_eq.ok(k, j, e))
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Ref{k} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Ann{x, T}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{y, U}:
          canon.split2(C.Term.is_eq(x, y), C.Term.is_eq(T, U), {Bk.Term.Ann{x, T} == Bk.Term.Ann{y, U} : Bk.Term}, e,
            hx => hT => Equal.trans(Bk.Term, Bk.Term.Ann{x, T}, Bk.Term.Ann{y, T}, Bk.Term.Ann{y, U},
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Ann{z, T}, x, y, C.term.is_eq_ok(x, y, hx)),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Ann{y, z}, T, U, C.term.is_eq_ok(T, U, hT))))
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Ann{x, T} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Let{q, v, f}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{p, w, g}:
          canon.split3(C.Quan.is_eq(q, p), C.Term.is_eq(v, w), C.Term.is_eq(f, g),
            {Bk.Term.Let{q, v, f} == Bk.Term.Let{p, w, g} : Bk.Term}, e,
            hq => hv => hf => Equal.trans(Bk.Term, Bk.Term.Let{q, v, f}, Bk.Term.Let{p, w, f}, Bk.Term.Let{p, w, g},
              Equal.trans(Bk.Term, Bk.Term.Let{q, v, f}, Bk.Term.Let{p, v, f}, Bk.Term.Let{p, w, f},
                Equal.cong(Bk.Quan, Bk.Term, z => Bk.Term.Let{z, v, f}, q, p, canon.quan.is_eq.ok(q, p, hq)),
                Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Let{p, z, f}, v, w, C.term.is_eq_ok(v, w, hv))),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Let{p, w, z}, f, g, C.term.is_eq_ok(f, g, hf))))
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Let{q, v, f} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Typ{q}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{p}:
          Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Typ{z}, q, p, C.term.is_eq_ok(q, p, e))
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Typ{q} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Min{a1, b1}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{a2, b2}:
          canon.split2(C.Term.is_eq(a1, a2), C.Term.is_eq(b1, b2), {Bk.Term.Min{a1, b1} == Bk.Term.Min{a2, b2} : Bk.Term}, e,
            ha => hb => Equal.trans(Bk.Term, Bk.Term.Min{a1, b1}, Bk.Term.Min{a2, b1}, Bk.Term.Min{a2, b2},
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Min{z, b1}, a1, a2, C.term.is_eq_ok(a1, a2, ha)),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Min{a2, z}, b1, b2, C.term.is_eq_ok(b1, b2, hb))))
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Min{a1, b1} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.All{q, A1, B1}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{p, A2, B2}:
          canon.split3(C.Quan.is_eq(q, p), C.Term.is_eq(A1, A2), C.Term.is_eq(B1, B2),
            {Bk.Term.All{q, A1, B1} == Bk.Term.All{p, A2, B2} : Bk.Term}, e,
            hq => hA => hB => Equal.trans(Bk.Term, Bk.Term.All{q, A1, B1}, Bk.Term.All{p, A2, B1}, Bk.Term.All{p, A2, B2},
              Equal.trans(Bk.Term, Bk.Term.All{q, A1, B1}, Bk.Term.All{p, A1, B1}, Bk.Term.All{p, A2, B1},
                Equal.cong(Bk.Quan, Bk.Term, z => Bk.Term.All{z, A1, B1}, q, p, canon.quan.is_eq.ok(q, p, hq)),
                Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.All{p, z, B1}, A1, A2, C.term.is_eq_ok(A1, A2, hA))),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.All{p, A2, z}, B1, B2, C.term.is_eq_ok(B1, B2, hB))))
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.All{q, A1, B1} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Lam{q, f}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{p, g}:
          canon.split2(C.Quan.is_eq(q, p), C.Term.is_eq(f, g), {Bk.Term.Lam{q, f} == Bk.Term.Lam{p, g} : Bk.Term}, e,
            hq => hf => Equal.trans(Bk.Term, Bk.Term.Lam{q, f}, Bk.Term.Lam{p, f}, Bk.Term.Lam{p, g},
              Equal.cong(Bk.Quan, Bk.Term, z => Bk.Term.Lam{z, f}, q, p, canon.quan.is_eq.ok(q, p, hq)),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Lam{p, z}, f, g, C.term.is_eq_ok(f, g, hf))))
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Lam{q, f} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.App{q, f, x}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{p, g, y}:
          canon.split3(C.Quan.is_eq(q, p), C.Term.is_eq(f, g), C.Term.is_eq(x, y),
            {Bk.Term.App{q, f, x} == Bk.Term.App{p, g, y} : Bk.Term}, e,
            hq => hf => hx => Equal.trans(Bk.Term, Bk.Term.App{q, f, x}, Bk.Term.App{p, g, x}, Bk.Term.App{p, g, y},
              Equal.trans(Bk.Term, Bk.Term.App{q, f, x}, Bk.Term.App{p, f, x}, Bk.Term.App{p, g, x},
                Equal.cong(Bk.Quan, Bk.Term, z => Bk.Term.App{z, f, x}, q, p, canon.quan.is_eq.ok(q, p, hq)),
                Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{p, z, x}, f, g, C.term.is_eq_ok(f, g, hf))),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{p, g, z}, x, y, C.term.is_eq_ok(x, y, hx))))
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.App{q, f, x} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Sig{q, A1, B1}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{p, A2, B2}:
          canon.split3(C.Quan.is_eq(q, p), C.Term.is_eq(A1, A2), C.Term.is_eq(B1, B2),
            {Bk.Term.Sig{q, A1, B1} == Bk.Term.Sig{p, A2, B2} : Bk.Term}, e,
            hq => hA => hB => Equal.trans(Bk.Term, Bk.Term.Sig{q, A1, B1}, Bk.Term.Sig{p, A2, B1}, Bk.Term.Sig{p, A2, B2},
              Equal.trans(Bk.Term, Bk.Term.Sig{q, A1, B1}, Bk.Term.Sig{p, A1, B1}, Bk.Term.Sig{p, A2, B1},
                Equal.cong(Bk.Quan, Bk.Term, z => Bk.Term.Sig{z, A1, B1}, q, p, canon.quan.is_eq.ok(q, p, hq)),
                Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Sig{p, z, B1}, A1, A2, C.term.is_eq_ok(A1, A2, hA))),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Sig{p, A2, z}, B1, B2, C.term.is_eq_ok(B1, B2, hB))))
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Sig{q, A1, B1} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Tup{q, a1, b1}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{p, a2, b2}:
          canon.split3(C.Quan.is_eq(q, p), C.Term.is_eq(a1, a2), C.Term.is_eq(b1, b2),
            {Bk.Term.Tup{q, a1, b1} == Bk.Term.Tup{p, a2, b2} : Bk.Term}, e,
            hq => ha => hb => Equal.trans(Bk.Term, Bk.Term.Tup{q, a1, b1}, Bk.Term.Tup{p, a2, b1}, Bk.Term.Tup{p, a2, b2},
              Equal.trans(Bk.Term, Bk.Term.Tup{q, a1, b1}, Bk.Term.Tup{p, a1, b1}, Bk.Term.Tup{p, a2, b1},
                Equal.cong(Bk.Quan, Bk.Term, z => Bk.Term.Tup{z, a1, b1}, q, p, canon.quan.is_eq.ok(q, p, hq)),
                Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{p, z, b1}, a1, a2, C.term.is_eq_ok(a1, a2, ha))),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{p, a2, z}, b1, b2, C.term.is_eq_ok(b1, b2, hb))))
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Tup{q, a1, b1} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Prj{h}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{g}:
          Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Prj{z}, h, g, C.term.is_eq_ok(h, g, e))
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Prj{h} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Enu{ks}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{js}:
          Equal.cong(List<&2, List<&2, Word(8n)>>, Bk.Term, z => Bk.Term.Enu{z}, ks, js, canon.names.is_eq.ok(ks, js, e))
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Enu{ks} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Lab{k}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{j}:
          Equal.cong(List<&2, Word(8n)>, Bk.Term, z => Bk.Term.Lab{z}, k, j, canon.name.is_eq.ok(k, j, e))
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Lab{k} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Mat{k, h1, m1}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{j, h2, m2}:
          canon.split3(Sd.Name.is_eq(k, j), C.Term.is_eq(h1, h2), C.Term.is_eq(m1, m2),
            {Bk.Term.Mat{k, h1, m1} == Bk.Term.Mat{j, h2, m2} : Bk.Term}, e,
            hk => hh => hm => Equal.trans(Bk.Term, Bk.Term.Mat{k, h1, m1}, Bk.Term.Mat{j, h2, m1}, Bk.Term.Mat{j, h2, m2},
              Equal.trans(Bk.Term, Bk.Term.Mat{k, h1, m1}, Bk.Term.Mat{j, h1, m1}, Bk.Term.Mat{j, h2, m1},
                Equal.cong(List<&2, Word(8n)>, Bk.Term, z => Bk.Term.Mat{z, h1, m1}, k, j, canon.name.is_eq.ok(k, j, hk)),
                Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Mat{j, z, m1}, h1, h2, C.term.is_eq_ok(h1, h2, hh))),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Mat{j, h2, z}, m1, m2, C.term.is_eq_ok(m1, m2, hm))))
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Mat{k, h1, m1} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Efq{}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Efq{} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Eql{a1, b1, T1}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{a2, b2, T2}:
          canon.split3(C.Term.is_eq(a1, a2), C.Term.is_eq(b1, b2), C.Term.is_eq(T1, T2),
            {Bk.Term.Eql{a1, b1, T1} == Bk.Term.Eql{a2, b2, T2} : Bk.Term}, e,
            hab => hb => hT => Equal.trans(Bk.Term, Bk.Term.Eql{a1, b1, T1}, Bk.Term.Eql{a2, b2, T1}, Bk.Term.Eql{a2, b2, T2},
              Equal.trans(Bk.Term, Bk.Term.Eql{a1, b1, T1}, Bk.Term.Eql{a2, b1, T1}, Bk.Term.Eql{a2, b2, T1},
                Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Eql{z, b1, T1}, a1, a2, C.term.is_eq_ok(a1, a2, hab)),
                Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Eql{a2, z, T1}, b1, b2, C.term.is_eq_ok(b1, b2, hb))),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Eql{a2, b2, z}, T1, T2, C.term.is_eq_ok(T1, T2, hT))))
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Eql{a1, b1, T1} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Rfl{}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.ff({Bk.Term.Rfl{} == Bk.Term.Rwt{z0, z1, z2} : Bk.Term}, e)
    case Bk.Term.Rwt{e1, P1, f1}:
      match b:
        case Bk.Term.Var{z0}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Var{z0} : Bk.Term}, e)
        case Bk.Term.Ref{z0}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Ref{z0} : Bk.Term}, e)
        case Bk.Term.Ann{z0, z1}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Ann{z0, z1} : Bk.Term}, e)
        case Bk.Term.Let{z0, z1, z2}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Let{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Typ{z0}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Typ{z0} : Bk.Term}, e)
        case Bk.Term.Min{z0, z1}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Min{z0, z1} : Bk.Term}, e)
        case Bk.Term.All{z0, z1, z2}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.All{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Lam{z0, z1}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Lam{z0, z1} : Bk.Term}, e)
        case Bk.Term.App{z0, z1, z2}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.App{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Sig{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Tup{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Prj{z0}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Prj{z0} : Bk.Term}, e)
        case Bk.Term.Enu{z0}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Enu{z0} : Bk.Term}, e)
        case Bk.Term.Lab{z0}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Lab{z0} : Bk.Term}, e)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Mat{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Efq{}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Efq{} : Bk.Term}, e)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Eql{z0, z1, z2} : Bk.Term}, e)
        case Bk.Term.Rfl{}:
          canon.ff({Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Rfl{} : Bk.Term}, e)
        case Bk.Term.Rwt{e2, P2, f2}:
          canon.split3(C.Term.is_eq(e1, e2), C.Term.is_eq(P1, P2), C.Term.is_eq(f1, f2),
            {Bk.Term.Rwt{e1, P1, f1} == Bk.Term.Rwt{e2, P2, f2} : Bk.Term}, e,
            ha => hP => hf => Equal.trans(Bk.Term, Bk.Term.Rwt{e1, P1, f1}, Bk.Term.Rwt{e2, P2, f1}, Bk.Term.Rwt{e2, P2, f2},
              Equal.trans(Bk.Term, Bk.Term.Rwt{e1, P1, f1}, Bk.Term.Rwt{e2, P1, f1}, Bk.Term.Rwt{e2, P2, f1},
                Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Rwt{z, P1, f1}, e1, e2, C.term.is_eq_ok(e1, e2, ha)),
                Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Rwt{e2, z, f1}, P1, P2, C.term.is_eq_ok(P1, P2, hP))),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Rwt{e2, P2, z}, f1, f2, C.term.is_eq_ok(f1, f2, hf))))

def canon.and.i(a: Bool, -b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      canon.ff({Bool.and(False{}, b) == True{} : Bool}, ha)

def canon.byte.is_eq.refl(+b: Word(8n)) -> {Sd.Byte.is_eq(b, b) == True{} : Bool}:
  canon.word.cmp.refl(8n, b)

def canon.name.is_eq.refl(+ks: List<&2, Word(8n)>) -> {Sd.Name.is_eq(ks, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, rest}:
      canon.and.i(Sd.Byte.is_eq(k, k), Sd.Name.is_eq(rest, rest), canon.byte.is_eq.refl(k), canon.name.is_eq.refl(rest))

def canon.names.is_eq.refl(+ks: List<&2, List<&2, Word(8n)>>) -> {C.Names.is_eq(ks, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, rest}:
      canon.and.i(Sd.Name.is_eq(k, k), C.Names.is_eq(rest, rest), canon.name.is_eq.refl(k), canon.names.is_eq.refl(rest))

def canon.quan.is_eq.refl(q: Bk.Quan) -> {C.Quan.is_eq(q, q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def canon.nat.is_eq.refl(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      canon.nat.is_eq.refl(p)

def canon.and3(+a: Bool, +b: Bool, -c: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool}) ->
  {Bool.and(Bool.and(a, b), c) == True{} : Bool}:
  +hab = canon.and.i(a, b, ha, hb)
  canon.and.i(Bool.and(a, b), c, hab, hc)

def C.term.is_eq_refl(a):
  match a:
    case Bk.Term.Var{i}:
      canon.nat.is_eq.refl(i)
    case Bk.Term.Ref{k}:
      canon.name.is_eq.refl(k)
    case Bk.Term.Ann{x, T}:
      canon.and.i(C.Term.is_eq(x, x), C.Term.is_eq(T, T), C.term.is_eq_refl(x), C.term.is_eq_refl(T))
    case Bk.Term.Let{q, v, f}:
      canon.and3(C.Quan.is_eq(q, q), C.Term.is_eq(v, v), C.Term.is_eq(f, f), canon.quan.is_eq.refl(q),
        C.term.is_eq_refl(v), C.term.is_eq_refl(f))
    case Bk.Term.Typ{q}:
      C.term.is_eq_refl(q)
    case Bk.Term.Min{a, b}:
      canon.and.i(C.Term.is_eq(a, a), C.Term.is_eq(b, b), C.term.is_eq_refl(a), C.term.is_eq_refl(b))
    case Bk.Term.All{q, A, B}:
      canon.and3(C.Quan.is_eq(q, q), C.Term.is_eq(A, A), C.Term.is_eq(B, B), canon.quan.is_eq.refl(q),
        C.term.is_eq_refl(A), C.term.is_eq_refl(B))
    case Bk.Term.Lam{q, f}:
      canon.and.i(C.Quan.is_eq(q, q), C.Term.is_eq(f, f), canon.quan.is_eq.refl(q), C.term.is_eq_refl(f))
    case Bk.Term.App{q, f, x}:
      canon.and3(C.Quan.is_eq(q, q), C.Term.is_eq(f, f), C.Term.is_eq(x, x), canon.quan.is_eq.refl(q),
        C.term.is_eq_refl(f), C.term.is_eq_refl(x))
    case Bk.Term.Sig{q, A, B}:
      canon.and3(C.Quan.is_eq(q, q), C.Term.is_eq(A, A), C.Term.is_eq(B, B), canon.quan.is_eq.refl(q),
        C.term.is_eq_refl(A), C.term.is_eq_refl(B))
    case Bk.Term.Tup{q, a, b}:
      canon.and3(C.Quan.is_eq(q, q), C.Term.is_eq(a, a), C.Term.is_eq(b, b), canon.quan.is_eq.refl(q),
        C.term.is_eq_refl(a), C.term.is_eq_refl(b))
    case Bk.Term.Prj{h}:
      C.term.is_eq_refl(h)
    case Bk.Term.Enu{ks}:
      canon.names.is_eq.refl(ks)
    case Bk.Term.Lab{k}:
      canon.name.is_eq.refl(k)
    case Bk.Term.Mat{k, h, m}:
      canon.and3(Sd.Name.is_eq(k, k), C.Term.is_eq(h, h), C.Term.is_eq(m, m), canon.name.is_eq.refl(k),
        C.term.is_eq_refl(h), C.term.is_eq_refl(m))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      canon.and3(C.Term.is_eq(a, a), C.Term.is_eq(b, b), C.Term.is_eq(T, T), C.term.is_eq_refl(a),
        C.term.is_eq_refl(b), C.term.is_eq_refl(T))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      canon.and3(C.Term.is_eq(e, e), C.Term.is_eq(P, P), C.Term.is_eq(f, f), C.term.is_eq_refl(e),
        C.term.is_eq_refl(P), C.term.is_eq_refl(f))

def C.canon.size(t, d):
  match t:
    case Bk.Term.Var{i}:
      {==}
    case Bk.Term.Ref{k}:
      {==}
    case Bk.Term.Ann{x, T}:
      %C.canon.size(x, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(x, d)), Pg.Term.size(C.Canon.term(T, d))) == 1n+Nat.add(_, Pg.Term.size(T)) : Nat}
      %C.canon.size(T, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(x, d)), Pg.Term.size(C.Canon.term(T, d))) == 1n+Nat.add(Pg.Term.size(C.Canon.term(x, d)), _) : Nat}
      {==}
    case Bk.Term.Let{q, v, f}:
      %C.canon.size(v, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(v, d)), Pg.Term.size(C.Canon.term(f, 1n+d))) == 1n+Nat.add(_, Pg.Term.size(f)) : Nat}
      %C.canon.size(f, 1n+d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(v, d)), Pg.Term.size(C.Canon.term(f, 1n+d))) == 1n+Nat.add(Pg.Term.size(C.Canon.term(v, d)), _) : Nat}
      {==}
    case Bk.Term.Typ{q}:
      %C.canon.size(q, d) : {1n+Pg.Term.size(C.Canon.term(q, d)) == 1n+_ : Nat}
      {==}
    case Bk.Term.Min{a, b}:
      %C.canon.size(a, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(a, d)), Pg.Term.size(C.Canon.term(b, d))) == 1n+Nat.add(_, Pg.Term.size(b)) : Nat}
      %C.canon.size(b, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(a, d)), Pg.Term.size(C.Canon.term(b, d))) == 1n+Nat.add(Pg.Term.size(C.Canon.term(a, d)), _) : Nat}
      {==}
    case Bk.Term.All{q, A, B}:
      %C.canon.size(A, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(A, d)), Pg.Term.size(C.Canon.term(B, 1n+d))) == 1n+Nat.add(_, Pg.Term.size(B)) : Nat}
      %C.canon.size(B, 1n+d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(A, d)), Pg.Term.size(C.Canon.term(B, 1n+d))) == 1n+Nat.add(Pg.Term.size(C.Canon.term(A, d)), _) : Nat}
      {==}
    case Bk.Term.Lam{q, f}:
      %C.canon.size(f, 1n+d) : {1n+Pg.Term.size(C.Canon.term(f, 1n+d)) == 1n+_ : Nat}
      {==}
    case Bk.Term.App{q, f, x}:
      %C.canon.size(f, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(f, d)), Pg.Term.size(C.Canon.term(x, d))) == 1n+Nat.add(_, Pg.Term.size(x)) : Nat}
      %C.canon.size(x, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(f, d)), Pg.Term.size(C.Canon.term(x, d))) == 1n+Nat.add(Pg.Term.size(C.Canon.term(f, d)), _) : Nat}
      {==}
    case Bk.Term.Sig{q, A, B}:
      %C.canon.size(A, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(A, d)), Pg.Term.size(C.Canon.term(B, 1n+d))) == 1n+Nat.add(_, Pg.Term.size(B)) : Nat}
      %C.canon.size(B, 1n+d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(A, d)), Pg.Term.size(C.Canon.term(B, 1n+d))) == 1n+Nat.add(Pg.Term.size(C.Canon.term(A, d)), _) : Nat}
      {==}
    case Bk.Term.Tup{q, a, b}:
      %C.canon.size(a, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(a, d)), Pg.Term.size(C.Canon.term(b, d))) == 1n+Nat.add(_, Pg.Term.size(b)) : Nat}
      %C.canon.size(b, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(a, d)), Pg.Term.size(C.Canon.term(b, d))) == 1n+Nat.add(Pg.Term.size(C.Canon.term(a, d)), _) : Nat}
      {==}
    case Bk.Term.Prj{h}:
      %C.canon.size(h, d) : {1n+Pg.Term.size(C.Canon.term(h, d)) == 1n+_ : Nat}
      {==}
    case Bk.Term.Enu{ks}:
      {==}
    case Bk.Term.Lab{k}:
      {==}
    case Bk.Term.Mat{k, h, m}:
      %C.canon.size(h, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(h, d)), Pg.Term.size(C.Canon.term(m, d))) == 1n+Nat.add(_, Pg.Term.size(m)) : Nat}
      %C.canon.size(m, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(h, d)), Pg.Term.size(C.Canon.term(m, d))) == 1n+Nat.add(Pg.Term.size(C.Canon.term(h, d)), _) : Nat}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      %C.canon.size(a, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(a, d)), Nat.add(Pg.Term.size(C.Canon.term(b, d)), Pg.Term.size(C.Canon.term(T, d)))) == 1n+Nat.add(_, Nat.add(Pg.Term.size(b), Pg.Term.size(T))) : Nat}
      %C.canon.size(b, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(a, d)), Nat.add(Pg.Term.size(C.Canon.term(b, d)), Pg.Term.size(C.Canon.term(T, d)))) == 1n+Nat.add(Pg.Term.size(C.Canon.term(a, d)), Nat.add(_, Pg.Term.size(T))) : Nat}
      %C.canon.size(T, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(a, d)), Nat.add(Pg.Term.size(C.Canon.term(b, d)), Pg.Term.size(C.Canon.term(T, d)))) == 1n+Nat.add(Pg.Term.size(C.Canon.term(a, d)), Nat.add(Pg.Term.size(C.Canon.term(b, d)), _)) : Nat}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      %C.canon.size(e, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(e, d)), Nat.add(Pg.Term.size(C.Canon.term(P, 2n+d)), Pg.Term.size(C.Canon.term(f, d)))) == 1n+Nat.add(_, Nat.add(Pg.Term.size(P), Pg.Term.size(f))) : Nat}
      %C.canon.size(P, 2n+d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(e, d)), Nat.add(Pg.Term.size(C.Canon.term(P, 2n+d)), Pg.Term.size(C.Canon.term(f, d)))) == 1n+Nat.add(Pg.Term.size(C.Canon.term(e, d)), Nat.add(_, Pg.Term.size(f))) : Nat}
      %C.canon.size(f, d) : {1n+Nat.add(Pg.Term.size(C.Canon.term(e, d)), Nat.add(Pg.Term.size(C.Canon.term(P, 2n+d)), Pg.Term.size(C.Canon.term(f, d)))) == 1n+Nat.add(Pg.Term.size(C.Canon.term(e, d)), Nat.add(Pg.Term.size(C.Canon.term(P, 2n+d)), _)) : Nat}
      {==}

def C.canon.data(t, d):
  match t:
    case Bk.Term.Var{i}:
      {==}
    case Bk.Term.Ref{k}:
      {==}
    case Bk.Term.Ann{x, T}:
      {==}
    case Bk.Term.Let{q, v, f}:
      {==}
    case Bk.Term.Typ{q}:
      {==}
    case Bk.Term.Min{a, b}:
      {==}
    case Bk.Term.All{q, A, B}:
      {==}
    case Bk.Term.Lam{q, f}:
      {==}
    case Bk.Term.App{q, f, x}:
      {==}
    case Bk.Term.Sig{q, A, B}:
      {==}
    case Bk.Term.Tup{q, a, b}:
      %C.canon.data(a, d) : {(Bool.not(El.Quan.live(q)) || El.Term.is_data(C.Canon.term(a, d))) && El.Term.is_data(C.Canon.term(b, d)) == (Bool.not(El.Quan.live(q)) || _) && El.Term.is_data(b) : Bool}
      %C.canon.data(b, d) : {(Bool.not(El.Quan.live(q)) || El.Term.is_data(C.Canon.term(a, d))) && El.Term.is_data(C.Canon.term(b, d)) == (Bool.not(El.Quan.live(q)) || El.Term.is_data(C.Canon.term(a, d))) && _ : Bool}
      {==}
    case Bk.Term.Prj{h}:
      {==}
    case Bk.Term.Enu{ks}:
      {==}
    case Bk.Term.Lab{k}:
      {==}
    case Bk.Term.Mat{k, h, m}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      {==}

# Canon.var is its own canonical form
def canon.var.dd(b: Bool, +d: Nat) -> {C.Canon.var(b, d, d) == d : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def canon.var.idem(lt: Bool, +i: Nat, +d: Nat, e: {Nat.is_lt(i, d) == lt : Bool}) ->
  {C.Canon.var(Nat.is_lt(C.Canon.var(lt, i, d), d), C.Canon.var(lt, i, d), d) == C.Canon.var(lt, i, d) : Nat}:
  match lt:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(i, d), True{}, e) : {C.Canon.var(_, i, d) == i : Nat}
      {==}
    case False{}:
      canon.var.dd(Nat.is_lt(d, d), d)

def C.canon.idem(t, d):
  match t:
    case Bk.Term.Var{+i}:
      Equal.cong(Nat, Bk.Term, n => Bk.Term.Var{n}, C.Canon.var(Nat.is_lt(C.Canon.var(Nat.is_lt(i, d), i, d), d), C.Canon.var(Nat.is_lt(i, d), i, d), d),
        C.Canon.var(Nat.is_lt(i, d), i, d), canon.var.idem(Nat.is_lt(i, d), i, d, {==}))
    case Bk.Term.Ref{k}:
      {==}
    case Bk.Term.Ann{x, T}:
      %C.canon.idem(x, d) : {Bk.Term.Ann{C.Canon.term(C.Canon.term(x, d), d), C.Canon.term(C.Canon.term(T, d), d)} == Bk.Term.Ann{_, C.Canon.term(T, d)} : Bk.Term}
      %C.canon.idem(T, d) : {Bk.Term.Ann{C.Canon.term(C.Canon.term(x, d), d), C.Canon.term(C.Canon.term(T, d), d)} == Bk.Term.Ann{C.Canon.term(C.Canon.term(x, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Let{q, v, f}:
      %C.canon.idem(v, d) : {Bk.Term.Let{q, C.Canon.term(C.Canon.term(v, d), d), C.Canon.term(C.Canon.term(f, 1n+d), 1n+d)} == Bk.Term.Let{q, _, C.Canon.term(f, 1n+d)} : Bk.Term}
      %C.canon.idem(f, 1n+d) : {Bk.Term.Let{q, C.Canon.term(C.Canon.term(v, d), d), C.Canon.term(C.Canon.term(f, 1n+d), 1n+d)} == Bk.Term.Let{q, C.Canon.term(C.Canon.term(v, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{q}:
      %C.canon.idem(q, d) : {Bk.Term.Typ{C.Canon.term(C.Canon.term(q, d), d)} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{a, b}:
      %C.canon.idem(a, d) : {Bk.Term.Min{C.Canon.term(C.Canon.term(a, d), d), C.Canon.term(C.Canon.term(b, d), d)} == Bk.Term.Min{_, C.Canon.term(b, d)} : Bk.Term}
      %C.canon.idem(b, d) : {Bk.Term.Min{C.Canon.term(C.Canon.term(a, d), d), C.Canon.term(C.Canon.term(b, d), d)} == Bk.Term.Min{C.Canon.term(C.Canon.term(a, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.All{q, A, B}:
      %C.canon.idem(A, d) : {Bk.Term.All{q, C.Canon.term(C.Canon.term(A, d), d), C.Canon.term(C.Canon.term(B, 1n+d), 1n+d)} == Bk.Term.All{q, _, C.Canon.term(B, 1n+d)} : Bk.Term}
      %C.canon.idem(B, 1n+d) : {Bk.Term.All{q, C.Canon.term(C.Canon.term(A, d), d), C.Canon.term(C.Canon.term(B, 1n+d), 1n+d)} == Bk.Term.All{q, C.Canon.term(C.Canon.term(A, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, f}:
      %C.canon.idem(f, 1n+d) : {Bk.Term.Lam{q, C.Canon.term(C.Canon.term(f, 1n+d), 1n+d)} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{q, f, x}:
      %C.canon.idem(f, d) : {Bk.Term.App{q, C.Canon.term(C.Canon.term(f, d), d), C.Canon.term(C.Canon.term(x, d), d)} == Bk.Term.App{q, _, C.Canon.term(x, d)} : Bk.Term}
      %C.canon.idem(x, d) : {Bk.Term.App{q, C.Canon.term(C.Canon.term(f, d), d), C.Canon.term(C.Canon.term(x, d), d)} == Bk.Term.App{q, C.Canon.term(C.Canon.term(f, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, A, B}:
      %C.canon.idem(A, d) : {Bk.Term.Sig{q, C.Canon.term(C.Canon.term(A, d), d), C.Canon.term(C.Canon.term(B, 1n+d), 1n+d)} == Bk.Term.Sig{q, _, C.Canon.term(B, 1n+d)} : Bk.Term}
      %C.canon.idem(B, 1n+d) : {Bk.Term.Sig{q, C.Canon.term(C.Canon.term(A, d), d), C.Canon.term(C.Canon.term(B, 1n+d), 1n+d)} == Bk.Term.Sig{q, C.Canon.term(C.Canon.term(A, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, a, b}:
      %C.canon.idem(a, d) : {Bk.Term.Tup{q, C.Canon.term(C.Canon.term(a, d), d), C.Canon.term(C.Canon.term(b, d), d)} == Bk.Term.Tup{q, _, C.Canon.term(b, d)} : Bk.Term}
      %C.canon.idem(b, d) : {Bk.Term.Tup{q, C.Canon.term(C.Canon.term(a, d), d), C.Canon.term(C.Canon.term(b, d), d)} == Bk.Term.Tup{q, C.Canon.term(C.Canon.term(a, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{h}:
      %C.canon.idem(h, d) : {Bk.Term.Prj{C.Canon.term(C.Canon.term(h, d), d)} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{ks}:
      {==}
    case Bk.Term.Lab{k}:
      {==}
    case Bk.Term.Mat{k, h, m}:
      %C.canon.idem(h, d) : {Bk.Term.Mat{k, C.Canon.term(C.Canon.term(h, d), d), C.Canon.term(C.Canon.term(m, d), d)} == Bk.Term.Mat{k, _, C.Canon.term(m, d)} : Bk.Term}
      %C.canon.idem(m, d) : {Bk.Term.Mat{k, C.Canon.term(C.Canon.term(h, d), d), C.Canon.term(C.Canon.term(m, d), d)} == Bk.Term.Mat{k, C.Canon.term(C.Canon.term(h, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      %C.canon.idem(a, d) : {Bk.Term.Eql{C.Canon.term(C.Canon.term(a, d), d), C.Canon.term(C.Canon.term(b, d), d), C.Canon.term(C.Canon.term(T, d), d)} == Bk.Term.Eql{_, C.Canon.term(b, d), C.Canon.term(T, d)} : Bk.Term}
      %C.canon.idem(b, d) : {Bk.Term.Eql{C.Canon.term(C.Canon.term(a, d), d), C.Canon.term(C.Canon.term(b, d), d), C.Canon.term(C.Canon.term(T, d), d)} == Bk.Term.Eql{C.Canon.term(C.Canon.term(a, d), d), _, C.Canon.term(T, d)} : Bk.Term}
      %C.canon.idem(T, d) : {Bk.Term.Eql{C.Canon.term(C.Canon.term(a, d), d), C.Canon.term(C.Canon.term(b, d), d), C.Canon.term(C.Canon.term(T, d), d)} == Bk.Term.Eql{C.Canon.term(C.Canon.term(a, d), d), C.Canon.term(C.Canon.term(b, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      %C.canon.idem(e, d) : {Bk.Term.Rwt{C.Canon.term(C.Canon.term(e, d), d), C.Canon.term(C.Canon.term(P, 2n+d), 2n+d), C.Canon.term(C.Canon.term(f, d), d)} == Bk.Term.Rwt{_, C.Canon.term(P, 2n+d), C.Canon.term(f, d)} : Bk.Term}
      %C.canon.idem(P, 2n+d) : {Bk.Term.Rwt{C.Canon.term(C.Canon.term(e, d), d), C.Canon.term(C.Canon.term(P, 2n+d), 2n+d), C.Canon.term(C.Canon.term(f, d), d)} == Bk.Term.Rwt{C.Canon.term(C.Canon.term(e, d), d), _, C.Canon.term(f, d)} : Bk.Term}
      %C.canon.idem(f, d) : {Bk.Term.Rwt{C.Canon.term(C.Canon.term(e, d), d), C.Canon.term(C.Canon.term(P, 2n+d), 2n+d), C.Canon.term(C.Canon.term(f, d), d)} == Bk.Term.Rwt{C.Canon.term(C.Canon.term(e, d), d), C.Canon.term(C.Canon.term(P, 2n+d), 2n+d), _} : Bk.Term}
      {==}

# Nat arithmetic helpers
# ----------------------

def canon.nat.add_zero(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 0n), p, canon.nat.add_zero(p))

def canon.nat.add_succ(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, 1n+b), 1n+Nat.add(p, b), canon.nat.add_succ(p, b))

def canon.nat.add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, canon.nat.add_zero(b))
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, n => 1n+n, Nat.add(p, b), Nat.add(b, p), canon.nat.add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), canon.nat.add_succ(b, p)))

def canon.nat.sub_add(+k: Nat, +j: Nat) -> {Nat.sub(Nat.add(k, j), k) == j : Nat}:
  match k:
    case 0n:
      match j:
        case 0n:
          {==}
        case 1n+jp:
          {==}
    case 1n+p:
      canon.nat.sub_add(p, j)

def canon.nat.lt_self(+d: Nat) -> {Nat.is_lt(d, d) == False{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+p:
      canon.nat.lt_self(p)

def canon.nat.lt_zero(+a: Nat) -> {Nat.is_lt(a, 0n) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def canon.nat.lt_add_self(+k: Nat, +j: Nat) -> {Nat.is_lt(Nat.add(k, j), k) == False{} : Bool}:
  match k:
    case 0n:
      canon.nat.lt_zero(j)
    case 1n+p:
      canon.nat.lt_add_self(p, j)

def canon.nat.lt_add_self_r(+m: Nat, +d: Nat) -> {Nat.is_lt(Nat.add(m, d), d) == False{} : Bool}:
  %Equal.sym(Nat, Nat.add(m, d), Nat.add(d, m), canon.nat.add_comm(m, d)) :
    {Nat.is_lt(_, d) == False{} : Bool}
  canon.nat.lt_add_self(d, m)

def canon.nat.lt_add_r(+a: Nat, +b: Nat, +k: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, Nat.add(b, k)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      canon.ff({Nat.is_lt(0n, k) == True{} : Bool}, h)
    case 0n 1n+bp:
      {==}
    case 1n+ap 0n:
      canon.ff({Nat.is_lt(1n+ap, k) == True{} : Bool}, h)
    case 1n+ap 1n+bp:
      canon.nat.lt_add_r(ap, bp, k, h)

def canon.nat.lt_add_both(+a: Nat, +b: Nat, +k: Nat) ->
  {Nat.is_lt(Nat.add(a, k), Nat.add(b, k)) == Nat.is_lt(a, b) : Bool}:
  match k:
    case 0n:
      %Equal.sym(Nat, Nat.add(a, 0n), a, canon.nat.add_zero(a)) :
        {Nat.is_lt(_, Nat.add(b, 0n)) == Nat.is_lt(a, b) : Bool}
      %Equal.sym(Nat, Nat.add(b, 0n), b, canon.nat.add_zero(b)) :
        {Nat.is_lt(a, _) == Nat.is_lt(a, b) : Bool}
      {==}
    case 1n+kp:
      %Equal.sym(Nat, Nat.add(a, 1n+kp), 1n+Nat.add(a, kp), canon.nat.add_succ(a, kp)) :
        {Nat.is_lt(_, Nat.add(b, 1n+kp)) == Nat.is_lt(a, b) : Bool}
      %Equal.sym(Nat, Nat.add(b, 1n+kp), 1n+Nat.add(b, kp), canon.nat.add_succ(b, kp)) :
        {Nat.is_lt(1n+Nat.add(a, kp), _) == Nat.is_lt(a, b) : Bool}
      canon.nat.lt_add_both(a, b, kp)

def canon.nat.lt_sub_f(+x: Nat, +d: Nat, +m: Nat, h: {Nat.is_lt(x, Nat.add(d, m)) == False{} : Bool}) ->
  {Nat.is_lt(Nat.sub(x, d), m) == False{} : Bool}:
  match x d:
    case 0n 0n:
      h
    case 1n+xp 0n:
      h
    case 0n 1n+dp:
      canon.ff({Nat.is_lt(0n, m) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+xp 1n+dp:
      canon.nat.lt_sub_f(xp, dp, m, h)

def canon.nat.lt_ge_f(+x: Nat, +d: Nat, +m: Nat, h: {Nat.is_lt(x, Nat.add(d, m)) == False{} : Bool}) ->
  {Nat.is_lt(x, d) == False{} : Bool}:
  match x d:
    case y 0n:
      canon.nat.lt_zero(y)
    case 0n 1n+dp:
      canon.ff({True{} == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+xp 1n+dp:
      canon.nat.lt_ge_f(xp, dp, m, h)

def canon.nat.ge_le_add(+m: Nat, +n: Nat, +i: Nat, hn: {Nat.is_le(m, n) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(i, n), m) == False{} : Bool}:
  match m n:
    case 0n y:
      canon.nat.lt_zero(Nat.add(i, y))
    case 1n+mp 0n:
      canon.ff({Nat.is_lt(Nat.add(i, 0n), 1n+mp) == False{} : Bool}, hn)
    case 1n+mp 1n+np:
      %Equal.sym(Nat, Nat.add(i, 1n+np), 1n+Nat.add(i, np), canon.nat.add_succ(i, np)) :
        {Nat.is_lt(_, 1n+mp) == False{} : Bool}
      canon.nat.ge_le_add(mp, np, i, hn)

def canon.nat.ge_add_le(+i: Nat, +d: Nat, +n: Nat, +m: Nat,
  hi: {Nat.is_lt(i, d) == False{} : Bool}, hn: {Nat.is_le(m, n) == True{} : Bool}) ->
  {Nat.is_lt(Nat.add(i, n), Nat.add(d, m)) == False{} : Bool}:
  match i d:
    case x 0n:
      canon.nat.ge_le_add(m, n, x, hn)
    case 0n 1n+dp:
      canon.ff({Nat.is_lt(n, 1n+Nat.add(dp, m)) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, hi))
    case 1n+ip 1n+dp:
      canon.nat.ge_add_le(ip, dp, n, m, hi, hn)

# Start term is canonical
# -----------------------

def canon.bit(+b: Bool) -> {C.Canon.term(Pg.Program.bit(b), 0n) == Pg.Program.bit(b) : Bk.Term}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def canon.word(+n: Nat, +w: Word(n)) -> {C.Canon.term(Pg.Program.word(n, w), 0n) == Pg.Program.word(n, w) : Bk.Term}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{+b, +t}:
          %canon.bit(b) :
            {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()},
              Bk.Term.Tup{Bk.Quan.Q1{}, C.Canon.term(Pg.Program.bit(b), 0n),
                Bk.Term.Tup{Bk.Quan.Q1{}, C.Canon.term(Pg.Program.word(p, t), 0n), Bk.Term.Lab{Pg.Program.name.unit()}}}} ==
             Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()},
              Bk.Term.Tup{Bk.Quan.Q1{}, _,
                Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.word(p, t), Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}
          %canon.word(p, t) :
            {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()},
              Bk.Term.Tup{Bk.Quan.Q1{}, C.Canon.term(Pg.Program.bit(b), 0n),
                Bk.Term.Tup{Bk.Quan.Q1{}, C.Canon.term(Pg.Program.word(p, t), 0n), Bk.Term.Lab{Pg.Program.name.unit()}}}} ==
             Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wcon()},
              Bk.Term.Tup{Bk.Quan.Q1{}, C.Canon.term(Pg.Program.bit(b), 0n),
                Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}
          {==}

def canon.bytes(+i: List<&2, Word(8n)>) -> {C.Canon.term(Pg.Program.bytes(i), 0n) == Pg.Program.bytes(i) : Bk.Term}:
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %canon.word(8n, b) :
        {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()},
          Bk.Term.Tup{Bk.Quan.Q1{}, C.Canon.term(Pg.Program.word(8n, b), 0n),
            Bk.Term.Tup{Bk.Quan.Q1{}, C.Canon.term(Pg.Program.bytes(rest), 0n), Bk.Term.Lab{Pg.Program.name.unit()}}}} ==
         Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()},
          Bk.Term.Tup{Bk.Quan.Q1{}, _,
            Bk.Term.Tup{Bk.Quan.Q1{}, Pg.Program.bytes(rest), Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}
      %canon.bytes(rest) :
        {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()},
          Bk.Term.Tup{Bk.Quan.Q1{}, C.Canon.term(Pg.Program.word(8n, b), 0n),
            Bk.Term.Tup{Bk.Quan.Q1{}, C.Canon.term(Pg.Program.bytes(rest), 0n), Bk.Term.Lab{Pg.Program.name.unit()}}}} ==
         Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.con()},
          Bk.Term.Tup{Bk.Quan.Q1{}, C.Canon.term(Pg.Program.word(8n, b), 0n),
            Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Lab{Pg.Program.name.unit()}}}} : Bk.Term}
      {==}

def C.canon.start(i):
  %Equal.sym(Bk.Term, C.Canon.term(Pg.Program.bytes(i), 0n), Pg.Program.bytes(i), canon.bytes(i)) :
    {C.Term.is_eq(Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pg.Program.name.main()}, _}, Pg.Program.start(i)) == True{} : Bool}
  C.term.is_eq_refl(Pg.Program.start(i))

# Subst, shift and lift
# ---------------------

def canon.env_sub.free(+es: List<&2, Bk.Term>, +j: Nat,
  h: {Nat.is_lt(j, List.length(&2, Bk.Term, es)) == False{} : Bool}) ->
  {El.Env.sub(es, j) == Bk.Term.Var{Nat.sub(j, List.length(&2, Bk.Term, es))} : Bk.Term}:
  match es:
    case Nil{}:
      match j:
        case 0n:
          {==}
        case 1n+jp:
          {==}
    case Con{hd, rest}:
      match j:
        case 0n:
          canon.ff({hd == Bk.Term.Var{0n} : Bk.Term},
            Equal.sym(Bool, True{}, False{}, h))
        case 1n+jp:
          canon.env_sub.free(rest, jp, h)

def canon.lift.free(+es: List<&2, Bk.Term>, +d: Nat, +x: Nat,
  +hx: {Nat.is_lt(x, Nat.add(d, List.length(&2, Bk.Term, es))) == False{} : Bool}) ->
  {C.Canon.term(El.Term.lift(es, d, x), d) == Bk.Term.Var{d} : Bk.Term}:
  match d:
    case 0n:
      %Equal.sym(Bk.Term, El.Env.sub(es, x), Bk.Term.Var{Nat.sub(x, List.length(&2, Bk.Term, es))},
        canon.env_sub.free(es, x, hx)) :
        {C.Canon.term(_, 0n) == Bk.Term.Var{0n} : Bk.Term}
      %Equal.sym(Bool, Nat.is_lt(Nat.sub(x, List.length(&2, Bk.Term, es)), 0n), False{},
        canon.nat.lt_zero(Nat.sub(x, List.length(&2, Bk.Term, es)))) :
        {Bk.Term.Var{C.Canon.var(_, Nat.sub(x, List.length(&2, Bk.Term, es)), 0n)} == Bk.Term.Var{0n} : Bk.Term}
      {==}
    case 1n+p:
      %Equal.sym(Bool, Nat.is_lt(x, 1n+p), False{},
        canon.nat.lt_ge_f(x, 1n+p, List.length(&2, Bk.Term, es), hx)) :
        {C.Canon.term(El.Term.lift.at(_, x, El.Term.shift(El.Env.sub(es, Nat.sub(x, 1n+p)), 1n+p, 0n)), 1n+p) == Bk.Term.Var{1n+p} : Bk.Term}
      %Equal.sym(Bk.Term, El.Env.sub(es, Nat.sub(x, 1n+p)),
        Bk.Term.Var{Nat.sub(Nat.sub(x, 1n+p), List.length(&2, Bk.Term, es))},
        canon.env_sub.free(es, Nat.sub(x, 1n+p), canon.nat.lt_sub_f(x, 1n+p, List.length(&2, Bk.Term, es), hx))) :
        {C.Canon.term(El.Term.shift(_, 1n+p, 0n), 1n+p) == Bk.Term.Var{1n+p} : Bk.Term}
      %Equal.sym(Bool, Nat.is_lt(Nat.sub(Nat.sub(x, 1n+p), List.length(&2, Bk.Term, es)), 0n), False{},
        canon.nat.lt_zero(Nat.sub(Nat.sub(x, 1n+p), List.length(&2, Bk.Term, es)))) :
        {C.Canon.term(Bk.Term.Var{El.Term.shift.at(_, Nat.sub(Nat.sub(x, 1n+p), List.length(&2, Bk.Term, es)), 1n+p)}, 1n+p) == Bk.Term.Var{1n+p} : Bk.Term}
      %Equal.sym(Bool, Nat.is_lt(Nat.add(Nat.sub(Nat.sub(x, 1n+p), List.length(&2, Bk.Term, es)), 1n+p), 1n+p), False{},
        canon.nat.lt_add_self_r(Nat.sub(Nat.sub(x, 1n+p), List.length(&2, Bk.Term, es)), 1n+p)) :
        {Bk.Term.Var{C.Canon.var(_, Nat.add(Nat.sub(Nat.sub(x, 1n+p), List.length(&2, Bk.Term, es)), 1n+p), 1n+p)} == Bk.Term.Var{1n+p} : Bk.Term}
      {==}

def canon.subst.var(lt: Bool, +es: List<&2, Bk.Term>, +d: Nat, +i: Nat,
  e: {Nat.is_lt(i, Nat.add(d, List.length(&2, Bk.Term, es))) == lt : Bool}) ->
  {C.Canon.term(El.Term.lift(es, d, C.Canon.var(lt, i, Nat.add(d, List.length(&2, Bk.Term, es)))), d) ==
    C.Canon.term(El.Term.lift(es, d, i), d) : Bk.Term}:
  match lt:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bk.Term,
        C.Canon.term(El.Term.lift(es, d, Nat.add(d, List.length(&2, Bk.Term, es))), d),
        Bk.Term.Var{d},
        C.Canon.term(El.Term.lift(es, d, i), d),
        canon.lift.free(es, d, Nat.add(d, List.length(&2, Bk.Term, es)), canon.nat.lt_self(Nat.add(d, List.length(&2, Bk.Term, es)))),
        Equal.sym(Bk.Term, C.Canon.term(El.Term.lift(es, d, i), d), Bk.Term.Var{d}, canon.lift.free(es, d, i, e)))

def C.canon.subst(t, es, d):
  match t:
    case Bk.Term.Var{+i}:
      canon.subst.var(Nat.is_lt(i, Nat.add(d, List.length(&2, Bk.Term, es))), es, d, i, {==})
    case Bk.Term.Ref{k}:
      {==}
    case Bk.Term.Ann{x, T}:
      %C.canon.subst(x, es, d) :
        {Bk.Term.Ann{C.Canon.term(El.Term.subst(C.Canon.term(x, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(T, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Ann{_, C.Canon.term(El.Term.subst(T, es, d), d)} : Bk.Term}
      %C.canon.subst(T, es, d) :
        {Bk.Term.Ann{C.Canon.term(El.Term.subst(C.Canon.term(x, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(T, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Ann{C.Canon.term(El.Term.subst(C.Canon.term(x, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Let{q, v, f}:
      %C.canon.subst(v, es, d) :
        {Bk.Term.Let{q, C.Canon.term(El.Term.subst(C.Canon.term(v, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(f, 1n+Nat.add(d, List.length(&2, Bk.Term, es))), es, 1n+d), 1n+d)} ==
         Bk.Term.Let{q, _, C.Canon.term(El.Term.subst(f, es, 1n+d), 1n+d)} : Bk.Term}
      %C.canon.subst(f, es, 1n+d) :
        {Bk.Term.Let{q, C.Canon.term(El.Term.subst(C.Canon.term(v, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(f, 1n+Nat.add(d, List.length(&2, Bk.Term, es))), es, 1n+d), 1n+d)} ==
         Bk.Term.Let{q, C.Canon.term(El.Term.subst(C.Canon.term(v, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{q}:
      %C.canon.subst(q, es, d) :
        {Bk.Term.Typ{C.Canon.term(El.Term.subst(C.Canon.term(q, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{a, b}:
      %C.canon.subst(a, es, d) :
        {Bk.Term.Min{C.Canon.term(El.Term.subst(C.Canon.term(a, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(b, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Min{_, C.Canon.term(El.Term.subst(b, es, d), d)} : Bk.Term}
      %C.canon.subst(b, es, d) :
        {Bk.Term.Min{C.Canon.term(El.Term.subst(C.Canon.term(a, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(b, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Min{C.Canon.term(El.Term.subst(C.Canon.term(a, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.All{q, A, B}:
      %C.canon.subst(A, es, d) :
        {Bk.Term.All{q, C.Canon.term(El.Term.subst(C.Canon.term(A, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(B, 1n+Nat.add(d, List.length(&2, Bk.Term, es))), es, 1n+d), 1n+d)} ==
         Bk.Term.All{q, _, C.Canon.term(El.Term.subst(B, es, 1n+d), 1n+d)} : Bk.Term}
      %C.canon.subst(B, es, 1n+d) :
        {Bk.Term.All{q, C.Canon.term(El.Term.subst(C.Canon.term(A, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(B, 1n+Nat.add(d, List.length(&2, Bk.Term, es))), es, 1n+d), 1n+d)} ==
         Bk.Term.All{q, C.Canon.term(El.Term.subst(C.Canon.term(A, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, f}:
      %C.canon.subst(f, es, 1n+d) :
        {Bk.Term.Lam{q, C.Canon.term(El.Term.subst(C.Canon.term(f, 1n+Nat.add(d, List.length(&2, Bk.Term, es))), es, 1n+d), 1n+d)} ==
         Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{q, f, x}:
      %C.canon.subst(f, es, d) :
        {Bk.Term.App{q, C.Canon.term(El.Term.subst(C.Canon.term(f, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(x, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.App{q, _, C.Canon.term(El.Term.subst(x, es, d), d)} : Bk.Term}
      %C.canon.subst(x, es, d) :
        {Bk.Term.App{q, C.Canon.term(El.Term.subst(C.Canon.term(f, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(x, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.App{q, C.Canon.term(El.Term.subst(C.Canon.term(f, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, A, B}:
      %C.canon.subst(A, es, d) :
        {Bk.Term.Sig{q, C.Canon.term(El.Term.subst(C.Canon.term(A, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(B, 1n+Nat.add(d, List.length(&2, Bk.Term, es))), es, 1n+d), 1n+d)} ==
         Bk.Term.Sig{q, _, C.Canon.term(El.Term.subst(B, es, 1n+d), 1n+d)} : Bk.Term}
      %C.canon.subst(B, es, 1n+d) :
        {Bk.Term.Sig{q, C.Canon.term(El.Term.subst(C.Canon.term(A, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(B, 1n+Nat.add(d, List.length(&2, Bk.Term, es))), es, 1n+d), 1n+d)} ==
         Bk.Term.Sig{q, C.Canon.term(El.Term.subst(C.Canon.term(A, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, a, b}:
      %C.canon.subst(a, es, d) :
        {Bk.Term.Tup{q, C.Canon.term(El.Term.subst(C.Canon.term(a, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(b, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Tup{q, _, C.Canon.term(El.Term.subst(b, es, d), d)} : Bk.Term}
      %C.canon.subst(b, es, d) :
        {Bk.Term.Tup{q, C.Canon.term(El.Term.subst(C.Canon.term(a, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(b, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Tup{q, C.Canon.term(El.Term.subst(C.Canon.term(a, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{h}:
      %C.canon.subst(h, es, d) :
        {Bk.Term.Prj{C.Canon.term(El.Term.subst(C.Canon.term(h, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{ks}:
      {==}
    case Bk.Term.Lab{k}:
      {==}
    case Bk.Term.Mat{k, h, m}:
      %C.canon.subst(h, es, d) :
        {Bk.Term.Mat{k, C.Canon.term(El.Term.subst(C.Canon.term(h, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(m, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Mat{k, _, C.Canon.term(El.Term.subst(m, es, d), d)} : Bk.Term}
      %C.canon.subst(m, es, d) :
        {Bk.Term.Mat{k, C.Canon.term(El.Term.subst(C.Canon.term(h, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(m, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Mat{k, C.Canon.term(El.Term.subst(C.Canon.term(h, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      %C.canon.subst(a, es, d) :
        {Bk.Term.Eql{C.Canon.term(El.Term.subst(C.Canon.term(a, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(b, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(T, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Eql{_, C.Canon.term(El.Term.subst(b, es, d), d), C.Canon.term(El.Term.subst(T, es, d), d)} : Bk.Term}
      %C.canon.subst(b, es, d) :
        {Bk.Term.Eql{C.Canon.term(El.Term.subst(C.Canon.term(a, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(b, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(T, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Eql{C.Canon.term(El.Term.subst(C.Canon.term(a, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d), _,
          C.Canon.term(El.Term.subst(T, es, d), d)} : Bk.Term}
      %C.canon.subst(T, es, d) :
        {Bk.Term.Eql{C.Canon.term(El.Term.subst(C.Canon.term(a, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(b, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(T, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Eql{C.Canon.term(El.Term.subst(C.Canon.term(a, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(b, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      %C.canon.subst(e, es, d) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.subst(C.Canon.term(e, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(P, 2n+Nat.add(d, List.length(&2, Bk.Term, es))), es, 2n+d), 2n+d),
          C.Canon.term(El.Term.subst(C.Canon.term(f, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Rwt{_, C.Canon.term(El.Term.subst(P, es, 2n+d), 2n+d), C.Canon.term(El.Term.subst(f, es, d), d)} : Bk.Term}
      %C.canon.subst(P, es, 2n+d) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.subst(C.Canon.term(e, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(P, 2n+Nat.add(d, List.length(&2, Bk.Term, es))), es, 2n+d), 2n+d),
          C.Canon.term(El.Term.subst(C.Canon.term(f, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Rwt{C.Canon.term(El.Term.subst(C.Canon.term(e, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d), _,
          C.Canon.term(El.Term.subst(f, es, d), d)} : Bk.Term}
      %C.canon.subst(f, es, d) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.subst(C.Canon.term(e, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(P, 2n+Nat.add(d, List.length(&2, Bk.Term, es))), es, 2n+d), 2n+d),
          C.Canon.term(El.Term.subst(C.Canon.term(f, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d)} ==
         Bk.Term.Rwt{C.Canon.term(El.Term.subst(C.Canon.term(e, Nat.add(d, List.length(&2, Bk.Term, es))), es, d), d),
          C.Canon.term(El.Term.subst(C.Canon.term(P, 2n+Nat.add(d, List.length(&2, Bk.Term, es))), es, 2n+d), 2n+d), _} : Bk.Term}
      {==}

def canon.subst_shift.var(lt: Bool, +es: List<&2, Bk.Term>, +n: Nat, +d: Nat, +i: Nat,
  +e: {Nat.is_lt(i, d) == lt : Bool},
  +hn: {Nat.is_le(List.length(&2, Bk.Term, es), n) == True{} : Bool}) ->
  {C.Canon.term(El.Term.lift(es, d, El.Term.shift.at(lt, i, n)), d) == Bk.Term.Var{C.Canon.var(lt, i, d)} : Bk.Term}:
  match lt:
    case True{}:
      match d:
        case 0n:
          canon.ff({C.Canon.term(El.Term.lift(es, 0n, i), 0n) == Bk.Term.Var{i} : Bk.Term},
            Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{},
              Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, canon.nat.lt_zero(i)), e))
        case 1n+p:
          %Equal.sym(Bool, Nat.is_lt(i, 1n+p), True{}, e) :
            {C.Canon.term(El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(es, Nat.sub(i, 1n+p)), 1n+p, 0n)), 1n+p) == Bk.Term.Var{i} : Bk.Term}
          %Equal.sym(Bool, Nat.is_lt(i, 1n+p), True{}, e) :
            {Bk.Term.Var{C.Canon.var(_, i, 1n+p)} == Bk.Term.Var{i} : Bk.Term}
          {==}
    case False{}:
      canon.lift.free(es, d, Nat.add(i, n), canon.nat.ge_add_le(i, d, n, List.length(&2, Bk.Term, es), e, hn))

def canon.subst_shift(+t: Bk.Term, +es: List<&2, Bk.Term>, +n: Nat, +d: Nat,
  +hn: {Nat.is_le(List.length(&2, Bk.Term, es), n) == True{} : Bool}) ->
  {C.Canon.term(El.Term.subst(El.Term.shift(t, n, d), es, d), d) == C.Canon.term(t, d) : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      canon.subst_shift.var(Nat.is_lt(i, d), es, n, d, i, {==}, hn)
    case Bk.Term.Ref{k}:
      {==}
    case Bk.Term.Ann{x, T}:
      %canon.subst_shift(x, es, n, d, hn) :
        {Bk.Term.Ann{C.Canon.term(El.Term.subst(El.Term.shift(x, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(T, n, d), es, d), d)} ==
         Bk.Term.Ann{_, C.Canon.term(T, d)} : Bk.Term}
      %canon.subst_shift(T, es, n, d, hn) :
        {Bk.Term.Ann{C.Canon.term(El.Term.subst(El.Term.shift(x, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(T, n, d), es, d), d)} ==
         Bk.Term.Ann{C.Canon.term(El.Term.subst(El.Term.shift(x, n, d), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Let{q, v, f}:
      %canon.subst_shift(v, es, n, d, hn) :
        {Bk.Term.Let{q, C.Canon.term(El.Term.subst(El.Term.shift(v, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(f, n, 1n+d), es, 1n+d), 1n+d)} ==
         Bk.Term.Let{q, _, C.Canon.term(f, 1n+d)} : Bk.Term}
      %canon.subst_shift(f, es, n, 1n+d, hn) :
        {Bk.Term.Let{q, C.Canon.term(El.Term.subst(El.Term.shift(v, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(f, n, 1n+d), es, 1n+d), 1n+d)} ==
         Bk.Term.Let{q, C.Canon.term(El.Term.subst(El.Term.shift(v, n, d), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{q}:
      %canon.subst_shift(q, es, n, d, hn) :
        {Bk.Term.Typ{C.Canon.term(El.Term.subst(El.Term.shift(q, n, d), es, d), d)} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{a, b}:
      %canon.subst_shift(a, es, n, d, hn) :
        {Bk.Term.Min{C.Canon.term(El.Term.subst(El.Term.shift(a, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(b, n, d), es, d), d)} ==
         Bk.Term.Min{_, C.Canon.term(b, d)} : Bk.Term}
      %canon.subst_shift(b, es, n, d, hn) :
        {Bk.Term.Min{C.Canon.term(El.Term.subst(El.Term.shift(a, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(b, n, d), es, d), d)} ==
         Bk.Term.Min{C.Canon.term(El.Term.subst(El.Term.shift(a, n, d), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.All{q, A, B}:
      %canon.subst_shift(A, es, n, d, hn) :
        {Bk.Term.All{q, C.Canon.term(El.Term.subst(El.Term.shift(A, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(B, n, 1n+d), es, 1n+d), 1n+d)} ==
         Bk.Term.All{q, _, C.Canon.term(B, 1n+d)} : Bk.Term}
      %canon.subst_shift(B, es, n, 1n+d, hn) :
        {Bk.Term.All{q, C.Canon.term(El.Term.subst(El.Term.shift(A, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(B, n, 1n+d), es, 1n+d), 1n+d)} ==
         Bk.Term.All{q, C.Canon.term(El.Term.subst(El.Term.shift(A, n, d), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, f}:
      %canon.subst_shift(f, es, n, 1n+d, hn) :
        {Bk.Term.Lam{q, C.Canon.term(El.Term.subst(El.Term.shift(f, n, 1n+d), es, 1n+d), 1n+d)} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{q, f, x}:
      %canon.subst_shift(f, es, n, d, hn) :
        {Bk.Term.App{q, C.Canon.term(El.Term.subst(El.Term.shift(f, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(x, n, d), es, d), d)} ==
         Bk.Term.App{q, _, C.Canon.term(x, d)} : Bk.Term}
      %canon.subst_shift(x, es, n, d, hn) :
        {Bk.Term.App{q, C.Canon.term(El.Term.subst(El.Term.shift(f, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(x, n, d), es, d), d)} ==
         Bk.Term.App{q, C.Canon.term(El.Term.subst(El.Term.shift(f, n, d), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, A, B}:
      %canon.subst_shift(A, es, n, d, hn) :
        {Bk.Term.Sig{q, C.Canon.term(El.Term.subst(El.Term.shift(A, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(B, n, 1n+d), es, 1n+d), 1n+d)} ==
         Bk.Term.Sig{q, _, C.Canon.term(B, 1n+d)} : Bk.Term}
      %canon.subst_shift(B, es, n, 1n+d, hn) :
        {Bk.Term.Sig{q, C.Canon.term(El.Term.subst(El.Term.shift(A, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(B, n, 1n+d), es, 1n+d), 1n+d)} ==
         Bk.Term.Sig{q, C.Canon.term(El.Term.subst(El.Term.shift(A, n, d), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, a, b}:
      %canon.subst_shift(a, es, n, d, hn) :
        {Bk.Term.Tup{q, C.Canon.term(El.Term.subst(El.Term.shift(a, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(b, n, d), es, d), d)} ==
         Bk.Term.Tup{q, _, C.Canon.term(b, d)} : Bk.Term}
      %canon.subst_shift(b, es, n, d, hn) :
        {Bk.Term.Tup{q, C.Canon.term(El.Term.subst(El.Term.shift(a, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(b, n, d), es, d), d)} ==
         Bk.Term.Tup{q, C.Canon.term(El.Term.subst(El.Term.shift(a, n, d), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{h}:
      %canon.subst_shift(h, es, n, d, hn) :
        {Bk.Term.Prj{C.Canon.term(El.Term.subst(El.Term.shift(h, n, d), es, d), d)} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{ks}:
      {==}
    case Bk.Term.Lab{k}:
      {==}
    case Bk.Term.Mat{k, h, m}:
      %canon.subst_shift(h, es, n, d, hn) :
        {Bk.Term.Mat{k, C.Canon.term(El.Term.subst(El.Term.shift(h, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(m, n, d), es, d), d)} ==
         Bk.Term.Mat{k, _, C.Canon.term(m, d)} : Bk.Term}
      %canon.subst_shift(m, es, n, d, hn) :
        {Bk.Term.Mat{k, C.Canon.term(El.Term.subst(El.Term.shift(h, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(m, n, d), es, d), d)} ==
         Bk.Term.Mat{k, C.Canon.term(El.Term.subst(El.Term.shift(h, n, d), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      %canon.subst_shift(a, es, n, d, hn) :
        {Bk.Term.Eql{C.Canon.term(El.Term.subst(El.Term.shift(a, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(b, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(T, n, d), es, d), d)} ==
         Bk.Term.Eql{_, C.Canon.term(b, d), C.Canon.term(T, d)} : Bk.Term}
      %canon.subst_shift(b, es, n, d, hn) :
        {Bk.Term.Eql{C.Canon.term(El.Term.subst(El.Term.shift(a, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(b, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(T, n, d), es, d), d)} ==
         Bk.Term.Eql{C.Canon.term(El.Term.subst(El.Term.shift(a, n, d), es, d), d), _, C.Canon.term(T, d)} : Bk.Term}
      %canon.subst_shift(T, es, n, d, hn) :
        {Bk.Term.Eql{C.Canon.term(El.Term.subst(El.Term.shift(a, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(b, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(T, n, d), es, d), d)} ==
         Bk.Term.Eql{C.Canon.term(El.Term.subst(El.Term.shift(a, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(b, n, d), es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      %canon.subst_shift(e, es, n, d, hn) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.subst(El.Term.shift(e, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(P, n, 2n+d), es, 2n+d), 2n+d),
          C.Canon.term(El.Term.subst(El.Term.shift(f, n, d), es, d), d)} ==
         Bk.Term.Rwt{_, C.Canon.term(P, 2n+d), C.Canon.term(f, d)} : Bk.Term}
      %canon.subst_shift(P, es, n, 2n+d, hn) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.subst(El.Term.shift(e, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(P, n, 2n+d), es, 2n+d), 2n+d),
          C.Canon.term(El.Term.subst(El.Term.shift(f, n, d), es, d), d)} ==
         Bk.Term.Rwt{C.Canon.term(El.Term.subst(El.Term.shift(e, n, d), es, d), d), _, C.Canon.term(f, d)} : Bk.Term}
      %canon.subst_shift(f, es, n, d, hn) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.subst(El.Term.shift(e, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(P, n, 2n+d), es, 2n+d), 2n+d),
          C.Canon.term(El.Term.subst(El.Term.shift(f, n, d), es, d), d)} ==
         Bk.Term.Rwt{C.Canon.term(El.Term.subst(El.Term.shift(e, n, d), es, d), d),
          C.Canon.term(El.Term.subst(El.Term.shift(P, n, 2n+d), es, 2n+d), 2n+d), _} : Bk.Term}
      {==}

def C.canon.subst_below(t, es, n, d, hc, hn):
  Equal.trans(Bk.Term,
    C.Canon.term(El.Term.subst(El.Term.shift(t, n, d), es, d), d),
    C.Canon.term(t, d), t,
    canon.subst_shift(t, es, n, d, hn),
    C.term.is_eq_ok(C.Canon.term(t, d), t, hc))

# a variable below d: the substitution keeps it, and so does the canonical form
def canon.lift.closed(+es: List<&2, Bk.Term>, +d: Nat, +i: Nat, +hc: {Nat.is_lt(i, d) == True{} : Bool}) ->
  {C.Canon.term(El.Term.lift(es, d, i), d) == Bk.Term.Var{i} : Bk.Term}:
  match d:
    case 0n:
      match i:
        case 0n:
          canon.ff({C.Canon.term(El.Term.lift(es, 0n, 0n), 0n) == Bk.Term.Var{0n} : Bk.Term}, hc)
        case 1n+k:
          canon.ff({C.Canon.term(El.Term.lift(es, 0n, 1n+k), 0n) == Bk.Term.Var{1n+k} : Bk.Term}, hc)
    case 1n+p:
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), True{}, hc) :
        {C.Canon.term(El.Term.lift.at(_, i, El.Term.shift(El.Env.sub(es, Nat.sub(i, 1n+p)), 1n+p, 0n)), 1n+p) == Bk.Term.Var{i} : Bk.Term}
      %Equal.sym(Bool, Nat.is_lt(i, 1n+p), True{}, hc) : {Bk.Term.Var{C.Canon.var(_, i, 1n+p)} == Bk.Term.Var{i} : Bk.Term}
      {==}

def canon.subst_closed.go(+t: Bk.Term, +es: List<&2, Bk.Term>, +d: Nat, +hc: {C.Term.closed(t, d) == True{} : Bool}) ->
  {C.Canon.term(El.Term.subst(t, es, d), d) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{i}:
      canon.lift.closed(es, d, i, hc)
    case Bk.Term.Ref{k}:
      {==}
    case Bk.Term.Ann{x, T}:
      %canon.subst_closed.go(x, es, d, canon.and.l(C.Term.closed(x, d), C.Term.closed(T, d), hc)) : {Bk.Term.Ann{C.Canon.term(El.Term.subst(x, es, d), d), C.Canon.term(El.Term.subst(T, es, d), d)} == Bk.Term.Ann{_, T} : Bk.Term}
      %canon.subst_closed.go(T, es, d, canon.and.r(C.Term.closed(x, d), C.Term.closed(T, d), hc)) : {Bk.Term.Ann{C.Canon.term(El.Term.subst(x, es, d), d), C.Canon.term(El.Term.subst(T, es, d), d)} == Bk.Term.Ann{C.Canon.term(El.Term.subst(x, es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Let{q, v, f}:
      %canon.subst_closed.go(v, es, d, canon.and.l(C.Term.closed(v, d), C.Term.closed(f, 1n+d), hc)) : {Bk.Term.Let{q, C.Canon.term(El.Term.subst(v, es, d), d), C.Canon.term(El.Term.subst(f, es, 1n+d), 1n+d)} == Bk.Term.Let{q, _, f} : Bk.Term}
      %canon.subst_closed.go(f, es, 1n+d, canon.and.r(C.Term.closed(v, d), C.Term.closed(f, 1n+d), hc)) : {Bk.Term.Let{q, C.Canon.term(El.Term.subst(v, es, d), d), C.Canon.term(El.Term.subst(f, es, 1n+d), 1n+d)} == Bk.Term.Let{q, C.Canon.term(El.Term.subst(v, es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{q}:
      %canon.subst_closed.go(q, es, d, hc) : {Bk.Term.Typ{C.Canon.term(El.Term.subst(q, es, d), d)} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{a, b}:
      %canon.subst_closed.go(a, es, d, canon.and.l(C.Term.closed(a, d), C.Term.closed(b, d), hc)) : {Bk.Term.Min{C.Canon.term(El.Term.subst(a, es, d), d), C.Canon.term(El.Term.subst(b, es, d), d)} == Bk.Term.Min{_, b} : Bk.Term}
      %canon.subst_closed.go(b, es, d, canon.and.r(C.Term.closed(a, d), C.Term.closed(b, d), hc)) : {Bk.Term.Min{C.Canon.term(El.Term.subst(a, es, d), d), C.Canon.term(El.Term.subst(b, es, d), d)} == Bk.Term.Min{C.Canon.term(El.Term.subst(a, es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.All{q, A, B}:
      %canon.subst_closed.go(A, es, d, canon.and.l(C.Term.closed(A, d), C.Term.closed(B, 1n+d), hc)) : {Bk.Term.All{q, C.Canon.term(El.Term.subst(A, es, d), d), C.Canon.term(El.Term.subst(B, es, 1n+d), 1n+d)} == Bk.Term.All{q, _, B} : Bk.Term}
      %canon.subst_closed.go(B, es, 1n+d, canon.and.r(C.Term.closed(A, d), C.Term.closed(B, 1n+d), hc)) : {Bk.Term.All{q, C.Canon.term(El.Term.subst(A, es, d), d), C.Canon.term(El.Term.subst(B, es, 1n+d), 1n+d)} == Bk.Term.All{q, C.Canon.term(El.Term.subst(A, es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, f}:
      %canon.subst_closed.go(f, es, 1n+d, hc) : {Bk.Term.Lam{q, C.Canon.term(El.Term.subst(f, es, 1n+d), 1n+d)} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{q, f, x}:
      %canon.subst_closed.go(f, es, d, canon.and.l(C.Term.closed(f, d), C.Term.closed(x, d), hc)) : {Bk.Term.App{q, C.Canon.term(El.Term.subst(f, es, d), d), C.Canon.term(El.Term.subst(x, es, d), d)} == Bk.Term.App{q, _, x} : Bk.Term}
      %canon.subst_closed.go(x, es, d, canon.and.r(C.Term.closed(f, d), C.Term.closed(x, d), hc)) : {Bk.Term.App{q, C.Canon.term(El.Term.subst(f, es, d), d), C.Canon.term(El.Term.subst(x, es, d), d)} == Bk.Term.App{q, C.Canon.term(El.Term.subst(f, es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, A, B}:
      %canon.subst_closed.go(A, es, d, canon.and.l(C.Term.closed(A, d), C.Term.closed(B, 1n+d), hc)) : {Bk.Term.Sig{q, C.Canon.term(El.Term.subst(A, es, d), d), C.Canon.term(El.Term.subst(B, es, 1n+d), 1n+d)} == Bk.Term.Sig{q, _, B} : Bk.Term}
      %canon.subst_closed.go(B, es, 1n+d, canon.and.r(C.Term.closed(A, d), C.Term.closed(B, 1n+d), hc)) : {Bk.Term.Sig{q, C.Canon.term(El.Term.subst(A, es, d), d), C.Canon.term(El.Term.subst(B, es, 1n+d), 1n+d)} == Bk.Term.Sig{q, C.Canon.term(El.Term.subst(A, es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, a, b}:
      %canon.subst_closed.go(a, es, d, canon.and.l(C.Term.closed(a, d), C.Term.closed(b, d), hc)) : {Bk.Term.Tup{q, C.Canon.term(El.Term.subst(a, es, d), d), C.Canon.term(El.Term.subst(b, es, d), d)} == Bk.Term.Tup{q, _, b} : Bk.Term}
      %canon.subst_closed.go(b, es, d, canon.and.r(C.Term.closed(a, d), C.Term.closed(b, d), hc)) : {Bk.Term.Tup{q, C.Canon.term(El.Term.subst(a, es, d), d), C.Canon.term(El.Term.subst(b, es, d), d)} == Bk.Term.Tup{q, C.Canon.term(El.Term.subst(a, es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{h}:
      %canon.subst_closed.go(h, es, d, hc) : {Bk.Term.Prj{C.Canon.term(El.Term.subst(h, es, d), d)} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{ks}:
      {==}
    case Bk.Term.Lab{k}:
      {==}
    case Bk.Term.Mat{k, h, m}:
      %canon.subst_closed.go(h, es, d, canon.and.l(C.Term.closed(h, d), C.Term.closed(m, d), hc)) : {Bk.Term.Mat{k, C.Canon.term(El.Term.subst(h, es, d), d), C.Canon.term(El.Term.subst(m, es, d), d)} == Bk.Term.Mat{k, _, m} : Bk.Term}
      %canon.subst_closed.go(m, es, d, canon.and.r(C.Term.closed(h, d), C.Term.closed(m, d), hc)) : {Bk.Term.Mat{k, C.Canon.term(El.Term.subst(h, es, d), d), C.Canon.term(El.Term.subst(m, es, d), d)} == Bk.Term.Mat{k, C.Canon.term(El.Term.subst(h, es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      %canon.subst_closed.go(a, es, d, canon.and.l(C.Term.closed(a, d), C.Term.closed(b, d), canon.and.l(Bool.and(C.Term.closed(a, d), C.Term.closed(b, d)), C.Term.closed(T, d), hc))) : {Bk.Term.Eql{C.Canon.term(El.Term.subst(a, es, d), d), C.Canon.term(El.Term.subst(b, es, d), d), C.Canon.term(El.Term.subst(T, es, d), d)} == Bk.Term.Eql{_, b, T} : Bk.Term}
      %canon.subst_closed.go(b, es, d, canon.and.r(C.Term.closed(a, d), C.Term.closed(b, d), canon.and.l(Bool.and(C.Term.closed(a, d), C.Term.closed(b, d)), C.Term.closed(T, d), hc))) : {Bk.Term.Eql{C.Canon.term(El.Term.subst(a, es, d), d), C.Canon.term(El.Term.subst(b, es, d), d), C.Canon.term(El.Term.subst(T, es, d), d)} == Bk.Term.Eql{C.Canon.term(El.Term.subst(a, es, d), d), _, T} : Bk.Term}
      %canon.subst_closed.go(T, es, d, canon.and.r(Bool.and(C.Term.closed(a, d), C.Term.closed(b, d)), C.Term.closed(T, d), hc)) : {Bk.Term.Eql{C.Canon.term(El.Term.subst(a, es, d), d), C.Canon.term(El.Term.subst(b, es, d), d), C.Canon.term(El.Term.subst(T, es, d), d)} == Bk.Term.Eql{C.Canon.term(El.Term.subst(a, es, d), d), C.Canon.term(El.Term.subst(b, es, d), d), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      %canon.subst_closed.go(e, es, d, canon.and.l(C.Term.closed(e, d), C.Term.closed(P, 2n+d), canon.and.l(Bool.and(C.Term.closed(e, d), C.Term.closed(P, 2n+d)), C.Term.closed(f, d), hc))) : {Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, es, d), d), C.Canon.term(El.Term.subst(P, es, 2n+d), 2n+d), C.Canon.term(El.Term.subst(f, es, d), d)} == Bk.Term.Rwt{_, P, f} : Bk.Term}
      %canon.subst_closed.go(P, es, 2n+d, canon.and.r(C.Term.closed(e, d), C.Term.closed(P, 2n+d), canon.and.l(Bool.and(C.Term.closed(e, d), C.Term.closed(P, 2n+d)), C.Term.closed(f, d), hc))) : {Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, es, d), d), C.Canon.term(El.Term.subst(P, es, 2n+d), 2n+d), C.Canon.term(El.Term.subst(f, es, d), d)} == Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, es, d), d), _, f} : Bk.Term}
      %canon.subst_closed.go(f, es, d, canon.and.r(Bool.and(C.Term.closed(e, d), C.Term.closed(P, 2n+d)), C.Term.closed(f, d), hc)) : {Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, es, d), d), C.Canon.term(El.Term.subst(P, es, 2n+d), 2n+d), C.Canon.term(El.Term.subst(f, es, d), d)} == Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, es, d), d), C.Canon.term(El.Term.subst(P, es, 2n+d), 2n+d), _} : Bk.Term}
      {==}

def C.canon.subst_closed(t, es, d, hc):
  canon.subst_closed.go(t, es, d, hc)

def canon.shift.zero.var(lt: Bool, +i: Nat) -> {El.Term.shift.at(lt, i, 0n) == i : Nat}:
  match lt:
    case True{}:
      {==}
    case False{}:
      canon.nat.add_zero(i)

def canon.shift.zero(+t: Bk.Term, +c: Nat) -> {El.Term.shift(t, 0n, c) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      Equal.cong(Nat, Bk.Term, n => Bk.Term.Var{n}, El.Term.shift.at(Nat.is_lt(i, c), i, 0n), i,
        canon.shift.zero.var(Nat.is_lt(i, c), i))
    case Bk.Term.Ref{k}:
      {==}
    case Bk.Term.Ann{x, T}:
      %canon.shift.zero(x, c) : {Bk.Term.Ann{El.Term.shift(x, 0n, c), El.Term.shift(T, 0n, c)} == Bk.Term.Ann{_, T} : Bk.Term}
      %canon.shift.zero(T, c) : {Bk.Term.Ann{El.Term.shift(x, 0n, c), El.Term.shift(T, 0n, c)} == Bk.Term.Ann{El.Term.shift(x, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Let{q, v, f}:
      %canon.shift.zero(v, c) : {Bk.Term.Let{q, El.Term.shift(v, 0n, c), El.Term.shift(f, 0n, 1n+c)} == Bk.Term.Let{q, _, f} : Bk.Term}
      %canon.shift.zero(f, 1n+c) : {Bk.Term.Let{q, El.Term.shift(v, 0n, c), El.Term.shift(f, 0n, 1n+c)} == Bk.Term.Let{q, El.Term.shift(v, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{q}:
      %canon.shift.zero(q, c) : {Bk.Term.Typ{El.Term.shift(q, 0n, c)} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{a, b}:
      %canon.shift.zero(a, c) : {Bk.Term.Min{El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c)} == Bk.Term.Min{_, b} : Bk.Term}
      %canon.shift.zero(b, c) : {Bk.Term.Min{El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c)} == Bk.Term.Min{El.Term.shift(a, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.All{q, A, B}:
      %canon.shift.zero(A, c) : {Bk.Term.All{q, El.Term.shift(A, 0n, c), El.Term.shift(B, 0n, 1n+c)} == Bk.Term.All{q, _, B} : Bk.Term}
      %canon.shift.zero(B, 1n+c) : {Bk.Term.All{q, El.Term.shift(A, 0n, c), El.Term.shift(B, 0n, 1n+c)} == Bk.Term.All{q, El.Term.shift(A, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, f}:
      %canon.shift.zero(f, 1n+c) : {Bk.Term.Lam{q, El.Term.shift(f, 0n, 1n+c)} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{q, f, x}:
      %canon.shift.zero(f, c) : {Bk.Term.App{q, El.Term.shift(f, 0n, c), El.Term.shift(x, 0n, c)} == Bk.Term.App{q, _, x} : Bk.Term}
      %canon.shift.zero(x, c) : {Bk.Term.App{q, El.Term.shift(f, 0n, c), El.Term.shift(x, 0n, c)} == Bk.Term.App{q, El.Term.shift(f, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, A, B}:
      %canon.shift.zero(A, c) : {Bk.Term.Sig{q, El.Term.shift(A, 0n, c), El.Term.shift(B, 0n, 1n+c)} == Bk.Term.Sig{q, _, B} : Bk.Term}
      %canon.shift.zero(B, 1n+c) : {Bk.Term.Sig{q, El.Term.shift(A, 0n, c), El.Term.shift(B, 0n, 1n+c)} == Bk.Term.Sig{q, El.Term.shift(A, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, a, b}:
      %canon.shift.zero(a, c) : {Bk.Term.Tup{q, El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c)} == Bk.Term.Tup{q, _, b} : Bk.Term}
      %canon.shift.zero(b, c) : {Bk.Term.Tup{q, El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c)} == Bk.Term.Tup{q, El.Term.shift(a, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{h}:
      %canon.shift.zero(h, c) : {Bk.Term.Prj{El.Term.shift(h, 0n, c)} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{ks}:
      {==}
    case Bk.Term.Lab{k}:
      {==}
    case Bk.Term.Mat{k, h, m}:
      %canon.shift.zero(h, c) : {Bk.Term.Mat{k, El.Term.shift(h, 0n, c), El.Term.shift(m, 0n, c)} == Bk.Term.Mat{k, _, m} : Bk.Term}
      %canon.shift.zero(m, c) : {Bk.Term.Mat{k, El.Term.shift(h, 0n, c), El.Term.shift(m, 0n, c)} == Bk.Term.Mat{k, El.Term.shift(h, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      %canon.shift.zero(a, c) : {Bk.Term.Eql{El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c), El.Term.shift(T, 0n, c)} == Bk.Term.Eql{_, b, T} : Bk.Term}
      %canon.shift.zero(b, c) : {Bk.Term.Eql{El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c), El.Term.shift(T, 0n, c)} == Bk.Term.Eql{El.Term.shift(a, 0n, c), _, T} : Bk.Term}
      %canon.shift.zero(T, c) : {Bk.Term.Eql{El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c), El.Term.shift(T, 0n, c)} == Bk.Term.Eql{El.Term.shift(a, 0n, c), El.Term.shift(b, 0n, c), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      %canon.shift.zero(e, c) : {Bk.Term.Rwt{El.Term.shift(e, 0n, c), El.Term.shift(P, 0n, 2n+c), El.Term.shift(f, 0n, c)} == Bk.Term.Rwt{_, P, f} : Bk.Term}
      %canon.shift.zero(P, 2n+c) : {Bk.Term.Rwt{El.Term.shift(e, 0n, c), El.Term.shift(P, 0n, 2n+c), El.Term.shift(f, 0n, c)} == Bk.Term.Rwt{El.Term.shift(e, 0n, c), _, f} : Bk.Term}
      %canon.shift.zero(f, c) : {Bk.Term.Rwt{El.Term.shift(e, 0n, c), El.Term.shift(P, 0n, 2n+c), El.Term.shift(f, 0n, c)} == Bk.Term.Rwt{El.Term.shift(e, 0n, c), El.Term.shift(P, 0n, 2n+c), _} : Bk.Term}
      {==}

def canon.shift.gen.var(b1: Bool, b2: Bool, +i: Nat, +k: Nat, +c: Nat, +d: Nat,
  e1: {Nat.is_lt(i, c) == b1 : Bool}, e2: {Nat.is_lt(i, Nat.add(c, d)) == b2 : Bool}) ->
  {C.Canon.var(Nat.is_lt(El.Term.shift.at(b1, i, k), Nat.add(Nat.add(c, d), k)), El.Term.shift.at(b1, i, k), Nat.add(Nat.add(c, d), k)) ==
    El.Term.shift.at(Nat.is_lt(C.Canon.var(b2, i, Nat.add(c, d)), c), C.Canon.var(b2, i, Nat.add(c, d)), k) : Nat}:
  match b1 b2:
    case True{} True{}:
      %Equal.sym(Bool, Nat.is_lt(i, Nat.add(Nat.add(c, d), k)), True{}, canon.nat.lt_add_r(i, Nat.add(c, d), k, e2)) :
        {C.Canon.var(_, i, Nat.add(Nat.add(c, d), k)) == El.Term.shift.at(Nat.is_lt(i, c), i, k) : Nat}
      %Equal.sym(Bool, Nat.is_lt(i, c), True{}, e1) :
        {i == El.Term.shift.at(_, i, k) : Nat}
      {==}
    case True{} False{}:
      canon.ff(
        {C.Canon.var(Nat.is_lt(i, Nat.add(Nat.add(c, d), k)), i, Nat.add(Nat.add(c, d), k)) ==
          El.Term.shift.at(Nat.is_lt(Nat.add(c, d), c), Nat.add(c, d), k) : Nat},
        Equal.trans(Bool, False{}, Nat.is_lt(i, Nat.add(c, d)), True{},
          Equal.sym(Bool, Nat.is_lt(i, Nat.add(c, d)), False{}, e2), canon.nat.lt_add_r(i, c, d, e1)))
    case False{} True{}:
      %Equal.sym(Bool, Nat.is_lt(Nat.add(i, k), Nat.add(Nat.add(c, d), k)), True{},
        Equal.trans(Bool, Nat.is_lt(Nat.add(i, k), Nat.add(Nat.add(c, d), k)), Nat.is_lt(i, Nat.add(c, d)), True{},
          canon.nat.lt_add_both(i, Nat.add(c, d), k), e2)) :
        {C.Canon.var(_, Nat.add(i, k), Nat.add(Nat.add(c, d), k)) == El.Term.shift.at(Nat.is_lt(i, c), i, k) : Nat}
      %Equal.sym(Bool, Nat.is_lt(i, c), False{}, e1) :
        {Nat.add(i, k) == El.Term.shift.at(_, i, k) : Nat}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, Nat.is_lt(Nat.add(i, k), Nat.add(Nat.add(c, d), k)), False{},
        Equal.trans(Bool, Nat.is_lt(Nat.add(i, k), Nat.add(Nat.add(c, d), k)), Nat.is_lt(i, Nat.add(c, d)), False{},
          canon.nat.lt_add_both(i, Nat.add(c, d), k), e2)) :
        {C.Canon.var(_, Nat.add(i, k), Nat.add(Nat.add(c, d), k)) == El.Term.shift.at(Nat.is_lt(Nat.add(c, d), c), Nat.add(c, d), k) : Nat}
      %Equal.sym(Bool, Nat.is_lt(Nat.add(c, d), c), False{}, canon.nat.lt_add_self(c, d)) :
        {Nat.add(Nat.add(c, d), k) == El.Term.shift.at(_, Nat.add(c, d), k) : Nat}
      {==}

def canon.shift.gen(+t: Bk.Term, +k: Nat, +c: Nat, +d: Nat) ->
  {C.Canon.term(El.Term.shift(t, k, c), Nat.add(Nat.add(c, d), k)) == El.Term.shift(C.Canon.term(t, Nat.add(c, d)), k, c) : Bk.Term}:
  match t:
    case Bk.Term.Var{+i}:
      Equal.cong(Nat, Bk.Term, n => Bk.Term.Var{n},
        C.Canon.var(Nat.is_lt(El.Term.shift.at(Nat.is_lt(i, c), i, k), Nat.add(Nat.add(c, d), k)),
          El.Term.shift.at(Nat.is_lt(i, c), i, k), Nat.add(Nat.add(c, d), k)),
        El.Term.shift.at(Nat.is_lt(C.Canon.var(Nat.is_lt(i, Nat.add(c, d)), i, Nat.add(c, d)), c),
          C.Canon.var(Nat.is_lt(i, Nat.add(c, d)), i, Nat.add(c, d)), k),
        canon.shift.gen.var(Nat.is_lt(i, c), Nat.is_lt(i, Nat.add(c, d)), i, k, c, d, {==}, {==}))
    case Bk.Term.Ref{r}:
      {==}
    case Bk.Term.Ann{x, T}:
      %canon.shift.gen(x, k, c, d) :
        {Bk.Term.Ann{C.Canon.term(El.Term.shift(x, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(T, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Ann{_, El.Term.shift(C.Canon.term(T, Nat.add(c, d)), k, c)} : Bk.Term}
      %canon.shift.gen(T, k, c, d) :
        {Bk.Term.Ann{C.Canon.term(El.Term.shift(x, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(T, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Ann{C.Canon.term(El.Term.shift(x, k, c), Nat.add(Nat.add(c, d), k)), _} : Bk.Term}
      {==}
    case Bk.Term.Let{q, v, f}:
      %canon.shift.gen(v, k, c, d) :
        {Bk.Term.Let{q, C.Canon.term(El.Term.shift(v, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(f, k, 1n+c), 1n+Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Let{q, _, El.Term.shift(C.Canon.term(f, 1n+Nat.add(c, d)), k, 1n+c)} : Bk.Term}
      %canon.shift.gen(f, k, 1n+c, d) :
        {Bk.Term.Let{q, C.Canon.term(El.Term.shift(v, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(f, k, 1n+c), 1n+Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Let{q, C.Canon.term(El.Term.shift(v, k, c), Nat.add(Nat.add(c, d), k)), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{q}:
      %canon.shift.gen(q, k, c, d) :
        {Bk.Term.Typ{C.Canon.term(El.Term.shift(q, k, c), Nat.add(Nat.add(c, d), k))} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{a, b}:
      %canon.shift.gen(a, k, c, d) :
        {Bk.Term.Min{C.Canon.term(El.Term.shift(a, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(b, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Min{_, El.Term.shift(C.Canon.term(b, Nat.add(c, d)), k, c)} : Bk.Term}
      %canon.shift.gen(b, k, c, d) :
        {Bk.Term.Min{C.Canon.term(El.Term.shift(a, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(b, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Min{C.Canon.term(El.Term.shift(a, k, c), Nat.add(Nat.add(c, d), k)), _} : Bk.Term}
      {==}
    case Bk.Term.All{q, A, B}:
      %canon.shift.gen(A, k, c, d) :
        {Bk.Term.All{q, C.Canon.term(El.Term.shift(A, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(B, k, 1n+c), 1n+Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.All{q, _, El.Term.shift(C.Canon.term(B, 1n+Nat.add(c, d)), k, 1n+c)} : Bk.Term}
      %canon.shift.gen(B, k, 1n+c, d) :
        {Bk.Term.All{q, C.Canon.term(El.Term.shift(A, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(B, k, 1n+c), 1n+Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.All{q, C.Canon.term(El.Term.shift(A, k, c), Nat.add(Nat.add(c, d), k)), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, f}:
      %canon.shift.gen(f, k, 1n+c, d) :
        {Bk.Term.Lam{q, C.Canon.term(El.Term.shift(f, k, 1n+c), 1n+Nat.add(Nat.add(c, d), k))} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{q, f, x}:
      %canon.shift.gen(f, k, c, d) :
        {Bk.Term.App{q, C.Canon.term(El.Term.shift(f, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(x, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.App{q, _, El.Term.shift(C.Canon.term(x, Nat.add(c, d)), k, c)} : Bk.Term}
      %canon.shift.gen(x, k, c, d) :
        {Bk.Term.App{q, C.Canon.term(El.Term.shift(f, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(x, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.App{q, C.Canon.term(El.Term.shift(f, k, c), Nat.add(Nat.add(c, d), k)), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, A, B}:
      %canon.shift.gen(A, k, c, d) :
        {Bk.Term.Sig{q, C.Canon.term(El.Term.shift(A, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(B, k, 1n+c), 1n+Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Sig{q, _, El.Term.shift(C.Canon.term(B, 1n+Nat.add(c, d)), k, 1n+c)} : Bk.Term}
      %canon.shift.gen(B, k, 1n+c, d) :
        {Bk.Term.Sig{q, C.Canon.term(El.Term.shift(A, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(B, k, 1n+c), 1n+Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Sig{q, C.Canon.term(El.Term.shift(A, k, c), Nat.add(Nat.add(c, d), k)), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, a, b}:
      %canon.shift.gen(a, k, c, d) :
        {Bk.Term.Tup{q, C.Canon.term(El.Term.shift(a, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(b, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Tup{q, _, El.Term.shift(C.Canon.term(b, Nat.add(c, d)), k, c)} : Bk.Term}
      %canon.shift.gen(b, k, c, d) :
        {Bk.Term.Tup{q, C.Canon.term(El.Term.shift(a, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(b, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Tup{q, C.Canon.term(El.Term.shift(a, k, c), Nat.add(Nat.add(c, d), k)), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{h}:
      %canon.shift.gen(h, k, c, d) :
        {Bk.Term.Prj{C.Canon.term(El.Term.shift(h, k, c), Nat.add(Nat.add(c, d), k))} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{ks}:
      {==}
    case Bk.Term.Lab{r}:
      {==}
    case Bk.Term.Mat{r, h, m}:
      %canon.shift.gen(h, k, c, d) :
        {Bk.Term.Mat{r, C.Canon.term(El.Term.shift(h, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(m, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Mat{r, _, El.Term.shift(C.Canon.term(m, Nat.add(c, d)), k, c)} : Bk.Term}
      %canon.shift.gen(m, k, c, d) :
        {Bk.Term.Mat{r, C.Canon.term(El.Term.shift(h, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(m, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Mat{r, C.Canon.term(El.Term.shift(h, k, c), Nat.add(Nat.add(c, d), k)), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      %canon.shift.gen(a, k, c, d) :
        {Bk.Term.Eql{C.Canon.term(El.Term.shift(a, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(b, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(T, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Eql{_, El.Term.shift(C.Canon.term(b, Nat.add(c, d)), k, c), El.Term.shift(C.Canon.term(T, Nat.add(c, d)), k, c)} : Bk.Term}
      %canon.shift.gen(b, k, c, d) :
        {Bk.Term.Eql{C.Canon.term(El.Term.shift(a, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(b, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(T, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Eql{C.Canon.term(El.Term.shift(a, k, c), Nat.add(Nat.add(c, d), k)), _, El.Term.shift(C.Canon.term(T, Nat.add(c, d)), k, c)} : Bk.Term}
      %canon.shift.gen(T, k, c, d) :
        {Bk.Term.Eql{C.Canon.term(El.Term.shift(a, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(b, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(T, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Eql{C.Canon.term(El.Term.shift(a, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(b, k, c), Nat.add(Nat.add(c, d), k)), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      %canon.shift.gen(e, k, c, d) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.shift(e, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(P, k, 2n+c), 2n+Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(f, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Rwt{_, El.Term.shift(C.Canon.term(P, 2n+Nat.add(c, d)), k, 2n+c), El.Term.shift(C.Canon.term(f, Nat.add(c, d)), k, c)} : Bk.Term}
      %canon.shift.gen(P, k, 2n+c, d) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.shift(e, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(P, k, 2n+c), 2n+Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(f, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Rwt{C.Canon.term(El.Term.shift(e, k, c), Nat.add(Nat.add(c, d), k)), _, El.Term.shift(C.Canon.term(f, Nat.add(c, d)), k, c)} : Bk.Term}
      %canon.shift.gen(f, k, c, d) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.shift(e, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(P, k, 2n+c), 2n+Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(f, k, c), Nat.add(Nat.add(c, d), k))} ==
         Bk.Term.Rwt{C.Canon.term(El.Term.shift(e, k, c), Nat.add(Nat.add(c, d), k)),
          C.Canon.term(El.Term.shift(P, k, 2n+c), 2n+Nat.add(Nat.add(c, d), k)), _} : Bk.Term}
      {==}

def C.canon.lift(es, k, j, hc):
  match k:
    case 0n:
      Equal.trans(Bk.Term,
        C.Canon.term(El.Env.sub(es, j), 0n),
        El.Env.sub(es, j),
        El.Term.shift(El.Env.sub(es, j), 0n, 0n),
        C.term.is_eq_ok(C.Canon.term(El.Env.sub(es, j), 0n), El.Env.sub(es, j), hc),
        Equal.sym(Bk.Term, El.Term.shift(El.Env.sub(es, j), 0n, 0n), El.Env.sub(es, j),
          canon.shift.zero(El.Env.sub(es, j), 0n)))
    case 1n+p:
      %Equal.sym(Bool, Nat.is_lt(Nat.add(1n+p, j), 1n+p), False{}, canon.nat.lt_add_self(1n+p, j)) :
        {C.Canon.term(El.Term.lift.at(_, Nat.add(1n+p, j), El.Term.shift(El.Env.sub(es, Nat.sub(Nat.add(1n+p, j), 1n+p)), 1n+p, 0n)), 1n+p) ==
          El.Term.shift(El.Env.sub(es, j), 1n+p, 0n) : Bk.Term}
      %Equal.sym(Nat, Nat.sub(Nat.add(1n+p, j), 1n+p), j, canon.nat.sub_add(1n+p, j)) :
        {C.Canon.term(El.Term.shift(El.Env.sub(es, _), 1n+p, 0n), 1n+p) == El.Term.shift(El.Env.sub(es, j), 1n+p, 0n) : Bk.Term}
      Equal.trans(Bk.Term,
        C.Canon.term(El.Term.shift(El.Env.sub(es, j), 1n+p, 0n), 1n+p),
        El.Term.shift(C.Canon.term(El.Env.sub(es, j), 0n), 1n+p, 0n),
        El.Term.shift(El.Env.sub(es, j), 1n+p, 0n),
        canon.shift.gen(El.Env.sub(es, j), 1n+p, 0n, 0n),
        Equal.cong(Bk.Term, Bk.Term, u => El.Term.shift(u, 1n+p, 0n),
          C.Canon.term(El.Env.sub(es, j), 0n), El.Env.sub(es, j),
          C.term.is_eq_ok(C.Canon.term(El.Env.sub(es, j), 0n), El.Env.sub(es, j), hc)))


# Canonical equivalence for Eval.walk, Eval.vals, Program.result, Eval.step
# -------------------------------------------------------------------------

def canon.walk_at(+d: Nat, r: Maybe<Maybe<Bk.Term>>) -> Maybe<Maybe<Bk.Term>>:
  match r:
    case Some{Some{t}}:
      Some{Some{C.Canon.term(t, d)}}
    case Some{None{}}:
      Some{None{}}
    case None{}:
      None{}

def canon.waits_at(+d: Nat, r: Maybe<Maybe<Bk.Term>>) ->
  {El.Eval.waits(canon.walk_at(d, r)) == El.Eval.waits(r) : Bool}:
  match r:
    case Some{Some{t}}:
      {==}
    case Some{None{}}:
      {==}
    case None{}:
      {==}

def canon.env.map(+d: Nat, e: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match e:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{C.Canon.term(x, d), canon.env.map(d, rest)}

def canon.args.map(+d: Nat, xs: List<&2, El.Arg>) -> List<&2, El.Arg>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{El.Arg{q, x}, rest}:
      Con{El.Arg{q, C.Canon.term(x, d)}, canon.args.map(d, rest)}

def canon.list.is_nil(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def canon.list.head(-A: Data, d: A, xs: List<&2, A>) -> A:
  match xs:
    case Nil{}:
      d
    case Con{x, _}:
      x

def canon.list.tail(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def canon.list.nil_con(-A: Data, -G: Type, -x: A, -xs: List<&2, A>,
  e: {Nil{} == Con{x, xs} : List<&2, A>}) -> G:
  canon.ff(G, Equal.sym(Bool, True{}, False{},
    Equal.cong(List<&2, A>, Bool, l => canon.list.is_nil(A, l), Nil{}, Con{x, xs}, e)))

def canon.list.con_nil(-A: Data, -G: Type, -x: A, -xs: List<&2, A>,
  e: {Con{x, xs} == Nil{} : List<&2, A>}) -> G:
  canon.ff(G, Equal.cong(List<&2, A>, Bool, l => canon.list.is_nil(A, l), Con{x, xs}, Nil{}, e))

def canon.list.con_hd(-A: Data, +x: A, +y: A, -xr: List<&2, A>, -yr: List<&2, A>,
  e: {Con{x, xr} == Con{y, yr} : List<&2, A>}) -> {x == y : A}:
  Equal.cong(List<&2, A>, A, l => canon.list.head(A, x, l), Con{x, xr}, Con{y, yr}, e)

def canon.list.con_tl(-A: Data, -x: A, -y: A, -xr: List<&2, A>, -yr: List<&2, A>,
  e: {Con{x, xr} == Con{y, yr} : List<&2, A>}) -> {xr == yr : List<&2, A>}:
  Equal.cong(List<&2, A>, List<&2, A>, l => canon.list.tail(A, l), Con{x, xr}, Con{y, yr}, e)

def canon.arg.q(a: El.Arg) -> Bk.Quan:
  match a:
    case El.Arg{q, _}:
      q

def canon.arg.x(a: El.Arg) -> Bk.Term:
  match a:
    case El.Arg{_, x}:
      x

def canon.tup.tag(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Tup{_, _, _}:
      True{}
    case _:
      False{}

def canon.tup.q(t: Bk.Term) -> Bk.Quan:
  match t:
    case Bk.Term.Tup{q, _, _}:
      q
    case _:
      Bk.Quan.Q0{}

def canon.tup.a(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, a, _}:
      a
    case _:
      Bk.Term.Efq{}

def canon.tup.b(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, _, b}:
      b
    case _:
      Bk.Term.Efq{}

def canon.tup.tag_canon(+t: Bk.Term, +d: Nat) -> {canon.tup.tag(C.Canon.term(t, d)) == canon.tup.tag(t) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def canon.lab.tag(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case _:
      False{}

def canon.lab.k(t: Bk.Term) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Lab{k}:
      k
    case _:
      Nil{}

def canon.lab.tag_canon(+t: Bk.Term, +d: Nat) -> {canon.lab.tag(C.Canon.term(t, d)) == canon.lab.tag(t) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def canon.env_sub.rel(+d: Nat, +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +i: Nat,
  he: {canon.env.map(d, e1) == canon.env.map(d, e2) : List<&2, Bk.Term>}) ->
  {C.Canon.term(El.Env.sub(e1, i), d) == C.Canon.term(El.Env.sub(e2, i), d) : Bk.Term}:
  match e1 e2:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, yr}:
      canon.list.nil_con(Bk.Term, {C.Canon.term(El.Env.sub(Nil{}, i), d) == C.Canon.term(El.Env.sub(Con{y, yr}, i), d) : Bk.Term},
        C.Canon.term(y, d), canon.env.map(d, yr), he)
    case Con{x, xr} Nil{}:
      canon.list.con_nil(Bk.Term, {C.Canon.term(El.Env.sub(Con{x, xr}, i), d) == C.Canon.term(El.Env.sub(Nil{}, i), d) : Bk.Term},
        C.Canon.term(x, d), canon.env.map(d, xr), he)
    case Con{x, xr} Con{y, yr}:
      match i:
        case 0n:
          canon.list.con_hd(Bk.Term, C.Canon.term(x, d), C.Canon.term(y, d), canon.env.map(d, xr), canon.env.map(d, yr), he)
        case 1n+j:
          canon.env_sub.rel(d, xr, yr, j,
            canon.list.con_tl(Bk.Term, C.Canon.term(x, d), C.Canon.term(y, d), canon.env.map(d, xr), canon.env.map(d, yr), he))

def canon.lift.rel.at(lt: Bool, +k: Nat, +d: Nat, +i: Nat, +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>,
  he: {canon.env.map(d, e1) == canon.env.map(d, e2) : List<&2, Bk.Term>}) ->
  {C.Canon.term(El.Term.lift.at(lt, i, El.Term.shift(El.Env.sub(e1, Nat.sub(i, k)), k, 0n)), Nat.add(k, d)) ==
   C.Canon.term(El.Term.lift.at(lt, i, El.Term.shift(El.Env.sub(e2, Nat.sub(i, k)), k, 0n)), Nat.add(k, d)) : Bk.Term}:
  match lt:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Nat, Nat.add(k, d), Nat.add(d, k), canon.nat.add_comm(k, d)) :
        {C.Canon.term(El.Term.shift(El.Env.sub(e1, Nat.sub(i, k)), k, 0n), _) ==
         C.Canon.term(El.Term.shift(El.Env.sub(e2, Nat.sub(i, k)), k, 0n), _) : Bk.Term}
      Equal.trans(Bk.Term,
        C.Canon.term(El.Term.shift(El.Env.sub(e1, Nat.sub(i, k)), k, 0n), Nat.add(d, k)),
        El.Term.shift(C.Canon.term(El.Env.sub(e1, Nat.sub(i, k)), d), k, 0n),
        C.Canon.term(El.Term.shift(El.Env.sub(e2, Nat.sub(i, k)), k, 0n), Nat.add(d, k)),
        canon.shift.gen(El.Env.sub(e1, Nat.sub(i, k)), k, 0n, d),
        Equal.trans(Bk.Term,
          El.Term.shift(C.Canon.term(El.Env.sub(e1, Nat.sub(i, k)), d), k, 0n),
          El.Term.shift(C.Canon.term(El.Env.sub(e2, Nat.sub(i, k)), d), k, 0n),
          C.Canon.term(El.Term.shift(El.Env.sub(e2, Nat.sub(i, k)), k, 0n), Nat.add(d, k)),
          Equal.cong(Bk.Term, Bk.Term, u => El.Term.shift(u, k, 0n),
            C.Canon.term(El.Env.sub(e1, Nat.sub(i, k)), d), C.Canon.term(El.Env.sub(e2, Nat.sub(i, k)), d),
            canon.env_sub.rel(d, e1, e2, Nat.sub(i, k), he)),
          Equal.sym(Bk.Term,
            C.Canon.term(El.Term.shift(El.Env.sub(e2, Nat.sub(i, k)), k, 0n), Nat.add(d, k)),
            El.Term.shift(C.Canon.term(El.Env.sub(e2, Nat.sub(i, k)), d), k, 0n),
            canon.shift.gen(El.Env.sub(e2, Nat.sub(i, k)), k, 0n, d))))

def canon.lift.rel(+k: Nat, +d: Nat, +i: Nat, +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>,
  he: {canon.env.map(d, e1) == canon.env.map(d, e2) : List<&2, Bk.Term>}) ->
  {C.Canon.term(El.Term.lift(e1, k, i), Nat.add(k, d)) == C.Canon.term(El.Term.lift(e2, k, i), Nat.add(k, d)) : Bk.Term}:
  match k:
    case 0n:
      canon.env_sub.rel(d, e1, e2, i, he)
    case 1n+p:
      canon.lift.rel.at(Nat.is_lt(i, 1n+p), 1n+p, d, i, e1, e2, he)

def canon.subst.rel(+u: Bk.Term, +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>, +k: Nat, +d: Nat,
  +he: {canon.env.map(d, e1) == canon.env.map(d, e2) : List<&2, Bk.Term>}) ->
  {C.Canon.term(El.Term.subst(u, e1, k), Nat.add(k, d)) == C.Canon.term(El.Term.subst(u, e2, k), Nat.add(k, d)) : Bk.Term}:
  match u:
    case Bk.Term.Var{i}:
      canon.lift.rel(k, d, i, e1, e2, he)
    case Bk.Term.Ref{r}:
      {==}
    case Bk.Term.Ann{x, T}:
      %canon.subst.rel(x, e1, e2, k, d, he) :
        {Bk.Term.Ann{C.Canon.term(El.Term.subst(x, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(T, e1, k), Nat.add(k, d))} ==
         Bk.Term.Ann{_, C.Canon.term(El.Term.subst(T, e2, k), Nat.add(k, d))} : Bk.Term}
      %canon.subst.rel(T, e1, e2, k, d, he) :
        {Bk.Term.Ann{C.Canon.term(El.Term.subst(x, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(T, e1, k), Nat.add(k, d))} ==
         Bk.Term.Ann{C.Canon.term(El.Term.subst(x, e1, k), Nat.add(k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Let{q, v, f}:
      %canon.subst.rel(v, e1, e2, k, d, he) :
        {Bk.Term.Let{q, C.Canon.term(El.Term.subst(v, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(f, e1, 1n+k), 1n+Nat.add(k, d))} ==
         Bk.Term.Let{q, _, C.Canon.term(El.Term.subst(f, e2, 1n+k), 1n+Nat.add(k, d))} : Bk.Term}
      %canon.subst.rel(f, e1, e2, 1n+k, d, he) :
        {Bk.Term.Let{q, C.Canon.term(El.Term.subst(v, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(f, e1, 1n+k), 1n+Nat.add(k, d))} ==
         Bk.Term.Let{q, C.Canon.term(El.Term.subst(v, e1, k), Nat.add(k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Typ{q}:
      %canon.subst.rel(q, e1, e2, k, d, he) :
        {Bk.Term.Typ{C.Canon.term(El.Term.subst(q, e1, k), Nat.add(k, d))} == Bk.Term.Typ{_} : Bk.Term}
      {==}
    case Bk.Term.Min{a, b}:
      %canon.subst.rel(a, e1, e2, k, d, he) :
        {Bk.Term.Min{C.Canon.term(El.Term.subst(a, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(b, e1, k), Nat.add(k, d))} ==
         Bk.Term.Min{_, C.Canon.term(El.Term.subst(b, e2, k), Nat.add(k, d))} : Bk.Term}
      %canon.subst.rel(b, e1, e2, k, d, he) :
        {Bk.Term.Min{C.Canon.term(El.Term.subst(a, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(b, e1, k), Nat.add(k, d))} ==
         Bk.Term.Min{C.Canon.term(El.Term.subst(a, e1, k), Nat.add(k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.All{q, A, B}:
      %canon.subst.rel(A, e1, e2, k, d, he) :
        {Bk.Term.All{q, C.Canon.term(El.Term.subst(A, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(B, e1, 1n+k), 1n+Nat.add(k, d))} ==
         Bk.Term.All{q, _, C.Canon.term(El.Term.subst(B, e2, 1n+k), 1n+Nat.add(k, d))} : Bk.Term}
      %canon.subst.rel(B, e1, e2, 1n+k, d, he) :
        {Bk.Term.All{q, C.Canon.term(El.Term.subst(A, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(B, e1, 1n+k), 1n+Nat.add(k, d))} ==
         Bk.Term.All{q, C.Canon.term(El.Term.subst(A, e1, k), Nat.add(k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Lam{q, f}:
      %canon.subst.rel(f, e1, e2, 1n+k, d, he) :
        {Bk.Term.Lam{q, C.Canon.term(El.Term.subst(f, e1, 1n+k), 1n+Nat.add(k, d))} == Bk.Term.Lam{q, _} : Bk.Term}
      {==}
    case Bk.Term.App{q, f, x}:
      %canon.subst.rel(f, e1, e2, k, d, he) :
        {Bk.Term.App{q, C.Canon.term(El.Term.subst(f, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(x, e1, k), Nat.add(k, d))} ==
         Bk.Term.App{q, _, C.Canon.term(El.Term.subst(x, e2, k), Nat.add(k, d))} : Bk.Term}
      %canon.subst.rel(x, e1, e2, k, d, he) :
        {Bk.Term.App{q, C.Canon.term(El.Term.subst(f, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(x, e1, k), Nat.add(k, d))} ==
         Bk.Term.App{q, C.Canon.term(El.Term.subst(f, e1, k), Nat.add(k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Sig{q, A, B}:
      %canon.subst.rel(A, e1, e2, k, d, he) :
        {Bk.Term.Sig{q, C.Canon.term(El.Term.subst(A, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(B, e1, 1n+k), 1n+Nat.add(k, d))} ==
         Bk.Term.Sig{q, _, C.Canon.term(El.Term.subst(B, e2, 1n+k), 1n+Nat.add(k, d))} : Bk.Term}
      %canon.subst.rel(B, e1, e2, 1n+k, d, he) :
        {Bk.Term.Sig{q, C.Canon.term(El.Term.subst(A, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(B, e1, 1n+k), 1n+Nat.add(k, d))} ==
         Bk.Term.Sig{q, C.Canon.term(El.Term.subst(A, e1, k), Nat.add(k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Tup{q, a, b}:
      %canon.subst.rel(a, e1, e2, k, d, he) :
        {Bk.Term.Tup{q, C.Canon.term(El.Term.subst(a, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(b, e1, k), Nat.add(k, d))} ==
         Bk.Term.Tup{q, _, C.Canon.term(El.Term.subst(b, e2, k), Nat.add(k, d))} : Bk.Term}
      %canon.subst.rel(b, e1, e2, k, d, he) :
        {Bk.Term.Tup{q, C.Canon.term(El.Term.subst(a, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(b, e1, k), Nat.add(k, d))} ==
         Bk.Term.Tup{q, C.Canon.term(El.Term.subst(a, e1, k), Nat.add(k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Prj{h}:
      %canon.subst.rel(h, e1, e2, k, d, he) :
        {Bk.Term.Prj{C.Canon.term(El.Term.subst(h, e1, k), Nat.add(k, d))} == Bk.Term.Prj{_} : Bk.Term}
      {==}
    case Bk.Term.Enu{ks}:
      {==}
    case Bk.Term.Lab{r}:
      {==}
    case Bk.Term.Mat{r, h, m}:
      %canon.subst.rel(h, e1, e2, k, d, he) :
        {Bk.Term.Mat{r, C.Canon.term(El.Term.subst(h, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(m, e1, k), Nat.add(k, d))} ==
         Bk.Term.Mat{r, _, C.Canon.term(El.Term.subst(m, e2, k), Nat.add(k, d))} : Bk.Term}
      %canon.subst.rel(m, e1, e2, k, d, he) :
        {Bk.Term.Mat{r, C.Canon.term(El.Term.subst(h, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(m, e1, k), Nat.add(k, d))} ==
         Bk.Term.Mat{r, C.Canon.term(El.Term.subst(h, e1, k), Nat.add(k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a, b, T}:
      %canon.subst.rel(a, e1, e2, k, d, he) :
        {Bk.Term.Eql{C.Canon.term(El.Term.subst(a, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(b, e1, k), Nat.add(k, d)),
          C.Canon.term(El.Term.subst(T, e1, k), Nat.add(k, d))} ==
         Bk.Term.Eql{_, C.Canon.term(El.Term.subst(b, e2, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(T, e2, k), Nat.add(k, d))} : Bk.Term}
      %canon.subst.rel(b, e1, e2, k, d, he) :
        {Bk.Term.Eql{C.Canon.term(El.Term.subst(a, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(b, e1, k), Nat.add(k, d)),
          C.Canon.term(El.Term.subst(T, e1, k), Nat.add(k, d))} ==
         Bk.Term.Eql{C.Canon.term(El.Term.subst(a, e1, k), Nat.add(k, d)), _, C.Canon.term(El.Term.subst(T, e2, k), Nat.add(k, d))} : Bk.Term}
      %canon.subst.rel(T, e1, e2, k, d, he) :
        {Bk.Term.Eql{C.Canon.term(El.Term.subst(a, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(b, e1, k), Nat.add(k, d)),
          C.Canon.term(El.Term.subst(T, e1, k), Nat.add(k, d))} ==
         Bk.Term.Eql{C.Canon.term(El.Term.subst(a, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(b, e1, k), Nat.add(k, d)), _} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{e, P, f}:
      %canon.subst.rel(e, e1, e2, k, d, he) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(P, e1, 2n+k), 2n+Nat.add(k, d)),
          C.Canon.term(El.Term.subst(f, e1, k), Nat.add(k, d))} ==
         Bk.Term.Rwt{_, C.Canon.term(El.Term.subst(P, e2, 2n+k), 2n+Nat.add(k, d)), C.Canon.term(El.Term.subst(f, e2, k), Nat.add(k, d))} : Bk.Term}
      %canon.subst.rel(P, e1, e2, 2n+k, d, he) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(P, e1, 2n+k), 2n+Nat.add(k, d)),
          C.Canon.term(El.Term.subst(f, e1, k), Nat.add(k, d))} ==
         Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, e1, k), Nat.add(k, d)), _, C.Canon.term(El.Term.subst(f, e2, k), Nat.add(k, d))} : Bk.Term}
      %canon.subst.rel(f, e1, e2, k, d, he) :
        {Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(P, e1, 2n+k), 2n+Nat.add(k, d)),
          C.Canon.term(El.Term.subst(f, e1, k), Nat.add(k, d))} ==
         Bk.Term.Rwt{C.Canon.term(El.Term.subst(e, e1, k), Nat.add(k, d)), C.Canon.term(El.Term.subst(P, e1, 2n+k), 2n+Nat.add(k, d)), _} : Bk.Term}
      {==}

def canon.spine.rel(+d: Nat, +xs1: List<&2, El.Arg>, +xs2: List<&2, El.Arg>, +t1: Bk.Term, +t2: Bk.Term,
  +hxs: {canon.args.map(d, xs1) == canon.args.map(d, xs2) : List<&2, El.Arg>},
  ht: {C.Canon.term(t1, d) == C.Canon.term(t2, d) : Bk.Term}) ->
  {C.Canon.term(El.Term.spine(xs1, t1), d) == C.Canon.term(El.Term.spine(xs2, t2), d) : Bk.Term}:
  match xs1 xs2:
    case Nil{} Nil{}:
      ht
    case Nil{} Con{El.Arg{q2, x2}, r2}:
      canon.list.nil_con(El.Arg, {C.Canon.term(t1, d) == C.Canon.term(El.Term.spine(Con{El.Arg{q2, x2}, r2}, t2), d) : Bk.Term},
        El.Arg{q2, C.Canon.term(x2, d)}, canon.args.map(d, r2), hxs)
    case Con{El.Arg{q1, x1}, r1} Nil{}:
      canon.list.con_nil(El.Arg, {C.Canon.term(El.Term.spine(Con{El.Arg{q1, x1}, r1}, t1), d) == C.Canon.term(t2, d) : Bk.Term},
        El.Arg{q1, C.Canon.term(x1, d)}, canon.args.map(d, r1), hxs)
    case Con{El.Arg{+q1, +x1}, +r1} Con{El.Arg{+q2, +x2}, +r2}:
      +ha = canon.list.con_hd(El.Arg, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)},
        canon.args.map(d, r1), canon.args.map(d, r2), hxs)
      +hq = Equal.cong(El.Arg, Bk.Quan, canon.arg.q, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)}, ha)
      +hx = Equal.cong(El.Arg, Bk.Term, canon.arg.x, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)}, ha)
      +hr = canon.list.con_tl(El.Arg, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)},
        canon.args.map(d, r1), canon.args.map(d, r2), hxs)
      canon.spine.rel(d, r1, r2, Bk.Term.App{q1, t1, x1}, Bk.Term.App{q2, t2, x2}, hr,
        Equal.trans(Bk.Term,
          Bk.Term.App{q1, C.Canon.term(t1, d), C.Canon.term(x1, d)},
          Bk.Term.App{q2, C.Canon.term(t2, d), C.Canon.term(x1, d)},
          Bk.Term.App{q2, C.Canon.term(t2, d), C.Canon.term(x2, d)},
          Equal.trans(Bk.Term,
            Bk.Term.App{q1, C.Canon.term(t1, d), C.Canon.term(x1, d)},
            Bk.Term.App{q2, C.Canon.term(t1, d), C.Canon.term(x1, d)},
            Bk.Term.App{q2, C.Canon.term(t2, d), C.Canon.term(x1, d)},
            Equal.cong(Bk.Quan, Bk.Term, z => Bk.Term.App{z, C.Canon.term(t1, d), C.Canon.term(x1, d)}, q1, q2, hq),
            Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q2, z, C.Canon.term(x1, d)}, C.Canon.term(t1, d), C.Canon.term(t2, d), ht)),
          Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q2, C.Canon.term(t2, d), z}, C.Canon.term(x1, d), C.Canon.term(x2, d), hx)))

def canon.walk.if_eq(+d: Nat, b1: Bool, b2: Bool, -r1: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>,
  eb: {b1 == b2 : Bool}, er: {canon.walk_at(d, r1) == canon.walk_at(d, r2) : Maybe<Maybe<Bk.Term>>}) ->
  {canon.walk_at(d, El.Eval.walk.if(b1, r1)) == canon.walk_at(d, El.Eval.walk.if(b2, r2)) : Maybe<Maybe<Bk.Term>>}:
  match b1 b2:
    case True{} True{}:
      er
    case False{} False{}:
      {==}
    case True{} False{}:
      canon.ff({canon.walk_at(d, r1) == None{} : Maybe<Maybe<Bk.Term>>}, Equal.sym(Bool, True{}, False{}, eb))
    case False{} True{}:
      canon.ff({None{} == canon.walk_at(d, r2) : Maybe<Maybe<Bk.Term>>}, eb)

def canon.walk.pick_eq(+d: Nat, b: Bool, -r1: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>,
  -s1: Maybe<Maybe<Bk.Term>>, -s2: Maybe<Maybe<Bk.Term>>,
  er: {canon.walk_at(d, r1) == canon.walk_at(d, r2) : Maybe<Maybe<Bk.Term>>},
  es: {canon.walk_at(d, s1) == canon.walk_at(d, s2) : Maybe<Maybe<Bk.Term>>}) ->
  {canon.walk_at(d, El.Eval.walk.pick(b, r1, s1)) == canon.walk_at(d, El.Eval.walk.pick(b, r2, s2)) : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      er
    case False{}:
      es

def canon.walk.app_eq(+d: Nat, node: Bool, -r1: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>,
  +u1: Bk.Term, +u2: Bk.Term,
  er: {canon.walk_at(d, r1) == canon.walk_at(d, r2) : Maybe<Maybe<Bk.Term>>},
  eu: {C.Canon.term(u1, d) == C.Canon.term(u2, d) : Bk.Term}) ->
  {canon.walk_at(d, El.Eval.walk.app(node, r1, u1)) == canon.walk_at(d, El.Eval.walk.app(node, r2, u2)) : Maybe<Maybe<Bk.Term>>}:
  match node:
    case True{}:
      er
    case False{}:
      Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, z => Some{Some{z}}, C.Canon.term(u1, d), C.Canon.term(u2, d), eu)

def canon.binds.eq(+p: Bk.Quan, +q1: Bk.Quan, +q2: Bk.Quan, +x1: Bk.Term, +x2: Bk.Term, +d: Nat,
  eq: {q1 == q2 : Bk.Quan}, ex: {C.Canon.term(x1, d) == C.Canon.term(x2, d) : Bk.Term}) ->
  {El.Quan.binds(p, q1, x1) == El.Quan.binds(p, q2, x2) : Bool}:
  match p:
    case Bk.Quan.Q0{}:
      Equal.cong(Bk.Quan, Bool, z => El.Quan.binds(Bk.Quan.Q0{}, z, x1), q1, q2, eq)
    case Bk.Quan.Q1{}:
      Equal.cong(Bk.Quan, Bool, z => El.Quan.binds(Bk.Quan.Q1{}, z, x1), q1, q2, eq)
    case Bk.Quan.Q2{}:
      %eq : {El.Quan.binds(Bk.Quan.Q2{}, q1, x1) == El.Quan.binds(Bk.Quan.Q2{}, _, x2) : Bool}
      +hd = Equal.trans(Bool, El.Term.is_data(x1), El.Term.is_data(C.Canon.term(x1, d)), El.Term.is_data(x2),
        Equal.sym(Bool, El.Term.is_data(C.Canon.term(x1, d)), El.Term.is_data(x1), C.canon.data(x1, d)),
        Equal.trans(Bool, El.Term.is_data(C.Canon.term(x1, d)), El.Term.is_data(C.Canon.term(x2, d)), El.Term.is_data(x2),
          Equal.cong(Bk.Term, Bool, El.Term.is_data, C.Canon.term(x1, d), C.Canon.term(x2, d), ex),
          C.canon.data(x2, d)))
      Equal.cong(Bool, Bool, z => El.Quan.lives_as(Bk.Quan.Q2{}, q1) && z, El.Term.is_data(x1), El.Term.is_data(x2), hd)

def canon.walk.prj.other(+h: Bk.Term, +e: List<&2, Bk.Term>, +q: Bk.Quan, +x: Bk.Term, +r: List<&2, El.Arg>,
  ht: {canon.tup.tag(x) == False{} : Bool}) ->
  {El.Eval.walk(Bk.Term.Prj{h}, e, Con{El.Arg{q, x}, r}) == None{} : Maybe<Maybe<Bk.Term>>}:
  match x:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{ra, a, b}:
      canon.ff({El.Eval.walk(Bk.Term.Prj{h}, e, Con{El.Arg{q, Bk.Term.Tup{ra, a, b}}, r}) == None{} : Maybe<Maybe<Bk.Term>>},
        Equal.sym(Bool, True{}, False{}, ht))
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def canon.walk.prj.tup2(+h: Bk.Term, +d: Nat, +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>,
  +q1: Bk.Quan, +ra1: Bk.Quan, +a1: Bk.Term, +b1: Bk.Term, +r1: List<&2, El.Arg>,
  +q2: Bk.Quan, +x2: Bk.Term, +r2: List<&2, El.Arg>,
  ht2: {canon.tup.tag(x2) == True{} : Bool},
  +eq: {q1 == q2 : Bk.Quan},
  +ex: {C.Canon.term(Bk.Term.Tup{ra1, a1, b1}, d) == C.Canon.term(x2, d) : Bk.Term},
  +er: {canon.args.map(d, r1) == canon.args.map(d, r2) : List<&2, El.Arg>},
  go: @+xs1: List<&2, El.Arg> -> @+xs2: List<&2, El.Arg> ->
    {canon.args.map(d, xs1) == canon.args.map(d, xs2) : List<&2, El.Arg>} ->
    {canon.walk_at(d, El.Eval.walk(h, e1, xs1)) == canon.walk_at(d, El.Eval.walk(h, e2, xs2)) : Maybe<Maybe<Bk.Term>>}) ->
  {canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
   canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>}:
  match x2:
    case Bk.Term.Tup{+ra2, +a2, +b2}:
      +era = Equal.cong(Bk.Term, Bk.Quan, canon.tup.q, C.Canon.term(Bk.Term.Tup{ra1, a1, b1}, d), C.Canon.term(Bk.Term.Tup{ra2, a2, b2}, d), ex)
      +ea = Equal.cong(Bk.Term, Bk.Term, canon.tup.a, C.Canon.term(Bk.Term.Tup{ra1, a1, b1}, d), C.Canon.term(Bk.Term.Tup{ra2, a2, b2}, d), ex)
      +eb = Equal.cong(Bk.Term, Bk.Term, canon.tup.b, C.Canon.term(Bk.Term.Tup{ra1, a1, b1}, d), C.Canon.term(Bk.Term.Tup{ra2, a2, b2}, d), ex)
      +efld = Equal.trans(Bk.Quan, El.Quan.fld(ra1, q1), El.Quan.fld(ra2, q1), El.Quan.fld(ra2, q2),
        Equal.cong(Bk.Quan, Bk.Quan, z => El.Quan.fld(z, q1), ra1, ra2, era),
        Equal.cong(Bk.Quan, Bk.Quan, z => El.Quan.fld(ra2, z), q1, q2, eq))
      +h1 = Equal.trans(List<&2, El.Arg>,
        Con{El.Arg{q1, C.Canon.term(b1, d)}, canon.args.map(d, r1)},
        Con{El.Arg{q2, C.Canon.term(b2, d)}, canon.args.map(d, r1)},
        Con{El.Arg{q2, C.Canon.term(b2, d)}, canon.args.map(d, r2)},
        Equal.cong(El.Arg, List<&2, El.Arg>, z => Con{z, canon.args.map(d, r1)},
          El.Arg{q1, C.Canon.term(b1, d)}, El.Arg{q2, C.Canon.term(b2, d)},
          Equal.trans(El.Arg, El.Arg{q1, C.Canon.term(b1, d)}, El.Arg{q2, C.Canon.term(b1, d)}, El.Arg{q2, C.Canon.term(b2, d)},
            Equal.cong(Bk.Quan, El.Arg, z => El.Arg{z, C.Canon.term(b1, d)}, q1, q2, eq),
            Equal.cong(Bk.Term, El.Arg, z => El.Arg{q2, z}, C.Canon.term(b1, d), C.Canon.term(b2, d), eb))),
        Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, z => Con{El.Arg{q2, C.Canon.term(b2, d)}, z},
          canon.args.map(d, r1), canon.args.map(d, r2), er))
      +h2 = Equal.trans(List<&2, El.Arg>,
        Con{El.Arg{El.Quan.fld(ra1, q1), C.Canon.term(a1, d)}, Con{El.Arg{q1, C.Canon.term(b1, d)}, canon.args.map(d, r1)}},
        Con{El.Arg{El.Quan.fld(ra2, q2), C.Canon.term(a2, d)}, Con{El.Arg{q1, C.Canon.term(b1, d)}, canon.args.map(d, r1)}},
        Con{El.Arg{El.Quan.fld(ra2, q2), C.Canon.term(a2, d)}, Con{El.Arg{q2, C.Canon.term(b2, d)}, canon.args.map(d, r2)}},
        Equal.cong(El.Arg, List<&2, El.Arg>, z => Con{z, Con{El.Arg{q1, C.Canon.term(b1, d)}, canon.args.map(d, r1)}},
          El.Arg{El.Quan.fld(ra1, q1), C.Canon.term(a1, d)}, El.Arg{El.Quan.fld(ra2, q2), C.Canon.term(a2, d)},
          Equal.trans(El.Arg,
            El.Arg{El.Quan.fld(ra1, q1), C.Canon.term(a1, d)},
            El.Arg{El.Quan.fld(ra2, q2), C.Canon.term(a1, d)},
            El.Arg{El.Quan.fld(ra2, q2), C.Canon.term(a2, d)},
            Equal.cong(Bk.Quan, El.Arg, z => El.Arg{z, C.Canon.term(a1, d)}, El.Quan.fld(ra1, q1), El.Quan.fld(ra2, q2), efld),
            Equal.cong(Bk.Term, El.Arg, z => El.Arg{El.Quan.fld(ra2, q2), z}, C.Canon.term(a1, d), C.Canon.term(a2, d), ea))),
        Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, z => Con{El.Arg{El.Quan.fld(ra2, q2), C.Canon.term(a2, d)}, z},
          Con{El.Arg{q1, C.Canon.term(b1, d)}, canon.args.map(d, r1)}, Con{El.Arg{q2, C.Canon.term(b2, d)}, canon.args.map(d, r2)}, h1))
      canon.walk.if_eq(d, El.Quan.live(q1), El.Quan.live(q2),
        El.Eval.walk(h, e1, Con{El.Arg{El.Quan.fld(ra1, q1), a1}, Con{El.Arg{q1, b1}, r1}}),
        El.Eval.walk(h, e2, Con{El.Arg{El.Quan.fld(ra2, q2), a2}, Con{El.Arg{q2, b2}, r2}}),
        Equal.cong(Bk.Quan, Bool, El.Quan.live, q1, q2, eq),
        go(Con{El.Arg{El.Quan.fld(ra1, q1), a1}, Con{El.Arg{q1, b1}, r1}},
           Con{El.Arg{El.Quan.fld(ra2, q2), a2}, Con{El.Arg{q2, b2}, r2}}, h2))
    case Bk.Term.Var{z0}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Var{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Ref{z0}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Ref{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Ann{z0, z1}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Ann{z0, z1}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Let{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Let{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Typ{z0}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Typ{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Min{z0, z1}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Min{z0, z1}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.All{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.All{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Lam{z0, z1}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Lam{z0, z1}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.App{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.App{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Sig{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Sig{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Prj{z0}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Prj{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Enu{z0}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Enu{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Lab{z0}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Lab{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Mat{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Mat{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Efq{}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Efq{}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Eql{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Eql{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Rfl{}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Rfl{}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Rwt{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, Bk.Term.Tup{ra1, a1, b1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, Bk.Term.Rwt{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)

def canon.tup.tag_eq(+x1: Bk.Term, +x2: Bk.Term, +d: Nat,
  ex: {C.Canon.term(x1, d) == C.Canon.term(x2, d) : Bk.Term}) ->
  {canon.tup.tag(x1) == canon.tup.tag(x2) : Bool}:
  Equal.trans(Bool, canon.tup.tag(x1), canon.tup.tag(C.Canon.term(x1, d)), canon.tup.tag(x2),
    Equal.sym(Bool, canon.tup.tag(C.Canon.term(x1, d)), canon.tup.tag(x1), canon.tup.tag_canon(x1, d)),
    Equal.trans(Bool, canon.tup.tag(C.Canon.term(x1, d)), canon.tup.tag(C.Canon.term(x2, d)), canon.tup.tag(x2),
      Equal.cong(Bk.Term, Bool, canon.tup.tag, C.Canon.term(x1, d), C.Canon.term(x2, d), ex),
      canon.tup.tag_canon(x2, d)))

def canon.walk.prj.no(+h: Bk.Term, +d: Nat, +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>,
  +q1: Bk.Quan, +y: Bk.Term, +r1: List<&2, El.Arg>,
  +q2: Bk.Quan, +x2: Bk.Term, +r2: List<&2, El.Arg>,
  +ex: {C.Canon.term(y, d) == C.Canon.term(x2, d) : Bk.Term},
  +hy: {canon.tup.tag(y) == False{} : Bool}) ->
  {canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, y}, r1})) ==
   canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>}:
  +hx2 = Equal.trans(Bool, canon.tup.tag(x2), canon.tup.tag(y), False{},
    Equal.sym(Bool, canon.tup.tag(y), canon.tup.tag(x2), canon.tup.tag_eq(y, x2, d, ex)), hy)
  Equal.trans(Maybe<Maybe<Bk.Term>>,
    canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, y}, r1})),
    None{},
    canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2})),
    Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Maybe<Bk.Term>>, w => canon.walk_at(d, w),
      El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, y}, r1}), None{},
      canon.walk.prj.other(h, e1, q1, y, r1, hy)),
    Equal.sym(Maybe<Maybe<Bk.Term>>,
      canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2})), None{},
      Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Maybe<Bk.Term>>, w => canon.walk_at(d, w),
        El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2}), None{},
        canon.walk.prj.other(h, e2, q2, x2, r2, hx2))))

def canon.walk.prj(+h: Bk.Term, +d: Nat, +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>,
  +q1: Bk.Quan, +x1: Bk.Term, +r1: List<&2, El.Arg>,
  +q2: Bk.Quan, +x2: Bk.Term, +r2: List<&2, El.Arg>,
  +eq: {q1 == q2 : Bk.Quan},
  +ex: {C.Canon.term(x1, d) == C.Canon.term(x2, d) : Bk.Term},
  +er: {canon.args.map(d, r1) == canon.args.map(d, r2) : List<&2, El.Arg>},
  go: @+xs1: List<&2, El.Arg> -> @+xs2: List<&2, El.Arg> ->
    {canon.args.map(d, xs1) == canon.args.map(d, xs2) : List<&2, El.Arg>} ->
    {canon.walk_at(d, El.Eval.walk(h, e1, xs1)) == canon.walk_at(d, El.Eval.walk(h, e2, xs2)) : Maybe<Maybe<Bk.Term>>}) ->
  {canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, x1}, r1})) ==
   canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>}:
  match x1:
    case Bk.Term.Tup{ra1, a1, b1}:
      canon.walk.prj.tup2(h, d, e1, e2, q1, ra1, a1, b1, r1, q2, x2, r2,
        Equal.sym(Bool, True{}, canon.tup.tag(x2), canon.tup.tag_eq(Bk.Term.Tup{ra1, a1, b1}, x2, d, ex)),
        eq, ex, er, go)
    case Bk.Term.Var{z0}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Var{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Ref{z0}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Ref{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Ann{z0, z1}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Ann{z0, z1}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Let{z0, z1, z2}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Let{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Typ{z0}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Typ{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Min{z0, z1}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Min{z0, z1}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.All{z0, z1, z2}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.All{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Lam{z0, z1}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Lam{z0, z1}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.App{z0, z1, z2}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.App{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Sig{z0, z1, z2}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Sig{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Prj{z0}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Prj{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Enu{z0}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Enu{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Lab{z0}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Lab{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Mat{z0, z1, z2}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Mat{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Efq{}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Efq{}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Eql{z0, z1, z2}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Eql{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Rfl{}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Rfl{}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Rwt{z0, z1, z2}:
      canon.walk.prj.no(h, d, e1, e2, q1, Bk.Term.Rwt{z0, z1, z2}, r1, q2, x2, r2, ex, {==})

def canon.walk.mat.other(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +e: List<&2, Bk.Term>,
  +q: Bk.Quan, +x: Bk.Term, +r: List<&2, El.Arg>, ht: {canon.lab.tag(x) == False{} : Bool}) ->
  {El.Eval.walk(Bk.Term.Mat{k, h, m}, e, Con{El.Arg{q, x}, r}) == None{} : Maybe<Maybe<Bk.Term>>}:
  match x:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{j}:
      canon.ff({El.Eval.walk(Bk.Term.Mat{k, h, m}, e, Con{El.Arg{q, Bk.Term.Lab{j}}, r}) == None{} : Maybe<Maybe<Bk.Term>>},
        Equal.sym(Bool, True{}, False{}, ht))
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def canon.lab.tag_eq(+x1: Bk.Term, +x2: Bk.Term, +d: Nat,
  ex: {C.Canon.term(x1, d) == C.Canon.term(x2, d) : Bk.Term}) ->
  {canon.lab.tag(x1) == canon.lab.tag(x2) : Bool}:
  Equal.trans(Bool, canon.lab.tag(x1), canon.lab.tag(C.Canon.term(x1, d)), canon.lab.tag(x2),
    Equal.sym(Bool, canon.lab.tag(C.Canon.term(x1, d)), canon.lab.tag(x1), canon.lab.tag_canon(x1, d)),
    Equal.trans(Bool, canon.lab.tag(C.Canon.term(x1, d)), canon.lab.tag(C.Canon.term(x2, d)), canon.lab.tag(x2),
      Equal.cong(Bk.Term, Bool, canon.lab.tag, C.Canon.term(x1, d), C.Canon.term(x2, d), ex),
      canon.lab.tag_canon(x2, d)))

def canon.walk.mat.lab2(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +d: Nat,
  +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>,
  +q1: Bk.Quan, +j1: List<&2, Word(8n)>, +r1: List<&2, El.Arg>,
  +q2: Bk.Quan, +x2: Bk.Term, +r2: List<&2, El.Arg>,
  ht2: {canon.lab.tag(x2) == True{} : Bool},
  +eq: {q1 == q2 : Bk.Quan},
  +ex: {Bk.Term.Lab{j1} == C.Canon.term(x2, d) : Bk.Term},
  +er: {canon.args.map(d, r1) == canon.args.map(d, r2) : List<&2, El.Arg>},
  goh: {canon.walk_at(d, El.Eval.walk(h, e1, r1)) == canon.walk_at(d, El.Eval.walk(h, e2, r2)) : Maybe<Maybe<Bk.Term>>},
  gom: @+xs1: List<&2, El.Arg> -> @+xs2: List<&2, El.Arg> ->
    {canon.args.map(d, xs1) == canon.args.map(d, xs2) : List<&2, El.Arg>} ->
    {canon.walk_at(d, El.Eval.walk(m, e1, xs1)) == canon.walk_at(d, El.Eval.walk(m, e2, xs2)) : Maybe<Maybe<Bk.Term>>}) ->
  {canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
   canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>}:
  match x2:
    case Bk.Term.Lab{+j2}:
      +ej = Equal.cong(Bk.Term, List<&2, Word(8n)>, canon.lab.k, Bk.Term.Lab{j1}, Bk.Term.Lab{j2}, ex)
      %ej :
        {canon.walk_at(d, El.Eval.walk.if(El.Quan.live(q1), El.Eval.walk.pick(Sd.Name.is_eq(j1, k), El.Eval.walk(h, e1, r1),
          El.Eval.walk(m, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})))) ==
         canon.walk_at(d, El.Eval.walk.if(El.Quan.live(q2), El.Eval.walk.pick(Sd.Name.is_eq(_, k), El.Eval.walk(h, e2, r2),
          El.Eval.walk(m, e2, Con{El.Arg{q2, Bk.Term.Lab{_}}, r2})))) : Maybe<Maybe<Bk.Term>>}
      +hxs = Equal.trans(List<&2, El.Arg>,
        Con{El.Arg{q1, Bk.Term.Lab{j1}}, canon.args.map(d, r1)},
        Con{El.Arg{q2, Bk.Term.Lab{j1}}, canon.args.map(d, r1)},
        Con{El.Arg{q2, Bk.Term.Lab{j1}}, canon.args.map(d, r2)},
        Equal.cong(Bk.Quan, List<&2, El.Arg>, z => Con{El.Arg{z, Bk.Term.Lab{j1}}, canon.args.map(d, r1)}, q1, q2, eq),
        Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, z => Con{El.Arg{q2, Bk.Term.Lab{j1}}, z},
          canon.args.map(d, r1), canon.args.map(d, r2), er))
      canon.walk.if_eq(d, El.Quan.live(q1), El.Quan.live(q2),
        El.Eval.walk.pick(Sd.Name.is_eq(j1, k), El.Eval.walk(h, e1, r1), El.Eval.walk(m, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})),
        El.Eval.walk.pick(Sd.Name.is_eq(j1, k), El.Eval.walk(h, e2, r2), El.Eval.walk(m, e2, Con{El.Arg{q2, Bk.Term.Lab{j1}}, r2})),
        Equal.cong(Bk.Quan, Bool, El.Quan.live, q1, q2, eq),
        canon.walk.pick_eq(d, Sd.Name.is_eq(j1, k),
          El.Eval.walk(h, e1, r1), El.Eval.walk(h, e2, r2),
          El.Eval.walk(m, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1}),
          El.Eval.walk(m, e2, Con{El.Arg{q2, Bk.Term.Lab{j1}}, r2}),
          goh,
          gom(Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1}, Con{El.Arg{q2, Bk.Term.Lab{j1}}, r2}, hxs)))
    case Bk.Term.Var{z0}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Var{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Ref{z0}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Ref{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Ann{z0, z1}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Ann{z0, z1}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Let{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Let{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Typ{z0}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Typ{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Min{z0, z1}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Min{z0, z1}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.All{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.All{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Lam{z0, z1}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Lam{z0, z1}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.App{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.App{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Sig{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Sig{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Tup{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Tup{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Prj{z0}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Prj{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Enu{z0}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Enu{z0}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Mat{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Mat{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Efq{}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Efq{}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Eql{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Eql{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Rfl{}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Rfl{}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)
    case Bk.Term.Rwt{z0, z1, z2}:
      canon.ff({canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, Bk.Term.Lab{j1}}, r1})) ==
         canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, Bk.Term.Rwt{z0, z1, z2}}, r2})) : Maybe<Maybe<Bk.Term>>}, ht2)

def canon.walk.mat.no(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +d: Nat,
  +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>,
  +q1: Bk.Quan, +y: Bk.Term, +r1: List<&2, El.Arg>,
  +q2: Bk.Quan, +x2: Bk.Term, +r2: List<&2, El.Arg>,
  +ex: {C.Canon.term(y, d) == C.Canon.term(x2, d) : Bk.Term},
  +hy: {canon.lab.tag(y) == False{} : Bool}) ->
  {canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, y}, r1})) ==
   canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>}:
  +hx2 = Equal.trans(Bool, canon.lab.tag(x2), canon.lab.tag(y), False{},
    Equal.sym(Bool, canon.lab.tag(y), canon.lab.tag(x2), canon.lab.tag_eq(y, x2, d, ex)), hy)
  Equal.trans(Maybe<Maybe<Bk.Term>>,
    canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, y}, r1})),
    None{},
    canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2})),
    Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Maybe<Bk.Term>>, w => canon.walk_at(d, w),
      El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, y}, r1}), None{},
      canon.walk.mat.other(k, h, m, e1, q1, y, r1, hy)),
    Equal.sym(Maybe<Maybe<Bk.Term>>,
      canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2})), None{},
      Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Maybe<Bk.Term>>, w => canon.walk_at(d, w),
        El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2}), None{},
        canon.walk.mat.other(k, h, m, e2, q2, x2, r2, hx2))))

def canon.walk.mat(+k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +d: Nat,
  +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>,
  +q1: Bk.Quan, +x1: Bk.Term, +r1: List<&2, El.Arg>,
  +q2: Bk.Quan, +x2: Bk.Term, +r2: List<&2, El.Arg>,
  +eq: {q1 == q2 : Bk.Quan},
  +ex: {C.Canon.term(x1, d) == C.Canon.term(x2, d) : Bk.Term},
  +er: {canon.args.map(d, r1) == canon.args.map(d, r2) : List<&2, El.Arg>},
  goh: {canon.walk_at(d, El.Eval.walk(h, e1, r1)) == canon.walk_at(d, El.Eval.walk(h, e2, r2)) : Maybe<Maybe<Bk.Term>>},
  gom: @+xs1: List<&2, El.Arg> -> @+xs2: List<&2, El.Arg> ->
    {canon.args.map(d, xs1) == canon.args.map(d, xs2) : List<&2, El.Arg>} ->
    {canon.walk_at(d, El.Eval.walk(m, e1, xs1)) == canon.walk_at(d, El.Eval.walk(m, e2, xs2)) : Maybe<Maybe<Bk.Term>>}) ->
  {canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, x1}, r1})) ==
   canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>}:
  match x1:
    case Bk.Term.Lab{j1}:
      canon.walk.mat.lab2(k, h, m, d, e1, e2, q1, j1, r1, q2, x2, r2,
        Equal.sym(Bool, True{}, canon.lab.tag(x2), canon.lab.tag_eq(Bk.Term.Lab{j1}, x2, d, ex)),
        eq, ex, er, goh, gom)
    case Bk.Term.Var{z0}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Var{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Ref{z0}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Ref{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Ann{z0, z1}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Ann{z0, z1}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Let{z0, z1, z2}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Let{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Typ{z0}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Typ{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Min{z0, z1}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Min{z0, z1}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.All{z0, z1, z2}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.All{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Lam{z0, z1}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Lam{z0, z1}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.App{z0, z1, z2}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.App{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Sig{z0, z1, z2}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Sig{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Tup{z0, z1, z2}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Tup{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Prj{z0}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Prj{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Enu{z0}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Enu{z0}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Mat{z0, z1, z2}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Mat{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Efq{}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Efq{}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Eql{z0, z1, z2}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Eql{z0, z1, z2}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Rfl{}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Rfl{}, r1, q2, x2, r2, ex, {==})
    case Bk.Term.Rwt{z0, z1, z2}:
      canon.walk.mat.no(k, h, m, d, e1, e2, q1, Bk.Term.Rwt{z0, z1, z2}, r1, q2, x2, r2, ex, {==})

def canon.walk.leaf_ok(+u: Bk.Term, +d: Nat, +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>,
  +xs1: List<&2, El.Arg>, +xs2: List<&2, El.Arg>,
  he: {canon.env.map(d, e1) == canon.env.map(d, e2) : List<&2, Bk.Term>},
  hxs: {canon.args.map(d, xs1) == canon.args.map(d, xs2) : List<&2, El.Arg>}) ->
  {Some{Some{C.Canon.term(El.Term.spine(xs1, El.Term.subst(u, e1, 0n)), d)}} ==
   Some{Some{C.Canon.term(El.Term.spine(xs2, El.Term.subst(u, e2, 0n)), d)}} : Maybe<Maybe<Bk.Term>>}:
  Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, z => Some{Some{z}},
    C.Canon.term(El.Term.spine(xs1, El.Term.subst(u, e1, 0n)), d),
    C.Canon.term(El.Term.spine(xs2, El.Term.subst(u, e2, 0n)), d),
    canon.spine.rel(d, xs1, xs2, El.Term.subst(u, e1, 0n), El.Term.subst(u, e2, 0n), hxs,
      canon.subst.rel(u, e1, e2, 0n, d, he)))

def canon.walk.rel(+t: Bk.Term, +d: Nat, +e1: List<&2, Bk.Term>, +e2: List<&2, Bk.Term>,
  +xs1: List<&2, El.Arg>, +xs2: List<&2, El.Arg>,
  +he: {canon.env.map(d, e1) == canon.env.map(d, e2) : List<&2, Bk.Term>},
  +hxs: {canon.args.map(d, xs1) == canon.args.map(d, xs2) : List<&2, El.Arg>}) ->
  {canon.walk_at(d, El.Eval.walk(t, e1, xs1)) == canon.walk_at(d, El.Eval.walk(t, e2, xs2)) : Maybe<Maybe<Bk.Term>>}:
  match t:
    case Bk.Term.Var{i}:
      canon.walk.leaf_ok(Bk.Term.Var{i}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Ref{k}:
      canon.walk.leaf_ok(Bk.Term.Ref{k}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Ann{x, T}:
      canon.walk.leaf_ok(Bk.Term.Ann{x, T}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Let{q, v, f}:
      canon.walk.leaf_ok(Bk.Term.Let{q, v, f}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Typ{q}:
      canon.walk.leaf_ok(Bk.Term.Typ{q}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Min{a, b}:
      canon.walk.leaf_ok(Bk.Term.Min{a, b}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.All{q, A, B}:
      canon.walk.leaf_ok(Bk.Term.All{q, A, B}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Lam{p, f}:
      match xs1 xs2:
        case Nil{} Nil{}:
          {==}
        case Nil{} Con{El.Arg{q2, x2}, r2}:
          canon.list.nil_con(El.Arg,
            {Some{None{}} == canon.walk_at(d, El.Eval.walk(Bk.Term.Lam{p, f}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>},
            El.Arg{q2, C.Canon.term(x2, d)}, canon.args.map(d, r2), hxs)
        case Con{El.Arg{q1, x1}, r1} Nil{}:
          canon.list.con_nil(El.Arg,
            {canon.walk_at(d, El.Eval.walk(Bk.Term.Lam{p, f}, e1, Con{El.Arg{q1, x1}, r1})) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
            El.Arg{q1, C.Canon.term(x1, d)}, canon.args.map(d, r1), hxs)
        case Con{El.Arg{+q1, +x1}, +r1} Con{El.Arg{+q2, +x2}, +r2}:
          +ha = canon.list.con_hd(El.Arg, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)},
            canon.args.map(d, r1), canon.args.map(d, r2), hxs)
          +eq = Equal.cong(El.Arg, Bk.Quan, canon.arg.q, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)}, ha)
          +ex = Equal.cong(El.Arg, Bk.Term, canon.arg.x, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)}, ha)
          +er = canon.list.con_tl(El.Arg, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)},
            canon.args.map(d, r1), canon.args.map(d, r2), hxs)
          +he2 = Equal.trans(List<&2, Bk.Term>,
            Con{C.Canon.term(x1, d), canon.env.map(d, e1)},
            Con{C.Canon.term(x2, d), canon.env.map(d, e1)},
            Con{C.Canon.term(x2, d), canon.env.map(d, e2)},
            Equal.cong(Bk.Term, List<&2, Bk.Term>, z => Con{z, canon.env.map(d, e1)}, C.Canon.term(x1, d), C.Canon.term(x2, d), ex),
            Equal.cong(List<&2, Bk.Term>, List<&2, Bk.Term>, z => Con{C.Canon.term(x2, d), z}, canon.env.map(d, e1), canon.env.map(d, e2), he))
          canon.walk.if_eq(d, El.Quan.binds(p, q1, x1), El.Quan.binds(p, q2, x2),
            El.Eval.walk(f, Con{x1, e1}, r1), El.Eval.walk(f, Con{x2, e2}, r2),
            canon.binds.eq(p, q1, q2, x1, x2, d, eq, ex),
            canon.walk.rel(f, d, Con{x1, e1}, Con{x2, e2}, r1, r2, he2, er))
    case Bk.Term.App{q, f, x}:
      match x:
        case Bk.Term.Var{v}:
          +hv = canon.env_sub.rel(d, e1, e2, v, he)
          +hxs2 = Equal.trans(List<&2, El.Arg>,
            Con{El.Arg{q, C.Canon.term(El.Env.sub(e1, v), d)}, canon.args.map(d, xs1)},
            Con{El.Arg{q, C.Canon.term(El.Env.sub(e2, v), d)}, canon.args.map(d, xs1)},
            Con{El.Arg{q, C.Canon.term(El.Env.sub(e2, v), d)}, canon.args.map(d, xs2)},
            Equal.cong(Bk.Term, List<&2, El.Arg>, z => Con{El.Arg{q, z}, canon.args.map(d, xs1)},
              C.Canon.term(El.Env.sub(e1, v), d), C.Canon.term(El.Env.sub(e2, v), d), hv),
            Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, z => Con{El.Arg{q, C.Canon.term(El.Env.sub(e2, v), d)}, z},
              canon.args.map(d, xs1), canon.args.map(d, xs2), hxs))
          canon.walk.app_eq(d, El.Term.takes(El.Term.head(f)),
            El.Eval.walk(f, e1, Con{El.Arg{q, El.Env.sub(e1, v)}, xs1}),
            El.Eval.walk(f, e2, Con{El.Arg{q, El.Env.sub(e2, v)}, xs2}),
            El.Term.spine(xs1, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e1, 0n)),
            El.Term.spine(xs2, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e2, 0n)),
            canon.walk.rel(f, d, e1, e2, Con{El.Arg{q, El.Env.sub(e1, v)}, xs1}, Con{El.Arg{q, El.Env.sub(e2, v)}, xs2}, he, hxs2),
            canon.spine.rel(d, xs1, xs2, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e1, 0n),
              El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e2, 0n), hxs,
              canon.subst.rel(Bk.Term.App{q, f, Bk.Term.Var{v}}, e1, e2, 0n, d, he)))
        case Bk.Term.Ref{z0}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Ref{z0}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Ann{z0, z1}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Ann{z0, z1}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Let{z0, z1, z2}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Let{z0, z1, z2}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Typ{z0}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Typ{z0}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Min{z0, z1}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Min{z0, z1}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.All{z0, z1, z2}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.All{z0, z1, z2}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Lam{z0, z1}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Lam{z0, z1}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.App{z0, z1, z2}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.App{z0, z1, z2}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Sig{z0, z1, z2}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Sig{z0, z1, z2}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Tup{z0, z1, z2}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Tup{z0, z1, z2}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Prj{z0}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Prj{z0}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Enu{z0}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Enu{z0}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Lab{z0}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Lab{z0}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Mat{z0, z1, z2}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Mat{z0, z1, z2}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Efq{}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Efq{}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Eql{z0, z1, z2}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Eql{z0, z1, z2}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Rfl{}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Rfl{}}, d, e1, e2, xs1, xs2, he, hxs)
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.walk.leaf_ok(Bk.Term.App{q, f, Bk.Term.Rwt{z0, z1, z2}}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Sig{q, A, B}:
      canon.walk.leaf_ok(Bk.Term.Sig{q, A, B}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Tup{q, a, b}:
      canon.walk.leaf_ok(Bk.Term.Tup{q, a, b}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Prj{h}:
      match xs1 xs2:
        case Nil{} Nil{}:
          {==}
        case Nil{} Con{El.Arg{q2, x2}, r2}:
          canon.list.nil_con(El.Arg,
            {Some{None{}} == canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>},
            El.Arg{q2, C.Canon.term(x2, d)}, canon.args.map(d, r2), hxs)
        case Con{El.Arg{q1, x1}, r1} Nil{}:
          canon.list.con_nil(El.Arg,
            {canon.walk_at(d, El.Eval.walk(Bk.Term.Prj{h}, e1, Con{El.Arg{q1, x1}, r1})) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
            El.Arg{q1, C.Canon.term(x1, d)}, canon.args.map(d, r1), hxs)
        case Con{El.Arg{+q1, +x1}, +r1} Con{El.Arg{+q2, +x2}, +r2}:
          +ha = canon.list.con_hd(El.Arg, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)},
            canon.args.map(d, r1), canon.args.map(d, r2), hxs)
          +eq = Equal.cong(El.Arg, Bk.Quan, canon.arg.q, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)}, ha)
          +ex = Equal.cong(El.Arg, Bk.Term, canon.arg.x, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)}, ha)
          +er = canon.list.con_tl(El.Arg, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)},
            canon.args.map(d, r1), canon.args.map(d, r2), hxs)
          canon.walk.prj(h, d, e1, e2, q1, x1, r1, q2, x2, r2, eq, ex, er,
            ys1 => ys2 => hys => canon.walk.rel(h, d, e1, e2, ys1, ys2, he, hys))
    case Bk.Term.Enu{ks}:
      canon.walk.leaf_ok(Bk.Term.Enu{ks}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Lab{k}:
      canon.walk.leaf_ok(Bk.Term.Lab{k}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Mat{k, h, m}:
      match xs1 xs2:
        case Nil{} Nil{}:
          {==}
        case Nil{} Con{El.Arg{q2, x2}, r2}:
          canon.list.nil_con(El.Arg,
            {Some{None{}} == canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e2, Con{El.Arg{q2, x2}, r2})) : Maybe<Maybe<Bk.Term>>},
            El.Arg{q2, C.Canon.term(x2, d)}, canon.args.map(d, r2), hxs)
        case Con{El.Arg{q1, x1}, r1} Nil{}:
          canon.list.con_nil(El.Arg,
            {canon.walk_at(d, El.Eval.walk(Bk.Term.Mat{k, h, m}, e1, Con{El.Arg{q1, x1}, r1})) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
            El.Arg{q1, C.Canon.term(x1, d)}, canon.args.map(d, r1), hxs)
        case Con{El.Arg{+q1, +x1}, +r1} Con{El.Arg{+q2, +x2}, +r2}:
          +ha = canon.list.con_hd(El.Arg, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)},
            canon.args.map(d, r1), canon.args.map(d, r2), hxs)
          +eq = Equal.cong(El.Arg, Bk.Quan, canon.arg.q, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)}, ha)
          +ex = Equal.cong(El.Arg, Bk.Term, canon.arg.x, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)}, ha)
          +er = canon.list.con_tl(El.Arg, El.Arg{q1, C.Canon.term(x1, d)}, El.Arg{q2, C.Canon.term(x2, d)},
            canon.args.map(d, r1), canon.args.map(d, r2), hxs)
          canon.walk.mat(k, h, m, d, e1, e2, q1, x1, r1, q2, x2, r2, eq, ex, er,
            canon.walk.rel(h, d, e1, e2, r1, r2, he, er),
            ys1 => ys2 => hys => canon.walk.rel(m, d, e1, e2, ys1, ys2, he, hys))
    case Bk.Term.Efq{}:
      match xs1 xs2:
        case Nil{} Nil{}:
          {==}
        case Nil{} Con{El.Arg{q2, x2}, r2}:
          canon.list.nil_con(El.Arg,
            {Some{None{}} == None{} : Maybe<Maybe<Bk.Term>>},
            El.Arg{q2, C.Canon.term(x2, d)}, canon.args.map(d, r2), hxs)
        case Con{El.Arg{q1, x1}, r1} Nil{}:
          canon.list.con_nil(El.Arg,
            {None{} == Some{None{}} : Maybe<Maybe<Bk.Term>>},
            El.Arg{q1, C.Canon.term(x1, d)}, canon.args.map(d, r1), hxs)
        case Con{_, _} Con{_, _}:
          {==}
    case Bk.Term.Eql{a, b, T}:
      canon.walk.leaf_ok(Bk.Term.Eql{a, b, T}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Rfl{}:
      canon.walk.leaf_ok(Bk.Term.Rfl{}, d, e1, e2, xs1, xs2, he, hxs)
    case Bk.Term.Rwt{e, P, f}:
      canon.walk.leaf_ok(Bk.Term.Rwt{e, P, f}, d, e1, e2, xs1, xs2, he, hxs)

def canon.head(+t: Bk.Term, +d: Nat) -> {El.Term.head(C.Canon.term(t, d)) == C.Canon.term(El.Term.head(t), d) : Bk.Term}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, f, _}:
      canon.head(f, d)
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def canon.args(+t: Bk.Term, +d: Nat, +xs1: List<&2, El.Arg>, +xs2: List<&2, El.Arg>,
  hxs: {canon.args.map(d, xs1) == canon.args.map(d, xs2) : List<&2, El.Arg>}) ->
  {canon.args.map(d, El.Term.args(C.Canon.term(t, d), xs1)) == canon.args.map(d, El.Term.args(t, xs2)) : List<&2, El.Arg>}:
  match t:
    case Bk.Term.Var{_}:
      hxs
    case Bk.Term.Ref{_}:
      hxs
    case Bk.Term.Ann{_, _}:
      hxs
    case Bk.Term.Let{_, _, _}:
      hxs
    case Bk.Term.Typ{_}:
      hxs
    case Bk.Term.Min{_, _}:
      hxs
    case Bk.Term.All{_, _, _}:
      hxs
    case Bk.Term.Lam{_, _}:
      hxs
    case Bk.Term.App{q, f, x}:
      canon.args(f, d, Con{El.Arg{q, C.Canon.term(x, d)}, xs1}, Con{El.Arg{q, x}, xs2},
        Equal.trans(List<&2, El.Arg>,
          Con{El.Arg{q, C.Canon.term(C.Canon.term(x, d), d)}, canon.args.map(d, xs1)},
          Con{El.Arg{q, C.Canon.term(x, d)}, canon.args.map(d, xs1)},
          Con{El.Arg{q, C.Canon.term(x, d)}, canon.args.map(d, xs2)},
          Equal.cong(Bk.Term, List<&2, El.Arg>, z => Con{El.Arg{q, z}, canon.args.map(d, xs1)},
            C.Canon.term(C.Canon.term(x, d), d), C.Canon.term(x, d), C.canon.idem(x, d)),
          Equal.cong(List<&2, El.Arg>, List<&2, El.Arg>, z => Con{El.Arg{q, C.Canon.term(x, d)}, z},
            canon.args.map(d, xs1), canon.args.map(d, xs2), hxs)))
    case Bk.Term.Sig{_, _, _}:
      hxs
    case Bk.Term.Tup{_, _, _}:
      hxs
    case Bk.Term.Prj{_}:
      hxs
    case Bk.Term.Enu{_}:
      hxs
    case Bk.Term.Lab{_}:
      hxs
    case Bk.Term.Mat{_, _, _}:
      hxs
    case Bk.Term.Efq{}:
      hxs
    case Bk.Term.Eql{_, _, _}:
      hxs
    case Bk.Term.Rfl{}:
      hxs
    case Bk.Term.Rwt{_, _, _}:
      hxs

def canon.callWalk.def(+d: Nat, m: Maybe<Bk.Def>, +xs1: List<&2, El.Arg>, +xs2: List<&2, El.Arg>,
  hxs: {canon.args.map(d, xs1) == canon.args.map(d, xs2) : List<&2, El.Arg>}) ->
  {canon.walk_at(d, El.Eval.callWalk.def(m, xs1)) == canon.walk_at(d, El.Eval.callWalk.def(m, xs2)) : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, v, _}}:
      canon.walk.rel(v, d, Nil{}, Nil{}, xs1, xs2, {==}, hxs)

def canon.callWalk.head(+ds: List<&2, Bk.Def>, +d: Nat, +h: Bk.Term, +xs1: List<&2, El.Arg>, +xs2: List<&2, El.Arg>,
  hxs: {canon.args.map(d, xs1) == canon.args.map(d, xs2) : List<&2, El.Arg>}) ->
  {canon.walk_at(d, El.Eval.callWalk.head(ds, C.Canon.term(h, d), xs1)) ==
   canon.walk_at(d, El.Eval.callWalk.head(ds, h, xs2)) : Maybe<Maybe<Bk.Term>>}:
  match h:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{k}:
      canon.callWalk.def(d, El.Book.get(ds, k), xs1, xs2, hxs)
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def canon.callWalk(+ds: List<&2, Bk.Def>, +t: Bk.Term, +d: Nat) ->
  {canon.walk_at(d, El.Eval.callWalk(ds, C.Canon.term(t, d))) == canon.walk_at(d, El.Eval.callWalk(ds, t)) : Maybe<Maybe<Bk.Term>>}:
  %Equal.sym(Bk.Term, El.Term.head(C.Canon.term(t, d)), C.Canon.term(El.Term.head(t), d), canon.head(t, d)) :
    {canon.walk_at(d, El.Eval.callWalk.head(ds, _, El.Term.args(C.Canon.term(t, d), Nil{}))) ==
     canon.walk_at(d, El.Eval.callWalk.head(ds, El.Term.head(t), El.Term.args(t, Nil{}))) : Maybe<Maybe<Bk.Term>>}
  canon.callWalk.head(ds, d, El.Term.head(t), El.Term.args(C.Canon.term(t, d), Nil{}), El.Term.args(t, Nil{}),
    canon.args(t, d, Nil{}, Nil{}, {==}))

def canon.waits(+ds: List<&2, Bk.Def>, +t: Bk.Term, +d: Nat) ->
  {El.Eval.waits(El.Eval.callWalk(ds, C.Canon.term(t, d))) == El.Eval.waits(El.Eval.callWalk(ds, t)) : Bool}:
  Equal.trans(Bool,
    El.Eval.waits(El.Eval.callWalk(ds, C.Canon.term(t, d))),
    El.Eval.waits(canon.walk_at(d, El.Eval.callWalk(ds, C.Canon.term(t, d)))),
    El.Eval.waits(El.Eval.callWalk(ds, t)),
    Equal.sym(Bool, El.Eval.waits(canon.walk_at(d, El.Eval.callWalk(ds, C.Canon.term(t, d)))),
      El.Eval.waits(El.Eval.callWalk(ds, C.Canon.term(t, d))),
      canon.waits_at(d, El.Eval.callWalk(ds, C.Canon.term(t, d)))),
    Equal.trans(Bool,
      El.Eval.waits(canon.walk_at(d, El.Eval.callWalk(ds, C.Canon.term(t, d)))),
      El.Eval.waits(canon.walk_at(d, El.Eval.callWalk(ds, t))),
      El.Eval.waits(El.Eval.callWalk(ds, t)),
      Equal.cong(Maybe<Maybe<Bk.Term>>, Bool, El.Eval.waits,
        canon.walk_at(d, El.Eval.callWalk(ds, C.Canon.term(t, d))),
        canon.walk_at(d, El.Eval.callWalk(ds, t)),
        canon.callWalk(ds, t, d)),
      canon.waits_at(d, El.Eval.callWalk(ds, t))))

def canon.vals.app_eq(a: Bool, +ok1: Bool, +ok2: Bool, -r1: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>,
  eok: {ok1 == ok2 : Bool}, ew: {El.Eval.waits(r1) == El.Eval.waits(r2) : Bool}) ->
  {El.Eval.vals.app(a, ok1, r1) == El.Eval.vals.app(a, ok2, r2) : Bool}:
  match a:
    case True{}:
      eok
    case False{}:
      Equal.trans(Bool, ok1 && El.Eval.waits(r1), ok2 && El.Eval.waits(r1), ok2 && El.Eval.waits(r2),
        Equal.cong(Bool, Bool, z => z && El.Eval.waits(r1), ok1, ok2, eok),
        Equal.cong(Bool, Bool, z => ok2 && z, El.Eval.waits(r1), El.Eval.waits(r2), ew))

def C.canon.vals(ds, t, d, a):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{q, f, x}:
      +ef = C.canon.vals(ds, f, d, True{})
      +ex = C.canon.vals(ds, x, d, False{})
      +eok = Equal.trans(Bool,
        El.Eval.vals(ds, C.Canon.term(f, d), True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, C.Canon.term(x, d), False{})),
        El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, C.Canon.term(x, d), False{})),
        El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})),
        Equal.cong(Bool, Bool, z => z && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, C.Canon.term(x, d), False{})),
          El.Eval.vals(ds, C.Canon.term(f, d), True{}), El.Eval.vals(ds, f, True{}), ef),
        Equal.cong(Bool, Bool, z => El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || z),
          El.Eval.vals(ds, C.Canon.term(x, d), False{}), El.Eval.vals(ds, x, False{}), ex))
      canon.vals.app_eq(a,
        El.Eval.vals(ds, C.Canon.term(f, d), True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, C.Canon.term(x, d), False{})),
        El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})),
        El.Eval.callWalk(ds, Bk.Term.App{q, C.Canon.term(f, d), C.Canon.term(x, d)}),
        El.Eval.callWalk(ds, Bk.Term.App{q, f, x}),
        eok,
        canon.waits(ds, Bk.Term.App{q, f, x}, d))
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{q, x, y}:
      match a:
        case True{}:
          {==}
        case False{}:
          %C.canon.vals(ds, x, d, False{}) :
            {(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, C.Canon.term(x, d), False{})) && El.Eval.vals(ds, C.Canon.term(y, d), False{}) ==
             (Bool.not(El.Quan.live(q)) || _) && El.Eval.vals(ds, y, False{}) : Bool}
          %C.canon.vals(ds, y, d, False{}) :
            {(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, C.Canon.term(x, d), False{})) && El.Eval.vals(ds, C.Canon.term(y, d), False{}) ==
             (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, C.Canon.term(x, d), False{})) && _ : Bool}
          {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# Result
# ------

def canon.unword0(+t: Bk.Term) -> {Pg.Program.unword(0n, C.Canon.term(t, 0n)) == Pg.Program.unword(0n, t) : Maybe<&2, Word(0n)>}:
  match t:
    case Bk.Term.Tup{q, a, b}:
      match q:
        case Bk.Quan.Q0{}:
          {==}
        case Bk.Quan.Q2{}:
          {==}
        case Bk.Quan.Q1{}:
          match a:
            case Bk.Term.Lab{k}:
              match b:
                case Bk.Term.Lab{u}:
                  {==}
                case Bk.Term.Var{_}:
                  {==}
                case Bk.Term.Ref{_}:
                  {==}
                case Bk.Term.Ann{_, _}:
                  {==}
                case Bk.Term.Let{_, _, _}:
                  {==}
                case Bk.Term.Typ{_}:
                  {==}
                case Bk.Term.Min{_, _}:
                  {==}
                case Bk.Term.All{_, _, _}:
                  {==}
                case Bk.Term.Lam{_, _}:
                  {==}
                case Bk.Term.App{_, _, _}:
                  {==}
                case Bk.Term.Sig{_, _, _}:
                  {==}
                case Bk.Term.Tup{_, _, _}:
                  {==}
                case Bk.Term.Prj{_}:
                  {==}
                case Bk.Term.Enu{_}:
                  {==}
                case Bk.Term.Mat{_, _, _}:
                  {==}
                case Bk.Term.Efq{}:
                  {==}
                case Bk.Term.Eql{_, _, _}:
                  {==}
                case Bk.Term.Rfl{}:
                  {==}
                case Bk.Term.Rwt{_, _, _}:
                  {==}
            case Bk.Term.Var{_}:
              {==}
            case Bk.Term.Ref{_}:
              {==}
            case Bk.Term.Ann{_, _}:
              {==}
            case Bk.Term.Let{_, _, _}:
              {==}
            case Bk.Term.Typ{_}:
              {==}
            case Bk.Term.Min{_, _}:
              {==}
            case Bk.Term.All{_, _, _}:
              {==}
            case Bk.Term.Lam{_, _}:
              {==}
            case Bk.Term.App{_, _, _}:
              {==}
            case Bk.Term.Sig{_, _, _}:
              {==}
            case Bk.Term.Tup{_, _, _}:
              {==}
            case Bk.Term.Prj{_}:
              {==}
            case Bk.Term.Enu{_}:
              {==}
            case Bk.Term.Mat{_, _, _}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{_, _, _}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{_, _, _}:
              {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def canon.unword.s(+p: Nat, +t: Bk.Term,
  ih: @+w: Bk.Term -> {Pg.Program.unword(p, C.Canon.term(w, 0n)) == Pg.Program.unword(p, w) : Maybe<&2, Word(p)>}) ->
  {Pg.Program.unword(1n+p, C.Canon.term(t, 0n)) == Pg.Program.unword(1n+p, t) : Maybe<&2, Word(1n+p)>}:
  match t:
    case Bk.Term.Tup{q1, a1, b1}:
      match q1:
        case Bk.Quan.Q0{}:
          {==}
        case Bk.Quan.Q2{}:
          {==}
        case Bk.Quan.Q1{}:
          match a1:
            case Bk.Term.Lab{k}:
              match b1:
                case Bk.Term.Tup{q2, a2, b2}:
                  match q2:
                    case Bk.Quan.Q0{}:
                      {==}
                    case Bk.Quan.Q2{}:
                      {==}
                    case Bk.Quan.Q1{}:
                      match a2:
                        case Bk.Term.Tup{q3, a3, b3}:
                          match q3:
                            case Bk.Quan.Q0{}:
                              {==}
                            case Bk.Quan.Q2{}:
                              {==}
                            case Bk.Quan.Q1{}:
                              match a3:
                                case Bk.Term.Lab{b}:
                                  match b3:
                                    case Bk.Term.Lab{u1}:
                                      match b2:
                                        case Bk.Term.Tup{q4, w, b4}:
                                          match q4:
                                            case Bk.Quan.Q0{}:
                                              {==}
                                            case Bk.Quan.Q2{}:
                                              {==}
                                            case Bk.Quan.Q1{}:
                                              match b4:
                                                case Bk.Term.Lab{u2}:
                                                  Equal.cong(Maybe<&2, Word(p)>, Maybe<&2, Word(1n+p)>,
                                                    z => Pg.Program.unword.con(p,
                                                      Sd.Name.is_eq(k, Pg.Program.name.wcon()) && Sd.Name.is_eq(u1, Pg.Program.name.unit()) && Sd.Name.is_eq(u2, Pg.Program.name.unit()),
                                                      Pg.Program.unbit(b), z),
                                                    Pg.Program.unword(p, C.Canon.term(w, 0n)), Pg.Program.unword(p, w), ih(w))
                                                case Bk.Term.Var{_}:
                                                  {==}
                                                case Bk.Term.Ref{_}:
                                                  {==}
                                                case Bk.Term.Ann{_, _}:
                                                  {==}
                                                case Bk.Term.Let{_, _, _}:
                                                  {==}
                                                case Bk.Term.Typ{_}:
                                                  {==}
                                                case Bk.Term.Min{_, _}:
                                                  {==}
                                                case Bk.Term.All{_, _, _}:
                                                  {==}
                                                case Bk.Term.Lam{_, _}:
                                                  {==}
                                                case Bk.Term.App{_, _, _}:
                                                  {==}
                                                case Bk.Term.Sig{_, _, _}:
                                                  {==}
                                                case Bk.Term.Tup{_, _, _}:
                                                  {==}
                                                case Bk.Term.Prj{_}:
                                                  {==}
                                                case Bk.Term.Enu{_}:
                                                  {==}
                                                case Bk.Term.Mat{_, _, _}:
                                                  {==}
                                                case Bk.Term.Efq{}:
                                                  {==}
                                                case Bk.Term.Eql{_, _, _}:
                                                  {==}
                                                case Bk.Term.Rfl{}:
                                                  {==}
                                                case Bk.Term.Rwt{_, _, _}:
                                                  {==}
                                        case Bk.Term.Var{_}:
                                          {==}
                                        case Bk.Term.Ref{_}:
                                          {==}
                                        case Bk.Term.Ann{_, _}:
                                          {==}
                                        case Bk.Term.Let{_, _, _}:
                                          {==}
                                        case Bk.Term.Typ{_}:
                                          {==}
                                        case Bk.Term.Min{_, _}:
                                          {==}
                                        case Bk.Term.All{_, _, _}:
                                          {==}
                                        case Bk.Term.Lam{_, _}:
                                          {==}
                                        case Bk.Term.App{_, _, _}:
                                          {==}
                                        case Bk.Term.Sig{_, _, _}:
                                          {==}
                                        case Bk.Term.Prj{_}:
                                          {==}
                                        case Bk.Term.Enu{_}:
                                          {==}
                                        case Bk.Term.Lab{_}:
                                          {==}
                                        case Bk.Term.Mat{_, _, _}:
                                          {==}
                                        case Bk.Term.Efq{}:
                                          {==}
                                        case Bk.Term.Eql{_, _, _}:
                                          {==}
                                        case Bk.Term.Rfl{}:
                                          {==}
                                        case Bk.Term.Rwt{_, _, _}:
                                          {==}
                                    case Bk.Term.Var{_}:
                                      {==}
                                    case Bk.Term.Ref{_}:
                                      {==}
                                    case Bk.Term.Ann{_, _}:
                                      {==}
                                    case Bk.Term.Let{_, _, _}:
                                      {==}
                                    case Bk.Term.Typ{_}:
                                      {==}
                                    case Bk.Term.Min{_, _}:
                                      {==}
                                    case Bk.Term.All{_, _, _}:
                                      {==}
                                    case Bk.Term.Lam{_, _}:
                                      {==}
                                    case Bk.Term.App{_, _, _}:
                                      {==}
                                    case Bk.Term.Sig{_, _, _}:
                                      {==}
                                    case Bk.Term.Tup{_, _, _}:
                                      {==}
                                    case Bk.Term.Prj{_}:
                                      {==}
                                    case Bk.Term.Enu{_}:
                                      {==}
                                    case Bk.Term.Mat{_, _, _}:
                                      {==}
                                    case Bk.Term.Efq{}:
                                      {==}
                                    case Bk.Term.Eql{_, _, _}:
                                      {==}
                                    case Bk.Term.Rfl{}:
                                      {==}
                                    case Bk.Term.Rwt{_, _, _}:
                                      {==}
                                case Bk.Term.Var{_}:
                                  {==}
                                case Bk.Term.Ref{_}:
                                  {==}
                                case Bk.Term.Ann{_, _}:
                                  {==}
                                case Bk.Term.Let{_, _, _}:
                                  {==}
                                case Bk.Term.Typ{_}:
                                  {==}
                                case Bk.Term.Min{_, _}:
                                  {==}
                                case Bk.Term.All{_, _, _}:
                                  {==}
                                case Bk.Term.Lam{_, _}:
                                  {==}
                                case Bk.Term.App{_, _, _}:
                                  {==}
                                case Bk.Term.Sig{_, _, _}:
                                  {==}
                                case Bk.Term.Tup{_, _, _}:
                                  {==}
                                case Bk.Term.Prj{_}:
                                  {==}
                                case Bk.Term.Enu{_}:
                                  {==}
                                case Bk.Term.Mat{_, _, _}:
                                  {==}
                                case Bk.Term.Efq{}:
                                  {==}
                                case Bk.Term.Eql{_, _, _}:
                                  {==}
                                case Bk.Term.Rfl{}:
                                  {==}
                                case Bk.Term.Rwt{_, _, _}:
                                  {==}
                        case Bk.Term.Var{_}:
                          {==}
                        case Bk.Term.Ref{_}:
                          {==}
                        case Bk.Term.Ann{_, _}:
                          {==}
                        case Bk.Term.Let{_, _, _}:
                          {==}
                        case Bk.Term.Typ{_}:
                          {==}
                        case Bk.Term.Min{_, _}:
                          {==}
                        case Bk.Term.All{_, _, _}:
                          {==}
                        case Bk.Term.Lam{_, _}:
                          {==}
                        case Bk.Term.App{_, _, _}:
                          {==}
                        case Bk.Term.Sig{_, _, _}:
                          {==}
                        case Bk.Term.Prj{_}:
                          {==}
                        case Bk.Term.Enu{_}:
                          {==}
                        case Bk.Term.Lab{_}:
                          {==}
                        case Bk.Term.Mat{_, _, _}:
                          {==}
                        case Bk.Term.Efq{}:
                          {==}
                        case Bk.Term.Eql{_, _, _}:
                          {==}
                        case Bk.Term.Rfl{}:
                          {==}
                        case Bk.Term.Rwt{_, _, _}:
                          {==}
                case Bk.Term.Var{_}:
                  {==}
                case Bk.Term.Ref{_}:
                  {==}
                case Bk.Term.Ann{_, _}:
                  {==}
                case Bk.Term.Let{_, _, _}:
                  {==}
                case Bk.Term.Typ{_}:
                  {==}
                case Bk.Term.Min{_, _}:
                  {==}
                case Bk.Term.All{_, _, _}:
                  {==}
                case Bk.Term.Lam{_, _}:
                  {==}
                case Bk.Term.App{_, _, _}:
                  {==}
                case Bk.Term.Sig{_, _, _}:
                  {==}
                case Bk.Term.Prj{_}:
                  {==}
                case Bk.Term.Enu{_}:
                  {==}
                case Bk.Term.Lab{_}:
                  {==}
                case Bk.Term.Mat{_, _, _}:
                  {==}
                case Bk.Term.Efq{}:
                  {==}
                case Bk.Term.Eql{_, _, _}:
                  {==}
                case Bk.Term.Rfl{}:
                  {==}
                case Bk.Term.Rwt{_, _, _}:
                  {==}
            case Bk.Term.Var{_}:
              {==}
            case Bk.Term.Ref{_}:
              {==}
            case Bk.Term.Ann{_, _}:
              {==}
            case Bk.Term.Let{_, _, _}:
              {==}
            case Bk.Term.Typ{_}:
              {==}
            case Bk.Term.Min{_, _}:
              {==}
            case Bk.Term.All{_, _, _}:
              {==}
            case Bk.Term.Lam{_, _}:
              {==}
            case Bk.Term.App{_, _, _}:
              {==}
            case Bk.Term.Sig{_, _, _}:
              {==}
            case Bk.Term.Tup{_, _, _}:
              {==}
            case Bk.Term.Prj{_}:
              {==}
            case Bk.Term.Enu{_}:
              {==}
            case Bk.Term.Mat{_, _, _}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{_, _, _}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{_, _, _}:
              {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def canon.unword(+n: Nat, +t: Bk.Term) -> {Pg.Program.unword(n, C.Canon.term(t, 0n)) == Pg.Program.unword(n, t) : Maybe<&2, Word(n)>}:
  match n:
    case 0n:
      canon.unword0(t)
    case 1n+p:
      canon.unword.s(p, t, w => canon.unword(p, w))

def canon.unbytes(+t: Bk.Term) -> {Pg.Program.unbytes(C.Canon.term(t, 0n)) == Pg.Program.unbytes(t) : Maybe<&2, List<&2, Word(8n)>>}:
  match t:
    case Bk.Term.Tup{q1, a1, b1}:
      match q1:
        case Bk.Quan.Q0{}:
          {==}
        case Bk.Quan.Q2{}:
          {==}
        case Bk.Quan.Q1{}:
          match a1:
            case Bk.Term.Lab{k}:
              match b1:
                case Bk.Term.Lab{u}:
                  {==}
                case Bk.Term.Tup{q2, w, b2}:
                  match q2:
                    case Bk.Quan.Q0{}:
                      {==}
                    case Bk.Quan.Q2{}:
                      {==}
                    case Bk.Quan.Q1{}:
                      match b2:
                        case Bk.Term.Tup{q3, rest, b3}:
                          match q3:
                            case Bk.Quan.Q0{}:
                              {==}
                            case Bk.Quan.Q2{}:
                              {==}
                            case Bk.Quan.Q1{}:
                              match b3:
                                case Bk.Term.Lab{u}:
                                  %canon.unword(8n, w) :
                                    {Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()),
                                      Pg.Program.unword(8n, C.Canon.term(w, 0n)), Pg.Program.unbytes(C.Canon.term(rest, 0n))) ==
                                     Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()),
                                      _, Pg.Program.unbytes(rest)) : Maybe<&2, List<&2, Word(8n)>>}
                                  %canon.unbytes(rest) :
                                    {Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()),
                                      Pg.Program.unword(8n, C.Canon.term(w, 0n)), Pg.Program.unbytes(C.Canon.term(rest, 0n))) ==
                                     Pg.Program.unbytes.con(Sd.Name.is_eq(k, Pg.Program.name.con()) && Sd.Name.is_eq(u, Pg.Program.name.unit()),
                                      Pg.Program.unword(8n, C.Canon.term(w, 0n)), _) : Maybe<&2, List<&2, Word(8n)>>}
                                  {==}
                                case Bk.Term.Var{_}:
                                  {==}
                                case Bk.Term.Ref{_}:
                                  {==}
                                case Bk.Term.Ann{_, _}:
                                  {==}
                                case Bk.Term.Let{_, _, _}:
                                  {==}
                                case Bk.Term.Typ{_}:
                                  {==}
                                case Bk.Term.Min{_, _}:
                                  {==}
                                case Bk.Term.All{_, _, _}:
                                  {==}
                                case Bk.Term.Lam{_, _}:
                                  {==}
                                case Bk.Term.App{_, _, _}:
                                  {==}
                                case Bk.Term.Sig{_, _, _}:
                                  {==}
                                case Bk.Term.Tup{_, _, _}:
                                  {==}
                                case Bk.Term.Prj{_}:
                                  {==}
                                case Bk.Term.Enu{_}:
                                  {==}
                                case Bk.Term.Mat{_, _, _}:
                                  {==}
                                case Bk.Term.Efq{}:
                                  {==}
                                case Bk.Term.Eql{_, _, _}:
                                  {==}
                                case Bk.Term.Rfl{}:
                                  {==}
                                case Bk.Term.Rwt{_, _, _}:
                                  {==}
                        case Bk.Term.Var{_}:
                          {==}
                        case Bk.Term.Ref{_}:
                          {==}
                        case Bk.Term.Ann{_, _}:
                          {==}
                        case Bk.Term.Let{_, _, _}:
                          {==}
                        case Bk.Term.Typ{_}:
                          {==}
                        case Bk.Term.Min{_, _}:
                          {==}
                        case Bk.Term.All{_, _, _}:
                          {==}
                        case Bk.Term.Lam{_, _}:
                          {==}
                        case Bk.Term.App{_, _, _}:
                          {==}
                        case Bk.Term.Sig{_, _, _}:
                          {==}
                        case Bk.Term.Prj{_}:
                          {==}
                        case Bk.Term.Enu{_}:
                          {==}
                        case Bk.Term.Lab{_}:
                          {==}
                        case Bk.Term.Mat{_, _, _}:
                          {==}
                        case Bk.Term.Efq{}:
                          {==}
                        case Bk.Term.Eql{_, _, _}:
                          {==}
                        case Bk.Term.Rfl{}:
                          {==}
                        case Bk.Term.Rwt{_, _, _}:
                          {==}
                case Bk.Term.Var{_}:
                  {==}
                case Bk.Term.Ref{_}:
                  {==}
                case Bk.Term.Ann{_, _}:
                  {==}
                case Bk.Term.Let{_, _, _}:
                  {==}
                case Bk.Term.Typ{_}:
                  {==}
                case Bk.Term.Min{_, _}:
                  {==}
                case Bk.Term.All{_, _, _}:
                  {==}
                case Bk.Term.Lam{_, _}:
                  {==}
                case Bk.Term.App{_, _, _}:
                  {==}
                case Bk.Term.Sig{_, _, _}:
                  {==}
                case Bk.Term.Prj{_}:
                  {==}
                case Bk.Term.Enu{_}:
                  {==}
                case Bk.Term.Mat{_, _, _}:
                  {==}
                case Bk.Term.Efq{}:
                  {==}
                case Bk.Term.Eql{_, _, _}:
                  {==}
                case Bk.Term.Rfl{}:
                  {==}
                case Bk.Term.Rwt{_, _, _}:
                  {==}
            case Bk.Term.Var{_}:
              {==}
            case Bk.Term.Ref{_}:
              {==}
            case Bk.Term.Ann{_, _}:
              {==}
            case Bk.Term.Let{_, _, _}:
              {==}
            case Bk.Term.Typ{_}:
              {==}
            case Bk.Term.Min{_, _}:
              {==}
            case Bk.Term.All{_, _, _}:
              {==}
            case Bk.Term.Lam{_, _}:
              {==}
            case Bk.Term.App{_, _, _}:
              {==}
            case Bk.Term.Sig{_, _, _}:
              {==}
            case Bk.Term.Tup{_, _, _}:
              {==}
            case Bk.Term.Prj{_}:
              {==}
            case Bk.Term.Enu{_}:
              {==}
            case Bk.Term.Mat{_, _, _}:
              {==}
            case Bk.Term.Efq{}:
              {==}
            case Bk.Term.Eql{_, _, _}:
              {==}
            case Bk.Term.Rfl{}:
              {==}
            case Bk.Term.Rwt{_, _, _}:
              {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def canon.result.if(ok: Bool, +v: Bk.Term) ->
  {Pg.Program.result.if(ok, C.Canon.term(v, 0n)) == Pg.Program.result.if(ok, v) : Maybe<&2, List<&2, Word(8n)>>}:
  match ok:
    case True{}:
      canon.unbytes(v)
    case False{}:
      {==}

def C.canon.result(ds, r):
  match r:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(Bool, El.Eval.vals(ds, C.Canon.term(v, 0n), False{}), El.Eval.vals(ds, v, False{}), C.canon.vals(ds, v, 0n, False{})) :
        {Pg.Program.result.if(_, C.Canon.term(v, 0n)) == Pg.Program.result.if(El.Eval.vals(ds, v, False{}), v) : Maybe<&2, List<&2, Word(8n)>>}
      canon.result.if(El.Eval.vals(ds, v, False{}), v)

# Step and steps
# --------------

def canon.inst(+b: Bk.Term, +y: Bk.Term) ->
  {C.Canon.term(El.Term.inst(C.Canon.term(b, 1n), C.Canon.term(y, 0n)), 0n) == C.Canon.term(El.Term.inst(b, y), 0n) : Bk.Term}:
  Equal.trans(Bk.Term,
    C.Canon.term(El.Term.subst(C.Canon.term(b, 1n), [C.Canon.term(y, 0n)], 0n), 0n),
    C.Canon.term(El.Term.subst(b, [C.Canon.term(y, 0n)], 0n), 0n),
    C.Canon.term(El.Term.subst(b, [y], 0n), 0n),
    C.canon.subst(b, [C.Canon.term(y, 0n)], 0n),
    canon.subst.rel(b, [C.Canon.term(y, 0n)], [y], 0n, 0n,
      Equal.cong(Bk.Term, List<&2, Bk.Term>, z => Con{z, Nil{}},
        C.Canon.term(C.Canon.term(y, 0n), 0n), C.Canon.term(y, 0n), C.canon.idem(y, 0n))))

def canon.call_of(ok: Bool, w: Maybe<Maybe<Bk.Term>>) -> Maybe<Bk.Term>:
  match ok w:
    case True{} Some{Some{u}}:
      Some{u}
    case _ _:
      None{}

def canon.call_opt(ok: Bool, r: Maybe<Maybe<Bk.Term>>) ->
  {C.Canon.opt(El.Eval.call.if(ok, r)) == canon.call_of(ok, canon.walk_at(0n, r)) : Maybe<Bk.Term>}:
  match ok:
    case False{}:
      match r:
        case None{}:
          {==}
        case Some{None{}}:
          {==}
        case Some{Some{_}}:
          {==}
    case True{}:
      match r:
        case None{}:
          {==}
        case Some{None{}}:
          {==}
        case Some{Some{_}}:
          {==}

def canon.call(+ds: List<&2, Bk.Def>, +t: Bk.Term) ->
  {C.Canon.opt(El.Eval.call(ds, C.Canon.term(t, 0n))) == C.Canon.opt(El.Eval.call(ds, t)) : Maybe<Bk.Term>}:
  Equal.trans(Maybe<Bk.Term>,
    C.Canon.opt(El.Eval.call(ds, C.Canon.term(t, 0n))),
    canon.call_of(El.Eval.vals(ds, C.Canon.term(t, 0n), True{}), canon.walk_at(0n, El.Eval.callWalk(ds, C.Canon.term(t, 0n)))),
    C.Canon.opt(El.Eval.call(ds, t)),
    canon.call_opt(El.Eval.vals(ds, C.Canon.term(t, 0n), True{}), El.Eval.callWalk(ds, C.Canon.term(t, 0n))),
    Equal.trans(Maybe<Bk.Term>,
      canon.call_of(El.Eval.vals(ds, C.Canon.term(t, 0n), True{}), canon.walk_at(0n, El.Eval.callWalk(ds, C.Canon.term(t, 0n)))),
      canon.call_of(El.Eval.vals(ds, t, True{}), canon.walk_at(0n, El.Eval.callWalk(ds, t))),
      C.Canon.opt(El.Eval.call(ds, t)),
      Equal.trans(Maybe<Bk.Term>,
        canon.call_of(El.Eval.vals(ds, C.Canon.term(t, 0n), True{}), canon.walk_at(0n, El.Eval.callWalk(ds, C.Canon.term(t, 0n)))),
        canon.call_of(El.Eval.vals(ds, t, True{}), canon.walk_at(0n, El.Eval.callWalk(ds, C.Canon.term(t, 0n)))),
        canon.call_of(El.Eval.vals(ds, t, True{}), canon.walk_at(0n, El.Eval.callWalk(ds, t))),
        Equal.cong(Bool, Maybe<Bk.Term>, z => canon.call_of(z, canon.walk_at(0n, El.Eval.callWalk(ds, C.Canon.term(t, 0n)))),
          El.Eval.vals(ds, C.Canon.term(t, 0n), True{}), El.Eval.vals(ds, t, True{}), C.canon.vals(ds, t, 0n, True{})),
        Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Bk.Term>, z => canon.call_of(El.Eval.vals(ds, t, True{}), z),
          canon.walk_at(0n, El.Eval.callWalk(ds, C.Canon.term(t, 0n))), canon.walk_at(0n, El.Eval.callWalk(ds, t)),
          canon.callWalk(ds, t, 0n))),
      Equal.sym(Maybe<Bk.Term>,
        C.Canon.opt(El.Eval.call(ds, t)),
        canon.call_of(El.Eval.vals(ds, t, True{}), canon.walk_at(0n, El.Eval.callWalk(ds, t))),
        canon.call_opt(El.Eval.vals(ds, t, True{}), El.Eval.callWalk(ds, t)))))

def canon.redex.if_eq(b: Bool, +u1: Bk.Term, +u2: Bk.Term,
  eu: {C.Canon.term(u1, 0n) == C.Canon.term(u2, 0n) : Bk.Term}) ->
  {C.Canon.opt(El.Eval.redex.if(b, u1)) == C.Canon.opt(El.Eval.redex.if(b, u2)) : Maybe<Bk.Term>}:
  match b:
    case True{}:
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, C.Canon.term(u1, 0n), C.Canon.term(u2, 0n), eu)
    case False{}:
      {==}

def canon.redex.pick_eq(b: Bool, +h1: Bk.Term, +h2: Bk.Term, +m1: Bk.Term, +m2: Bk.Term,
  eh: {C.Canon.term(h1, 0n) == C.Canon.term(h2, 0n) : Bk.Term},
  em: {C.Canon.term(m1, 0n) == C.Canon.term(m2, 0n) : Bk.Term}) ->
  {C.Canon.term(El.Eval.redex.pick(b, h1, m1), 0n) == C.Canon.term(El.Eval.redex.pick(b, h2, m2), 0n) : Bk.Term}:
  match b:
    case True{}:
      eh
    case False{}:
      em

def canon.redex(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term) ->
  {C.Canon.opt(El.Eval.redex(ds, q, C.Canon.term(f, 0n), C.Canon.term(x, 0n))) == C.Canon.opt(El.Eval.redex(ds, q, f, x)) : Maybe<Bk.Term>}:
  match f:
    case Bk.Term.Lam{p, b}:
      %Equal.sym(Bool, El.Quan.binds(p, q, C.Canon.term(x, 0n)), El.Quan.binds(p, q, x),
        canon.binds.eq(p, q, q, C.Canon.term(x, 0n), x, 0n, {==}, C.canon.idem(x, 0n))) :
        {C.Canon.opt(El.Eval.redex.if(_, El.Term.inst(C.Canon.term(b, 1n), C.Canon.term(x, 0n)))) ==
         C.Canon.opt(El.Eval.redex.if(El.Quan.binds(p, q, x), El.Term.inst(b, x))) : Maybe<Bk.Term>}
      canon.redex.if_eq(El.Quan.binds(p, q, x),
        El.Term.inst(C.Canon.term(b, 1n), C.Canon.term(x, 0n)), El.Term.inst(b, x), canon.inst(b, x))
    case Bk.Term.Prj{h}:
      match x:
        case Bk.Term.Tup{r, a, b}:
          canon.redex.if_eq(El.Quan.live(q),
            Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), C.Canon.term(h, 0n), C.Canon.term(a, 0n)}, C.Canon.term(b, 0n)},
            Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b},
            C.canon.idem(Bk.Term.App{q, Bk.Term.App{El.Quan.fld(r, q), h, a}, b}, 0n))
        case Bk.Term.Var{z0}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Var{z0}})
        case Bk.Term.Ref{z0}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Ref{z0}})
        case Bk.Term.Ann{z0, z1}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Ann{z0, z1}})
        case Bk.Term.Let{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Let{z0, z1, z2}})
        case Bk.Term.Typ{z0}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Typ{z0}})
        case Bk.Term.Min{z0, z1}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Min{z0, z1}})
        case Bk.Term.All{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.All{z0, z1, z2}})
        case Bk.Term.Lam{z0, z1}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Lam{z0, z1}})
        case Bk.Term.App{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.App{z0, z1, z2}})
        case Bk.Term.Sig{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Sig{z0, z1, z2}})
        case Bk.Term.Prj{z0}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Prj{z0}})
        case Bk.Term.Enu{z0}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Enu{z0}})
        case Bk.Term.Lab{z0}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Lab{z0}})
        case Bk.Term.Mat{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Mat{z0, z1, z2}})
        case Bk.Term.Efq{}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Efq{}})
        case Bk.Term.Eql{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Eql{z0, z1, z2}})
        case Bk.Term.Rfl{}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Rfl{}})
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Rwt{z0, z1, z2}})
    case Bk.Term.Mat{k, h, m}:
      match x:
        case Bk.Term.Lab{j}:
          canon.redex.if_eq(El.Quan.live(q),
            El.Eval.redex.pick(Sd.Name.is_eq(j, k), C.Canon.term(h, 0n), Bk.Term.App{q, C.Canon.term(m, 0n), Bk.Term.Lab{j}}),
            El.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}}),
            canon.redex.pick_eq(Sd.Name.is_eq(j, k), C.Canon.term(h, 0n), h,
              Bk.Term.App{q, C.Canon.term(m, 0n), Bk.Term.Lab{j}}, Bk.Term.App{q, m, Bk.Term.Lab{j}},
              C.canon.idem(h, 0n), C.canon.idem(Bk.Term.App{q, m, Bk.Term.Lab{j}}, 0n)))
        case Bk.Term.Var{z0}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Var{z0}})
        case Bk.Term.Ref{z0}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Ref{z0}})
        case Bk.Term.Ann{z0, z1}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Ann{z0, z1}})
        case Bk.Term.Let{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Let{z0, z1, z2}})
        case Bk.Term.Typ{z0}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Typ{z0}})
        case Bk.Term.Min{z0, z1}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Min{z0, z1}})
        case Bk.Term.All{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.All{z0, z1, z2}})
        case Bk.Term.Lam{z0, z1}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lam{z0, z1}})
        case Bk.Term.App{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.App{z0, z1, z2}})
        case Bk.Term.Sig{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Sig{z0, z1, z2}})
        case Bk.Term.Tup{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Tup{z0, z1, z2}})
        case Bk.Term.Prj{z0}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Prj{z0}})
        case Bk.Term.Enu{z0}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Enu{z0}})
        case Bk.Term.Mat{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{z0, z1, z2}})
        case Bk.Term.Efq{}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Efq{}})
        case Bk.Term.Eql{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Eql{z0, z1, z2}})
        case Bk.Term.Rfl{}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Rfl{}})
        case Bk.Term.Rwt{z0, z1, z2}:
          canon.call(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Rwt{z0, z1, z2}})
    case Bk.Term.Var{z0}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Var{z0}, x})
    case Bk.Term.Ref{z0}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Ref{z0}, x})
    case Bk.Term.Ann{z0, z1}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Ann{z0, z1}, x})
    case Bk.Term.Let{z0, z1, z2}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Let{z0, z1, z2}, x})
    case Bk.Term.Typ{z0}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Typ{z0}, x})
    case Bk.Term.Min{z0, z1}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Min{z0, z1}, x})
    case Bk.Term.All{z0, z1, z2}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.All{z0, z1, z2}, x})
    case Bk.Term.App{z0, z1, z2}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, x})
    case Bk.Term.Sig{z0, z1, z2}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Sig{z0, z1, z2}, x})
    case Bk.Term.Tup{z0, z1, z2}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Tup{z0, z1, z2}, x})
    case Bk.Term.Enu{z0}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Enu{z0}, x})
    case Bk.Term.Lab{z0}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Lab{z0}, x})
    case Bk.Term.Efq{}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Efq{}, x})
    case Bk.Term.Eql{z0, z1, z2}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Eql{z0, z1, z2}, x})
    case Bk.Term.Rfl{}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Rfl{}, x})
    case Bk.Term.Rwt{z0, z1, z2}:
      canon.call(ds, Bk.Term.App{q, Bk.Term.Rwt{z0, z1, z2}, x})

def canon.opt.tag(r: Maybe<Bk.Term>) -> Bool:
  match r:
    case Some{_}:
      True{}
    case None{}:
      False{}

def canon.opt.val(r: Maybe<Bk.Term>) -> Bk.Term:
  match r:
    case Some{t}:
      t
    case None{}:
      Bk.Term.Efq{}

def canon.opt.some_none(-G: Type, -a: Bk.Term, e: {Some{a} == None{} : Maybe<Bk.Term>}) -> G:
  canon.ff(G, Equal.sym(Bool, True{}, False{}, Equal.cong(Maybe<Bk.Term>, Bool, canon.opt.tag, Some{a}, None{}, e)))

def canon.opt.none_some(-G: Type, -a: Bk.Term, e: {None{} == Some{a} : Maybe<Bk.Term>}) -> G:
  canon.ff(G, Equal.cong(Maybe<Bk.Term>, Bool, canon.opt.tag, None{}, Some{a}, e))

def canon.opt.some_eq(+a: Bk.Term, +b: Bk.Term, e: {Some{a} == Some{b} : Maybe<Bk.Term>}) -> {a == b : Bk.Term}:
  Equal.cong(Maybe<Bk.Term>, Bk.Term, canon.opt.val, Some{a}, Some{b}, e)

def canon.step.app(+q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  sf1: Maybe<Bk.Term>, sf2: Maybe<Bk.Term>, vf: Bool, live: Bool,
  sx1: Maybe<Bk.Term>, sx2: Maybe<Bk.Term>, vx: Bool,
  -r1: Maybe<Bk.Term>, -r2: Maybe<Bk.Term>,
  hsf: {C.Canon.opt(sf1) == C.Canon.opt(sf2) : Maybe<Bk.Term>},
  hsx: {C.Canon.opt(sx1) == C.Canon.opt(sx2) : Maybe<Bk.Term>},
  hr: {C.Canon.opt(r1) == C.Canon.opt(r2) : Maybe<Bk.Term>}) ->
  {C.Canon.opt(El.Eval.step.app(q, C.Canon.term(f, 0n), C.Canon.term(x, 0n), sf1, vf, live, sx1, vx, r1)) ==
   C.Canon.opt(El.Eval.step.app(q, f, x, sf2, vf, live, sx2, vx, r2)) : Maybe<Bk.Term>}:
  match sf1 sf2:
    case Some{f1} Some{f2}:
      +ef = canon.opt.some_eq(C.Canon.term(f1, 0n), C.Canon.term(f2, 0n), hsf)
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z},
        Bk.Term.App{q, C.Canon.term(f1, 0n), C.Canon.term(C.Canon.term(x, 0n), 0n)},
        Bk.Term.App{q, C.Canon.term(f2, 0n), C.Canon.term(x, 0n)},
        Equal.trans(Bk.Term,
          Bk.Term.App{q, C.Canon.term(f1, 0n), C.Canon.term(C.Canon.term(x, 0n), 0n)},
          Bk.Term.App{q, C.Canon.term(f2, 0n), C.Canon.term(C.Canon.term(x, 0n), 0n)},
          Bk.Term.App{q, C.Canon.term(f2, 0n), C.Canon.term(x, 0n)},
          Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, z, C.Canon.term(C.Canon.term(x, 0n), 0n)},
            C.Canon.term(f1, 0n), C.Canon.term(f2, 0n), ef),
          Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, C.Canon.term(f2, 0n), z},
            C.Canon.term(C.Canon.term(x, 0n), 0n), C.Canon.term(x, 0n), C.canon.idem(x, 0n))))
    case Some{f1} None{}:
      canon.opt.some_none(
        {Some{Bk.Term.App{q, C.Canon.term(f1, 0n), C.Canon.term(C.Canon.term(x, 0n), 0n)}} ==
         C.Canon.opt(El.Eval.step.app(q, f, x, None{}, vf, live, sx2, vx, r2)) : Maybe<Bk.Term>},
        C.Canon.term(f1, 0n), hsf)
    case None{} Some{f2}:
      canon.opt.none_some(
        {C.Canon.opt(El.Eval.step.app(q, C.Canon.term(f, 0n), C.Canon.term(x, 0n), None{}, vf, live, sx1, vx, r1)) ==
         Some{Bk.Term.App{q, C.Canon.term(f2, 0n), C.Canon.term(x, 0n)}} : Maybe<Bk.Term>},
        C.Canon.term(f2, 0n), hsf)
    case None{} None{}:
      match vf:
        case False{}:
          {==}
        case True{}:
          match live:
            case False{}:
              hr
            case True{}:
              match sx1 sx2:
                case Some{x1} Some{x2}:
                  +ex = canon.opt.some_eq(C.Canon.term(x1, 0n), C.Canon.term(x2, 0n), hsx)
                  Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z},
                    Bk.Term.App{q, C.Canon.term(C.Canon.term(f, 0n), 0n), C.Canon.term(x1, 0n)},
                    Bk.Term.App{q, C.Canon.term(f, 0n), C.Canon.term(x2, 0n)},
                    Equal.trans(Bk.Term,
                      Bk.Term.App{q, C.Canon.term(C.Canon.term(f, 0n), 0n), C.Canon.term(x1, 0n)},
                      Bk.Term.App{q, C.Canon.term(f, 0n), C.Canon.term(x1, 0n)},
                      Bk.Term.App{q, C.Canon.term(f, 0n), C.Canon.term(x2, 0n)},
                      Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, z, C.Canon.term(x1, 0n)},
                        C.Canon.term(C.Canon.term(f, 0n), 0n), C.Canon.term(f, 0n), C.canon.idem(f, 0n)),
                      Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.App{q, C.Canon.term(f, 0n), z},
                        C.Canon.term(x1, 0n), C.Canon.term(x2, 0n), ex)))
                case Some{x1} None{}:
                  canon.opt.some_none(
                    {Some{Bk.Term.App{q, C.Canon.term(C.Canon.term(f, 0n), 0n), C.Canon.term(x1, 0n)}} ==
                     C.Canon.opt(El.Eval.step.app(q, f, x, None{}, True{}, True{}, None{}, vx, r2)) : Maybe<Bk.Term>},
                    C.Canon.term(x1, 0n), hsx)
                case None{} Some{x2}:
                  canon.opt.none_some(
                    {C.Canon.opt(El.Eval.step.app(q, C.Canon.term(f, 0n), C.Canon.term(x, 0n), None{}, True{}, True{}, None{}, vx, r1)) ==
                     Some{Bk.Term.App{q, C.Canon.term(f, 0n), C.Canon.term(x2, 0n)}} : Maybe<Bk.Term>},
                    C.Canon.term(x2, 0n), hsx)
                case None{} None{}:
                  match vx:
                    case True{}:
                      hr
                    case False{}:
                      {==}

def canon.step.unlet(fits: Bool, +f: Bk.Term, +v: Bk.Term) ->
  {C.Canon.opt(El.Eval.step.unlet(fits, C.Canon.term(f, 1n), C.Canon.term(v, 0n))) ==
   C.Canon.opt(El.Eval.step.unlet(fits, f, v)) : Maybe<Bk.Term>}:
  match fits:
    case True{}:
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z},
        C.Canon.term(El.Term.inst(C.Canon.term(f, 1n), C.Canon.term(v, 0n)), 0n),
        C.Canon.term(El.Term.inst(f, v), 0n),
        canon.inst(f, v))
    case False{}:
      {==}

def canon.step.let(+q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, live: Bool,
  sv1: Maybe<Bk.Term>, sv2: Maybe<Bk.Term>, vv: Bool, fits: Bool,
  hsv: {C.Canon.opt(sv1) == C.Canon.opt(sv2) : Maybe<Bk.Term>}) ->
  {C.Canon.opt(El.Eval.step.let(q, C.Canon.term(v, 0n), C.Canon.term(f, 1n), live, sv1, vv, fits)) ==
   C.Canon.opt(El.Eval.step.let(q, v, f, live, sv2, vv, fits)) : Maybe<Bk.Term>}:
  match live:
    case False{}:
      canon.step.unlet(fits, f, v)
    case True{}:
      match sv1 sv2:
        case Some{v1} Some{v2}:
          +ev = canon.opt.some_eq(C.Canon.term(v1, 0n), C.Canon.term(v2, 0n), hsv)
          Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z},
            Bk.Term.Let{q, C.Canon.term(v1, 0n), C.Canon.term(C.Canon.term(f, 1n), 1n)},
            Bk.Term.Let{q, C.Canon.term(v2, 0n), C.Canon.term(f, 1n)},
            Equal.trans(Bk.Term,
              Bk.Term.Let{q, C.Canon.term(v1, 0n), C.Canon.term(C.Canon.term(f, 1n), 1n)},
              Bk.Term.Let{q, C.Canon.term(v2, 0n), C.Canon.term(C.Canon.term(f, 1n), 1n)},
              Bk.Term.Let{q, C.Canon.term(v2, 0n), C.Canon.term(f, 1n)},
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Let{q, z, C.Canon.term(C.Canon.term(f, 1n), 1n)},
                C.Canon.term(v1, 0n), C.Canon.term(v2, 0n), ev),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Let{q, C.Canon.term(v2, 0n), z},
                C.Canon.term(C.Canon.term(f, 1n), 1n), C.Canon.term(f, 1n), C.canon.idem(f, 1n))))
        case Some{v1} None{}:
          canon.opt.some_none(
            {Some{Bk.Term.Let{q, C.Canon.term(v1, 0n), C.Canon.term(C.Canon.term(f, 1n), 1n)}} ==
             C.Canon.opt(El.Eval.step.let(q, v, f, True{}, None{}, vv, fits)) : Maybe<Bk.Term>},
            C.Canon.term(v1, 0n), hsv)
        case None{} Some{v2}:
          canon.opt.none_some(
            {C.Canon.opt(El.Eval.step.let(q, C.Canon.term(v, 0n), C.Canon.term(f, 1n), True{}, None{}, vv, fits)) ==
             Some{Bk.Term.Let{q, C.Canon.term(v2, 0n), C.Canon.term(f, 1n)}} : Maybe<Bk.Term>},
            C.Canon.term(v2, 0n), hsv)
        case None{} None{}:
          match vv:
            case True{}:
              canon.step.unlet(fits, f, v)
            case False{}:
              {==}

def canon.step.tup_b(+q: Bk.Quan, +a: Bk.Term, sb1: Maybe<Bk.Term>, sb2: Maybe<Bk.Term>,
  hsb: {C.Canon.opt(sb1) == C.Canon.opt(sb2) : Maybe<Bk.Term>}) ->
  {C.Canon.opt(El.Eval.step.tup_b(q, C.Canon.term(a, 0n), sb1)) ==
   C.Canon.opt(El.Eval.step.tup_b(q, a, sb2)) : Maybe<Bk.Term>}:
  match sb1 sb2:
    case Some{b1} Some{b2}:
      +eb = canon.opt.some_eq(C.Canon.term(b1, 0n), C.Canon.term(b2, 0n), hsb)
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z},
        Bk.Term.Tup{q, C.Canon.term(C.Canon.term(a, 0n), 0n), C.Canon.term(b1, 0n)},
        Bk.Term.Tup{q, C.Canon.term(a, 0n), C.Canon.term(b2, 0n)},
        Equal.trans(Bk.Term,
          Bk.Term.Tup{q, C.Canon.term(C.Canon.term(a, 0n), 0n), C.Canon.term(b1, 0n)},
          Bk.Term.Tup{q, C.Canon.term(a, 0n), C.Canon.term(b1, 0n)},
          Bk.Term.Tup{q, C.Canon.term(a, 0n), C.Canon.term(b2, 0n)},
          Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{q, z, C.Canon.term(b1, 0n)},
            C.Canon.term(C.Canon.term(a, 0n), 0n), C.Canon.term(a, 0n), C.canon.idem(a, 0n)),
          Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{q, C.Canon.term(a, 0n), z},
            C.Canon.term(b1, 0n), C.Canon.term(b2, 0n), eb)))
    case Some{b1} None{}:
      canon.opt.some_none(
        {Some{Bk.Term.Tup{q, C.Canon.term(C.Canon.term(a, 0n), 0n), C.Canon.term(b1, 0n)}} == None{} : Maybe<Bk.Term>},
        C.Canon.term(b1, 0n), hsb)
    case None{} Some{b2}:
      canon.opt.none_some(
        {None{} == Some{Bk.Term.Tup{q, C.Canon.term(a, 0n), C.Canon.term(b2, 0n)}} : Maybe<Bk.Term>},
        C.Canon.term(b2, 0n), hsb)
    case None{} None{}:
      {==}

def canon.step.tup(+q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, live: Bool,
  sa1: Maybe<Bk.Term>, sa2: Maybe<Bk.Term>, va: Bool,
  sb1: Maybe<Bk.Term>, sb2: Maybe<Bk.Term>,
  hsa: {C.Canon.opt(sa1) == C.Canon.opt(sa2) : Maybe<Bk.Term>},
  hsb: {C.Canon.opt(sb1) == C.Canon.opt(sb2) : Maybe<Bk.Term>}) ->
  {C.Canon.opt(El.Eval.step.tup(q, C.Canon.term(a, 0n), C.Canon.term(b, 0n), live, sa1, va, sb1)) ==
   C.Canon.opt(El.Eval.step.tup(q, a, b, live, sa2, va, sb2)) : Maybe<Bk.Term>}:
  match live:
    case False{}:
      canon.step.tup_b(q, a, sb1, sb2, hsb)
    case True{}:
      match sa1 sa2:
        case Some{a1} Some{a2}:
          +ea = canon.opt.some_eq(C.Canon.term(a1, 0n), C.Canon.term(a2, 0n), hsa)
          Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z},
            Bk.Term.Tup{q, C.Canon.term(a1, 0n), C.Canon.term(C.Canon.term(b, 0n), 0n)},
            Bk.Term.Tup{q, C.Canon.term(a2, 0n), C.Canon.term(b, 0n)},
            Equal.trans(Bk.Term,
              Bk.Term.Tup{q, C.Canon.term(a1, 0n), C.Canon.term(C.Canon.term(b, 0n), 0n)},
              Bk.Term.Tup{q, C.Canon.term(a2, 0n), C.Canon.term(C.Canon.term(b, 0n), 0n)},
              Bk.Term.Tup{q, C.Canon.term(a2, 0n), C.Canon.term(b, 0n)},
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{q, z, C.Canon.term(C.Canon.term(b, 0n), 0n)},
                C.Canon.term(a1, 0n), C.Canon.term(a2, 0n), ea),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{q, C.Canon.term(a2, 0n), z},
                C.Canon.term(C.Canon.term(b, 0n), 0n), C.Canon.term(b, 0n), C.canon.idem(b, 0n))))
        case Some{a1} None{}:
          canon.opt.some_none(
            {Some{Bk.Term.Tup{q, C.Canon.term(a1, 0n), C.Canon.term(C.Canon.term(b, 0n), 0n)}} ==
             C.Canon.opt(El.Eval.step.tup(q, a, b, True{}, None{}, va, sb2)) : Maybe<Bk.Term>},
            C.Canon.term(a1, 0n), hsa)
        case None{} Some{a2}:
          canon.opt.none_some(
            {C.Canon.opt(El.Eval.step.tup(q, C.Canon.term(a, 0n), C.Canon.term(b, 0n), True{}, None{}, va, sb1)) ==
             Some{Bk.Term.Tup{q, C.Canon.term(a2, 0n), C.Canon.term(b, 0n)}} : Maybe<Bk.Term>},
            C.Canon.term(a2, 0n), hsa)
        case None{} None{}:
          match va:
            case True{}:
              canon.step.tup_b(q, a, sb1, sb2, hsb)
            case False{}:
              {==}

def canon.cast(+e: Bk.Term, +f: Bk.Term) ->
  {C.Canon.opt(El.Eval.step.cast(C.Canon.term(e, 0n), C.Canon.term(f, 0n))) ==
   C.Canon.opt(El.Eval.step.cast(e, f)) : Maybe<Bk.Term>}:
  match e:
    case Bk.Term.Rfl{}:
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, C.Canon.term(C.Canon.term(f, 0n), 0n), C.Canon.term(f, 0n),
        C.canon.idem(f, 0n))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def canon.step.rwt(+e: Bk.Term, +P: Bk.Term, +f: Bk.Term,
  se1: Maybe<Bk.Term>, se2: Maybe<Bk.Term>, ve: Bool,
  hse: {C.Canon.opt(se1) == C.Canon.opt(se2) : Maybe<Bk.Term>}) ->
  {C.Canon.opt(El.Eval.step.rwt(C.Canon.term(e, 0n), C.Canon.term(P, 2n), C.Canon.term(f, 0n), se1, ve)) ==
   C.Canon.opt(El.Eval.step.rwt(e, P, f, se2, ve)) : Maybe<Bk.Term>}:
  match se1 se2:
    case Some{e1} Some{e2}:
      +ee = canon.opt.some_eq(C.Canon.term(e1, 0n), C.Canon.term(e2, 0n), hse)
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z},
        Bk.Term.Rwt{C.Canon.term(e1, 0n), C.Canon.term(C.Canon.term(P, 2n), 2n), C.Canon.term(C.Canon.term(f, 0n), 0n)},
        Bk.Term.Rwt{C.Canon.term(e2, 0n), C.Canon.term(P, 2n), C.Canon.term(f, 0n)},
        Equal.trans(Bk.Term,
          Bk.Term.Rwt{C.Canon.term(e1, 0n), C.Canon.term(C.Canon.term(P, 2n), 2n), C.Canon.term(C.Canon.term(f, 0n), 0n)},
          Bk.Term.Rwt{C.Canon.term(e2, 0n), C.Canon.term(P, 2n), C.Canon.term(C.Canon.term(f, 0n), 0n)},
          Bk.Term.Rwt{C.Canon.term(e2, 0n), C.Canon.term(P, 2n), C.Canon.term(f, 0n)},
          Equal.trans(Bk.Term,
            Bk.Term.Rwt{C.Canon.term(e1, 0n), C.Canon.term(C.Canon.term(P, 2n), 2n), C.Canon.term(C.Canon.term(f, 0n), 0n)},
            Bk.Term.Rwt{C.Canon.term(e2, 0n), C.Canon.term(C.Canon.term(P, 2n), 2n), C.Canon.term(C.Canon.term(f, 0n), 0n)},
            Bk.Term.Rwt{C.Canon.term(e2, 0n), C.Canon.term(P, 2n), C.Canon.term(C.Canon.term(f, 0n), 0n)},
            Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Rwt{z, C.Canon.term(C.Canon.term(P, 2n), 2n), C.Canon.term(C.Canon.term(f, 0n), 0n)},
              C.Canon.term(e1, 0n), C.Canon.term(e2, 0n), ee),
            Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Rwt{C.Canon.term(e2, 0n), z, C.Canon.term(C.Canon.term(f, 0n), 0n)},
              C.Canon.term(C.Canon.term(P, 2n), 2n), C.Canon.term(P, 2n), C.canon.idem(P, 2n))),
          Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Rwt{C.Canon.term(e2, 0n), C.Canon.term(P, 2n), z},
            C.Canon.term(C.Canon.term(f, 0n), 0n), C.Canon.term(f, 0n), C.canon.idem(f, 0n))))
    case Some{e1} None{}:
      canon.opt.some_none(
        {Some{Bk.Term.Rwt{C.Canon.term(e1, 0n), C.Canon.term(C.Canon.term(P, 2n), 2n), C.Canon.term(C.Canon.term(f, 0n), 0n)}} ==
         C.Canon.opt(El.Eval.step.rwt(e, P, f, None{}, ve)) : Maybe<Bk.Term>},
        C.Canon.term(e1, 0n), hse)
    case None{} Some{e2}:
      canon.opt.none_some(
        {C.Canon.opt(El.Eval.step.rwt(C.Canon.term(e, 0n), C.Canon.term(P, 2n), C.Canon.term(f, 0n), None{}, ve)) ==
         Some{Bk.Term.Rwt{C.Canon.term(e2, 0n), C.Canon.term(P, 2n), C.Canon.term(f, 0n)}} : Maybe<Bk.Term>},
        C.Canon.term(e2, 0n), hse)
    case None{} None{}:
      match ve:
        case True{}:
          canon.cast(e, f)
        case False{}:
          {==}

def canon.meet(+a: Bk.Term, +b: Bk.Term) ->
  {El.Eval.meet(C.Canon.term(a, 0n), C.Canon.term(b, 0n)) == El.Eval.meet(a, b) : Maybe<Bk.Term>}:
  match a:
    case Bk.Term.Lab{i}:
      match b:
        case Bk.Term.Lab{j}:
          {==}
        case Bk.Term.Var{_}:
          {==}
        case Bk.Term.Ref{_}:
          {==}
        case Bk.Term.Ann{_, _}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Typ{_}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, _, _}:
          {==}
        case Bk.Term.Lam{_, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, _, _}:
          {==}
        case Bk.Term.Tup{_, _, _}:
          {==}
        case Bk.Term.Prj{_}:
          {==}
        case Bk.Term.Enu{_}:
          {==}
        case Bk.Term.Mat{_, _, _}:
          {==}
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{_, _, _}:
          {==}
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, _, _}:
          {==}
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def canon.step.min(+a: Bk.Term, +b: Bk.Term,
  sa1: Maybe<Bk.Term>, sa2: Maybe<Bk.Term>, va: Bool,
  sb1: Maybe<Bk.Term>, sb2: Maybe<Bk.Term>, vb: Bool,
  -m: Maybe<Bk.Term>,
  hsa: {C.Canon.opt(sa1) == C.Canon.opt(sa2) : Maybe<Bk.Term>},
  hsb: {C.Canon.opt(sb1) == C.Canon.opt(sb2) : Maybe<Bk.Term>}) ->
  {C.Canon.opt(El.Eval.step.min(C.Canon.term(a, 0n), C.Canon.term(b, 0n), sa1, va, sb1, vb, m)) ==
   C.Canon.opt(El.Eval.step.min(a, b, sa2, va, sb2, vb, m)) : Maybe<Bk.Term>}:
  match sa1 sa2:
    case Some{a1} Some{a2}:
      +ea = canon.opt.some_eq(C.Canon.term(a1, 0n), C.Canon.term(a2, 0n), hsa)
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z},
        Bk.Term.Min{C.Canon.term(a1, 0n), C.Canon.term(C.Canon.term(b, 0n), 0n)},
        Bk.Term.Min{C.Canon.term(a2, 0n), C.Canon.term(b, 0n)},
        Equal.trans(Bk.Term,
          Bk.Term.Min{C.Canon.term(a1, 0n), C.Canon.term(C.Canon.term(b, 0n), 0n)},
          Bk.Term.Min{C.Canon.term(a2, 0n), C.Canon.term(C.Canon.term(b, 0n), 0n)},
          Bk.Term.Min{C.Canon.term(a2, 0n), C.Canon.term(b, 0n)},
          Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Min{z, C.Canon.term(C.Canon.term(b, 0n), 0n)},
            C.Canon.term(a1, 0n), C.Canon.term(a2, 0n), ea),
          Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Min{C.Canon.term(a2, 0n), z},
            C.Canon.term(C.Canon.term(b, 0n), 0n), C.Canon.term(b, 0n), C.canon.idem(b, 0n))))
    case Some{a1} None{}:
      canon.opt.some_none(
        {Some{Bk.Term.Min{C.Canon.term(a1, 0n), C.Canon.term(C.Canon.term(b, 0n), 0n)}} ==
         C.Canon.opt(El.Eval.step.min(a, b, None{}, va, sb2, vb, m)) : Maybe<Bk.Term>},
        C.Canon.term(a1, 0n), hsa)
    case None{} Some{a2}:
      canon.opt.none_some(
        {C.Canon.opt(El.Eval.step.min(C.Canon.term(a, 0n), C.Canon.term(b, 0n), None{}, va, sb1, vb, m)) ==
         Some{Bk.Term.Min{C.Canon.term(a2, 0n), C.Canon.term(b, 0n)}} : Maybe<Bk.Term>},
        C.Canon.term(a2, 0n), hsa)
    case None{} None{}:
      match va:
        case False{}:
          {==}
        case True{}:
          match sb1 sb2:
            case Some{b1} Some{b2}:
              +eb = canon.opt.some_eq(C.Canon.term(b1, 0n), C.Canon.term(b2, 0n), hsb)
              Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z},
                Bk.Term.Min{C.Canon.term(C.Canon.term(a, 0n), 0n), C.Canon.term(b1, 0n)},
                Bk.Term.Min{C.Canon.term(a, 0n), C.Canon.term(b2, 0n)},
                Equal.trans(Bk.Term,
                  Bk.Term.Min{C.Canon.term(C.Canon.term(a, 0n), 0n), C.Canon.term(b1, 0n)},
                  Bk.Term.Min{C.Canon.term(a, 0n), C.Canon.term(b1, 0n)},
                  Bk.Term.Min{C.Canon.term(a, 0n), C.Canon.term(b2, 0n)},
                  Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Min{z, C.Canon.term(b1, 0n)},
                    C.Canon.term(C.Canon.term(a, 0n), 0n), C.Canon.term(a, 0n), C.canon.idem(a, 0n)),
                  Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Min{C.Canon.term(a, 0n), z},
                    C.Canon.term(b1, 0n), C.Canon.term(b2, 0n), eb)))
            case Some{b1} None{}:
              canon.opt.some_none(
                {Some{Bk.Term.Min{C.Canon.term(C.Canon.term(a, 0n), 0n), C.Canon.term(b1, 0n)}} ==
                 C.Canon.opt(El.Eval.step.min(a, b, None{}, True{}, None{}, vb, m)) : Maybe<Bk.Term>},
                C.Canon.term(b1, 0n), hsb)
            case None{} Some{b2}:
              canon.opt.none_some(
                {C.Canon.opt(El.Eval.step.min(C.Canon.term(a, 0n), C.Canon.term(b, 0n), None{}, True{}, None{}, vb, m)) ==
                 Some{Bk.Term.Min{C.Canon.term(a, 0n), C.Canon.term(b2, 0n)}} : Maybe<Bk.Term>},
                C.Canon.term(b2, 0n), hsb)
            case None{} None{}:
              match vb:
                case True{}:
                  {==}
                case False{}:
                  {==}

def canon.fits.eq(+q: Bk.Quan, +v: Bk.Term) ->
  {El.Quan.fits(q, C.Canon.term(v, 0n)) == El.Quan.fits(q, v) : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      C.canon.data(v, 0n)

def C.canon.step(ds, t):
  match t:
    case Bk.Term.Ann{x, _}:
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{z}, C.Canon.term(C.Canon.term(x, 0n), 0n), C.Canon.term(x, 0n), C.canon.idem(x, 0n))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.App{q, f, x}:
      %Equal.sym(Bool, El.Eval.vals(ds, C.Canon.term(f, 0n), False{}), El.Eval.vals(ds, f, False{}), C.canon.vals(ds, f, 0n, False{})) :
        {C.Canon.opt(El.Eval.step.app(q, C.Canon.term(f, 0n), C.Canon.term(x, 0n), El.Eval.step(ds, C.Canon.term(f, 0n)), _,
          El.Quan.live(q), El.Eval.step(ds, C.Canon.term(x, 0n)), El.Eval.vals(ds, C.Canon.term(x, 0n), False{}),
          El.Eval.redex(ds, q, C.Canon.term(f, 0n), C.Canon.term(x, 0n)))) ==
         C.Canon.opt(El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}),
          El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x))) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, C.Canon.term(x, 0n), False{}), El.Eval.vals(ds, x, False{}), C.canon.vals(ds, x, 0n, False{})) :
        {C.Canon.opt(El.Eval.step.app(q, C.Canon.term(f, 0n), C.Canon.term(x, 0n), El.Eval.step(ds, C.Canon.term(f, 0n)), El.Eval.vals(ds, f, False{}),
          El.Quan.live(q), El.Eval.step(ds, C.Canon.term(x, 0n)), _,
          El.Eval.redex(ds, q, C.Canon.term(f, 0n), C.Canon.term(x, 0n)))) ==
         C.Canon.opt(El.Eval.step.app(q, f, x, El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}),
          El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x))) : Maybe<Bk.Term>}
      canon.step.app(q, f, x,
        El.Eval.step(ds, C.Canon.term(f, 0n)), El.Eval.step(ds, f), El.Eval.vals(ds, f, False{}), El.Quan.live(q),
        El.Eval.step(ds, C.Canon.term(x, 0n)), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}),
        El.Eval.redex(ds, q, C.Canon.term(f, 0n), C.Canon.term(x, 0n)), El.Eval.redex(ds, q, f, x),
        C.canon.step(ds, f), C.canon.step(ds, x), canon.redex(ds, q, f, x))
    case Bk.Term.Let{q, v, f}:
      %Equal.sym(Bool, El.Eval.vals(ds, C.Canon.term(v, 0n), False{}), El.Eval.vals(ds, v, False{}), C.canon.vals(ds, v, 0n, False{})) :
        {C.Canon.opt(El.Eval.step.let(q, C.Canon.term(v, 0n), C.Canon.term(f, 1n), El.Quan.live(q),
          El.Eval.step(ds, C.Canon.term(v, 0n)), _, El.Quan.fits(q, C.Canon.term(v, 0n)))) ==
         C.Canon.opt(El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v))) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Quan.fits(q, C.Canon.term(v, 0n)), El.Quan.fits(q, v), canon.fits.eq(q, v)) :
        {C.Canon.opt(El.Eval.step.let(q, C.Canon.term(v, 0n), C.Canon.term(f, 1n), El.Quan.live(q),
          El.Eval.step(ds, C.Canon.term(v, 0n)), El.Eval.vals(ds, v, False{}), _)) ==
         C.Canon.opt(El.Eval.step.let(q, v, f, El.Quan.live(q), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v))) : Maybe<Bk.Term>}
      canon.step.let(q, v, f, El.Quan.live(q),
        El.Eval.step(ds, C.Canon.term(v, 0n)), El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v),
        C.canon.step(ds, v))
    case Bk.Term.Tup{q, a, b}:
      %Equal.sym(Bool, El.Eval.vals(ds, C.Canon.term(a, 0n), False{}), El.Eval.vals(ds, a, False{}), C.canon.vals(ds, a, 0n, False{})) :
        {C.Canon.opt(El.Eval.step.tup(q, C.Canon.term(a, 0n), C.Canon.term(b, 0n), El.Quan.live(q),
          El.Eval.step(ds, C.Canon.term(a, 0n)), _, El.Eval.step(ds, C.Canon.term(b, 0n)))) ==
         C.Canon.opt(El.Eval.step.tup(q, a, b, El.Quan.live(q), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b))) : Maybe<Bk.Term>}
      canon.step.tup(q, a, b, El.Quan.live(q),
        El.Eval.step(ds, C.Canon.term(a, 0n)), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}),
        El.Eval.step(ds, C.Canon.term(b, 0n)), El.Eval.step(ds, b),
        C.canon.step(ds, a), C.canon.step(ds, b))
    case Bk.Term.Rwt{e, P, f}:
      %Equal.sym(Bool, El.Eval.vals(ds, C.Canon.term(e, 0n), False{}), El.Eval.vals(ds, e, False{}), C.canon.vals(ds, e, 0n, False{})) :
        {C.Canon.opt(El.Eval.step.rwt(C.Canon.term(e, 0n), C.Canon.term(P, 2n), C.Canon.term(f, 0n),
          El.Eval.step(ds, C.Canon.term(e, 0n)), _)) ==
         C.Canon.opt(El.Eval.step.rwt(e, P, f, El.Eval.step(ds, e), El.Eval.vals(ds, e, False{}))) : Maybe<Bk.Term>}
      canon.step.rwt(e, P, f, El.Eval.step(ds, C.Canon.term(e, 0n)), El.Eval.step(ds, e), El.Eval.vals(ds, e, False{}),
        C.canon.step(ds, e))
    case Bk.Term.Min{a, b}:
      %Equal.sym(Bool, El.Eval.vals(ds, C.Canon.term(a, 0n), False{}), El.Eval.vals(ds, a, False{}), C.canon.vals(ds, a, 0n, False{})) :
        {C.Canon.opt(El.Eval.step.min(C.Canon.term(a, 0n), C.Canon.term(b, 0n), El.Eval.step(ds, C.Canon.term(a, 0n)), _,
          El.Eval.step(ds, C.Canon.term(b, 0n)), El.Eval.vals(ds, C.Canon.term(b, 0n), False{}),
          El.Eval.meet(C.Canon.term(a, 0n), C.Canon.term(b, 0n)))) ==
         C.Canon.opt(El.Eval.step.min(a, b, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}),
          El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b))) : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, C.Canon.term(b, 0n), False{}), El.Eval.vals(ds, b, False{}), C.canon.vals(ds, b, 0n, False{})) :
        {C.Canon.opt(El.Eval.step.min(C.Canon.term(a, 0n), C.Canon.term(b, 0n), El.Eval.step(ds, C.Canon.term(a, 0n)), El.Eval.vals(ds, a, False{}),
          El.Eval.step(ds, C.Canon.term(b, 0n)), _,
          El.Eval.meet(C.Canon.term(a, 0n), C.Canon.term(b, 0n)))) ==
         C.Canon.opt(El.Eval.step.min(a, b, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}),
          El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b))) : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.meet(C.Canon.term(a, 0n), C.Canon.term(b, 0n)), El.Eval.meet(a, b), canon.meet(a, b)) :
        {C.Canon.opt(El.Eval.step.min(C.Canon.term(a, 0n), C.Canon.term(b, 0n), El.Eval.step(ds, C.Canon.term(a, 0n)), El.Eval.vals(ds, a, False{}),
          El.Eval.step(ds, C.Canon.term(b, 0n)), El.Eval.vals(ds, b, False{}), _)) ==
         C.Canon.opt(El.Eval.step.min(a, b, El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}),
          El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b))) : Maybe<Bk.Term>}
      canon.step.min(a, b,
        El.Eval.step(ds, C.Canon.term(a, 0n)), El.Eval.step(ds, a), El.Eval.vals(ds, a, False{}),
        El.Eval.step(ds, C.Canon.term(b, 0n)), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}),
        El.Eval.meet(a, b),
        C.canon.step(ds, a), C.canon.step(ds, b))
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}

# CSteps follows Eval.run, from any start, by canon.step at each step
def canon.steps.go(m: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>) ->
  {C.CSteps(m, ds, C.Canon.opt(r)) == C.Canon.opt(El.Eval.run(m, ds, r)) : Maybe<Bk.Term>}:
  match m r:
    case 0n _:
      {==}
    case 1n+k None{}:
      {==}
    case 1n+k Some{+t}:
      %Equal.sym(Maybe<Bk.Term>, C.CStep(ds, C.Canon.term(t, 0n)), C.CStep(ds, t), C.canon.step(ds, t)) :
        {C.CSteps(k, ds, _) == C.Canon.opt(El.Eval.run(k, ds, El.Eval.step(ds, t))) : Maybe<Bk.Term>}
      canon.steps.go(k, ds, El.Eval.step(ds, t))

def C.canon.steps(n, ds, t):
  canon.steps.go(n, ds, Some{t})
