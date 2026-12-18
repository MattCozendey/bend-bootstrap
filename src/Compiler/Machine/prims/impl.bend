# compiler: layer B2b, proofs of prims/spec.bend
# ==============================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../shared.bend as K
import ../impl.bend as Mc
import ./spec.bend as Pr

# =============================================================================
# Section 1: Basic eliminators, Bool, Word, Byte, Name, Term, HasDef, Trie
# =============================================================================

def p.or_elim(-A: Type, -B: Type, -G: Type, x: Or(A, B), fl: A -> G, fr: B -> G) -> G:
  match x:
    case Inl{a}:
      fl(a)
    case Inr{b}:
      fr(b)

def p.pair_elim(-A: Type, -B: Type, -G: Type, x: A & B, f: A -> B -> G) -> G:
  (a, b) = x
  f(a, b)

def p.sig_elim(-A: Type, -B: A -> Type, -G: Type, x: &a:A -> B(a), f: @a:A -> B(a) -> G) -> G:
  (a, b) = x
  f(a, b)

def p.eq_bang(-T: Type, -a: T, -b: T, -G: Type, h: {a == b : T}) -> (@+e: {a == b : T} -> G) -> G:
  %h : (@+e: {a == _ : T} -> G) -> G
  g => g({==})

def p.eq_pair_elim(-T: Type, -a1: T, -a2: T, -b1: T, -b2: T, -G: Type,
  x: {a1 == a2 : T} & {b1 == b2 : T},
  f: @+ha: {a1 == a2 : T} -> @+hb: {b1 == b2 : T} -> G) -> G:
  (ha, hb) = x
  p.eq_bang(T, a1, a2, G, ha)(ea => p.eq_bang(T, b1, b2, G, hb)(eb => f(ea, eb)))

def p.hit_elim(-ok: Bool, -k: List<&2, Word(8n)>, -k0: List<&2, Word(8n)>, -p: U32, -id: U32, -G: Type,
  x: {ok == True{} : Bool} & ({k == k0 : List<&2, Word(8n)>} & {p == id : U32}),
  f: @+hok: {ok == True{} : Bool} -> @+ek: {k == k0 : List<&2, Word(8n)>} -> @+ep: {p == id : U32} -> G) -> G:
  (hok, kp) = x
  p.pair_elim({k == k0 : List<&2, Word(8n)>}, {p == id : U32}, G, kp, ek => ep =>
    p.eq_bang(Bool, ok, True{}, G, hok)(hok2 =>
      p.eq_bang(List<&2, Word(8n)>, k, k0, G, ek)(ek2 =>
        p.eq_bang(U32, p, id, G, ep)(ep2 => f(hok2, ek2, ep2)))))

def p.cmp_eq_bit(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
  {ab == bb : Bool}:
  match ab bb c:
    case _ _ LT{}:
      K.bool.ff({ab == bb : Bool}, h)
    case _ _ GT{}:
      K.bool.ff({ab == bb : Bool}, h)
    case False{} False{} EQ{}:
      {==}
    case True{} True{} EQ{}:
      {==}
    case False{} True{} EQ{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case True{} False{} EQ{}:
      K.bool.ff({True{} == False{} : Bool}, h)

def p.cmp_eq_tail(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
  {Cmp.is_eq(c) == True{} : Bool}:
  match ab bb c:
    case _ _ LT{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case _ _ GT{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case False{} False{} EQ{}:
      {==}
    case True{} True{} EQ{}:
      {==}
    case False{} True{} EQ{}:
      K.bool.ff({True{} == True{} : Bool}, h)
    case True{} False{} EQ{}:
      K.bool.ff({True{} == True{} : Bool}, h)

def p.word_eq_ok(+n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+q:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +eb = p.cmp_eq_bit(ab, bb, Word.cmp(q, at, bt), h)
          +et = p.word_eq_ok(q, at, bt, p.cmp_eq_tail(ab, bb, Word.cmp(q, at, bt), h))
          %eb : {WCon{ab, at} == WCon{_, bt} : Word(1n+q)}
          %et : {WCon{ab, at} == WCon{ab, _} : Word(1n+q)}
          {==}

def p.byte_eq_ok(+a: Word(8n), +b: Word(8n), +h: {Sd.Byte.is_eq(a, b) == True{} : Bool}) -> {a == b : Word(8n)}:
  p.word_eq_ok(8n, a, b, h)

def p.name_eq_ok(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(a, b) == True{} : Bool}) ->
  {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.bool.ff({Nil{} == b : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({a == Nil{} : List<&2, Word(8n)>}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      +ex = p.byte_eq_ok(x, y, K.bool.and_l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h))
      +et = p.name_eq_ok(xs, ys, K.bool.and_r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h))
      %ex : {Con{x, xs} == Con{_, ys} : List<&2, Word(8n)>}
      %et : {Con{x, xs} == Con{x, _} : List<&2, Word(8n)>}
      {==}

def p.quan_eq_ok(+a: Bk.Quan, +b: Bk.Quan, +h: {Mc.Img.quan_eq(a, b) == True{} : Bool}) -> {a == b : Bk.Quan}:
  match a b:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.bool.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.bool.ff({Bk.Quan.Q0{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.ff({Bk.Quan.Q1{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.bool.ff({Bk.Quan.Q1{} == Bk.Quan.Q2{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.ff({Bk.Quan.Q2{} == Bk.Quan.Q0{} : Bk.Quan}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.bool.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)

def p.names_eq_ok(+xs: List<&2, List<&2, Word(8n)>>, +ys: List<&2, List<&2, Word(8n)>>,
  +h: {Mc.Img.names_eq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, List<&2, Word(8n)>>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.bool.ff({Nil{} == ys : List<&2, List<&2, Word(8n)>>}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({xs == Nil{} : List<&2, List<&2, Word(8n)>>}, h)
    case Con{+x, +xr} Con{+y, +yr}:
      +ex = p.name_eq_ok(x, y, K.bool.and_l(Sd.Name.is_eq(x, y), Mc.Img.names_eq(xr, yr), h))
      +er = p.names_eq_ok(xr, yr, K.bool.and_r(Sd.Name.is_eq(x, y), Mc.Img.names_eq(xr, yr), h))
      %ex : {Con{x, xr} == Con{_, yr} : List<&2, List<&2, Word(8n)>>}
      %er : {Con{x, xr} == Con{x, _} : List<&2, List<&2, Word(8n)>>}
      {==}

def p.bool_if_r(ok: Bool, -f: Unit -> Bool, +h: {Mc.Img.bool_if(ok, f) == True{} : Bool}) ->
  {f(Unit{}) == True{} : Bool}:
  match ok:
    case True{}:
      h
    case False{}:
      K.bool.ff({f(Unit{}) == True{} : Bool}, h)

def p.bool_if_l(ok: Bool, -f: Unit -> Bool, +h: {Mc.Img.bool_if(ok, f) == True{} : Bool}) ->
  {ok == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      h

# Law 1: Img.term_eq soundness
# ----------------------------

def Pr.term_eq.ok(a, b, h):
  match a:
    case Bk.Term.Var{+i}:
      match b:
        case Bk.Term.Var{+j}:
          %K.nat.is_eq_ok(i, j, h) : {Bk.Term.Var{i} == Bk.Term.Var{_} : Bk.Term}
          {==}
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Ref{+k}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{+l}:
          %p.name_eq_ok(k, l, h) : {Bk.Term.Ref{k} == Bk.Term.Ref{_} : Bk.Term}
          {==}
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Ann{+x, +T}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{+y, +U}:
          +ex = Pr.term_eq.ok(x, y, K.bool.and_l(Mc.Img.term_eq(x, y), Mc.Img.term_eq(T, U), h))
          +eT = Pr.term_eq.ok(T, U, K.bool.and_r(Mc.Img.term_eq(x, y), Mc.Img.term_eq(T, U), h))
          %ex : {Bk.Term.Ann{x, T} == Bk.Term.Ann{_, U} : Bk.Term}
          %eT : {Bk.Term.Ann{x, T} == Bk.Term.Ann{x, _} : Bk.Term}
          {==}
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Let{+p, +v, +f}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{+q, +w, +g}:
          +hpv = K.bool.and_l(Mc.Img.quan_eq(p, q) && Mc.Img.term_eq(v, w), Mc.Img.term_eq(f, g), h)
          +ep = p.quan_eq_ok(p, q, K.bool.and_l(Mc.Img.quan_eq(p, q), Mc.Img.term_eq(v, w), hpv))
          +ev = Pr.term_eq.ok(v, w, K.bool.and_r(Mc.Img.quan_eq(p, q), Mc.Img.term_eq(v, w), hpv))
          +ef = Pr.term_eq.ok(f, g, K.bool.and_r(Mc.Img.quan_eq(p, q) && Mc.Img.term_eq(v, w), Mc.Img.term_eq(f, g), h))
          %ep : {Bk.Term.Let{p, v, f} == Bk.Term.Let{_, w, g} : Bk.Term}
          %ev : {Bk.Term.Let{p, v, f} == Bk.Term.Let{p, _, g} : Bk.Term}
          %ef : {Bk.Term.Let{p, v, f} == Bk.Term.Let{p, v, _} : Bk.Term}
          {==}
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Typ{+x}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{+y}:
          %Pr.term_eq.ok(x, y, h) : {Bk.Term.Typ{x} == Bk.Term.Typ{_} : Bk.Term}
          {==}
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Min{+x, +y}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{+u, +v}:
          +ex = Pr.term_eq.ok(x, u, K.bool.and_l(Mc.Img.term_eq(x, u), Mc.Img.term_eq(y, v), h))
          +ey = Pr.term_eq.ok(y, v, K.bool.and_r(Mc.Img.term_eq(x, u), Mc.Img.term_eq(y, v), h))
          %ex : {Bk.Term.Min{x, y} == Bk.Term.Min{_, v} : Bk.Term}
          %ey : {Bk.Term.Min{x, y} == Bk.Term.Min{x, _} : Bk.Term}
          {==}
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.All{+p, +A, +B}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{+q, +C, +D}:
          +hpA = K.bool.and_l(Mc.Img.quan_eq(p, q) && Mc.Img.term_eq(A, C), Mc.Img.term_eq(B, D), h)
          +ep = p.quan_eq_ok(p, q, K.bool.and_l(Mc.Img.quan_eq(p, q), Mc.Img.term_eq(A, C), hpA))
          +eA = Pr.term_eq.ok(A, C, K.bool.and_r(Mc.Img.quan_eq(p, q), Mc.Img.term_eq(A, C), hpA))
          +eB = Pr.term_eq.ok(B, D, K.bool.and_r(Mc.Img.quan_eq(p, q) && Mc.Img.term_eq(A, C), Mc.Img.term_eq(B, D), h))
          %ep : {Bk.Term.All{p, A, B} == Bk.Term.All{_, C, D} : Bk.Term}
          %eA : {Bk.Term.All{p, A, B} == Bk.Term.All{p, _, D} : Bk.Term}
          %eB : {Bk.Term.All{p, A, B} == Bk.Term.All{p, A, _} : Bk.Term}
          {==}
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Lam{+p, +f}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{+q, +g}:
          +ep = p.quan_eq_ok(p, q, K.bool.and_l(Mc.Img.quan_eq(p, q), Mc.Img.term_eq(f, g), h))
          +ef = Pr.term_eq.ok(f, g, K.bool.and_r(Mc.Img.quan_eq(p, q), Mc.Img.term_eq(f, g), h))
          %ep : {Bk.Term.Lam{p, f} == Bk.Term.Lam{_, g} : Bk.Term}
          %ef : {Bk.Term.Lam{p, f} == Bk.Term.Lam{p, _} : Bk.Term}
          {==}
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.App{+p, +f, +x}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{+q, +g, +y}:
          +hpf = K.bool.and_l(Mc.Img.quan_eq(p, q) && Mc.Img.term_eq(f, g), Mc.Img.term_eq(x, y), h)
          +ep = p.quan_eq_ok(p, q, K.bool.and_l(Mc.Img.quan_eq(p, q), Mc.Img.term_eq(f, g), hpf))
          +ef = Pr.term_eq.ok(f, g, K.bool.and_r(Mc.Img.quan_eq(p, q), Mc.Img.term_eq(f, g), hpf))
          +ex = Pr.term_eq.ok(x, y, K.bool.and_r(Mc.Img.quan_eq(p, q) && Mc.Img.term_eq(f, g), Mc.Img.term_eq(x, y), h))
          %ep : {Bk.Term.App{p, f, x} == Bk.Term.App{_, g, y} : Bk.Term}
          %ef : {Bk.Term.App{p, f, x} == Bk.Term.App{p, _, y} : Bk.Term}
          %ex : {Bk.Term.App{p, f, x} == Bk.Term.App{p, f, _} : Bk.Term}
          {==}
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Sig{+p, +A, +B}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{+q, +C, +D}:
          +hpA = K.bool.and_l(Mc.Img.quan_eq(p, q) && Mc.Img.term_eq(A, C), Mc.Img.term_eq(B, D), h)
          +ep = p.quan_eq_ok(p, q, K.bool.and_l(Mc.Img.quan_eq(p, q), Mc.Img.term_eq(A, C), hpA))
          +eA = Pr.term_eq.ok(A, C, K.bool.and_r(Mc.Img.quan_eq(p, q), Mc.Img.term_eq(A, C), hpA))
          +eB = Pr.term_eq.ok(B, D, K.bool.and_r(Mc.Img.quan_eq(p, q) && Mc.Img.term_eq(A, C), Mc.Img.term_eq(B, D), h))
          %ep : {Bk.Term.Sig{p, A, B} == Bk.Term.Sig{_, C, D} : Bk.Term}
          %eA : {Bk.Term.Sig{p, A, B} == Bk.Term.Sig{p, _, D} : Bk.Term}
          %eB : {Bk.Term.Sig{p, A, B} == Bk.Term.Sig{p, A, _} : Bk.Term}
          {==}
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Tup{+p, +x, +y}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{+q, +u, +v}:
          +hpx = K.bool.and_l(Mc.Img.quan_eq(p, q) && Mc.Img.term_eq(x, u), Mc.Img.term_eq(y, v), h)
          +ep = p.quan_eq_ok(p, q, K.bool.and_l(Mc.Img.quan_eq(p, q), Mc.Img.term_eq(x, u), hpx))
          +ex = Pr.term_eq.ok(x, u, K.bool.and_r(Mc.Img.quan_eq(p, q), Mc.Img.term_eq(x, u), hpx))
          +ey = Pr.term_eq.ok(y, v, K.bool.and_r(Mc.Img.quan_eq(p, q) && Mc.Img.term_eq(x, u), Mc.Img.term_eq(y, v), h))
          %ep : {Bk.Term.Tup{p, x, y} == Bk.Term.Tup{_, u, v} : Bk.Term}
          %ex : {Bk.Term.Tup{p, x, y} == Bk.Term.Tup{p, _, v} : Bk.Term}
          %ey : {Bk.Term.Tup{p, x, y} == Bk.Term.Tup{p, x, _} : Bk.Term}
          {==}
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Prj{+x}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{+y}:
          %Pr.term_eq.ok(x, y, h) : {Bk.Term.Prj{x} == Bk.Term.Prj{_} : Bk.Term}
          {==}
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Enu{+xs}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{+ys}:
          %p.names_eq_ok(xs, ys, h) : {Bk.Term.Enu{xs} == Bk.Term.Enu{_} : Bk.Term}
          {==}
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Lab{+k}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{+l}:
          %p.name_eq_ok(k, l, h) : {Bk.Term.Lab{k} == Bk.Term.Lab{_} : Bk.Term}
          {==}
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Mat{+k, +x, +m}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{+l, +g, +n}:
          +hkx = K.bool.and_l(Sd.Name.is_eq(k, l) && Mc.Img.term_eq(x, g), Mc.Img.term_eq(m, n), h)
          +ek = p.name_eq_ok(k, l, K.bool.and_l(Sd.Name.is_eq(k, l), Mc.Img.term_eq(x, g), hkx))
          +ex = Pr.term_eq.ok(x, g, K.bool.and_r(Sd.Name.is_eq(k, l), Mc.Img.term_eq(x, g), hkx))
          +em = Pr.term_eq.ok(m, n, K.bool.and_r(Sd.Name.is_eq(k, l) && Mc.Img.term_eq(x, g), Mc.Img.term_eq(m, n), h))
          %ek : {Bk.Term.Mat{k, x, m} == Bk.Term.Mat{_, g, n} : Bk.Term}
          %ex : {Bk.Term.Mat{k, x, m} == Bk.Term.Mat{k, _, n} : Bk.Term}
          %em : {Bk.Term.Mat{k, x, m} == Bk.Term.Mat{k, x, _} : Bk.Term}
          {==}
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Efq{}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          {==}
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Eql{+x, +y, +T}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{+u, +v, +U}:
          +hxy = K.bool.and_l(Mc.Img.term_eq(x, u) && Mc.Img.term_eq(y, v), Mc.Img.term_eq(T, U), h)
          +ex = Pr.term_eq.ok(x, u, K.bool.and_l(Mc.Img.term_eq(x, u), Mc.Img.term_eq(y, v), hxy))
          +ey = Pr.term_eq.ok(y, v, K.bool.and_r(Mc.Img.term_eq(x, u), Mc.Img.term_eq(y, v), hxy))
          +eT = Pr.term_eq.ok(T, U, K.bool.and_r(Mc.Img.term_eq(x, u) && Mc.Img.term_eq(y, v), Mc.Img.term_eq(T, U), h))
          %ex : {Bk.Term.Eql{x, y, T} == Bk.Term.Eql{_, v, U} : Bk.Term}
          %ey : {Bk.Term.Eql{x, y, T} == Bk.Term.Eql{x, _, U} : Bk.Term}
          %eT : {Bk.Term.Eql{x, y, T} == Bk.Term.Eql{x, y, _} : Bk.Term}
          {==}
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          {==}
        case Bk.Term.Rwt{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
    case Bk.Term.Rwt{+e, +P, +f}:
      match b:
        case Bk.Term.Var{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ref{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Ann{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Let{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Typ{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Min{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.All{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lam{_, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.App{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Sig{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Tup{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Prj{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Enu{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Lab{_}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Mat{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Efq{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Eql{_, _, _}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rfl{}:
          K.bool.ff({a == b : Bk.Term}, h)
        case Bk.Term.Rwt{+d, +Q, +g}:
          +heP = K.bool.and_l(Mc.Img.term_eq(e, d) && Mc.Img.term_eq(P, Q), Mc.Img.term_eq(f, g), h)
          +ee = Pr.term_eq.ok(e, d, K.bool.and_l(Mc.Img.term_eq(e, d), Mc.Img.term_eq(P, Q), heP))
          +eP = Pr.term_eq.ok(P, Q, K.bool.and_r(Mc.Img.term_eq(e, d), Mc.Img.term_eq(P, Q), heP))
          +ef = Pr.term_eq.ok(f, g, K.bool.and_r(Mc.Img.term_eq(e, d) && Mc.Img.term_eq(P, Q), Mc.Img.term_eq(f, g), h))
          %ee : {Bk.Term.Rwt{e, P, f} == Bk.Term.Rwt{_, Q, g} : Bk.Term}
          %eP : {Bk.Term.Rwt{e, P, f} == Bk.Term.Rwt{e, _, g} : Bk.Term}
          %ef : {Bk.Term.Rwt{e, P, f} == Bk.Term.Rwt{e, P, _} : Bk.Term}
          {==}

# Law 2: Img.has_body soundness
# -----------------------------

def p.has_body_of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, exp: Unit -> Bk.Term,
  m: Maybe<Bk.Def>, em: {El.Book.get(ds, k) == m : Maybe<Bk.Def>},
  +h: {Mc.Img.has_body.of(m, exp) == True{} : Bool}) -> Pr.HasDef(ds, k, exp(Unit{})):
  match m:
    case None{}:
      K.bool.ff(Pr.HasDef(ds, k, exp(Unit{})), h)
    case Some{Bk.Def{+n, +T, +v, +o}}:
      +b = exp(Unit{})
      +eb = Pr.term_eq.ok(v, b, h)
      (n, (T, (o, Equal.trans(Maybe<Bk.Def>, El.Book.get(ds, k), Some{Bk.Def{n, T, v, o}}, Some{Bk.Def{n, T, b, o}},
        em, Equal.cong(Bk.Term, Maybe<Bk.Def>, z => Some{Bk.Def{n, T, z, o}}, v, b, eb)))))

def Pr.has_body.ok(ds, refs, k, exp, h):
  +h1 = p.bool_if_r(U32.is_ne(Mc.Img.trie.find(refs, k), 0), _ => Mc.Img.has_body.of(El.Book.get(ds, k), exp), h)
  p.has_body_of(ds, k, exp, El.Book.get(ds, k), {==}, h1)

# Laws 3 & 4: Img.trie soundness
# ------------------------------

def p.pick_node(b0: Bool, b1: Bool, t: Mc.Img.Trie) -> Mc.Img.Trie:
  match t:
    case Mc.Img.Trie.node{c0, c1, c2, c3}:
      Mc.Img.trie.pick(b0, b1, c0, c1, c2, c3)
    case Mc.Img.Trie.none{}:
      Mc.Img.Trie.none{}
    case Mc.Img.Trie.leaf{es}:
      Mc.Img.Trie.leaf{es}

def p.trie_at_set4.go(depth: Nat, +h2: U32, a0: Bool, a1: Bool, b0: Bool, b1: Bool,
  +c0: Mc.Img.Trie, +c1: Mc.Img.Trie, +c2: Mc.Img.Trie, +c3: Mc.Img.Trie, +c: Mc.Img.Trie) ->
  Or({Mc.Img.trie.at(depth, U32.shrn(h2, 2n), p.pick_node(b0, b1, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c))) ==
      Mc.Img.trie.at(depth, U32.shrn(h2, 2n), Mc.Img.trie.pick(b0, b1, c0, c1, c2, c3)) : List<&2, Mc.Img.Entry>},
    {Mc.Img.trie.at(depth, U32.shrn(h2, 2n), p.pick_node(b0, b1, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c))) ==
      Mc.Img.trie.at(depth, U32.shrn(h2, 2n), c) : List<&2, Mc.Img.Entry>} &
    {Mc.Img.trie.at(depth, U32.shrn(h2, 2n), Mc.Img.trie.pick(b0, b1, c0, c1, c2, c3)) ==
      Mc.Img.trie.at(depth, U32.shrn(h2, 2n), Mc.Img.trie.pick(a0, a1, c0, c1, c2, c3)) : List<&2, Mc.Img.Entry>}):
  match a0 a1 b0 b1:
    case False{} False{} False{} False{}:
      Inr{({==}, {==})}
    case True{} False{} True{} False{}:
      Inr{({==}, {==})}
    case False{} True{} False{} True{}:
      Inr{({==}, {==})}
    case True{} True{} True{} True{}:
      Inr{({==}, {==})}
    case False{} False{} True{} False{}:
      Inl{{==}}
    case False{} False{} False{} True{}:
      Inl{{==}}
    case False{} False{} True{} True{}:
      Inl{{==}}
    case True{} False{} False{} False{}:
      Inl{{==}}
    case True{} False{} False{} True{}:
      Inl{{==}}
    case True{} False{} True{} True{}:
      Inl{{==}}
    case False{} True{} False{} False{}:
      Inl{{==}}
    case False{} True{} True{} False{}:
      Inl{{==}}
    case False{} True{} True{} True{}:
      Inl{{==}}
    case True{} True{} False{} False{}:
      Inl{{==}}
    case True{} True{} True{} False{}:
      Inl{{==}}
    case True{} True{} False{} True{}:
      Inl{{==}}

def p.trie_at_set4(depth: Nat, +h2: U32, a0: Bool, a1: Bool,
  +c0: Mc.Img.Trie, +c1: Mc.Img.Trie, +c2: Mc.Img.Trie, +c3: Mc.Img.Trie, +c: Mc.Img.Trie) ->
  Or({Mc.Img.trie.at(1n+depth, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)) ==
      Mc.Img.trie.at(1n+depth, h2, Mc.Img.Trie.node{c0, c1, c2, c3}) : List<&2, Mc.Img.Entry>},
    {Mc.Img.trie.at(1n+depth, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)) ==
      Mc.Img.trie.at(depth, U32.shrn(h2, 2n), c) : List<&2, Mc.Img.Entry>} &
    {Mc.Img.trie.at(1n+depth, h2, Mc.Img.Trie.node{c0, c1, c2, c3}) ==
      Mc.Img.trie.at(depth, U32.shrn(h2, 2n), Mc.Img.trie.pick(a0, a1, c0, c1, c2, c3)) : List<&2, Mc.Img.Entry>}):
  match a0 a1:
    case False{} False{}:
      p.trie_at_set4.go(depth, h2, False{}, False{}, U32.is_ne(U32.and(h2, 1), 0), U32.is_ne(U32.and(h2, 2), 0), c0, c1, c2, c3, c)
    case True{} False{}:
      p.trie_at_set4.go(depth, h2, True{}, False{}, U32.is_ne(U32.and(h2, 1), 0), U32.is_ne(U32.and(h2, 2), 0), c0, c1, c2, c3, c)
    case False{} True{}:
      p.trie_at_set4.go(depth, h2, False{}, True{}, U32.is_ne(U32.and(h2, 1), 0), U32.is_ne(U32.and(h2, 2), 0), c0, c1, c2, c3, c)
    case True{} True{}:
      p.trie_at_set4.go(depth, h2, True{}, True{}, U32.is_ne(U32.and(h2, 1), 0), U32.is_ne(U32.and(h2, 2), 0), c0, c1, c2, c3, c)

def p.trie_at_none(depth: Nat, +h: U32) -> {Mc.Img.trie.at(depth, h, Mc.Img.Trie.none{}) == Nil{} : List<&2, Mc.Img.Entry>}:
  match depth:
    case 0n:
      {==}
    case 1n+_:
      {==}

def p.trie_at_none_node.go(depth: Nat, +h: U32, b0: Bool, b1: Bool) ->
  {Mc.Img.trie.at(depth, U32.shrn(h, 2n), Mc.Img.trie.pick(b0, b1, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{})) == Nil{} : List<&2, Mc.Img.Entry>}:
  match b0 b1:
    case False{} False{}:
      p.trie_at_none(depth, U32.shrn(h, 2n))
    case True{} False{}:
      p.trie_at_none(depth, U32.shrn(h, 2n))
    case False{} True{}:
      p.trie_at_none(depth, U32.shrn(h, 2n))
    case True{} True{}:
      p.trie_at_none(depth, U32.shrn(h, 2n))

def p.trie_at_none_node(depth: Nat, +h: U32) ->
  {Mc.Img.trie.at(1n+depth, h, Mc.Img.Trie.node{Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}, Mc.Img.Trie.none{}}) == Nil{} : List<&2, Mc.Img.Entry>}:
  p.trie_at_none_node.go(depth, h, U32.is_ne(U32.and(h, 1), 0), U32.is_ne(U32.and(h, 2), 0))

def p.trie_at_put(+depth: Nat, +h1: U32, +h2: U32, +t: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +v0: U32) ->
  Or({Mc.Img.trie.at(depth, h2, Mc.Img.trie.put_at(depth, h1, t, k0, v0)) == Mc.Img.trie.at(depth, h2, t) : List<&2, Mc.Img.Entry>},
    {Mc.Img.trie.at(depth, h2, Mc.Img.trie.put_at(depth, h1, t, k0, v0)) == Con{Mc.Img.Entry{k0, v0}, Mc.Img.trie.at(depth, h2, t)} : List<&2, Mc.Img.Entry>}):
  match depth t:
    case 0n Mc.Img.Trie.none{}:
      Inr{{==}}
    case 0n Mc.Img.Trie.leaf{es}:
      Inr{{==}}
    case 0n Mc.Img.Trie.node{_, _, _, _}:
      Inr{{==}}
    case 1n+q Mc.Img.Trie.leaf{es}:
      Inr{{==}}
    case 1n+q Mc.Img.Trie.none{}:
      +a0 = U32.is_ne(U32.and(h1, 1), 0)
      +a1 = U32.is_ne(U32.and(h1, 2), 0)
      +c = Mc.Img.trie.put_at(q, U32.shrn(h1, 2n), Mc.Img.Trie.none{}, k0, v0)
      +en = p.trie_at_none_node(q, h2)
      +eq = p.trie_at_none(q, U32.shrn(h2, 2n))
      +nn : Mc.Img.Trie = Mc.Img.Trie.none{}
      p.or_elim(
        {Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)) == Mc.Img.trie.at(1n+q, h2, Mc.Img.Trie.node{nn, nn, nn, nn}) : List<&2, Mc.Img.Entry>},
        {Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)) == Mc.Img.trie.at(q, U32.shrn(h2, 2n), c) : List<&2, Mc.Img.Entry>} &
          {Mc.Img.trie.at(1n+q, h2, Mc.Img.Trie.node{nn, nn, nn, nn}) == Mc.Img.trie.at(q, U32.shrn(h2, 2n), Mc.Img.trie.pick(a0, a1, nn, nn, nn, nn)) : List<&2, Mc.Img.Entry>},
        Or({Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)) == Nil{} : List<&2, Mc.Img.Entry>},
          {Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)) == Con{Mc.Img.Entry{k0, v0}, Nil{}} : List<&2, Mc.Img.Entry>}),
        p.trie_at_set4(q, h2, a0, a1, nn, nn, nn, nn, c),
        el => Inl{Equal.trans(List<&2, Mc.Img.Entry>, Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)),
          Mc.Img.trie.at(1n+q, h2, Mc.Img.Trie.node{nn, nn, nn, nn}), Nil{}, el, en)},
        er => p.eq_pair_elim(List<&2, Mc.Img.Entry>,
          Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)), Mc.Img.trie.at(q, U32.shrn(h2, 2n), c),
          Mc.Img.trie.at(1n+q, h2, Mc.Img.Trie.node{nn, nn, nn, nn}), Mc.Img.trie.at(q, U32.shrn(h2, 2n), Mc.Img.trie.pick(a0, a1, nn, nn, nn, nn)),
          Or({Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)) == Nil{} : List<&2, Mc.Img.Entry>},
            {Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)) == Con{Mc.Img.Entry{k0, v0}, Nil{}} : List<&2, Mc.Img.Entry>}),
          er, e1 => _ => p.or_elim(
            {Mc.Img.trie.at(q, U32.shrn(h2, 2n), c) == Mc.Img.trie.at(q, U32.shrn(h2, 2n), nn) : List<&2, Mc.Img.Entry>},
            {Mc.Img.trie.at(q, U32.shrn(h2, 2n), c) == Con{Mc.Img.Entry{k0, v0}, Mc.Img.trie.at(q, U32.shrn(h2, 2n), nn)} : List<&2, Mc.Img.Entry>},
            Or({Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)) == Nil{} : List<&2, Mc.Img.Entry>},
              {Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)) == Con{Mc.Img.Entry{k0, v0}, Nil{}} : List<&2, Mc.Img.Entry>}),
            p.trie_at_put(q, U32.shrn(h1, 2n), U32.shrn(h2, 2n), nn, k0, v0),
            ih1 => Inl{Equal.trans(List<&2, Mc.Img.Entry>, Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)),
              Mc.Img.trie.at(q, U32.shrn(h2, 2n), nn), Nil{},
              Equal.trans(List<&2, Mc.Img.Entry>, Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)),
                Mc.Img.trie.at(q, U32.shrn(h2, 2n), c), Mc.Img.trie.at(q, U32.shrn(h2, 2n), nn), e1, ih1), eq)},
            ih2 => Inr{Equal.trans(List<&2, Mc.Img.Entry>, Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)),
              Con{Mc.Img.Entry{k0, v0}, Mc.Img.trie.at(q, U32.shrn(h2, 2n), nn)}, Con{Mc.Img.Entry{k0, v0}, Nil{}},
              Equal.trans(List<&2, Mc.Img.Entry>, Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, nn, nn, nn, nn, c)),
                Mc.Img.trie.at(q, U32.shrn(h2, 2n), c), Con{Mc.Img.Entry{k0, v0}, Mc.Img.trie.at(q, U32.shrn(h2, 2n), nn)}, e1, ih2),
              Equal.cong(List<&2, Mc.Img.Entry>, List<&2, Mc.Img.Entry>, z => Con{Mc.Img.Entry{k0, v0}, z},
                Mc.Img.trie.at(q, U32.shrn(h2, 2n), nn), Nil{}, eq))})))
    case 1n+q Mc.Img.Trie.node{+c0, +c1, +c2, +c3}:
      +a0 = U32.is_ne(U32.and(h1, 1), 0)
      +a1 = U32.is_ne(U32.and(h1, 2), 0)
      +sub = Mc.Img.trie.pick(a0, a1, c0, c1, c2, c3)
      +c = Mc.Img.trie.put_at(q, U32.shrn(h1, 2n), sub, k0, v0)
      +nd : Mc.Img.Trie = Mc.Img.Trie.node{c0, c1, c2, c3}
      p.or_elim(
        {Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)) == Mc.Img.trie.at(1n+q, h2, nd) : List<&2, Mc.Img.Entry>},
        {Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)) == Mc.Img.trie.at(q, U32.shrn(h2, 2n), c) : List<&2, Mc.Img.Entry>} &
          {Mc.Img.trie.at(1n+q, h2, nd) == Mc.Img.trie.at(q, U32.shrn(h2, 2n), sub) : List<&2, Mc.Img.Entry>},
        Or({Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)) == Mc.Img.trie.at(1n+q, h2, nd) : List<&2, Mc.Img.Entry>},
          {Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)) == Con{Mc.Img.Entry{k0, v0}, Mc.Img.trie.at(1n+q, h2, nd)} : List<&2, Mc.Img.Entry>}),
        p.trie_at_set4(q, h2, a0, a1, c0, c1, c2, c3, c),
        el => Inl{el},
        er => p.eq_pair_elim(List<&2, Mc.Img.Entry>,
          Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)), Mc.Img.trie.at(q, U32.shrn(h2, 2n), c),
          Mc.Img.trie.at(1n+q, h2, nd), Mc.Img.trie.at(q, U32.shrn(h2, 2n), sub),
          Or({Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)) == Mc.Img.trie.at(1n+q, h2, nd) : List<&2, Mc.Img.Entry>},
            {Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)) == Con{Mc.Img.Entry{k0, v0}, Mc.Img.trie.at(1n+q, h2, nd)} : List<&2, Mc.Img.Entry>}),
          er, e1 => e2 => p.or_elim(
            {Mc.Img.trie.at(q, U32.shrn(h2, 2n), c) == Mc.Img.trie.at(q, U32.shrn(h2, 2n), sub) : List<&2, Mc.Img.Entry>},
            {Mc.Img.trie.at(q, U32.shrn(h2, 2n), c) == Con{Mc.Img.Entry{k0, v0}, Mc.Img.trie.at(q, U32.shrn(h2, 2n), sub)} : List<&2, Mc.Img.Entry>},
            Or({Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)) == Mc.Img.trie.at(1n+q, h2, nd) : List<&2, Mc.Img.Entry>},
              {Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)) == Con{Mc.Img.Entry{k0, v0}, Mc.Img.trie.at(1n+q, h2, nd)} : List<&2, Mc.Img.Entry>}),
            p.trie_at_put(q, U32.shrn(h1, 2n), U32.shrn(h2, 2n), sub, k0, v0),
            ih1 => Inl{Equal.trans(List<&2, Mc.Img.Entry>, Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)),
              Mc.Img.trie.at(q, U32.shrn(h2, 2n), sub), Mc.Img.trie.at(1n+q, h2, nd),
              Equal.trans(List<&2, Mc.Img.Entry>, Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)),
                Mc.Img.trie.at(q, U32.shrn(h2, 2n), c), Mc.Img.trie.at(q, U32.shrn(h2, 2n), sub), e1, ih1),
              Equal.sym(List<&2, Mc.Img.Entry>, Mc.Img.trie.at(1n+q, h2, nd), Mc.Img.trie.at(q, U32.shrn(h2, 2n), sub), e2))},
            ih2 => Inr{Equal.trans(List<&2, Mc.Img.Entry>, Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)),
              Con{Mc.Img.Entry{k0, v0}, Mc.Img.trie.at(q, U32.shrn(h2, 2n), sub)},
              Con{Mc.Img.Entry{k0, v0}, Mc.Img.trie.at(1n+q, h2, nd)},
              Equal.trans(List<&2, Mc.Img.Entry>, Mc.Img.trie.at(1n+q, h2, Mc.Img.trie.set4(a0, a1, c0, c1, c2, c3, c)),
                Mc.Img.trie.at(q, U32.shrn(h2, 2n), c), Con{Mc.Img.Entry{k0, v0}, Mc.Img.trie.at(q, U32.shrn(h2, 2n), sub)}, e1, ih2),
              Equal.cong(List<&2, Mc.Img.Entry>, List<&2, Mc.Img.Entry>, z => Con{Mc.Img.Entry{k0, v0}, z},
                Mc.Img.trie.at(q, U32.shrn(h2, 2n), sub), Mc.Img.trie.at(1n+q, h2, nd),
                Equal.sym(List<&2, Mc.Img.Entry>, Mc.Img.trie.at(1n+q, h2, nd), Mc.Img.trie.at(q, U32.shrn(h2, 2n), sub), e2)))})))

def p.bucket_go_true(es: List<&2, Mc.Img.Entry>, +k: List<&2, Word(8n)>, +v0: U32) ->
  {Mc.Img.bucket.get.go(es, k, True{}, v0) == Some{v0} : Maybe<&2, U32>}:
  match es:
    case Nil{}:
      {==}
    case Con{Mc.Img.Entry{_, _}, _}:
      {==}

def p.bucket_go_false(es: List<&2, Mc.Img.Entry>, +k: List<&2, Word(8n)>, +v0: U32) ->
  {Mc.Img.bucket.get.go(es, k, False{}, v0) == Mc.Img.bucket.get(es, k) : Maybe<&2, U32>}:
  match es:
    case Nil{}:
      {==}
    case Con{Mc.Img.Entry{_, _}, _}:
      {==}

def p.bucket_get_con(+es: List<&2, Mc.Img.Entry>, +k0: List<&2, Word(8n)>, +v0: U32, +k: List<&2, Word(8n)>) ->
  Or({Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k) == Mc.Img.bucket.get(es, k) : Maybe<&2, U32>},
    {k == k0 : List<&2, Word(8n)>} & {Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k) == Some{v0} : Maybe<&2, U32>}):
  K.bool.case(Sd.Name.is_eq(k0, k),
    Or({Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k) == Mc.Img.bucket.get(es, k) : Maybe<&2, U32>},
      {k == k0 : List<&2, Word(8n)>} & {Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k) == Some{v0} : Maybe<&2, U32>}),
    ht => (
      +ek = Equal.sym(List<&2, Word(8n)>, k0, k, p.name_eq_ok(k0, k, ht))
      Inr{(ek, Equal.trans(Maybe<&2, U32>, Mc.Img.bucket.get.go(es, k, Sd.Name.is_eq(k0, k), v0),
        Mc.Img.bucket.get.go(es, k, True{}, v0), Some{v0},
        Equal.cong(Bool, Maybe<&2, U32>, b => Mc.Img.bucket.get.go(es, k, b, v0), Sd.Name.is_eq(k0, k), True{}, ht),
        p.bucket_go_true(es, k, v0)))}),
    hf =>
      Inl{Equal.trans(Maybe<&2, U32>, Mc.Img.bucket.get.go(es, k, Sd.Name.is_eq(k0, k), v0),
        Mc.Img.bucket.get.go(es, k, False{}, v0), Mc.Img.bucket.get(es, k),
        Equal.cong(Bool, Maybe<&2, U32>, b => Mc.Img.bucket.get.go(es, k, b, v0), Sd.Name.is_eq(k0, k), False{}, hf),
        p.bucket_go_false(es, k, v0))})

def p.trie_find_add_of(r: Maybe<&2, U32>, +t: Mc.Img.Trie, +h1: U32, +k0: List<&2, Word(8n)>, +v0: U32, +k: List<&2, Word(8n)>, +p: U32,
  +h: {Mc.Img.trie.find(Mc.Img.trie.add.if(r, t, h1, k0, v0), k) == p : U32}) ->
  Or({Mc.Img.trie.find(t, k) == p : U32}, {k == k0 : List<&2, Word(8n)>} & {p == v0 : U32}):
  match r:
    case Some{_}:
      Inl{h}
    case None{}:
      +h2 = Mc.Img.hash(k, 5381)
      +pt = Mc.Img.trie.put_at(5n, h1, t, k0, v0)
      +es = Mc.Img.trie.at(5n, h2, t)
      p.or_elim(
        {Mc.Img.trie.at(5n, h2, pt) == es : List<&2, Mc.Img.Entry>},
        {Mc.Img.trie.at(5n, h2, pt) == Con{Mc.Img.Entry{k0, v0}, es} : List<&2, Mc.Img.Entry>},
        Or({Mc.Img.trie.find(t, k) == p : U32}, {k == k0 : List<&2, Word(8n)>} & {p == v0 : U32}),
        p.trie_at_put(5n, h1, h2, t, k0, v0),
        ea => Inl{Equal.trans(U32, Mc.Img.trie.find(t, k), Mc.Img.trie.find(pt, k), p,
          Equal.cong(List<&2, Mc.Img.Entry>, U32, z => Mc.Img.trie.find.of(Mc.Img.bucket.get(z, k)),
            es, Mc.Img.trie.at(5n, h2, pt), Equal.sym(List<&2, Mc.Img.Entry>, Mc.Img.trie.at(5n, h2, pt), es, ea)), h)},
        ec => (
          +ef1 = Equal.cong(List<&2, Mc.Img.Entry>, U32, z => Mc.Img.trie.find.of(Mc.Img.bucket.get(z, k)),
            Mc.Img.trie.at(5n, h2, pt), Con{Mc.Img.Entry{k0, v0}, es}, ec)
          +hp1 = Equal.trans(U32, Mc.Img.trie.find.of(Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k)), Mc.Img.trie.find(pt, k), p,
            Equal.sym(U32, Mc.Img.trie.find(pt, k), Mc.Img.trie.find.of(Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k)), ef1), h)
          p.or_elim(
            {Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k) == Mc.Img.bucket.get(es, k) : Maybe<&2, U32>},
            {k == k0 : List<&2, Word(8n)>} & {Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k) == Some{v0} : Maybe<&2, U32>},
            Or({Mc.Img.trie.find(t, k) == p : U32}, {k == k0 : List<&2, Word(8n)>} & {p == v0 : U32}),
            p.bucket_get_con(es, k0, v0, k),
            eb => Inl{Equal.trans(U32, Mc.Img.trie.find(t, k),
              Mc.Img.trie.find.of(Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k)), p,
              Equal.cong(Maybe<&2, U32>, U32, z => Mc.Img.trie.find.of(z), Mc.Img.bucket.get(es, k),
                Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k),
                Equal.sym(Maybe<&2, U32>, Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k), Mc.Img.bucket.get(es, k), eb)), hp1)},
            er => p.pair_elim({k == k0 : List<&2, Word(8n)>}, {Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k) == Some{v0} : Maybe<&2, U32>},
              Or({Mc.Img.trie.find(t, k) == p : U32}, {k == k0 : List<&2, Word(8n)>} & {p == v0 : U32}), er,
              ek => esm => (
                +ev = Equal.trans(U32, v0, Mc.Img.trie.find.of(Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k)), p,
                  Equal.sym(U32, Mc.Img.trie.find.of(Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k)), v0,
                    Equal.cong(Maybe<&2, U32>, U32, z => Mc.Img.trie.find.of(z),
                      Mc.Img.bucket.get(Con{Mc.Img.Entry{k0, v0}, es}, k), Some{v0}, esm)), hp1)
                Inr{(ek, Equal.sym(U32, v0, p, ev))})))))

def Pr.trie.find_add(t, k0, v0, k, p, h):
  +h1 = Mc.Img.hash(k0, 5381)
  p.trie_find_add_of(Mc.Img.bucket.get(Mc.Img.trie.at(5n, h1, t), k0), t, h1, k0, v0, k, p, h)

def Pr.trie.find_add_if(ok, t, k0, v0, k, p, h):
  match ok:
    case True{}:
      p.or_elim(
        {Mc.Img.trie.find(t, k) == p : U32},
        {k == k0 : List<&2, Word(8n)>} & {p == v0 : U32},
        Or({Mc.Img.trie.find(t, k) == p : U32}, {True{} == True{} : Bool} & {k == k0 : List<&2, Word(8n)>} & {p == v0 : U32}),
        Pr.trie.find_add(t, k0, v0, k, p, h),
        el => Inl{el},
        er => Inr{({==}, er)})
    case False{}:
      Inl{h}

# =============================================================================
# Section 2: Law 5 — prims.body_ok (all 36 primitives -> exact HasDef closure)
# =============================================================================

def p.mk_wcmp(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie,
  +h: {Mc.Img.bool_if(Mc.Img.bool_if(Mc.Img.has_body(ds, refs, Pr.K.bcmp(), _ => Pr.B.bcmp()),
    _ => Mc.Img.has_body(ds, refs, Pr.K.wcmpf(), _ => Pr.B.wcmpf())),
    _ => Mc.Img.has_body(ds, refs, Pr.K.wcmp(), _ => Pr.B.wcmp())) == True{} : Bool}) -> Pr.Ok.wcmp(ds):
  +ok_bcmp = Mc.Img.has_body(ds, refs, Pr.K.bcmp(), _ => Pr.B.bcmp())
  +ok_wcmpf = Mc.Img.bool_if(ok_bcmp, _ => Mc.Img.has_body(ds, refs, Pr.K.wcmpf(), _ => Pr.B.wcmpf()))
  +hwf = p.bool_if_l(ok_wcmpf, _ => Mc.Img.has_body(ds, refs, Pr.K.wcmp(), _ => Pr.B.wcmp()), h)
  +hw = p.bool_if_r(ok_wcmpf, _ => Mc.Img.has_body(ds, refs, Pr.K.wcmp(), _ => Pr.B.wcmp()), h)
  +hbc = p.bool_if_l(ok_bcmp, _ => Mc.Img.has_body(ds, refs, Pr.K.wcmpf(), _ => Pr.B.wcmpf()), hwf)
  +hwf2 = p.bool_if_r(ok_bcmp, _ => Mc.Img.has_body(ds, refs, Pr.K.wcmpf(), _ => Pr.B.wcmpf()), hwf)
  (Pr.has_body.ok(ds, refs, Pr.K.bcmp(), _ => Pr.B.bcmp(), hbc),
    (Pr.has_body.ok(ds, refs, Pr.K.wcmpf(), _ => Pr.B.wcmpf(), hwf2),
      Pr.has_body.ok(ds, refs, Pr.K.wcmp(), _ => Pr.B.wcmp(), hw)))

def p.mk_ucmp(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie,
  +h: {Mc.Img.bool_if(Mc.Img.bool_if(Mc.Img.bool_if(Mc.Img.has_body(ds, refs, Pr.K.bcmp(), _ => Pr.B.bcmp()),
    _ => Mc.Img.has_body(ds, refs, Pr.K.wcmpf(), _ => Pr.B.wcmpf())),
    _ => Mc.Img.has_body(ds, refs, Pr.K.wcmp(), _ => Pr.B.wcmp())),
    _ => Mc.Img.has_body(ds, refs, Pr.K.ucmp(), _ => Pr.B.ucmp())) == True{} : Bool}) -> Pr.Ok.ucmp(ds):
  +ok_wcmp = Mc.Img.bool_if(Mc.Img.bool_if(Mc.Img.has_body(ds, refs, Pr.K.bcmp(), _ => Pr.B.bcmp()),
    _ => Mc.Img.has_body(ds, refs, Pr.K.wcmpf(), _ => Pr.B.wcmpf())),
    _ => Mc.Img.has_body(ds, refs, Pr.K.wcmp(), _ => Pr.B.wcmp()))
  (p.mk_wcmp(ds, refs, p.bool_if_l(ok_wcmp, _ => Mc.Img.has_body(ds, refs, Pr.K.ucmp(), _ => Pr.B.ucmp()), h)),
    Pr.has_body.ok(ds, refs, Pr.K.ucmp(), _ => Pr.B.ucmp(), p.bool_if_r(ok_wcmp, _ => Mc.Img.has_body(ds, refs, Pr.K.ucmp(), _ => Pr.B.ucmp()), h)))

def p.mk_wadc(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie,
  +h: {Mc.Img.bool_if(Mc.Img.bool_if(
    Mc.Img.bool_if(Mc.Img.has_body(ds, refs, Pr.K.bnot(), _ => Pr.B.bnot()), _ => Mc.Img.has_body(ds, refs, Pr.K.bxor(), _ => Pr.B.bxor())) &&
    Mc.Img.has_body(ds, refs, Pr.K.band(), _ => Pr.B.band()) &&
    Mc.Img.has_body(ds, refs, Pr.K.bor(), _ => Pr.B.bor()),
    _ => Mc.Img.has_body(ds, refs, Pr.K.bfa(), _ => Pr.B.bfa())),
    _ => Mc.Img.has_body(ds, refs, Pr.K.wadcg(), _ => Pr.B.wadcg())) == True{} : Bool}) -> Pr.Ok.wadc(ds):
  +ok_bnot = Mc.Img.has_body(ds, refs, Pr.K.bnot(), _ => Pr.B.bnot())
  +ok_band = Mc.Img.has_body(ds, refs, Pr.K.band(), _ => Pr.B.band())
  +ok_bor = Mc.Img.has_body(ds, refs, Pr.K.bor(), _ => Pr.B.bor())
  +ok_bxor = Mc.Img.bool_if(ok_bnot, _ => Mc.Img.has_body(ds, refs, Pr.K.bxor(), _ => Pr.B.bxor()))
  +ok_bfa = Mc.Img.bool_if(ok_bxor && ok_band && ok_bor, _ => Mc.Img.has_body(ds, refs, Pr.K.bfa(), _ => Pr.B.bfa()))
  +hfa = p.bool_if_l(ok_bfa, _ => Mc.Img.has_body(ds, refs, Pr.K.wadcg(), _ => Pr.B.wadcg()), h)
  +hg = p.bool_if_r(ok_bfa, _ => Mc.Img.has_body(ds, refs, Pr.K.wadcg(), _ => Pr.B.wadcg()), h)
  +h3 = p.bool_if_l(ok_bxor && ok_band && ok_bor, _ => Mc.Img.has_body(ds, refs, Pr.K.bfa(), _ => Pr.B.bfa()), hfa)
  +hfa2 = p.bool_if_r(ok_bxor && ok_band && ok_bor, _ => Mc.Img.has_body(ds, refs, Pr.K.bfa(), _ => Pr.B.bfa()), hfa)
  +h2 = K.bool.and_l(ok_bxor && ok_band, ok_bor, h3)
  +hbor = K.bool.and_r(ok_bxor && ok_band, ok_bor, h3)
  +hbxor = K.bool.and_l(ok_bxor, ok_band, h2)
  +hband = K.bool.and_r(ok_bxor, ok_band, h2)
  +hbnot = p.bool_if_l(ok_bnot, _ => Mc.Img.has_body(ds, refs, Pr.K.bxor(), _ => Pr.B.bxor()), hbxor)
  +hbxor2 = p.bool_if_r(ok_bnot, _ => Mc.Img.has_body(ds, refs, Pr.K.bxor(), _ => Pr.B.bxor()), hbxor)
  (Pr.has_body.ok(ds, refs, Pr.K.bnot(), _ => Pr.B.bnot(), hbnot),
    (Pr.has_body.ok(ds, refs, Pr.K.band(), _ => Pr.B.band(), hband),
      (Pr.has_body.ok(ds, refs, Pr.K.bor(), _ => Pr.B.bor(), hbor),
        (Pr.has_body.ok(ds, refs, Pr.K.bxor(), _ => Pr.B.bxor(), hbxor2),
          (Pr.has_body.ok(ds, refs, Pr.K.bfa(), _ => Pr.B.bfa(), hfa2),
            Pr.has_body.ok(ds, refs, Pr.K.wadcg(), _ => Pr.B.wadcg(), hg))))))

def p.prims_from_ok(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +t: Mc.Img.Trie, +dk: List<&2, Word(8n)>,
  +s_wlow: List<&2, Word(8n)>, m: Maybe<&2, List<&2, Word(8n)>>, -more: Unit -> Mc.Img.Trie,
  +k: List<&2, Word(8n)>, +p: U32,
  +h: {Mc.Img.trie.find(Mc.Img.prims.shared.on_from(m, ds, refs, t, dk, s_wlow, more), k) == p : U32}) ->
  Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32},
    Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p))):
  match m:
    case None{}:
      Inl{h}
    case Some{+rp}:
      +kwlow = List.append(&2, Word(8n), List.reverse(&2, Word(8n), rp), s_wlow)
      +ok = Mc.Img.bool_if(Mc.Img.has_body(ds, refs, kwlow, _ => Mc.Pt.word_low(kwlow)),
        _ => Mc.Img.has_body(ds, refs, dk, _ => Mc.Pt.byte_from_u32(kwlow)))
      p.or_elim(
        {Mc.Img.trie.find(t, k) == p : U32},
        {ok == True{} : Bool} & {k == dk : List<&2, Word(8n)>} & {p == Mc.P.byte_from_u32() : U32},
        Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32}, Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p))),
        Pr.trie.find_add_if(ok, t, dk, Mc.P.byte_from_u32(), k, p, h),
        el => Inr{Inl{el}},
        er => p.hit_elim(ok, k, dk, p, Mc.P.byte_from_u32(),
          Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32}, Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p))),
          er, hok => ek => ep => (
            +h1 = p.bool_if_l(Mc.Img.has_body(ds, refs, kwlow, _ => Mc.Pt.word_low(kwlow)),
              _ => Mc.Img.has_body(ds, refs, dk, _ => Mc.Pt.byte_from_u32(kwlow)), hok)
            +h2 = p.bool_if_r(Mc.Img.has_body(ds, refs, kwlow, _ => Mc.Pt.word_low(kwlow)),
              _ => Mc.Img.has_body(ds, refs, dk, _ => Mc.Pt.byte_from_u32(kwlow)), hok)
            d1 = Pr.has_body.ok(ds, refs, kwlow, _ => Mc.Pt.word_low(kwlow), h1)
            d2 = Pr.has_body.ok(ds, refs, dk, _ => Mc.Pt.byte_from_u32(kwlow), h2)
            %Equal.sym(U32, p, Mc.P.byte_from_u32(), ep) : Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32}, Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, _)))
            %Equal.sym(List<&2, Word(8n)>, k, dk, ek) : Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32}, Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, _, Mc.P.byte_from_u32())))
            Inr{Inr{(kwlow, (d1, d2))}})))

def p.prims_to_ok(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +t: Mc.Img.Trie, +dk: List<&2, Word(8n)>,
  +s_wpad: List<&2, Word(8n)>, m: Maybe<&2, List<&2, Word(8n)>>, -more: Unit -> Mc.Img.Trie,
  +k: List<&2, Word(8n)>, +p: U32,
  +h: {Mc.Img.trie.find(Mc.Img.prims.shared.on_to(m, ds, refs, t, dk,
    Mc.Img.has_body(ds, refs, Pr.K.wzero(), _ => Pr.B.wzero()), Pr.K.wzero(), s_wpad, more), k) == p : U32}) ->
  Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32},
    Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p))):
  match m:
    case None{}:
      Inl{h}
    case Some{+rp}:
      +ok_wzero = Mc.Img.has_body(ds, refs, Pr.K.wzero(), _ => Pr.B.wzero())
      +kwpad = List.append(&2, Word(8n), List.reverse(&2, Word(8n), rp), s_wpad)
      f2 : Unit -> Bool = _ => Mc.Img.bool_if(Mc.Img.has_body(ds, refs, kwpad, _ => Mc.Pt.word_pad(kwpad, Pr.K.wzero())),
        _ => Mc.Img.has_body(ds, refs, dk, _ => Mc.Pt.byte_to_u32(kwpad)))
      +ok = Mc.Img.bool_if(ok_wzero, f2)
      p.or_elim(
        {Mc.Img.trie.find(t, k) == p : U32},
        {ok == True{} : Bool} & {k == dk : List<&2, Word(8n)>} & {p == Mc.P.byte_to_u32() : U32},
        Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32}, Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p))),
        Pr.trie.find_add_if(ok, t, dk, Mc.P.byte_to_u32(), k, p, h),
        el => Inr{Inl{el}},
        er => p.hit_elim(ok, k, dk, p, Mc.P.byte_to_u32(),
          Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32}, Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p))),
          er, hok => ek => ep => (
            +h0 = p.bool_if_l(ok_wzero, f2, hok)
            +hr = p.bool_if_r(ok_wzero, f2, hok)
            +h1 = p.bool_if_l(Mc.Img.has_body(ds, refs, kwpad, _ => Mc.Pt.word_pad(kwpad, Pr.K.wzero())),
              _ => Mc.Img.has_body(ds, refs, dk, _ => Mc.Pt.byte_to_u32(kwpad)), hr)
            +h2 = p.bool_if_r(Mc.Img.has_body(ds, refs, kwpad, _ => Mc.Pt.word_pad(kwpad, Pr.K.wzero())),
              _ => Mc.Img.has_body(ds, refs, dk, _ => Mc.Pt.byte_to_u32(kwpad)), hr)
            d0 = Pr.has_body.ok(ds, refs, Pr.K.wzero(), _ => Pr.B.wzero(), h0)
            d1 = Pr.has_body.ok(ds, refs, kwpad, _ => Mc.Pt.word_pad(kwpad, Pr.K.wzero()), h1)
            d2 = Pr.has_body.ok(ds, refs, dk, _ => Mc.Pt.byte_to_u32(kwpad), h2)
            %Equal.sym(U32, p, Mc.P.byte_to_u32(), ep) : Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32}, Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, _)))
            %Equal.sym(List<&2, Word(8n)>, k, dk, ek) : Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32}, Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, _, Mc.P.byte_to_u32())))
            Inr{Inr{(kwpad, (d0, (d1, d2)))}})))

def p.prims_beq_ok(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +t: Mc.Img.Trie, +dk: List<&2, Word(8n)>,
  m: Maybe<&2, List<&2, Word(8n)>>, -more: Unit -> Mc.Img.Trie,
  +k: List<&2, Word(8n)>, +p: U32,
  +h: {Mc.Img.trie.find(Mc.Img.prims.shared.on_beq(m, ds, refs, t, dk,
    Mc.Img.bool_if(Mc.Img.bool_if(Mc.Img.has_body(ds, refs, Pr.K.bcmp(), _ => Pr.B.bcmp()),
      _ => Mc.Img.has_body(ds, refs, Pr.K.wcmpf(), _ => Pr.B.wcmpf())),
      _ => Mc.Img.has_body(ds, refs, Pr.K.wcmp(), _ => Pr.B.wcmp())) &&
    Mc.Img.has_body(ds, refs, Pr.K.ceq(), _ => Pr.B.ceq()),
    Pr.K.ceq(), Pr.K.wcmp(), more), k) == p : U32}) ->
  Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32},
    Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p))):
  match m:
    case None{}:
      Inl{h}
    case Some{_}:
      +ok_wcmp = Mc.Img.bool_if(Mc.Img.bool_if(Mc.Img.has_body(ds, refs, Pr.K.bcmp(), _ => Pr.B.bcmp()),
        _ => Mc.Img.has_body(ds, refs, Pr.K.wcmpf(), _ => Pr.B.wcmpf())),
        _ => Mc.Img.has_body(ds, refs, Pr.K.wcmp(), _ => Pr.B.wcmp()))
      +ok_ceq = Mc.Img.has_body(ds, refs, Pr.K.ceq(), _ => Pr.B.ceq())
      +ok_beq_deps = ok_wcmp && ok_ceq
      +ok = Mc.Img.bool_if(ok_beq_deps, _ => Mc.Img.has_body(ds, refs, dk, _ => Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())))
      p.or_elim(
        {Mc.Img.trie.find(t, k) == p : U32},
        {ok == True{} : Bool} & {k == dk : List<&2, Word(8n)>} & {p == Mc.P.byte_is_eq() : U32},
        Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32}, Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p))),
        Pr.trie.find_add_if(ok, t, dk, Mc.P.byte_is_eq(), k, p, h),
        el => Inr{Inl{el}},
        er => p.hit_elim(ok, k, dk, p, Mc.P.byte_is_eq(),
          Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32}, Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p))),
          er, hok => ek => ep => (
            +h0 = p.bool_if_l(ok_beq_deps, _ => Mc.Img.has_body(ds, refs, dk, _ => Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())), hok)
            +h1 = p.bool_if_r(ok_beq_deps, _ => Mc.Img.has_body(ds, refs, dk, _ => Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())), hok)
            dw = p.mk_wcmp(ds, refs, K.bool.and_l(ok_wcmp, ok_ceq, h0))
            dceq = Pr.has_body.ok(ds, refs, Pr.K.ceq(), _ => Pr.B.ceq(), K.bool.and_r(ok_wcmp, ok_ceq, h0))
            d1 = Pr.has_body.ok(ds, refs, dk, _ => Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp()), h1)
            %Equal.sym(U32, p, Mc.P.byte_is_eq(), ep) : Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32}, Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, _)))
            %Equal.sym(List<&2, Word(8n)>, k, dk, ek) : Or({Mc.Img.trie.find(more(Unit{}), k) == p : U32}, Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, _, Mc.P.byte_is_eq())))
            Inr{Inr{(dw, (dceq, d1))}})))

def p.prims_neq_ok(+ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +t: Mc.Img.Trie, +dk: List<&2, Word(8n)>,
  +s_beq: List<&2, Word(8n)>, m: Maybe<&2, List<&2, Word(8n)>>,
  +k: List<&2, Word(8n)>, +p: U32,
  +h: {Mc.Img.trie.find(Mc.Img.prims.shared.on_neq(m, ds, refs, t, dk,
    Mc.Img.has_body(ds, refs, Pr.K.band(), _ => Pr.B.band()) &&
    (Mc.Img.bool_if(Mc.Img.bool_if(Mc.Img.has_body(ds, refs, Pr.K.bcmp(), _ => Pr.B.bcmp()),
      _ => Mc.Img.has_body(ds, refs, Pr.K.wcmpf(), _ => Pr.B.wcmpf())),
      _ => Mc.Img.has_body(ds, refs, Pr.K.wcmp(), _ => Pr.B.wcmp())) &&
    Mc.Img.has_body(ds, refs, Pr.K.ceq(), _ => Pr.B.ceq())),
    Pr.K.band(), Pr.K.ceq(), Pr.K.wcmp(), s_beq), k) == p : U32}) ->
  Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p)):
  match m:
    case None{}:
      Inl{h}
    case Some{+rp}:
      +ok_band = Mc.Img.has_body(ds, refs, Pr.K.band(), _ => Pr.B.band())
      +ok_wcmp = Mc.Img.bool_if(Mc.Img.bool_if(Mc.Img.has_body(ds, refs, Pr.K.bcmp(), _ => Pr.B.bcmp()),
        _ => Mc.Img.has_body(ds, refs, Pr.K.wcmpf(), _ => Pr.B.wcmpf())),
        _ => Mc.Img.has_body(ds, refs, Pr.K.wcmp(), _ => Pr.B.wcmp()))
      +ok_ceq = Mc.Img.has_body(ds, refs, Pr.K.ceq(), _ => Pr.B.ceq())
      +ok_beq_deps = ok_wcmp && ok_ceq
      +ok_neq_deps = ok_band && ok_beq_deps
      +kbeq = List.append(&2, Word(8n), List.reverse(&2, Word(8n), rp), s_beq)
      f2 : Unit -> Bool = _ => Mc.Img.bool_if(Mc.Img.has_body(ds, refs, kbeq, _ => Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())),
        _ => Mc.Img.has_body(ds, refs, dk, _ => Mc.Pt.name_is_eq(Pr.K.band(), kbeq, dk)))
      +ok = Mc.Img.bool_if(ok_neq_deps, f2)
      p.or_elim(
        {Mc.Img.trie.find(t, k) == p : U32},
        {ok == True{} : Bool} & {k == dk : List<&2, Word(8n)>} & {p == Mc.P.name_is_eq() : U32},
        Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p)),
        Pr.trie.find_add_if(ok, t, dk, Mc.P.name_is_eq(), k, p, h),
        el => Inl{el},
        er => p.hit_elim(ok, k, dk, p, Mc.P.name_is_eq(),
          Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p)),
          er, hok => ek => ep => (
            +h0 = p.bool_if_l(ok_neq_deps, f2, hok)
            +hr = p.bool_if_r(ok_neq_deps, f2, hok)
            +h1 = p.bool_if_l(Mc.Img.has_body(ds, refs, kbeq, _ => Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())),
              _ => Mc.Img.has_body(ds, refs, dk, _ => Mc.Pt.name_is_eq(Pr.K.band(), kbeq, dk)), hr)
            +h2 = p.bool_if_r(Mc.Img.has_body(ds, refs, kbeq, _ => Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())),
              _ => Mc.Img.has_body(ds, refs, dk, _ => Mc.Pt.name_is_eq(Pr.K.band(), kbeq, dk)), hr)
            +hbq = K.bool.and_r(ok_band, ok_beq_deps, h0)
            dba = Pr.has_body.ok(ds, refs, Pr.K.band(), _ => Pr.B.band(), K.bool.and_l(ok_band, ok_beq_deps, h0))
            dw = p.mk_wcmp(ds, refs, K.bool.and_l(ok_wcmp, ok_ceq, hbq))
            dceq = Pr.has_body.ok(ds, refs, Pr.K.ceq(), _ => Pr.B.ceq(), K.bool.and_r(ok_wcmp, ok_ceq, hbq))
            d1 = Pr.has_body.ok(ds, refs, kbeq, _ => Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp()), h1)
            d2 = Pr.has_body.ok(ds, refs, dk, _ => Mc.Pt.name_is_eq(Pr.K.band(), kbeq, dk), h2)
            %Equal.sym(U32, p, Mc.P.name_is_eq(), ep) : Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, _))
            %Equal.sym(List<&2, Word(8n)>, k, dk, ek) : Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, _, Mc.P.name_is_eq()))
            Inr{(kbeq, (dba, ((dw, (dceq, d1)), d2)))})))

def p.prims_shared_ok(cur: List<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +refs: Mc.Img.Trie, +t: Mc.Img.Trie,
  +s_wlow: List<&2, Word(8n)>, +s_wpad: List<&2, Word(8n)>, +s_beq: List<&2, Word(8n)>,
  +r_from: List<&2, Word(8n)>, +r_to: List<&2, Word(8n)>, +r_beq: List<&2, Word(8n)>, +r_neq: List<&2, Word(8n)>,
  +k: List<&2, Word(8n)>, +p: U32,
  +h: {Mc.Img.trie.find(Mc.Img.prims.shared(cur, ds, refs, t,
    Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.word()), [122, 101, 114, 111])), _ => Mc.Pt.m_nat(Mc.Pt.c0(Pg.Program.name.wnil()), Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app(Mc.Pt.r((Mc.Img.pref((Mc.Img.pre.word()), [122, 101, 114, 111]))), Mc.Pt.v(0n))))),
    (Mc.Img.bool_if((Mc.Img.bool_if((Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.bool()), [99, 109, 112])), _ => Mc.Pt.m_bool( Mc.Pt.m_bool(Mc.Pt.c0(Mc.Img.name.eq()), Mc.Pt.c0(Mc.Img.name.lt())), Mc.Pt.m_bool(Mc.Pt.c0(Mc.Img.name.gt()), Mc.Pt.c0(Mc.Img.name.eq()))))), _ => Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112, 46, 102, 105, 110])), _ => Mc.Pt.lam(Mc.Pt.lam(Bk.Term.Prj{Bk.Term.Mat{Mc.Img.name.lt(), Mc.Pt.mu(Mc.Pt.c0(Mc.Img.name.lt())), Bk.Term.Mat{Mc.Img.name.eq(), Mc.Pt.mu(Mc.Pt.app_2(Mc.Pt.r((Mc.Img.pref((Mc.Img.pre.bool()), [99, 109, 112]))), Mc.Pt.v(1n), Mc.Pt.v(0n))), Bk.Term.Mat{Mc.Img.name.gt(), Mc.Pt.mu(Mc.Pt.c0(Mc.Img.name.gt())), Bk.Term.Efq{}}}}}))))), _ => Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112])), _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.eq()))), Mc.Pt.m_wcon(Mc.Pt.m_wcon(Mc.Pt.app_3(Mc.Pt.r((Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112, 46, 102, 105, 110]))), Mc.Pt.v(3n), Mc.Pt.v(1n), Mc.Pt.app_3(Mc.Pt.r((Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112]))), Mc.Pt.v(4n), Mc.Pt.v(2n), Mc.Pt.v(0n))))))))) && (Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.cmp()), [101, 113])), _ => Mc.Pt.cmp_is(Mc.Img.name.eq(), Pg.Program.name.true(), Pg.Program.name.false()))),
    (Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.bool()), [97, 110, 100])), _ => Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Mc.Pt.lam(Mc.Pt.v(0n))))) && ((Mc.Img.bool_if((Mc.Img.bool_if((Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.bool()), [99, 109, 112])), _ => Mc.Pt.m_bool( Mc.Pt.m_bool(Mc.Pt.c0(Mc.Img.name.eq()), Mc.Pt.c0(Mc.Img.name.lt())), Mc.Pt.m_bool(Mc.Pt.c0(Mc.Img.name.gt()), Mc.Pt.c0(Mc.Img.name.eq()))))), _ => Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112, 46, 102, 105, 110])), _ => Mc.Pt.lam(Mc.Pt.lam(Bk.Term.Prj{Bk.Term.Mat{Mc.Img.name.lt(), Mc.Pt.mu(Mc.Pt.c0(Mc.Img.name.lt())), Bk.Term.Mat{Mc.Img.name.eq(), Mc.Pt.mu(Mc.Pt.app_2(Mc.Pt.r((Mc.Img.pref((Mc.Img.pre.bool()), [99, 109, 112]))), Mc.Pt.v(1n), Mc.Pt.v(0n))), Bk.Term.Mat{Mc.Img.name.gt(), Mc.Pt.mu(Mc.Pt.c0(Mc.Img.name.gt())), Bk.Term.Efq{}}}}}))))), _ => Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112])), _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.eq()))), Mc.Pt.m_wcon(Mc.Pt.m_wcon(Mc.Pt.app_3(Mc.Pt.r((Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112, 46, 102, 105, 110]))), Mc.Pt.v(3n), Mc.Pt.v(1n), Mc.Pt.app_3(Mc.Pt.r((Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112]))), Mc.Pt.v(4n), Mc.Pt.v(2n), Mc.Pt.v(0n))))))))) && (Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.cmp()), [101, 113])), _ => Mc.Pt.cmp_is(Mc.Img.name.eq(), Pg.Program.name.true(), Pg.Program.name.false())))),
    Mc.Img.pref((Mc.Img.pre.word()), [122, 101, 114, 111]), Mc.Img.pref((Mc.Img.pre.bool()), [97, 110, 100]), Mc.Img.pref((Mc.Img.pre.cmp()), [101, 113]), Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112]), s_wlow, s_wpad, s_beq, r_from, r_to, r_beq, r_neq), k) == p : U32}) ->
  Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p)):
  match cur:
    case Nil{}:
      Inl{h}
    case Con{Bk.Def{+dk, _, _, _}, rest}:
      +ok_wzero = Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.word()), [122, 101, 114, 111])), _ => Mc.Pt.m_nat(Mc.Pt.c0(Pg.Program.name.wnil()), Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app(Mc.Pt.r((Mc.Img.pref((Mc.Img.pre.word()), [122, 101, 114, 111]))), Mc.Pt.v(0n)))))
      +ok_band = Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.bool()), [97, 110, 100])), _ => Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Mc.Pt.lam(Mc.Pt.v(0n))))
      +ok_wcmp = Mc.Img.bool_if((Mc.Img.bool_if((Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.bool()), [99, 109, 112])), _ => Mc.Pt.m_bool( Mc.Pt.m_bool(Mc.Pt.c0(Mc.Img.name.eq()), Mc.Pt.c0(Mc.Img.name.lt())), Mc.Pt.m_bool(Mc.Pt.c0(Mc.Img.name.gt()), Mc.Pt.c0(Mc.Img.name.eq()))))), _ => Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112, 46, 102, 105, 110])), _ => Mc.Pt.lam(Mc.Pt.lam(Bk.Term.Prj{Bk.Term.Mat{Mc.Img.name.lt(), Mc.Pt.mu(Mc.Pt.c0(Mc.Img.name.lt())), Bk.Term.Mat{Mc.Img.name.eq(), Mc.Pt.mu(Mc.Pt.app_2(Mc.Pt.r((Mc.Img.pref((Mc.Img.pre.bool()), [99, 109, 112]))), Mc.Pt.v(1n), Mc.Pt.v(0n))), Bk.Term.Mat{Mc.Img.name.gt(), Mc.Pt.mu(Mc.Pt.c0(Mc.Img.name.gt())), Bk.Term.Efq{}}}}}))))), _ => Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112])), _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.eq()))), Mc.Pt.m_wcon(Mc.Pt.m_wcon(Mc.Pt.app_3(Mc.Pt.r((Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112, 46, 102, 105, 110]))), Mc.Pt.v(3n), Mc.Pt.v(1n), Mc.Pt.app_3(Mc.Pt.r((Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112]))), Mc.Pt.v(4n), Mc.Pt.v(2n), Mc.Pt.v(0n))))))))
      +ok_ceq = Mc.Img.has_body(ds, refs, (Mc.Img.pref((Mc.Img.pre.cmp()), [101, 113])), _ => Mc.Pt.cmp_is(Mc.Img.name.eq(), Pg.Program.name.true(), Pg.Program.name.false()))
      +ok_beq_deps = ok_wcmp && ok_ceq
      +ok_neq_deps = ok_band && ok_beq_deps
      +rk = List.reverse(&2, Word(8n), dk)
      +m_neq = Mc.Img.strip_prefix(rk, r_neq)
      +m_beq = Mc.Img.strip_prefix(rk, r_beq)
      +m_to = Mc.Img.strip_prefix(rk, r_to)
      +m_from = Mc.Img.strip_prefix(rk, r_from)
      f3 : Unit -> Mc.Img.Trie = _ => Mc.Img.prims.shared.on_neq(m_neq, ds, refs, t, dk, ok_neq_deps, (Mc.Img.pref((Mc.Img.pre.bool()), [97, 110, 100])), (Mc.Img.pref((Mc.Img.pre.cmp()), [101, 113])), (Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112])), s_beq)
      f2 : Unit -> Mc.Img.Trie = _ => Mc.Img.prims.shared.on_beq(m_beq, ds, refs, t, dk, ok_beq_deps, (Mc.Img.pref((Mc.Img.pre.cmp()), [101, 113])), (Mc.Img.pref((Mc.Img.pre.word()), [99, 109, 112])), f3)
      f1 : Unit -> Mc.Img.Trie = _ => Mc.Img.prims.shared.on_to(m_to, ds, refs, t, dk, ok_wzero, (Mc.Img.pref((Mc.Img.pre.word()), [122, 101, 114, 111])), s_wpad, f2)
      +t1 = Mc.Img.prims.shared.on_from(m_from, ds, refs, t, dk, s_wlow, f1)
      p.or_elim(
        {Mc.Img.trie.find(t1, k) == p : U32},
        Pr.PrimOk(ds, k, p),
        Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p)),
        p.prims_shared_ok(rest, ds, refs, t1, s_wlow, s_wpad, s_beq, r_from, r_to, r_beq, r_neq, k, p, h),
        hp1 => p.or_elim(
          {Mc.Img.trie.find(f1(Unit{}), k) == p : U32},
          Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p)),
          Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p)),
          p.prims_from_ok(ds, refs, t, dk, s_wlow, m_from, f1, k, p, hp1),
          hp2 => p.or_elim(
            {Mc.Img.trie.find(f2(Unit{}), k) == p : U32},
            Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p)),
            Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p)),
            p.prims_to_ok(ds, refs, t, dk, s_wpad, m_to, f2, k, p, hp2),
            hp3 => p.or_elim(
              {Mc.Img.trie.find(f3(Unit{}), k) == p : U32},
              Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p)),
              Or({Mc.Img.trie.find(t, k) == p : U32}, Pr.PrimOk(ds, k, p)),
              p.prims_beq_ok(ds, refs, t, dk, m_beq, f3, k, p, hp3),
              hp4 => p.prims_neq_ok(ds, refs, t, dk, s_beq, m_neq, k, p, hp4),
              r => r),
            r => r),
          r => r),
        ok => Inr{ok})

def p.peel(+ok: Bool, +t: Mc.Img.Trie, +k0: List<&2, Word(8n)>, +id: U32, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +p: U32,
  +h: {Mc.Img.trie.find(Mc.Img.prim.add_if(ok, t, k0, id), k) == p : U32},
  on_hit: @+hok: {ok == True{} : Bool} -> @+ek: {k == k0 : List<&2, Word(8n)>} -> Pr.PrimOk(ds, k, id),
  on_miss: @+hm: {Mc.Img.trie.find(t, k) == p : U32} -> Pr.PrimOk(ds, k, p)) -> Pr.PrimOk(ds, k, p):
  p.or_elim(
    {Mc.Img.trie.find(t, k) == p : U32},
    {ok == True{} : Bool} & {k == k0 : List<&2, Word(8n)>} & {p == id : U32},
    Pr.PrimOk(ds, k, p),
    Pr.trie.find_add_if(ok, t, k0, id, k, p, h),
    hm => on_miss(hm),
    er => p.hit_elim(ok, k, k0, p, id, Pr.PrimOk(ds, k, p), er, hok => ek => ep => (
        %Equal.sym(U32, p, id, ep) : Pr.PrimOk(ds, k, _)
        on_hit(hok, ek))))

def Pr.prims.body_ok(ds, refs, k, p, hp, hz):
  # the lets of Mc.Img.prims, spelled as its body spells them: the kernel then reads
  # hp's Mc.Img.prims(ds, refs) as these very terms (one unfolding, no evaluation)
  +u = Mc.Img.pre.u32()
  +n = Mc.Img.pre.nat()
  +bl = Mc.Img.pre.bool()
  +wd = Mc.Img.pre.word()
  +cp = Mc.Img.pre.cmp()
  +k_bnot = Mc.Img.pref(bl, [110, 111, 116])
  +k_band = Mc.Img.pref(bl, [97, 110, 100])
  +k_bor = Mc.Img.pref(bl, [111, 114])
  +k_bxor = Mc.Img.pref(bl, [120, 111, 114])
  +k_bcmp = Mc.Img.pref(bl, [99, 109, 112])
  +k_bfa = Mc.Img.pref(bl, [102, 117, 108, 108, 95, 95, 97, 100, 100])
  +k_bpick = Mc.Img.pref(bl, [112, 105, 99, 107])
  +ok_bnot = Mc.Img.has_body(ds, refs, k_bnot, _ => Mc.Pt.m_bool(Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.c0(Pg.Program.name.false())))
  +ok_band = Mc.Img.has_body(ds, refs, k_band, _ => Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Mc.Pt.lam(Mc.Pt.v(0n))))
  +ok_bor = Mc.Img.has_body(ds, refs, k_bor, _ => Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.true()))))
  +ok_bxor = Mc.Img.bool_if(ok_bnot, _ => Mc.Img.has_body(ds, refs, k_bxor, _ => Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.v(0n))))))
  +ok_bcmp = Mc.Img.has_body(ds, refs, k_bcmp, _ => Mc.Pt.m_bool(
    Mc.Pt.m_bool(Mc.Pt.c0(Mc.Img.name.eq()), Mc.Pt.c0(Mc.Img.name.lt())),
    Mc.Pt.m_bool(Mc.Pt.c0(Mc.Img.name.gt()), Mc.Pt.c0(Mc.Img.name.eq()))))
  +ok_bfa = Mc.Img.bool_if(ok_bxor && ok_band && ok_bor, _ => Mc.Img.has_body(ds, refs, k_bfa, _ =>
    +ktup = Mc.Img.str([84, 117, 112, 108, 101])
    Mc.Pt.m_bool(
      Mc.Pt.lam2(Mc.Pt.lam2(Mc.Pt.c2(ktup, Mc.Pt.app_2(Mc.Pt.r(k_bxor), Mc.Pt.v(1n), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(k_band), Mc.Pt.v(1n), Mc.Pt.v(0n))))),
      Mc.Pt.lam2(Mc.Pt.lam2(Mc.Pt.c2(ktup, Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.app_2(Mc.Pt.r(k_bxor), Mc.Pt.v(1n), Mc.Pt.v(0n))), Mc.Pt.app_2(Mc.Pt.r(k_bor), Mc.Pt.v(1n), Mc.Pt.v(0n))))))))
  +ok_bpick = Mc.Img.has_body(ds, refs, k_bpick, _ => Mc.Pt.lam0(Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.v(0n))), Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.v(1n))))))
  +k_ceq = Mc.Img.pref(cp, [101, 113])
  +k_clt = Mc.Img.pref(cp, [108, 116])
  +k_cle = Mc.Img.pref(cp, [108, 101])
  +k_cgt = Mc.Img.pref(cp, [103, 116])
  +k_cge = Mc.Img.pref(cp, [103, 101])
  +ok_ceq = Mc.Img.has_body(ds, refs, k_ceq, _ => Mc.Pt.cmp_is(Mc.Img.name.eq(), Pg.Program.name.true(), Pg.Program.name.false()))
  +ok_clt = Mc.Img.has_body(ds, refs, k_clt, _ => Mc.Pt.cmp_is(Mc.Img.name.lt(), Pg.Program.name.true(), Pg.Program.name.false()))
  +ok_cle = Mc.Img.has_body(ds, refs, k_cle, _ => Mc.Pt.cmp_is(Mc.Img.name.gt(), Pg.Program.name.false(), Pg.Program.name.true()))
  +ok_cgt = Mc.Img.has_body(ds, refs, k_cgt, _ => Mc.Pt.cmp_is(Mc.Img.name.gt(), Pg.Program.name.true(), Pg.Program.name.false()))
  +ok_cge = Mc.Img.has_body(ds, refs, k_cge, _ => Mc.Pt.cmp_is(Mc.Img.name.lt(), Pg.Program.name.false(), Pg.Program.name.true()))
  +k_ndbl = Mc.Img.pref(n, [100, 111, 117, 98, 108, 101])
  +k_nadd = Mc.Img.pref(n, [97, 100, 100])
  +k_nsub = Mc.Img.pref(n, [115, 117, 98])
  +k_ncmp = Mc.Img.pref(n, [99, 109, 112])
  +k_neq = Mc.Img.pref(n, [105, 115, 95, 95, 101, 113])
  +k_nlt = Mc.Img.pref(n, [105, 115, 95, 95, 108, 116])
  +k_nge = Mc.Img.pref(n, [105, 115, 95, 95, 103, 101])
  +k_nmax = Mc.Img.pref(n, [109, 97, 120])
  +ok_ndbl = Mc.Img.has_body(ds, refs, k_ndbl, _ =>
    Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.zero()), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.v(0n))))))
  +ok_nadd = Mc.Img.has_body(ds, refs, k_nadd, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app_2(Mc.Pt.r(k_nadd), Mc.Pt.v(1n), Mc.Pt.v(0n))))))
  +ok_nsub = Mc.Img.has_body(ds, refs, k_nsub, _ =>
    Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), Mc.Pt.m_nat(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(k_nsub), Mc.Pt.v(1n), Mc.Pt.v(0n)))))
  +ok_ncmp = Mc.Img.has_body(ds, refs, k_ncmp, _ => Mc.Pt.m_nat(
    Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.eq()), Mc.Pt.c0(Mc.Img.name.lt())),
    Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.gt()), Mc.Pt.app_2(Mc.Pt.r(k_ncmp), Mc.Pt.v(1n), Mc.Pt.v(0n)))))
  +ok_neq = Mc.Img.bool_if(ok_ncmp && ok_ceq, _ => Mc.Img.has_body(ds, refs, k_neq, _ => Mc.Pt.rel(k_ncmp, k_ceq)))
  +ok_nlt = Mc.Img.bool_if(ok_ncmp && ok_clt, _ => Mc.Img.has_body(ds, refs, k_nlt, _ => Mc.Pt.rel(k_ncmp, k_clt)))
  +ok_nge = Mc.Img.bool_if(ok_ncmp && ok_cge, _ => Mc.Img.has_body(ds, refs, k_nge, _ => Mc.Pt.rel(k_ncmp, k_cge)))
  +ok_nmax = Mc.Img.has_body(ds, refs, k_nmax, _ =>
    Mc.Pt.m_nat2(Mc.Pt.lam2(Mc.Pt.v(0n)), Mc.Pt.m_nat2(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.r(k_nmax), Mc.Pt.v(1n)), Mc.Pt.v(0n))))))
  +k_wzero = Mc.Img.pref(wd, [122, 101, 114, 111])
  +k_wnot = Mc.Img.pref(wd, [110, 111, 116])
  +k_wand = Mc.Img.pref(wd, [97, 110, 100])
  +k_wor = Mc.Img.pref(wd, [111, 114])
  +k_wshlp = Mc.Img.pref(wd, [115, 104, 108, 46, 112, 117, 116])
  +k_wshl = Mc.Img.pref(wd, [115, 104, 108])
  +k_wshrp = Mc.Img.pref(wd, [115, 104, 114, 46, 112, 97, 100])
  +k_wshr = Mc.Img.pref(wd, [115, 104, 114])
  +k_wcmpf = Mc.Img.pref(wd, [99, 109, 112, 46, 102, 105, 110])
  +k_wcmp = Mc.Img.pref(wd, [99, 109, 112])
  +k_winc = Mc.Img.pref(wd, [105, 110, 99])
  +k_wadcg = Mc.Img.pref(wd, [97, 100, 99, 46, 103, 114, 111, 117, 112])
  +k_wadd = Mc.Img.pref(wd, [97, 100, 100])
  +k_wsub = Mc.Img.pref(wd, [115, 117, 98])
  +k_wtnat = Mc.Img.pref(wd, [116, 111, 95, 95, 110, 97, 116])
  +k_word = Mc.Img.str([87, 111, 114, 100])
  +k_wadc = Mc.Img.pref(wd, [97, 100, 99])
  +k_wadcc = Mc.Img.pref(wd, [97, 100, 99, 46, 99, 111, 110])
  +ok_wzero = Mc.Img.has_body(ds, refs, k_wzero, _ =>
    Mc.Pt.m_nat(Mc.Pt.c0(Pg.Program.name.wnil()), Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app(Mc.Pt.r(k_wzero), Mc.Pt.v(0n)))))
  +ok_wnot = Mc.Img.bool_if(ok_bnot, _ => Mc.Img.has_body(ds, refs, k_wnot, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())),
      Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.v(1n)), Mc.Pt.app_2(Mc.Pt.r(k_wnot), Mc.Pt.v(2n), Mc.Pt.v(0n)))))))
  +ok_wand = Mc.Img.bool_if(ok_band, _ => Mc.Img.has_body(ds, refs, k_wand, _ => Mc.Pt.word_bin(k_wand, k_band)))
  +ok_wor = Mc.Img.bool_if(ok_bor, _ => Mc.Img.has_body(ds, refs, k_wor, _ => Mc.Pt.word_bin(k_wor, k_bor)))
  +ok_wshlp = Mc.Img.has_body(ds, refs, k_wshlp, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil()))),
      Mc.Pt.lam(Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.v(2n), Mc.Pt.app_3(Mc.Pt.r(k_wshlp), Mc.Pt.v(3n), Mc.Pt.v(1n), Mc.Pt.v(0n)))))))
  +ok_wshl = Mc.Img.bool_if(ok_wshlp, _ => Mc.Img.has_body(ds, refs, k_wshl, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())),
      Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_3(Mc.Pt.r(k_wshlp), Mc.Pt.v(2n), Mc.Pt.v(1n), Mc.Pt.v(0n)))))))
  +ok_wshrp = Mc.Img.has_body(ds, refs, k_wshrp, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.v(0n))),
      Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.v(1n), Mc.Pt.app_2(Mc.Pt.r(k_wshrp), Mc.Pt.v(2n), Mc.Pt.v(0n))))))
  +ok_wshr = Mc.Img.bool_if(ok_wshrp, _ => Mc.Img.has_body(ds, refs, k_wshr, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())),
      Mc.Pt.m_wcon(Mc.Pt.app_2(Mc.Pt.r(k_wshrp), Mc.Pt.v(2n), Mc.Pt.v(0n))))))
  +ok_wcmpf = Mc.Img.bool_if(ok_bcmp, _ => Mc.Img.has_body(ds, refs, k_wcmpf, _ =>
    Mc.Pt.lam(Mc.Pt.lam(Bk.Term.Prj{Bk.Term.Mat{Mc.Img.name.lt(), Mc.Pt.mu(Mc.Pt.c0(Mc.Img.name.lt())),
      Bk.Term.Mat{Mc.Img.name.eq(), Mc.Pt.mu(Mc.Pt.app_2(Mc.Pt.r(k_bcmp), Mc.Pt.v(1n), Mc.Pt.v(0n))),
        Bk.Term.Mat{Mc.Img.name.gt(), Mc.Pt.mu(Mc.Pt.c0(Mc.Img.name.gt())), Bk.Term.Efq{}}}}}))))
  +ok_wcmp = Mc.Img.bool_if(ok_wcmpf, _ => Mc.Img.has_body(ds, refs, k_wcmp, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.eq()))),
      Mc.Pt.m_wcon(Mc.Pt.m_wcon(Mc.Pt.app_3(Mc.Pt.r(k_wcmpf), Mc.Pt.v(3n), Mc.Pt.v(1n), Mc.Pt.app_3(Mc.Pt.r(k_wcmp), Mc.Pt.v(4n), Mc.Pt.v(2n), Mc.Pt.v(0n))))))))
  +ok_winc = Mc.Img.has_body(ds, refs, k_winc, _ =>
    Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())),
      Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool(
        Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.v(0n))))},
        Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_2(Mc.Pt.r(k_winc), Mc.Pt.v(1n), Mc.Pt.v(0n)))))})})))
  +ok_wadcg = Mc.Img.bool_if(ok_bfa, _ => Mc.Img.has_body(ds, refs, k_wadcg, _ =>
    Mc.Pt.word_adc_group(k_wadcg, k_wadc, k_wadcc, k_bfa, k_bnot, k_word, Mc.Img.str([84, 117, 112, 108, 101]))))
  +ok_wadd = Mc.Img.bool_if(ok_wadcg, _ => Mc.Img.has_body(ds, refs, k_wadd, _ =>
    Mc.Pt.word_addsub(Pg.Program.name.false(), Pg.Program.name.false(), k_wadcg, k_wadc, k_word)))
  +ok_wsub = Mc.Img.bool_if(ok_wadcg, _ => Mc.Img.has_body(ds, refs, k_wsub, _ =>
    Mc.Pt.word_addsub(Pg.Program.name.true(), Pg.Program.name.true(), k_wadcg, k_wadc, k_word)))
  +ok_wtnat = Mc.Img.bool_if(ok_ndbl, _ => Mc.Img.has_body(ds, refs, k_wtnat, _ =>
    Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())),
      Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool(
        Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n)))))},
        Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n))))))})}))))
  +k_ulit0 = Mc.Img.pref(u, [108, 105, 116, 48])
  +k_uinc = Mc.Img.pref(u, [105, 110, 99])
  +k_ushl = Mc.Img.pref(u, [115, 104, 108])
  +k_ushr = Mc.Img.pref(u, [115, 104, 114])
  +k_unot = Mc.Img.pref(u, [110, 111, 116])
  +k_uzero = Mc.Img.pref(u, [105, 115, 95, 95, 122, 101, 114, 111])
  +k_ufnat = Mc.Img.pref(u, [102, 114, 111, 109, 95, 95, 110, 97, 116])
  +k_utnat = Mc.Img.pref(u, [116, 111, 95, 95, 110, 97, 116])
  +k_uadd = Mc.Img.pref(u, [97, 100, 100])
  +k_usub = Mc.Img.pref(u, [115, 117, 98])
  +k_uand = Mc.Img.pref(u, [97, 110, 100])
  +k_uor = Mc.Img.pref(u, [111, 114])
  +k_umax = Mc.Img.pref(u, [109, 97, 120])
  +k_ushln = Mc.Img.pref(u, [115, 104, 108, 110])
  +k_ushrn = Mc.Img.pref(u, [115, 104, 114, 110])
  +k_ucmp = Mc.Img.pref(u, [99, 109, 112])
  +k_ueq = Mc.Img.pref(u, [105, 115, 95, 95, 101, 113])
  +k_une = Mc.Img.pref(u, [105, 115, 95, 95, 110, 101])
  +k_ult = Mc.Img.pref(u, [105, 115, 95, 95, 108, 116])
  +k_ule = Mc.Img.pref(u, [105, 115, 95, 95, 108, 101])
  +k_ugt = Mc.Img.pref(u, [105, 115, 95, 95, 103, 116])
  +k_uge = Mc.Img.pref(u, [105, 115, 95, 95, 103, 101])
  +ok_ulit0 = Mc.Img.has_body(ds, refs, k_ulit0, _ => Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.wzero(32n)))
  +ok_uinc = Mc.Img.bool_if(ok_winc, _ => Mc.Img.has_body(ds, refs, k_uinc, _ => Mc.Pt.u32_un(k_winc)))
  +ok_ushl = Mc.Img.bool_if(ok_wshl, _ => Mc.Img.has_body(ds, refs, k_ushl, _ => Mc.Pt.u32_un(k_wshl)))
  +ok_ushr = Mc.Img.bool_if(ok_wshr, _ => Mc.Img.has_body(ds, refs, k_ushr, _ => Mc.Pt.u32_un(k_wshr)))
  +ok_unot = Mc.Img.bool_if(ok_wnot, _ => Mc.Img.has_body(ds, refs, k_unot, _ => Mc.Pt.u32_un(k_wnot)))
  +ok_ufnat = Mc.Img.bool_if(ok_uinc && ok_ulit0, _ => Mc.Img.has_body(ds, refs, k_ufnat, _ =>
    Mc.Pt.m_nat(Mc.Pt.r(k_ulit0), Mc.Pt.app(Mc.Pt.r(k_uinc), Mc.Pt.app(Mc.Pt.r(k_ufnat), Mc.Pt.v(0n))))))
  +ok_utnat = Mc.Img.bool_if(ok_wtnat, _ => Mc.Img.has_body(ds, refs, k_utnat, _ =>
    Mc.Pt.m_u32(Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.nat(32n), Mc.Pt.v(0n)))))
  +ok_uadd = Mc.Img.bool_if(ok_wadd, _ => Mc.Img.has_body(ds, refs, k_uadd, _ => Mc.Pt.u32_bin(k_wadd)))
  +ok_usub = Mc.Img.bool_if(ok_wsub, _ => Mc.Img.has_body(ds, refs, k_usub, _ => Mc.Pt.u32_bin(k_wsub)))
  +ok_uand = Mc.Img.bool_if(ok_wand, _ => Mc.Img.has_body(ds, refs, k_uand, _ => Mc.Pt.u32_bin(k_wand)))
  +ok_uor = Mc.Img.bool_if(ok_wor, _ => Mc.Img.has_body(ds, refs, k_uor, _ => Mc.Pt.u32_bin(k_wor)))
  +ok_ushln = Mc.Img.bool_if(ok_ushl, _ => Mc.Img.has_body(ds, refs, k_ushln, _ => Mc.Pt.u32_shn(k_ushl, k_ushln)))
  +ok_ushrn = Mc.Img.bool_if(ok_ushr, _ => Mc.Img.has_body(ds, refs, k_ushrn, _ => Mc.Pt.u32_shn(k_ushr, k_ushrn)))
  +ok_ucmp = Mc.Img.bool_if(ok_wcmp, _ => Mc.Img.has_body(ds, refs, k_ucmp, _ =>
    Mc.Pt.m_u32(Mc.Pt.m_u32(Mc.Pt.app_3(Mc.Pt.r(k_wcmp), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n))))))
  +ok_ueq = Mc.Img.bool_if(ok_ucmp && ok_ceq, _ => Mc.Img.has_body(ds, refs, k_ueq, _ => Mc.Pt.rel(k_ucmp, k_ceq)))
  +ok_une = Mc.Img.bool_if(ok_ucmp && ok_ceq && ok_bnot, _ => Mc.Img.has_body(ds, refs, k_une, _ =>
    Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.app(Mc.Pt.r(k_ceq), Mc.Pt.app_2(Mc.Pt.r(k_ucmp), Mc.Pt.v(1n), Mc.Pt.v(0n))))))))
  +ok_ult = Mc.Img.bool_if(ok_ucmp && ok_clt, _ => Mc.Img.has_body(ds, refs, k_ult, _ => Mc.Pt.rel(k_ucmp, k_clt)))
  +ok_ule = Mc.Img.bool_if(ok_ucmp && ok_cle, _ => Mc.Img.has_body(ds, refs, k_ule, _ => Mc.Pt.rel(k_ucmp, k_cle)))
  +ok_ugt = Mc.Img.bool_if(ok_ucmp && ok_cgt, _ => Mc.Img.has_body(ds, refs, k_ugt, _ => Mc.Pt.rel(k_ucmp, k_cgt)))
  +ok_uge = Mc.Img.bool_if(ok_ucmp && ok_cge, _ => Mc.Img.has_body(ds, refs, k_uge, _ => Mc.Pt.rel(k_ucmp, k_cge)))
  +ok_uzero = Mc.Img.bool_if(ok_ueq && ok_ulit0, _ => Mc.Img.has_body(ds, refs, k_uzero, _ =>
    Mc.Pt.lam(Mc.Pt.app_2(Mc.Pt.r(k_ueq), Mc.Pt.v(0n), Mc.Pt.r(k_ulit0)))))
  +ok_umax = Mc.Img.bool_if(ok_ult && ok_bpick, _ => Mc.Img.has_body(ds, refs, k_umax, _ =>
    Mc.Pt.m_u32_2(Mc.Pt.m_u32_2(Mc.Pt.app_3(Mc.Pt.app0(Mc.Pt.r(k_bpick), Mc.Pt.r(Mc.Img.name.u32())),
      Mc.Pt.app_2(Mc.Pt.r(k_ult), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n))),
      Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)))))))
  +t1 = Mc.Img.prim.add_if(ok_uinc, Mc.Img.Trie.none{}, k_uinc, Mc.P.u32_inc())
  +t2 = Mc.Img.prim.add_if(ok_ushl, t1, k_ushl, Mc.P.u32_shl())
  +t3 = Mc.Img.prim.add_if(ok_ushr, t2, k_ushr, Mc.P.u32_shr())
  +t4 = Mc.Img.prim.add_if(ok_unot, t3, k_unot, Mc.P.u32_not())
  +t5 = Mc.Img.prim.add_if(ok_uzero, t4, k_uzero, Mc.P.u32_is_zero())
  +t6 = Mc.Img.prim.add_if(ok_ufnat, t5, k_ufnat, Mc.P.u32_from_nat())
  +t7 = Mc.Img.prim.add_if(ok_utnat, t6, k_utnat, Mc.P.u32_to_nat())
  +t8 = Mc.Img.prim.add_if(ok_uadd, t7, k_uadd, Mc.P.u32_add())
  +t9 = Mc.Img.prim.add_if(ok_usub, t8, k_usub, Mc.P.u32_sub())
  +t10 = Mc.Img.prim.add_if(ok_uand, t9, k_uand, Mc.P.u32_and())
  +t11 = Mc.Img.prim.add_if(ok_uor, t10, k_uor, Mc.P.u32_or())
  +t12 = Mc.Img.prim.add_if(ok_umax, t11, k_umax, Mc.P.u32_max())
  +t13 = Mc.Img.prim.add_if(ok_ushln, t12, k_ushln, Mc.P.u32_shln())
  +t14 = Mc.Img.prim.add_if(ok_ushrn, t13, k_ushrn, Mc.P.u32_shrn())
  +t15 = Mc.Img.prim.add_if(ok_ucmp, t14, k_ucmp, Mc.P.u32_cmp())
  +t16 = Mc.Img.prim.add_if(ok_ueq, t15, k_ueq, Mc.P.u32_is_eq())
  +t17 = Mc.Img.prim.add_if(ok_une, t16, k_une, Mc.P.u32_is_ne())
  +t18 = Mc.Img.prim.add_if(ok_ult, t17, k_ult, Mc.P.u32_is_lt())
  +t19 = Mc.Img.prim.add_if(ok_ule, t18, k_ule, Mc.P.u32_is_le())
  +t20 = Mc.Img.prim.add_if(ok_ugt, t19, k_ugt, Mc.P.u32_is_gt())
  +t21 = Mc.Img.prim.add_if(ok_uge, t20, k_uge, Mc.P.u32_is_ge())
  +t22 = Mc.Img.prim.add_if(ok_nadd, t21, k_nadd, Mc.P.nat_add())
  +t23 = Mc.Img.prim.add_if(ok_nsub, t22, k_nsub, Mc.P.nat_sub())
  +t24 = Mc.Img.prim.add_if(ok_neq, t23, k_neq, Mc.P.nat_is_eq())
  +t25 = Mc.Img.prim.add_if(ok_nlt, t24, k_nlt, Mc.P.nat_is_lt())
  +t26 = Mc.Img.prim.add_if(ok_nge, t25, k_nge, Mc.P.nat_is_ge())
  +t27 = Mc.Img.prim.add_if(ok_nmax, t26, k_nmax, Mc.P.nat_max())
  +t28 = Mc.Img.prim.add_if(ok_ndbl, t27, k_ndbl, Mc.P.nat_double())
  +t29 = Mc.Img.prim.add_if(ok_wtnat, t28, k_wtnat, Mc.P.word_to_nat())
  +t30 = Mc.Img.prim.add_if(ok_bnot, t29, k_bnot, Mc.P.bool_not())
  +t31 = Mc.Img.prim.add_if(ok_band, t30, k_band, Mc.P.bool_and())
  +t32 = Mc.Img.prim.add_if(ok_bor, t31, k_bor, Mc.P.bool_or())
  +s_wlow = Mc.Img.str([95, 51, 97, 95, 87, 111, 114, 100, 46, 108, 111, 119])
  +s_wpad = Mc.Img.str([95, 51, 97, 95, 87, 111, 114, 100, 46, 112, 97, 100])
  +s_beq = Mc.Img.str([95, 51, 97, 95, 66, 121, 116, 101, 46, 105, 115, 95, 95, 101, 113])
  +r_from = List.reverse(&2, Word(8n), Mc.Img.str([95, 51, 97, 95, 66, 121, 116, 101, 46, 102, 114, 111, 109, 95, 95, 117, 51, 50]))
  +r_to = List.reverse(&2, Word(8n), Mc.Img.str([95, 51, 97, 95, 66, 121, 116, 101, 46, 116, 111, 95, 95, 117, 51, 50]))
  +r_beq = List.reverse(&2, Word(8n), s_beq)
  +r_neq = List.reverse(&2, Word(8n), Mc.Img.str([95, 51, 97, 95, 78, 97, 109, 101, 46, 105, 115, 95, 95, 101, 113]))
  +ok_beq_deps = ok_wcmp && ok_ceq
  +ok_neq_deps = ok_band && ok_beq_deps

  p.or_elim(
    {Mc.Img.trie.find(t32, k) == p : U32},
    Pr.PrimOk(ds, k, p),
    Pr.PrimOk(ds, k, p),
    p.prims_shared_ok(ds, ds, refs, t32, s_wlow, s_wpad, s_beq, r_from, r_to, r_beq, r_neq, k, p, hp),
    h32 => p.peel(ok_bor, t31, k_bor, Mc.P.bool_or(), ds, k, p, h32,
      hok => ek => (ek, Pr.has_body.ok(ds, refs, k_bor, _ => Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.true()))), hok)),
      h31 => p.peel(ok_band, t30, k_band, Mc.P.bool_and(), ds, k, p, h31,
        hok => ek => (ek, Pr.has_body.ok(ds, refs, k_band, _ => Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Mc.Pt.lam(Mc.Pt.v(0n))), hok)),
        h30 => p.peel(ok_bnot, t29, k_bnot, Mc.P.bool_not(), ds, k, p, h30,
          hok => ek => (ek, Pr.has_body.ok(ds, refs, k_bnot, _ => Mc.Pt.m_bool(Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.c0(Pg.Program.name.false())), hok)),
          h29 => p.peel(ok_wtnat, t28, k_wtnat, Mc.P.word_to_nat(), ds, k, p, h29,
            hok => ek => (ek, (Pr.has_body.ok(ds, refs, k_ndbl, _ => Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.zero()), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.v(0n))))), p.bool_if_l(ok_ndbl, _ => Mc.Img.has_body(ds, refs, k_wtnat, _ => Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool( Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n)))))}, Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n))))))})}))), hok)),
              Pr.has_body.ok(ds, refs, k_wtnat, _ => Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool( Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n)))))}, Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n))))))})})), p.bool_if_r(ok_ndbl, _ => Mc.Img.has_body(ds, refs, k_wtnat, _ => Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool( Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n)))))}, Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n))))))})}))), hok)))),
            h28 => p.peel(ok_ndbl, t27, k_ndbl, Mc.P.nat_double(), ds, k, p, h28,
              hok => ek => (ek, Pr.has_body.ok(ds, refs, k_ndbl, _ => Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.zero()), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.v(0n))))), hok)),
              h27 => p.peel(ok_nmax, t26, k_nmax, Mc.P.nat_max(), ds, k, p, h27,
                hok => ek => (ek, Pr.has_body.ok(ds, refs, k_nmax, _ => Mc.Pt.m_nat2(Mc.Pt.lam2(Mc.Pt.v(0n)), Mc.Pt.m_nat2(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.r(k_nmax), Mc.Pt.v(1n)), Mc.Pt.v(0n))))), hok)),
                h26 => p.peel(ok_nge, t25, k_nge, Mc.P.nat_is_ge(), ds, k, p, h26,
                  hok => ek => (
                    +hl = p.bool_if_l(ok_ncmp && ok_cge, _ => Mc.Img.has_body(ds, refs, k_nge, _ => Mc.Pt.rel(k_ncmp, k_cge)), hok)
                    +hr = p.bool_if_r(ok_ncmp && ok_cge, _ => Mc.Img.has_body(ds, refs, k_nge, _ => Mc.Pt.rel(k_ncmp, k_cge)), hok)
                    (ek, (Pr.has_body.ok(ds, refs, k_ncmp, _ => Mc.Pt.m_nat( Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.eq()), Mc.Pt.c0(Mc.Img.name.lt())), Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.gt()), Mc.Pt.app_2(Mc.Pt.r(k_ncmp), Mc.Pt.v(1n), Mc.Pt.v(0n)))), K.bool.and_l(ok_ncmp, ok_cge, hl)),
                      (Pr.has_body.ok(ds, refs, k_cge, _ => Mc.Pt.cmp_is(Mc.Img.name.lt(), Pg.Program.name.false(), Pg.Program.name.true()), K.bool.and_r(ok_ncmp, ok_cge, hl)),
                        Pr.has_body.ok(ds, refs, k_nge, _ => Mc.Pt.rel(k_ncmp, k_cge), hr))))),
                  h25 => p.peel(ok_nlt, t24, k_nlt, Mc.P.nat_is_lt(), ds, k, p, h25,
                    hok => ek => (
                      +hl = p.bool_if_l(ok_ncmp && ok_clt, _ => Mc.Img.has_body(ds, refs, k_nlt, _ => Mc.Pt.rel(k_ncmp, k_clt)), hok)
                      +hr = p.bool_if_r(ok_ncmp && ok_clt, _ => Mc.Img.has_body(ds, refs, k_nlt, _ => Mc.Pt.rel(k_ncmp, k_clt)), hok)
                      (ek, (Pr.has_body.ok(ds, refs, k_ncmp, _ => Mc.Pt.m_nat( Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.eq()), Mc.Pt.c0(Mc.Img.name.lt())), Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.gt()), Mc.Pt.app_2(Mc.Pt.r(k_ncmp), Mc.Pt.v(1n), Mc.Pt.v(0n)))), K.bool.and_l(ok_ncmp, ok_clt, hl)),
                        (Pr.has_body.ok(ds, refs, k_clt, _ => Mc.Pt.cmp_is(Mc.Img.name.lt(), Pg.Program.name.true(), Pg.Program.name.false()), K.bool.and_r(ok_ncmp, ok_clt, hl)),
                          Pr.has_body.ok(ds, refs, k_nlt, _ => Mc.Pt.rel(k_ncmp, k_clt), hr))))),
                    h24 => p.peel(ok_neq, t23, k_neq, Mc.P.nat_is_eq(), ds, k, p, h24,
                      hok => ek => (
                        +hl = p.bool_if_l(ok_ncmp && ok_ceq, _ => Mc.Img.has_body(ds, refs, k_neq, _ => Mc.Pt.rel(k_ncmp, k_ceq)), hok)
                        +hr = p.bool_if_r(ok_ncmp && ok_ceq, _ => Mc.Img.has_body(ds, refs, k_neq, _ => Mc.Pt.rel(k_ncmp, k_ceq)), hok)
                        (ek, (Pr.has_body.ok(ds, refs, k_ncmp, _ => Mc.Pt.m_nat( Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.eq()), Mc.Pt.c0(Mc.Img.name.lt())), Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.gt()), Mc.Pt.app_2(Mc.Pt.r(k_ncmp), Mc.Pt.v(1n), Mc.Pt.v(0n)))), K.bool.and_l(ok_ncmp, ok_ceq, hl)),
                          (Pr.has_body.ok(ds, refs, k_ceq, _ => Mc.Pt.cmp_is(Mc.Img.name.eq(), Pg.Program.name.true(), Pg.Program.name.false()), K.bool.and_r(ok_ncmp, ok_ceq, hl)),
                            Pr.has_body.ok(ds, refs, k_neq, _ => Mc.Pt.rel(k_ncmp, k_ceq), hr))))),
                      h23 => p.peel(ok_nsub, t22, k_nsub, Mc.P.nat_sub(), ds, k, p, h23,
                        hok => ek => (ek, Pr.has_body.ok(ds, refs, k_nsub, _ => Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), Mc.Pt.m_nat(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(k_nsub), Mc.Pt.v(1n), Mc.Pt.v(0n)))), hok)),
                        h22 => p.peel(ok_nadd, t21, k_nadd, Mc.P.nat_add(), ds, k, p, h22,
                          hok => ek => (ek, Pr.has_body.ok(ds, refs, k_nadd, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app_2(Mc.Pt.r(k_nadd), Mc.Pt.v(1n), Mc.Pt.v(0n))))), hok)),
                          h21 => p.peel(ok_uge, t20, k_uge, Mc.P.u32_is_ge(), ds, k, p, h21,
                            hok => ek => (
                              +hl = p.bool_if_l(ok_ucmp && ok_cge, _ => Mc.Img.has_body(ds, refs, k_uge, _ => Mc.Pt.rel(k_ucmp, k_cge)), hok)
                              +hr = p.bool_if_r(ok_ucmp && ok_cge, _ => Mc.Img.has_body(ds, refs, k_uge, _ => Mc.Pt.rel(k_ucmp, k_cge)), hok)
                              (ek, (p.mk_ucmp(ds, refs, K.bool.and_l(ok_ucmp, ok_cge, hl)),
                                (Pr.has_body.ok(ds, refs, k_cge, _ => Mc.Pt.cmp_is(Mc.Img.name.lt(), Pg.Program.name.false(), Pg.Program.name.true()), K.bool.and_r(ok_ucmp, ok_cge, hl)),
                                  Pr.has_body.ok(ds, refs, k_uge, _ => Mc.Pt.rel(k_ucmp, k_cge), hr))))),
                            h20 => p.peel(ok_ugt, t19, k_ugt, Mc.P.u32_is_gt(), ds, k, p, h20,
                              hok => ek => (
                                +hl = p.bool_if_l(ok_ucmp && ok_cgt, _ => Mc.Img.has_body(ds, refs, k_ugt, _ => Mc.Pt.rel(k_ucmp, k_cgt)), hok)
                                +hr = p.bool_if_r(ok_ucmp && ok_cgt, _ => Mc.Img.has_body(ds, refs, k_ugt, _ => Mc.Pt.rel(k_ucmp, k_cgt)), hok)
                                (ek, (p.mk_ucmp(ds, refs, K.bool.and_l(ok_ucmp, ok_cgt, hl)),
                                  (Pr.has_body.ok(ds, refs, k_cgt, _ => Mc.Pt.cmp_is(Mc.Img.name.gt(), Pg.Program.name.true(), Pg.Program.name.false()), K.bool.and_r(ok_ucmp, ok_cgt, hl)),
                                    Pr.has_body.ok(ds, refs, k_ugt, _ => Mc.Pt.rel(k_ucmp, k_cgt), hr))))),
                              h19 => p.peel(ok_ule, t18, k_ule, Mc.P.u32_is_le(), ds, k, p, h19,
                                hok => ek => (
                                  +hl = p.bool_if_l(ok_ucmp && ok_cle, _ => Mc.Img.has_body(ds, refs, k_ule, _ => Mc.Pt.rel(k_ucmp, k_cle)), hok)
                                  +hr = p.bool_if_r(ok_ucmp && ok_cle, _ => Mc.Img.has_body(ds, refs, k_ule, _ => Mc.Pt.rel(k_ucmp, k_cle)), hok)
                                  (ek, (p.mk_ucmp(ds, refs, K.bool.and_l(ok_ucmp, ok_cle, hl)),
                                    (Pr.has_body.ok(ds, refs, k_cle, _ => Mc.Pt.cmp_is(Mc.Img.name.gt(), Pg.Program.name.false(), Pg.Program.name.true()), K.bool.and_r(ok_ucmp, ok_cle, hl)),
                                      Pr.has_body.ok(ds, refs, k_ule, _ => Mc.Pt.rel(k_ucmp, k_cle), hr))))),
                                h18 => p.peel(ok_ult, t17, k_ult, Mc.P.u32_is_lt(), ds, k, p, h18,
                                  hok => ek => (
                                    +hl = p.bool_if_l(ok_ucmp && ok_clt, _ => Mc.Img.has_body(ds, refs, k_ult, _ => Mc.Pt.rel(k_ucmp, k_clt)), hok)
                                    +hr = p.bool_if_r(ok_ucmp && ok_clt, _ => Mc.Img.has_body(ds, refs, k_ult, _ => Mc.Pt.rel(k_ucmp, k_clt)), hok)
                                    (ek, (p.mk_ucmp(ds, refs, K.bool.and_l(ok_ucmp, ok_clt, hl)),
                                      (Pr.has_body.ok(ds, refs, k_clt, _ => Mc.Pt.cmp_is(Mc.Img.name.lt(), Pg.Program.name.true(), Pg.Program.name.false()), K.bool.and_r(ok_ucmp, ok_clt, hl)),
                                        Pr.has_body.ok(ds, refs, k_ult, _ => Mc.Pt.rel(k_ucmp, k_clt), hr))))),
                                  h17 => p.peel(ok_une, t16, k_une, Mc.P.u32_is_ne(), ds, k, p, h17,
                                    hok => ek => (
                                      +hl = p.bool_if_l(ok_ucmp && ok_ceq && ok_bnot, _ => Mc.Img.has_body(ds, refs, k_une, _ => Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.app(Mc.Pt.r(k_ceq), Mc.Pt.app_2(Mc.Pt.r(k_ucmp), Mc.Pt.v(1n), Mc.Pt.v(0n))))))), hok)
                                      +hr = p.bool_if_r(ok_ucmp && ok_ceq && ok_bnot, _ => Mc.Img.has_body(ds, refs, k_une, _ => Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.app(Mc.Pt.r(k_ceq), Mc.Pt.app_2(Mc.Pt.r(k_ucmp), Mc.Pt.v(1n), Mc.Pt.v(0n))))))), hok)
                                      +hl2 = K.bool.and_l(ok_ucmp && ok_ceq, ok_bnot, hl)
                                      (ek, (p.mk_ucmp(ds, refs, K.bool.and_l(ok_ucmp, ok_ceq, hl2)),
                                        (Pr.has_body.ok(ds, refs, k_ceq, _ => Mc.Pt.cmp_is(Mc.Img.name.eq(), Pg.Program.name.true(), Pg.Program.name.false()), K.bool.and_r(ok_ucmp, ok_ceq, hl2)),
                                          (Pr.has_body.ok(ds, refs, k_bnot, _ => Mc.Pt.m_bool(Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.c0(Pg.Program.name.false())), K.bool.and_r(ok_ucmp && ok_ceq, ok_bnot, hl)),
                                            Pr.has_body.ok(ds, refs, k_une, _ => Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.app(Mc.Pt.r(k_ceq), Mc.Pt.app_2(Mc.Pt.r(k_ucmp), Mc.Pt.v(1n), Mc.Pt.v(0n)))))), hr)))))),
                                    h16 => p.peel(ok_ueq, t15, k_ueq, Mc.P.u32_is_eq(), ds, k, p, h16,
                                      hok => ek => (
                                        +hl = p.bool_if_l(ok_ucmp && ok_ceq, _ => Mc.Img.has_body(ds, refs, k_ueq, _ => Mc.Pt.rel(k_ucmp, k_ceq)), hok)
                                        +hr = p.bool_if_r(ok_ucmp && ok_ceq, _ => Mc.Img.has_body(ds, refs, k_ueq, _ => Mc.Pt.rel(k_ucmp, k_ceq)), hok)
                                        (ek, (p.mk_ucmp(ds, refs, K.bool.and_l(ok_ucmp, ok_ceq, hl)),
                                          (Pr.has_body.ok(ds, refs, k_ceq, _ => Mc.Pt.cmp_is(Mc.Img.name.eq(), Pg.Program.name.true(), Pg.Program.name.false()), K.bool.and_r(ok_ucmp, ok_ceq, hl)),
                                            Pr.has_body.ok(ds, refs, k_ueq, _ => Mc.Pt.rel(k_ucmp, k_ceq), hr))))),
                                      h15 => p.peel(ok_ucmp, t14, k_ucmp, Mc.P.u32_cmp(), ds, k, p, h15,
                                        hok => ek => (ek, p.mk_ucmp(ds, refs, hok)),
                                        h14 => p.peel(ok_ushrn, t13, k_ushrn, Mc.P.u32_shrn(), ds, k, p, h14,
                                          hok => ek => (
                                            +hus = p.bool_if_l(ok_ushr, _ => Mc.Img.has_body(ds, refs, k_ushrn, _ => Mc.Pt.u32_shn(k_ushr, k_ushrn)), hok)
                                            +hr = p.bool_if_r(ok_ushr, _ => Mc.Img.has_body(ds, refs, k_ushrn, _ => Mc.Pt.u32_shn(k_ushr, k_ushrn)), hok)
                                            +hws = p.bool_if_l(ok_wshr, _ => Mc.Img.has_body(ds, refs, k_ushr, _ => Mc.Pt.u32_un(k_wshr)), hus)
                                            +hus2 = p.bool_if_r(ok_wshr, _ => Mc.Img.has_body(ds, refs, k_ushr, _ => Mc.Pt.u32_un(k_wshr)), hus)
                                            +hwp = p.bool_if_l(ok_wshrp, _ => Mc.Img.has_body(ds, refs, k_wshr, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.app_2(Mc.Pt.r(k_wshrp), Mc.Pt.v(2n), Mc.Pt.v(0n))))), hws)
                                            +hws2 = p.bool_if_r(ok_wshrp, _ => Mc.Img.has_body(ds, refs, k_wshr, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.app_2(Mc.Pt.r(k_wshrp), Mc.Pt.v(2n), Mc.Pt.v(0n))))), hws)
                                            (ek, (({==}, (Pr.has_body.ok(ds, refs, k_wshrp, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.v(0n))), Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.v(1n), Mc.Pt.app_2(Mc.Pt.r(k_wshrp), Mc.Pt.v(2n), Mc.Pt.v(0n))))), hwp),
                                              (Pr.has_body.ok(ds, refs, k_wshr, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.app_2(Mc.Pt.r(k_wshrp), Mc.Pt.v(2n), Mc.Pt.v(0n)))), hws2),
                                                Pr.has_body.ok(ds, refs, k_ushr, _ => Mc.Pt.u32_un(k_wshr), hus2)))),
                                              Pr.has_body.ok(ds, refs, k_ushrn, _ => Mc.Pt.u32_shn(k_ushr, k_ushrn), hr)))),
                                          h13 => p.peel(ok_ushln, t12, k_ushln, Mc.P.u32_shln(), ds, k, p, h13,
                                            hok => ek => (
                                              +hus = p.bool_if_l(ok_ushl, _ => Mc.Img.has_body(ds, refs, k_ushln, _ => Mc.Pt.u32_shn(k_ushl, k_ushln)), hok)
                                              +hr = p.bool_if_r(ok_ushl, _ => Mc.Img.has_body(ds, refs, k_ushln, _ => Mc.Pt.u32_shn(k_ushl, k_ushln)), hok)
                                              +hws = p.bool_if_l(ok_wshl, _ => Mc.Img.has_body(ds, refs, k_ushl, _ => Mc.Pt.u32_un(k_wshl)), hus)
                                              +hus2 = p.bool_if_r(ok_wshl, _ => Mc.Img.has_body(ds, refs, k_ushl, _ => Mc.Pt.u32_un(k_wshl)), hus)
                                              +hwp = p.bool_if_l(ok_wshlp, _ => Mc.Img.has_body(ds, refs, k_wshl, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_3(Mc.Pt.r(k_wshlp), Mc.Pt.v(2n), Mc.Pt.v(1n), Mc.Pt.v(0n)))))), hws)
                                              +hws2 = p.bool_if_r(ok_wshlp, _ => Mc.Img.has_body(ds, refs, k_wshl, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_3(Mc.Pt.r(k_wshlp), Mc.Pt.v(2n), Mc.Pt.v(1n), Mc.Pt.v(0n)))))), hws)
                                              (ek, (({==}, (Pr.has_body.ok(ds, refs, k_wshlp, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil()))), Mc.Pt.lam(Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.v(2n), Mc.Pt.app_3(Mc.Pt.r(k_wshlp), Mc.Pt.v(3n), Mc.Pt.v(1n), Mc.Pt.v(0n)))))), hwp),
                                                (Pr.has_body.ok(ds, refs, k_wshl, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_3(Mc.Pt.r(k_wshlp), Mc.Pt.v(2n), Mc.Pt.v(1n), Mc.Pt.v(0n))))), hws2),
                                                  Pr.has_body.ok(ds, refs, k_ushl, _ => Mc.Pt.u32_un(k_wshl), hus2)))),
                                                Pr.has_body.ok(ds, refs, k_ushln, _ => Mc.Pt.u32_shn(k_ushl, k_ushln), hr)))),
                                            h12 => p.peel(ok_umax, t11, k_umax, Mc.P.u32_max(), ds, k, p, h12,
                                              hok => ek => (
                                                +hl = p.bool_if_l(ok_ult && ok_bpick, _ => Mc.Img.has_body(ds, refs, k_umax, _ => Mc.Pt.m_u32_2(Mc.Pt.m_u32_2(Mc.Pt.app_3(Mc.Pt.app0(Mc.Pt.r(k_bpick), Mc.Pt.r(Mc.Img.name.u32())), Mc.Pt.app_2(Mc.Pt.r(k_ult), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n))), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)))))), hok)
                                                +hr = p.bool_if_r(ok_ult && ok_bpick, _ => Mc.Img.has_body(ds, refs, k_umax, _ => Mc.Pt.m_u32_2(Mc.Pt.m_u32_2(Mc.Pt.app_3(Mc.Pt.app0(Mc.Pt.r(k_bpick), Mc.Pt.r(Mc.Img.name.u32())), Mc.Pt.app_2(Mc.Pt.r(k_ult), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n))), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)))))), hok)
                                                +hult = K.bool.and_l(ok_ult, ok_bpick, hl)
                                                +hbp = K.bool.and_r(ok_ult, ok_bpick, hl)
                                                +hultl = p.bool_if_l(ok_ucmp && ok_clt, _ => Mc.Img.has_body(ds, refs, k_ult, _ => Mc.Pt.rel(k_ucmp, k_clt)), hult)
                                                +hultr = p.bool_if_r(ok_ucmp && ok_clt, _ => Mc.Img.has_body(ds, refs, k_ult, _ => Mc.Pt.rel(k_ucmp, k_clt)), hult)
                                                (ek, (p.mk_ucmp(ds, refs, K.bool.and_l(ok_ucmp, ok_clt, hultl)),
                                                  (Pr.has_body.ok(ds, refs, k_clt, _ => Mc.Pt.cmp_is(Mc.Img.name.lt(), Pg.Program.name.true(), Pg.Program.name.false()), K.bool.and_r(ok_ucmp, ok_clt, hultl)),
                                                    (Pr.has_body.ok(ds, refs, k_ult, _ => Mc.Pt.rel(k_ucmp, k_clt), hultr),
                                                      (Pr.has_body.ok(ds, refs, k_bpick, _ => Mc.Pt.lam0(Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.v(0n))), Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.v(1n))))), hbp),
                                                        Pr.has_body.ok(ds, refs, k_umax, _ => Mc.Pt.m_u32_2(Mc.Pt.m_u32_2(Mc.Pt.app_3(Mc.Pt.app0(Mc.Pt.r(k_bpick), Mc.Pt.r(Mc.Img.name.u32())), Mc.Pt.app_2(Mc.Pt.r(k_ult), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n))), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n))))), hr))))))),
                                              h11 => p.peel(ok_uor, t10, k_uor, Mc.P.u32_or(), ds, k, p, h11,
                                                hok => ek => (
                                                  +hw = p.bool_if_l(ok_wor, _ => Mc.Img.has_body(ds, refs, k_uor, _ => Mc.Pt.u32_bin(k_wor)), hok)
                                                  +hr = p.bool_if_r(ok_wor, _ => Mc.Img.has_body(ds, refs, k_uor, _ => Mc.Pt.u32_bin(k_wor)), hok)
                                                  (ek, (Pr.has_body.ok(ds, refs, k_bor, _ => Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.true()))), p.bool_if_l(ok_bor, _ => Mc.Img.has_body(ds, refs, k_wor, _ => Mc.Pt.word_bin(k_wor, k_bor)), hw)),
                                                    (Pr.has_body.ok(ds, refs, k_wor, _ => Mc.Pt.word_bin(k_wor, k_bor), p.bool_if_r(ok_bor, _ => Mc.Img.has_body(ds, refs, k_wor, _ => Mc.Pt.word_bin(k_wor, k_bor)), hw)),
                                                      Pr.has_body.ok(ds, refs, k_uor, _ => Mc.Pt.u32_bin(k_wor), hr))))),
                                                h10 => p.peel(ok_uand, t9, k_uand, Mc.P.u32_and(), ds, k, p, h10,
                                                  hok => ek => (
                                                    +hw = p.bool_if_l(ok_wand, _ => Mc.Img.has_body(ds, refs, k_uand, _ => Mc.Pt.u32_bin(k_wand)), hok)
                                                    +hr = p.bool_if_r(ok_wand, _ => Mc.Img.has_body(ds, refs, k_uand, _ => Mc.Pt.u32_bin(k_wand)), hok)
                                                    (ek, (Pr.has_body.ok(ds, refs, k_band, _ => Mc.Pt.m_bool(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Mc.Pt.lam(Mc.Pt.v(0n))), p.bool_if_l(ok_band, _ => Mc.Img.has_body(ds, refs, k_wand, _ => Mc.Pt.word_bin(k_wand, k_band)), hw)),
                                                      (Pr.has_body.ok(ds, refs, k_wand, _ => Mc.Pt.word_bin(k_wand, k_band), p.bool_if_r(ok_band, _ => Mc.Img.has_body(ds, refs, k_wand, _ => Mc.Pt.word_bin(k_wand, k_band)), hw)),
                                                        Pr.has_body.ok(ds, refs, k_uand, _ => Mc.Pt.u32_bin(k_wand), hr))))),
                                                  h9 => p.peel(ok_usub, t8, k_usub, Mc.P.u32_sub(), ds, k, p, h9,
                                                    hok => ek => (
                                                      +hw = p.bool_if_l(ok_wsub, _ => Mc.Img.has_body(ds, refs, k_usub, _ => Mc.Pt.u32_bin(k_wsub)), hok)
                                                      +hr = p.bool_if_r(ok_wsub, _ => Mc.Img.has_body(ds, refs, k_usub, _ => Mc.Pt.u32_bin(k_wsub)), hok)
                                                      (ek, (p.mk_wadc(ds, refs, p.bool_if_l(ok_wadcg, _ => Mc.Img.has_body(ds, refs, k_wsub, _ => Mc.Pt.word_addsub(Pg.Program.name.true(), Pg.Program.name.true(), k_wadcg, k_wadc, k_word)), hw)),
                                                        (Pr.has_body.ok(ds, refs, k_wsub, _ => Mc.Pt.word_addsub(Pg.Program.name.true(), Pg.Program.name.true(), k_wadcg, k_wadc, k_word), p.bool_if_r(ok_wadcg, _ => Mc.Img.has_body(ds, refs, k_wsub, _ => Mc.Pt.word_addsub(Pg.Program.name.true(), Pg.Program.name.true(), k_wadcg, k_wadc, k_word)), hw)),
                                                          Pr.has_body.ok(ds, refs, k_usub, _ => Mc.Pt.u32_bin(k_wsub), hr))))),
                                                    h8 => p.peel(ok_uadd, t7, k_uadd, Mc.P.u32_add(), ds, k, p, h8,
                                                      hok => ek => (
                                                        +hw = p.bool_if_l(ok_wadd, _ => Mc.Img.has_body(ds, refs, k_uadd, _ => Mc.Pt.u32_bin(k_wadd)), hok)
                                                        +hr = p.bool_if_r(ok_wadd, _ => Mc.Img.has_body(ds, refs, k_uadd, _ => Mc.Pt.u32_bin(k_wadd)), hok)
                                                        (ek, (p.mk_wadc(ds, refs, p.bool_if_l(ok_wadcg, _ => Mc.Img.has_body(ds, refs, k_wadd, _ => Mc.Pt.word_addsub(Pg.Program.name.false(), Pg.Program.name.false(), k_wadcg, k_wadc, k_word)), hw)),
                                                          (Pr.has_body.ok(ds, refs, k_wadd, _ => Mc.Pt.word_addsub(Pg.Program.name.false(), Pg.Program.name.false(), k_wadcg, k_wadc, k_word), p.bool_if_r(ok_wadcg, _ => Mc.Img.has_body(ds, refs, k_wadd, _ => Mc.Pt.word_addsub(Pg.Program.name.false(), Pg.Program.name.false(), k_wadcg, k_wadc, k_word)), hw)),
                                                            Pr.has_body.ok(ds, refs, k_uadd, _ => Mc.Pt.u32_bin(k_wadd), hr))))),
                                                      h7 => p.peel(ok_utnat, t6, k_utnat, Mc.P.u32_to_nat(), ds, k, p, h7,
                                                        hok => ek => (
                                                          +hw = p.bool_if_l(ok_wtnat, _ => Mc.Img.has_body(ds, refs, k_utnat, _ => Mc.Pt.m_u32(Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.nat(32n), Mc.Pt.v(0n)))), hok)
                                                          +hr = p.bool_if_r(ok_wtnat, _ => Mc.Img.has_body(ds, refs, k_utnat, _ => Mc.Pt.m_u32(Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.nat(32n), Mc.Pt.v(0n)))), hok)
                                                          (ek, (Pr.has_body.ok(ds, refs, k_ndbl, _ => Mc.Pt.m_nat(Mc.Pt.c0(Mc.Img.name.zero()), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.v(0n))))), p.bool_if_l(ok_ndbl, _ => Mc.Img.has_body(ds, refs, k_wtnat, _ => Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool( Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n)))))}, Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n))))))})}))), hw)),
                                                            (Pr.has_body.ok(ds, refs, k_wtnat, _ => Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool( Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n)))))}, Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n))))))})})), p.bool_if_r(ok_ndbl, _ => Mc.Img.has_body(ds, refs, k_wtnat, _ => Mc.Pt.m_nat2(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool( Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n)))))}, Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(k_ndbl), Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.v(1n), Mc.Pt.v(0n))))))})}))), hw)),
                                                              Pr.has_body.ok(ds, refs, k_utnat, _ => Mc.Pt.m_u32(Mc.Pt.app_2(Mc.Pt.r(k_wtnat), Mc.Pt.nat(32n), Mc.Pt.v(0n))), hr))))),
                                                        h6 => p.peel(ok_ufnat, t5, k_ufnat, Mc.P.u32_from_nat(), ds, k, p, h6,
                                                          hok => ek => (
                                                            +hl = p.bool_if_l(ok_uinc && ok_ulit0, _ => Mc.Img.has_body(ds, refs, k_ufnat, _ => Mc.Pt.m_nat(Mc.Pt.r(k_ulit0), Mc.Pt.app(Mc.Pt.r(k_uinc), Mc.Pt.app(Mc.Pt.r(k_ufnat), Mc.Pt.v(0n))))), hok)
                                                            +hr = p.bool_if_r(ok_uinc && ok_ulit0, _ => Mc.Img.has_body(ds, refs, k_ufnat, _ => Mc.Pt.m_nat(Mc.Pt.r(k_ulit0), Mc.Pt.app(Mc.Pt.r(k_uinc), Mc.Pt.app(Mc.Pt.r(k_ufnat), Mc.Pt.v(0n))))), hok)
                                                            +hui = K.bool.and_l(ok_uinc, ok_ulit0, hl)
                                                            +hl0 = K.bool.and_r(ok_uinc, ok_ulit0, hl)
                                                            (ek, (Pr.has_body.ok(ds, refs, k_winc, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool( Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.v(0n))))}, Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_2(Mc.Pt.r(k_winc), Mc.Pt.v(1n), Mc.Pt.v(0n)))))})})), p.bool_if_l(ok_winc, _ => Mc.Img.has_body(ds, refs, k_uinc, _ => Mc.Pt.u32_un(k_winc)), hui)),
                                                              (Pr.has_body.ok(ds, refs, k_uinc, _ => Mc.Pt.u32_un(k_winc), p.bool_if_r(ok_winc, _ => Mc.Img.has_body(ds, refs, k_uinc, _ => Mc.Pt.u32_un(k_winc)), hui)),
                                                                (Pr.has_body.ok(ds, refs, k_ulit0, _ => Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.wzero(32n)), hl0),
                                                                  Pr.has_body.ok(ds, refs, k_ufnat, _ => Mc.Pt.m_nat(Mc.Pt.r(k_ulit0), Mc.Pt.app(Mc.Pt.r(k_uinc), Mc.Pt.app(Mc.Pt.r(k_ufnat), Mc.Pt.v(0n)))), hr)))))),
                                                          h5 => p.peel(ok_uzero, t4, k_uzero, Mc.P.u32_is_zero(), ds, k, p, h5,
                                                            hok => ek => (
                                                              +hl = p.bool_if_l(ok_ueq && ok_ulit0, _ => Mc.Img.has_body(ds, refs, k_uzero, _ => Mc.Pt.lam(Mc.Pt.app_2(Mc.Pt.r(k_ueq), Mc.Pt.v(0n), Mc.Pt.r(k_ulit0)))), hok)
                                                              +hr = p.bool_if_r(ok_ueq && ok_ulit0, _ => Mc.Img.has_body(ds, refs, k_uzero, _ => Mc.Pt.lam(Mc.Pt.app_2(Mc.Pt.r(k_ueq), Mc.Pt.v(0n), Mc.Pt.r(k_ulit0)))), hok)
                                                              +hueq = K.bool.and_l(ok_ueq, ok_ulit0, hl)
                                                              +hl0 = K.bool.and_r(ok_ueq, ok_ulit0, hl)
                                                              +hueql = p.bool_if_l(ok_ucmp && ok_ceq, _ => Mc.Img.has_body(ds, refs, k_ueq, _ => Mc.Pt.rel(k_ucmp, k_ceq)), hueq)
                                                              +hueqr = p.bool_if_r(ok_ucmp && ok_ceq, _ => Mc.Img.has_body(ds, refs, k_ueq, _ => Mc.Pt.rel(k_ucmp, k_ceq)), hueq)
                                                              (ek, (p.mk_ucmp(ds, refs, K.bool.and_l(ok_ucmp, ok_ceq, hueql)),
                                                                (Pr.has_body.ok(ds, refs, k_ceq, _ => Mc.Pt.cmp_is(Mc.Img.name.eq(), Pg.Program.name.true(), Pg.Program.name.false()), K.bool.and_r(ok_ucmp, ok_ceq, hueql)),
                                                                  (Pr.has_body.ok(ds, refs, k_ueq, _ => Mc.Pt.rel(k_ucmp, k_ceq), hueqr),
                                                                    (Pr.has_body.ok(ds, refs, k_ulit0, _ => Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.wzero(32n)), hl0),
                                                                      Pr.has_body.ok(ds, refs, k_uzero, _ => Mc.Pt.lam(Mc.Pt.app_2(Mc.Pt.r(k_ueq), Mc.Pt.v(0n), Mc.Pt.r(k_ulit0))), hr))))))),
                                                            h4 => p.peel(ok_unot, t3, k_unot, Mc.P.u32_not(), ds, k, p, h4,
                                                              hok => ek => (
                                                                +hw = p.bool_if_l(ok_wnot, _ => Mc.Img.has_body(ds, refs, k_unot, _ => Mc.Pt.u32_un(k_wnot)), hok)
                                                                +hr = p.bool_if_r(ok_wnot, _ => Mc.Img.has_body(ds, refs, k_unot, _ => Mc.Pt.u32_un(k_wnot)), hok)
                                                                (ek, (Pr.has_body.ok(ds, refs, k_bnot, _ => Mc.Pt.m_bool(Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.c0(Pg.Program.name.false())), p.bool_if_l(ok_bnot, _ => Mc.Img.has_body(ds, refs, k_wnot, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.v(1n)), Mc.Pt.app_2(Mc.Pt.r(k_wnot), Mc.Pt.v(2n), Mc.Pt.v(0n)))))), hw)),
                                                                  (Pr.has_body.ok(ds, refs, k_wnot, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.v(1n)), Mc.Pt.app_2(Mc.Pt.r(k_wnot), Mc.Pt.v(2n), Mc.Pt.v(0n))))), p.bool_if_r(ok_bnot, _ => Mc.Img.has_body(ds, refs, k_wnot, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.app(Mc.Pt.r(k_bnot), Mc.Pt.v(1n)), Mc.Pt.app_2(Mc.Pt.r(k_wnot), Mc.Pt.v(2n), Mc.Pt.v(0n)))))), hw)),
                                                                    Pr.has_body.ok(ds, refs, k_unot, _ => Mc.Pt.u32_un(k_wnot), hr))))),
                                                              h3 => p.peel(ok_ushr, t2, k_ushr, Mc.P.u32_shr(), ds, k, p, h3,
                                                                hok => ek => (
                                                                  +hw = p.bool_if_l(ok_wshr, _ => Mc.Img.has_body(ds, refs, k_ushr, _ => Mc.Pt.u32_un(k_wshr)), hok)
                                                                  +hr = p.bool_if_r(ok_wshr, _ => Mc.Img.has_body(ds, refs, k_ushr, _ => Mc.Pt.u32_un(k_wshr)), hok)
                                                                  (ek, (Pr.has_body.ok(ds, refs, k_wshrp, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.v(0n))), Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.v(1n), Mc.Pt.app_2(Mc.Pt.r(k_wshrp), Mc.Pt.v(2n), Mc.Pt.v(0n))))), p.bool_if_l(ok_wshrp, _ => Mc.Img.has_body(ds, refs, k_wshr, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.app_2(Mc.Pt.r(k_wshrp), Mc.Pt.v(2n), Mc.Pt.v(0n))))), hw)),
                                                                    (Pr.has_body.ok(ds, refs, k_wshr, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.app_2(Mc.Pt.r(k_wshrp), Mc.Pt.v(2n), Mc.Pt.v(0n)))), p.bool_if_r(ok_wshrp, _ => Mc.Img.has_body(ds, refs, k_wshr, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.app_2(Mc.Pt.r(k_wshrp), Mc.Pt.v(2n), Mc.Pt.v(0n))))), hw)),
                                                                      Pr.has_body.ok(ds, refs, k_ushr, _ => Mc.Pt.u32_un(k_wshr), hr))))),
                                                                h2 => p.peel(ok_ushl, t1, k_ushl, Mc.P.u32_shl(), ds, k, p, h2,
                                                                  hok => ek => (
                                                                    +hw = p.bool_if_l(ok_wshl, _ => Mc.Img.has_body(ds, refs, k_ushl, _ => Mc.Pt.u32_un(k_wshl)), hok)
                                                                    +hr = p.bool_if_r(ok_wshl, _ => Mc.Img.has_body(ds, refs, k_ushl, _ => Mc.Pt.u32_un(k_wshl)), hok)
                                                                    (ek, (Pr.has_body.ok(ds, refs, k_wshlp, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil()))), Mc.Pt.lam(Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.v(2n), Mc.Pt.app_3(Mc.Pt.r(k_wshlp), Mc.Pt.v(3n), Mc.Pt.v(1n), Mc.Pt.v(0n)))))), p.bool_if_l(ok_wshlp, _ => Mc.Img.has_body(ds, refs, k_wshl, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_3(Mc.Pt.r(k_wshlp), Mc.Pt.v(2n), Mc.Pt.v(1n), Mc.Pt.v(0n)))))), hw)),
                                                                      (Pr.has_body.ok(ds, refs, k_wshl, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_3(Mc.Pt.r(k_wshlp), Mc.Pt.v(2n), Mc.Pt.v(1n), Mc.Pt.v(0n))))), p.bool_if_r(ok_wshlp, _ => Mc.Img.has_body(ds, refs, k_wshl, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m_wcon(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_3(Mc.Pt.r(k_wshlp), Mc.Pt.v(2n), Mc.Pt.v(1n), Mc.Pt.v(0n)))))), hw)),
                                                                        Pr.has_body.ok(ds, refs, k_ushl, _ => Mc.Pt.u32_un(k_wshl), hr))))),
                                                                  h1 => p.peel(ok_uinc, Mc.Img.Trie.none{}, k_uinc, Mc.P.u32_inc(), ds, k, p, h1,
                                                                    hok => ek => (ek, (Pr.has_body.ok(ds, refs, k_winc, _ => Mc.Pt.m_nat(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil())), Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool( Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.v(0n))))}, Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c2(Pg.Program.name.wcon(), Mc.Pt.c0(Pg.Program.name.false()), Mc.Pt.app_2(Mc.Pt.r(k_winc), Mc.Pt.v(1n), Mc.Pt.v(0n)))))})})), p.bool_if_l(ok_winc, _ => Mc.Img.has_body(ds, refs, k_uinc, _ => Mc.Pt.u32_un(k_winc)), hok)),
                                                                      Pr.has_body.ok(ds, refs, k_uinc, _ => Mc.Pt.u32_un(k_winc), p.bool_if_r(ok_winc, _ => Mc.Img.has_body(ds, refs, k_uinc, _ => Mc.Pt.u32_un(k_winc)), hok)))),
                                                                    h0 => K.bool.tf(Pr.PrimOk(ds, k, p), Equal.trans(Bool, True{}, U32.is_zero(p), False{},
                                                                      Equal.cong(U32, Bool, z => U32.is_zero(z), 0, p, h0), hz)))))))))))))))))))))))))))))))))),
    ok => ok)


# =============================================================================
# Section 3: Eval proof kit (DefBody, Steps, IsVal, IsData, Congruence, Walk)
# =============================================================================

# DefBody: copyable Data equality extracted from linear HasDef
# ------------------------------------------------------------

def e.def_body(m: Maybe<Bk.Def>) -> Maybe<&2, Bk.Term>:
  match m:
    case None{}:
      None{}
    case Some{Bk.Def{_, _, v, _}}:
      Some{v}

def e.DefBody(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term) -> Data:
  {e.def_body(El.Book.get(ds, k)) == Some{b} : Maybe<&2, Bk.Term>}

def e.maybe_T(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def e.none_ne_some(-A: Data, -x: A, -G: Type, +h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%h : e.maybe_T(A, _); Unit{}))

def e.from_some(-A: Data, d: A, m: Maybe<&2, A>) -> A:
  match m:
    case None{}:
      d
    case Some{x}:
      x

def e.some_inj(-A: Data, +x: A, +y: A, +h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => e.from_some(A, x, m), Some{x}, Some{y}, h)

def e.maybe1_T(-A: Type, m: Maybe<A>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def e.none_ne_some1(-A: Type, -x: A, -G: Type, +h: {None{} == Some{x} : Maybe<A>}) -> G:
  Empty.absurd(G, (%h : e.maybe1_T(A, _); Unit{}))

def e.from_some1(-A: Data, +d: A, m: Maybe<A>) -> A:
  match m:
    case None{}:
      d
    case Some{x}:
      x

def e.some_inj1(-A: Data, +x: A, +y: A, +h: {Some{x} == Some{y} : Maybe<A>}) -> {x == y : A}:
  Equal.cong(Maybe<A>, A, m => e.from_some1(A, x, m), Some{x}, Some{y}, h)

def e.has_def_elim(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -b: Bk.Term, -G: Type,
  d: Pr.HasDef(ds, k, b), f: @+hb: e.DefBody(ds, k, b) -> G) -> G:
  (n, r1) = d
  p.sig_elim(Bk.Term, T => &o:Bool -> {El.Book.get(ds, k) == Some{Bk.Def{n, T, b, o}} : Maybe<Bk.Def>}, G, r1, T => r2 =>
    p.sig_elim(Bool, o => {El.Book.get(ds, k) == Some{Bk.Def{n, T, b, o}} : Maybe<Bk.Def>}, G, r2, o => he =>
      p.eq_bang(Maybe<&2, Bk.Term>, e.def_body(El.Book.get(ds, k)), Some{b}, G,
        Equal.cong(Maybe<Bk.Def>, Maybe<&2, Bk.Term>, m => e.def_body(m),
          El.Book.get(ds, k), Some{Bk.Def{n, T, b, o}}, he))(hb => f(hb))))

def e.callWalk_def_of(m: Maybe<Bk.Def>, +b: Bk.Term, +xs: List<&2, El.Arg>,
  +hb: {e.def_body(m) == Some{b} : Maybe<&2, Bk.Term>}) ->
  {El.Eval.callWalk.def(m, xs) == El.Eval.walk(b, Nil{}, xs) : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      e.none_ne_some(Bk.Term, b, {El.Eval.callWalk.def(None{}, xs) == El.Eval.walk(b, Nil{}, xs) : Maybe<Maybe<Bk.Term>>}, hb)
    case Some{Bk.Def{_, _, +v, _}}:
      +ev = e.some_inj(Bk.Term, v, b, hb)
      %ev : {El.Eval.walk(v, Nil{}, xs) == El.Eval.walk(_, Nil{}, xs) : Maybe<Maybe<Bk.Term>>}
      {==}

def e.callWalk_head(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +xs: List<&2, El.Arg>,
  +hb: e.DefBody(ds, k, b)) ->
  {El.Eval.callWalk.head(ds, Bk.Term.Ref{k}, xs) == El.Eval.walk(b, Nil{}, xs) : Maybe<Maybe<Bk.Term>>}:
  e.callWalk_def_of(El.Book.get(ds, k), b, xs, hb)

# Steps / Steps0 combinators
# --------------------------


def e.run_none(m: Nat, +ds: List<&2, Bk.Def>) -> {El.Eval.run(m, ds, None{}) == None{} : Maybe<Bk.Term>}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def e.run_add(n: Nat, +m: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>) ->
  {El.Eval.run(Nat.add(n, m), ds, r) == El.Eval.run(m, ds, El.Eval.run(n, ds, r)) : Maybe<Bk.Term>}:
  match n r:
    case 0n _:
      {==}
    case 1n+p None{}:
      Equal.sym(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), None{}, e.run_none(m, ds))
    case 1n+p Some{t}:
      e.run_add(p, m, ds, El.Eval.step(ds, t))

def e.steps0.refl(+ds: List<&2, Bk.Def>, +t: Bk.Term) -> Pr.Steps0(ds, t, t):
  (0n, {==})

def e.steps.of_step(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  +h: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}) -> Pr.Steps(ds, t, u):
  (0n, h)

def e.steps.of_steps(+ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term,
  h: Pr.Steps(ds, t, v)) -> Pr.Steps0(ds, t, v):
  (k, e) = h
  (1n+k, e)

def e.steps0.step(+ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  +h: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}) -> Pr.Steps0(ds, t, u):
  (1n, h)

def e.nat_bang(-P: Nat -> Type, n: Nat, f: @+k: Nat -> P(k)) -> P(n):
  match n:
    case 0n:
      f(0n)
    case 1n+p:
      e.nat_bang(q => P(1n+q), p, q => f(1n+q))

def e.steps0_elim(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -G: Type,
  h: Pr.Steps0(ds, a, b), f: @+k: Nat -> @+e: {El.Eval.steps(k, ds, a) == Some{b} : Maybe<Bk.Term>} -> G) -> G:
  (k, e) = h
  e.nat_bang(q => {El.Eval.steps(q, ds, a) == Some{b} : Maybe<Bk.Term>} -> G, k, q => eq =>
    p.eq_bang(Maybe<Bk.Term>, El.Eval.steps(q, ds, a), Some{b}, G, eq)(eq2 => f(q, eq2)))(e)

def e.steps_elim(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -G: Type,
  h: Pr.Steps(ds, a, b), f: @+k: Nat -> @+e: {El.Eval.steps(1n+k, ds, a) == Some{b} : Maybe<Bk.Term>} -> G) -> G:
  (k, e) = h
  e.nat_bang(q => {El.Eval.steps(1n+q, ds, a) == Some{b} : Maybe<Bk.Term>} -> G, k, q => eq =>
    p.eq_bang(Maybe<Bk.Term>, El.Eval.steps(1n+q, ds, a), Some{b}, G, eq)(eq2 => f(q, eq2)))(e)

def e.steps0.trans(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term,
  h1: Pr.Steps0(ds, a, b), h2: Pr.Steps0(ds, b, c)) -> Pr.Steps0(ds, a, c):
  e.steps0_elim(ds, a, b, Pr.Steps0(ds, a, c), h1, n => e1 =>
    e.steps0_elim(ds, b, c, Pr.Steps0(ds, a, c), h2, m => e2 =>
      (Nat.add(n, m), Equal.trans(Maybe<Bk.Term>, El.Eval.run(Nat.add(n, m), ds, Some{a}),
        El.Eval.run(m, ds, El.Eval.run(n, ds, Some{a})), Some{c},
        e.run_add(n, m, ds, Some{a}),
        Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, El.Eval.run(n, ds, Some{a})),
          El.Eval.run(m, ds, Some{b}), Some{c},
          Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), El.Eval.run(n, ds, Some{a}), Some{b}, e1),
          e2)))))

def e.steps.trans0(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term,
  h1: Pr.Steps(ds, a, b), h2: Pr.Steps0(ds, b, c)) -> Pr.Steps(ds, a, c):
  e.steps_elim(ds, a, b, Pr.Steps(ds, a, c), h1, k => e1 =>
    e.steps0_elim(ds, b, c, Pr.Steps(ds, a, c), h2, m => e2 =>
      (Nat.add(k, m), Equal.trans(Maybe<Bk.Term>, El.Eval.run(Nat.add(1n+k, m), ds, Some{a}),
        El.Eval.run(m, ds, El.Eval.run(1n+k, ds, Some{a})), Some{c},
        e.run_add(1n+k, m, ds, Some{a}),
        Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, El.Eval.run(1n+k, ds, Some{a})),
          El.Eval.run(m, ds, Some{b}), Some{c},
          Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), El.Eval.run(1n+k, ds, Some{a}), Some{b}, e1),
          e2)))))


def e.steps.step_then(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term,
  +h1: {El.Eval.step(ds, a) == Some{b} : Maybe<Bk.Term>}, h2: Pr.Steps0(ds, b, c)) -> Pr.Steps(ds, a, c):
  e.steps0_elim(ds, b, c, Pr.Steps(ds, a, c), h2, m => e2 =>
    (m, Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, El.Eval.step(ds, a)),
      El.Eval.run(m, ds, Some{b}), Some{c},
      Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), El.Eval.step(ds, a), Some{b}, h1),
      e2)))

def e.steps0.step_then(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term,
  +h1: {El.Eval.step(ds, a) == Some{b} : Maybe<Bk.Term>}, h2: Pr.Steps0(ds, b, c)) -> Pr.Steps0(ds, a, c):
  e.steps.of_steps(ds, a, c, e.steps.step_then(ds, a, b, c, h1, h2))

# IsVal & Term.is_data lemmas
# ---------------------------

def e.val_elim(-ds: List<&2, Bk.Def>, -t: Bk.Term, -G: Type, h: Pr.IsVal(ds, t),
  f: @+hs: {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>} -> @+hv: {El.Eval.vals(ds, t, False{}) == True{} : Bool} -> G) -> G:
  (hs, hv) = h
  p.eq_bang(Maybe<Bk.Term>, El.Eval.step(ds, t), None{}, G, hs)(hs2 =>
    p.eq_bang(Bool, El.Eval.vals(ds, t, False{}), True{}, G, hv)(hv2 => f(hs2, hv2)))


def e.val.lab(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Pr.IsVal(ds, Bk.Term.Lab{k}):
  ({==}, {==})

def e.val.tup(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term,
  ha: Pr.IsVal(ds, a), hb: Pr.IsVal(ds, b)) -> Pr.IsVal(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}):
  e.val_elim(ds, a, Pr.IsVal(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}), ha, sa => va =>
    e.val_elim(ds, b, Pr.IsVal(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}), hb, sb => vb =>
      (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, sa) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>};
       %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, va) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, _, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>};
       %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, sb) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, True{}, _) == None{} : Maybe<Bk.Term>};
       {==},
       %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, va) :
        {Bool.and(_, El.Eval.vals(ds, b, False{})) == True{} : Bool};
       vb)))

def e.val.c0(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Pr.IsVal(ds, Mc.Pt.c0(k)):
  ({==}, {==})

def e.val.c1(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +a: Bk.Term, ha: Pr.IsVal(ds, a)) ->
  Pr.IsVal(ds, Mc.Pt.c1(k, a)):
  e.val.tup(ds, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Mc.Pt.u()},
    e.val.lab(ds, k), e.val.tup(ds, a, Mc.Pt.u(), ha, e.val.lab(ds, Pg.Program.name.unit())))

def e.val.c2(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, -a: Bk.Term, -b: Bk.Term,
  ha: Pr.IsVal(ds, a), hb: Pr.IsVal(ds, b)) -> Pr.IsVal(ds, Mc.Pt.c2(k, a, b)):
  e.val.tup(ds, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Mc.Pt.u()}},
    e.val.lab(ds, k), e.val.tup(ds, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Mc.Pt.u()}, ha,
      e.val.tup(ds, b, Mc.Pt.u(), hb, e.val.lab(ds, Pg.Program.name.unit()))))

def e.val.bool(+ds: List<&2, Bk.Def>, b: Bool) -> Pr.IsVal(ds, Pr.T.bool(b)):
  match b:
    case False{}:
      ({==}, {==})
    case True{}:
      ({==}, {==})

def e.val.cmp(+ds: List<&2, Bk.Def>, c: Cmp) -> Pr.IsVal(ds, Pr.T.cmp(c)):
  match c:
    case LT{}:
      ({==}, {==})
    case EQ{}:
      ({==}, {==})
    case GT{}:
      ({==}, {==})

def e.val.nat(+ds: List<&2, Bk.Def>, +n: Nat) -> Pr.IsVal(ds, Pr.T.nat(n)):
  match n:
    case 0n:
      ({==}, {==})
    case 1n+p:
      e.val.c1(ds, Mc.Img.name.succ(), Pr.T.nat(p), e.val.nat(ds, p))

def e.val.word(+ds: List<&2, Bk.Def>, +n: Nat, +w: Word(n)) -> Pr.IsVal(ds, Pr.T.word(n, w)):
  match n:
    case 0n:
      match w:
        case WNil{}:
          ({==}, {==})
    case 1n+p:
      match w:
        case WCon{+b, +rest}:
          e.val.c2(ds, Pg.Program.name.wcon(), Pr.T.bool(b), Pr.T.word(p, rest),
            e.val.bool(ds, b), e.val.word(ds, p, rest))

def e.val.u32(+ds: List<&2, Bk.Def>, +u: U32) -> Pr.IsVal(ds, Pr.T.u32(u)):
  match u:
    case U32{+w}:
      e.val.c1(ds, Mc.Img.name.u32(), Pr.T.word(32n, w), e.val.word(ds, 32n, w))

def e.val.byte(+ds: List<&2, Bk.Def>, +b: Word(8n)) -> Pr.IsVal(ds, Pr.T.byte(b)):
  e.val.word(ds, 8n, b)

def e.val.name(+ds: List<&2, Bk.Def>, +bs: List<&2, Word(8n)>) -> Pr.IsVal(ds, Pr.T.name(bs)):
  match bs:
    case Nil{}:
      ({==}, {==})
    case Con{+b, +rest}:
      e.val.c2(ds, Pg.Program.name.con(), Pr.T.byte(b), Pr.T.name(rest),
        e.val.byte(ds, b), e.val.name(ds, rest))

def e.data.bool(+b: Bool) -> {El.Term.is_data(Pr.T.bool(b)) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def e.data.nat(+n: Nat) -> {El.Term.is_data(Pr.T.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Bool, El.Term.is_data(Pr.T.nat(p)), True{}, e.data.nat(p)) :
        {Bool.and(_, True{}) == True{} : Bool}
      {==}

def e.data.word(+n: Nat, +w: Word(n)) -> {El.Term.is_data(Pr.T.word(n, w)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{+b, +rest}:
          %Equal.sym(Bool, El.Term.is_data(Pr.T.bool(b)), True{}, e.data.bool(b)) :
            {Bool.and(_, Bool.and(El.Term.is_data(Pr.T.word(p, rest)), True{})) == True{} : Bool}
          %Equal.sym(Bool, El.Term.is_data(Pr.T.word(p, rest)), True{}, e.data.word(p, rest)) :
            {Bool.and(_, True{}) == True{} : Bool}
          {==}

def e.data.u32(+u: U32) -> {El.Term.is_data(Pr.T.u32(u)) == True{} : Bool}:
  match u:
    case U32{+w}:
      %Equal.sym(Bool, El.Term.is_data(Pr.T.word(32n, w)), True{}, e.data.word(32n, w)) :
        {Bool.and(_, True{}) == True{} : Bool}
      {==}

# Step & Steps0 congruence lemmas
# -------------------------------


def e.maybe_term_elim(-G: Type, m: Maybe<Bk.Term>,
  on_n: @+e: {m == None{} : Maybe<Bk.Term>} -> G,
  on_s: @+x: Bk.Term -> @+e: {m == Some{x} : Maybe<Bk.Term>} -> G) -> G:
  match m:
    case None{}:
      on_n({==})
    case Some{+x}:
      on_s(x, {==})

def e.step.app_f(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term,
  +h: {El.Eval.step(ds, f) == Some{f2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{Bk.Term.App{q, f2, x}} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), Some{f2}, h) :
    {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{Bk.Term.App{q, f2, x}} : Maybe<Bk.Term>}
  {==}

def e.steps0.app_f.go(+k: Nat, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term,
  +h: {El.Eval.steps(k, ds, f) == Some{f2} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(k, ds, Bk.Term.App{q, f, x}) == Some{Bk.Term.App{q, f2, x}} : Maybe<Bk.Term>}:
  match k:
    case 0n:
      +ef = e.some_inj1(Bk.Term, f, f2, h)
      %ef : {Some{Bk.Term.App{q, f, x}} == Some{Bk.Term.App{q, _, x}} : Maybe<Bk.Term>}
      {==}
    case 1n+m:
      e.maybe_term_elim({El.Eval.run(m, ds, El.Eval.step(ds, Bk.Term.App{q, f, x})) == Some{Bk.Term.App{q, f2, x}} : Maybe<Bk.Term>},
        El.Eval.step(ds, f),
        en => (
          +h1 = Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(m, ds, None{}), Some{f2},
            Equal.sym(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), None{}, e.run_none(m, ds)),
            Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), El.Eval.run(m, ds, El.Eval.step(ds, f)), Some{f2},
              Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), None{}, El.Eval.step(ds, f),
                Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, en)), h))
          e.none_ne_some1(Bk.Term, f2, {El.Eval.run(m, ds, El.Eval.step(ds, Bk.Term.App{q, f, x})) == Some{Bk.Term.App{q, f2, x}} : Maybe<Bk.Term>}, h1)),
        f1 => es => (
          +h1 = Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, Some{f1}), El.Eval.run(m, ds, El.Eval.step(ds, f)), Some{f2},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), Some{f1}, El.Eval.step(ds, f),
              Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), Some{f1}, es)), h)
          Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, El.Eval.step(ds, Bk.Term.App{q, f, x})),
            El.Eval.run(m, ds, Some{Bk.Term.App{q, f1, x}}), Some{Bk.Term.App{q, f2, x}},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r),
              El.Eval.step(ds, Bk.Term.App{q, f, x}), Some{Bk.Term.App{q, f1, x}}, e.step.app_f(ds, q, f, f1, x, es)),
            e.steps0.app_f.go(m, ds, q, f1, f2, x, h1))))

def e.steps0.app_f(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term,
  h: Pr.Steps0(ds, f, f2)) -> Pr.Steps0(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x}):
  e.steps0_elim(ds, f, f2, Pr.Steps0(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x}), h, k => e =>
    (k, e.steps0.app_f.go(k, ds, q, f, f2, x, e)))

def e.step.app_x(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +x2: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool}, hf: Pr.IsVal(ds, f),
  +hx: {El.Eval.step(ds, x) == Some{x2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}:
  e.val_elim(ds, f, {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}, hf, sf => vf => (
    %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, sf) :
      {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}
    %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, vf) :
      {El.Eval.step.app(q, f, x, None{}, _, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}
    %Equal.sym(Bool, El.Quan.live(q), True{}, hl) :
      {El.Eval.step.app(q, f, x, None{}, True{}, _, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}
    %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), Some{x2}, hx) :
      {El.Eval.step.app(q, f, x, None{}, True{}, True{}, _, El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}
    {==}))

def e.steps0.app_x.go(+k: Nat, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +x2: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool}, +sf: {El.Eval.step(ds, f) == None{} : Maybe<Bk.Term>},
  +vf: {El.Eval.vals(ds, f, False{}) == True{} : Bool},
  +h: {El.Eval.steps(k, ds, x) == Some{x2} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(k, ds, Bk.Term.App{q, f, x}) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}:
  match k:
    case 0n:
      +ex = e.some_inj1(Bk.Term, x, x2, h)
      %ex : {Some{Bk.Term.App{q, f, x}} == Some{Bk.Term.App{q, f, _}} : Maybe<Bk.Term>}
      {==}
    case 1n+m:
      e.maybe_term_elim({El.Eval.run(m, ds, El.Eval.step(ds, Bk.Term.App{q, f, x})) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>},
        El.Eval.step(ds, x),
        en => (
          +h1 = Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(m, ds, None{}), Some{x2},
            Equal.sym(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), None{}, e.run_none(m, ds)),
            Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), El.Eval.run(m, ds, El.Eval.step(ds, x)), Some{x2},
              Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), None{}, El.Eval.step(ds, x),
                Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, en)), h))
          e.none_ne_some1(Bk.Term, x2, {El.Eval.run(m, ds, El.Eval.step(ds, Bk.Term.App{q, f, x})) == Some{Bk.Term.App{q, f, x2}} : Maybe<Bk.Term>}, h1)),
        x1 => es => (
          +h1 = Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, Some{x1}), El.Eval.run(m, ds, El.Eval.step(ds, x)), Some{x2},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), Some{x1}, El.Eval.step(ds, x),
              Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), Some{x1}, es)), h)
          Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, El.Eval.step(ds, Bk.Term.App{q, f, x})),
            El.Eval.run(m, ds, Some{Bk.Term.App{q, f, x1}}), Some{Bk.Term.App{q, f, x2}},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r),
              El.Eval.step(ds, Bk.Term.App{q, f, x}), Some{Bk.Term.App{q, f, x1}}, e.step.app_x(ds, q, f, x, x1, hl, (sf, vf), es)),
            e.steps0.app_x.go(m, ds, q, f, x1, x2, hl, sf, vf, h1))))

def e.steps0.app_x(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +x2: Bk.Term,
  +hl: {El.Quan.live(q) == True{} : Bool}, hf: Pr.IsVal(ds, f),
  hx: Pr.Steps0(ds, x, x2)) -> Pr.Steps0(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f, x2}):
  e.val_elim(ds, f, Pr.Steps0(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f, x2}), hf, sf => vf =>
    e.steps0_elim(ds, x, x2, Pr.Steps0(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f, x2}), hx, k => ex =>
      (k, e.steps0.app_x.go(k, ds, q, f, x, x2, hl, sf, vf, ex))))

def e.step.tup_a(+ds: List<&2, Bk.Def>, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term,
  +ha: {El.Eval.step(ds, a) == Some{a2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a2, b}} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), Some{a2}, ha) :
    {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a2, b}} : Maybe<Bk.Term>}
  {==}

def e.steps0.tup_a.go(+k: Nat, +ds: List<&2, Bk.Def>, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term,
  +h: {El.Eval.steps(k, ds, a) == Some{a2} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(k, ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a2, b}} : Maybe<Bk.Term>}:
  match k:
    case 0n:
      +ea = e.some_inj1(Bk.Term, a, a2, h)
      %ea : {Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b}} == Some{Bk.Term.Tup{Bk.Quan.Q1{}, _, b}} : Maybe<Bk.Term>}
      {==}
    case 1n+m:
      e.maybe_term_elim({El.Eval.run(m, ds, El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b})) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a2, b}} : Maybe<Bk.Term>},
        El.Eval.step(ds, a),
        en => (
          +h1 = Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(m, ds, None{}), Some{a2},
            Equal.sym(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), None{}, e.run_none(m, ds)),
            Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), El.Eval.run(m, ds, El.Eval.step(ds, a)), Some{a2},
              Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), None{}, El.Eval.step(ds, a),
                Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, en)), h))
          e.none_ne_some1(Bk.Term, a2, {El.Eval.run(m, ds, El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b})) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a2, b}} : Maybe<Bk.Term>}, h1)),
        a1 => es => (
          +h1 = Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, Some{a1}), El.Eval.run(m, ds, El.Eval.step(ds, a)), Some{a2},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), Some{a1}, El.Eval.step(ds, a),
              Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), Some{a1}, es)), h)
          Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b})),
            El.Eval.run(m, ds, Some{Bk.Term.Tup{Bk.Quan.Q1{}, a1, b}}), Some{Bk.Term.Tup{Bk.Quan.Q1{}, a2, b}},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r),
              El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}), Some{Bk.Term.Tup{Bk.Quan.Q1{}, a1, b}}, e.step.tup_a(ds, a, a1, b, es)),
            e.steps0.tup_a.go(m, ds, a1, a2, b, h1))))

def e.steps0.tup_a(+ds: List<&2, Bk.Def>, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term,
  ha: Pr.Steps0(ds, a, a2)) -> Pr.Steps0(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Bk.Term.Tup{Bk.Quan.Q1{}, a2, b}):
  e.steps0_elim(ds, a, a2, Pr.Steps0(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Bk.Term.Tup{Bk.Quan.Q1{}, a2, b}), ha, k => ea =>
    (k, e.steps0.tup_a.go(k, ds, a, a2, b, ea)))

def e.step.tup_b(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +b2: Bk.Term,
  ha: Pr.IsVal(ds, a), +hb: {El.Eval.step(ds, b) == Some{b2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}} : Maybe<Bk.Term>}:
  e.val_elim(ds, a, {El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}} : Maybe<Bk.Term>}, ha, sa => va => (
    %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, sa) :
      {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}} : Maybe<Bk.Term>}
    %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, va) :
      {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, _, El.Eval.step(ds, b)) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}} : Maybe<Bk.Term>}
    %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), Some{b2}, hb) :
      {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, True{}, _) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}} : Maybe<Bk.Term>}
    {==}))

def e.steps0.tup_b.go(+k: Nat, +ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +b2: Bk.Term,
  +sa: {El.Eval.step(ds, a) == None{} : Maybe<Bk.Term>}, +va: {El.Eval.vals(ds, a, False{}) == True{} : Bool},
  +h: {El.Eval.steps(k, ds, b) == Some{b2} : Maybe<Bk.Term>}) ->
  {El.Eval.steps(k, ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}} : Maybe<Bk.Term>}:
  match k:
    case 0n:
      +eb = e.some_inj1(Bk.Term, b, b2, h)
      %eb : {Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b}} == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, _}} : Maybe<Bk.Term>}
      {==}
    case 1n+m:
      e.maybe_term_elim({El.Eval.run(m, ds, El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b})) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}} : Maybe<Bk.Term>},
        El.Eval.step(ds, b),
        en => (
          +h1 = Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.run(m, ds, None{}), Some{b2},
            Equal.sym(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), None{}, e.run_none(m, ds)),
            Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), El.Eval.run(m, ds, El.Eval.step(ds, b)), Some{b2},
              Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), None{}, El.Eval.step(ds, b),
                Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, en)), h))
          e.none_ne_some1(Bk.Term, b2, {El.Eval.run(m, ds, El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b})) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}} : Maybe<Bk.Term>}, h1)),
        b1 => es => (
          +h1 = Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, Some{b1}), El.Eval.run(m, ds, El.Eval.step(ds, b)), Some{b2},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), Some{b1}, El.Eval.step(ds, b),
              Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), Some{b1}, es)), h)
          Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b})),
            El.Eval.run(m, ds, Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b1}}), Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}},
            Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r),
              El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}), Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, b1}}, e.step.tup_b(ds, a, b, b1, (sa, va), es)),
            e.steps0.tup_b.go(m, ds, a, b1, b2, sa, va, h1))))

def e.steps0.tup_b(+ds: List<&2, Bk.Def>, +a: Bk.Term, +b: Bk.Term, +b2: Bk.Term,
  ha: Pr.IsVal(ds, a), hb: Pr.Steps0(ds, b, b2)) -> Pr.Steps0(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}):
  e.val_elim(ds, a, Pr.Steps0(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}), ha, sa => va =>
    e.steps0_elim(ds, b, b2, Pr.Steps0(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Bk.Term.Tup{Bk.Quan.Q1{}, a, b2}), hb, k => eb =>
      (k, e.steps0.tup_b.go(k, ds, a, b, b2, sa, va, eb))))

def e.steps0.c1(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +a: Bk.Term, +a2: Bk.Term,
  ha: Pr.Steps0(ds, a, a2)) -> Pr.Steps0(ds, Mc.Pt.c1(k, a), Mc.Pt.c1(k, a2)):
  e.steps0.tup_b(ds, Bk.Term.Lab{k}, Bk.Term.Tup{Bk.Quan.Q1{}, a, Mc.Pt.u()}, Bk.Term.Tup{Bk.Quan.Q1{}, a2, Mc.Pt.u()},
    e.val.lab(ds, k), e.steps0.tup_a(ds, a, a2, Mc.Pt.u(), ha))

def e.steps0.c2(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term,
  ha: Pr.Steps0(ds, a, a2), hva2: Pr.IsVal(ds, a2), hb: Pr.Steps0(ds, b, b2)) ->
  Pr.Steps0(ds, Mc.Pt.c2(k, a, b), Mc.Pt.c2(k, a2, b2)):
  e.steps0.trans(ds, Mc.Pt.c2(k, a, b), Mc.Pt.c2(k, a2, b), Mc.Pt.c2(k, a2, b2),
    e.steps0.tup_b(ds, Bk.Term.Lab{k},
      Bk.Term.Tup{Bk.Quan.Q1{}, a, Bk.Term.Tup{Bk.Quan.Q1{}, b, Mc.Pt.u()}},
      Bk.Term.Tup{Bk.Quan.Q1{}, a2, Bk.Term.Tup{Bk.Quan.Q1{}, b, Mc.Pt.u()}},
      e.val.lab(ds, k), e.steps0.tup_a(ds, a, a2, Bk.Term.Tup{Bk.Quan.Q1{}, b, Mc.Pt.u()}, ha)),
    e.steps0.tup_b(ds, Bk.Term.Lab{k},
      Bk.Term.Tup{Bk.Quan.Q1{}, a2, Bk.Term.Tup{Bk.Quan.Q1{}, b, Mc.Pt.u()}},
      Bk.Term.Tup{Bk.Quan.Q1{}, a2, Bk.Term.Tup{Bk.Quan.Q1{}, b2, Mc.Pt.u()}},
      e.val.lab(ds, k), e.steps0.tup_b(ds, a2,
        Bk.Term.Tup{Bk.Quan.Q1{}, b, Mc.Pt.u()}, Bk.Term.Tup{Bk.Quan.Q1{}, b2, Mc.Pt.u()},
        hva2, e.steps0.tup_a(ds, b, b2, Mc.Pt.u(), hb))))

# General call-step & partial-wait machinery (supports Q0, Q1, Q2, any arity)
# ---------------------------------------------------------------------------

def e.ArgOk(+ds: List<&2, Bk.Def>, q: Bk.Quan, +x: Bk.Term) -> Type:
  match q:
    case Bk.Quan.Q0{}:
      Unit
    case Bk.Quan.Q1{}:
      Pr.IsVal(ds, x)
    case Bk.Quan.Q2{}:
      Pr.IsVal(ds, x)

def e.arg_ok.live(+ds: List<&2, Bk.Def>, q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, hx: Pr.IsVal(ds, x)) -> e.ArgOk(ds, q, x):
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff(Unit, hq)
    case Bk.Quan.Q1{}:
      hx
    case Bk.Quan.Q2{}:
      hx

def e.step.app_redex(+ds: List<&2, Bk.Def>, q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  hf: Pr.IsVal(ds, f), hx: e.ArgOk(ds, q, x)) ->
  {El.Eval.step(ds, Bk.Term.App{q, f, x}) == El.Eval.redex(ds, q, f, x) : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      e.val_elim(ds, f, {El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}) == El.Eval.redex(ds, Bk.Quan.Q0{}, f, x) : Maybe<Bk.Term>}, hf, sf => vf => (
        %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, sf) :
          {El.Eval.step.app(Bk.Quan.Q0{}, f, x, _, El.Eval.vals(ds, f, False{}), False{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, Bk.Quan.Q0{}, f, x)) == El.Eval.redex(ds, Bk.Quan.Q0{}, f, x) : Maybe<Bk.Term>}
        %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, vf) :
          {El.Eval.step.app(Bk.Quan.Q0{}, f, x, None{}, _, False{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, Bk.Quan.Q0{}, f, x)) == El.Eval.redex(ds, Bk.Quan.Q0{}, f, x) : Maybe<Bk.Term>}
        {==}))
    case Bk.Quan.Q1{}:
      e.val_elim(ds, f, {El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}) == El.Eval.redex(ds, Bk.Quan.Q1{}, f, x) : Maybe<Bk.Term>}, hf, sf => vf =>
        e.val_elim(ds, x, {El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}) == El.Eval.redex(ds, Bk.Quan.Q1{}, f, x) : Maybe<Bk.Term>}, hx, sx => vx => (
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, sf) :
            {El.Eval.step.app(Bk.Quan.Q1{}, f, x, _, El.Eval.vals(ds, f, False{}), True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, Bk.Quan.Q1{}, f, x)) == El.Eval.redex(ds, Bk.Quan.Q1{}, f, x) : Maybe<Bk.Term>}
          %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, vf) :
            {El.Eval.step.app(Bk.Quan.Q1{}, f, x, None{}, _, True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, Bk.Quan.Q1{}, f, x)) == El.Eval.redex(ds, Bk.Quan.Q1{}, f, x) : Maybe<Bk.Term>}
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, sx) :
            {El.Eval.step.app(Bk.Quan.Q1{}, f, x, None{}, True{}, True{}, _, El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, Bk.Quan.Q1{}, f, x)) == El.Eval.redex(ds, Bk.Quan.Q1{}, f, x) : Maybe<Bk.Term>}
          %Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, vx) :
            {El.Eval.step.app(Bk.Quan.Q1{}, f, x, None{}, True{}, True{}, None{}, _, El.Eval.redex(ds, Bk.Quan.Q1{}, f, x)) == El.Eval.redex(ds, Bk.Quan.Q1{}, f, x) : Maybe<Bk.Term>}
          {==})))
    case Bk.Quan.Q2{}:
      e.val_elim(ds, f, {El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}) == El.Eval.redex(ds, Bk.Quan.Q2{}, f, x) : Maybe<Bk.Term>}, hf, sf => vf =>
        e.val_elim(ds, x, {El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}) == El.Eval.redex(ds, Bk.Quan.Q2{}, f, x) : Maybe<Bk.Term>}, hx, sx => vx => (
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, sf) :
            {El.Eval.step.app(Bk.Quan.Q2{}, f, x, _, El.Eval.vals(ds, f, False{}), True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, Bk.Quan.Q2{}, f, x)) == El.Eval.redex(ds, Bk.Quan.Q2{}, f, x) : Maybe<Bk.Term>}
          %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, vf) :
            {El.Eval.step.app(Bk.Quan.Q2{}, f, x, None{}, _, True{}, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, Bk.Quan.Q2{}, f, x)) == El.Eval.redex(ds, Bk.Quan.Q2{}, f, x) : Maybe<Bk.Term>}
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, sx) :
            {El.Eval.step.app(Bk.Quan.Q2{}, f, x, None{}, True{}, True{}, _, El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, Bk.Quan.Q2{}, f, x)) == El.Eval.redex(ds, Bk.Quan.Q2{}, f, x) : Maybe<Bk.Term>}
          %Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, vx) :
            {El.Eval.step.app(Bk.Quan.Q2{}, f, x, None{}, True{}, True{}, None{}, _, El.Eval.redex(ds, Bk.Quan.Q2{}, f, x)) == El.Eval.redex(ds, Bk.Quan.Q2{}, f, x) : Maybe<Bk.Term>}
          {==})))

def e.vals_true.arg(+ds: List<&2, Bk.Def>, q: Bk.Quan, +x: Bk.Term, hx: e.ArgOk(ds, q, x)) ->
  {Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{})) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      e.val_elim(ds, x, {El.Eval.vals(ds, x, False{}) == True{} : Bool}, hx, _ => vx => vx)
    case Bk.Quan.Q2{}:
      e.val_elim(ds, x, {El.Eval.vals(ds, x, False{}) == True{} : Bool}, hx, _ => vx => vx)

def e.vals_true.app(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  +hvf: {El.Eval.vals(ds, f, True{}) == True{} : Bool}, hx: e.ArgOk(ds, q, x)) ->
  {El.Eval.vals(ds, Bk.Term.App{q, f, x}, True{}) == True{} : Bool}:
  %Equal.sym(Bool, El.Eval.vals(ds, f, True{}), True{}, hvf) :
    {Bool.and(_, Bool.or(Bool.not(El.Quan.live(q)), El.Eval.vals(ds, x, False{}))) == True{} : Bool}
  e.vals_true.arg(ds, q, x, hx)

def e.call_if_none(ok: Bool) -> {El.Eval.call.if(ok, Some{None{}}) == None{} : Maybe<Bk.Term>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

def e.val.ref_waits(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term,
  +hb: e.DefBody(ds, k, b), +hw: {El.Eval.walk(b, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  Pr.IsVal(ds, Bk.Term.Ref{k}):
  +hcw = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}),
    El.Eval.walk(b, Nil{}, Nil{}), Some{None{}}, e.callWalk_head(ds, k, b, Nil{}, hb), hw)
  (%Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}), Some{None{}}, hcw) :
    {El.Eval.call.if(True{}, _) == None{} : Maybe<Bk.Term>}; {==},
   %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}), Some{None{}}, hcw) :
    {El.Eval.waits(_) == True{} : Bool}; {==})

def e.call0.step(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +r: Bk.Term,
  +hb: e.DefBody(ds, k, b), +hw: {El.Eval.walk(b, Nil{}, Nil{}) == Some{Some{r}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.step(ds, Bk.Term.Ref{k}) == Some{r} : Maybe<Bk.Term>}:
  +hcw = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}),
    El.Eval.walk(b, Nil{}, Nil{}), Some{Some{r}}, e.callWalk_head(ds, k, b, Nil{}, hb), hw)
  %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.Ref{k}), Some{Some{r}}, hcw) :
    {El.Eval.call.if(True{}, _) == Some{r} : Maybe<Bk.Term>}
  {==}

def e.call.step_of(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +r: Bk.Term,
  hf: Pr.IsVal(ds, f), +hvfa: {El.Eval.vals(ds, f, True{}) == True{} : Bool},
  hx: e.ArgOk(ds, q, x),
  +hr: {El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>},
  +hcw: {El.Eval.callWalk(ds, Bk.Term.App{q, f, x}) == Some{Some{r}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{r} : Maybe<Bk.Term>}:
  match q:
    case Bk.Quan.Q0{}:
      +hs = e.step.app_redex(ds, Bk.Quan.Q0{}, f, x, hf, Unit{})
      +hvt = e.vals_true.app(ds, Bk.Quan.Q0{}, f, x, hvfa, Unit{})
      Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}),
        El.Eval.call(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}), Some{r},
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}),
          El.Eval.redex(ds, Bk.Quan.Q0{}, f, x), El.Eval.call(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}), hs, hr),
        (%Equal.sym(Bool, El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}, True{}), True{}, hvt) :
          {El.Eval.call.if(_, El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x})) == Some{r} : Maybe<Bk.Term>};
         %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}), Some{Some{r}}, hcw) :
          {El.Eval.call.if(True{}, _) == Some{r} : Maybe<Bk.Term>}; {==}))
    case Bk.Quan.Q1{}:
      e.val_elim(ds, x, {El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}) == Some{r} : Maybe<Bk.Term>}, hx, sx => vx => (
        +hs = e.step.app_redex(ds, Bk.Quan.Q1{}, f, x, hf, (sx, vx))
        +hvt = e.vals_true.app(ds, Bk.Quan.Q1{}, f, x, hvfa, (sx, vx))
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}),
          El.Eval.call(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}), Some{r},
          Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}),
            El.Eval.redex(ds, Bk.Quan.Q1{}, f, x), El.Eval.call(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}), hs, hr),
          (%Equal.sym(Bool, El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}, True{}), True{}, hvt) :
            {El.Eval.call.if(_, El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x})) == Some{r} : Maybe<Bk.Term>};
           %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}), Some{Some{r}}, hcw) :
            {El.Eval.call.if(True{}, _) == Some{r} : Maybe<Bk.Term>}; {==}))))
    case Bk.Quan.Q2{}:
      e.val_elim(ds, x, {El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}) == Some{r} : Maybe<Bk.Term>}, hx, sx => vx => (
        +hs = e.step.app_redex(ds, Bk.Quan.Q2{}, f, x, hf, (sx, vx))
        +hvt = e.vals_true.app(ds, Bk.Quan.Q2{}, f, x, hvfa, (sx, vx))
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}),
          El.Eval.call(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}), Some{r},
          Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}),
            El.Eval.redex(ds, Bk.Quan.Q2{}, f, x), El.Eval.call(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}), hs, hr),
          (%Equal.sym(Bool, El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}, True{}), True{}, hvt) :
            {El.Eval.call.if(_, El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x})) == Some{r} : Maybe<Bk.Term>};
           %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}), Some{Some{r}}, hcw) :
            {El.Eval.call.if(True{}, _) == Some{r} : Maybe<Bk.Term>}; {==}))))

def e.call.val_of(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  hf: Pr.IsVal(ds, f), +hvfa: {El.Eval.vals(ds, f, True{}) == True{} : Bool},
  hx: e.ArgOk(ds, q, x),
  +hr: {El.Eval.redex(ds, q, f, x) == El.Eval.call(ds, Bk.Term.App{q, f, x}) : Maybe<Bk.Term>},
  +hcw: {El.Eval.callWalk(ds, Bk.Term.App{q, f, x}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  Pr.IsVal(ds, Bk.Term.App{q, f, x}) & {El.Eval.vals(ds, Bk.Term.App{q, f, x}, True{}) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      +hs = e.step.app_redex(ds, Bk.Quan.Q0{}, f, x, hf, Unit{})
      +hvt = e.vals_true.app(ds, Bk.Quan.Q0{}, f, x, hvfa, Unit{})
      +hs2 = Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}),
        El.Eval.call(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}), None{},
        Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}),
          El.Eval.redex(ds, Bk.Quan.Q0{}, f, x), El.Eval.call(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}), hs, hr),
        Equal.trans(Maybe<Bk.Term>, El.Eval.call.if(El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}, True{}), El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x})),
          El.Eval.call.if(El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}, True{}), Some{None{}}), None{},
          Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Bk.Term>, r => El.Eval.call.if(El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}, True{}), r),
            El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}), Some{None{}}, hcw),
          e.call_if_none(El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}, True{}))))
      ((hs2, (%Equal.sym(Bool, El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}, True{}), True{}, hvt) :
                {Bool.and(_, El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}))) == True{} : Bool};
              %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q0{}, f, x}), Some{None{}}, hcw) :
                {El.Eval.waits(_) == True{} : Bool}; {==})), hvt)
    case Bk.Quan.Q1{}:
      e.val_elim(ds, x, Pr.IsVal(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}) & {El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}, True{}) == True{} : Bool}, hx, sx => vx => (
        +hs = e.step.app_redex(ds, Bk.Quan.Q1{}, f, x, hf, (sx, vx))
        +hvt = e.vals_true.app(ds, Bk.Quan.Q1{}, f, x, hvfa, (sx, vx))
        +hs2 = Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}),
          El.Eval.call(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}), None{},
          Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}),
            El.Eval.redex(ds, Bk.Quan.Q1{}, f, x), El.Eval.call(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}), hs, hr),
          Equal.trans(Maybe<Bk.Term>, El.Eval.call.if(El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}, True{}), El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x})),
            El.Eval.call.if(El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}, True{}), Some{None{}}), None{},
            Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Bk.Term>, r => El.Eval.call.if(El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}, True{}), r),
              El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}), Some{None{}}, hcw),
            e.call_if_none(El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}, True{}))))
        ((hs2, (%Equal.sym(Bool, El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}, True{}), True{}, hvt) :
                  {Bool.and(_, El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}))) == True{} : Bool};
                %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q1{}, f, x}), Some{None{}}, hcw) :
                  {El.Eval.waits(_) == True{} : Bool}; {==})), hvt)))
    case Bk.Quan.Q2{}:
      e.val_elim(ds, x, Pr.IsVal(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}) & {El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}, True{}) == True{} : Bool}, hx, sx => vx => (
        +hs = e.step.app_redex(ds, Bk.Quan.Q2{}, f, x, hf, (sx, vx))
        +hvt = e.vals_true.app(ds, Bk.Quan.Q2{}, f, x, hvfa, (sx, vx))
        +hs2 = Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}),
          El.Eval.call(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}), None{},
          Equal.trans(Maybe<Bk.Term>, El.Eval.step(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}),
            El.Eval.redex(ds, Bk.Quan.Q2{}, f, x), El.Eval.call(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}), hs, hr),
          Equal.trans(Maybe<Bk.Term>, El.Eval.call.if(El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}, True{}), El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x})),
            El.Eval.call.if(El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}, True{}), Some{None{}}), None{},
            Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Bk.Term>, r => El.Eval.call.if(El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}, True{}), r),
              El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}), Some{None{}}, hcw),
            e.call_if_none(El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}, True{}))))
        ((hs2, (%Equal.sym(Bool, El.Eval.vals(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}, True{}), True{}, hvt) :
                  {Bool.and(_, El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}))) == True{} : Bool};
                %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{Bk.Quan.Q2{}, f, x}), Some{None{}}, hcw) :
                  {El.Eval.waits(_) == True{} : Bool}; {==})), hvt)))

# Arity 1, 2, 3, 4, 6 wrappers
def e.call1.val(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +q: Bk.Quan, +a: Bk.Term,
  +hb: e.DefBody(ds, k, b), +hw0: {El.Eval.walk(b, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ha: e.ArgOk(ds, q, a), +hw1: {El.Eval.walk(b, Nil{}, [El.Arg{q, a}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  Pr.IsVal(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}) & {El.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}, True{}) == True{} : Bool}:
  e.call.val_of(ds, q, Bk.Term.Ref{k}, a, e.val.ref_waits(ds, k, b, hb, hw0), {==}, ha, {==},
    Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}),
      El.Eval.walk(b, Nil{}, [El.Arg{q, a}]), Some{None{}},
      e.callWalk_head(ds, k, b, [El.Arg{q, a}], hb), hw1))

def e.call1.step(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +r: Bk.Term,
  +hb: e.DefBody(ds, k, b), +hw0: {El.Eval.walk(b, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ha: e.ArgOk(ds, q, a), +hw1: {El.Eval.walk(b, Nil{}, [El.Arg{q, a}]) == Some{Some{r}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}) == Some{r} : Maybe<Bk.Term>}:
  e.call.step_of(ds, q, Bk.Term.Ref{k}, a, r, e.val.ref_waits(ds, k, b, hb, hw0), {==}, ha, {==},
    Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, a}),
      El.Eval.walk(b, Nil{}, [El.Arg{q, a}]), Some{Some{r}},
      e.callWalk_head(ds, k, b, [El.Arg{q, a}], hb), hw1))

def e.callN.val(+ds: List<&2, Bk.Def>, +q0: Bk.Quan, +f0: Bk.Term, +x0: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  hf: Pr.IsVal(ds, Bk.Term.App{q0, f0, x0}) & {El.Eval.vals(ds, Bk.Term.App{q0, f0, x0}, True{}) == True{} : Bool},
  hx: e.ArgOk(ds, q, x),
  +hcw: {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  Pr.IsVal(ds, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}) & {El.Eval.vals(ds, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}, True{}) == True{} : Bool}:
  (hvf, hvt) = hf
  p.eq_bang(Bool, El.Eval.vals(ds, Bk.Term.App{q0, f0, x0}, True{}), True{},
    Pr.IsVal(ds, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}) & {El.Eval.vals(ds, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}, True{}) == True{} : Bool},
    hvt)(hvt2 => e.call.val_of(ds, q, Bk.Term.App{q0, f0, x0}, x, hvf, hvt2, hx, {==}, hcw))

def e.callN.step(+ds: List<&2, Bk.Def>, +q0: Bk.Quan, +f0: Bk.Term, +x0: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +r: Bk.Term,
  hf: Pr.IsVal(ds, Bk.Term.App{q0, f0, x0}) & {El.Eval.vals(ds, Bk.Term.App{q0, f0, x0}, True{}) == True{} : Bool},
  hx: e.ArgOk(ds, q, x),
  +hcw: {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}) == Some{Some{r}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}) == Some{r} : Maybe<Bk.Term>}:
  (hvf, hvt) = hf
  p.eq_bang(Bool, El.Eval.vals(ds, Bk.Term.App{q0, f0, x0}, True{}), True{},
    {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}) == Some{r} : Maybe<Bk.Term>},
    hvt)(hvt2 => e.call.step_of(ds, q, Bk.Term.App{q0, f0, x0}, x, r, hvf, hvt2, hx, {==}, hcw))

def e.call2.val(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +body: Bk.Term,
  +q1: Bk.Quan, +q2: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hb: e.DefBody(ds, k, body),
  +hw0: {El.Eval.walk(body, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  +hw1: {El.Eval.walk(body, Nil{}, [El.Arg{q1, a}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ha: e.ArgOk(ds, q1, a), hb_ok: e.ArgOk(ds, q2, b),
  +hw2: {El.Eval.walk(body, Nil{}, [El.Arg{q1, a}, El.Arg{q2, b}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  Pr.IsVal(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}) &
    {El.Eval.vals(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, True{}) == True{} : Bool}:
  e.callN.val(ds, q1, Bk.Term.Ref{k}, a, q2, b,
    e.call1.val(ds, k, body, q1, a, hb, hw0, ha, hw1), hb_ok,
    Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}),
      El.Eval.walk(body, Nil{}, [El.Arg{q1, a}, El.Arg{q2, b}]), Some{None{}},
      e.callWalk_head(ds, k, body, [El.Arg{q1, a}, El.Arg{q2, b}], hb), hw2))

def e.call2.step(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +body: Bk.Term,
  +q1: Bk.Quan, +q2: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +r: Bk.Term,
  +hb: e.DefBody(ds, k, body),
  +hw0: {El.Eval.walk(body, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  +hw1: {El.Eval.walk(body, Nil{}, [El.Arg{q1, a}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ha: e.ArgOk(ds, q1, a), hb_ok: e.ArgOk(ds, q2, b),
  +hw2: {El.Eval.walk(body, Nil{}, [El.Arg{q1, a}, El.Arg{q2, b}]) == Some{Some{r}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}) == Some{r} : Maybe<Bk.Term>}:
  e.callN.step(ds, q1, Bk.Term.Ref{k}, a, q2, b, r,
    e.call1.val(ds, k, body, q1, a, hb, hw0, ha, hw1), hb_ok,
    Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}),
      El.Eval.walk(body, Nil{}, [El.Arg{q1, a}, El.Arg{q2, b}]), Some{Some{r}},
      e.callWalk_head(ds, k, body, [El.Arg{q1, a}, El.Arg{q2, b}], hb), hw2))

def e.call3.val(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +body: Bk.Term,
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term,
  +hb: e.DefBody(ds, k, body),
  +hw0: {El.Eval.walk(body, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  +hw1: {El.Eval.walk(body, Nil{}, [El.Arg{q1, a}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  +hw2: {El.Eval.walk(body, Nil{}, [El.Arg{q1, a}, El.Arg{q2, b}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ha: e.ArgOk(ds, q1, a), hb_ok: e.ArgOk(ds, q2, b), hc: e.ArgOk(ds, q3, c),
  +hw3: {El.Eval.walk(body, Nil{}, [El.Arg{q1, a}, El.Arg{q2, b}, El.Arg{q3, c}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  Pr.IsVal(ds, Bk.Term.App{q3, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, c}) &
    {El.Eval.vals(ds, Bk.Term.App{q3, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, c}, True{}) == True{} : Bool}:
  e.callN.val(ds, q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b, q3, c,
    e.call2.val(ds, k, body, q1, q2, a, b, hb, hw0, hw1, ha, hb_ok, hw2), hc,
    Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q3, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, c}),
      El.Eval.walk(body, Nil{}, [El.Arg{q1, a}, El.Arg{q2, b}, El.Arg{q3, c}]), Some{None{}},
      e.callWalk_head(ds, k, body, [El.Arg{q1, a}, El.Arg{q2, b}, El.Arg{q3, c}], hb), hw3))

def e.call3.step(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +body: Bk.Term,
  +q1: Bk.Quan, +q2: Bk.Quan, +q3: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +r: Bk.Term,
  +hb: e.DefBody(ds, k, body),
  +hw0: {El.Eval.walk(body, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  +hw1: {El.Eval.walk(body, Nil{}, [El.Arg{q1, a}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  +hw2: {El.Eval.walk(body, Nil{}, [El.Arg{q1, a}, El.Arg{q2, b}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ha: e.ArgOk(ds, q1, a), hb_ok: e.ArgOk(ds, q2, b), hc: e.ArgOk(ds, q3, c),
  +hw3: {El.Eval.walk(body, Nil{}, [El.Arg{q1, a}, El.Arg{q2, b}, El.Arg{q3, c}]) == Some{Some{r}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.step(ds, Bk.Term.App{q3, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, c}) == Some{r} : Maybe<Bk.Term>}:
  e.callN.step(ds, q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b, q3, c, r,
    e.call2.val(ds, k, body, q1, q2, a, b, hb, hw0, hw1, ha, hb_ok, hw2), hc,
    Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q3, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, c}),
      El.Eval.walk(body, Nil{}, [El.Arg{q1, a}, El.Arg{q2, b}, El.Arg{q3, c}]), Some{Some{r}},
      e.callWalk_head(ds, k, body, [El.Arg{q1, a}, El.Arg{q2, b}, El.Arg{q3, c}], hb), hw3))

# Walk combinators for any live quantity q
# ----------------------------------------

def e.walk.lam(+f: Bk.Term, +e: List<&2, Bk.Term>, q: Bk.Quan, +x: Bk.Term, +rest: List<&2, El.Arg>,
  +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.lam(f), e, Con{El.Arg{q, x}, rest}) == El.Eval.walk(f, Con{x, e}, rest) : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.lam(f), e, Con{El.Arg{Bk.Quan.Q0{}, x}, rest}) == El.Eval.walk(f, Con{x, e}, rest) : Maybe<Maybe<Bk.Term>>}, hq)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def e.walk.lam2(+f: Bk.Term, +e: List<&2, Bk.Term>, q: Bk.Quan, +x: Bk.Term, +rest: List<&2, El.Arg>,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hd: {El.Term.is_data(x) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.lam2(f), e, Con{El.Arg{q, x}, rest}) == El.Eval.walk(f, Con{x, e}, rest) : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.lam2(f), e, Con{El.Arg{Bk.Quan.Q0{}, x}, rest}) == El.Eval.walk(f, Con{x, e}, rest) : Maybe<Maybe<Bk.Term>>}, hq)
    case Bk.Quan.Q1{}:
      %Equal.sym(Bool, El.Term.is_data(x), True{}, hd) :
        {El.Eval.walk.if(_, El.Eval.walk(f, Con{x, e}, rest)) == El.Eval.walk(f, Con{x, e}, rest) : Maybe<Maybe<Bk.Term>>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Bool, El.Term.is_data(x), True{}, hd) :
        {El.Eval.walk.if(_, El.Eval.walk(f, Con{x, e}, rest)) == El.Eval.walk(f, Con{x, e}, rest) : Maybe<Maybe<Bk.Term>>}
      {==}

def e.walk.m_bool(+hf: Bk.Term, +ht: Bk.Term, +e: List<&2, Bk.Term>, q: Bk.Quan, b: Bool, +rest: List<&2, El.Arg>,
  +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.m_bool(hf, ht), e, Con{El.Arg{q, Pr.T.bool(b)}, rest}) ==
    El.Eval.walk(Bool.pick(Bk.Term, b, ht, hf), e, rest) : Maybe<Maybe<Bk.Term>>}:
  match q b:
    case Bk.Quan.Q0{} _:
      K.bool.ff({El.Eval.walk(Mc.Pt.m_bool(hf, ht), e, Con{El.Arg{Bk.Quan.Q0{}, Pr.T.bool(b)}, rest}) == El.Eval.walk(Bool.pick(Bk.Term, b, ht, hf), e, rest) : Maybe<Maybe<Bk.Term>>}, hq)
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}

def e.walk.m_nat.z(+hz: Bk.Term, +hs: Bk.Term, +e: List<&2, Bk.Term>, q: Bk.Quan, +rest: List<&2, El.Arg>,
  +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.m_nat(hz, hs), e, Con{El.Arg{q, Pr.T.nat(0n)}, rest}) == El.Eval.walk(hz, e, rest) : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.m_nat(hz, hs), e, Con{El.Arg{Bk.Quan.Q0{}, Pr.T.nat(0n)}, rest}) == El.Eval.walk(hz, e, rest) : Maybe<Maybe<Bk.Term>>}, hq)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def e.walk.m_nat.s(+hz: Bk.Term, +hs: Bk.Term, +e: List<&2, Bk.Term>, q: Bk.Quan, +n: Nat, +rest: List<&2, El.Arg>,
  +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.m_nat(hz, hs), e, Con{El.Arg{q, Pr.T.nat(1n+n)}, rest}) == El.Eval.walk(hs, Con{Pr.T.nat(n), e}, rest) : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.m_nat(hz, hs), e, Con{El.Arg{Bk.Quan.Q0{}, Pr.T.nat(1n+n)}, rest}) == El.Eval.walk(hs, Con{Pr.T.nat(n), e}, rest) : Maybe<Maybe<Bk.Term>>}, hq)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def e.walk.m_nat2.z(+hz: Bk.Term, +hs: Bk.Term, +e: List<&2, Bk.Term>, q: Bk.Quan, +rest: List<&2, El.Arg>,
  +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.m_nat2(hz, hs), e, Con{El.Arg{q, Pr.T.nat(0n)}, rest}) == El.Eval.walk(hz, e, rest) : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.m_nat2(hz, hs), e, Con{El.Arg{Bk.Quan.Q0{}, Pr.T.nat(0n)}, rest}) == El.Eval.walk(hz, e, rest) : Maybe<Maybe<Bk.Term>>}, hq)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def e.walk.m_nat2.s(+hz: Bk.Term, +hs: Bk.Term, +e: List<&2, Bk.Term>, q: Bk.Quan, +n: Nat, +rest: List<&2, El.Arg>,
  +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.m_nat2(hz, hs), e, Con{El.Arg{q, Pr.T.nat(1n+n)}, rest}) == El.Eval.walk(hs, Con{Pr.T.nat(n), e}, rest) : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.m_nat2(hz, hs), e, Con{El.Arg{Bk.Quan.Q0{}, Pr.T.nat(1n+n)}, rest}) == El.Eval.walk(hs, Con{Pr.T.nat(n), e}, rest) : Maybe<Maybe<Bk.Term>>}, hq)
    case Bk.Quan.Q1{}:
      %Equal.sym(Bool, El.Term.is_data(Pr.T.nat(n)), True{}, e.data.nat(n)) :
        {El.Eval.walk.if(_, El.Eval.walk(hs, Con{Pr.T.nat(n), e}, rest)) == El.Eval.walk(hs, Con{Pr.T.nat(n), e}, rest) : Maybe<Maybe<Bk.Term>>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Bool, El.Term.is_data(Pr.T.nat(n)), True{}, e.data.nat(n)) :
        {El.Eval.walk.if(_, El.Eval.walk(hs, Con{Pr.T.nat(n), e}, rest)) == El.Eval.walk(hs, Con{Pr.T.nat(n), e}, rest) : Maybe<Maybe<Bk.Term>>}
      {==}

def e.walk.m_u32(+h: Bk.Term, +e: List<&2, Bk.Term>, q: Bk.Quan, +w: Word(32n), +rest: List<&2, El.Arg>,
  +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.m_u32(h), e, Con{El.Arg{q, Pr.T.u32(U32{w})}, rest}) ==
    El.Eval.walk(h, Con{Pr.T.word(32n, w), e}, rest) : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.m_u32(h), e, Con{El.Arg{Bk.Quan.Q0{}, Pr.T.u32(U32{w})}, rest}) == El.Eval.walk(h, Con{Pr.T.word(32n, w), e}, rest) : Maybe<Maybe<Bk.Term>>}, hq)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def e.walk.m_u32_2(+h: Bk.Term, +e: List<&2, Bk.Term>, q: Bk.Quan, +w: Word(32n), +rest: List<&2, El.Arg>,
  +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.m_u32_2(h), e, Con{El.Arg{q, Pr.T.u32(U32{w})}, rest}) ==
    El.Eval.walk(h, Con{Pr.T.word(32n, w), e}, rest) : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.m_u32_2(h), e, Con{El.Arg{Bk.Quan.Q0{}, Pr.T.u32(U32{w})}, rest}) == El.Eval.walk(h, Con{Pr.T.word(32n, w), e}, rest) : Maybe<Maybe<Bk.Term>>}, hq)
    case Bk.Quan.Q1{}:
      %Equal.sym(Bool, El.Term.is_data(Pr.T.word(32n, w)), True{}, e.data.word(32n, w)) :
        {El.Eval.walk.if(_, El.Eval.walk(h, Con{Pr.T.word(32n, w), e}, rest)) == El.Eval.walk(h, Con{Pr.T.word(32n, w), e}, rest) : Maybe<Maybe<Bk.Term>>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Bool, El.Term.is_data(Pr.T.word(32n, w)), True{}, e.data.word(32n, w)) :
        {El.Eval.walk.if(_, El.Eval.walk(h, Con{Pr.T.word(32n, w), e}, rest)) == El.Eval.walk(h, Con{Pr.T.word(32n, w), e}, rest) : Maybe<Maybe<Bk.Term>>}
      {==}


def e.walk.m_wcon2(+h: Bk.Term, +e: List<&2, Bk.Term>, q: Bk.Quan, +n: Nat, +b: Bool, +r: Word(n), +rest: List<&2, El.Arg>,
  +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.m_wcon2(h), e, Con{El.Arg{q, Pr.T.word(1n+n, WCon{b, r})}, rest}) ==
    El.Eval.walk(h, Con{Pr.T.word(n, r), Con{Pr.T.bool(b), e}}, rest) : Maybe<Maybe<Bk.Term>>}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.m_wcon2(h), e, Con{El.Arg{Bk.Quan.Q0{}, Pr.T.word(1n+n, WCon{b, r})}, rest}) == El.Eval.walk(h, Con{Pr.T.word(n, r), Con{Pr.T.bool(b), e}}, rest) : Maybe<Maybe<Bk.Term>>}, hq)
    case Bk.Quan.Q1{}:
      %Equal.sym(Bool, El.Term.is_data(Pr.T.bool(b)), True{}, e.data.bool(b)) :
        {El.Eval.walk.if(_, El.Eval.walk.if(El.Term.is_data(Pr.T.word(n, r)), El.Eval.walk(h, Con{Pr.T.word(n, r), Con{Pr.T.bool(b), e}}, rest))) == El.Eval.walk(h, Con{Pr.T.word(n, r), Con{Pr.T.bool(b), e}}, rest) : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bool, El.Term.is_data(Pr.T.word(n, r)), True{}, e.data.word(n, r)) :
        {El.Eval.walk.if(_, El.Eval.walk(h, Con{Pr.T.word(n, r), Con{Pr.T.bool(b), e}}, rest)) == El.Eval.walk(h, Con{Pr.T.word(n, r), Con{Pr.T.bool(b), e}}, rest) : Maybe<Maybe<Bk.Term>>}
      {==}
    case Bk.Quan.Q2{}:
      %Equal.sym(Bool, El.Term.is_data(Pr.T.bool(b)), True{}, e.data.bool(b)) :
        {El.Eval.walk.if(_, El.Eval.walk.if(El.Term.is_data(Pr.T.word(n, r)), El.Eval.walk(h, Con{Pr.T.word(n, r), Con{Pr.T.bool(b), e}}, rest))) == El.Eval.walk(h, Con{Pr.T.word(n, r), Con{Pr.T.bool(b), e}}, rest) : Maybe<Maybe<Bk.Term>>}
      %Equal.sym(Bool, El.Term.is_data(Pr.T.word(n, r)), True{}, e.data.word(n, r)) :
        {El.Eval.walk.if(_, El.Eval.walk(h, Con{Pr.T.word(n, r), Con{Pr.T.bool(b), e}}, rest)) == El.Eval.walk(h, Con{Pr.T.word(n, r), Con{Pr.T.bool(b), e}}, rest) : Maybe<Maybe<Bk.Term>>}
      {==}


# =============================================================================
# Section 4: Eval helpers & Unary primitives (Laws 6..16)
# =============================================================================

# Bool & Cmp helpers
# ------------------

def ev.bool_not(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +b: Bool,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, Pr.K.bnot(), Pr.B.bnot())) ->
  Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.bnot()}, Pr.T.bool(b)}, Pr.T.bool(Bool.not(b))):
  match b:
    case False{}:
      +hw = e.walk.m_bool(Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.c0(Pg.Program.name.false()), Nil{}, q, False{}, Nil{}, hq)
      e.steps.of_step(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.bnot()}, Pr.T.bool(False{})}, Pr.T.bool(True{}),
        e.call1.step(ds, Pr.K.bnot(), Pr.B.bnot(), q, Pr.T.bool(False{}), Pr.T.bool(True{}),
          hb, {==}, e.arg_ok.live(ds, q, Pr.T.bool(False{}), hq, e.val.bool(ds, False{})), hw))
    case True{}:
      +hw = e.walk.m_bool(Mc.Pt.c0(Pg.Program.name.true()), Mc.Pt.c0(Pg.Program.name.false()), Nil{}, q, True{}, Nil{}, hq)
      e.steps.of_step(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.bnot()}, Pr.T.bool(True{})}, Pr.T.bool(False{}),
        e.call1.step(ds, Pr.K.bnot(), Pr.B.bnot(), q, Pr.T.bool(True{}), Pr.T.bool(False{}),
          hb, {==}, e.arg_ok.live(ds, q, Pr.T.bool(True{}), hq, e.val.bool(ds, True{})), hw))

def ev.bool_and(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +q2: Bk.Quan, +a: Bool, +b: Bool,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hb: e.DefBody(ds, Pr.K.band(), Pr.B.band())) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.band()}, Pr.T.bool(a)}, Pr.T.bool(b)}, Pr.T.bool(Bool.and(a, b))):
  match a:
    case False{}:
      +hw1 = e.walk.m_bool(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Mc.Pt.lam(Mc.Pt.v(0n)), Nil{}, q1, False{}, Nil{}, hq1)
      +hw2a = e.walk.m_bool(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Mc.Pt.lam(Mc.Pt.v(0n)), Nil{}, q1, False{}, [El.Arg{q2, Pr.T.bool(b)}], hq1)
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.band(), Nil{}, [El.Arg{q1, Pr.T.bool(False{})}, El.Arg{q2, Pr.T.bool(b)}]),
        El.Eval.walk(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Nil{}, [El.Arg{q2, Pr.T.bool(b)}]),
        Some{Some{Pr.T.bool(False{})}}, hw2a, e.walk.lam(Mc.Pt.c0(Pg.Program.name.false()), Nil{}, q2, Pr.T.bool(b), Nil{}, hq2))
      e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.band()}, Pr.T.bool(False{})}, Pr.T.bool(b)}, Pr.T.bool(False{}),
        e.call2.step(ds, Pr.K.band(), Pr.B.band(), q1, q2, Pr.T.bool(False{}), Pr.T.bool(b), Pr.T.bool(False{}),
          hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.bool(False{}), hq1, e.val.bool(ds, False{})),
          e.arg_ok.live(ds, q2, Pr.T.bool(b), hq2, e.val.bool(ds, b)), hw2))
    case True{}:
      +hw1 = e.walk.m_bool(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Mc.Pt.lam(Mc.Pt.v(0n)), Nil{}, q1, True{}, Nil{}, hq1)
      +hw2a = e.walk.m_bool(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Mc.Pt.lam(Mc.Pt.v(0n)), Nil{}, q1, True{}, [El.Arg{q2, Pr.T.bool(b)}], hq1)
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.band(), Nil{}, [El.Arg{q1, Pr.T.bool(True{})}, El.Arg{q2, Pr.T.bool(b)}]),
        El.Eval.walk(Mc.Pt.lam(Mc.Pt.v(0n)), Nil{}, [El.Arg{q2, Pr.T.bool(b)}]),
        Some{Some{Pr.T.bool(b)}}, hw2a, e.walk.lam(Mc.Pt.v(0n), Nil{}, q2, Pr.T.bool(b), Nil{}, hq2))
      e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.band()}, Pr.T.bool(True{})}, Pr.T.bool(b)}, Pr.T.bool(b),
        e.call2.step(ds, Pr.K.band(), Pr.B.band(), q1, q2, Pr.T.bool(True{}), Pr.T.bool(b), Pr.T.bool(b),
          hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.bool(True{}), hq1, e.val.bool(ds, True{})),
          e.arg_ok.live(ds, q2, Pr.T.bool(b), hq2, e.val.bool(ds, b)), hw2))

def ev.bool_or(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +q2: Bk.Quan, +a: Bool, +b: Bool,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hb: e.DefBody(ds, Pr.K.bor(), Pr.B.bor())) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.bor()}, Pr.T.bool(a)}, Pr.T.bool(b)}, Pr.T.bool(Bool.or(a, b))):
  match a:
    case False{}:
      +hw1 = e.walk.m_bool(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.true())), Nil{}, q1, False{}, Nil{}, hq1)
      +hw2a = e.walk.m_bool(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.true())), Nil{}, q1, False{}, [El.Arg{q2, Pr.T.bool(b)}], hq1)
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.bor(), Nil{}, [El.Arg{q1, Pr.T.bool(False{})}, El.Arg{q2, Pr.T.bool(b)}]),
        El.Eval.walk(Mc.Pt.lam(Mc.Pt.v(0n)), Nil{}, [El.Arg{q2, Pr.T.bool(b)}]),
        Some{Some{Pr.T.bool(b)}}, hw2a, e.walk.lam(Mc.Pt.v(0n), Nil{}, q2, Pr.T.bool(b), Nil{}, hq2))
      e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.bor()}, Pr.T.bool(False{})}, Pr.T.bool(b)}, Pr.T.bool(b),
        e.call2.step(ds, Pr.K.bor(), Pr.B.bor(), q1, q2, Pr.T.bool(False{}), Pr.T.bool(b), Pr.T.bool(b),
          hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.bool(False{}), hq1, e.val.bool(ds, False{})),
          e.arg_ok.live(ds, q2, Pr.T.bool(b), hq2, e.val.bool(ds, b)), hw2))
    case True{}:
      +hw1 = e.walk.m_bool(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.true())), Nil{}, q1, True{}, Nil{}, hq1)
      +hw2a = e.walk.m_bool(Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.true())), Nil{}, q1, True{}, [El.Arg{q2, Pr.T.bool(b)}], hq1)
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.bor(), Nil{}, [El.Arg{q1, Pr.T.bool(True{})}, El.Arg{q2, Pr.T.bool(b)}]),
        El.Eval.walk(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.true())), Nil{}, [El.Arg{q2, Pr.T.bool(b)}]),
        Some{Some{Pr.T.bool(True{})}}, hw2a, e.walk.lam(Mc.Pt.c0(Pg.Program.name.true()), Nil{}, q2, Pr.T.bool(b), Nil{}, hq2))
      e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.bor()}, Pr.T.bool(True{})}, Pr.T.bool(b)}, Pr.T.bool(True{}),
        e.call2.step(ds, Pr.K.bor(), Pr.B.bor(), q1, q2, Pr.T.bool(True{}), Pr.T.bool(b), Pr.T.bool(True{}),
          hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.bool(True{}), hq1, e.val.bool(ds, True{})),
          e.arg_ok.live(ds, q2, Pr.T.bool(b), hq2, e.val.bool(ds, b)), hw2))

def ev.bool_xor(+ds: List<&2, Bk.Def>, +a: Bool, +b: Bool,
  +hnot: e.DefBody(ds, Pr.K.bnot(), Pr.B.bnot()), +hxor: e.DefBody(ds, Pr.K.bxor(), Pr.B.bxor())) ->
  Pr.Steps(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Pr.T.bool(a), Pr.T.bool(b)), Pr.T.bool(Bool.xor(a, b))):
  match a:
    case False{}:
      e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Pr.T.bool(False{}), Pr.T.bool(b)), Pr.T.bool(b),
        e.call2.step(ds, Pr.K.bxor(), Pr.B.bxor(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.bool(False{}), Pr.T.bool(b), Pr.T.bool(b),
          hxor, {==}, {==}, e.val.bool(ds, False{}), e.val.bool(ds, b), {==}))
    case True{}:
      e.steps.step_then(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Pr.T.bool(True{}), Pr.T.bool(b)),
        Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Pr.T.bool(b)), Pr.T.bool(Bool.not(b)),
        e.call2.step(ds, Pr.K.bxor(), Pr.B.bxor(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.bool(True{}), Pr.T.bool(b),
          Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Pr.T.bool(b)),
          hxor, {==}, {==}, e.val.bool(ds, True{}), e.val.bool(ds, b), {==}),
        e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Pr.T.bool(b)), Pr.T.bool(Bool.not(b)),
          ev.bool_not(ds, Bk.Quan.Q1{}, b, {==}, hnot)))

def ev.bool_cmp(+ds: List<&2, Bk.Def>, +a: Bool, +b: Bool,
  +hb: e.DefBody(ds, Pr.K.bcmp(), Pr.B.bcmp())) ->
  Pr.Steps(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.bcmp()), Pr.T.bool(a), Pr.T.bool(b)), Pr.T.cmp(Bool.cmp(a, b))):
  match a b:
    case False{} False{}:
      e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.bcmp()), Pr.T.bool(False{}), Pr.T.bool(False{})), Pr.T.cmp(EQ{}),
        e.call2.step(ds, Pr.K.bcmp(), Pr.B.bcmp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.bool(False{}), Pr.T.bool(False{}), Pr.T.cmp(EQ{}),
          hb, {==}, {==}, e.val.bool(ds, False{}), e.val.bool(ds, False{}), {==}))
    case False{} True{}:
      e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.bcmp()), Pr.T.bool(False{}), Pr.T.bool(True{})), Pr.T.cmp(LT{}),
        e.call2.step(ds, Pr.K.bcmp(), Pr.B.bcmp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.bool(False{}), Pr.T.bool(True{}), Pr.T.cmp(LT{}),
          hb, {==}, {==}, e.val.bool(ds, False{}), e.val.bool(ds, True{}), {==}))
    case True{} False{}:
      e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.bcmp()), Pr.T.bool(True{}), Pr.T.bool(False{})), Pr.T.cmp(GT{}),
        e.call2.step(ds, Pr.K.bcmp(), Pr.B.bcmp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.bool(True{}), Pr.T.bool(False{}), Pr.T.cmp(GT{}),
          hb, {==}, {==}, e.val.bool(ds, True{}), e.val.bool(ds, False{}), {==}))
    case True{} True{}:
      e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.bcmp()), Pr.T.bool(True{}), Pr.T.bool(True{})), Pr.T.cmp(EQ{}),
        e.call2.step(ds, Pr.K.bcmp(), Pr.B.bcmp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.bool(True{}), Pr.T.bool(True{}), Pr.T.cmp(EQ{}),
          hb, {==}, {==}, e.val.bool(ds, True{}), e.val.bool(ds, True{}), {==}))

def ev.cmp_is_eq(+ds: List<&2, Bk.Def>, +c: Cmp, +hb: e.DefBody(ds, Pr.K.ceq(), Pr.B.ceq())) ->
  Pr.Steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_eq(c))):
  match c:
    case LT{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Pr.T.cmp(LT{})), Pr.T.bool(False{}),
        e.call1.step(ds, Pr.K.ceq(), Pr.B.ceq(), Bk.Quan.Q1{}, Pr.T.cmp(LT{}), Pr.T.bool(False{}), hb, {==}, e.val.cmp(ds, LT{}), {==}))
    case EQ{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Pr.T.cmp(EQ{})), Pr.T.bool(True{}),
        e.call1.step(ds, Pr.K.ceq(), Pr.B.ceq(), Bk.Quan.Q1{}, Pr.T.cmp(EQ{}), Pr.T.bool(True{}), hb, {==}, e.val.cmp(ds, EQ{}), {==}))
    case GT{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Pr.T.cmp(GT{})), Pr.T.bool(False{}),
        e.call1.step(ds, Pr.K.ceq(), Pr.B.ceq(), Bk.Quan.Q1{}, Pr.T.cmp(GT{}), Pr.T.bool(False{}), hb, {==}, e.val.cmp(ds, GT{}), {==}))

def ev.cmp_is_lt(+ds: List<&2, Bk.Def>, +c: Cmp, +hb: e.DefBody(ds, Pr.K.clt(), Pr.B.clt())) ->
  Pr.Steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_lt(c))):
  match c:
    case LT{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Pr.T.cmp(LT{})), Pr.T.bool(True{}),
        e.call1.step(ds, Pr.K.clt(), Pr.B.clt(), Bk.Quan.Q1{}, Pr.T.cmp(LT{}), Pr.T.bool(True{}), hb, {==}, e.val.cmp(ds, LT{}), {==}))
    case EQ{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Pr.T.cmp(EQ{})), Pr.T.bool(False{}),
        e.call1.step(ds, Pr.K.clt(), Pr.B.clt(), Bk.Quan.Q1{}, Pr.T.cmp(EQ{}), Pr.T.bool(False{}), hb, {==}, e.val.cmp(ds, EQ{}), {==}))
    case GT{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Pr.T.cmp(GT{})), Pr.T.bool(False{}),
        e.call1.step(ds, Pr.K.clt(), Pr.B.clt(), Bk.Quan.Q1{}, Pr.T.cmp(GT{}), Pr.T.bool(False{}), hb, {==}, e.val.cmp(ds, GT{}), {==}))

def ev.cmp_is_le(+ds: List<&2, Bk.Def>, +c: Cmp, +hb: e.DefBody(ds, Pr.K.cle(), Pr.B.cle())) ->
  Pr.Steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cle()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_le(c))):
  match c:
    case LT{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cle()), Pr.T.cmp(LT{})), Pr.T.bool(True{}),
        e.call1.step(ds, Pr.K.cle(), Pr.B.cle(), Bk.Quan.Q1{}, Pr.T.cmp(LT{}), Pr.T.bool(True{}), hb, {==}, e.val.cmp(ds, LT{}), {==}))
    case EQ{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cle()), Pr.T.cmp(EQ{})), Pr.T.bool(True{}),
        e.call1.step(ds, Pr.K.cle(), Pr.B.cle(), Bk.Quan.Q1{}, Pr.T.cmp(EQ{}), Pr.T.bool(True{}), hb, {==}, e.val.cmp(ds, EQ{}), {==}))
    case GT{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cle()), Pr.T.cmp(GT{})), Pr.T.bool(False{}),
        e.call1.step(ds, Pr.K.cle(), Pr.B.cle(), Bk.Quan.Q1{}, Pr.T.cmp(GT{}), Pr.T.bool(False{}), hb, {==}, e.val.cmp(ds, GT{}), {==}))

def ev.cmp_is_gt(+ds: List<&2, Bk.Def>, +c: Cmp, +hb: e.DefBody(ds, Pr.K.cgt(), Pr.B.cgt())) ->
  Pr.Steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cgt()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_gt(c))):
  match c:
    case LT{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cgt()), Pr.T.cmp(LT{})), Pr.T.bool(False{}),
        e.call1.step(ds, Pr.K.cgt(), Pr.B.cgt(), Bk.Quan.Q1{}, Pr.T.cmp(LT{}), Pr.T.bool(False{}), hb, {==}, e.val.cmp(ds, LT{}), {==}))
    case EQ{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cgt()), Pr.T.cmp(EQ{})), Pr.T.bool(False{}),
        e.call1.step(ds, Pr.K.cgt(), Pr.B.cgt(), Bk.Quan.Q1{}, Pr.T.cmp(EQ{}), Pr.T.bool(False{}), hb, {==}, e.val.cmp(ds, EQ{}), {==}))
    case GT{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cgt()), Pr.T.cmp(GT{})), Pr.T.bool(True{}),
        e.call1.step(ds, Pr.K.cgt(), Pr.B.cgt(), Bk.Quan.Q1{}, Pr.T.cmp(GT{}), Pr.T.bool(True{}), hb, {==}, e.val.cmp(ds, GT{}), {==}))

def ev.cmp_is_ge(+ds: List<&2, Bk.Def>, +c: Cmp, +hb: e.DefBody(ds, Pr.K.cge(), Pr.B.cge())) ->
  Pr.Steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_ge(c))):
  match c:
    case LT{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), Pr.T.cmp(LT{})), Pr.T.bool(False{}),
        e.call1.step(ds, Pr.K.cge(), Pr.B.cge(), Bk.Quan.Q1{}, Pr.T.cmp(LT{}), Pr.T.bool(False{}), hb, {==}, e.val.cmp(ds, LT{}), {==}))
    case EQ{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), Pr.T.cmp(EQ{})), Pr.T.bool(True{}),
        e.call1.step(ds, Pr.K.cge(), Pr.B.cge(), Bk.Quan.Q1{}, Pr.T.cmp(EQ{}), Pr.T.bool(True{}), hb, {==}, e.val.cmp(ds, EQ{}), {==}))
    case GT{}:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), Pr.T.cmp(GT{})), Pr.T.bool(True{}),
        e.call1.step(ds, Pr.K.cge(), Pr.B.cge(), Bk.Quan.Q1{}, Pr.T.cmp(GT{}), Pr.T.bool(True{}), hb, {==}, e.val.cmp(ds, GT{}), {==}))

# Nat.double & Word helpers
# -------------------------

def ev.nat_double(+ds: List<&2, Bk.Def>, +n: Nat, +q: Bk.Quan,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, Pr.K.ndbl(), Pr.B.ndbl())) ->
  Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.ndbl()}, Pr.T.nat(n)}, Pr.T.nat(Nat.double(n))):
  match n:
    case 0n:
      +hw = e.walk.m_nat.z(Mc.Pt.c0(Mc.Img.name.zero()),
        Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Mc.Pt.v(0n)))),
        Nil{}, q, Nil{}, hq)
      e.steps.of_step(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.ndbl()}, Pr.T.nat(0n)}, Pr.T.nat(0n),
        e.call1.step(ds, Pr.K.ndbl(), Pr.B.ndbl(), q, Pr.T.nat(0n), Pr.T.nat(0n),
          hb, {==}, e.arg_ok.live(ds, q, Pr.T.nat(0n), hq, e.val.nat(ds, 0n)), hw))
    case 1n+p:
      +hw = e.walk.m_nat.s(Mc.Pt.c0(Mc.Img.name.zero()),
        Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Mc.Pt.v(0n)))),
        Nil{}, q, p, Nil{}, hq)
      +sub = Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Pr.T.nat(p))
      e.steps.step_then(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.ndbl()}, Pr.T.nat(1n+p)},
        Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.c1(Mc.Img.name.succ(), sub)), Pr.T.nat(2n+Nat.double(p)),
        e.call1.step(ds, Pr.K.ndbl(), Pr.B.ndbl(), q, Pr.T.nat(1n+p),
          Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.c1(Mc.Img.name.succ(), sub)),
          hb, {==}, e.arg_ok.live(ds, q, Pr.T.nat(1n+p), hq, e.val.nat(ds, 1n+p)), hw),
        e.steps0.c1(ds, Mc.Img.name.succ(), Mc.Pt.c1(Mc.Img.name.succ(), sub), Pr.T.nat(1n+Nat.double(p)),
          e.steps0.c1(ds, Mc.Img.name.succ(), sub, Pr.T.nat(Nat.double(p)),
            e.steps.of_steps(ds, sub, Pr.T.nat(Nat.double(p)), ev.nat_double(ds, p, Bk.Quan.Q1{}, {==}, hb)))))

def ev.word_zero(+ds: List<&2, Bk.Def>, +n: Nat, +hb: e.DefBody(ds, Pr.K.wzero(), Pr.B.wzero())) ->
  Pr.Steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.wzero()), Pr.T.nat(n)), Pr.T.word(n, Word.zero(n))):
  match n:
    case 0n:
      e.steps.of_step(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.wzero()), Pr.T.nat(0n)), Pr.T.word(0n, WNil{}),
        e.call1.step(ds, Pr.K.wzero(), Pr.B.wzero(), Bk.Quan.Q1{}, Pr.T.nat(0n), Pr.T.word(0n, WNil{}),
          hb, {==}, e.val.nat(ds, 0n), {==}))
    case 1n+p:
      +sub = Mc.Pt.app(Mc.Pt.r(Pr.K.wzero()), Pr.T.nat(p))
      e.steps.step_then(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.wzero()), Pr.T.nat(1n+p)),
        Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(False{}), sub), Pr.T.word(1n+p, WCon{False{}, Word.zero(p)}),
        e.call1.step(ds, Pr.K.wzero(), Pr.B.wzero(), Bk.Quan.Q1{}, Pr.T.nat(1n+p),
          Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(False{}), sub), hb, {==}, e.val.nat(ds, 1n+p), {==}),
        e.steps0.c2(ds, Pg.Program.name.wcon(), Pr.T.bool(False{}), Pr.T.bool(False{}), sub, Pr.T.word(p, Word.zero(p)),
          e.steps0.refl(ds, Pr.T.bool(False{})), e.val.bool(ds, False{}),
          e.steps.of_steps(ds, sub, Pr.T.word(p, Word.zero(p)), ev.word_zero(ds, p, hb))))

def ev.word_not(+ds: List<&2, Bk.Def>, +n: Nat, +w: Word(n),
  +hnot: e.DefBody(ds, Pr.K.bnot(), Pr.B.bnot()), +hwnot: e.DefBody(ds, Pr.K.wnot(), Pr.B.wnot())) ->
  Pr.Steps(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wnot()), Pr.T.nat(n), Pr.T.word(n, w)), Pr.T.word(n, Word.not(n, w))):
  match n:
    case 0n:
      match w:
        case WNil{}:
          e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wnot()), Pr.T.nat(0n), Pr.T.word(0n, WNil{})), Pr.T.word(0n, WNil{}),
            e.call2.step(ds, Pr.K.wnot(), Pr.B.wnot(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{}),
              hwnot, {==}, {==}, e.val.nat(ds, 0n), e.val.word(ds, 0n, WNil{}), {==}))
    case 1n+p:
      match w:
        case WCon{+b, +r}:
          +hb_t = Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Pr.T.bool(b))
          +hr_t = Mc.Pt.app_2(Mc.Pt.r(Pr.K.wnot()), Pr.T.nat(p), Pr.T.word(p, r))
          e.steps.step_then(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wnot()), Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{b, r})),
            Mc.Pt.c2(Pg.Program.name.wcon(), hb_t, hr_t), Pr.T.word(1n+p, WCon{Bool.not(b), Word.not(p, r)}),
            e.call2.step(ds, Pr.K.wnot(), Pr.B.wnot(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{b, r}),
              Mc.Pt.c2(Pg.Program.name.wcon(), hb_t, hr_t), hwnot, {==}, {==}, e.val.nat(ds, 1n+p), e.val.word(ds, 1n+p, WCon{b, r}), {==}),
            e.steps0.c2(ds, Pg.Program.name.wcon(), hb_t, Pr.T.bool(Bool.not(b)), hr_t, Pr.T.word(p, Word.not(p, r)),
              e.steps.of_steps(ds, hb_t, Pr.T.bool(Bool.not(b)), ev.bool_not(ds, Bk.Quan.Q1{}, b, {==}, hnot)),
              e.val.bool(ds, Bool.not(b)),
              e.steps.of_steps(ds, hr_t, Pr.T.word(p, Word.not(p, r)), ev.word_not(ds, p, r, hnot, hwnot))))

def ev.word_inc(+ds: List<&2, Bk.Def>, +n: Nat, +w: Word(n),
  +hwinc: e.DefBody(ds, Pr.K.winc(), Pr.B.winc())) ->
  Pr.Steps(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.winc()), Pr.T.nat(n), Pr.T.word(n, w)), Pr.T.word(n, Word.inc(n, w))):
  match n:
    case 0n:
      match w:
        case WNil{}:
          e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.winc()), Pr.T.nat(0n), Pr.T.word(0n, WNil{})), Pr.T.word(0n, WNil{}),
            e.call2.step(ds, Pr.K.winc(), Pr.B.winc(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{}),
              hwinc, {==}, {==}, e.val.nat(ds, 0n), e.val.word(ds, 0n, WNil{}), {==}))
    case 1n+p:
      match w:
        case WCon{+b, +r}:
          match b:
            case False{}:
              e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.winc()), Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{False{}, r})),
                Pr.T.word(1n+p, WCon{True{}, r}),
                e.call2.step(ds, Pr.K.winc(), Pr.B.winc(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{False{}, r}),
                  Pr.T.word(1n+p, WCon{True{}, r}), hwinc, {==}, {==}, e.val.nat(ds, 1n+p), e.val.word(ds, 1n+p, WCon{False{}, r}), {==}))
            case True{}:
              +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.winc()), Pr.T.nat(p), Pr.T.word(p, r))
              e.steps.step_then(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.winc()), Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{True{}, r})),
                Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(False{}), sub), Pr.T.word(1n+p, WCon{False{}, Word.inc(p, r)}),
                e.call2.step(ds, Pr.K.winc(), Pr.B.winc(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{True{}, r}),
                  Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(False{}), sub), hwinc, {==}, {==}, e.val.nat(ds, 1n+p), e.val.word(ds, 1n+p, WCon{True{}, r}), {==}),
                e.steps0.c2(ds, Pg.Program.name.wcon(), Pr.T.bool(False{}), Pr.T.bool(False{}), sub, Pr.T.word(p, Word.inc(p, r)),
                  e.steps0.refl(ds, Pr.T.bool(False{})), e.val.bool(ds, False{}),
                  e.steps.of_steps(ds, sub, Pr.T.word(p, Word.inc(p, r)), ev.word_inc(ds, p, r, hwinc))))

def ev.word_shl_put(+ds: List<&2, Bk.Def>, +n: Nat, +c: Bool, +w: Word(n),
  +hp: e.DefBody(ds, Pr.K.wshlp(), Pr.B.wshlp())) ->
  Pr.Steps(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wshlp()), Pr.T.nat(n), Pr.T.bool(c), Pr.T.word(n, w)), Pr.T.word(n, Word.shl.put(n, c, w))):
  match n:
    case 0n:
      match w:
        case WNil{}:
          e.steps.of_step(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wshlp()), Pr.T.nat(0n), Pr.T.bool(c), Pr.T.word(0n, WNil{})), Pr.T.word(0n, WNil{}),
            e.call3.step(ds, Pr.K.wshlp(), Pr.B.wshlp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
              Pr.T.nat(0n), Pr.T.bool(c), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{}),
              hp, {==}, {==}, {==}, e.val.nat(ds, 0n), e.val.bool(ds, c), e.val.word(ds, 0n, WNil{}), {==}))
    case 1n+p:
      match w:
        case WCon{+b, +r}:
          +sub = Mc.Pt.app_3(Mc.Pt.r(Pr.K.wshlp()), Pr.T.nat(p), Pr.T.bool(b), Pr.T.word(p, r))
          e.steps.step_then(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wshlp()), Pr.T.nat(1n+p), Pr.T.bool(c), Pr.T.word(1n+p, WCon{b, r})),
            Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(c), sub), Pr.T.word(1n+p, WCon{c, Word.shl.put(p, b, r)}),
            e.call3.step(ds, Pr.K.wshlp(), Pr.B.wshlp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
              Pr.T.nat(1n+p), Pr.T.bool(c), Pr.T.word(1n+p, WCon{b, r}),
              Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(c), sub),
              hp, {==}, {==}, {==}, e.val.nat(ds, 1n+p), e.val.bool(ds, c), e.val.word(ds, 1n+p, WCon{b, r}), {==}),
            e.steps0.c2(ds, Pg.Program.name.wcon(), Pr.T.bool(c), Pr.T.bool(c), sub, Pr.T.word(p, Word.shl.put(p, b, r)),
              e.steps0.refl(ds, Pr.T.bool(c)), e.val.bool(ds, c),
              e.steps.of_steps(ds, sub, Pr.T.word(p, Word.shl.put(p, b, r)), ev.word_shl_put(ds, p, b, r, hp))))

def ev.word_shl(+ds: List<&2, Bk.Def>, +n: Nat, +w: Word(n),
  +hp: e.DefBody(ds, Pr.K.wshlp(), Pr.B.wshlp()), +hs: e.DefBody(ds, Pr.K.wshl(), Pr.B.wshl())) ->
  Pr.Steps(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshl()), Pr.T.nat(n), Pr.T.word(n, w)), Pr.T.word(n, Word.shl(n, w))):
  match n:
    case 0n:
      match w:
        case WNil{}:
          e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshl()), Pr.T.nat(0n), Pr.T.word(0n, WNil{})), Pr.T.word(0n, WNil{}),
            e.call2.step(ds, Pr.K.wshl(), Pr.B.wshl(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{}),
              hs, {==}, {==}, e.val.nat(ds, 0n), e.val.word(ds, 0n, WNil{}), {==}))
    case 1n+p:
      match w:
        case WCon{+b, +r}:
          +sub = Mc.Pt.app_3(Mc.Pt.r(Pr.K.wshlp()), Pr.T.nat(p), Pr.T.bool(b), Pr.T.word(p, r))
          e.steps.step_then(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshl()), Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{b, r})),
            Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(False{}), sub), Pr.T.word(1n+p, WCon{False{}, Word.shl.put(p, b, r)}),
            e.call2.step(ds, Pr.K.wshl(), Pr.B.wshl(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{b, r}),
              Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(False{}), sub), hs, {==}, {==}, e.val.nat(ds, 1n+p), e.val.word(ds, 1n+p, WCon{b, r}), {==}),
            e.steps0.c2(ds, Pg.Program.name.wcon(), Pr.T.bool(False{}), Pr.T.bool(False{}), sub, Pr.T.word(p, Word.shl.put(p, b, r)),
              e.steps0.refl(ds, Pr.T.bool(False{})), e.val.bool(ds, False{}),
              e.steps.of_steps(ds, sub, Pr.T.word(p, Word.shl.put(p, b, r)), ev.word_shl_put(ds, p, b, r, hp))))

def ev.word_shr_pad(+ds: List<&2, Bk.Def>, +n: Nat, +w: Word(n),
  +hp: e.DefBody(ds, Pr.K.wshrp(), Pr.B.wshrp())) ->
  Pr.Steps(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshrp()), Pr.T.nat(n), Pr.T.word(n, w)), Pr.T.word(1n+n, Word.shr.pad(n, w))):
  match n:
    case 0n:
      match w:
        case WNil{}:
          e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshrp()), Pr.T.nat(0n), Pr.T.word(0n, WNil{})),
            Pr.T.word(1n, WCon{False{}, WNil{}}),
            e.call2.step(ds, Pr.K.wshrp(), Pr.B.wshrp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(0n), Pr.T.word(0n, WNil{}),
              Pr.T.word(1n, WCon{False{}, WNil{}}), hp, {==}, {==}, e.val.nat(ds, 0n), e.val.word(ds, 0n, WNil{}), {==}))
    case 1n+p:
      match w:
        case WCon{+b, +r}:
          +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshrp()), Pr.T.nat(p), Pr.T.word(p, r))
          e.steps.step_then(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshrp()), Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{b, r})),
            Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(b), sub), Pr.T.word(2n+p, WCon{b, Word.shr.pad(p, r)}),
            e.call2.step(ds, Pr.K.wshrp(), Pr.B.wshrp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{b, r}),
              Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(b), sub), hp, {==}, {==}, e.val.nat(ds, 1n+p), e.val.word(ds, 1n+p, WCon{b, r}), {==}),
            e.steps0.c2(ds, Pg.Program.name.wcon(), Pr.T.bool(b), Pr.T.bool(b), sub, Pr.T.word(1n+p, Word.shr.pad(p, r)),
              e.steps0.refl(ds, Pr.T.bool(b)), e.val.bool(ds, b),
              e.steps.of_steps(ds, sub, Pr.T.word(1n+p, Word.shr.pad(p, r)), ev.word_shr_pad(ds, p, r, hp))))

def ev.word_shr(+ds: List<&2, Bk.Def>, +n: Nat, +w: Word(n),
  +hp: e.DefBody(ds, Pr.K.wshrp(), Pr.B.wshrp()), +hs: e.DefBody(ds, Pr.K.wshr(), Pr.B.wshr())) ->
  Pr.Steps(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshr()), Pr.T.nat(n), Pr.T.word(n, w)), Pr.T.word(n, Word.shr(n, w))):
  match n:
    case 0n:
      match w:
        case WNil{}:
          e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshr()), Pr.T.nat(0n), Pr.T.word(0n, WNil{})), Pr.T.word(0n, WNil{}),
            e.call2.step(ds, Pr.K.wshr(), Pr.B.wshr(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{}),
              hs, {==}, {==}, e.val.nat(ds, 0n), e.val.word(ds, 0n, WNil{}), {==}))
    case 1n+p:
      match w:
        case WCon{+b, +r}:
          +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshrp()), Pr.T.nat(p), Pr.T.word(p, r))
          e.steps.step_then(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshr()), Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{b, r})),
            sub, Pr.T.word(1n+p, Word.shr.pad(p, r)),
            e.call2.step(ds, Pr.K.wshr(), Pr.B.wshr(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{b, r}),
              sub, hs, {==}, {==}, e.val.nat(ds, 1n+p), e.val.word(ds, 1n+p, WCon{b, r}), {==}),
            e.steps.of_steps(ds, sub, Pr.T.word(1n+p, Word.shr.pad(p, r)), ev.word_shr_pad(ds, p, r, hp)))

def ev.word_cmp_fin(+ds: List<&2, Bk.Def>, +ab: Bool, +bb: Bool, +c: Cmp,
  +hbcmp: e.DefBody(ds, Pr.K.bcmp(), Pr.B.bcmp()), +hfin: e.DefBody(ds, Pr.K.wcmpf(), Pr.B.wcmpf())) ->
  Pr.Steps(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmpf()), Pr.T.bool(ab), Pr.T.bool(bb), Pr.T.cmp(c)), Pr.T.cmp(Word.cmp.fin(ab, bb, c))):
  match c:
    case LT{}:
      e.steps.of_step(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmpf()), Pr.T.bool(ab), Pr.T.bool(bb), Pr.T.cmp(LT{})), Pr.T.cmp(LT{}),
        e.call3.step(ds, Pr.K.wcmpf(), Pr.B.wcmpf(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
          Pr.T.bool(ab), Pr.T.bool(bb), Pr.T.cmp(LT{}), Pr.T.cmp(LT{}),
          hfin, {==}, {==}, {==}, e.val.bool(ds, ab), e.val.bool(ds, bb), e.val.cmp(ds, LT{}), {==}))
    case EQ{}:
      +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.bcmp()), Pr.T.bool(ab), Pr.T.bool(bb))
      e.steps.step_then(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmpf()), Pr.T.bool(ab), Pr.T.bool(bb), Pr.T.cmp(EQ{})),
        sub, Pr.T.cmp(Bool.cmp(ab, bb)),
        e.call3.step(ds, Pr.K.wcmpf(), Pr.B.wcmpf(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
          Pr.T.bool(ab), Pr.T.bool(bb), Pr.T.cmp(EQ{}), sub,
          hfin, {==}, {==}, {==}, e.val.bool(ds, ab), e.val.bool(ds, bb), e.val.cmp(ds, EQ{}), {==}),
        e.steps.of_steps(ds, sub, Pr.T.cmp(Bool.cmp(ab, bb)), ev.bool_cmp(ds, ab, bb, hbcmp)))
    case GT{}:
      e.steps.of_step(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmpf()), Pr.T.bool(ab), Pr.T.bool(bb), Pr.T.cmp(GT{})), Pr.T.cmp(GT{}),
        e.call3.step(ds, Pr.K.wcmpf(), Pr.B.wcmpf(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
          Pr.T.bool(ab), Pr.T.bool(bb), Pr.T.cmp(GT{}), Pr.T.cmp(GT{}),
          hfin, {==}, {==}, {==}, e.val.bool(ds, ab), e.val.bool(ds, bb), e.val.cmp(ds, GT{}), {==}))

def ev.word_cmp(+ds: List<&2, Bk.Def>, +n: Nat, +a: Word(n), +b: Word(n),
  +hbcmp: e.DefBody(ds, Pr.K.bcmp(), Pr.B.bcmp()),
  +hfin: e.DefBody(ds, Pr.K.wcmpf(), Pr.B.wcmpf()),
  +hwcmp: e.DefBody(ds, Pr.K.wcmp(), Pr.B.wcmp())) ->
  Pr.Steps(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Pr.T.nat(n), Pr.T.word(n, a), Pr.T.word(n, b)), Pr.T.cmp(Word.cmp(n, a, b))):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          e.steps.of_step(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{})), Pr.T.cmp(EQ{}),
            e.call3.step(ds, Pr.K.wcmp(), Pr.B.wcmp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
              Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{}), Pr.T.cmp(EQ{}),
              hwcmp, {==}, {==}, {==}, e.val.nat(ds, 0n), e.val.word(ds, 0n, WNil{}), e.val.word(ds, 0n, WNil{}), {==}))
    case 1n+p:
      match a b:
        case WCon{+ab, +ar} WCon{+bb, +br}:
          +sub = Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br))
          +fin_f = Mc.Pt.app_2(Mc.Pt.r(Pr.K.wcmpf()), Pr.T.bool(ab), Pr.T.bool(bb))
          +c = Word.cmp(p, ar, br)
          p.pair_elim(Pr.IsVal(ds, fin_f), {El.Eval.vals(ds, fin_f, True{}) == True{} : Bool},
            Pr.Steps(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br})), Pr.T.cmp(Word.cmp.fin(ab, bb, c))),
            e.call2.val(ds, Pr.K.wcmpf(), Pr.B.wcmpf(), Bk.Quan.Q1{}, Bk.Quan.Q1{},
              Pr.T.bool(ab), Pr.T.bool(bb), hfin, {==}, {==}, e.val.bool(ds, ab), e.val.bool(ds, bb), {==}),
            hvf => _ =>
              e.steps.step_then(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br})),
                Mc.Pt.app(fin_f, sub), Pr.T.cmp(Word.cmp.fin(ab, bb, c)),
                e.call3.step(ds, Pr.K.wcmp(), Pr.B.wcmp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
                  Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br}), Mc.Pt.app(fin_f, sub),
                  hwcmp, {==}, {==}, {==}, e.val.nat(ds, 1n+p), e.val.word(ds, 1n+p, WCon{ab, ar}), e.val.word(ds, 1n+p, WCon{bb, br}), {==}),
                e.steps0.trans(ds, Mc.Pt.app(fin_f, sub), Mc.Pt.app(fin_f, Pr.T.cmp(c)), Pr.T.cmp(Word.cmp.fin(ab, bb, c)),
                  e.steps0.app_x(ds, Bk.Quan.Q1{}, fin_f, sub, Pr.T.cmp(c), {==}, hvf,
                    e.steps.of_steps(ds, sub, Pr.T.cmp(c), ev.word_cmp(ds, p, ar, br, hbcmp, hfin, hwcmp))),
                  e.steps.of_steps(ds, Mc.Pt.app(fin_f, Pr.T.cmp(c)), Pr.T.cmp(Word.cmp.fin(ab, bb, c)),
                    ev.word_cmp_fin(ds, ab, bb, c, hbcmp, hfin)))))

def ev.wtnat_arm() -> Bk.Term:
  Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool(
    Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.wtnat()), Mc.Pt.v(1n), Mc.Pt.v(0n)))))},
    Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.wtnat()), Mc.Pt.v(1n), Mc.Pt.v(0n))))))})})

def ev.word_to_nat(+ds: List<&2, Bk.Def>, +n: Nat, +w: Word(n), +q1: Bk.Quan, +q2: Bk.Quan,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hndbl: e.DefBody(ds, Pr.K.ndbl(), Pr.B.ndbl()), +hwtnat: e.DefBody(ds, Pr.K.wtnat(), Pr.B.wtnat())) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.wtnat()}, Pr.T.nat(n)}, Pr.T.word(n, w)}, Pr.T.nat(Word.to_nat(n, w))):
  match n:
    case 0n:
      match w:
        case WNil{}:
          +hw1 = e.walk.m_nat2.z(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), ev.wtnat_arm(), Nil{}, q1, Nil{}, hq1)
          +hw2a = e.walk.m_nat2.z(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), ev.wtnat_arm(), Nil{}, q1, [El.Arg{q2, Pr.T.word(0n, WNil{})}], hq1)
          +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.wtnat(), Nil{}, [El.Arg{q1, Pr.T.nat(0n)}, El.Arg{q2, Pr.T.word(0n, WNil{})}]),
            El.Eval.walk(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), Nil{}, [El.Arg{q2, Pr.T.word(0n, WNil{})}]),
            Some{Some{Pr.T.nat(0n)}}, hw2a, e.walk.lam(Mc.Pt.c0(Mc.Img.name.zero()), Nil{}, q2, Pr.T.word(0n, WNil{}), Nil{}, hq2))
          e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.wtnat()}, Pr.T.nat(0n)}, Pr.T.word(0n, WNil{})}, Pr.T.nat(0n),
            e.call2.step(ds, Pr.K.wtnat(), Pr.B.wtnat(), q1, q2, Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.nat(0n),
              hwtnat, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.nat(0n), hq1, e.val.nat(ds, 0n)),
              e.arg_ok.live(ds, q2, Pr.T.word(0n, WNil{}), hq2, e.val.word(ds, 0n, WNil{})), hw2))
    case 1n+p:
      match w:
        case WCon{+b, +r}:
          match b q2:
            case _ Bk.Quan.Q0{}:
              K.bool.ff(Pr.Steps(ds, Bk.Term.App{Bk.Quan.Q0{}, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.wtnat()}, Pr.T.nat(1n+p)}, Pr.T.word(1n+p, WCon{b, r})}, Pr.T.nat(Word.to_nat(1n+p, WCon{b, r}))), hq2)
            case False{} Bk.Quan.Q1{}:
              +hw1 = e.walk.m_nat2.s(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), ev.wtnat_arm(), Nil{}, q1, p, Nil{}, hq1)
              +hw2a = e.walk.m_nat2.s(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), ev.wtnat_arm(), Nil{}, q1, p, [El.Arg{Bk.Quan.Q1{}, Pr.T.word(1n+p, WCon{False{}, r})}], hq1)
              +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.wtnat()), Pr.T.nat(p), Pr.T.word(p, r))
              +m = Word.to_nat(p, r)
              e.steps.step_then(ds, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.wtnat()}, Pr.T.nat(1n+p)}, Pr.T.word(1n+p, WCon{False{}, r})},
                Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub), Pr.T.nat(Nat.double(m)),
                e.call2.step(ds, Pr.K.wtnat(), Pr.B.wtnat(), q1, Bk.Quan.Q1{}, Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{False{}, r}),
                  Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub), hwtnat, {==}, hw1,
                  e.arg_ok.live(ds, q1, Pr.T.nat(1n+p), hq1, e.val.nat(ds, 1n+p)), e.val.word(ds, 1n+p, WCon{False{}, r}), hw2a),
                e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Pr.T.nat(m)), Pr.T.nat(Nat.double(m)),
                  e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.ndbl()), sub, Pr.T.nat(m), {==}, e.val.ref_waits(ds, Pr.K.ndbl(), Pr.B.ndbl(), hndbl, {==}),
                    e.steps.of_steps(ds, sub, Pr.T.nat(m), ev.word_to_nat(ds, p, r, Bk.Quan.Q1{}, Bk.Quan.Q1{}, {==}, {==}, hndbl, hwtnat))),
                  e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Pr.T.nat(m)), Pr.T.nat(Nat.double(m)),
                    ev.nat_double(ds, m, Bk.Quan.Q1{}, {==}, hndbl))))
            case True{} Bk.Quan.Q1{}:
              +hw1 = e.walk.m_nat2.s(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), ev.wtnat_arm(), Nil{}, q1, p, Nil{}, hq1)
              +hw2a = e.walk.m_nat2.s(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), ev.wtnat_arm(), Nil{}, q1, p, [El.Arg{Bk.Quan.Q1{}, Pr.T.word(1n+p, WCon{True{}, r})}], hq1)
              +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.wtnat()), Pr.T.nat(p), Pr.T.word(p, r))
              +m = Word.to_nat(p, r)
              e.steps.step_then(ds, Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.wtnat()}, Pr.T.nat(1n+p)}, Pr.T.word(1n+p, WCon{True{}, r})},
                Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub)), Pr.T.nat(1n+Nat.double(m)),
                e.call2.step(ds, Pr.K.wtnat(), Pr.B.wtnat(), q1, Bk.Quan.Q1{}, Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{True{}, r}),
                  Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub)), hwtnat, {==}, hw1,
                  e.arg_ok.live(ds, q1, Pr.T.nat(1n+p), hq1, e.val.nat(ds, 1n+p)), e.val.word(ds, 1n+p, WCon{True{}, r}), hw2a),
                e.steps0.c1(ds, Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub), Pr.T.nat(Nat.double(m)),
                  e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Pr.T.nat(m)), Pr.T.nat(Nat.double(m)),
                    e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.ndbl()), sub, Pr.T.nat(m), {==}, e.val.ref_waits(ds, Pr.K.ndbl(), Pr.B.ndbl(), hndbl, {==}),
                      e.steps.of_steps(ds, sub, Pr.T.nat(m), ev.word_to_nat(ds, p, r, Bk.Quan.Q1{}, Bk.Quan.Q1{}, {==}, {==}, hndbl, hwtnat))),
                    e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Pr.T.nat(m)), Pr.T.nat(Nat.double(m)),
                      ev.nat_double(ds, m, Bk.Quan.Q1{}, {==}, hndbl)))))
            case False{} Bk.Quan.Q2{}:
              +hw1 = e.walk.m_nat2.s(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), ev.wtnat_arm(), Nil{}, q1, p, Nil{}, hq1)
              +hw2a = e.walk.m_nat2.s(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), ev.wtnat_arm(), Nil{}, q1, p, [El.Arg{Bk.Quan.Q2{}, Pr.T.word(1n+p, WCon{False{}, r})}], hq1)
              +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.wtnat()), Pr.T.nat(p), Pr.T.word(p, r))
              +m = Word.to_nat(p, r)
              e.steps.step_then(ds, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.wtnat()}, Pr.T.nat(1n+p)}, Pr.T.word(1n+p, WCon{False{}, r})},
                Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub), Pr.T.nat(Nat.double(m)),
                e.call2.step(ds, Pr.K.wtnat(), Pr.B.wtnat(), q1, Bk.Quan.Q2{}, Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{False{}, r}),
                  Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub), hwtnat, {==}, hw1,
                  e.arg_ok.live(ds, q1, Pr.T.nat(1n+p), hq1, e.val.nat(ds, 1n+p)), e.val.word(ds, 1n+p, WCon{False{}, r}), hw2a),
                e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Pr.T.nat(m)), Pr.T.nat(Nat.double(m)),
                  e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.ndbl()), sub, Pr.T.nat(m), {==}, e.val.ref_waits(ds, Pr.K.ndbl(), Pr.B.ndbl(), hndbl, {==}),
                    e.steps.of_steps(ds, sub, Pr.T.nat(m), ev.word_to_nat(ds, p, r, Bk.Quan.Q1{}, Bk.Quan.Q1{}, {==}, {==}, hndbl, hwtnat))),
                  e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Pr.T.nat(m)), Pr.T.nat(Nat.double(m)),
                    ev.nat_double(ds, m, Bk.Quan.Q1{}, {==}, hndbl))))
            case True{} Bk.Quan.Q2{}:
              +hw1 = e.walk.m_nat2.s(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), ev.wtnat_arm(), Nil{}, q1, p, Nil{}, hq1)
              +hw2a = e.walk.m_nat2.s(Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())), ev.wtnat_arm(), Nil{}, q1, p, [El.Arg{Bk.Quan.Q2{}, Pr.T.word(1n+p, WCon{True{}, r})}], hq1)
              +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.wtnat()), Pr.T.nat(p), Pr.T.word(p, r))
              +m = Word.to_nat(p, r)
              e.steps.step_then(ds, Bk.Term.App{Bk.Quan.Q2{}, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.wtnat()}, Pr.T.nat(1n+p)}, Pr.T.word(1n+p, WCon{True{}, r})},
                Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub)), Pr.T.nat(1n+Nat.double(m)),
                e.call2.step(ds, Pr.K.wtnat(), Pr.B.wtnat(), q1, Bk.Quan.Q2{}, Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{True{}, r}),
                  Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub)), hwtnat, {==}, hw1,
                  e.arg_ok.live(ds, q1, Pr.T.nat(1n+p), hq1, e.val.nat(ds, 1n+p)), e.val.word(ds, 1n+p, WCon{True{}, r}), hw2a),
                e.steps0.c1(ds, Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub), Pr.T.nat(Nat.double(m)),
                  e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Pr.T.nat(m)), Pr.T.nat(Nat.double(m)),
                    e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.ndbl()), sub, Pr.T.nat(m), {==}, e.val.ref_waits(ds, Pr.K.ndbl(), Pr.B.ndbl(), hndbl, {==}),
                      e.steps.of_steps(ds, sub, Pr.T.nat(m), ev.word_to_nat(ds, p, r, Bk.Quan.Q1{}, Bk.Quan.Q1{}, {==}, {==}, hndbl, hwtnat))),
                    e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Pr.T.nat(m)), Pr.T.nat(Nat.double(m)),
                      ev.nat_double(ds, m, Bk.Quan.Q1{}, {==}, hndbl)))))

def ev.word_low(+ds: List<&2, Bk.Def>, +kwlow: List<&2, Word(8n)>, +n: Nat, +m: Nat, +w: Word(Nat.add(n, m)),
  +hb: e.DefBody(ds, kwlow, Mc.Pt.word_low(kwlow))) ->
  Pr.Steps(ds, Mc.Pt.app_3(Mc.Pt.r(kwlow), Pr.T.nat(n), Pr.T.nat(m), Pr.T.word(Nat.add(n, m), w)), Pr.T.word(n, Sd.Word.low(n, m, w))):
  match n:
    case 0n:
      e.steps.of_step(ds, Mc.Pt.app_3(Mc.Pt.r(kwlow), Pr.T.nat(0n), Pr.T.nat(m), Pr.T.word(m, w)), Pr.T.word(0n, WNil{}),
        e.call3.step(ds, kwlow, Mc.Pt.word_low(kwlow), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
          Pr.T.nat(0n), Pr.T.nat(m), Pr.T.word(m, w), Pr.T.word(0n, WNil{}),
          hb, {==}, {==}, {==}, e.val.nat(ds, 0n), e.val.nat(ds, m), e.val.word(ds, m, w), {==}))
    case 1n+p:
      match w:
        case WCon{+b, +r}:
          +sub = Mc.Pt.app_3(Mc.Pt.r(kwlow), Pr.T.nat(p), Pr.T.nat(m), Pr.T.word(Nat.add(p, m), r))
          e.steps.step_then(ds, Mc.Pt.app_3(Mc.Pt.r(kwlow), Pr.T.nat(1n+p), Pr.T.nat(m), Pr.T.word(1n+Nat.add(p, m), WCon{b, r})),
            Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(b), sub), Pr.T.word(1n+p, WCon{b, Sd.Word.low(p, m, r)}),
            e.call3.step(ds, kwlow, Mc.Pt.word_low(kwlow), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
              Pr.T.nat(1n+p), Pr.T.nat(m), Pr.T.word(1n+Nat.add(p, m), WCon{b, r}),
              Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(b), sub),
              hb, {==}, {==}, {==}, e.val.nat(ds, 1n+p), e.val.nat(ds, m), e.val.word(ds, 1n+Nat.add(p, m), WCon{b, r}), {==}),
            e.steps0.c2(ds, Pg.Program.name.wcon(), Pr.T.bool(b), Pr.T.bool(b), sub, Pr.T.word(p, Sd.Word.low(p, m, r)),
              e.steps0.refl(ds, Pr.T.bool(b)), e.val.bool(ds, b),
              e.steps.of_steps(ds, sub, Pr.T.word(p, Sd.Word.low(p, m, r)), ev.word_low(ds, kwlow, p, m, r, hb))))

def ev.word_pad(+ds: List<&2, Bk.Def>, +kwpad: List<&2, Word(8n)>, +n: Nat, +m: Nat, +w: Word(n),
  +hwz: e.DefBody(ds, Pr.K.wzero(), Pr.B.wzero()),
  +hb: e.DefBody(ds, kwpad, Mc.Pt.word_pad(kwpad, Pr.K.wzero()))) ->
  Pr.Steps(ds, Mc.Pt.app_3(Mc.Pt.r(kwpad), Pr.T.nat(n), Pr.T.nat(m), Pr.T.word(n, w)), Pr.T.word(Nat.add(n, m), Sd.Word.pad(n, m, w))):
  match n:
    case 0n:
      match w:
        case WNil{}:
          +sub = Mc.Pt.app(Mc.Pt.r(Pr.K.wzero()), Pr.T.nat(m))
          e.steps.step_then(ds, Mc.Pt.app_3(Mc.Pt.r(kwpad), Pr.T.nat(0n), Pr.T.nat(m), Pr.T.word(0n, WNil{})),
            sub, Pr.T.word(m, Word.zero(m)),
            e.call3.step(ds, kwpad, Mc.Pt.word_pad(kwpad, Pr.K.wzero()), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
              Pr.T.nat(0n), Pr.T.nat(m), Pr.T.word(0n, WNil{}), sub,
              hb, {==}, {==}, {==}, e.val.nat(ds, 0n), e.val.nat(ds, m), e.val.word(ds, 0n, WNil{}), {==}),
            e.steps.of_steps(ds, sub, Pr.T.word(m, Word.zero(m)), ev.word_zero(ds, m, hwz)))
    case 1n+p:
      match w:
        case WCon{+b, +r}:
          +sub = Mc.Pt.app_3(Mc.Pt.r(kwpad), Pr.T.nat(p), Pr.T.nat(m), Pr.T.word(p, r))
          e.steps.step_then(ds, Mc.Pt.app_3(Mc.Pt.r(kwpad), Pr.T.nat(1n+p), Pr.T.nat(m), Pr.T.word(1n+p, WCon{b, r})),
            Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(b), sub), Pr.T.word(1n+Nat.add(p, m), WCon{b, Sd.Word.pad(p, m, r)}),
            e.call3.step(ds, kwpad, Mc.Pt.word_pad(kwpad, Pr.K.wzero()), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
              Pr.T.nat(1n+p), Pr.T.nat(m), Pr.T.word(1n+p, WCon{b, r}),
              Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(b), sub),
              hb, {==}, {==}, {==}, e.val.nat(ds, 1n+p), e.val.nat(ds, m), e.val.word(ds, 1n+p, WCon{b, r}), {==}),
            e.steps0.c2(ds, Pg.Program.name.wcon(), Pr.T.bool(b), Pr.T.bool(b), sub, Pr.T.word(Nat.add(p, m), Sd.Word.pad(p, m, r)),
              e.steps0.refl(ds, Pr.T.bool(b)), e.val.bool(ds, b),
              e.steps.of_steps(ds, sub, Pr.T.word(Nat.add(p, m), Sd.Word.pad(p, m, r)), ev.word_pad(ds, kwpad, p, m, r, hwz, hb))))

def ev.u32_cmp(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +q2: Bk.Quan, +a: U32, +b: U32,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hbcmp: e.DefBody(ds, Pr.K.bcmp(), Pr.B.bcmp()),
  +hfin: e.DefBody(ds, Pr.K.wcmpf(), Pr.B.wcmpf()),
  +hwcmp: e.DefBody(ds, Pr.K.wcmp(), Pr.B.wcmp()),
  +hucmp: e.DefBody(ds, Pr.K.ucmp(), Pr.B.ucmp())) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ucmp()}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.cmp(U32.cmp(a, b))):
  match a b:
    case U32{+aw} U32{+bw}:
      +hw1 = e.walk.m_u32(Mc.Pt.m_u32(Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n))),
        Nil{}, q1, aw, Nil{}, hq1)
      +hw2a = e.walk.m_u32(Mc.Pt.m_u32(Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n))),
        Nil{}, q1, aw, [El.Arg{q2, Pr.T.u32(U32{bw})}], hq1)
      +sub = Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Pr.T.nat(32n), Pr.T.word(32n, aw), Pr.T.word(32n, bw))
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.ucmp(), Nil{}, [El.Arg{q1, Pr.T.u32(U32{aw})}, El.Arg{q2, Pr.T.u32(U32{bw})}]),
        El.Eval.walk(Mc.Pt.m_u32(Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n))), [Pr.T.word(32n, aw)], [El.Arg{q2, Pr.T.u32(U32{bw})}]),
        Some{Some{sub}}, hw2a,
        e.walk.m_u32(Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n)), [Pr.T.word(32n, aw)], q2, bw, Nil{}, hq2))
      e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ucmp()}, Pr.T.u32(U32{aw})}, Pr.T.u32(U32{bw})},
        sub, Pr.T.cmp(Word.cmp(32n, aw, bw)),
        e.call2.step(ds, Pr.K.ucmp(), Pr.B.ucmp(), q1, q2, Pr.T.u32(U32{aw}), Pr.T.u32(U32{bw}), sub,
          hucmp, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.u32(U32{aw}), hq1, e.val.u32(ds, U32{aw})),
          e.arg_ok.live(ds, q2, Pr.T.u32(U32{bw}), hq2, e.val.u32(ds, U32{bw})), hw2),
        e.steps.of_steps(ds, sub, Pr.T.cmp(Word.cmp(32n, aw, bw)), ev.word_cmp(ds, 32n, aw, bw, hbcmp, hfin, hwcmp)))

def ev.u32_is_eq(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +q2: Bk.Quan, +a: U32, +b: U32,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hbcmp: e.DefBody(ds, Pr.K.bcmp(), Pr.B.bcmp()),
  +hfin: e.DefBody(ds, Pr.K.wcmpf(), Pr.B.wcmpf()),
  +hwcmp: e.DefBody(ds, Pr.K.wcmp(), Pr.B.wcmp()),
  +hucmp: e.DefBody(ds, Pr.K.ucmp(), Pr.B.ucmp()),
  +hceq: e.DefBody(ds, Pr.K.ceq(), Pr.B.ceq()),
  +hueq: e.DefBody(ds, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq()))) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ueq()}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_eq(a, b))):
  +body = Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq())
  +hw1 = e.walk.lam(Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))),
    Nil{}, q1, Pr.T.u32(a), Nil{}, hq1)
  +hw2a = e.walk.lam(Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))),
    Nil{}, q1, Pr.T.u32(a), [El.Arg{q2, Pr.T.u32(b)}], hq1)
  +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Pr.T.u32(a), Pr.T.u32(b))
  +c = U32.cmp(a, b)
  +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(body, Nil{}, [El.Arg{q1, Pr.T.u32(a)}, El.Arg{q2, Pr.T.u32(b)}]),
    El.Eval.walk(Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), [Pr.T.u32(a)], [El.Arg{q2, Pr.T.u32(b)}]),
    Some{Some{Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), sub)}}, hw2a,
    e.walk.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n))), [Pr.T.u32(a)], q2, Pr.T.u32(b), Nil{}, hq2))
  e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ueq()}, Pr.T.u32(a)}, Pr.T.u32(b)},
    Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), sub), Pr.T.bool(Cmp.is_eq(c)),
    e.call2.step(ds, Pr.K.ueq(), body, q1, q2, Pr.T.u32(a), Pr.T.u32(b), Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), sub),
      hueq, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.u32(a), hq1, e.val.u32(ds, a)),
      e.arg_ok.live(ds, q2, Pr.T.u32(b), hq2, e.val.u32(ds, b)), hw2),
    e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_eq(c)),
      e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.ceq()), sub, Pr.T.cmp(c), {==}, e.val.ref_waits(ds, Pr.K.ceq(), Pr.B.ceq(), hceq, {==}),
        e.steps.of_steps(ds, sub, Pr.T.cmp(c), ev.u32_cmp(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, hbcmp, hfin, hwcmp, hucmp))),
      e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_eq(c)), ev.cmp_is_eq(ds, c, hceq))))

def ev.u32_inc(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: U32,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hwinc: e.DefBody(ds, Pr.K.winc(), Pr.B.winc()),
  +huinc: e.DefBody(ds, Pr.K.uinc(), Mc.Pt.u32_un(Pr.K.winc()))) ->
  Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.uinc()}, Pr.T.u32(a)}, Pr.T.u32(U32.inc(a))):
  match a:
    case U32{+w}:
      +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.winc()), Pr.T.nat(32n), Pr.T.word(32n, w))
      +hw = e.walk.m_u32(Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.winc()), Mc.Pt.nat(32n), Mc.Pt.v(0n))), Nil{}, q, w, Nil{}, hq)
      e.steps.step_then(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.uinc()}, Pr.T.u32(U32{w})},
        Mc.Pt.c1(Mc.Img.name.u32(), sub), Pr.T.u32(U32{Word.inc(32n, w)}),
        e.call1.step(ds, Pr.K.uinc(), Mc.Pt.u32_un(Pr.K.winc()), q, Pr.T.u32(U32{w}), Mc.Pt.c1(Mc.Img.name.u32(), sub),
          huinc, {==}, e.arg_ok.live(ds, q, Pr.T.u32(U32{w}), hq, e.val.u32(ds, U32{w})), hw),
        e.steps0.c1(ds, Mc.Img.name.u32(), sub, Pr.T.word(32n, Word.inc(32n, w)),
          e.steps.of_steps(ds, sub, Pr.T.word(32n, Word.inc(32n, w)), ev.word_inc(ds, 32n, w, hwinc))))

def ev.u32_shl(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: U32,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hp: e.DefBody(ds, Pr.K.wshlp(), Pr.B.wshlp()),
  +hs: e.DefBody(ds, Pr.K.wshl(), Pr.B.wshl()),
  +hu: e.DefBody(ds, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl()))) ->
  Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.ushl()}, Pr.T.u32(a)}, Pr.T.u32(U32.shl(a))):
  match a:
    case U32{+w}:
      +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshl()), Pr.T.nat(32n), Pr.T.word(32n, w))
      +hw = e.walk.m_u32(Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshl()), Mc.Pt.nat(32n), Mc.Pt.v(0n))), Nil{}, q, w, Nil{}, hq)
      e.steps.step_then(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.ushl()}, Pr.T.u32(U32{w})},
        Mc.Pt.c1(Mc.Img.name.u32(), sub), Pr.T.u32(U32{Word.shl(32n, w)}),
        e.call1.step(ds, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl()), q, Pr.T.u32(U32{w}), Mc.Pt.c1(Mc.Img.name.u32(), sub),
          hu, {==}, e.arg_ok.live(ds, q, Pr.T.u32(U32{w}), hq, e.val.u32(ds, U32{w})), hw),
        e.steps0.c1(ds, Mc.Img.name.u32(), sub, Pr.T.word(32n, Word.shl(32n, w)),
          e.steps.of_steps(ds, sub, Pr.T.word(32n, Word.shl(32n, w)), ev.word_shl(ds, 32n, w, hp, hs))))

def ev.u32_shr(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: U32,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hp: e.DefBody(ds, Pr.K.wshrp(), Pr.B.wshrp()),
  +hs: e.DefBody(ds, Pr.K.wshr(), Pr.B.wshr()),
  +hu: e.DefBody(ds, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr()))) ->
  Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.ushr()}, Pr.T.u32(a)}, Pr.T.u32(U32.shr(a))):
  match a:
    case U32{+w}:
      +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshr()), Pr.T.nat(32n), Pr.T.word(32n, w))
      +hw = e.walk.m_u32(Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.wshr()), Mc.Pt.nat(32n), Mc.Pt.v(0n))), Nil{}, q, w, Nil{}, hq)
      e.steps.step_then(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.ushr()}, Pr.T.u32(U32{w})},
        Mc.Pt.c1(Mc.Img.name.u32(), sub), Pr.T.u32(U32{Word.shr(32n, w)}),
        e.call1.step(ds, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr()), q, Pr.T.u32(U32{w}), Mc.Pt.c1(Mc.Img.name.u32(), sub),
          hu, {==}, e.arg_ok.live(ds, q, Pr.T.u32(U32{w}), hq, e.val.u32(ds, U32{w})), hw),
        e.steps0.c1(ds, Mc.Img.name.u32(), sub, Pr.T.word(32n, Word.shr(32n, w)),
          e.steps.of_steps(ds, sub, Pr.T.word(32n, Word.shr(32n, w)), ev.word_shr(ds, 32n, w, hp, hs))))

def ev.u32_from_nat(+ds: List<&2, Bk.Def>, +n: Nat, +q: Bk.Quan,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hwinc: e.DefBody(ds, Pr.K.winc(), Pr.B.winc()),
  +huinc: e.DefBody(ds, Pr.K.uinc(), Mc.Pt.u32_un(Pr.K.winc())),
  +hl0: e.DefBody(ds, Pr.K.ulit0(), Pr.B.ulit0()),
  +hfn: e.DefBody(ds, Pr.K.ufnat(), Pr.B.ufnat())) ->
  Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.ufnat()}, Pr.T.nat(n)}, Pr.T.u32(U32.from_nat(n))):
  match n:
    case 0n:
      +hw = e.walk.m_nat.z(Mc.Pt.r(Pr.K.ulit0()),
        Mc.Pt.app(Mc.Pt.r(Pr.K.uinc()), Mc.Pt.app(Mc.Pt.r(Pr.K.ufnat()), Mc.Pt.v(0n))), Nil{}, q, Nil{}, hq)
      e.steps.step_then(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.ufnat()}, Pr.T.nat(0n)},
        Mc.Pt.r(Pr.K.ulit0()), Pr.T.u32(0),
        e.call1.step(ds, Pr.K.ufnat(), Pr.B.ufnat(), q, Pr.T.nat(0n), Mc.Pt.r(Pr.K.ulit0()),
          hfn, {==}, e.arg_ok.live(ds, q, Pr.T.nat(0n), hq, e.val.nat(ds, 0n)), hw),
        e.steps0.step(ds, Mc.Pt.r(Pr.K.ulit0()), Pr.T.u32(0),
          e.call0.step(ds, Pr.K.ulit0(), Pr.B.ulit0(), Pr.T.u32(0), hl0, {==})))
    case 1n+p:
      +hw = e.walk.m_nat.s(Mc.Pt.r(Pr.K.ulit0()),
        Mc.Pt.app(Mc.Pt.r(Pr.K.uinc()), Mc.Pt.app(Mc.Pt.r(Pr.K.ufnat()), Mc.Pt.v(0n))), Nil{}, q, p, Nil{}, hq)
      +sub = Mc.Pt.app(Mc.Pt.r(Pr.K.ufnat()), Pr.T.nat(p))
      +u = U32.from_nat(p)
      e.steps.step_then(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.ufnat()}, Pr.T.nat(1n+p)},
        Mc.Pt.app(Mc.Pt.r(Pr.K.uinc()), sub), Pr.T.u32(U32.inc(u)),
        e.call1.step(ds, Pr.K.ufnat(), Pr.B.ufnat(), q, Pr.T.nat(1n+p), Mc.Pt.app(Mc.Pt.r(Pr.K.uinc()), sub),
          hfn, {==}, e.arg_ok.live(ds, q, Pr.T.nat(1n+p), hq, e.val.nat(ds, 1n+p)), hw),
        e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.uinc()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.uinc()), Pr.T.u32(u)), Pr.T.u32(U32.inc(u)),
          e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.uinc()), sub, Pr.T.u32(u), {==},
            e.val.ref_waits(ds, Pr.K.uinc(), Mc.Pt.u32_un(Pr.K.winc()), huinc, {==}),
            e.steps.of_steps(ds, sub, Pr.T.u32(u), ev.u32_from_nat(ds, p, Bk.Quan.Q1{}, {==}, hwinc, huinc, hl0, hfn))),
          e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.uinc()), Pr.T.u32(u)), Pr.T.u32(U32.inc(u)),
            ev.u32_inc(ds, Bk.Quan.Q1{}, u, {==}, hwinc, huinc))))

# Laws 6..16: All 11 Unary Primitives
# -----------------------------------

def Pr.eval.u32_inc(ds, k, q, a, hq, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.winc(), Pr.B.winc()), Pr.HasDef(ds, Pr.K.uinc(), Mc.Pt.u32_un(Pr.K.winc())),
    Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.inc(a))), r1, d1 => d2 =>
      p.eq_bang(List<&2, Word(8n)>, k, Pr.K.uinc(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.inc(a))), ek)(ek2 =>
        e.has_def_elim(ds, Pr.K.winc(), Pr.B.winc(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.inc(a))), d1, hwinc =>
          e.has_def_elim(ds, Pr.K.uinc(), Mc.Pt.u32_un(Pr.K.winc()), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.inc(a))), d2, huinc => (
            %Equal.sym(List<&2, Word(8n)>, k, Pr.K.uinc(), ek2) : Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(U32.inc(a)))
            ev.u32_inc(ds, q, a, hq, hwinc, huinc))))))

def Pr.eval.u32_shl(ds, k, q, a, hq, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.wshlp(), Pr.B.wshlp()), Pr.HasDef(ds, Pr.K.wshl(), Pr.B.wshl()) & Pr.HasDef(ds, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl())),
    Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.shl(a))), r1, d1 => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.wshl(), Pr.B.wshl()), Pr.HasDef(ds, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl())),
        Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.shl(a))), r2, d2 => d3 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.ushl(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.shl(a))), ek)(ek2 =>
            e.has_def_elim(ds, Pr.K.wshlp(), Pr.B.wshlp(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.shl(a))), d1, hp =>
              e.has_def_elim(ds, Pr.K.wshl(), Pr.B.wshl(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.shl(a))), d2, hs =>
                e.has_def_elim(ds, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl()), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.shl(a))), d3, hu => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.ushl(), ek2) : Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(U32.shl(a)))
                  ev.u32_shl(ds, q, a, hq, hp, hs, hu))))))))

def Pr.eval.u32_shr(ds, k, q, a, hq, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.wshrp(), Pr.B.wshrp()), Pr.HasDef(ds, Pr.K.wshr(), Pr.B.wshr()) & Pr.HasDef(ds, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr())),
    Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.shr(a))), r1, d1 => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.wshr(), Pr.B.wshr()), Pr.HasDef(ds, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr())),
        Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.shr(a))), r2, d2 => d3 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.ushr(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.shr(a))), ek)(ek2 =>
            e.has_def_elim(ds, Pr.K.wshrp(), Pr.B.wshrp(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.shr(a))), d1, hp =>
              e.has_def_elim(ds, Pr.K.wshr(), Pr.B.wshr(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.shr(a))), d2, hs =>
                e.has_def_elim(ds, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr()), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.shr(a))), d3, hu => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.ushr(), ek2) : Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(U32.shr(a)))
                  ev.u32_shr(ds, q, a, hq, hp, hs, hu))))))))

def ev.u32_not(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: U32,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hnot: e.DefBody(ds, Pr.K.bnot(), Pr.B.bnot()),
  +hwnot: e.DefBody(ds, Pr.K.wnot(), Pr.B.wnot()),
  +hunot: e.DefBody(ds, Pr.K.unot(), Mc.Pt.u32_un(Pr.K.wnot()))) ->
  Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.unot()}, Pr.T.u32(a)}, Pr.T.u32(U32.not(a))):
  match a:
    case U32{+w}:
      +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.wnot()), Pr.T.nat(32n), Pr.T.word(32n, w))
      +hw = e.walk.m_u32(Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.wnot()), Mc.Pt.nat(32n), Mc.Pt.v(0n))), Nil{}, q, w, Nil{}, hq)
      e.steps.step_then(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.unot()}, Pr.T.u32(U32{w})},
        Mc.Pt.c1(Mc.Img.name.u32(), sub), Pr.T.u32(U32{Word.not(32n, w)}),
        e.call1.step(ds, Pr.K.unot(), Mc.Pt.u32_un(Pr.K.wnot()), q, Pr.T.u32(U32{w}), Mc.Pt.c1(Mc.Img.name.u32(), sub),
          hunot, {==}, e.arg_ok.live(ds, q, Pr.T.u32(U32{w}), hq, e.val.u32(ds, U32{w})), hw),
        e.steps0.c1(ds, Mc.Img.name.u32(), sub, Pr.T.word(32n, Word.not(32n, w)),
          e.steps.of_steps(ds, sub, Pr.T.word(32n, Word.not(32n, w)), ev.word_not(ds, 32n, w, hnot, hwnot))))

def Pr.eval.u32_not(ds, k, q, a, hq, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.bnot(), Pr.B.bnot()), Pr.HasDef(ds, Pr.K.wnot(), Pr.B.wnot()) & Pr.HasDef(ds, Pr.K.unot(), Mc.Pt.u32_un(Pr.K.wnot())),
    Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.not(a))), r1, d1 => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.wnot(), Pr.B.wnot()), Pr.HasDef(ds, Pr.K.unot(), Mc.Pt.u32_un(Pr.K.wnot())),
        Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.not(a))), r2, d2 => d3 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.unot(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.not(a))), ek)(ek2 =>
            e.has_def_elim(ds, Pr.K.bnot(), Pr.B.bnot(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.not(a))), d1, hnot =>
              e.has_def_elim(ds, Pr.K.wnot(), Pr.B.wnot(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.not(a))), d2, hwnot =>
                e.has_def_elim(ds, Pr.K.unot(), Mc.Pt.u32_un(Pr.K.wnot()), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(U32.not(a))), d3, hunot => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.unot(), ek2) : Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(U32.not(a)))
                  ev.u32_not(ds, q, a, hq, hnot, hwnot, hunot))))))))

def e.ok_wcmp_elim(-ds: List<&2, Bk.Def>, -G: Type, ok: Pr.Ok.wcmp(ds),
  f: @+hbcmp: e.DefBody(ds, Pr.K.bcmp(), Pr.B.bcmp()) -> @+hfin: e.DefBody(ds, Pr.K.wcmpf(), Pr.B.wcmpf()) -> @+hwcmp: e.DefBody(ds, Pr.K.wcmp(), Pr.B.wcmp()) -> G) -> G:
  (d1, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.wcmpf(), Pr.B.wcmpf()), Pr.HasDef(ds, Pr.K.wcmp(), Pr.B.wcmp()), G, r1, d2 => d3 =>
    e.has_def_elim(ds, Pr.K.bcmp(), Pr.B.bcmp(), G, d1, h1 =>
      e.has_def_elim(ds, Pr.K.wcmpf(), Pr.B.wcmpf(), G, d2, h2 =>
        e.has_def_elim(ds, Pr.K.wcmp(), Pr.B.wcmp(), G, d3, h3 => f(h1, h2, h3)))))

def e.ok_ucmp_elim(-ds: List<&2, Bk.Def>, -G: Type, ok: Pr.Ok.ucmp(ds),
  f: @+hbcmp: e.DefBody(ds, Pr.K.bcmp(), Pr.B.bcmp()) -> @+hfin: e.DefBody(ds, Pr.K.wcmpf(), Pr.B.wcmpf()) ->
     @+hwcmp: e.DefBody(ds, Pr.K.wcmp(), Pr.B.wcmp()) -> @+hucmp: e.DefBody(ds, Pr.K.ucmp(), Pr.B.ucmp()) -> G) -> G:
  (ow, du) = ok
  e.ok_wcmp_elim(ds, G, ow, h1 => h2 => h3 =>
    e.has_def_elim(ds, Pr.K.ucmp(), Pr.B.ucmp(), G, du, h4 => f(h1, h2, h3, h4)))

def Pr.eval.u32_is_zero(ds, k, q, a, hq, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()) & Pr.HasDef(ds, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq())) &
    Pr.HasDef(ds, Pr.K.ulit0(), Pr.B.ulit0()) & Pr.HasDef(ds, Pr.K.uzero(), Pr.B.uzero()),
    Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.bool(U32.is_zero(a))), r1, ou => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()), Pr.HasDef(ds, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq())) &
        Pr.HasDef(ds, Pr.K.ulit0(), Pr.B.ulit0()) & Pr.HasDef(ds, Pr.K.uzero(), Pr.B.uzero()),
        Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.bool(U32.is_zero(a))), r2, dceq => r3 =>
          p.pair_elim(Pr.HasDef(ds, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq())),
            Pr.HasDef(ds, Pr.K.ulit0(), Pr.B.ulit0()) & Pr.HasDef(ds, Pr.K.uzero(), Pr.B.uzero()),
            Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.bool(U32.is_zero(a))), r3, dueq => r4 =>
              p.pair_elim(Pr.HasDef(ds, Pr.K.ulit0(), Pr.B.ulit0()), Pr.HasDef(ds, Pr.K.uzero(), Pr.B.uzero()),
                Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.bool(U32.is_zero(a))), r4, dl0 => duz =>
                  p.eq_bang(List<&2, Word(8n)>, k, Pr.K.uzero(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.bool(U32.is_zero(a))), ek)(ek2 =>
                    e.ok_ucmp_elim(ds, Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.bool(U32.is_zero(a))), ou, hbc => hf => hwc => huc =>
                      e.has_def_elim(ds, Pr.K.ceq(), Pr.B.ceq(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.bool(U32.is_zero(a))), dceq, hceq =>
                        e.has_def_elim(ds, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq()), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.bool(U32.is_zero(a))), dueq, hueq =>
                          e.has_def_elim(ds, Pr.K.ulit0(), Pr.B.ulit0(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.bool(U32.is_zero(a))), dl0, hl0 =>
                            e.has_def_elim(ds, Pr.K.uzero(), Pr.B.uzero(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.bool(U32.is_zero(a))), duz, huz => (
                              %Equal.sym(List<&2, Word(8n)>, k, Pr.K.uzero(), ek2) : Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.bool(U32.is_zero(a)))
                              +hw = e.walk.lam(Mc.Pt.app_2(Mc.Pt.r(Pr.K.ueq()), Mc.Pt.v(0n), Mc.Pt.r(Pr.K.ulit0())), Nil{}, q, Pr.T.u32(a), Nil{}, hq)
                              +ueq_a = Mc.Pt.app(Mc.Pt.r(Pr.K.ueq()), Pr.T.u32(a))
                              p.pair_elim(Pr.IsVal(ds, ueq_a), {El.Eval.vals(ds, ueq_a, True{}) == True{} : Bool},
                                Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.uzero()}, Pr.T.u32(a)}, Pr.T.bool(U32.is_zero(a))),
                                e.call1.val(ds, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq()), Bk.Quan.Q1{}, Pr.T.u32(a), hueq, {==}, e.val.u32(ds, a), {==}),
                                hv_ueq => _ =>
                                  e.steps.step_then(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.uzero()}, Pr.T.u32(a)},
                                    Mc.Pt.app(ueq_a, Mc.Pt.r(Pr.K.ulit0())), Pr.T.bool(U32.is_eq(a, 0)),
                                    e.call1.step(ds, Pr.K.uzero(), Pr.B.uzero(), q, Pr.T.u32(a), Mc.Pt.app(ueq_a, Mc.Pt.r(Pr.K.ulit0())),
                                      huz, {==}, e.arg_ok.live(ds, q, Pr.T.u32(a), hq, e.val.u32(ds, a)), hw),
                                    e.steps0.trans(ds, Mc.Pt.app(ueq_a, Mc.Pt.r(Pr.K.ulit0())), Mc.Pt.app(ueq_a, Pr.T.u32(0)), Pr.T.bool(U32.is_eq(a, 0)),
                                      e.steps0.app_x(ds, Bk.Quan.Q1{}, ueq_a, Mc.Pt.r(Pr.K.ulit0()), Pr.T.u32(0), {==}, hv_ueq,
                                        e.steps0.step(ds, Mc.Pt.r(Pr.K.ulit0()), Pr.T.u32(0), e.call0.step(ds, Pr.K.ulit0(), Pr.B.ulit0(), Pr.T.u32(0), hl0, {==}))),
                                      e.steps.of_steps(ds, Mc.Pt.app(ueq_a, Pr.T.u32(0)), Pr.T.bool(U32.is_eq(a, 0)),
                                        ev.u32_is_eq(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, 0, {==}, {==}, hbc, hf, hwc, huc, hceq, hueq))))))))))))))))

def Pr.eval.u32_from_nat(ds, k, q, n, hq, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.winc(), Pr.B.winc()), Pr.HasDef(ds, Pr.K.uinc(), Mc.Pt.u32_un(Pr.K.winc())) &
    Pr.HasDef(ds, Pr.K.ulit0(), Pr.B.ulit0()) & Pr.HasDef(ds, Pr.K.ufnat(), Pr.B.ufnat()),
    Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.u32(U32.from_nat(n))), r1, d1 => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.uinc(), Mc.Pt.u32_un(Pr.K.winc())),
        Pr.HasDef(ds, Pr.K.ulit0(), Pr.B.ulit0()) & Pr.HasDef(ds, Pr.K.ufnat(), Pr.B.ufnat()),
        Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.u32(U32.from_nat(n))), r2, d2 => r3 =>
          p.pair_elim(Pr.HasDef(ds, Pr.K.ulit0(), Pr.B.ulit0()), Pr.HasDef(ds, Pr.K.ufnat(), Pr.B.ufnat()),
            Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.u32(U32.from_nat(n))), r3, d3 => d4 =>
              p.eq_bang(List<&2, Word(8n)>, k, Pr.K.ufnat(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.u32(U32.from_nat(n))), ek)(ek2 =>
                e.has_def_elim(ds, Pr.K.winc(), Pr.B.winc(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.u32(U32.from_nat(n))), d1, hwinc =>
                  e.has_def_elim(ds, Pr.K.uinc(), Mc.Pt.u32_un(Pr.K.winc()), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.u32(U32.from_nat(n))), d2, huinc =>
                    e.has_def_elim(ds, Pr.K.ulit0(), Pr.B.ulit0(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.u32(U32.from_nat(n))), d3, hl0 =>
                      e.has_def_elim(ds, Pr.K.ufnat(), Pr.B.ufnat(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.u32(U32.from_nat(n))), d4, hfn => (
                        %Equal.sym(List<&2, Word(8n)>, k, Pr.K.ufnat(), ek2) : Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{_}, Pr.T.nat(n)}, Pr.T.u32(U32.from_nat(n)))
                        ev.u32_from_nat(ds, n, q, hq, hwinc, huinc, hl0, hfn))))))))))

def ev.u32_to_nat(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: U32,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hndbl: e.DefBody(ds, Pr.K.ndbl(), Pr.B.ndbl()),
  +hwtnat: e.DefBody(ds, Pr.K.wtnat(), Pr.B.wtnat()),
  +hutnat: e.DefBody(ds, Pr.K.utnat(), Pr.B.utnat())) ->
  Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.utnat()}, Pr.T.u32(a)}, Pr.T.nat(U32.to_nat(a))):
  match a:
    case U32{+w}:
      +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.wtnat()), Pr.T.nat(32n), Pr.T.word(32n, w))
      +hw = e.walk.m_u32(Mc.Pt.app_2(Mc.Pt.r(Pr.K.wtnat()), Mc.Pt.nat(32n), Mc.Pt.v(0n)), Nil{}, q, w, Nil{}, hq)
      e.steps.step_then(ds, Bk.Term.App{q, Bk.Term.Ref{Pr.K.utnat()}, Pr.T.u32(U32{w})},
        sub, Pr.T.nat(Word.to_nat(32n, w)),
        e.call1.step(ds, Pr.K.utnat(), Pr.B.utnat(), q, Pr.T.u32(U32{w}), sub,
          hutnat, {==}, e.arg_ok.live(ds, q, Pr.T.u32(U32{w}), hq, e.val.u32(ds, U32{w})), hw),
        e.steps.of_steps(ds, sub, Pr.T.nat(Word.to_nat(32n, w)),
          ev.word_to_nat(ds, 32n, w, Bk.Quan.Q1{}, Bk.Quan.Q1{}, {==}, {==}, hndbl, hwtnat)))

def Pr.eval.u32_to_nat(ds, k, q, a, hq, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.ndbl(), Pr.B.ndbl()), Pr.HasDef(ds, Pr.K.wtnat(), Pr.B.wtnat()) & Pr.HasDef(ds, Pr.K.utnat(), Pr.B.utnat()),
    Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(U32.to_nat(a))), r1, d1 => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.wtnat(), Pr.B.wtnat()), Pr.HasDef(ds, Pr.K.utnat(), Pr.B.utnat()),
        Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(U32.to_nat(a))), r2, d2 => d3 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.utnat(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(U32.to_nat(a))), ek)(ek2 =>
            e.has_def_elim(ds, Pr.K.ndbl(), Pr.B.ndbl(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(U32.to_nat(a))), d1, hndbl =>
              e.has_def_elim(ds, Pr.K.wtnat(), Pr.B.wtnat(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(U32.to_nat(a))), d2, hwtnat =>
                e.has_def_elim(ds, Pr.K.utnat(), Pr.B.utnat(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(U32.to_nat(a))), d3, hutnat => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.utnat(), ek2) : Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.nat(U32.to_nat(a)))
                  ev.u32_to_nat(ds, q, a, hq, hndbl, hwtnat, hutnat))))))))

def ev.byte_from_u32(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kwlow: List<&2, Word(8n)>, +q: Bk.Quan, +a: U32,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hwlow: e.DefBody(ds, kwlow, Mc.Pt.word_low(kwlow)),
  +hbf: e.DefBody(ds, k, Mc.Pt.byte_from_u32(kwlow))) ->
  Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.byte(Sd.Byte.from_u32(a))):
  match a:
    case U32{+w}:
      +sub = Mc.Pt.app_3(Mc.Pt.r(kwlow), Pr.T.nat(8n), Pr.T.nat(24n), Pr.T.word(32n, w))
      +hw = e.walk.m_u32(Mc.Pt.app_3(Mc.Pt.r(kwlow), Mc.Pt.nat(8n), Mc.Pt.nat(24n), Mc.Pt.v(0n)), Nil{}, q, w, Nil{}, hq)
      e.steps.step_then(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(U32{w})},
        sub, Pr.T.word(8n, Sd.Word.low(8n, 24n, w)),
        e.call1.step(ds, k, Mc.Pt.byte_from_u32(kwlow), q, Pr.T.u32(U32{w}), sub,
          hbf, {==}, e.arg_ok.live(ds, q, Pr.T.u32(U32{w}), hq, e.val.u32(ds, U32{w})), hw),
        e.steps.of_steps(ds, sub, Pr.T.word(8n, Sd.Word.low(8n, 24n, w)), ev.word_low(ds, kwlow, 8n, 24n, w, hwlow)))

def e.list_byte_bang(-P: List<&2, Word(8n)> -> Type, xs: List<&2, Word(8n)>, f: @+ys: List<&2, Word(8n)> -> P(ys)) -> P(xs):
  match xs:
    case Nil{}:
      f(Nil{})
    case Con{+b, rest}:
      e.list_byte_bang(ys => P(Con{b, ys}), rest, ys => f(Con{b, ys}))

def Pr.eval.byte_from_u32(ds, k, q, a, hq, ok):
  (kwlow, r1) = ok
  e.list_byte_bang(kl => (Pr.HasDef(ds, kl, Mc.Pt.word_low(kl)) & Pr.HasDef(ds, k, Mc.Pt.byte_from_u32(kl))) ->
    Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.byte(Sd.Byte.from_u32(a))), kwlow, kl => pair =>
      p.pair_elim(Pr.HasDef(ds, kl, Mc.Pt.word_low(kl)), Pr.HasDef(ds, k, Mc.Pt.byte_from_u32(kl)),
        Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.byte(Sd.Byte.from_u32(a))), pair, d1 => d2 =>
          e.has_def_elim(ds, kl, Mc.Pt.word_low(kl), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.byte(Sd.Byte.from_u32(a))), d1, hwlow =>
            e.has_def_elim(ds, k, Mc.Pt.byte_from_u32(kl), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.byte(Sd.Byte.from_u32(a))), d2, hbf =>
              ev.byte_from_u32(ds, k, kl, q, a, hq, hwlow, hbf)))))(r1)

def Pr.eval.byte_to_u32(ds, k, q, b, hq, ok):
  (kwpad, r1) = ok
  e.list_byte_bang(kp => (Pr.HasDef(ds, Pr.K.wzero(), Pr.B.wzero()) & Pr.HasDef(ds, kp, Mc.Pt.word_pad(kp, Pr.K.wzero())) &
    Pr.HasDef(ds, k, Mc.Pt.byte_to_u32(kp))) ->
    Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.byte(b)}, Pr.T.u32(Sd.Byte.to_u32(b))), kwpad, kp => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.wzero(), Pr.B.wzero()), Pr.HasDef(ds, kp, Mc.Pt.word_pad(kp, Pr.K.wzero())) & Pr.HasDef(ds, k, Mc.Pt.byte_to_u32(kp)),
        Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.byte(b)}, Pr.T.u32(Sd.Byte.to_u32(b))), r2, d0 => r3 =>
          p.pair_elim(Pr.HasDef(ds, kp, Mc.Pt.word_pad(kp, Pr.K.wzero())), Pr.HasDef(ds, k, Mc.Pt.byte_to_u32(kp)),
            Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.byte(b)}, Pr.T.u32(Sd.Byte.to_u32(b))), r3, d1 => d2 =>
              e.has_def_elim(ds, Pr.K.wzero(), Pr.B.wzero(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.byte(b)}, Pr.T.u32(Sd.Byte.to_u32(b))), d0, hwz =>
                e.has_def_elim(ds, kp, Mc.Pt.word_pad(kp, Pr.K.wzero()), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.byte(b)}, Pr.T.u32(Sd.Byte.to_u32(b))), d1, hwp =>
                  e.has_def_elim(ds, k, Mc.Pt.byte_to_u32(kp), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.byte(b)}, Pr.T.u32(Sd.Byte.to_u32(b))), d2, hbt => (
                    +sub = Mc.Pt.app_3(Mc.Pt.r(kp), Pr.T.nat(8n), Pr.T.nat(24n), Pr.T.byte(b))
                    +hw = e.walk.lam(Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.app_3(Mc.Pt.r(kp), Mc.Pt.nat(8n), Mc.Pt.nat(24n), Mc.Pt.v(0n))), Nil{}, q, Pr.T.byte(b), Nil{}, hq)
                    e.steps.step_then(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.byte(b)},
                      Mc.Pt.c1(Mc.Img.name.u32(), sub), Pr.T.u32(Sd.Byte.to_u32(b)),
                      e.call1.step(ds, k, Mc.Pt.byte_to_u32(kp), q, Pr.T.byte(b), Mc.Pt.c1(Mc.Img.name.u32(), sub),
                        hbt, {==}, e.arg_ok.live(ds, q, Pr.T.byte(b), hq, e.val.byte(ds, b)), hw),
                      e.steps0.c1(ds, Mc.Img.name.u32(), sub, Pr.T.word(32n, Sd.Word.pad(8n, 24n, b)),
                        e.steps.of_steps(ds, sub, Pr.T.word(32n, Sd.Word.pad(8n, 24n, b)), ev.word_pad(ds, kp, 8n, 24n, b, hwz, hwp)))))))))))(r1)

def Pr.eval.nat_double(ds, k, q, n, hq, ok):
  (ek, d1) = ok
  p.eq_bang(List<&2, Word(8n)>, k, Pr.K.ndbl(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.nat(Nat.double(n))), ek)(ek2 =>
    e.has_def_elim(ds, Pr.K.ndbl(), Pr.B.ndbl(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.nat(Nat.double(n))), d1, hb => (
      %Equal.sym(List<&2, Word(8n)>, k, Pr.K.ndbl(), ek2) : Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{_}, Pr.T.nat(n)}, Pr.T.nat(Nat.double(n)))
      ev.nat_double(ds, n, q, hq, hb))))

def Pr.eval.bool_not(ds, k, q, b, hq, ok):
  (ek, d1) = ok
  p.eq_bang(List<&2, Word(8n)>, k, Pr.K.bnot(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.bool(b)}, Pr.T.bool(Bool.not(b))), ek)(ek2 =>
    e.has_def_elim(ds, Pr.K.bnot(), Pr.B.bnot(), Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{k}, Pr.T.bool(b)}, Pr.T.bool(Bool.not(b))), d1, hb => (
      %Equal.sym(List<&2, Word(8n)>, k, Pr.K.bnot(), ek2) : Pr.Steps(ds, Bk.Term.App{q, Bk.Term.Ref{_}, Pr.T.bool(b)}, Pr.T.bool(Bool.not(b)))
      ev.bool_not(ds, q, b, hq, hb))))


# =============================================================================
# Section 5a: Binary U32 & Byte primitives (Laws 17..31)
# =============================================================================

# Bool.full_add, Bool.pick, Word.adc.group, Word.add/sub/and/or
# -------------------------------------------------------------

def e.T.bool_pair(p: Bool & Bool) -> Bk.Term:
  (s, k) = p
  Mc.Pt.c2(Pr.K.tuple(), Pr.T.bool(s), Pr.T.bool(k))

def ev.bool_full_add(+ds: List<&2, Bk.Def>, +a: Bool, +b: Bool, +c: Bool,
  +hnot: e.DefBody(ds, Pr.K.bnot(), Pr.B.bnot()),
  +hand: e.DefBody(ds, Pr.K.band(), Pr.B.band()),
  +hor: e.DefBody(ds, Pr.K.bor(), Pr.B.bor()),
  +hxor: e.DefBody(ds, Pr.K.bxor(), Pr.B.bxor()),
  +hfa: e.DefBody(ds, Pr.K.bfa(), Pr.B.bfa())) ->
  Pr.Steps(ds, Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.app(Mc.Pt.r(Pr.K.bfa()), Pr.T.bool(a)), Pr.T.bool(b)), Pr.T.bool(c)),
    e.T.bool_pair(Bool.full_add(a, b, c))):
  match a:
    case False{}:
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>,
        El.Eval.walk(Pr.B.bfa(), Nil{}, [El.Arg{Bk.Quan.Q1{}, Pr.T.bool(False{})}, El.Arg{Bk.Quan.Q2{}, Pr.T.bool(b)}]),
        El.Eval.walk(Mc.Pt.lam2(Mc.Pt.c2(Pr.K.tuple(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Mc.Pt.v(1n), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), [Pr.T.bool(b)], Nil{}),
        Some{None{}},
        e.walk.lam2(Mc.Pt.lam2(Mc.Pt.c2(Pr.K.tuple(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Mc.Pt.v(1n), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), Mc.Pt.v(1n), Mc.Pt.v(0n)))),
          Nil{}, Bk.Quan.Q2{}, Pr.T.bool(b), Nil{}, {==}, e.data.bool(b)), {==})
      +sx = Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Pr.T.bool(b), Pr.T.bool(c))
      +sa = Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), Pr.T.bool(b), Pr.T.bool(c))
      +hw3 = Equal.trans(Maybe<Maybe<Bk.Term>>,
        El.Eval.walk(Pr.B.bfa(), Nil{}, [El.Arg{Bk.Quan.Q1{}, Pr.T.bool(False{})}, El.Arg{Bk.Quan.Q2{}, Pr.T.bool(b)}, El.Arg{Bk.Quan.Q2{}, Pr.T.bool(c)}]),
        El.Eval.walk(Mc.Pt.lam2(Mc.Pt.c2(Pr.K.tuple(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Mc.Pt.v(1n), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), Mc.Pt.v(1n), Mc.Pt.v(0n)))),
          [Pr.T.bool(b)], [El.Arg{Bk.Quan.Q2{}, Pr.T.bool(c)}]),
        Some{Some{Mc.Pt.c2(Pr.K.tuple(), sx, sa)}},
        e.walk.lam2(Mc.Pt.lam2(Mc.Pt.c2(Pr.K.tuple(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Mc.Pt.v(1n), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), Mc.Pt.v(1n), Mc.Pt.v(0n)))),
          Nil{}, Bk.Quan.Q2{}, Pr.T.bool(b), [El.Arg{Bk.Quan.Q2{}, Pr.T.bool(c)}], {==}, e.data.bool(b)),
        e.walk.lam2(Mc.Pt.c2(Pr.K.tuple(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Mc.Pt.v(1n), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), Mc.Pt.v(1n), Mc.Pt.v(0n))),
          [Pr.T.bool(b)], Bk.Quan.Q2{}, Pr.T.bool(c), Nil{}, {==}, e.data.bool(c)))
      e.steps.step_then(ds, Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.app(Mc.Pt.r(Pr.K.bfa()), Pr.T.bool(False{})), Pr.T.bool(b)), Pr.T.bool(c)),
        Mc.Pt.c2(Pr.K.tuple(), sx, sa), Mc.Pt.c2(Pr.K.tuple(), Pr.T.bool(Bool.xor(b, c)), Pr.T.bool(Bool.and(b, c))),
        e.call3.step(ds, Pr.K.bfa(), Pr.B.bfa(), Bk.Quan.Q1{}, Bk.Quan.Q2{}, Bk.Quan.Q2{},
          Pr.T.bool(False{}), Pr.T.bool(b), Pr.T.bool(c), Mc.Pt.c2(Pr.K.tuple(), sx, sa),
          hfa, {==}, {==}, hw2, e.val.bool(ds, False{}), e.val.bool(ds, b), e.val.bool(ds, c), hw3),
        e.steps0.c2(ds, Pr.K.tuple(), sx, Pr.T.bool(Bool.xor(b, c)), sa, Pr.T.bool(Bool.and(b, c)),
          e.steps.of_steps(ds, sx, Pr.T.bool(Bool.xor(b, c)), ev.bool_xor(ds, b, c, hnot, hxor)),
          e.val.bool(ds, Bool.xor(b, c)),
          e.steps.of_steps(ds, sa, Pr.T.bool(Bool.and(b, c)), ev.bool_and(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, b, c, {==}, {==}, hand))))
    case True{}:
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>,
        El.Eval.walk(Pr.B.bfa(), Nil{}, [El.Arg{Bk.Quan.Q1{}, Pr.T.bool(True{})}, El.Arg{Bk.Quan.Q2{}, Pr.T.bool(b)}]),
        El.Eval.walk(Mc.Pt.lam2(Mc.Pt.c2(Pr.K.tuple(), Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Mc.Pt.v(1n), Mc.Pt.v(0n))), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bor()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), [Pr.T.bool(b)], Nil{}),
        Some{None{}},
        e.walk.lam2(Mc.Pt.lam2(Mc.Pt.c2(Pr.K.tuple(), Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Mc.Pt.v(1n), Mc.Pt.v(0n))), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bor()), Mc.Pt.v(1n), Mc.Pt.v(0n)))),
          Nil{}, Bk.Quan.Q2{}, Pr.T.bool(b), Nil{}, {==}, e.data.bool(b)), {==})
      +sx = Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Pr.T.bool(b), Pr.T.bool(c))
      +snx = Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), sx)
      +so = Mc.Pt.app_2(Mc.Pt.r(Pr.K.bor()), Pr.T.bool(b), Pr.T.bool(c))
      +hw3 = Equal.trans(Maybe<Maybe<Bk.Term>>,
        El.Eval.walk(Pr.B.bfa(), Nil{}, [El.Arg{Bk.Quan.Q1{}, Pr.T.bool(True{})}, El.Arg{Bk.Quan.Q2{}, Pr.T.bool(b)}, El.Arg{Bk.Quan.Q2{}, Pr.T.bool(c)}]),
        El.Eval.walk(Mc.Pt.lam2(Mc.Pt.c2(Pr.K.tuple(), Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Mc.Pt.v(1n), Mc.Pt.v(0n))), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bor()), Mc.Pt.v(1n), Mc.Pt.v(0n)))),
          [Pr.T.bool(b)], [El.Arg{Bk.Quan.Q2{}, Pr.T.bool(c)}]),
        Some{Some{Mc.Pt.c2(Pr.K.tuple(), snx, so)}},
        e.walk.lam2(Mc.Pt.lam2(Mc.Pt.c2(Pr.K.tuple(), Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Mc.Pt.v(1n), Mc.Pt.v(0n))), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bor()), Mc.Pt.v(1n), Mc.Pt.v(0n)))),
          Nil{}, Bk.Quan.Q2{}, Pr.T.bool(b), [El.Arg{Bk.Quan.Q2{}, Pr.T.bool(c)}], {==}, e.data.bool(b)),
        e.walk.lam2(Mc.Pt.c2(Pr.K.tuple(), Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bxor()), Mc.Pt.v(1n), Mc.Pt.v(0n))), Mc.Pt.app_2(Mc.Pt.r(Pr.K.bor()), Mc.Pt.v(1n), Mc.Pt.v(0n))),
          [Pr.T.bool(b)], Bk.Quan.Q2{}, Pr.T.bool(c), Nil{}, {==}, e.data.bool(c)))
      e.steps.step_then(ds, Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.app(Mc.Pt.r(Pr.K.bfa()), Pr.T.bool(True{})), Pr.T.bool(b)), Pr.T.bool(c)),
        Mc.Pt.c2(Pr.K.tuple(), snx, so), Mc.Pt.c2(Pr.K.tuple(), Pr.T.bool(Bool.not(Bool.xor(b, c))), Pr.T.bool(Bool.or(b, c))),
        e.call3.step(ds, Pr.K.bfa(), Pr.B.bfa(), Bk.Quan.Q1{}, Bk.Quan.Q2{}, Bk.Quan.Q2{},
          Pr.T.bool(True{}), Pr.T.bool(b), Pr.T.bool(c), Mc.Pt.c2(Pr.K.tuple(), snx, so),
          hfa, {==}, {==}, hw2, e.val.bool(ds, True{}), e.val.bool(ds, b), e.val.bool(ds, c), hw3),
        e.steps0.c2(ds, Pr.K.tuple(), snx, Pr.T.bool(Bool.not(Bool.xor(b, c))), so, Pr.T.bool(Bool.or(b, c)),
          e.steps0.trans(ds, snx, Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Pr.T.bool(Bool.xor(b, c))), Pr.T.bool(Bool.not(Bool.xor(b, c))),
            e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.bnot()), sx, Pr.T.bool(Bool.xor(b, c)), {==},
              e.val.ref_waits(ds, Pr.K.bnot(), Pr.B.bnot(), hnot, {==}),
              e.steps.of_steps(ds, sx, Pr.T.bool(Bool.xor(b, c)), ev.bool_xor(ds, b, c, hnot, hxor))),
            e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Pr.T.bool(Bool.xor(b, c))), Pr.T.bool(Bool.not(Bool.xor(b, c))),
              ev.bool_not(ds, Bk.Quan.Q1{}, Bool.xor(b, c), {==}, hnot))),
          e.val.bool(ds, Bool.not(Bool.xor(b, c))),
          e.steps.of_steps(ds, so, Pr.T.bool(Bool.or(b, c)), ev.bool_or(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, b, c, {==}, {==}, hor))))

def ev.bool_pick(+ds: List<&2, Bk.Def>, +T_t: Bk.Term, +c: Bool, +x: Bk.Term, +y: Bk.Term,
  hx: Pr.IsVal(ds, x), hy: Pr.IsVal(ds, y), +hb: e.DefBody(ds, Pr.K.bpick(), Pr.B.bpick())) ->
  Pr.Steps(ds, Mc.Pt.app_3(Mc.Pt.app0(Mc.Pt.r(Pr.K.bpick()), T_t), Pr.T.bool(c), x, y), Bool.pick(Bk.Term, c, x, y)):
  match c:
    case False{}:
      e.steps.of_step(ds, Mc.Pt.app_3(Mc.Pt.app0(Mc.Pt.r(Pr.K.bpick()), T_t), Pr.T.bool(False{}), x, y), y,
        e.callN.step(ds, Bk.Quan.Q1{}, Mc.Pt.app(Mc.Pt.app0(Mc.Pt.r(Pr.K.bpick()), T_t), Pr.T.bool(False{})), x, Bk.Quan.Q1{}, y, y,
          e.call3.val(ds, Pr.K.bpick(), Pr.B.bpick(), Bk.Quan.Q0{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, T_t, Pr.T.bool(False{}), x,
            hb, {==}, {==}, {==}, Unit{}, e.val.bool(ds, False{}), hx, {==}),
          hy, e.callWalk_head(ds, Pr.K.bpick(), Pr.B.bpick(),
            [El.Arg{Bk.Quan.Q0{}, T_t}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(False{})}, El.Arg{Bk.Quan.Q1{}, x}, El.Arg{Bk.Quan.Q1{}, y}], hb)))
    case True{}:
      e.steps.of_step(ds, Mc.Pt.app_3(Mc.Pt.app0(Mc.Pt.r(Pr.K.bpick()), T_t), Pr.T.bool(True{}), x, y), x,
        e.callN.step(ds, Bk.Quan.Q1{}, Mc.Pt.app(Mc.Pt.app0(Mc.Pt.r(Pr.K.bpick()), T_t), Pr.T.bool(True{})), x, Bk.Quan.Q1{}, y, x,
          e.call3.val(ds, Pr.K.bpick(), Pr.B.bpick(), Bk.Quan.Q0{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, T_t, Pr.T.bool(True{}), x,
            hb, {==}, {==}, {==}, Unit{}, e.val.bool(ds, True{}), hx, {==}),
          hy, e.callWalk_head(ds, Pr.K.bpick(), Pr.B.bpick(),
            [El.Arg{Bk.Quan.Q0{}, T_t}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(True{})}, El.Arg{Bk.Quan.Q1{}, x}, El.Arg{Bk.Quan.Q1{}, y}], hb)))

def e.wadcg_head(+n: Bk.Term, +a: Bk.Term, +b: Bk.Term, +flag: Bk.Term, +tag: Bk.Term) -> Bk.Term:
  Mc.Pt.app_2(Mc.Pt.app_3(Mc.Pt.r(Pr.K.wadcg()), n, a, b), flag, tag)

def e.wadcg_val5(+ds: List<&2, Bk.Def>, +n: Bk.Term, +a: Bk.Term, +b: Bk.Term, +flag: Bk.Term, +tag: Bk.Term,
  +hg: e.DefBody(ds, Pr.K.wadcg(), Pr.B.wadcg()),
  hn: Pr.IsVal(ds, n), ha: Pr.IsVal(ds, a), hb: Pr.IsVal(ds, b), hf: Pr.IsVal(ds, flag), ht: Pr.IsVal(ds, tag),
  +hw5: {El.Eval.walk(Pr.B.wadcg(), Nil{}, [El.Arg{Bk.Quan.Q1{}, n}, El.Arg{Bk.Quan.Q1{}, a}, El.Arg{Bk.Quan.Q1{}, b}, El.Arg{Bk.Quan.Q1{}, flag}, El.Arg{Bk.Quan.Q1{}, tag}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  Pr.IsVal(ds, e.wadcg_head(n, a, b, flag, tag)) & {El.Eval.vals(ds, e.wadcg_head(n, a, b, flag, tag), True{}) == True{} : Bool}:
  e.callN.val(ds, Bk.Quan.Q1{}, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wadcg()), n, a, b), flag, Bk.Quan.Q1{}, tag,
    e.callN.val(ds, Bk.Quan.Q1{}, Mc.Pt.app_2(Mc.Pt.r(Pr.K.wadcg()), n, a), b, Bk.Quan.Q1{}, flag,
      e.call3.val(ds, Pr.K.wadcg(), Pr.B.wadcg(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{}, n, a, b,
        hg, {==}, {==}, {==}, hn, ha, hb, {==}),
      hf, e.callWalk_head(ds, Pr.K.wadcg(), Pr.B.wadcg(),
        [El.Arg{Bk.Quan.Q1{}, n}, El.Arg{Bk.Quan.Q1{}, a}, El.Arg{Bk.Quan.Q1{}, b}, El.Arg{Bk.Quan.Q1{}, flag}], hg)),
    ht, Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, e.wadcg_head(n, a, b, flag, tag)),
      El.Eval.walk(Pr.B.wadcg(), Nil{}, [El.Arg{Bk.Quan.Q1{}, n}, El.Arg{Bk.Quan.Q1{}, a}, El.Arg{Bk.Quan.Q1{}, b}, El.Arg{Bk.Quan.Q1{}, flag}, El.Arg{Bk.Quan.Q1{}, tag}]),
      Some{None{}},
      e.callWalk_head(ds, Pr.K.wadcg(), Pr.B.wadcg(),
        [El.Arg{Bk.Quan.Q1{}, n}, El.Arg{Bk.Quan.Q1{}, a}, El.Arg{Bk.Quan.Q1{}, b}, El.Arg{Bk.Quan.Q1{}, flag}, El.Arg{Bk.Quan.Q1{}, tag}], hg), hw5))

def e.wadcg_step6(+ds: List<&2, Bk.Def>, +n: Bk.Term, +a: Bk.Term, +b: Bk.Term, +flag: Bk.Term, +tag: Bk.Term, +arg6: Bk.Term, +r: Bk.Term,
  +hg: e.DefBody(ds, Pr.K.wadcg(), Pr.B.wadcg()),
  hn: Pr.IsVal(ds, n), ha: Pr.IsVal(ds, a), hb: Pr.IsVal(ds, b), hf: Pr.IsVal(ds, flag), ht: Pr.IsVal(ds, tag), h6: Pr.IsVal(ds, arg6),
  +hw5: {El.Eval.walk(Pr.B.wadcg(), Nil{}, [El.Arg{Bk.Quan.Q1{}, n}, El.Arg{Bk.Quan.Q1{}, a}, El.Arg{Bk.Quan.Q1{}, b}, El.Arg{Bk.Quan.Q1{}, flag}, El.Arg{Bk.Quan.Q1{}, tag}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  +hw6: {El.Eval.walk(Pr.B.wadcg(), Nil{}, [El.Arg{Bk.Quan.Q1{}, n}, El.Arg{Bk.Quan.Q1{}, a}, El.Arg{Bk.Quan.Q1{}, b}, El.Arg{Bk.Quan.Q1{}, flag}, El.Arg{Bk.Quan.Q1{}, tag}, El.Arg{Bk.Quan.Q1{}, arg6}]) == Some{Some{r}} : Maybe<Maybe<Bk.Term>>}) ->
  {El.Eval.step(ds, Mc.Pt.app(e.wadcg_head(n, a, b, flag, tag), arg6)) == Some{r} : Maybe<Bk.Term>}:
  e.callN.step(ds, Bk.Quan.Q1{}, Mc.Pt.app(Mc.Pt.app_3(Mc.Pt.r(Pr.K.wadcg()), n, a, b), flag), tag, Bk.Quan.Q1{}, arg6, r,
    e.wadcg_val5(ds, n, a, b, flag, tag, hg, hn, ha, hb, hf, ht, hw5), h6,
    Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Mc.Pt.app(e.wadcg_head(n, a, b, flag, tag), arg6)),
      El.Eval.walk(Pr.B.wadcg(), Nil{}, [El.Arg{Bk.Quan.Q1{}, n}, El.Arg{Bk.Quan.Q1{}, a}, El.Arg{Bk.Quan.Q1{}, b}, El.Arg{Bk.Quan.Q1{}, flag}, El.Arg{Bk.Quan.Q1{}, tag}, El.Arg{Bk.Quan.Q1{}, arg6}]),
      Some{Some{r}},
      e.callWalk_head(ds, Pr.K.wadcg(), Pr.B.wadcg(),
        [El.Arg{Bk.Quan.Q1{}, n}, El.Arg{Bk.Quan.Q1{}, a}, El.Arg{Bk.Quan.Q1{}, b}, El.Arg{Bk.Quan.Q1{}, flag}, El.Arg{Bk.Quan.Q1{}, tag}, El.Arg{Bk.Quan.Q1{}, arg6}], hg), hw6))

def e.wadcg_walk_s(+p: Nat, +ab: Bool, +ar: Word(p), +bb: Bool, +br: Word(p), +f: Bool, +c: Bool) ->
  {El.Eval.walk(Pr.B.wadcg(), Nil{},
    [El.Arg{Bk.Quan.Q1{}, Pr.T.nat(1n+p)}, El.Arg{Bk.Quan.Q1{}, Pr.T.word(1n+p, WCon{ab, ar})},
     El.Arg{Bk.Quan.Q1{}, Pr.T.word(1n+p, WCon{bb, br})}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(f)},
     El.Arg{Bk.Quan.Q1{}, Mc.Pt.c0(Pr.K.wadc())}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(c)}]) ==
   El.Eval.walk(
    Mc.Pt.m2(Pg.Program.name.false(),
      Mc.Pt.adc_arm(Pg.Program.name.false(), Mc.Pt.v(2n), Pr.K.wadcg(), Pr.K.wadc(), Pr.K.wadcc(), Pr.K.bfa(), Pr.K.word()),
      Pg.Program.name.true(),
      Mc.Pt.adc_arm(Pg.Program.name.true(), Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Mc.Pt.v(2n)), Pr.K.wadcg(), Pr.K.wadc(), Pr.K.wadcc(), Pr.K.bfa(), Pr.K.word())),
    [Pr.T.word(p, br), Pr.T.bool(bb), Pr.T.word(p, ar), Pr.T.bool(ab), Pr.T.nat(p),
     Pr.T.bool(c), Pr.T.bool(f), Pr.T.word(1n+p, WCon{bb, br}), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.nat(1n+p),
     Mc.Pt.c0(Pr.K.wadc()), Pr.T.bool(f), Pr.T.word(1n+p, WCon{bb, br}), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.nat(1n+p)],
    [El.Arg{Bk.Quan.Q1{}, Pr.T.bool(f)}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(c)}]) : Maybe<Maybe<Bk.Term>>}:
  +arm_f = Mc.Pt.adc_arm(Pg.Program.name.false(), Mc.Pt.v(2n), Pr.K.wadcg(), Pr.K.wadc(), Pr.K.wadcc(), Pr.K.bfa(), Pr.K.word())
  +arm_t = Mc.Pt.adc_arm(Pg.Program.name.true(), Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Mc.Pt.v(2n)), Pr.K.wadcg(), Pr.K.wadc(), Pr.K.wadcc(), Pr.K.bfa(), Pr.K.word())
  +e0 : List<&2, Bk.Term> = [Pr.T.bool(c), Pr.T.bool(f), Pr.T.word(1n+p, WCon{bb, br}), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.nat(1n+p),
    Mc.Pt.c0(Pr.K.wadc()), Pr.T.bool(f), Pr.T.word(1n+p, WCon{bb, br}), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.nat(1n+p)]
  +xs1 : List<&2, El.Arg> = [El.Arg{Bk.Quan.Q1{}, Pr.T.word(1n+p, WCon{ab, ar})}, El.Arg{Bk.Quan.Q1{}, Pr.T.word(1n+p, WCon{bb, br})}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(f)}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(c)}]
  +xs2 : List<&2, El.Arg> = [El.Arg{Bk.Quan.Q1{}, Pr.T.word(1n+p, WCon{bb, br})}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(f)}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(c)}]
  +xs3 : List<&2, El.Arg> = [El.Arg{Bk.Quan.Q1{}, Pr.T.bool(f)}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(c)}]
  +body_n = Mc.Pt.m_wcon2(Mc.Pt.m_wcon2(Mc.Pt.m2(Pg.Program.name.false(), arm_f, Pg.Program.name.true(), arm_t)))
  +h1 = e.walk.m_nat2.s(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.wnil()))))), body_n, e0, Bk.Quan.Q1{}, p, xs1, {==})
  +h2 = e.walk.m_wcon2(Mc.Pt.m_wcon2(Mc.Pt.m2(Pg.Program.name.false(), arm_f, Pg.Program.name.true(), arm_t)),
    Con{Pr.T.nat(p), e0}, Bk.Quan.Q1{}, p, ab, ar, xs2, {==})
  +h3 = e.walk.m_wcon2(Mc.Pt.m2(Pg.Program.name.false(), arm_f, Pg.Program.name.true(), arm_t),
    Con{Pr.T.word(p, ar), Con{Pr.T.bool(ab), Con{Pr.T.nat(p), e0}}}, Bk.Quan.Q1{}, p, bb, br, xs3, {==})
  Equal.trans(Maybe<Maybe<Bk.Term>>,
    El.Eval.walk(Pr.B.wadcg(), Nil{},
      [El.Arg{Bk.Quan.Q1{}, Pr.T.nat(1n+p)}, El.Arg{Bk.Quan.Q1{}, Pr.T.word(1n+p, WCon{ab, ar})},
       El.Arg{Bk.Quan.Q1{}, Pr.T.word(1n+p, WCon{bb, br})}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(f)},
       El.Arg{Bk.Quan.Q1{}, Mc.Pt.c0(Pr.K.wadc())}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(c)}]),
    El.Eval.walk(Mc.Pt.m_wcon2(Mc.Pt.m2(Pg.Program.name.false(), arm_f, Pg.Program.name.true(), arm_t)),
      Con{Pr.T.word(p, ar), Con{Pr.T.bool(ab), Con{Pr.T.nat(p), e0}}}, xs2),
    El.Eval.walk(Mc.Pt.m2(Pg.Program.name.false(), arm_f, Pg.Program.name.true(), arm_t),
      Con{Pr.T.word(p, br), Con{Pr.T.bool(bb), Con{Pr.T.word(p, ar), Con{Pr.T.bool(ab), Con{Pr.T.nat(p), e0}}}}}, xs3),
    Equal.trans(Maybe<Maybe<Bk.Term>>,
      El.Eval.walk(Pr.B.wadcg(), Nil{},
        [El.Arg{Bk.Quan.Q1{}, Pr.T.nat(1n+p)}, El.Arg{Bk.Quan.Q1{}, Pr.T.word(1n+p, WCon{ab, ar})},
         El.Arg{Bk.Quan.Q1{}, Pr.T.word(1n+p, WCon{bb, br})}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(f)},
         El.Arg{Bk.Quan.Q1{}, Mc.Pt.c0(Pr.K.wadc())}, El.Arg{Bk.Quan.Q1{}, Pr.T.bool(c)}]),
      El.Eval.walk(body_n, Con{Pr.T.nat(p), e0}, xs1),
      El.Eval.walk(Mc.Pt.m_wcon2(Mc.Pt.m2(Pg.Program.name.false(), arm_f, Pg.Program.name.true(), arm_t)),
        Con{Pr.T.word(p, ar), Con{Pr.T.bool(ab), Con{Pr.T.nat(p), e0}}}, xs2),
      h1, h2),
    h3)

def e.bool_bang(-P: Bool -> Type, b: Bool, f: @+x: Bool -> P(x)) -> P(b):
  match b:
    case False{}:
      f(False{})
    case True{}:
      f(True{})

def ev.word_adc_con.go(+ds: List<&2, Bk.Def>, +p: Nat, +ar: Word(p), +br: Word(p), +f: Bool, +s: Bool, +k: Bool,
  +hg: e.DefBody(ds, Pr.K.wadcg(), Pr.B.wadcg()),
  ih: Pr.Steps(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(f), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(k)), Pr.T.word(p, Word.adc(p, ar, br, f, k)))) ->
  Pr.Steps(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(f), Mc.Pt.c1(Pr.K.wadcc(), Mc.Pt.c0(Pr.K.wadc()))), Mc.Pt.c2(Pr.K.tuple(), Pr.T.bool(s), Pr.T.bool(k))),
    Pr.T.word(1n+p, WCon{s, Word.adc(p, ar, br, f, k)})):
  +tag = Mc.Pt.c1(Pr.K.wadcc(), Mc.Pt.c0(Pr.K.wadc()))
  +rec_t = Mc.Pt.app(e.wadcg_head(Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(f), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(k))
  +ann_t : Bk.Term = Bk.Term.Ann{rec_t, Mc.Pt.app(Mc.Pt.r(Pr.K.word()), Pr.T.nat(p))}
  e.steps.step_then(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(f), tag), Mc.Pt.c2(Pr.K.tuple(), Pr.T.bool(s), Pr.T.bool(k))),
    Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(s), ann_t), Pr.T.word(1n+p, WCon{s, Word.adc(p, ar, br, f, k)}),
    e.wadcg_step6(ds, Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(f), tag, Mc.Pt.c2(Pr.K.tuple(), Pr.T.bool(s), Pr.T.bool(k)),
      Mc.Pt.c2(Pg.Program.name.wcon(), Pr.T.bool(s), ann_t), hg,
      e.val.nat(ds, p), e.val.word(ds, p, ar), e.val.word(ds, p, br), e.val.bool(ds, f),
      e.val.c1(ds, Pr.K.wadcc(), Mc.Pt.c0(Pr.K.wadc()), e.val.c0(ds, Pr.K.wadc())),
      e.val.c2(ds, Pr.K.tuple(), Pr.T.bool(s), Pr.T.bool(k), e.val.bool(ds, s), e.val.bool(ds, k)),
      {==}, {==}),
    e.steps0.c2(ds, Pg.Program.name.wcon(), Pr.T.bool(s), Pr.T.bool(s), ann_t, Pr.T.word(p, Word.adc(p, ar, br, f, k)),
      e.steps0.refl(ds, Pr.T.bool(s)), e.val.bool(ds, s),
      e.steps0.step_then(ds, ann_t, rec_t, Pr.T.word(p, Word.adc(p, ar, br, f, k)), {==},
        e.steps.of_steps(ds, rec_t, Pr.T.word(p, Word.adc(p, ar, br, f, k)), ih))))

def ev.word_adc_con(+ds: List<&2, Bk.Def>, +p: Nat, +ar: Word(p), +br: Word(p), +f: Bool, sk: Bool & Bool,
  +hg: e.DefBody(ds, Pr.K.wadcg(), Pr.B.wadcg()),
  ih: @+k: Bool -> Pr.Steps(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(f), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(k)), Pr.T.word(p, Word.adc(p, ar, br, f, k)))) ->
  Pr.Steps(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(f), Mc.Pt.c1(Pr.K.wadcc(), Mc.Pt.c0(Pr.K.wadc()))), e.T.bool_pair(sk)),
    Pr.T.word(1n+p, Word.adc.con(p, ar, br, f, sk))):
  (s, k) = sk
  e.bool_bang(s1 => (@+k1: Bool -> Pr.Steps(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(f), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(k1)), Pr.T.word(p, Word.adc(p, ar, br, f, k1)))) ->
    Pr.Steps(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(f), Mc.Pt.c1(Pr.K.wadcc(), Mc.Pt.c0(Pr.K.wadc()))), e.T.bool_pair((s1, k))),
      Pr.T.word(1n+p, Word.adc.con(p, ar, br, f, (s1, k)))), s, s1 => ih1 =>
    e.bool_bang(k1 => (@+k2: Bool -> Pr.Steps(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(f), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(k2)), Pr.T.word(p, Word.adc(p, ar, br, f, k2)))) ->
      Pr.Steps(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(f), Mc.Pt.c1(Pr.K.wadcc(), Mc.Pt.c0(Pr.K.wadc()))), e.T.bool_pair((s1, k1))),
        Pr.T.word(1n+p, Word.adc.con(p, ar, br, f, (s1, k1)))), k, k1 => ih2 =>
      ev.word_adc_con.go(ds, p, ar, br, f, s1, k1, hg, ih2(k1)))(ih1))(ih)

def e.walk_bfa_1(ab: Bool) -> {El.Eval.walk(Pr.B.bfa(), Nil{}, [El.Arg{Bk.Quan.Q1{}, Pr.T.bool(ab)}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  match ab:
    case False{}:
      {==}
    case True{}:
      {==}

def ev.word_adc(+ds: List<&2, Bk.Def>, +n: Nat, +a: Word(n), +b: Word(n), +f: Bool, +c: Bool,
  +hnot: e.DefBody(ds, Pr.K.bnot(), Pr.B.bnot()),
  +hand: e.DefBody(ds, Pr.K.band(), Pr.B.band()),
  +hor: e.DefBody(ds, Pr.K.bor(), Pr.B.bor()),
  +hxor: e.DefBody(ds, Pr.K.bxor(), Pr.B.bxor()),
  +hfa: e.DefBody(ds, Pr.K.bfa(), Pr.B.bfa()),
  +hg: e.DefBody(ds, Pr.K.wadcg(), Pr.B.wadcg())) ->
  Pr.Steps(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(n), Pr.T.word(n, a), Pr.T.word(n, b), Pr.T.bool(f), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(c)),
    Pr.T.word(n, Word.adc(n, a, b, f, c))):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          e.steps.of_step(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{}), Pr.T.bool(f), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(c)),
            Pr.T.word(0n, WNil{}),
            e.wadcg_step6(ds, Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{}), Pr.T.bool(f), Mc.Pt.c0(Pr.K.wadc()), Pr.T.bool(c),
              Pr.T.word(0n, WNil{}), hg,
              e.val.nat(ds, 0n), e.val.word(ds, 0n, WNil{}), e.val.word(ds, 0n, WNil{}), e.val.bool(ds, f), e.val.c0(ds, Pr.K.wadc()), e.val.bool(ds, c),
              {==}, {==}))
    case 1n+p:
      match a b f:
        case WCon{+ab, +ar} WCon{+bb, +br} False{}:
          +tag_c = Mc.Pt.c1(Pr.K.wadcc(), Mc.Pt.c0(Pr.K.wadc()))
          +hd_c = e.wadcg_head(Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(False{}), tag_c)
          +fa_t = Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.app(Mc.Pt.r(Pr.K.bfa()), Pr.T.bool(ab)), Pr.T.bool(bb)), Pr.T.bool(c))
          +ann_t : Bk.Term = Bk.Term.Ann{Mc.Pt.app(hd_c, fa_t), Mc.Pt.app(Mc.Pt.r(Pr.K.word()), Pr.T.nat(1n+p))}
          +fa_v = e.T.bool_pair(Bool.full_add(ab, bb, c))
          +hw6 = e.wadcg_walk_s(p, ab, ar, bb, br, False{}, c)
          p.pair_elim(Pr.IsVal(ds, hd_c), {El.Eval.vals(ds, hd_c, True{}) == True{} : Bool},
            Pr.Steps(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br}), Pr.T.bool(False{}), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(c)),
              Pr.T.word(1n+p, Word.adc.con(p, ar, br, False{}, Bool.full_add(ab, bb, c)))),
            e.wadcg_val5(ds, Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(False{}), tag_c, hg,
              e.val.nat(ds, p), e.val.word(ds, p, ar), e.val.word(ds, p, br), e.val.bool(ds, False{}),
              e.val.c1(ds, Pr.K.wadcc(), Mc.Pt.c0(Pr.K.wadc()), e.val.c0(ds, Pr.K.wadc())), {==}),
            hvh => _ =>
              e.steps.step_then(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br}), Pr.T.bool(False{}), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(c)),
                ann_t, Pr.T.word(1n+p, Word.adc.con(p, ar, br, False{}, Bool.full_add(ab, bb, c))),
                e.wadcg_step6(ds, Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br}), Pr.T.bool(False{}), Mc.Pt.c0(Pr.K.wadc()), Pr.T.bool(c),
                  ann_t, hg,
                  e.val.nat(ds, 1n+p), e.val.word(ds, 1n+p, WCon{ab, ar}), e.val.word(ds, 1n+p, WCon{bb, br}), e.val.bool(ds, False{}), e.val.c0(ds, Pr.K.wadc()), e.val.bool(ds, c),
                  {==}, hw6),
                e.steps0.step_then(ds, ann_t, Mc.Pt.app(hd_c, fa_t), Pr.T.word(1n+p, Word.adc.con(p, ar, br, False{}, Bool.full_add(ab, bb, c))), {==},
                  e.steps0.trans(ds, Mc.Pt.app(hd_c, fa_t), Mc.Pt.app(hd_c, fa_v), Pr.T.word(1n+p, Word.adc.con(p, ar, br, False{}, Bool.full_add(ab, bb, c))),
                    e.steps0.app_x(ds, Bk.Quan.Q1{}, hd_c, fa_t, fa_v, {==}, hvh,
                      e.steps.of_steps(ds, fa_t, fa_v, ev.bool_full_add(ds, ab, bb, c, hnot, hand, hor, hxor, hfa))),
                    e.steps.of_steps(ds, Mc.Pt.app(hd_c, fa_v), Pr.T.word(1n+p, Word.adc.con(p, ar, br, False{}, Bool.full_add(ab, bb, c))),
                      ev.word_adc_con(ds, p, ar, br, False{}, Bool.full_add(ab, bb, c), hg,
                        k => ev.word_adc(ds, p, ar, br, False{}, k, hnot, hand, hor, hxor, hfa, hg)))))))
        case WCon{+ab, +ar} WCon{+bb, +br} True{}:
          +tag_c = Mc.Pt.c1(Pr.K.wadcc(), Mc.Pt.c0(Pr.K.wadc()))
          +hd_c = e.wadcg_head(Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(True{}), tag_c)
          +nbb = Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Pr.T.bool(bb))
          +fa_a = Mc.Pt.app(Mc.Pt.r(Pr.K.bfa()), Pr.T.bool(ab))
          +fa_t = Mc.Pt.app2(Mc.Pt.app2(fa_a, nbb), Pr.T.bool(c))
          +fa_t2 = Mc.Pt.app2(Mc.Pt.app2(fa_a, Pr.T.bool(Bool.not(bb))), Pr.T.bool(c))
          +ann_t : Bk.Term = Bk.Term.Ann{Mc.Pt.app(hd_c, fa_t), Mc.Pt.app(Mc.Pt.r(Pr.K.word()), Pr.T.nat(1n+p))}
          +fa_v = e.T.bool_pair(Bool.full_add(ab, Bool.not(bb), c))
          +hw6 = e.wadcg_walk_s(p, ab, ar, bb, br, True{}, c)
          p.pair_elim(Pr.IsVal(ds, hd_c), {El.Eval.vals(ds, hd_c, True{}) == True{} : Bool},
            Pr.Steps(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br}), Pr.T.bool(True{}), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(c)),
              Pr.T.word(1n+p, Word.adc.con(p, ar, br, True{}, Bool.full_add(ab, Bool.not(bb), c)))),
            e.wadcg_val5(ds, Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br), Pr.T.bool(True{}), tag_c, hg,
              e.val.nat(ds, p), e.val.word(ds, p, ar), e.val.word(ds, p, br), e.val.bool(ds, True{}),
              e.val.c1(ds, Pr.K.wadcc(), Mc.Pt.c0(Pr.K.wadc()), e.val.c0(ds, Pr.K.wadc())), {==}),
            hvh => _ =>
              p.pair_elim(Pr.IsVal(ds, fa_a), {El.Eval.vals(ds, fa_a, True{}) == True{} : Bool},
                Pr.Steps(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br}), Pr.T.bool(True{}), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(c)),
                  Pr.T.word(1n+p, Word.adc.con(p, ar, br, True{}, Bool.full_add(ab, Bool.not(bb), c)))),
                e.call1.val(ds, Pr.K.bfa(), Pr.B.bfa(), Bk.Quan.Q1{}, Pr.T.bool(ab), hfa, {==}, e.val.bool(ds, ab), e.walk_bfa_1(ab)),
                hvfa => _ =>
                  e.steps.step_then(ds, Mc.Pt.app(e.wadcg_head(Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br}), Pr.T.bool(True{}), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(c)),
                    ann_t, Pr.T.word(1n+p, Word.adc.con(p, ar, br, True{}, Bool.full_add(ab, Bool.not(bb), c))),
                    e.wadcg_step6(ds, Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br}), Pr.T.bool(True{}), Mc.Pt.c0(Pr.K.wadc()), Pr.T.bool(c),
                      ann_t, hg,
                      e.val.nat(ds, 1n+p), e.val.word(ds, 1n+p, WCon{ab, ar}), e.val.word(ds, 1n+p, WCon{bb, br}), e.val.bool(ds, True{}), e.val.c0(ds, Pr.K.wadc()), e.val.bool(ds, c),
                      {==}, hw6),
                    e.steps0.step_then(ds, ann_t, Mc.Pt.app(hd_c, fa_t), Pr.T.word(1n+p, Word.adc.con(p, ar, br, True{}, Bool.full_add(ab, Bool.not(bb), c))), {==},
                      e.steps0.trans(ds, Mc.Pt.app(hd_c, fa_t), Mc.Pt.app(hd_c, fa_v), Pr.T.word(1n+p, Word.adc.con(p, ar, br, True{}, Bool.full_add(ab, Bool.not(bb), c))),
                        e.steps0.app_x(ds, Bk.Quan.Q1{}, hd_c, fa_t, fa_v, {==}, hvh,
                          e.steps0.trans(ds, fa_t, fa_t2, fa_v,
                            e.steps0.app_f(ds, Bk.Quan.Q2{}, Mc.Pt.app2(fa_a, nbb), Mc.Pt.app2(fa_a, Pr.T.bool(Bool.not(bb))), Pr.T.bool(c),
                              e.steps0.app_x(ds, Bk.Quan.Q2{}, fa_a, nbb, Pr.T.bool(Bool.not(bb)), {==}, hvfa,
                                e.steps.of_steps(ds, nbb, Pr.T.bool(Bool.not(bb)), ev.bool_not(ds, Bk.Quan.Q1{}, bb, {==}, hnot)))),
                            e.steps.of_steps(ds, fa_t2, fa_v, ev.bool_full_add(ds, ab, Bool.not(bb), c, hnot, hand, hor, hxor, hfa)))),
                        e.steps.of_steps(ds, Mc.Pt.app(hd_c, fa_v), Pr.T.word(1n+p, Word.adc.con(p, ar, br, True{}, Bool.full_add(ab, Bool.not(bb), c))),
                          ev.word_adc_con(ds, p, ar, br, True{}, Bool.full_add(ab, Bool.not(bb), c), hg,
                            k => ev.word_adc(ds, p, ar, br, True{}, k, hnot, hand, hor, hxor, hfa, hg))))))))

def ev.word_add(+ds: List<&2, Bk.Def>, +n: Nat, +a: Word(n), +b: Word(n),
  +hnot: e.DefBody(ds, Pr.K.bnot(), Pr.B.bnot()),
  +hand: e.DefBody(ds, Pr.K.band(), Pr.B.band()),
  +hor: e.DefBody(ds, Pr.K.bor(), Pr.B.bor()),
  +hxor: e.DefBody(ds, Pr.K.bxor(), Pr.B.bxor()),
  +hfa: e.DefBody(ds, Pr.K.bfa(), Pr.B.bfa()),
  +hg: e.DefBody(ds, Pr.K.wadcg(), Pr.B.wadcg()),
  +hwadd: e.DefBody(ds, Pr.K.wadd(), Pr.B.wadd())) ->
  Pr.Steps(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wadd()), Pr.T.nat(n), Pr.T.word(n, a), Pr.T.word(n, b)), Pr.T.word(n, Word.add(n, a, b))):
  +call_t = Mc.Pt.app(e.wadcg_head(Pr.T.nat(n), Pr.T.word(n, a), Pr.T.word(n, b), Pr.T.bool(False{}), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(False{}))
  +ann_t : Bk.Term = Bk.Term.Ann{call_t, Mc.Pt.app(Mc.Pt.r(Pr.K.word()), Pr.T.nat(n))}
  e.steps.step_then(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wadd()), Pr.T.nat(n), Pr.T.word(n, a), Pr.T.word(n, b)),
    ann_t, Pr.T.word(n, Word.add(n, a, b)),
    e.call3.step(ds, Pr.K.wadd(), Pr.B.wadd(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
      Pr.T.nat(n), Pr.T.word(n, a), Pr.T.word(n, b), ann_t,
      hwadd, {==}, {==}, {==}, e.val.nat(ds, n), e.val.word(ds, n, a), e.val.word(ds, n, b), {==}),
    e.steps0.step_then(ds, ann_t, call_t, Pr.T.word(n, Word.add(n, a, b)), {==},
      e.steps.of_steps(ds, call_t, Pr.T.word(n, Word.add(n, a, b)),
        ev.word_adc(ds, n, a, b, False{}, False{}, hnot, hand, hor, hxor, hfa, hg))))

def ev.word_sub(+ds: List<&2, Bk.Def>, +n: Nat, +a: Word(n), +b: Word(n),
  +hnot: e.DefBody(ds, Pr.K.bnot(), Pr.B.bnot()),
  +hand: e.DefBody(ds, Pr.K.band(), Pr.B.band()),
  +hor: e.DefBody(ds, Pr.K.bor(), Pr.B.bor()),
  +hxor: e.DefBody(ds, Pr.K.bxor(), Pr.B.bxor()),
  +hfa: e.DefBody(ds, Pr.K.bfa(), Pr.B.bfa()),
  +hg: e.DefBody(ds, Pr.K.wadcg(), Pr.B.wadcg()),
  +hwsub: e.DefBody(ds, Pr.K.wsub(), Pr.B.wsub())) ->
  Pr.Steps(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wsub()), Pr.T.nat(n), Pr.T.word(n, a), Pr.T.word(n, b)), Pr.T.word(n, Word.sub(n, a, b))):
  +call_t = Mc.Pt.app(e.wadcg_head(Pr.T.nat(n), Pr.T.word(n, a), Pr.T.word(n, b), Pr.T.bool(True{}), Mc.Pt.c0(Pr.K.wadc())), Pr.T.bool(True{}))
  +ann_t : Bk.Term = Bk.Term.Ann{call_t, Mc.Pt.app(Mc.Pt.r(Pr.K.word()), Pr.T.nat(n))}
  e.steps.step_then(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wsub()), Pr.T.nat(n), Pr.T.word(n, a), Pr.T.word(n, b)),
    ann_t, Pr.T.word(n, Word.sub(n, a, b)),
    e.call3.step(ds, Pr.K.wsub(), Pr.B.wsub(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
      Pr.T.nat(n), Pr.T.word(n, a), Pr.T.word(n, b), ann_t,
      hwsub, {==}, {==}, {==}, e.val.nat(ds, n), e.val.word(ds, n, a), e.val.word(ds, n, b), {==}),
    e.steps0.step_then(ds, ann_t, call_t, Pr.T.word(n, Word.sub(n, a, b)), {==},
      e.steps.of_steps(ds, call_t, Pr.T.word(n, Word.sub(n, a, b)),
        ev.word_adc(ds, n, a, b, True{}, True{}, hnot, hand, hor, hxor, hfa, hg))))

def ev.word_and(+ds: List<&2, Bk.Def>, +n: Nat, +a: Word(n), +b: Word(n),
  +hand: e.DefBody(ds, Pr.K.band(), Pr.B.band()),
  +hwand: e.DefBody(ds, Pr.K.wand(), Mc.Pt.word_bin(Pr.K.wand(), Pr.K.band()))) ->
  Pr.Steps(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wand()), Pr.T.nat(n), Pr.T.word(n, a), Pr.T.word(n, b)), Pr.T.word(n, Word.and(n, a, b))):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          e.steps.of_step(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wand()), Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{})), Pr.T.word(0n, WNil{}),
            e.call3.step(ds, Pr.K.wand(), Mc.Pt.word_bin(Pr.K.wand(), Pr.K.band()), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
              Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{}),
              hwand, {==}, {==}, {==}, e.val.nat(ds, 0n), e.val.word(ds, 0n, WNil{}), e.val.word(ds, 0n, WNil{}), {==}))
    case 1n+p:
      match a b:
        case WCon{+ab, +ar} WCon{+bb, +br}:
          +bt = Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), Pr.T.bool(ab), Pr.T.bool(bb))
          +rt = Mc.Pt.app_3(Mc.Pt.r(Pr.K.wand()), Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br))
          e.steps.step_then(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wand()), Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br})),
            Mc.Pt.c2(Pg.Program.name.wcon(), bt, rt), Pr.T.word(1n+p, WCon{Bool.and(ab, bb), Word.and(p, ar, br)}),
            e.call3.step(ds, Pr.K.wand(), Mc.Pt.word_bin(Pr.K.wand(), Pr.K.band()), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
              Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br}), Mc.Pt.c2(Pg.Program.name.wcon(), bt, rt),
              hwand, {==}, {==}, {==}, e.val.nat(ds, 1n+p), e.val.word(ds, 1n+p, WCon{ab, ar}), e.val.word(ds, 1n+p, WCon{bb, br}), {==}),
            e.steps0.c2(ds, Pg.Program.name.wcon(), bt, Pr.T.bool(Bool.and(ab, bb)), rt, Pr.T.word(p, Word.and(p, ar, br)),
              e.steps.of_steps(ds, bt, Pr.T.bool(Bool.and(ab, bb)), ev.bool_and(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, ab, bb, {==}, {==}, hand)),
              e.val.bool(ds, Bool.and(ab, bb)),
              e.steps.of_steps(ds, rt, Pr.T.word(p, Word.and(p, ar, br)), ev.word_and(ds, p, ar, br, hand, hwand))))

def ev.word_or(+ds: List<&2, Bk.Def>, +n: Nat, +a: Word(n), +b: Word(n),
  +hor: e.DefBody(ds, Pr.K.bor(), Pr.B.bor()),
  +hwor: e.DefBody(ds, Pr.K.wor(), Mc.Pt.word_bin(Pr.K.wor(), Pr.K.bor()))) ->
  Pr.Steps(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wor()), Pr.T.nat(n), Pr.T.word(n, a), Pr.T.word(n, b)), Pr.T.word(n, Word.or(n, a, b))):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          e.steps.of_step(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wor()), Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{})), Pr.T.word(0n, WNil{}),
            e.call3.step(ds, Pr.K.wor(), Mc.Pt.word_bin(Pr.K.wor(), Pr.K.bor()), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
              Pr.T.nat(0n), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{}), Pr.T.word(0n, WNil{}),
              hwor, {==}, {==}, {==}, e.val.nat(ds, 0n), e.val.word(ds, 0n, WNil{}), e.val.word(ds, 0n, WNil{}), {==}))
    case 1n+p:
      match a b:
        case WCon{+ab, +ar} WCon{+bb, +br}:
          +bt = Mc.Pt.app_2(Mc.Pt.r(Pr.K.bor()), Pr.T.bool(ab), Pr.T.bool(bb))
          +rt = Mc.Pt.app_3(Mc.Pt.r(Pr.K.wor()), Pr.T.nat(p), Pr.T.word(p, ar), Pr.T.word(p, br))
          e.steps.step_then(ds, Mc.Pt.app_3(Mc.Pt.r(Pr.K.wor()), Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br})),
            Mc.Pt.c2(Pg.Program.name.wcon(), bt, rt), Pr.T.word(1n+p, WCon{Bool.or(ab, bb), Word.or(p, ar, br)}),
            e.call3.step(ds, Pr.K.wor(), Mc.Pt.word_bin(Pr.K.wor(), Pr.K.bor()), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Bk.Quan.Q1{},
              Pr.T.nat(1n+p), Pr.T.word(1n+p, WCon{ab, ar}), Pr.T.word(1n+p, WCon{bb, br}), Mc.Pt.c2(Pg.Program.name.wcon(), bt, rt),
              hwor, {==}, {==}, {==}, e.val.nat(ds, 1n+p), e.val.word(ds, 1n+p, WCon{ab, ar}), e.val.word(ds, 1n+p, WCon{bb, br}), {==}),
            e.steps0.c2(ds, Pg.Program.name.wcon(), bt, Pr.T.bool(Bool.or(ab, bb)), rt, Pr.T.word(p, Word.or(p, ar, br)),
              e.steps.of_steps(ds, bt, Pr.T.bool(Bool.or(ab, bb)), ev.bool_or(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, ab, bb, {==}, {==}, hor)),
              e.val.bool(ds, Bool.or(ab, bb)),
              e.steps.of_steps(ds, rt, Pr.T.word(p, Word.or(p, ar, br)), ev.word_or(ds, p, ar, br, hor, hwor))))

def e.ok_wadc_elim(-ds: List<&2, Bk.Def>, -G: Type, ok: Pr.Ok.wadc(ds),
  f: @+hnot: e.DefBody(ds, Pr.K.bnot(), Pr.B.bnot()) -> @+hand: e.DefBody(ds, Pr.K.band(), Pr.B.band()) ->
     @+hor: e.DefBody(ds, Pr.K.bor(), Pr.B.bor()) -> @+hxor: e.DefBody(ds, Pr.K.bxor(), Pr.B.bxor()) ->
     @+hfa: e.DefBody(ds, Pr.K.bfa(), Pr.B.bfa()) -> @+hg: e.DefBody(ds, Pr.K.wadcg(), Pr.B.wadcg()) -> G) -> G:
  (d1, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.band(), Pr.B.band()), Pr.HasDef(ds, Pr.K.bor(), Pr.B.bor()) & Pr.HasDef(ds, Pr.K.bxor(), Pr.B.bxor()) &
    Pr.HasDef(ds, Pr.K.bfa(), Pr.B.bfa()) & Pr.HasDef(ds, Pr.K.wadcg(), Pr.B.wadcg()), G, r1, d2 => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.bor(), Pr.B.bor()), Pr.HasDef(ds, Pr.K.bxor(), Pr.B.bxor()) &
        Pr.HasDef(ds, Pr.K.bfa(), Pr.B.bfa()) & Pr.HasDef(ds, Pr.K.wadcg(), Pr.B.wadcg()), G, r2, d3 => r3 =>
          p.pair_elim(Pr.HasDef(ds, Pr.K.bxor(), Pr.B.bxor()), Pr.HasDef(ds, Pr.K.bfa(), Pr.B.bfa()) & Pr.HasDef(ds, Pr.K.wadcg(), Pr.B.wadcg()), G, r3, d4 => r4 =>
            p.pair_elim(Pr.HasDef(ds, Pr.K.bfa(), Pr.B.bfa()), Pr.HasDef(ds, Pr.K.wadcg(), Pr.B.wadcg()), G, r4, d5 => d6 =>
              e.has_def_elim(ds, Pr.K.bnot(), Pr.B.bnot(), G, d1, h1 =>
                e.has_def_elim(ds, Pr.K.band(), Pr.B.band(), G, d2, h2 =>
                  e.has_def_elim(ds, Pr.K.bor(), Pr.B.bor(), G, d3, h3 =>
                    e.has_def_elim(ds, Pr.K.bxor(), Pr.B.bxor(), G, d4, h4 =>
                      e.has_def_elim(ds, Pr.K.bfa(), Pr.B.bfa(), G, d5, h5 =>
                        e.has_def_elim(ds, Pr.K.wadcg(), Pr.B.wadcg(), G, d6, h6 => f(h1, h2, h3, h4, h5, h6)))))))))))

def ev.u32_bin_step(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +op: List<&2, Word(8n)>,
  +q1: Bk.Quan, +q2: Bk.Quan, +aw: Word(32n), +bw: Word(32n),
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hb: e.DefBody(ds, k, Mc.Pt.u32_bin(op))) ->
  {El.Eval.step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(U32{aw})}, Pr.T.u32(U32{bw})}) ==
   Some{Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.app_3(Mc.Pt.r(op), Pr.T.nat(32n), Pr.T.word(32n, aw), Pr.T.word(32n, bw)))} : Maybe<Bk.Term>}:
  +inner = Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.app_3(Mc.Pt.r(op), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n)))
  +hw1 = e.walk.m_u32(Mc.Pt.m_u32(inner), Nil{}, q1, aw, Nil{}, hq1)
  +hw2a = e.walk.m_u32(Mc.Pt.m_u32(inner), Nil{}, q1, aw, [El.Arg{q2, Pr.T.u32(U32{bw})}], hq1)
  +res = Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.app_3(Mc.Pt.r(op), Pr.T.nat(32n), Pr.T.word(32n, aw), Pr.T.word(32n, bw)))
  +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>,
    El.Eval.walk(Mc.Pt.u32_bin(op), Nil{}, [El.Arg{q1, Pr.T.u32(U32{aw})}, El.Arg{q2, Pr.T.u32(U32{bw})}]),
    El.Eval.walk(Mc.Pt.m_u32(inner), [Pr.T.word(32n, aw)], [El.Arg{q2, Pr.T.u32(U32{bw})}]),
    Some{Some{res}}, hw2a, e.walk.m_u32(inner, [Pr.T.word(32n, aw)], q2, bw, Nil{}, hq2))
  e.call2.step(ds, k, Mc.Pt.u32_bin(op), q1, q2, Pr.T.u32(U32{aw}), Pr.T.u32(U32{bw}), res,
    hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.u32(U32{aw}), hq1, e.val.u32(ds, U32{aw})),
    e.arg_ok.live(ds, q2, Pr.T.u32(U32{bw}), hq2, e.val.u32(ds, U32{bw})), hw2)

def ev.u32_add(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +q2: Bk.Quan, +a: U32, +b: U32,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hnot: e.DefBody(ds, Pr.K.bnot(), Pr.B.bnot()),
  +hand: e.DefBody(ds, Pr.K.band(), Pr.B.band()),
  +hor: e.DefBody(ds, Pr.K.bor(), Pr.B.bor()),
  +hxor: e.DefBody(ds, Pr.K.bxor(), Pr.B.bxor()),
  +hfa: e.DefBody(ds, Pr.K.bfa(), Pr.B.bfa()),
  +hg: e.DefBody(ds, Pr.K.wadcg(), Pr.B.wadcg()),
  +hwadd: e.DefBody(ds, Pr.K.wadd(), Pr.B.wadd()),
  +huadd: e.DefBody(ds, Pr.K.uadd(), Mc.Pt.u32_bin(Pr.K.wadd()))) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.uadd()}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.add(a, b))):
  match a b:
    case U32{+aw} U32{+bw}:
      +sub = Mc.Pt.app_3(Mc.Pt.r(Pr.K.wadd()), Pr.T.nat(32n), Pr.T.word(32n, aw), Pr.T.word(32n, bw))
      e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.uadd()}, Pr.T.u32(U32{aw})}, Pr.T.u32(U32{bw})},
        Mc.Pt.c1(Mc.Img.name.u32(), sub), Pr.T.u32(U32{Word.add(32n, aw, bw)}),
        ev.u32_bin_step(ds, Pr.K.uadd(), Pr.K.wadd(), q1, q2, aw, bw, hq1, hq2, huadd),
        e.steps0.c1(ds, Mc.Img.name.u32(), sub, Pr.T.word(32n, Word.add(32n, aw, bw)),
          e.steps.of_steps(ds, sub, Pr.T.word(32n, Word.add(32n, aw, bw)),
            ev.word_add(ds, 32n, aw, bw, hnot, hand, hor, hxor, hfa, hg, hwadd))))

def Pr.eval.u32_add(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.Ok.wadc(ds), Pr.HasDef(ds, Pr.K.wadd(), Pr.B.wadd()) & Pr.HasDef(ds, Pr.K.uadd(), Mc.Pt.u32_bin(Pr.K.wadd())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.add(a, b))), r1, ow => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.wadd(), Pr.B.wadd()), Pr.HasDef(ds, Pr.K.uadd(), Mc.Pt.u32_bin(Pr.K.wadd())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.add(a, b))), r2, d1 => d2 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.uadd(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.add(a, b))), ek)(ek2 =>
            e.ok_wadc_elim(ds, Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.add(a, b))), ow,
              hnot => hand => hor => hxor => hfa => hg =>
                e.has_def_elim(ds, Pr.K.wadd(), Pr.B.wadd(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.add(a, b))), d1, hwadd =>
                  e.has_def_elim(ds, Pr.K.uadd(), Mc.Pt.u32_bin(Pr.K.wadd()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.add(a, b))), d2, huadd => (
                    %Equal.sym(List<&2, Word(8n)>, k, Pr.K.uadd(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.add(a, b)))
                    ev.u32_add(ds, q1, q2, a, b, hq1, hq2, hnot, hand, hor, hxor, hfa, hg, hwadd, huadd))))))))

def ev.u32_sub(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +q2: Bk.Quan, +a: U32, +b: U32,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hnot: e.DefBody(ds, Pr.K.bnot(), Pr.B.bnot()),
  +hand: e.DefBody(ds, Pr.K.band(), Pr.B.band()),
  +hor: e.DefBody(ds, Pr.K.bor(), Pr.B.bor()),
  +hxor: e.DefBody(ds, Pr.K.bxor(), Pr.B.bxor()),
  +hfa: e.DefBody(ds, Pr.K.bfa(), Pr.B.bfa()),
  +hg: e.DefBody(ds, Pr.K.wadcg(), Pr.B.wadcg()),
  +hwsub: e.DefBody(ds, Pr.K.wsub(), Pr.B.wsub()),
  +husub: e.DefBody(ds, Pr.K.usub(), Mc.Pt.u32_bin(Pr.K.wsub()))) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.usub()}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.sub(a, b))):
  match a b:
    case U32{+aw} U32{+bw}:
      +sub = Mc.Pt.app_3(Mc.Pt.r(Pr.K.wsub()), Pr.T.nat(32n), Pr.T.word(32n, aw), Pr.T.word(32n, bw))
      e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.usub()}, Pr.T.u32(U32{aw})}, Pr.T.u32(U32{bw})},
        Mc.Pt.c1(Mc.Img.name.u32(), sub), Pr.T.u32(U32{Word.sub(32n, aw, bw)}),
        ev.u32_bin_step(ds, Pr.K.usub(), Pr.K.wsub(), q1, q2, aw, bw, hq1, hq2, husub),
        e.steps0.c1(ds, Mc.Img.name.u32(), sub, Pr.T.word(32n, Word.sub(32n, aw, bw)),
          e.steps.of_steps(ds, sub, Pr.T.word(32n, Word.sub(32n, aw, bw)),
            ev.word_sub(ds, 32n, aw, bw, hnot, hand, hor, hxor, hfa, hg, hwsub))))

def Pr.eval.u32_sub(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.Ok.wadc(ds), Pr.HasDef(ds, Pr.K.wsub(), Pr.B.wsub()) & Pr.HasDef(ds, Pr.K.usub(), Mc.Pt.u32_bin(Pr.K.wsub())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.sub(a, b))), r1, ow => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.wsub(), Pr.B.wsub()), Pr.HasDef(ds, Pr.K.usub(), Mc.Pt.u32_bin(Pr.K.wsub())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.sub(a, b))), r2, d1 => d2 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.usub(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.sub(a, b))), ek)(ek2 =>
            e.ok_wadc_elim(ds, Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.sub(a, b))), ow,
              hnot => hand => hor => hxor => hfa => hg =>
                e.has_def_elim(ds, Pr.K.wsub(), Pr.B.wsub(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.sub(a, b))), d1, hwsub =>
                  e.has_def_elim(ds, Pr.K.usub(), Mc.Pt.u32_bin(Pr.K.wsub()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.sub(a, b))), d2, husub => (
                    %Equal.sym(List<&2, Word(8n)>, k, Pr.K.usub(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.sub(a, b)))
                    ev.u32_sub(ds, q1, q2, a, b, hq1, hq2, hnot, hand, hor, hxor, hfa, hg, hwsub, husub))))))))

def ev.u32_and(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +q2: Bk.Quan, +a: U32, +b: U32,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hand: e.DefBody(ds, Pr.K.band(), Pr.B.band()),
  +hwand: e.DefBody(ds, Pr.K.wand(), Mc.Pt.word_bin(Pr.K.wand(), Pr.K.band())),
  +huand: e.DefBody(ds, Pr.K.uand(), Mc.Pt.u32_bin(Pr.K.wand()))) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.uand()}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.and(a, b))):
  match a b:
    case U32{+aw} U32{+bw}:
      +sub = Mc.Pt.app_3(Mc.Pt.r(Pr.K.wand()), Pr.T.nat(32n), Pr.T.word(32n, aw), Pr.T.word(32n, bw))
      e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.uand()}, Pr.T.u32(U32{aw})}, Pr.T.u32(U32{bw})},
        Mc.Pt.c1(Mc.Img.name.u32(), sub), Pr.T.u32(U32{Word.and(32n, aw, bw)}),
        ev.u32_bin_step(ds, Pr.K.uand(), Pr.K.wand(), q1, q2, aw, bw, hq1, hq2, huand),
        e.steps0.c1(ds, Mc.Img.name.u32(), sub, Pr.T.word(32n, Word.and(32n, aw, bw)),
          e.steps.of_steps(ds, sub, Pr.T.word(32n, Word.and(32n, aw, bw)), ev.word_and(ds, 32n, aw, bw, hand, hwand))))

def Pr.eval.u32_and(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.band(), Pr.B.band()), Pr.HasDef(ds, Pr.K.wand(), Mc.Pt.word_bin(Pr.K.wand(), Pr.K.band())) &
    Pr.HasDef(ds, Pr.K.uand(), Mc.Pt.u32_bin(Pr.K.wand())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.and(a, b))), r1, d1 => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.wand(), Mc.Pt.word_bin(Pr.K.wand(), Pr.K.band())), Pr.HasDef(ds, Pr.K.uand(), Mc.Pt.u32_bin(Pr.K.wand())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.and(a, b))), r2, d2 => d3 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.uand(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.and(a, b))), ek)(ek2 =>
            e.has_def_elim(ds, Pr.K.band(), Pr.B.band(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.and(a, b))), d1, hand =>
              e.has_def_elim(ds, Pr.K.wand(), Mc.Pt.word_bin(Pr.K.wand(), Pr.K.band()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.and(a, b))), d2, hwand =>
                e.has_def_elim(ds, Pr.K.uand(), Mc.Pt.u32_bin(Pr.K.wand()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.and(a, b))), d3, huand => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.uand(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.and(a, b)))
                  ev.u32_and(ds, q1, q2, a, b, hq1, hq2, hand, hwand, huand))))))))

def ev.u32_or(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +q2: Bk.Quan, +a: U32, +b: U32,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hor: e.DefBody(ds, Pr.K.bor(), Pr.B.bor()),
  +hwor: e.DefBody(ds, Pr.K.wor(), Mc.Pt.word_bin(Pr.K.wor(), Pr.K.bor())),
  +huor: e.DefBody(ds, Pr.K.uor(), Mc.Pt.u32_bin(Pr.K.wor()))) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.uor()}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.or(a, b))):
  match a b:
    case U32{+aw} U32{+bw}:
      +sub = Mc.Pt.app_3(Mc.Pt.r(Pr.K.wor()), Pr.T.nat(32n), Pr.T.word(32n, aw), Pr.T.word(32n, bw))
      e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.uor()}, Pr.T.u32(U32{aw})}, Pr.T.u32(U32{bw})},
        Mc.Pt.c1(Mc.Img.name.u32(), sub), Pr.T.u32(U32{Word.or(32n, aw, bw)}),
        ev.u32_bin_step(ds, Pr.K.uor(), Pr.K.wor(), q1, q2, aw, bw, hq1, hq2, huor),
        e.steps0.c1(ds, Mc.Img.name.u32(), sub, Pr.T.word(32n, Word.or(32n, aw, bw)),
          e.steps.of_steps(ds, sub, Pr.T.word(32n, Word.or(32n, aw, bw)), ev.word_or(ds, 32n, aw, bw, hor, hwor))))

def Pr.eval.u32_or(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.bor(), Pr.B.bor()), Pr.HasDef(ds, Pr.K.wor(), Mc.Pt.word_bin(Pr.K.wor(), Pr.K.bor())) &
    Pr.HasDef(ds, Pr.K.uor(), Mc.Pt.u32_bin(Pr.K.wor())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.or(a, b))), r1, d1 => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.wor(), Mc.Pt.word_bin(Pr.K.wor(), Pr.K.bor())), Pr.HasDef(ds, Pr.K.uor(), Mc.Pt.u32_bin(Pr.K.wor())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.or(a, b))), r2, d2 => d3 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.uor(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.or(a, b))), ek)(ek2 =>
            e.has_def_elim(ds, Pr.K.bor(), Pr.B.bor(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.or(a, b))), d1, hor =>
              e.has_def_elim(ds, Pr.K.wor(), Mc.Pt.word_bin(Pr.K.wor(), Pr.K.bor()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.or(a, b))), d2, hwor =>
                e.has_def_elim(ds, Pr.K.uor(), Mc.Pt.u32_bin(Pr.K.wor()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.or(a, b))), d3, huor => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.uor(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.or(a, b)))
                  ev.u32_or(ds, q1, q2, a, b, hq1, hq2, hor, hwor, huor))))))))

def ev.u32_is_lt(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +q2: Bk.Quan, +a: U32, +b: U32,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hbc: e.DefBody(ds, Pr.K.bcmp(), Pr.B.bcmp()),
  +hf: e.DefBody(ds, Pr.K.wcmpf(), Pr.B.wcmpf()),
  +hwc: e.DefBody(ds, Pr.K.wcmp(), Pr.B.wcmp()),
  +huc: e.DefBody(ds, Pr.K.ucmp(), Pr.B.ucmp()),
  +hclt: e.DefBody(ds, Pr.K.clt(), Pr.B.clt()),
  +hult: e.DefBody(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt()))) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ult()}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_lt(a, b))):
  +body = Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt())
  +hw1 = e.walk.lam(Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), Nil{}, q1, Pr.T.u32(a), Nil{}, hq1)
  +hw2a = e.walk.lam(Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), Nil{}, q1, Pr.T.u32(a), [El.Arg{q2, Pr.T.u32(b)}], hq1)
  +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Pr.T.u32(a), Pr.T.u32(b))
  +c = U32.cmp(a, b)
  +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(body, Nil{}, [El.Arg{q1, Pr.T.u32(a)}, El.Arg{q2, Pr.T.u32(b)}]),
    El.Eval.walk(Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), [Pr.T.u32(a)], [El.Arg{q2, Pr.T.u32(b)}]),
    Some{Some{Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), sub)}}, hw2a,
    e.walk.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n))), [Pr.T.u32(a)], q2, Pr.T.u32(b), Nil{}, hq2))
  e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ult()}, Pr.T.u32(a)}, Pr.T.u32(b)},
    Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), sub), Pr.T.bool(Cmp.is_lt(c)),
    e.call2.step(ds, Pr.K.ult(), body, q1, q2, Pr.T.u32(a), Pr.T.u32(b), Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), sub),
      hult, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.u32(a), hq1, e.val.u32(ds, a)),
      e.arg_ok.live(ds, q2, Pr.T.u32(b), hq2, e.val.u32(ds, b)), hw2),
    e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_lt(c)),
      e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.clt()), sub, Pr.T.cmp(c), {==}, e.val.ref_waits(ds, Pr.K.clt(), Pr.B.clt(), hclt, {==}),
        e.steps.of_steps(ds, sub, Pr.T.cmp(c), ev.u32_cmp(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, hbc, hf, hwc, huc))),
      e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_lt(c)), ev.cmp_is_lt(ds, c, hclt))))

def e.bool_pick_t_u32(c: Bool, +a: U32, +b: U32) ->
  {Bool.pick(Bk.Term, c, Pr.T.u32(a), Pr.T.u32(b)) == Pr.T.u32(Bool.pick(U32, c, a, b)) : Bk.Term}:
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

def ev.u32_max(+ds: List<&2, Bk.Def>, +q1: Bk.Quan, +q2: Bk.Quan, +a: U32, +b: U32,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hbc: e.DefBody(ds, Pr.K.bcmp(), Pr.B.bcmp()),
  +hf: e.DefBody(ds, Pr.K.wcmpf(), Pr.B.wcmpf()),
  +hwc: e.DefBody(ds, Pr.K.wcmp(), Pr.B.wcmp()),
  +huc: e.DefBody(ds, Pr.K.ucmp(), Pr.B.ucmp()),
  +hclt: e.DefBody(ds, Pr.K.clt(), Pr.B.clt()),
  +hult: e.DefBody(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt())),
  +hbp: e.DefBody(ds, Pr.K.bpick(), Pr.B.bpick()),
  +humax: e.DefBody(ds, Pr.K.umax(), Pr.B.umax())) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.umax()}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b))):
  match a b:
    case U32{+aw} U32{+bw}:
      +inner = Mc.Pt.app_3(Mc.Pt.app0(Mc.Pt.r(Pr.K.bpick()), Mc.Pt.r(Mc.Img.name.u32())),
        Mc.Pt.app_2(Mc.Pt.r(Pr.K.ult()), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n))),
        Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)))
      +hw1 = e.walk.m_u32_2(Mc.Pt.m_u32_2(inner), Nil{}, q1, aw, Nil{}, hq1)
      +hw2a = e.walk.m_u32_2(Mc.Pt.m_u32_2(inner), Nil{}, q1, aw, [El.Arg{q2, Pr.T.u32(U32{bw})}], hq1)
      +bp0 = Mc.Pt.app0(Mc.Pt.r(Pr.K.bpick()), Mc.Pt.r(Mc.Img.name.u32()))
      +lt_t = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ult()), Pr.T.u32(U32{aw}), Pr.T.u32(U32{bw}))
      +c = U32.is_lt(U32{aw}, U32{bw})
      +rhs = Mc.Pt.app_3(bp0, lt_t, Pr.T.u32(U32{bw}), Pr.T.u32(U32{aw}))
      +rhs2 = Mc.Pt.app_3(bp0, Pr.T.bool(c), Pr.T.u32(U32{bw}), Pr.T.u32(U32{aw}))
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>,
        El.Eval.walk(Pr.B.umax(), Nil{}, [El.Arg{q1, Pr.T.u32(U32{aw})}, El.Arg{q2, Pr.T.u32(U32{bw})}]),
        El.Eval.walk(Mc.Pt.m_u32_2(inner), [Pr.T.word(32n, aw)], [El.Arg{q2, Pr.T.u32(U32{bw})}]),
        Some{Some{rhs}}, hw2a, e.walk.m_u32_2(inner, [Pr.T.word(32n, aw)], q2, bw, Nil{}, hq2))
      %e.bool_pick_t_u32(c, U32{bw}, U32{aw}) :
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.umax()}, Pr.T.u32(U32{aw})}, Pr.T.u32(U32{bw})}, _)
      p.pair_elim(Pr.IsVal(ds, bp0), {El.Eval.vals(ds, bp0, True{}) == True{} : Bool},
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.umax()}, Pr.T.u32(U32{aw})}, Pr.T.u32(U32{bw})}, Bool.pick(Bk.Term, c, Pr.T.u32(U32{bw}), Pr.T.u32(U32{aw}))),
        e.call1.val(ds, Pr.K.bpick(), Pr.B.bpick(), Bk.Quan.Q0{}, Mc.Pt.r(Mc.Img.name.u32()), hbp, {==}, Unit{}, {==}),
        hvbp => _ =>
          e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.umax()}, Pr.T.u32(U32{aw})}, Pr.T.u32(U32{bw})},
            rhs, Bool.pick(Bk.Term, c, Pr.T.u32(U32{bw}), Pr.T.u32(U32{aw})),
            e.call2.step(ds, Pr.K.umax(), Pr.B.umax(), q1, q2, Pr.T.u32(U32{aw}), Pr.T.u32(U32{bw}), rhs,
              humax, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.u32(U32{aw}), hq1, e.val.u32(ds, U32{aw})),
              e.arg_ok.live(ds, q2, Pr.T.u32(U32{bw}), hq2, e.val.u32(ds, U32{bw})), hw2),
            e.steps0.trans(ds, rhs, rhs2, Bool.pick(Bk.Term, c, Pr.T.u32(U32{bw}), Pr.T.u32(U32{aw})),
              e.steps0.app_f(ds, Bk.Quan.Q1{}, Mc.Pt.app_2(bp0, lt_t, Pr.T.u32(U32{bw})), Mc.Pt.app_2(bp0, Pr.T.bool(c), Pr.T.u32(U32{bw})), Pr.T.u32(U32{aw}),
                e.steps0.app_f(ds, Bk.Quan.Q1{}, Mc.Pt.app(bp0, lt_t), Mc.Pt.app(bp0, Pr.T.bool(c)), Pr.T.u32(U32{bw}),
                  e.steps0.app_x(ds, Bk.Quan.Q1{}, bp0, lt_t, Pr.T.bool(c), {==}, hvbp,
                    e.steps.of_steps(ds, lt_t, Pr.T.bool(c), ev.u32_is_lt(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, U32{aw}, U32{bw}, {==}, {==}, hbc, hf, hwc, huc, hclt, hult))))),
              e.steps.of_steps(ds, rhs2, Bool.pick(Bk.Term, c, Pr.T.u32(U32{bw}), Pr.T.u32(U32{aw})),
                ev.bool_pick(ds, Mc.Pt.r(Mc.Img.name.u32()), c, Pr.T.u32(U32{bw}), Pr.T.u32(U32{aw}), e.val.u32(ds, U32{bw}), e.val.u32(ds, U32{aw}), hbp)))))

def Pr.eval.u32_max(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.clt(), Pr.B.clt()) & Pr.HasDef(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt())) &
    Pr.HasDef(ds, Pr.K.bpick(), Pr.B.bpick()) & Pr.HasDef(ds, Pr.K.umax(), Pr.B.umax()),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b))), r1, ou => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.clt(), Pr.B.clt()), Pr.HasDef(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt())) &
        Pr.HasDef(ds, Pr.K.bpick(), Pr.B.bpick()) & Pr.HasDef(ds, Pr.K.umax(), Pr.B.umax()),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b))), r2, dclt => r3 =>
          p.pair_elim(Pr.HasDef(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt())),
            Pr.HasDef(ds, Pr.K.bpick(), Pr.B.bpick()) & Pr.HasDef(ds, Pr.K.umax(), Pr.B.umax()),
            Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b))), r3, dult => r4 =>
              p.pair_elim(Pr.HasDef(ds, Pr.K.bpick(), Pr.B.bpick()), Pr.HasDef(ds, Pr.K.umax(), Pr.B.umax()),
                Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b))), r4, dbp => dumax =>
                  p.eq_bang(List<&2, Word(8n)>, k, Pr.K.umax(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b))), ek)(ek2 =>
                    e.ok_ucmp_elim(ds, Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b))), ou, hbc => hf => hwc => huc =>
                      e.has_def_elim(ds, Pr.K.clt(), Pr.B.clt(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b))), dclt, hclt =>
                        e.has_def_elim(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b))), dult, hult =>
                          e.has_def_elim(ds, Pr.K.bpick(), Pr.B.bpick(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b))), dbp, hbp =>
                            e.has_def_elim(ds, Pr.K.umax(), Pr.B.umax(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b))), dumax, humax => (
                              %Equal.sym(List<&2, Word(8n)>, k, Pr.K.umax(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.u32(U32.max(a, b)))
                              ev.u32_max(ds, q1, q2, a, b, hq1, hq2, hbc, hf, hwc, huc, hclt, hult, hbp, humax))))))))))))

def ev.u32_shln(+ds: List<&2, Bk.Def>, +n: Nat, +a: U32, +q1: Bk.Quan, +q2: Bk.Quan,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hp: e.DefBody(ds, Pr.K.wshlp(), Pr.B.wshlp()),
  +hs: e.DefBody(ds, Pr.K.wshl(), Pr.B.wshl()),
  +hu: e.DefBody(ds, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl())),
  +hshn: e.DefBody(ds, Pr.K.ushln(), Mc.Pt.u32_shn(Pr.K.ushl(), Pr.K.ushln()))) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ushln()}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shln(a, n))):
  match n:
    case 0n:
      +body = Mc.Pt.u32_shn(Pr.K.ushl(), Pr.K.ushln())
      +m_body = Mc.Pt.m_nat(Mc.Pt.v(0n), Mc.Pt.app(Mc.Pt.r(Pr.K.ushl()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ushln()), Mc.Pt.v(1n), Mc.Pt.v(0n))))
      +hw1 = e.walk.lam2(m_body, Nil{}, q1, Pr.T.u32(a), Nil{}, hq1, e.data.u32(a))
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(body, Nil{}, [El.Arg{q1, Pr.T.u32(a)}, El.Arg{q2, Pr.T.nat(0n)}]),
        El.Eval.walk(m_body, [Pr.T.u32(a)], [El.Arg{q2, Pr.T.nat(0n)}]), Some{Some{Pr.T.u32(a)}},
        e.walk.lam2(m_body, Nil{}, q1, Pr.T.u32(a), [El.Arg{q2, Pr.T.nat(0n)}], hq1, e.data.u32(a)),
        e.walk.m_nat.z(Mc.Pt.v(0n), Mc.Pt.app(Mc.Pt.r(Pr.K.ushl()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ushln()), Mc.Pt.v(1n), Mc.Pt.v(0n))), [Pr.T.u32(a)], q2, Nil{}, hq2))
      e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ushln()}, Pr.T.u32(a)}, Pr.T.nat(0n)}, Pr.T.u32(a),
        e.call2.step(ds, Pr.K.ushln(), body, q1, q2, Pr.T.u32(a), Pr.T.nat(0n), Pr.T.u32(a),
          hshn, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.u32(a), hq1, e.val.u32(ds, a)),
          e.arg_ok.live(ds, q2, Pr.T.nat(0n), hq2, e.val.nat(ds, 0n)), hw2))
    case 1n+m:
      +body = Mc.Pt.u32_shn(Pr.K.ushl(), Pr.K.ushln())
      +m_body = Mc.Pt.m_nat(Mc.Pt.v(0n), Mc.Pt.app(Mc.Pt.r(Pr.K.ushl()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ushln()), Mc.Pt.v(1n), Mc.Pt.v(0n))))
      +hw1 = e.walk.lam2(m_body, Nil{}, q1, Pr.T.u32(a), Nil{}, hq1, e.data.u32(a))
      +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ushln()), Pr.T.u32(a), Pr.T.nat(m))
      +u = U32.shln(a, m)
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(body, Nil{}, [El.Arg{q1, Pr.T.u32(a)}, El.Arg{q2, Pr.T.nat(1n+m)}]),
        El.Eval.walk(m_body, [Pr.T.u32(a)], [El.Arg{q2, Pr.T.nat(1n+m)}]), Some{Some{Mc.Pt.app(Mc.Pt.r(Pr.K.ushl()), sub)}},
        e.walk.lam2(m_body, Nil{}, q1, Pr.T.u32(a), [El.Arg{q2, Pr.T.nat(1n+m)}], hq1, e.data.u32(a)),
        e.walk.m_nat.s(Mc.Pt.v(0n), Mc.Pt.app(Mc.Pt.r(Pr.K.ushl()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ushln()), Mc.Pt.v(1n), Mc.Pt.v(0n))), [Pr.T.u32(a)], q2, m, Nil{}, hq2))
      e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ushln()}, Pr.T.u32(a)}, Pr.T.nat(1n+m)},
        Mc.Pt.app(Mc.Pt.r(Pr.K.ushl()), sub), Pr.T.u32(U32.shl(u)),
        e.call2.step(ds, Pr.K.ushln(), body, q1, q2, Pr.T.u32(a), Pr.T.nat(1n+m), Mc.Pt.app(Mc.Pt.r(Pr.K.ushl()), sub),
          hshn, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.u32(a), hq1, e.val.u32(ds, a)),
          e.arg_ok.live(ds, q2, Pr.T.nat(1n+m), hq2, e.val.nat(ds, 1n+m)), hw2),
        e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ushl()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.ushl()), Pr.T.u32(u)), Pr.T.u32(U32.shl(u)),
          e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.ushl()), sub, Pr.T.u32(u), {==},
            e.val.ref_waits(ds, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl()), hu, {==}),
            e.steps.of_steps(ds, sub, Pr.T.u32(u), ev.u32_shln(ds, m, a, Bk.Quan.Q1{}, Bk.Quan.Q1{}, {==}, {==}, hp, hs, hu, hshn))),
          e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ushl()), Pr.T.u32(u)), Pr.T.u32(U32.shl(u)),
            ev.u32_shl(ds, Bk.Quan.Q1{}, u, {==}, hp, hs, hu))))

def Pr.eval.u32_shln(ds, k, q1, q2, a, n, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.Ok.u32_shl(ds, Pr.K.ushl()), Pr.HasDef(ds, Pr.K.ushln(), Mc.Pt.u32_shn(Pr.K.ushl(), Pr.K.ushln())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shln(a, n))), r1, os => dshn =>
      p.pair_elim({Pr.K.ushl() == Pr.K.ushl() : List<&2, Word(8n)>},
        Pr.HasDef(ds, Pr.K.wshlp(), Pr.B.wshlp()) & Pr.HasDef(ds, Pr.K.wshl(), Pr.B.wshl()) & Pr.HasDef(ds, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shln(a, n))), os, _ => r2 =>
          p.pair_elim(Pr.HasDef(ds, Pr.K.wshlp(), Pr.B.wshlp()), Pr.HasDef(ds, Pr.K.wshl(), Pr.B.wshl()) & Pr.HasDef(ds, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl())),
            Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shln(a, n))), r2, d1 => r3 =>
              p.pair_elim(Pr.HasDef(ds, Pr.K.wshl(), Pr.B.wshl()), Pr.HasDef(ds, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl())),
                Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shln(a, n))), r3, d2 => d3 =>
                  p.eq_bang(List<&2, Word(8n)>, k, Pr.K.ushln(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shln(a, n))), ek)(ek2 =>
                    e.has_def_elim(ds, Pr.K.wshlp(), Pr.B.wshlp(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shln(a, n))), d1, hp =>
                      e.has_def_elim(ds, Pr.K.wshl(), Pr.B.wshl(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shln(a, n))), d2, hs =>
                        e.has_def_elim(ds, Pr.K.ushl(), Mc.Pt.u32_un(Pr.K.wshl()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shln(a, n))), d3, hu =>
                          e.has_def_elim(ds, Pr.K.ushln(), Mc.Pt.u32_shn(Pr.K.ushl(), Pr.K.ushln()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shln(a, n))), dshn, hshn => (
                            %Equal.sym(List<&2, Word(8n)>, k, Pr.K.ushln(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shln(a, n)))
                            ev.u32_shln(ds, n, a, q1, q2, hq1, hq2, hp, hs, hu, hshn)))))))))))

def ev.u32_shrn(+ds: List<&2, Bk.Def>, +n: Nat, +a: U32, +q1: Bk.Quan, +q2: Bk.Quan,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hp: e.DefBody(ds, Pr.K.wshrp(), Pr.B.wshrp()),
  +hs: e.DefBody(ds, Pr.K.wshr(), Pr.B.wshr()),
  +hu: e.DefBody(ds, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr())),
  +hshn: e.DefBody(ds, Pr.K.ushrn(), Mc.Pt.u32_shn(Pr.K.ushr(), Pr.K.ushrn()))) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ushrn()}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shrn(a, n))):
  match n:
    case 0n:
      +body = Mc.Pt.u32_shn(Pr.K.ushr(), Pr.K.ushrn())
      +m_body = Mc.Pt.m_nat(Mc.Pt.v(0n), Mc.Pt.app(Mc.Pt.r(Pr.K.ushr()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ushrn()), Mc.Pt.v(1n), Mc.Pt.v(0n))))
      +hw1 = e.walk.lam2(m_body, Nil{}, q1, Pr.T.u32(a), Nil{}, hq1, e.data.u32(a))
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(body, Nil{}, [El.Arg{q1, Pr.T.u32(a)}, El.Arg{q2, Pr.T.nat(0n)}]),
        El.Eval.walk(m_body, [Pr.T.u32(a)], [El.Arg{q2, Pr.T.nat(0n)}]), Some{Some{Pr.T.u32(a)}},
        e.walk.lam2(m_body, Nil{}, q1, Pr.T.u32(a), [El.Arg{q2, Pr.T.nat(0n)}], hq1, e.data.u32(a)),
        e.walk.m_nat.z(Mc.Pt.v(0n), Mc.Pt.app(Mc.Pt.r(Pr.K.ushr()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ushrn()), Mc.Pt.v(1n), Mc.Pt.v(0n))), [Pr.T.u32(a)], q2, Nil{}, hq2))
      e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ushrn()}, Pr.T.u32(a)}, Pr.T.nat(0n)}, Pr.T.u32(a),
        e.call2.step(ds, Pr.K.ushrn(), body, q1, q2, Pr.T.u32(a), Pr.T.nat(0n), Pr.T.u32(a),
          hshn, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.u32(a), hq1, e.val.u32(ds, a)),
          e.arg_ok.live(ds, q2, Pr.T.nat(0n), hq2, e.val.nat(ds, 0n)), hw2))
    case 1n+m:
      +body = Mc.Pt.u32_shn(Pr.K.ushr(), Pr.K.ushrn())
      +m_body = Mc.Pt.m_nat(Mc.Pt.v(0n), Mc.Pt.app(Mc.Pt.r(Pr.K.ushr()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ushrn()), Mc.Pt.v(1n), Mc.Pt.v(0n))))
      +hw1 = e.walk.lam2(m_body, Nil{}, q1, Pr.T.u32(a), Nil{}, hq1, e.data.u32(a))
      +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ushrn()), Pr.T.u32(a), Pr.T.nat(m))
      +u = U32.shrn(a, m)
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(body, Nil{}, [El.Arg{q1, Pr.T.u32(a)}, El.Arg{q2, Pr.T.nat(1n+m)}]),
        El.Eval.walk(m_body, [Pr.T.u32(a)], [El.Arg{q2, Pr.T.nat(1n+m)}]), Some{Some{Mc.Pt.app(Mc.Pt.r(Pr.K.ushr()), sub)}},
        e.walk.lam2(m_body, Nil{}, q1, Pr.T.u32(a), [El.Arg{q2, Pr.T.nat(1n+m)}], hq1, e.data.u32(a)),
        e.walk.m_nat.s(Mc.Pt.v(0n), Mc.Pt.app(Mc.Pt.r(Pr.K.ushr()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ushrn()), Mc.Pt.v(1n), Mc.Pt.v(0n))), [Pr.T.u32(a)], q2, m, Nil{}, hq2))
      e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ushrn()}, Pr.T.u32(a)}, Pr.T.nat(1n+m)},
        Mc.Pt.app(Mc.Pt.r(Pr.K.ushr()), sub), Pr.T.u32(U32.shr(u)),
        e.call2.step(ds, Pr.K.ushrn(), body, q1, q2, Pr.T.u32(a), Pr.T.nat(1n+m), Mc.Pt.app(Mc.Pt.r(Pr.K.ushr()), sub),
          hshn, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.u32(a), hq1, e.val.u32(ds, a)),
          e.arg_ok.live(ds, q2, Pr.T.nat(1n+m), hq2, e.val.nat(ds, 1n+m)), hw2),
        e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ushr()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.ushr()), Pr.T.u32(u)), Pr.T.u32(U32.shr(u)),
          e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.ushr()), sub, Pr.T.u32(u), {==},
            e.val.ref_waits(ds, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr()), hu, {==}),
            e.steps.of_steps(ds, sub, Pr.T.u32(u), ev.u32_shrn(ds, m, a, Bk.Quan.Q1{}, Bk.Quan.Q1{}, {==}, {==}, hp, hs, hu, hshn))),
          e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ushr()), Pr.T.u32(u)), Pr.T.u32(U32.shr(u)),
            ev.u32_shr(ds, Bk.Quan.Q1{}, u, {==}, hp, hs, hu))))

def Pr.eval.u32_shrn(ds, k, q1, q2, a, n, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.Ok.u32_shr(ds, Pr.K.ushr()), Pr.HasDef(ds, Pr.K.ushrn(), Mc.Pt.u32_shn(Pr.K.ushr(), Pr.K.ushrn())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shrn(a, n))), r1, os => dshn =>
      p.pair_elim({Pr.K.ushr() == Pr.K.ushr() : List<&2, Word(8n)>},
        Pr.HasDef(ds, Pr.K.wshrp(), Pr.B.wshrp()) & Pr.HasDef(ds, Pr.K.wshr(), Pr.B.wshr()) & Pr.HasDef(ds, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shrn(a, n))), os, _ => r2 =>
          p.pair_elim(Pr.HasDef(ds, Pr.K.wshrp(), Pr.B.wshrp()), Pr.HasDef(ds, Pr.K.wshr(), Pr.B.wshr()) & Pr.HasDef(ds, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr())),
            Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shrn(a, n))), r2, d1 => r3 =>
              p.pair_elim(Pr.HasDef(ds, Pr.K.wshr(), Pr.B.wshr()), Pr.HasDef(ds, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr())),
                Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shrn(a, n))), r3, d2 => d3 =>
                  p.eq_bang(List<&2, Word(8n)>, k, Pr.K.ushrn(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shrn(a, n))), ek)(ek2 =>
                    e.has_def_elim(ds, Pr.K.wshrp(), Pr.B.wshrp(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shrn(a, n))), d1, hp =>
                      e.has_def_elim(ds, Pr.K.wshr(), Pr.B.wshr(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shrn(a, n))), d2, hs =>
                        e.has_def_elim(ds, Pr.K.ushr(), Mc.Pt.u32_un(Pr.K.wshr()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shrn(a, n))), d3, hu =>
                          e.has_def_elim(ds, Pr.K.ushrn(), Mc.Pt.u32_shn(Pr.K.ushr(), Pr.K.ushrn()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shrn(a, n))), dshn, hshn => (
                            %Equal.sym(List<&2, Word(8n)>, k, Pr.K.ushrn(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.nat(n)}, Pr.T.u32(U32.shrn(a, n)))
                            ev.u32_shrn(ds, n, a, q1, q2, hq1, hq2, hp, hs, hu, hshn)))))))))))

def Pr.eval.u32_cmp(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, ou) = ok
  p.eq_bang(List<&2, Word(8n)>, k, Pr.K.ucmp(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.cmp(U32.cmp(a, b))), ek)(ek2 =>
    e.ok_ucmp_elim(ds, Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.cmp(U32.cmp(a, b))), ou, hbc => hf => hwc => huc => (
      %Equal.sym(List<&2, Word(8n)>, k, Pr.K.ucmp(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.cmp(U32.cmp(a, b)))
      ev.u32_cmp(ds, q1, q2, a, b, hq1, hq2, hbc, hf, hwc, huc))))

def Pr.eval.u32_is_eq(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()) & Pr.HasDef(ds, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_eq(a, b))), r1, ou => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()), Pr.HasDef(ds, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_eq(a, b))), r2, d1 => d2 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.ueq(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_eq(a, b))), ek)(ek2 =>
            e.ok_ucmp_elim(ds, Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_eq(a, b))), ou, hbc => hf => hwc => huc =>
              e.has_def_elim(ds, Pr.K.ceq(), Pr.B.ceq(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_eq(a, b))), d1, hceq =>
                e.has_def_elim(ds, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_eq(a, b))), d2, hueq => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.ueq(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_eq(a, b)))
                  ev.u32_is_eq(ds, q1, q2, a, b, hq1, hq2, hbc, hf, hwc, huc, hceq, hueq))))))))

def Pr.eval.u32_is_ne(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()) & Pr.HasDef(ds, Pr.K.bnot(), Pr.B.bnot()) & Pr.HasDef(ds, Pr.K.une(), Pr.B.une()),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ne(a, b))), r1, ou => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()), Pr.HasDef(ds, Pr.K.bnot(), Pr.B.bnot()) & Pr.HasDef(ds, Pr.K.une(), Pr.B.une()),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ne(a, b))), r2, d1 => r3 =>
          p.pair_elim(Pr.HasDef(ds, Pr.K.bnot(), Pr.B.bnot()), Pr.HasDef(ds, Pr.K.une(), Pr.B.une()),
            Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ne(a, b))), r3, d2 => d3 =>
              p.eq_bang(List<&2, Word(8n)>, k, Pr.K.une(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ne(a, b))), ek)(ek2 =>
                e.ok_ucmp_elim(ds, Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ne(a, b))), ou, hbc => hf => hwc => huc =>
                  e.has_def_elim(ds, Pr.K.ceq(), Pr.B.ceq(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ne(a, b))), d1, hceq =>
                    e.has_def_elim(ds, Pr.K.bnot(), Pr.B.bnot(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ne(a, b))), d2, hnot =>
                      e.has_def_elim(ds, Pr.K.une(), Pr.B.une(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ne(a, b))), d3, hune => (
                        %Equal.sym(List<&2, Word(8n)>, k, Pr.K.une(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ne(a, b)))
                        +inner = Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n))))
                        +hw1 = e.walk.lam(Mc.Pt.lam(inner), Nil{}, q1, Pr.T.u32(a), Nil{}, hq1)
                        +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Pr.T.u32(a), Pr.T.u32(b))
                        +eq_t = Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), sub)
                        +c = U32.cmp(a, b)
                        +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.une(), Nil{}, [El.Arg{q1, Pr.T.u32(a)}, El.Arg{q2, Pr.T.u32(b)}]),
                          El.Eval.walk(Mc.Pt.lam(inner), [Pr.T.u32(a)], [El.Arg{q2, Pr.T.u32(b)}]), Some{Some{Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), eq_t)}},
                          e.walk.lam(Mc.Pt.lam(inner), Nil{}, q1, Pr.T.u32(a), [El.Arg{q2, Pr.T.u32(b)}], hq1),
                          e.walk.lam(inner, [Pr.T.u32(a)], q2, Pr.T.u32(b), Nil{}, hq2))
                        e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.une()}, Pr.T.u32(a)}, Pr.T.u32(b)},
                          Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), eq_t), Pr.T.bool(Bool.not(Cmp.is_eq(c))),
                          e.call2.step(ds, Pr.K.une(), Pr.B.une(), q1, q2, Pr.T.u32(a), Pr.T.u32(b), Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), eq_t),
                            hune, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.u32(a), hq1, e.val.u32(ds, a)),
                            e.arg_ok.live(ds, q2, Pr.T.u32(b), hq2, e.val.u32(ds, b)), hw2),
                          e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), eq_t), Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Pr.T.bool(Cmp.is_eq(c))), Pr.T.bool(Bool.not(Cmp.is_eq(c))),
                            e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.bnot()), eq_t, Pr.T.bool(Cmp.is_eq(c)), {==},
                              e.val.ref_waits(ds, Pr.K.bnot(), Pr.B.bnot(), hnot, {==}),
                              e.steps0.trans(ds, eq_t, Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_eq(c)),
                                e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.ceq()), sub, Pr.T.cmp(c), {==},
                                  e.val.ref_waits(ds, Pr.K.ceq(), Pr.B.ceq(), hceq, {==}),
                                  e.steps.of_steps(ds, sub, Pr.T.cmp(c), ev.u32_cmp(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, hbc, hf, hwc, huc))),
                                e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_eq(c)), ev.cmp_is_eq(ds, c, hceq)))),
                            e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Pr.T.bool(Cmp.is_eq(c))), Pr.T.bool(Bool.not(Cmp.is_eq(c))),
                              ev.bool_not(ds, Bk.Quan.Q1{}, Cmp.is_eq(c), {==}, hnot)))))))))))))

def Pr.eval.u32_is_lt(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.clt(), Pr.B.clt()) & Pr.HasDef(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_lt(a, b))), r1, ou => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.clt(), Pr.B.clt()), Pr.HasDef(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_lt(a, b))), r2, d1 => d2 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.ult(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_lt(a, b))), ek)(ek2 =>
            e.ok_ucmp_elim(ds, Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_lt(a, b))), ou, hbc => hf => hwc => huc =>
              e.has_def_elim(ds, Pr.K.clt(), Pr.B.clt(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_lt(a, b))), d1, hclt =>
                e.has_def_elim(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_lt(a, b))), d2, hult => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.ult(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_lt(a, b)))
                  ev.u32_is_lt(ds, q1, q2, a, b, hq1, hq2, hbc, hf, hwc, huc, hclt, hult))))))))

def ev.rel_step(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kcmp: List<&2, Word(8n)>, +kck: List<&2, Word(8n)>,
  +q1: Bk.Quan, +q2: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  ha: Pr.IsVal(ds, a), hb: Pr.IsVal(ds, b), +hdef: e.DefBody(ds, k, Mc.Pt.rel(kcmp, kck))) ->
  {El.Eval.step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}) ==
   Some{Mc.Pt.app(Mc.Pt.r(kck), Mc.Pt.app_2(Mc.Pt.r(kcmp), a, b))} : Maybe<Bk.Term>}:
  +body = Mc.Pt.rel(kcmp, kck)
  +inner = Mc.Pt.app(Mc.Pt.r(kck), Mc.Pt.app_2(Mc.Pt.r(kcmp), Mc.Pt.v(1n), Mc.Pt.v(0n)))
  +hw1 = e.walk.lam(Mc.Pt.lam(inner), Nil{}, q1, a, Nil{}, hq1)
  +res = Mc.Pt.app(Mc.Pt.r(kck), Mc.Pt.app_2(Mc.Pt.r(kcmp), a, b))
  +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(body, Nil{}, [El.Arg{q1, a}, El.Arg{q2, b}]),
    El.Eval.walk(Mc.Pt.lam(inner), [a], [El.Arg{q2, b}]), Some{Some{res}},
    e.walk.lam(Mc.Pt.lam(inner), Nil{}, q1, a, [El.Arg{q2, b}], hq1),
    e.walk.lam(inner, [a], q2, b, Nil{}, hq2))
  e.call2.step(ds, k, body, q1, q2, a, b, res, hdef, {==}, hw1,
    e.arg_ok.live(ds, q1, a, hq1, ha), e.arg_ok.live(ds, q2, b, hq2, hb), hw2)

def Pr.eval.u32_is_le(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.cle(), Pr.B.cle()) & Pr.HasDef(ds, Pr.K.ule(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cle())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_le(a, b))), r1, ou => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.cle(), Pr.B.cle()), Pr.HasDef(ds, Pr.K.ule(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cle())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_le(a, b))), r2, d1 => d2 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.ule(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_le(a, b))), ek)(ek2 =>
            e.ok_ucmp_elim(ds, Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_le(a, b))), ou, hbc => hf => hwc => huc =>
              e.has_def_elim(ds, Pr.K.cle(), Pr.B.cle(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_le(a, b))), d1, hck =>
                e.has_def_elim(ds, Pr.K.ule(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cle()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_le(a, b))), d2, hrel => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.ule(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_le(a, b)))
                  +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Pr.T.u32(a), Pr.T.u32(b))
                  +c = U32.cmp(a, b)
                  e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ule()}, Pr.T.u32(a)}, Pr.T.u32(b)},
                    Mc.Pt.app(Mc.Pt.r(Pr.K.cle()), sub), Pr.T.bool(Cmp.is_le(c)),
                    ev.rel_step(ds, Pr.K.ule(), Pr.K.ucmp(), Pr.K.cle(), q1, q2, Pr.T.u32(a), Pr.T.u32(b), hq1, hq2, e.val.u32(ds, a), e.val.u32(ds, b), hrel),
                    e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cle()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.cle()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_le(c)),
                      e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.cle()), sub, Pr.T.cmp(c), {==}, e.val.ref_waits(ds, Pr.K.cle(), Pr.B.cle(), hck, {==}),
                        e.steps.of_steps(ds, sub, Pr.T.cmp(c), ev.u32_cmp(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, hbc, hf, hwc, huc))),
                      e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cle()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_le(c)), ev.cmp_is_le(ds, c, hck)))))))))))

def Pr.eval.u32_is_gt(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.cgt(), Pr.B.cgt()) & Pr.HasDef(ds, Pr.K.ugt(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cgt())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_gt(a, b))), r1, ou => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.cgt(), Pr.B.cgt()), Pr.HasDef(ds, Pr.K.ugt(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cgt())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_gt(a, b))), r2, d1 => d2 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.ugt(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_gt(a, b))), ek)(ek2 =>
            e.ok_ucmp_elim(ds, Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_gt(a, b))), ou, hbc => hf => hwc => huc =>
              e.has_def_elim(ds, Pr.K.cgt(), Pr.B.cgt(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_gt(a, b))), d1, hck =>
                e.has_def_elim(ds, Pr.K.ugt(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cgt()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_gt(a, b))), d2, hrel => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.ugt(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_gt(a, b)))
                  +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Pr.T.u32(a), Pr.T.u32(b))
                  +c = U32.cmp(a, b)
                  e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.ugt()}, Pr.T.u32(a)}, Pr.T.u32(b)},
                    Mc.Pt.app(Mc.Pt.r(Pr.K.cgt()), sub), Pr.T.bool(Cmp.is_gt(c)),
                    ev.rel_step(ds, Pr.K.ugt(), Pr.K.ucmp(), Pr.K.cgt(), q1, q2, Pr.T.u32(a), Pr.T.u32(b), hq1, hq2, e.val.u32(ds, a), e.val.u32(ds, b), hrel),
                    e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cgt()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.cgt()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_gt(c)),
                      e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.cgt()), sub, Pr.T.cmp(c), {==}, e.val.ref_waits(ds, Pr.K.cgt(), Pr.B.cgt(), hck, {==}),
                        e.steps.of_steps(ds, sub, Pr.T.cmp(c), ev.u32_cmp(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, hbc, hf, hwc, huc))),
                      e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cgt()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_gt(c)), ev.cmp_is_gt(ds, c, hck)))))))))))

def Pr.eval.u32_is_ge(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.cge(), Pr.B.cge()) & Pr.HasDef(ds, Pr.K.uge(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cge())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ge(a, b))), r1, ou => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.cge(), Pr.B.cge()), Pr.HasDef(ds, Pr.K.uge(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cge())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ge(a, b))), r2, d1 => d2 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.uge(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ge(a, b))), ek)(ek2 =>
            e.ok_ucmp_elim(ds, Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ge(a, b))), ou, hbc => hf => hwc => huc =>
              e.has_def_elim(ds, Pr.K.cge(), Pr.B.cge(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ge(a, b))), d1, hck =>
                e.has_def_elim(ds, Pr.K.uge(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cge()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ge(a, b))), d2, hrel => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.uge(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.u32(a)}, Pr.T.u32(b)}, Pr.T.bool(U32.is_ge(a, b)))
                  +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Pr.T.u32(a), Pr.T.u32(b))
                  +c = U32.cmp(a, b)
                  e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.uge()}, Pr.T.u32(a)}, Pr.T.u32(b)},
                    Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), sub), Pr.T.bool(Cmp.is_ge(c)),
                    ev.rel_step(ds, Pr.K.uge(), Pr.K.ucmp(), Pr.K.cge(), q1, q2, Pr.T.u32(a), Pr.T.u32(b), hq1, hq2, e.val.u32(ds, a), e.val.u32(ds, b), hrel),
                    e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_ge(c)),
                      e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.cge()), sub, Pr.T.cmp(c), {==}, e.val.ref_waits(ds, Pr.K.cge(), Pr.B.cge(), hck, {==}),
                        e.steps.of_steps(ds, sub, Pr.T.cmp(c), ev.u32_cmp(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, a, b, {==}, {==}, hbc, hf, hwc, huc))),
                      e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_ge(c)), ev.cmp_is_ge(ds, c, hck)))))))))))

def ev.byte_is_eq(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q1: Bk.Quan, +q2: Bk.Quan, +a: Word(8n), +b: Word(8n),
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hbc: e.DefBody(ds, Pr.K.bcmp(), Pr.B.bcmp()),
  +hf: e.DefBody(ds, Pr.K.wcmpf(), Pr.B.wcmpf()),
  +hwc: e.DefBody(ds, Pr.K.wcmp(), Pr.B.wcmp()),
  +hceq: e.DefBody(ds, Pr.K.ceq(), Pr.B.ceq()),
  +hbeq: e.DefBody(ds, k, Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp()))) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.byte(a)}, Pr.T.byte(b)}, Pr.T.bool(Sd.Byte.is_eq(a, b))):
  +body = Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())
  +inner = Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Mc.Pt.nat(8n), Mc.Pt.v(1n), Mc.Pt.v(0n)))
  +hw1 = e.walk.lam(Mc.Pt.lam(inner), Nil{}, q1, Pr.T.byte(a), Nil{}, hq1)
  +sub = Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Pr.T.nat(8n), Pr.T.byte(a), Pr.T.byte(b))
  +c = Word.cmp(8n, a, b)
  +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(body, Nil{}, [El.Arg{q1, Pr.T.byte(a)}, El.Arg{q2, Pr.T.byte(b)}]),
    El.Eval.walk(Mc.Pt.lam(inner), [Pr.T.byte(a)], [El.Arg{q2, Pr.T.byte(b)}]), Some{Some{Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), sub)}},
    e.walk.lam(Mc.Pt.lam(inner), Nil{}, q1, Pr.T.byte(a), [El.Arg{q2, Pr.T.byte(b)}], hq1),
    e.walk.lam(inner, [Pr.T.byte(a)], q2, Pr.T.byte(b), Nil{}, hq2))
  e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.byte(a)}, Pr.T.byte(b)},
    Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), sub), Pr.T.bool(Cmp.is_eq(c)),
    e.call2.step(ds, k, body, q1, q2, Pr.T.byte(a), Pr.T.byte(b), Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), sub),
      hbeq, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.byte(a), hq1, e.val.byte(ds, a)),
      e.arg_ok.live(ds, q2, Pr.T.byte(b), hq2, e.val.byte(ds, b)), hw2),
    e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_eq(c)),
      e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.ceq()), sub, Pr.T.cmp(c), {==}, e.val.ref_waits(ds, Pr.K.ceq(), Pr.B.ceq(), hceq, {==}),
        e.steps.of_steps(ds, sub, Pr.T.cmp(c), ev.word_cmp(ds, 8n, a, b, hbc, hf, hwc))),
      e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_eq(c)), ev.cmp_is_eq(ds, c, hceq))))

def Pr.eval.byte_is_eq(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ow, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()), Pr.HasDef(ds, k, Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.byte(a)}, Pr.T.byte(b)}, Pr.T.bool(Sd.Byte.is_eq(a, b))), r1, d1 => d2 =>
      e.ok_wcmp_elim(ds, Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.byte(a)}, Pr.T.byte(b)}, Pr.T.bool(Sd.Byte.is_eq(a, b))), ow, hbc => hf => hwc =>
        e.has_def_elim(ds, Pr.K.ceq(), Pr.B.ceq(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.byte(a)}, Pr.T.byte(b)}, Pr.T.bool(Sd.Byte.is_eq(a, b))), d1, hceq =>
          e.has_def_elim(ds, k, Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.byte(a)}, Pr.T.byte(b)}, Pr.T.bool(Sd.Byte.is_eq(a, b))), d2, hbeq =>
            ev.byte_is_eq(ds, k, q1, q2, a, b, hq1, hq2, hbc, hf, hwc, hceq, hbeq)))))


# =============================================================================
# Section 5b: Nat, Word.to_nat, Name.is_eq, Bool.and/or (Laws 32..42)
# =============================================================================

# Nat.add, Nat.sub, Nat.cmp, Nat.max
# ----------------------------------

def ev.nat_add(+ds: List<&2, Bk.Def>, +a: Nat, +b: Nat, +q1: Bk.Quan, +q2: Bk.Quan,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hb: e.DefBody(ds, Pr.K.nadd(), Pr.B.nadd())) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nadd()}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.nat(Nat.add(a, b))):
  match a:
    case 0n:
      +hz = Mc.Pt.lam(Mc.Pt.v(0n))
      +hs = Mc.Pt.lam(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.nadd()), Mc.Pt.v(1n), Mc.Pt.v(0n))))
      +hw1 = e.walk.m_nat.z(hz, hs, Nil{}, q1, Nil{}, hq1)
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.nadd(), Nil{}, [El.Arg{q1, Pr.T.nat(0n)}, El.Arg{q2, Pr.T.nat(b)}]),
        El.Eval.walk(hz, Nil{}, [El.Arg{q2, Pr.T.nat(b)}]), Some{Some{Pr.T.nat(b)}},
        e.walk.m_nat.z(hz, hs, Nil{}, q1, [El.Arg{q2, Pr.T.nat(b)}], hq1),
        e.walk.lam(Mc.Pt.v(0n), Nil{}, q2, Pr.T.nat(b), Nil{}, hq2))
      e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nadd()}, Pr.T.nat(0n)}, Pr.T.nat(b)}, Pr.T.nat(b),
        e.call2.step(ds, Pr.K.nadd(), Pr.B.nadd(), q1, q2, Pr.T.nat(0n), Pr.T.nat(b), Pr.T.nat(b),
          hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.nat(0n), hq1, e.val.nat(ds, 0n)),
          e.arg_ok.live(ds, q2, Pr.T.nat(b), hq2, e.val.nat(ds, b)), hw2))
    case 1n+p:
      +hz = Mc.Pt.lam(Mc.Pt.v(0n))
      +hs = Mc.Pt.lam(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.nadd()), Mc.Pt.v(1n), Mc.Pt.v(0n))))
      +hw1 = e.walk.m_nat.s(hz, hs, Nil{}, q1, p, Nil{}, hq1)
      +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.nadd()), Pr.T.nat(p), Pr.T.nat(b))
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.nadd(), Nil{}, [El.Arg{q1, Pr.T.nat(1n+p)}, El.Arg{q2, Pr.T.nat(b)}]),
        El.Eval.walk(hs, [Pr.T.nat(p)], [El.Arg{q2, Pr.T.nat(b)}]), Some{Some{Mc.Pt.c1(Mc.Img.name.succ(), sub)}},
        e.walk.m_nat.s(hz, hs, Nil{}, q1, p, [El.Arg{q2, Pr.T.nat(b)}], hq1),
        e.walk.lam(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.nadd()), Mc.Pt.v(1n), Mc.Pt.v(0n))), [Pr.T.nat(p)], q2, Pr.T.nat(b), Nil{}, hq2))
      e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nadd()}, Pr.T.nat(1n+p)}, Pr.T.nat(b)},
        Mc.Pt.c1(Mc.Img.name.succ(), sub), Pr.T.nat(1n+Nat.add(p, b)),
        e.call2.step(ds, Pr.K.nadd(), Pr.B.nadd(), q1, q2, Pr.T.nat(1n+p), Pr.T.nat(b), Mc.Pt.c1(Mc.Img.name.succ(), sub),
          hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.nat(1n+p), hq1, e.val.nat(ds, 1n+p)),
          e.arg_ok.live(ds, q2, Pr.T.nat(b), hq2, e.val.nat(ds, b)), hw2),
        e.steps0.c1(ds, Mc.Img.name.succ(), sub, Pr.T.nat(Nat.add(p, b)),
          e.steps.of_steps(ds, sub, Pr.T.nat(Nat.add(p, b)), ev.nat_add(ds, p, b, Bk.Quan.Q1{}, Bk.Quan.Q1{}, {==}, {==}, hb))))

def Pr.eval.nat_add(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, d1) = ok
  p.eq_bang(List<&2, Word(8n)>, k, Pr.K.nadd(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.nat(Nat.add(a, b))), ek)(ek2 =>
    e.has_def_elim(ds, Pr.K.nadd(), Pr.B.nadd(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.nat(Nat.add(a, b))), d1, hb => (
      %Equal.sym(List<&2, Word(8n)>, k, Pr.K.nadd(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.nat(Nat.add(a, b)))
      ev.nat_add(ds, a, b, q1, q2, hq1, hq2, hb))))

def ev.nat_sub(+ds: List<&2, Bk.Def>, +a: Nat, +b: Nat, +q1: Bk.Quan, +q2: Bk.Quan,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hb: e.DefBody(ds, Pr.K.nsub(), Pr.B.nsub())) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nsub()}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.nat(Nat.sub(a, b))):
  match a b:
    case 0n _:
      +hz = Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero()))
      +hs = Mc.Pt.m_nat(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(Pr.K.nsub()), Mc.Pt.v(1n), Mc.Pt.v(0n)))
      +hw1 = e.walk.m_nat2.z(hz, hs, Nil{}, q1, Nil{}, hq1)
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.nsub(), Nil{}, [El.Arg{q1, Pr.T.nat(0n)}, El.Arg{q2, Pr.T.nat(b)}]),
        El.Eval.walk(hz, Nil{}, [El.Arg{q2, Pr.T.nat(b)}]), Some{Some{Pr.T.nat(0n)}},
        e.walk.m_nat2.z(hz, hs, Nil{}, q1, [El.Arg{q2, Pr.T.nat(b)}], hq1),
        e.walk.lam(Mc.Pt.c0(Mc.Img.name.zero()), Nil{}, q2, Pr.T.nat(b), Nil{}, hq2))
      e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nsub()}, Pr.T.nat(0n)}, Pr.T.nat(b)}, Pr.T.nat(0n),
        e.call2.step(ds, Pr.K.nsub(), Pr.B.nsub(), q1, q2, Pr.T.nat(0n), Pr.T.nat(b), Pr.T.nat(0n),
          hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.nat(0n), hq1, e.val.nat(ds, 0n)),
          e.arg_ok.live(ds, q2, Pr.T.nat(b), hq2, e.val.nat(ds, b)), hw2))
    case 1n+p 0n:
      +hz = Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero()))
      +hs = Mc.Pt.m_nat(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(Pr.K.nsub()), Mc.Pt.v(1n), Mc.Pt.v(0n)))
      +hw1 = e.walk.m_nat2.s(hz, hs, Nil{}, q1, p, Nil{}, hq1)
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.nsub(), Nil{}, [El.Arg{q1, Pr.T.nat(1n+p)}, El.Arg{q2, Pr.T.nat(0n)}]),
        El.Eval.walk(hs, [Pr.T.nat(p)], [El.Arg{q2, Pr.T.nat(0n)}]), Some{Some{Pr.T.nat(1n+p)}},
        e.walk.m_nat2.s(hz, hs, Nil{}, q1, p, [El.Arg{q2, Pr.T.nat(0n)}], hq1),
        e.walk.m_nat.z(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(Pr.K.nsub()), Mc.Pt.v(1n), Mc.Pt.v(0n)), [Pr.T.nat(p)], q2, Nil{}, hq2))
      e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nsub()}, Pr.T.nat(1n+p)}, Pr.T.nat(0n)}, Pr.T.nat(1n+p),
        e.call2.step(ds, Pr.K.nsub(), Pr.B.nsub(), q1, q2, Pr.T.nat(1n+p), Pr.T.nat(0n), Pr.T.nat(1n+p),
          hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.nat(1n+p), hq1, e.val.nat(ds, 1n+p)),
          e.arg_ok.live(ds, q2, Pr.T.nat(0n), hq2, e.val.nat(ds, 0n)), hw2))
    case 1n+p 1n+m:
      +hz = Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero()))
      +hs = Mc.Pt.m_nat(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(Pr.K.nsub()), Mc.Pt.v(1n), Mc.Pt.v(0n)))
      +hw1 = e.walk.m_nat2.s(hz, hs, Nil{}, q1, p, Nil{}, hq1)
      +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.nsub()), Pr.T.nat(p), Pr.T.nat(m))
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.nsub(), Nil{}, [El.Arg{q1, Pr.T.nat(1n+p)}, El.Arg{q2, Pr.T.nat(1n+m)}]),
        El.Eval.walk(hs, [Pr.T.nat(p)], [El.Arg{q2, Pr.T.nat(1n+m)}]), Some{Some{sub}},
        e.walk.m_nat2.s(hz, hs, Nil{}, q1, p, [El.Arg{q2, Pr.T.nat(1n+m)}], hq1),
        e.walk.m_nat.s(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(Pr.K.nsub()), Mc.Pt.v(1n), Mc.Pt.v(0n)), [Pr.T.nat(p)], q2, m, Nil{}, hq2))
      e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nsub()}, Pr.T.nat(1n+p)}, Pr.T.nat(1n+m)},
        sub, Pr.T.nat(Nat.sub(p, m)),
        e.call2.step(ds, Pr.K.nsub(), Pr.B.nsub(), q1, q2, Pr.T.nat(1n+p), Pr.T.nat(1n+m), sub,
          hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.nat(1n+p), hq1, e.val.nat(ds, 1n+p)),
          e.arg_ok.live(ds, q2, Pr.T.nat(1n+m), hq2, e.val.nat(ds, 1n+m)), hw2),
        e.steps.of_steps(ds, sub, Pr.T.nat(Nat.sub(p, m)), ev.nat_sub(ds, p, m, Bk.Quan.Q1{}, Bk.Quan.Q1{}, {==}, {==}, hb)))

def Pr.eval.nat_sub(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, d1) = ok
  p.eq_bang(List<&2, Word(8n)>, k, Pr.K.nsub(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.nat(Nat.sub(a, b))), ek)(ek2 =>
    e.has_def_elim(ds, Pr.K.nsub(), Pr.B.nsub(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.nat(Nat.sub(a, b))), d1, hb => (
      %Equal.sym(List<&2, Word(8n)>, k, Pr.K.nsub(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.nat(Nat.sub(a, b)))
      ev.nat_sub(ds, a, b, q1, q2, hq1, hq2, hb))))

def ev.nat_cmp(+ds: List<&2, Bk.Def>, +a: Nat, +b: Nat,
  +hb: e.DefBody(ds, Pr.K.ncmp(), Pr.B.ncmp())) ->
  Pr.Steps(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.ncmp()), Pr.T.nat(a), Pr.T.nat(b)), Pr.T.cmp(Nat.cmp(a, b))):
  match a b:
    case 0n 0n:
      e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.ncmp()), Pr.T.nat(0n), Pr.T.nat(0n)), Pr.T.cmp(EQ{}),
        e.call2.step(ds, Pr.K.ncmp(), Pr.B.ncmp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(0n), Pr.T.nat(0n), Pr.T.cmp(EQ{}),
          hb, {==}, {==}, e.val.nat(ds, 0n), e.val.nat(ds, 0n), {==}))
    case 0n 1n+m:
      e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.ncmp()), Pr.T.nat(0n), Pr.T.nat(1n+m)), Pr.T.cmp(LT{}),
        e.call2.step(ds, Pr.K.ncmp(), Pr.B.ncmp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(0n), Pr.T.nat(1n+m), Pr.T.cmp(LT{}),
          hb, {==}, {==}, e.val.nat(ds, 0n), e.val.nat(ds, 1n+m), {==}))
    case 1n+p 0n:
      e.steps.of_step(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.ncmp()), Pr.T.nat(1n+p), Pr.T.nat(0n)), Pr.T.cmp(GT{}),
        e.call2.step(ds, Pr.K.ncmp(), Pr.B.ncmp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(1n+p), Pr.T.nat(0n), Pr.T.cmp(GT{}),
          hb, {==}, {==}, e.val.nat(ds, 1n+p), e.val.nat(ds, 0n), {==}))
    case 1n+p 1n+m:
      +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ncmp()), Pr.T.nat(p), Pr.T.nat(m))
      e.steps.step_then(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.ncmp()), Pr.T.nat(1n+p), Pr.T.nat(1n+m)),
        sub, Pr.T.cmp(Nat.cmp(p, m)),
        e.call2.step(ds, Pr.K.ncmp(), Pr.B.ncmp(), Bk.Quan.Q1{}, Bk.Quan.Q1{}, Pr.T.nat(1n+p), Pr.T.nat(1n+m), sub,
          hb, {==}, {==}, e.val.nat(ds, 1n+p), e.val.nat(ds, 1n+m), {==}),
        e.steps.of_steps(ds, sub, Pr.T.cmp(Nat.cmp(p, m)), ev.nat_cmp(ds, p, m, hb)))

def Pr.eval.nat_is_eq(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.ncmp(), Pr.B.ncmp()), Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()) & Pr.HasDef(ds, Pr.K.neq(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.ceq())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_eq(a, b))), r1, d1 => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()), Pr.HasDef(ds, Pr.K.neq(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.ceq())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_eq(a, b))), r2, d2 => d3 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.neq(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_eq(a, b))), ek)(ek2 =>
            e.has_def_elim(ds, Pr.K.ncmp(), Pr.B.ncmp(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_eq(a, b))), d1, hnc =>
              e.has_def_elim(ds, Pr.K.ceq(), Pr.B.ceq(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_eq(a, b))), d2, hck =>
                e.has_def_elim(ds, Pr.K.neq(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.ceq()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_eq(a, b))), d3, hrel => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.neq(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_eq(a, b)))
                  +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ncmp()), Pr.T.nat(a), Pr.T.nat(b))
                  +c = Nat.cmp(a, b)
                  e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.neq()}, Pr.T.nat(a)}, Pr.T.nat(b)},
                    Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), sub), Pr.T.bool(Cmp.is_eq(c)),
                    ev.rel_step(ds, Pr.K.neq(), Pr.K.ncmp(), Pr.K.ceq(), q1, q2, Pr.T.nat(a), Pr.T.nat(b), hq1, hq2, e.val.nat(ds, a), e.val.nat(ds, b), hrel),
                    e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_eq(c)),
                      e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.ceq()), sub, Pr.T.cmp(c), {==}, e.val.ref_waits(ds, Pr.K.ceq(), Pr.B.ceq(), hck, {==}),
                        e.steps.of_steps(ds, sub, Pr.T.cmp(c), ev.nat_cmp(ds, a, b, hnc))),
                      e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_eq(c)), ev.cmp_is_eq(ds, c, hck)))))))))))

def Pr.eval.nat_is_lt(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.ncmp(), Pr.B.ncmp()), Pr.HasDef(ds, Pr.K.clt(), Pr.B.clt()) & Pr.HasDef(ds, Pr.K.nlt(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.clt())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_lt(a, b))), r1, d1 => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.clt(), Pr.B.clt()), Pr.HasDef(ds, Pr.K.nlt(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.clt())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_lt(a, b))), r2, d2 => d3 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.nlt(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_lt(a, b))), ek)(ek2 =>
            e.has_def_elim(ds, Pr.K.ncmp(), Pr.B.ncmp(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_lt(a, b))), d1, hnc =>
              e.has_def_elim(ds, Pr.K.clt(), Pr.B.clt(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_lt(a, b))), d2, hck =>
                e.has_def_elim(ds, Pr.K.nlt(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.clt()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_lt(a, b))), d3, hrel => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.nlt(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_lt(a, b)))
                  +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ncmp()), Pr.T.nat(a), Pr.T.nat(b))
                  +c = Nat.cmp(a, b)
                  e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nlt()}, Pr.T.nat(a)}, Pr.T.nat(b)},
                    Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), sub), Pr.T.bool(Cmp.is_lt(c)),
                    ev.rel_step(ds, Pr.K.nlt(), Pr.K.ncmp(), Pr.K.clt(), q1, q2, Pr.T.nat(a), Pr.T.nat(b), hq1, hq2, e.val.nat(ds, a), e.val.nat(ds, b), hrel),
                    e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_lt(c)),
                      e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.clt()), sub, Pr.T.cmp(c), {==}, e.val.ref_waits(ds, Pr.K.clt(), Pr.B.clt(), hck, {==}),
                        e.steps.of_steps(ds, sub, Pr.T.cmp(c), ev.nat_cmp(ds, a, b, hnc))),
                      e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_lt(c)), ev.cmp_is_lt(ds, c, hck)))))))))))

def Pr.eval.nat_is_ge(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.ncmp(), Pr.B.ncmp()), Pr.HasDef(ds, Pr.K.cge(), Pr.B.cge()) & Pr.HasDef(ds, Pr.K.nge(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.cge())),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_ge(a, b))), r1, d1 => r2 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.cge(), Pr.B.cge()), Pr.HasDef(ds, Pr.K.nge(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.cge())),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_ge(a, b))), r2, d2 => d3 =>
          p.eq_bang(List<&2, Word(8n)>, k, Pr.K.nge(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_ge(a, b))), ek)(ek2 =>
            e.has_def_elim(ds, Pr.K.ncmp(), Pr.B.ncmp(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_ge(a, b))), d1, hnc =>
              e.has_def_elim(ds, Pr.K.cge(), Pr.B.cge(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_ge(a, b))), d2, hck =>
                e.has_def_elim(ds, Pr.K.nge(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.cge()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_ge(a, b))), d3, hrel => (
                  %Equal.sym(List<&2, Word(8n)>, k, Pr.K.nge(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.bool(Nat.is_ge(a, b)))
                  +sub = Mc.Pt.app_2(Mc.Pt.r(Pr.K.ncmp()), Pr.T.nat(a), Pr.T.nat(b))
                  +c = Nat.cmp(a, b)
                  e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nge()}, Pr.T.nat(a)}, Pr.T.nat(b)},
                    Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), sub), Pr.T.bool(Cmp.is_ge(c)),
                    ev.rel_step(ds, Pr.K.nge(), Pr.K.ncmp(), Pr.K.cge(), q1, q2, Pr.T.nat(a), Pr.T.nat(b), hq1, hq2, e.val.nat(ds, a), e.val.nat(ds, b), hrel),
                    e.steps0.trans(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), sub), Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_ge(c)),
                      e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.cge()), sub, Pr.T.cmp(c), {==}, e.val.ref_waits(ds, Pr.K.cge(), Pr.B.cge(), hck, {==}),
                        e.steps.of_steps(ds, sub, Pr.T.cmp(c), ev.nat_cmp(ds, a, b, hnc))),
                      e.steps.of_steps(ds, Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), Pr.T.cmp(c)), Pr.T.bool(Cmp.is_ge(c)), ev.cmp_is_ge(ds, c, hck)))))))))))

def ev.nat_max(+ds: List<&2, Bk.Def>, +a: Nat, +b: Nat, +q1: Bk.Quan, +q2: Bk.Quan,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool},
  +hb: e.DefBody(ds, Pr.K.nmax(), Pr.B.nmax())) ->
  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nmax()}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.nat(Nat.max(a, b))):
  match a b:
    case 0n _:
      +hz = Mc.Pt.lam2(Mc.Pt.v(0n))
      +hs = Mc.Pt.m_nat2(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.r(Pr.K.nmax()), Mc.Pt.v(1n)), Mc.Pt.v(0n))))
      +hw1 = e.walk.m_nat2.z(hz, hs, Nil{}, q1, Nil{}, hq1)
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.nmax(), Nil{}, [El.Arg{q1, Pr.T.nat(0n)}, El.Arg{q2, Pr.T.nat(b)}]),
        El.Eval.walk(hz, Nil{}, [El.Arg{q2, Pr.T.nat(b)}]), Some{Some{Pr.T.nat(b)}},
        e.walk.m_nat2.z(hz, hs, Nil{}, q1, [El.Arg{q2, Pr.T.nat(b)}], hq1),
        e.walk.lam2(Mc.Pt.v(0n), Nil{}, q2, Pr.T.nat(b), Nil{}, hq2, e.data.nat(b)))
      e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nmax()}, Pr.T.nat(0n)}, Pr.T.nat(b)}, Pr.T.nat(b),
        e.call2.step(ds, Pr.K.nmax(), Pr.B.nmax(), q1, q2, Pr.T.nat(0n), Pr.T.nat(b), Pr.T.nat(b),
          hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.nat(0n), hq1, e.val.nat(ds, 0n)),
          e.arg_ok.live(ds, q2, Pr.T.nat(b), hq2, e.val.nat(ds, b)), hw2))
    case 1n+p 0n:
      +hz = Mc.Pt.lam2(Mc.Pt.v(0n))
      +hs = Mc.Pt.m_nat2(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.r(Pr.K.nmax()), Mc.Pt.v(1n)), Mc.Pt.v(0n))))
      +hw1 = e.walk.m_nat2.s(hz, hs, Nil{}, q1, p, Nil{}, hq1)
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.nmax(), Nil{}, [El.Arg{q1, Pr.T.nat(1n+p)}, El.Arg{q2, Pr.T.nat(0n)}]),
        El.Eval.walk(hs, [Pr.T.nat(p)], [El.Arg{q2, Pr.T.nat(0n)}]), Some{Some{Pr.T.nat(1n+p)}},
        e.walk.m_nat2.s(hz, hs, Nil{}, q1, p, [El.Arg{q2, Pr.T.nat(0n)}], hq1),
        e.walk.m_nat2.z(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.r(Pr.K.nmax()), Mc.Pt.v(1n)), Mc.Pt.v(0n))), [Pr.T.nat(p)], q2, Nil{}, hq2))
      e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nmax()}, Pr.T.nat(1n+p)}, Pr.T.nat(0n)}, Pr.T.nat(1n+p),
        e.call2.step(ds, Pr.K.nmax(), Pr.B.nmax(), q1, q2, Pr.T.nat(1n+p), Pr.T.nat(0n), Pr.T.nat(1n+p),
          hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.nat(1n+p), hq1, e.val.nat(ds, 1n+p)),
          e.arg_ok.live(ds, q2, Pr.T.nat(0n), hq2, e.val.nat(ds, 0n)), hw2))
    case 1n+p 1n+m:
      +hz = Mc.Pt.lam2(Mc.Pt.v(0n))
      +hs = Mc.Pt.m_nat2(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.r(Pr.K.nmax()), Mc.Pt.v(1n)), Mc.Pt.v(0n))))
      +hw1 = e.walk.m_nat2.s(hz, hs, Nil{}, q1, p, Nil{}, hq1)
      +sub = Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.r(Pr.K.nmax()), Pr.T.nat(p)), Pr.T.nat(m))
      +hw2 = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.walk(Pr.B.nmax(), Nil{}, [El.Arg{q1, Pr.T.nat(1n+p)}, El.Arg{q2, Pr.T.nat(1n+m)}]),
        El.Eval.walk(hs, [Pr.T.nat(p)], [El.Arg{q2, Pr.T.nat(1n+m)}]), Some{Some{Mc.Pt.c1(Mc.Img.name.succ(), sub)}},
        e.walk.m_nat2.s(hz, hs, Nil{}, q1, p, [El.Arg{q2, Pr.T.nat(1n+m)}], hq1),
        e.walk.m_nat2.s(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.r(Pr.K.nmax()), Mc.Pt.v(1n)), Mc.Pt.v(0n))), [Pr.T.nat(p)], q2, m, Nil{}, hq2))
      e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{Pr.K.nmax()}, Pr.T.nat(1n+p)}, Pr.T.nat(1n+m)},
        Mc.Pt.c1(Mc.Img.name.succ(), sub), Pr.T.nat(1n+Nat.max(p, m)),
        e.call2.step(ds, Pr.K.nmax(), Pr.B.nmax(), q1, q2, Pr.T.nat(1n+p), Pr.T.nat(1n+m), Mc.Pt.c1(Mc.Img.name.succ(), sub),
          hb, {==}, hw1, e.arg_ok.live(ds, q1, Pr.T.nat(1n+p), hq1, e.val.nat(ds, 1n+p)),
          e.arg_ok.live(ds, q2, Pr.T.nat(1n+m), hq2, e.val.nat(ds, 1n+m)), hw2),
        e.steps0.c1(ds, Mc.Img.name.succ(), sub, Pr.T.nat(Nat.max(p, m)),
          e.steps.of_steps(ds, sub, Pr.T.nat(Nat.max(p, m)), ev.nat_max(ds, p, m, Bk.Quan.Q2{}, Bk.Quan.Q2{}, {==}, {==}, hb))))

def Pr.eval.nat_max(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, d1) = ok
  p.eq_bang(List<&2, Word(8n)>, k, Pr.K.nmax(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.nat(Nat.max(a, b))), ek)(ek2 =>
    e.has_def_elim(ds, Pr.K.nmax(), Pr.B.nmax(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.nat(Nat.max(a, b))), d1, hb => (
      %Equal.sym(List<&2, Word(8n)>, k, Pr.K.nmax(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.nat(a)}, Pr.T.nat(b)}, Pr.T.nat(Nat.max(a, b)))
      ev.nat_max(ds, a, b, q1, q2, hq1, hq2, hb))))

def Pr.eval.word_to_nat(ds, k, q1, q2, n, w, hq1, hq2, ok):
  (ek, r1) = ok
  p.pair_elim(Pr.HasDef(ds, Pr.K.ndbl(), Pr.B.ndbl()), Pr.HasDef(ds, Pr.K.wtnat(), Pr.B.wtnat()),
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.word(n, w)}, Pr.T.nat(Word.to_nat(n, w))), r1, d1 => d2 =>
      p.eq_bang(List<&2, Word(8n)>, k, Pr.K.wtnat(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.word(n, w)}, Pr.T.nat(Word.to_nat(n, w))), ek)(ek2 =>
        e.has_def_elim(ds, Pr.K.ndbl(), Pr.B.ndbl(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.word(n, w)}, Pr.T.nat(Word.to_nat(n, w))), d1, hndbl =>
          e.has_def_elim(ds, Pr.K.wtnat(), Pr.B.wtnat(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nat(n)}, Pr.T.word(n, w)}, Pr.T.nat(Word.to_nat(n, w))), d2, hwtnat => (
            %Equal.sym(List<&2, Word(8n)>, k, Pr.K.wtnat(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.nat(n)}, Pr.T.word(n, w)}, Pr.T.nat(Word.to_nat(n, w)))
            ev.word_to_nat(ds, n, w, q1, q2, hq1, hq2, hndbl, hwtnat))))))

# NamePair & Name.is_eq
# ---------------------

def Pr.name_pair.of_names(ds, xs, ys):
  match xs ys:
    case Nil{} Nil{}:
      Pr.NamePair.NilNil{{==}, {==}, {==}}
    case Nil{} Con{+y, +yr}:
      Pr.NamePair.NilCon{Pr.T.byte(y), Pr.T.name(yr), {==}, {==}, e.val.byte(ds, y), e.val.name(ds, yr), {==}}
    case Con{+x, +xr} Nil{}:
      Pr.NamePair.ConNil{Pr.T.byte(x), Pr.T.name(xr), {==}, {==}, e.val.byte(ds, x), e.val.name(ds, xr), {==}}
    case Con{+x, +xr} Con{+y, +yr}:
      Pr.NamePair.ConCon{x, y, Pr.T.name(xr), Pr.T.name(yr), Sd.Name.is_eq(xr, yr), {==}, {==}, Pr.name_pair.of_names(ds, xr, yr), {==}}

def e.walk.neq_nil_1(+kbeq: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, q1: Bk.Quan, +hq1: {El.Quan.live(q1) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q1, Pr.T.nil()}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  match q1:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{Bk.Quan.Q0{}, Pr.T.nil()}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, hq1)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def e.walk.neq_con_1(+kbeq: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, q1: Bk.Quan, -h: Bk.Term, -t: Bk.Term, +hq1: {El.Quan.live(q1) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q1, Pr.T.con(h, t)}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  match q1:
    case Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{Bk.Quan.Q0{}, Pr.T.con(h, t)}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, hq1)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def e.walk.neq_nn(+kbeq: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, q1: Bk.Quan, q2: Bk.Quan,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q1, Pr.T.nil()}, El.Arg{q2, Pr.T.nil()}]) == Some{Some{Pr.T.bool(True{})}} : Maybe<Maybe<Bk.Term>>}:
  match q1 q2:
    case Bk.Quan.Q0{} _:
      K.bool.ff({El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{Bk.Quan.Q0{}, Pr.T.nil()}, El.Arg{q2, Pr.T.nil()}]) == Some{Some{Pr.T.bool(True{})}} : Maybe<Maybe<Bk.Term>>}, hq1)
    case _ Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q1, Pr.T.nil()}, El.Arg{Bk.Quan.Q0{}, Pr.T.nil()}]) == Some{Some{Pr.T.bool(True{})}} : Maybe<Maybe<Bk.Term>>}, hq2)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def e.walk.neq_nc(+kbeq: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, q1: Bk.Quan, q2: Bk.Quan, +h: Bk.Term, +t: Bk.Term,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q1, Pr.T.nil()}, El.Arg{q2, Pr.T.con(h, t)}]) == Some{Some{Pr.T.bool(False{})}} : Maybe<Maybe<Bk.Term>>}:
  match q1 q2:
    case Bk.Quan.Q0{} _:
      K.bool.ff({El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{Bk.Quan.Q0{}, Pr.T.nil()}, El.Arg{q2, Pr.T.con(h, t)}]) == Some{Some{Pr.T.bool(False{})}} : Maybe<Maybe<Bk.Term>>}, hq1)
    case _ Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q1, Pr.T.nil()}, El.Arg{Bk.Quan.Q0{}, Pr.T.con(h, t)}]) == Some{Some{Pr.T.bool(False{})}} : Maybe<Maybe<Bk.Term>>}, hq2)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def e.walk.neq_cn(+kbeq: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, q1: Bk.Quan, q2: Bk.Quan, +h: Bk.Term, +t: Bk.Term,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q1, Pr.T.con(h, t)}, El.Arg{q2, Pr.T.nil()}]) == Some{Some{Pr.T.bool(False{})}} : Maybe<Maybe<Bk.Term>>}:
  match q1 q2:
    case Bk.Quan.Q0{} _:
      K.bool.ff({El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{Bk.Quan.Q0{}, Pr.T.con(h, t)}, El.Arg{q2, Pr.T.nil()}]) == Some{Some{Pr.T.bool(False{})}} : Maybe<Maybe<Bk.Term>>}, hq1)
    case _ Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q1, Pr.T.con(h, t)}, El.Arg{Bk.Quan.Q0{}, Pr.T.nil()}]) == Some{Some{Pr.T.bool(False{})}} : Maybe<Maybe<Bk.Term>>}, hq2)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def e.walk.neq_cc(+kbeq: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, q1: Bk.Quan, q2: Bk.Quan, +ha: Bk.Term, +ta: Bk.Term, +hb: Bk.Term, +tb: Bk.Term,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool}) ->
  {El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q1, Pr.T.con(ha, ta)}, El.Arg{q2, Pr.T.con(hb, tb)}]) ==
   Some{Some{Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), Mc.Pt.app_2(Mc.Pt.r(kbeq), ha, hb), Mc.Pt.app_2(Mc.Pt.r(k), ta, tb))}} : Maybe<Maybe<Bk.Term>>}:
  match q1 q2:
    case Bk.Quan.Q0{} _:
      K.bool.ff({El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{Bk.Quan.Q0{}, Pr.T.con(ha, ta)}, El.Arg{q2, Pr.T.con(hb, tb)}]) == Some{Some{Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), Mc.Pt.app_2(Mc.Pt.r(kbeq), ha, hb), Mc.Pt.app_2(Mc.Pt.r(k), ta, tb))}} : Maybe<Maybe<Bk.Term>>}, hq1)
    case _ Bk.Quan.Q0{}:
      K.bool.ff({El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q1, Pr.T.con(ha, ta)}, El.Arg{Bk.Quan.Q0{}, Pr.T.con(hb, tb)}]) == Some{Some{Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), Mc.Pt.app_2(Mc.Pt.r(kbeq), ha, hb), Mc.Pt.app_2(Mc.Pt.r(k), ta, tb))}} : Maybe<Maybe<Bk.Term>>}, hq2)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def e.walk.band_1(b: Bool) ->
  {El.Eval.walk(Pr.B.band(), Nil{}, [El.Arg{Bk.Quan.Q1{}, Pr.T.bool(b)}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def ev.name_is_eq.go(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -eq: Bool,
  +k: List<&2, Word(8n)>, +kbeq: List<&2, Word(8n)>,
  +hand: e.DefBody(ds, Pr.K.band(), Pr.B.band()),
  +hbc: e.DefBody(ds, Pr.K.bcmp(), Pr.B.bcmp()),
  +hf: e.DefBody(ds, Pr.K.wcmpf(), Pr.B.wcmpf()),
  +hwc: e.DefBody(ds, Pr.K.wcmp(), Pr.B.wcmp()),
  +hceq: e.DefBody(ds, Pr.K.ceq(), Pr.B.ceq()),
  +hbeq: e.DefBody(ds, kbeq, Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())),
  +hneq: e.DefBody(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k)),
  np: Pr.NamePair(ds, a, b, eq),
  +q1: Bk.Quan, +q2: Bk.Quan,
  +hq1: {El.Quan.live(q1) == True{} : Bool}, +hq2: {El.Quan.live(q2) == True{} : Bool}) ->
  Pr.IsVal(ds, a) & Pr.IsVal(ds, b) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)):
  match np:
    case Pr.NamePair.NilNil{+ea, +eb, +ee}:
      %Equal.sym(Bk.Term, a, Pr.T.nil(), ea) : Pr.IsVal(ds, _) & Pr.IsVal(ds, b) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, _}, b}, Pr.T.bool(eq))
      %Equal.sym(Bk.Term, b, Pr.T.nil(), eb) : Pr.IsVal(ds, Pr.T.nil()) & Pr.IsVal(ds, _) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nil()}, _}, Pr.T.bool(eq))
      %Equal.sym(Bool, eq, True{}, ee) : Pr.IsVal(ds, Pr.T.nil()) & Pr.IsVal(ds, Pr.T.nil()) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nil()}, Pr.T.nil()}, Pr.T.bool(_))
      (e.val.c0(ds, Pg.Program.name.nil()), (e.val.c0(ds, Pg.Program.name.nil()),
        e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nil()}, Pr.T.nil()}, Pr.T.bool(True{}),
          e.call2.step(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), q1, q2, Pr.T.nil(), Pr.T.nil(), Pr.T.bool(True{}),
            hneq, {==}, e.walk.neq_nil_1(kbeq, k, q1, hq1),
            e.arg_ok.live(ds, q1, Pr.T.nil(), hq1, e.val.c0(ds, Pg.Program.name.nil())),
            e.arg_ok.live(ds, q2, Pr.T.nil(), hq2, e.val.c0(ds, Pg.Program.name.nil())),
            e.walk.neq_nn(kbeq, k, q1, q2, hq1, hq2)))))
    case Pr.NamePair.NilCon{+h, +t, +ea, +eb, hh, ht, +ee}:
      e.val_elim(ds, Pr.T.con(h, t), Pr.IsVal(ds, a) & Pr.IsVal(ds, b) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)),
        e.val.c2(ds, Pg.Program.name.con(), h, t, hh, ht), sb => vb => (
          %Equal.sym(Bk.Term, a, Pr.T.nil(), ea) : Pr.IsVal(ds, _) & Pr.IsVal(ds, b) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, _}, b}, Pr.T.bool(eq))
          %Equal.sym(Bk.Term, b, Pr.T.con(h, t), eb) : Pr.IsVal(ds, Pr.T.nil()) & Pr.IsVal(ds, _) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nil()}, _}, Pr.T.bool(eq))
          %Equal.sym(Bool, eq, False{}, ee) : Pr.IsVal(ds, Pr.T.nil()) & Pr.IsVal(ds, Pr.T.con(h, t)) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nil()}, Pr.T.con(h, t)}, Pr.T.bool(_))
          (e.val.c0(ds, Pg.Program.name.nil()), ((sb, vb),
            e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.nil()}, Pr.T.con(h, t)}, Pr.T.bool(False{}),
              e.call2.step(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), q1, q2, Pr.T.nil(), Pr.T.con(h, t), Pr.T.bool(False{}),
                hneq, {==}, e.walk.neq_nil_1(kbeq, k, q1, hq1),
                e.arg_ok.live(ds, q1, Pr.T.nil(), hq1, e.val.c0(ds, Pg.Program.name.nil())),
                e.arg_ok.live(ds, q2, Pr.T.con(h, t), hq2, (sb, vb)),
                e.walk.neq_nc(kbeq, k, q1, q2, h, t, hq1, hq2)))))))
    case Pr.NamePair.ConNil{+h, +t, +ea, +eb, hh, ht, +ee}:
      e.val_elim(ds, Pr.T.con(h, t), Pr.IsVal(ds, a) & Pr.IsVal(ds, b) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)),
        e.val.c2(ds, Pg.Program.name.con(), h, t, hh, ht), sa => va => (
          %Equal.sym(Bk.Term, a, Pr.T.con(h, t), ea) : Pr.IsVal(ds, _) & Pr.IsVal(ds, b) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, _}, b}, Pr.T.bool(eq))
          %Equal.sym(Bk.Term, b, Pr.T.nil(), eb) : Pr.IsVal(ds, Pr.T.con(h, t)) & Pr.IsVal(ds, _) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.con(h, t)}, _}, Pr.T.bool(eq))
          %Equal.sym(Bool, eq, False{}, ee) : Pr.IsVal(ds, Pr.T.con(h, t)) & Pr.IsVal(ds, Pr.T.nil()) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.con(h, t)}, Pr.T.nil()}, Pr.T.bool(_))
          ((sa, va), (e.val.c0(ds, Pg.Program.name.nil()),
            e.steps.of_step(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.con(h, t)}, Pr.T.nil()}, Pr.T.bool(False{}),
              e.call2.step(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), q1, q2, Pr.T.con(h, t), Pr.T.nil(), Pr.T.bool(False{}),
                hneq, {==}, e.walk.neq_con_1(kbeq, k, q1, h, t, hq1),
                e.arg_ok.live(ds, q1, Pr.T.con(h, t), hq1, (sa, va)),
                e.arg_ok.live(ds, q2, Pr.T.nil(), hq2, e.val.c0(ds, Pg.Program.name.nil())),
                e.walk.neq_cn(kbeq, k, q1, q2, h, t, hq1, hq2)))))))
    case Pr.NamePair.ConCon{+xa, +xb, +ta, +tb, +r, +ea, +eb, rest, +ee}:
      p.pair_elim(Pr.IsVal(ds, ta), Pr.IsVal(ds, tb) & Pr.Steps(ds, Mc.Pt.app_2(Mc.Pt.r(k), ta, tb), Pr.T.bool(r)),
        Pr.IsVal(ds, a) & Pr.IsVal(ds, b) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)),
        ev.name_is_eq.go(ds, ta, tb, r, k, kbeq, hand, hbc, hf, hwc, hceq, hbeq, hneq, rest, Bk.Quan.Q1{}, Bk.Quan.Q1{}, {==}, {==}),
        hvta => ih1 =>
        p.pair_elim(Pr.IsVal(ds, tb), Pr.Steps(ds, Mc.Pt.app_2(Mc.Pt.r(k), ta, tb), Pr.T.bool(r)),
          Pr.IsVal(ds, a) & Pr.IsVal(ds, b) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)), ih1, hvtb => ih_s =>
          e.val_elim(ds, Pr.T.con(Pr.T.byte(xa), ta), Pr.IsVal(ds, a) & Pr.IsVal(ds, b) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)),
            e.val.c2(ds, Pg.Program.name.con(), Pr.T.byte(xa), ta, e.val.byte(ds, xa), hvta), saa => vaa =>
          e.val_elim(ds, Pr.T.con(Pr.T.byte(xb), tb), Pr.IsVal(ds, a) & Pr.IsVal(ds, b) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)),
            e.val.c2(ds, Pg.Program.name.con(), Pr.T.byte(xb), tb, e.val.byte(ds, xb), hvtb), sbb => vbb => (
              %Equal.sym(Bk.Term, a, Pr.T.con(Pr.T.byte(xa), ta), ea) : Pr.IsVal(ds, _) & Pr.IsVal(ds, b) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, _}, b}, Pr.T.bool(eq))
              %Equal.sym(Bk.Term, b, Pr.T.con(Pr.T.byte(xb), tb), eb) : Pr.IsVal(ds, Pr.T.con(Pr.T.byte(xa), ta)) & Pr.IsVal(ds, _) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.con(Pr.T.byte(xa), ta)}, _}, Pr.T.bool(eq))
              %Equal.sym(Bool, eq, Sd.Byte.is_eq(xa, xb) && r, ee) : Pr.IsVal(ds, Pr.T.con(Pr.T.byte(xa), ta)) & Pr.IsVal(ds, Pr.T.con(Pr.T.byte(xb), tb)) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.con(Pr.T.byte(xa), ta)}, Pr.T.con(Pr.T.byte(xb), tb)}, Pr.T.bool(_))
              +be = Sd.Byte.is_eq(xa, xb)
              +beq_t = Mc.Pt.app_2(Mc.Pt.r(kbeq), Pr.T.byte(xa), Pr.T.byte(xb))
              +rec_t = Mc.Pt.app_2(Mc.Pt.r(k), ta, tb)
              +and1 = Mc.Pt.app(Mc.Pt.r(Pr.K.band()), Pr.T.bool(be))
              ((saa, vaa), ((sbb, vbb),
                p.pair_elim(Pr.IsVal(ds, and1), {El.Eval.vals(ds, and1, True{}) == True{} : Bool},
                  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.con(Pr.T.byte(xa), ta)}, Pr.T.con(Pr.T.byte(xb), tb)}, Pr.T.bool(be && r)),
                  e.call1.val(ds, Pr.K.band(), Pr.B.band(), Bk.Quan.Q1{}, Pr.T.bool(be), hand, {==}, e.val.bool(ds, be),
                    e.walk.band_1(be)),
                  hva => _ =>
                    e.steps.step_then(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.con(Pr.T.byte(xa), ta)}, Pr.T.con(Pr.T.byte(xb), tb)},
                      Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), beq_t, rec_t), Pr.T.bool(be && r),
                      e.call2.step(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), q1, q2, Pr.T.con(Pr.T.byte(xa), ta), Pr.T.con(Pr.T.byte(xb), tb),
                        Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), beq_t, rec_t), hneq, {==}, e.walk.neq_con_1(kbeq, k, q1, Pr.T.byte(xa), ta, hq1),
                        e.arg_ok.live(ds, q1, Pr.T.con(Pr.T.byte(xa), ta), hq1, (saa, vaa)),
                        e.arg_ok.live(ds, q2, Pr.T.con(Pr.T.byte(xb), tb), hq2, (sbb, vbb)),
                        e.walk.neq_cc(kbeq, k, q1, q2, Pr.T.byte(xa), ta, Pr.T.byte(xb), tb, hq1, hq2)),
                      e.steps0.trans(ds, Mc.Pt.app_2(Mc.Pt.r(Pr.K.band()), beq_t, rec_t), Mc.Pt.app(and1, rec_t), Pr.T.bool(be && r),
                        e.steps0.app_f(ds, Bk.Quan.Q1{}, Mc.Pt.app(Mc.Pt.r(Pr.K.band()), beq_t), and1, rec_t,
                          e.steps0.app_x(ds, Bk.Quan.Q1{}, Mc.Pt.r(Pr.K.band()), beq_t, Pr.T.bool(be), {==},
                            e.val.ref_waits(ds, Pr.K.band(), Pr.B.band(), hand, {==}),
                            e.steps.of_steps(ds, beq_t, Pr.T.bool(be), ev.byte_is_eq(ds, kbeq, Bk.Quan.Q1{}, Bk.Quan.Q1{}, xa, xb, {==}, {==}, hbc, hf, hwc, hceq, hbeq)))),
                        e.steps0.trans(ds, Mc.Pt.app(and1, rec_t), Mc.Pt.app(and1, Pr.T.bool(r)), Pr.T.bool(be && r),
                          e.steps0.app_x(ds, Bk.Quan.Q1{}, and1, rec_t, Pr.T.bool(r), {==}, hva,
                            e.steps.of_steps(ds, rec_t, Pr.T.bool(r), ih_s)),
                          e.steps.of_steps(ds, Mc.Pt.app(and1, Pr.T.bool(r)), Pr.T.bool(be && r),
                            ev.bool_and(ds, Bk.Quan.Q1{}, Bk.Quan.Q1{}, be, r, {==}, {==}, hand)))))))))))))

def Pr.eval.name_is_eq(ds, k, q1, q2, a, b, eq, hq1, hq2, ok, np):
  (kbeq0, r1) = ok
  e.list_byte_bang(kbeq => (Pr.HasDef(ds, Pr.K.band(), Pr.B.band()) & Pr.Ok.byte_is_eq(ds, kbeq) &
    Pr.HasDef(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k))) -> Pr.NamePair(ds, a, b, eq) ->
    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)), kbeq0, kbeq => r2 => np1 =>
      p.pair_elim(Pr.HasDef(ds, Pr.K.band(), Pr.B.band()), Pr.Ok.byte_is_eq(ds, kbeq) & Pr.HasDef(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k)),
        Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)), r2, d1 => r3 =>
          p.pair_elim(Pr.Ok.byte_is_eq(ds, kbeq), Pr.HasDef(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k)),
            Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)), r3, ob => dneq =>
              p.pair_elim(Pr.Ok.wcmp(ds), Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()) & Pr.HasDef(ds, kbeq, Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())),
                Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)), ob, ow => r4 =>
                  p.pair_elim(Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()), Pr.HasDef(ds, kbeq, Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())),
                    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)), r4, dceq => dbeq =>
                      e.has_def_elim(ds, Pr.K.band(), Pr.B.band(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)), d1, hand =>
                        e.ok_wcmp_elim(ds, Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)), ow, hbc => hf => hwc =>
                          e.has_def_elim(ds, Pr.K.ceq(), Pr.B.ceq(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)), dceq, hceq =>
                            e.has_def_elim(ds, kbeq, Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp()), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)), dbeq, hbeq =>
                              e.has_def_elim(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)), dneq, hneq =>
                                p.pair_elim(Pr.IsVal(ds, a), Pr.IsVal(ds, b) & Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)),
                                  Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)),
                                  ev.name_is_eq.go(ds, a, b, eq, k, kbeq, hand, hbc, hf, hwc, hceq, hbeq, hneq, np1, q1, q2, hq1, hq2),
                                  _ => r5 => p.pair_elim(Pr.IsVal(ds, b), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)),
                                    Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, a}, b}, Pr.T.bool(eq)), r5, _ => st => st))))))))))))(r1, np)

def Pr.eval.bool_and(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, d1) = ok
  p.eq_bang(List<&2, Word(8n)>, k, Pr.K.band(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.bool(a)}, Pr.T.bool(b)}, Pr.T.bool(Bool.and(a, b))), ek)(ek2 =>
    e.has_def_elim(ds, Pr.K.band(), Pr.B.band(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.bool(a)}, Pr.T.bool(b)}, Pr.T.bool(Bool.and(a, b))), d1, hb => (
      %Equal.sym(List<&2, Word(8n)>, k, Pr.K.band(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.bool(a)}, Pr.T.bool(b)}, Pr.T.bool(Bool.and(a, b)))
      ev.bool_and(ds, q1, q2, a, b, hq1, hq2, hb))))

def Pr.eval.bool_or(ds, k, q1, q2, a, b, hq1, hq2, ok):
  (ek, d1) = ok
  p.eq_bang(List<&2, Word(8n)>, k, Pr.K.bor(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.bool(a)}, Pr.T.bool(b)}, Pr.T.bool(Bool.or(a, b))), ek)(ek2 =>
    e.has_def_elim(ds, Pr.K.bor(), Pr.B.bor(), Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{k}, Pr.T.bool(a)}, Pr.T.bool(b)}, Pr.T.bool(Bool.or(a, b))), d1, hb => (
      %Equal.sym(List<&2, Word(8n)>, k, Pr.K.bor(), ek2) : Pr.Steps(ds, Bk.Term.App{q2, Bk.Term.App{q1, Bk.Term.Ref{_}, Pr.T.bool(a)}, Pr.T.bool(b)}, Pr.T.bool(Bool.or(a, b)))
      ev.bool_or(ds, q1, q2, a, b, hq1, hq2, hb))))

# =====================================================================
# Section 6: Partial application (Law 43: Pr.eval_partial, IDs 12..36)
# =====================================================================

def e.PGoal(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +q: Bk.Quan, +x: Bk.Term) -> Type:
  {El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}) == Some{None{}} : Maybe<Maybe<Bk.Term>>} &
    Pr.IsVal(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x})

def e.word_bang(+n: Nat, -P: Word(n) -> Type, w: Word(n), f: @+x: Word(n) -> P(x)) -> P(w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          f(WNil{})
    case 1n+p:
      match w:
        case WCon{b, r}:
          e.bool_bang(b1 => (@+x: Word(1n+p) -> P(x)) -> P(WCon{b1, r}), b, b1 => f1 =>
            e.word_bang(p, r1 => (@+x: Word(1n+p) -> P(x)) -> P(WCon{b1, r1}), r, r1 => f2 => f2(WCon{b1, r1}))(f1))(f)

def e.u32_bang(-P: U32 -> Type, u: U32, f: @+x: U32 -> P(x)) -> P(u):
  match u:
    case U32{w}:
      e.word_bang(32n, w1 => (@+x: U32 -> P(x)) -> P(U32{w1}), w, w1 => f1 => f1(U32{w1}))(f)

def e.drop1(-A: Type, -B: Type, x: A & B) -> B:
  p.pair_elim(A, B, B, x, _ => b => b)

def e.partial_of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +b: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +hb: e.DefBody(ds, k, b),
  +hw0: {El.Eval.walk(b, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  hx: Pr.IsVal(ds, x),
  +hw1: {El.Eval.walk(b, Nil{}, [El.Arg{q, x}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
  e.PGoal(ds, k, q, x):
  +hcw = Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}),
    El.Eval.walk(b, Nil{}, [El.Arg{q, x}]), Some{None{}},
    e.callWalk_head(ds, k, b, [El.Arg{q, x}], hb), hw1)
  p.pair_elim(Pr.IsVal(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}),
    {El.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}, True{}) == True{} : Bool},
    e.PGoal(ds, k, q, x),
    e.call1.val(ds, k, b, q, x, hb, hw0, e.arg_ok.live(ds, q, x, hq, hx), hw1),
    hv => _ => (hcw, hv))

def e.k_body(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +k0: List<&2, Word(8n)>, +b: Bk.Term,
  +q: Bk.Quan, +x: Bk.Term, ek: {k == k0 : List<&2, Word(8n)>}, hd: Pr.HasDef(ds, k0, b),
  f: @+hb: e.DefBody(ds, k0, b) -> e.PGoal(ds, k0, q, x)) -> e.PGoal(ds, k, q, x):
  p.eq_bang(List<&2, Word(8n)>, k, k0, e.PGoal(ds, k, q, x), ek)(ek2 =>
    e.has_def_elim(ds, k0, b, e.PGoal(ds, k, q, x), hd, hb => (
      %Equal.sym(List<&2, Word(8n)>, k, k0, ek2) : e.PGoal(ds, _, q, x)
      f(hb))))

def e.partial.u32_m1.go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +r: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.m_u32(r)), a: U32,
  ex1: {x == Pr.T.u32(a) : Bk.Term},
  hw1: @+w: Word(32n) -> {El.Eval.walk(r, [Pr.T.word(32n, w)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> e.PGoal(ds, k, q, x):
  match a:
    case U32{+w}:
      p.eq_bang(Bk.Term, x, Pr.T.u32(U32{w}), e.PGoal(ds, k, q, x), ex1)(ex2 => (
        %Equal.sym(Bk.Term, x, Pr.T.u32(U32{w}), ex2) : e.PGoal(ds, k, q, _)
        e.partial_of(ds, k, Mc.Pt.m_u32(r), q, Pr.T.u32(U32{w}), hq, hb, {==}, e.val.u32(ds, U32{w}),
          Equal.trans(Maybe<Maybe<Bk.Term>>,
            El.Eval.walk(Mc.Pt.m_u32(r), Nil{}, [El.Arg{q, Pr.T.u32(U32{w})}]),
            El.Eval.walk(r, [Pr.T.word(32n, w)], Nil{}), Some{None{}},
            e.walk.m_u32(r, Nil{}, q, w, Nil{}, hq), hw1(w)))))

def e.partial.u32_m1(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +r: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.m_u32(r)),
  hw1: @+w: Word(32n) -> {El.Eval.walk(r, [Pr.T.word(32n, w)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ax: &a:U32 -> {x == Pr.T.u32(a) : Bk.Term}) -> e.PGoal(ds, k, q, x):
  p.sig_elim(U32, a => {x == Pr.T.u32(a) : Bk.Term}, e.PGoal(ds, k, q, x), ax, a0 => ex =>
    e.u32_bang(a => {x == Pr.T.u32(a) : Bk.Term} ->
      (@+w: Word(32n) -> {El.Eval.walk(r, [Pr.T.word(32n, w)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
      e.PGoal(ds, k, q, x), a0, a => ex1 => hw1a => e.partial.u32_m1.go(ds, k, r, q, x, hq, hb, a, ex1, hw1a))(ex, hw1))

def e.partial.u32_m2.go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +r: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.m_u32_2(r)), a: U32,
  ex1: {x == Pr.T.u32(a) : Bk.Term},
  hw1: @+w: Word(32n) -> {El.Eval.walk(r, [Pr.T.word(32n, w)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> e.PGoal(ds, k, q, x):
  match a:
    case U32{+w}:
      p.eq_bang(Bk.Term, x, Pr.T.u32(U32{w}), e.PGoal(ds, k, q, x), ex1)(ex2 => (
        %Equal.sym(Bk.Term, x, Pr.T.u32(U32{w}), ex2) : e.PGoal(ds, k, q, _)
        e.partial_of(ds, k, Mc.Pt.m_u32_2(r), q, Pr.T.u32(U32{w}), hq, hb, {==}, e.val.u32(ds, U32{w}),
          Equal.trans(Maybe<Maybe<Bk.Term>>,
            El.Eval.walk(Mc.Pt.m_u32_2(r), Nil{}, [El.Arg{q, Pr.T.u32(U32{w})}]),
            El.Eval.walk(r, [Pr.T.word(32n, w)], Nil{}), Some{None{}},
            e.walk.m_u32_2(r, Nil{}, q, w, Nil{}, hq), hw1(w)))))

def e.partial.u32_m2(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +r: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.m_u32_2(r)),
  hw1: @+w: Word(32n) -> {El.Eval.walk(r, [Pr.T.word(32n, w)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ax: &a:U32 -> {x == Pr.T.u32(a) : Bk.Term}) -> e.PGoal(ds, k, q, x):
  p.sig_elim(U32, a => {x == Pr.T.u32(a) : Bk.Term}, e.PGoal(ds, k, q, x), ax, a0 => ex =>
    e.u32_bang(a => {x == Pr.T.u32(a) : Bk.Term} ->
      (@+w: Word(32n) -> {El.Eval.walk(r, [Pr.T.word(32n, w)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
      e.PGoal(ds, k, q, x), a0, a => ex1 => hw1a => e.partial.u32_m2.go(ds, k, r, q, x, hq, hb, a, ex1, hw1a))(ex, hw1))

def e.partial.u32_lam2(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +r: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.lam2(r)),
  hw1: @+a: U32 -> {El.Eval.walk(r, [Pr.T.u32(a)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ax: &a:U32 -> {x == Pr.T.u32(a) : Bk.Term}) -> e.PGoal(ds, k, q, x):
  (a0, ex) = ax
  e.u32_bang(a => {x == Pr.T.u32(a) : Bk.Term} ->
    (@+a1: U32 -> {El.Eval.walk(r, [Pr.T.u32(a1)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
    e.PGoal(ds, k, q, x), a0, a => ex1 => hw1a =>
    p.eq_bang(Bk.Term, x, Pr.T.u32(a), e.PGoal(ds, k, q, x), ex1)(ex2 => (
      %Equal.sym(Bk.Term, x, Pr.T.u32(a), ex2) : e.PGoal(ds, k, q, _)
      e.partial_of(ds, k, Mc.Pt.lam2(r), q, Pr.T.u32(a), hq, hb, {==}, e.val.u32(ds, a),
        Equal.trans(Maybe<Maybe<Bk.Term>>,
          El.Eval.walk(Mc.Pt.lam2(r), Nil{}, [El.Arg{q, Pr.T.u32(a)}]),
          El.Eval.walk(r, [Pr.T.u32(a)], Nil{}), Some{None{}},
          e.walk.lam2(r, Nil{}, q, Pr.T.u32(a), Nil{}, hq, e.data.u32(a)), hw1a(a))))))(ex, hw1)

def e.partial.u32_lam(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +r: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.lam(r)),
  hw1: @+a: U32 -> {El.Eval.walk(r, [Pr.T.u32(a)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ax: &a:U32 -> {x == Pr.T.u32(a) : Bk.Term}) -> e.PGoal(ds, k, q, x):
  (a0, ex) = ax
  e.u32_bang(a => {x == Pr.T.u32(a) : Bk.Term} ->
    (@+a1: U32 -> {El.Eval.walk(r, [Pr.T.u32(a1)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
    e.PGoal(ds, k, q, x), a0, a => ex1 => hw1a =>
    p.eq_bang(Bk.Term, x, Pr.T.u32(a), e.PGoal(ds, k, q, x), ex1)(ex2 => (
      %Equal.sym(Bk.Term, x, Pr.T.u32(a), ex2) : e.PGoal(ds, k, q, _)
      e.partial_of(ds, k, Mc.Pt.lam(r), q, Pr.T.u32(a), hq, hb, {==}, e.val.u32(ds, a),
        Equal.trans(Maybe<Maybe<Bk.Term>>,
          El.Eval.walk(Mc.Pt.lam(r), Nil{}, [El.Arg{q, Pr.T.u32(a)}]),
          El.Eval.walk(r, [Pr.T.u32(a)], Nil{}), Some{None{}},
          e.walk.lam(r, Nil{}, q, Pr.T.u32(a), Nil{}, hq), hw1a(a))))))(ex, hw1)

def e.partial.byte_lam(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +r: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.lam(r)),
  hw1: @+b: Word(8n) -> {El.Eval.walk(r, [Pr.T.byte(b)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ax: &b:Word(8n) -> {x == Pr.T.byte(b) : Bk.Term}) -> e.PGoal(ds, k, q, x):
  (b0, ex) = ax
  e.word_bang(8n, b => {x == Pr.T.byte(b) : Bk.Term} ->
    (@+b1: Word(8n) -> {El.Eval.walk(r, [Pr.T.byte(b1)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
    e.PGoal(ds, k, q, x), b0, b => ex1 => hw1a =>
    p.eq_bang(Bk.Term, x, Pr.T.byte(b), e.PGoal(ds, k, q, x), ex1)(ex2 => (
      %Equal.sym(Bk.Term, x, Pr.T.byte(b), ex2) : e.PGoal(ds, k, q, _)
      e.partial_of(ds, k, Mc.Pt.lam(r), q, Pr.T.byte(b), hq, hb, {==}, e.val.byte(ds, b),
        Equal.trans(Maybe<Maybe<Bk.Term>>,
          El.Eval.walk(Mc.Pt.lam(r), Nil{}, [El.Arg{q, Pr.T.byte(b)}]),
          El.Eval.walk(r, [Pr.T.byte(b)], Nil{}), Some{None{}},
          e.walk.lam(r, Nil{}, q, Pr.T.byte(b), Nil{}, hq), hw1a(b))))))(ex, hw1)

def e.partial.nat_lam(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +r: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.lam(r)),
  hw1: @+n: Nat -> {El.Eval.walk(r, [Pr.T.nat(n)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ax: &n:Nat -> {x == Pr.T.nat(n) : Bk.Term}) -> e.PGoal(ds, k, q, x):
  (n0, ex) = ax
  e.nat_bang(n => {x == Pr.T.nat(n) : Bk.Term} ->
    (@+n1: Nat -> {El.Eval.walk(r, [Pr.T.nat(n1)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
    e.PGoal(ds, k, q, x), n0, n => ex1 => hw1a =>
    p.eq_bang(Bk.Term, x, Pr.T.nat(n), e.PGoal(ds, k, q, x), ex1)(ex2 => (
      %Equal.sym(Bk.Term, x, Pr.T.nat(n), ex2) : e.PGoal(ds, k, q, _)
      e.partial_of(ds, k, Mc.Pt.lam(r), q, Pr.T.nat(n), hq, hb, {==}, e.val.nat(ds, n),
        Equal.trans(Maybe<Maybe<Bk.Term>>,
          El.Eval.walk(Mc.Pt.lam(r), Nil{}, [El.Arg{q, Pr.T.nat(n)}]),
          El.Eval.walk(r, [Pr.T.nat(n)], Nil{}), Some{None{}},
          e.walk.lam(r, Nil{}, q, Pr.T.nat(n), Nil{}, hq), hw1a(n))))))(ex, hw1)

def e.partial.nat_m1.go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +z: Bk.Term, +s: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.m_nat(z, s)),
  +hz: {El.Eval.walk(z, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, +n: Nat,
  ex1: {x == Pr.T.nat(n) : Bk.Term},
  hs: @+m: Nat -> {El.Eval.walk(s, [Pr.T.nat(m)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> e.PGoal(ds, k, q, x):
  match n:
    case 0n:
      p.eq_bang(Bk.Term, x, Pr.T.nat(0n), e.PGoal(ds, k, q, x), ex1)(ex2 => (
        %Equal.sym(Bk.Term, x, Pr.T.nat(0n), ex2) : e.PGoal(ds, k, q, _)
        e.partial_of(ds, k, Mc.Pt.m_nat(z, s), q, Pr.T.nat(0n), hq, hb, {==}, e.val.nat(ds, 0n),
          Equal.trans(Maybe<Maybe<Bk.Term>>,
            El.Eval.walk(Mc.Pt.m_nat(z, s), Nil{}, [El.Arg{q, Pr.T.nat(0n)}]),
            El.Eval.walk(z, Nil{}, Nil{}), Some{None{}},
            e.walk.m_nat.z(z, s, Nil{}, q, Nil{}, hq), hz))))
    case 1n+m:
      p.eq_bang(Bk.Term, x, Pr.T.nat(1n+m), e.PGoal(ds, k, q, x), ex1)(ex2 => (
        %Equal.sym(Bk.Term, x, Pr.T.nat(1n+m), ex2) : e.PGoal(ds, k, q, _)
        e.partial_of(ds, k, Mc.Pt.m_nat(z, s), q, Pr.T.nat(1n+m), hq, hb, {==}, e.val.nat(ds, 1n+m),
          Equal.trans(Maybe<Maybe<Bk.Term>>,
            El.Eval.walk(Mc.Pt.m_nat(z, s), Nil{}, [El.Arg{q, Pr.T.nat(1n+m)}]),
            El.Eval.walk(s, [Pr.T.nat(m)], Nil{}), Some{None{}},
            e.walk.m_nat.s(z, s, Nil{}, q, m, Nil{}, hq), hs(m)))))

def e.partial.nat_m1(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +z: Bk.Term, +s: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.m_nat(z, s)),
  +hz: {El.Eval.walk(z, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  hs: @+m: Nat -> {El.Eval.walk(s, [Pr.T.nat(m)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ax: &n:Nat -> {x == Pr.T.nat(n) : Bk.Term}) -> e.PGoal(ds, k, q, x):
  p.sig_elim(Nat, n => {x == Pr.T.nat(n) : Bk.Term}, e.PGoal(ds, k, q, x), ax, n0 => ex =>
    e.nat_bang(n => {x == Pr.T.nat(n) : Bk.Term} ->
      (@+m: Nat -> {El.Eval.walk(s, [Pr.T.nat(m)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
      e.PGoal(ds, k, q, x), n0, n => ex1 => hsa => e.partial.nat_m1.go(ds, k, z, s, q, x, hq, hb, hz, n, ex1, hsa))(ex, hs))

def e.partial.nat_m2.go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +z: Bk.Term, +s: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.m_nat2(z, s)),
  +hz: {El.Eval.walk(z, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, +n: Nat,
  ex1: {x == Pr.T.nat(n) : Bk.Term},
  hs: @+m: Nat -> {El.Eval.walk(s, [Pr.T.nat(m)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> e.PGoal(ds, k, q, x):
  match n:
    case 0n:
      p.eq_bang(Bk.Term, x, Pr.T.nat(0n), e.PGoal(ds, k, q, x), ex1)(ex2 => (
        %Equal.sym(Bk.Term, x, Pr.T.nat(0n), ex2) : e.PGoal(ds, k, q, _)
        e.partial_of(ds, k, Mc.Pt.m_nat2(z, s), q, Pr.T.nat(0n), hq, hb, {==}, e.val.nat(ds, 0n),
          Equal.trans(Maybe<Maybe<Bk.Term>>,
            El.Eval.walk(Mc.Pt.m_nat2(z, s), Nil{}, [El.Arg{q, Pr.T.nat(0n)}]),
            El.Eval.walk(z, Nil{}, Nil{}), Some{None{}},
            e.walk.m_nat2.z(z, s, Nil{}, q, Nil{}, hq), hz))))
    case 1n+m:
      p.eq_bang(Bk.Term, x, Pr.T.nat(1n+m), e.PGoal(ds, k, q, x), ex1)(ex2 => (
        %Equal.sym(Bk.Term, x, Pr.T.nat(1n+m), ex2) : e.PGoal(ds, k, q, _)
        e.partial_of(ds, k, Mc.Pt.m_nat2(z, s), q, Pr.T.nat(1n+m), hq, hb, {==}, e.val.nat(ds, 1n+m),
          Equal.trans(Maybe<Maybe<Bk.Term>>,
            El.Eval.walk(Mc.Pt.m_nat2(z, s), Nil{}, [El.Arg{q, Pr.T.nat(1n+m)}]),
            El.Eval.walk(s, [Pr.T.nat(m)], Nil{}), Some{None{}},
            e.walk.m_nat2.s(z, s, Nil{}, q, m, Nil{}, hq), hs(m)))))

def e.partial.nat_m2(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +z: Bk.Term, +s: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.m_nat2(z, s)),
  +hz: {El.Eval.walk(z, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  hs: @+m: Nat -> {El.Eval.walk(s, [Pr.T.nat(m)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ax: &n:Nat -> {x == Pr.T.nat(n) : Bk.Term}) -> e.PGoal(ds, k, q, x):
  p.sig_elim(Nat, n => {x == Pr.T.nat(n) : Bk.Term}, e.PGoal(ds, k, q, x), ax, n0 => ex =>
    e.nat_bang(n => {x == Pr.T.nat(n) : Bk.Term} ->
      (@+m: Nat -> {El.Eval.walk(s, [Pr.T.nat(m)], Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) ->
      e.PGoal(ds, k, q, x), n0, n => ex1 => hsa => e.partial.nat_m2.go(ds, k, z, s, q, x, hq, hb, hz, n, ex1, hsa))(ex, hs))

def e.partial.bool_m.go(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +bf: Bk.Term, +bt: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.m_bool(bf, bt)),
  +hf: {El.Eval.walk(bf, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  +ht: {El.Eval.walk(bt, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  b: Bool, ex1: {x == Pr.T.bool(b) : Bk.Term}) -> e.PGoal(ds, k, q, x):
  match b:
    case False{}:
      p.eq_bang(Bk.Term, x, Pr.T.bool(False{}), e.PGoal(ds, k, q, x), ex1)(ex2 => (
        %Equal.sym(Bk.Term, x, Pr.T.bool(False{}), ex2) : e.PGoal(ds, k, q, _)
        e.partial_of(ds, k, Mc.Pt.m_bool(bf, bt), q, Pr.T.bool(False{}), hq, hb, {==}, e.val.bool(ds, False{}),
          Equal.trans(Maybe<Maybe<Bk.Term>>,
            El.Eval.walk(Mc.Pt.m_bool(bf, bt), Nil{}, [El.Arg{q, Pr.T.bool(False{})}]),
            El.Eval.walk(bf, Nil{}, Nil{}), Some{None{}},
            e.walk.m_bool(bf, bt, Nil{}, q, False{}, Nil{}, hq), hf))))
    case True{}:
      p.eq_bang(Bk.Term, x, Pr.T.bool(True{}), e.PGoal(ds, k, q, x), ex1)(ex2 => (
        %Equal.sym(Bk.Term, x, Pr.T.bool(True{}), ex2) : e.PGoal(ds, k, q, _)
        e.partial_of(ds, k, Mc.Pt.m_bool(bf, bt), q, Pr.T.bool(True{}), hq, hb, {==}, e.val.bool(ds, True{}),
          Equal.trans(Maybe<Maybe<Bk.Term>>,
            El.Eval.walk(Mc.Pt.m_bool(bf, bt), Nil{}, [El.Arg{q, Pr.T.bool(True{})}]),
            El.Eval.walk(bt, Nil{}, Nil{}), Some{None{}},
            e.walk.m_bool(bf, bt, Nil{}, q, True{}, Nil{}, hq), ht))))

def e.partial.bool_m(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +bf: Bk.Term, +bt: Bk.Term, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, +hb: e.DefBody(ds, k, Mc.Pt.m_bool(bf, bt)),
  +hf: {El.Eval.walk(bf, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  +ht: {El.Eval.walk(bt, Nil{}, Nil{}) == Some{None{}} : Maybe<Maybe<Bk.Term>>},
  ax: &b:Bool -> {x == Pr.T.bool(b) : Bk.Term}) -> e.PGoal(ds, k, q, x):
  p.sig_elim(Bool, b => {x == Pr.T.bool(b) : Bk.Term}, e.PGoal(ds, k, q, x), ax, b0 => ex =>
    e.bool_bang(b => {x == Pr.T.bool(b) : Bk.Term} -> e.PGoal(ds, k, q, x), b0, b => ex1 =>
      e.partial.bool_m.go(ds, k, bf, bt, q, x, hq, hb, hf, ht, b, ex1))(ex))

def p.eval_partial.hi(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: Nat, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, ok: Pr.PrimOk.hi(ds, k, n), ax: Pr.PartialArg.hi(ds, n, x)) ->
  e.PGoal(ds, k, q, x):
  match n:
    case 0n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq()), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()), Pr.HasDef(ds, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq())),
          e.drop1(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()) & Pr.HasDef(ds, Pr.K.ueq(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.ceq())), r1)),
        hb => e.partial.u32_lam(ds, Pr.K.ueq(), Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 1n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.une(), Pr.B.une(), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.bnot(), Pr.B.bnot()), Pr.HasDef(ds, Pr.K.une(), Pr.B.une()),
          e.drop1(Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()), Pr.HasDef(ds, Pr.K.bnot(), Pr.B.bnot()) & Pr.HasDef(ds, Pr.K.une(), Pr.B.une()),
            e.drop1(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()) & Pr.HasDef(ds, Pr.K.bnot(), Pr.B.bnot()) & Pr.HasDef(ds, Pr.K.une(), Pr.B.une()), r1))),
        hb => e.partial.u32_lam(ds, Pr.K.une(), Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.bnot()), Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n))))), q, x, hq, hb, _ => {==}, ax))
    case 2n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt()), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.clt(), Pr.B.clt()), Pr.HasDef(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt())),
          e.drop1(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.clt(), Pr.B.clt()) & Pr.HasDef(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt())), r1)),
        hb => e.partial.u32_lam(ds, Pr.K.ult(), Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 3n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.ule(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cle()), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.cle(), Pr.B.cle()), Pr.HasDef(ds, Pr.K.ule(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cle())),
          e.drop1(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.cle(), Pr.B.cle()) & Pr.HasDef(ds, Pr.K.ule(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cle())), r1)),
        hb => e.partial.u32_lam(ds, Pr.K.ule(), Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.cle()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 4n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.ugt(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cgt()), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.cgt(), Pr.B.cgt()), Pr.HasDef(ds, Pr.K.ugt(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cgt())),
          e.drop1(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.cgt(), Pr.B.cgt()) & Pr.HasDef(ds, Pr.K.ugt(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cgt())), r1)),
        hb => e.partial.u32_lam(ds, Pr.K.ugt(), Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.cgt()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 5n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.uge(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cge()), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.cge(), Pr.B.cge()), Pr.HasDef(ds, Pr.K.uge(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cge())),
          e.drop1(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.cge(), Pr.B.cge()) & Pr.HasDef(ds, Pr.K.uge(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.cge())), r1)),
        hb => e.partial.u32_lam(ds, Pr.K.uge(), Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ucmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 6n:
      e.has_def_elim(ds, k, Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp()), e.PGoal(ds, k, q, x),
        e.drop1(Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()), Pr.HasDef(ds, k, Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())),
          e.drop1(Pr.Ok.wcmp(ds), Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()) & Pr.HasDef(ds, k, Mc.Pt.byte_is_eq(Pr.K.ceq(), Pr.K.wcmp())), ok)),
        hb => e.partial.byte_lam(ds, k, Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Mc.Pt.nat(8n), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 7n:
      (ek, hd) = ok
      e.k_body(ds, k, Pr.K.nadd(), Pr.B.nadd(), q, x, ek, hd,
        hb => e.partial.nat_m1(ds, Pr.K.nadd(), Mc.Pt.lam(Mc.Pt.v(0n)),
          Mc.Pt.lam(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app_2(Mc.Pt.r(Pr.K.nadd()), Mc.Pt.v(1n), Mc.Pt.v(0n)))),
          q, x, hq, hb, {==}, _ => {==}, ax))
    case 8n:
      (ek, hd) = ok
      e.k_body(ds, k, Pr.K.nsub(), Pr.B.nsub(), q, x, ek, hd,
        hb => e.partial.nat_m2(ds, Pr.K.nsub(), Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())),
          Mc.Pt.m_nat(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.app_2(Mc.Pt.r(Pr.K.nsub()), Mc.Pt.v(1n), Mc.Pt.v(0n))),
          q, x, hq, hb, {==}, _ => {==}, ax))
    case 9n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.neq(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.ceq()), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()), Pr.HasDef(ds, Pr.K.neq(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.ceq())),
          e.drop1(Pr.HasDef(ds, Pr.K.ncmp(), Pr.B.ncmp()), Pr.HasDef(ds, Pr.K.ceq(), Pr.B.ceq()) & Pr.HasDef(ds, Pr.K.neq(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.ceq())), r1)),
        hb => e.partial.nat_lam(ds, Pr.K.neq(), Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.ceq()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ncmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 10n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.nlt(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.clt()), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.clt(), Pr.B.clt()), Pr.HasDef(ds, Pr.K.nlt(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.clt())),
          e.drop1(Pr.HasDef(ds, Pr.K.ncmp(), Pr.B.ncmp()), Pr.HasDef(ds, Pr.K.clt(), Pr.B.clt()) & Pr.HasDef(ds, Pr.K.nlt(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.clt())), r1)),
        hb => e.partial.nat_lam(ds, Pr.K.nlt(), Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.clt()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ncmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 11n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.nge(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.cge()), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.cge(), Pr.B.cge()), Pr.HasDef(ds, Pr.K.nge(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.cge())),
          e.drop1(Pr.HasDef(ds, Pr.K.ncmp(), Pr.B.ncmp()), Pr.HasDef(ds, Pr.K.cge(), Pr.B.cge()) & Pr.HasDef(ds, Pr.K.nge(), Mc.Pt.rel(Pr.K.ncmp(), Pr.K.cge())), r1)),
        hb => e.partial.nat_lam(ds, Pr.K.nge(), Mc.Pt.lam(Mc.Pt.app(Mc.Pt.r(Pr.K.cge()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ncmp()), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 12n:
      (ek, hd) = ok
      e.k_body(ds, k, Pr.K.nmax(), Pr.B.nmax(), q, x, ek, hd,
        hb => e.partial.nat_m2(ds, Pr.K.nmax(), Mc.Pt.lam2(Mc.Pt.v(0n)),
          Mc.Pt.m_nat2(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app2(Mc.Pt.app2(Mc.Pt.r(Pr.K.nmax()), Mc.Pt.v(1n)), Mc.Pt.v(0n)))),
          q, x, hq, hb, {==}, _ => {==}, ax))
    case 13n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.wtnat(), Pr.B.wtnat(), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.ndbl(), Pr.B.ndbl()), Pr.HasDef(ds, Pr.K.wtnat(), Pr.B.wtnat()), r1),
        hb => e.partial.nat_m2(ds, Pr.K.wtnat(), Mc.Pt.lam(Mc.Pt.c0(Mc.Img.name.zero())),
          Mc.Pt.m1(Pg.Program.name.wcon(), Bk.Term.Prj{Mc.Pt.m_bool(
            Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.wtnat()), Mc.Pt.v(1n), Mc.Pt.v(0n)))))},
            Bk.Term.Prj{Mc.Pt.lam(Mc.Pt.mu(Mc.Pt.c1(Mc.Img.name.succ(), Mc.Pt.app(Mc.Pt.r(Pr.K.ndbl()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.wtnat()), Mc.Pt.v(1n), Mc.Pt.v(0n))))))})}),
          q, x, hq, hb, {==}, _ => {==}, ax))
    case 14n:
      (kbeq0, r1) = ok
      e.list_byte_bang(kbeq => (Pr.HasDef(ds, Pr.K.band(), Pr.B.band()) & Pr.Ok.byte_is_eq(ds, kbeq) &
        Pr.HasDef(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k))) ->
        Or({x == Pr.T.nil() : Bk.Term}, &h:Bk.Term -> &t:Bk.Term -> Pr.IsVal(ds, h) & Pr.IsVal(ds, t) & {x == Pr.T.con(h, t) : Bk.Term}) ->
        e.PGoal(ds, k, q, x), kbeq0, kbeq => r2 => ax1 =>
          e.has_def_elim(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), e.PGoal(ds, k, q, x),
            e.drop1(Pr.Ok.byte_is_eq(ds, kbeq), Pr.HasDef(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k)),
              e.drop1(Pr.HasDef(ds, Pr.K.band(), Pr.B.band()), Pr.Ok.byte_is_eq(ds, kbeq) & Pr.HasDef(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k)), r2)),
            hneq => p.or_elim({x == Pr.T.nil() : Bk.Term},
              &h:Bk.Term -> &t:Bk.Term -> Pr.IsVal(ds, h) & Pr.IsVal(ds, t) & {x == Pr.T.con(h, t) : Bk.Term},
              e.PGoal(ds, k, q, x), ax1,
              ex => p.eq_bang(Bk.Term, x, Pr.T.nil(), e.PGoal(ds, k, q, x), ex)(ex2 => (
                %Equal.sym(Bk.Term, x, Pr.T.nil(), ex2) : e.PGoal(ds, k, q, _)
                e.partial_of(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), q, Pr.T.nil(), hq, hneq, {==},
                  e.val.c0(ds, Pg.Program.name.nil()), e.walk.neq_nil_1(kbeq, k, q, hq)))),
              ec => p.sig_elim(Bk.Term, h => &t:Bk.Term -> Pr.IsVal(ds, h) & Pr.IsVal(ds, t) & {x == Pr.T.con(h, t) : Bk.Term},
                e.PGoal(ds, k, q, x), ec, h => ec1 =>
                p.sig_elim(Bk.Term, t => Pr.IsVal(ds, h) & Pr.IsVal(ds, t) & {x == Pr.T.con(h, t) : Bk.Term},
                  e.PGoal(ds, k, q, x), ec1, t => ec2 =>
                  p.pair_elim(Pr.IsVal(ds, h), Pr.IsVal(ds, t) & {x == Pr.T.con(h, t) : Bk.Term},
                    e.PGoal(ds, k, q, x), ec2, hvh => ec3 =>
                    p.pair_elim(Pr.IsVal(ds, t), {x == Pr.T.con(h, t) : Bk.Term},
                      e.PGoal(ds, k, q, x), ec3, hvt => ex =>
                      p.eq_bang(Bk.Term, x, Pr.T.con(h, t), e.PGoal(ds, k, q, x), ex)(ex2 =>
                        e.partial_of(ds, k, Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), q, x, hq, hneq, {==},
                          (%Equal.sym(Bk.Term, x, Pr.T.con(h, t), ex2) : Pr.IsVal(ds, _);
                           e.val.c2(ds, Pg.Program.name.con(), h, t, hvh, hvt)),
                          (%Equal.sym(Bk.Term, x, Pr.T.con(h, t), ex2) :
                            {El.Eval.walk(Mc.Pt.name_is_eq(Pr.K.band(), kbeq, k), Nil{}, [El.Arg{q, _}]) == Some{None{}} : Maybe<Maybe<Bk.Term>>};
                           e.walk.neq_con_1(kbeq, k, q, h, t, hq)))))))))))(r1, ax)
    case 15n:
      (ek, hd) = ok
      e.k_body(ds, k, Pr.K.band(), Pr.B.band(), q, x, ek, hd,
        hb => e.partial.bool_m(ds, Pr.K.band(), Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.false())), Mc.Pt.lam(Mc.Pt.v(0n)), q, x, hq, hb, {==}, {==}, ax))
    case 16n:
      (ek, hd) = ok
      e.k_body(ds, k, Pr.K.bor(), Pr.B.bor(), q, x, ek, hd,
        hb => e.partial.bool_m(ds, Pr.K.bor(), Mc.Pt.lam(Mc.Pt.v(0n)), Mc.Pt.lam(Mc.Pt.c0(Pg.Program.name.true())), q, x, hq, hb, {==}, {==}, ax))
    case 17n+_:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)

def p.eval_partial.nat(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, n: Nat, +q: Bk.Quan, +x: Bk.Term,
  +hq: {El.Quan.live(q) == True{} : Bool}, ok: Pr.PrimOk.nat(ds, k, n), ax: Pr.PartialArg.nat(ds, n, x)) ->
  e.PGoal(ds, k, q, x):
  match n:
    case 12n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.uadd(), Mc.Pt.u32_bin(Pr.K.wadd()), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.wadd(), Pr.B.wadd()), Pr.HasDef(ds, Pr.K.uadd(), Mc.Pt.u32_bin(Pr.K.wadd())),
          e.drop1(Pr.Ok.wadc(ds), Pr.HasDef(ds, Pr.K.wadd(), Pr.B.wadd()) & Pr.HasDef(ds, Pr.K.uadd(), Mc.Pt.u32_bin(Pr.K.wadd())), r1)),
        hb => e.partial.u32_m1(ds, Pr.K.uadd(), Mc.Pt.m_u32(Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.app_3(Mc.Pt.r(Pr.K.wadd()), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 13n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.usub(), Mc.Pt.u32_bin(Pr.K.wsub()), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.wsub(), Pr.B.wsub()), Pr.HasDef(ds, Pr.K.usub(), Mc.Pt.u32_bin(Pr.K.wsub())),
          e.drop1(Pr.Ok.wadc(ds), Pr.HasDef(ds, Pr.K.wsub(), Pr.B.wsub()) & Pr.HasDef(ds, Pr.K.usub(), Mc.Pt.u32_bin(Pr.K.wsub())), r1)),
        hb => e.partial.u32_m1(ds, Pr.K.usub(), Mc.Pt.m_u32(Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.app_3(Mc.Pt.r(Pr.K.wsub()), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 14n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.uand(), Mc.Pt.u32_bin(Pr.K.wand()), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.wand(), Mc.Pt.word_bin(Pr.K.wand(), Pr.K.band())), Pr.HasDef(ds, Pr.K.uand(), Mc.Pt.u32_bin(Pr.K.wand())),
          e.drop1(Pr.HasDef(ds, Pr.K.band(), Pr.B.band()), Pr.HasDef(ds, Pr.K.wand(), Mc.Pt.word_bin(Pr.K.wand(), Pr.K.band())) & Pr.HasDef(ds, Pr.K.uand(), Mc.Pt.u32_bin(Pr.K.wand())), r1)),
        hb => e.partial.u32_m1(ds, Pr.K.uand(), Mc.Pt.m_u32(Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.app_3(Mc.Pt.r(Pr.K.wand()), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 15n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.uor(), Mc.Pt.u32_bin(Pr.K.wor()), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.wor(), Mc.Pt.word_bin(Pr.K.wor(), Pr.K.bor())), Pr.HasDef(ds, Pr.K.uor(), Mc.Pt.u32_bin(Pr.K.wor())),
          e.drop1(Pr.HasDef(ds, Pr.K.bor(), Pr.B.bor()), Pr.HasDef(ds, Pr.K.wor(), Mc.Pt.word_bin(Pr.K.wor(), Pr.K.bor())) & Pr.HasDef(ds, Pr.K.uor(), Mc.Pt.u32_bin(Pr.K.wor())), r1)),
        hb => e.partial.u32_m1(ds, Pr.K.uor(), Mc.Pt.m_u32(Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.app_3(Mc.Pt.r(Pr.K.wor()), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n)))), q, x, hq, hb, _ => {==}, ax))
    case 16n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.umax(), Pr.B.umax(), q, x, ek,
        e.drop1(Pr.HasDef(ds, Pr.K.bpick(), Pr.B.bpick()), Pr.HasDef(ds, Pr.K.umax(), Pr.B.umax()),
          e.drop1(Pr.HasDef(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt())), Pr.HasDef(ds, Pr.K.bpick(), Pr.B.bpick()) & Pr.HasDef(ds, Pr.K.umax(), Pr.B.umax()),
            e.drop1(Pr.HasDef(ds, Pr.K.clt(), Pr.B.clt()), Pr.HasDef(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt())) & Pr.HasDef(ds, Pr.K.bpick(), Pr.B.bpick()) & Pr.HasDef(ds, Pr.K.umax(), Pr.B.umax()),
              e.drop1(Pr.Ok.ucmp(ds), Pr.HasDef(ds, Pr.K.clt(), Pr.B.clt()) & Pr.HasDef(ds, Pr.K.ult(), Mc.Pt.rel(Pr.K.ucmp(), Pr.K.clt())) & Pr.HasDef(ds, Pr.K.bpick(), Pr.B.bpick()) & Pr.HasDef(ds, Pr.K.umax(), Pr.B.umax()), r1)))),
        hb => e.partial.u32_m2(ds, Pr.K.umax(),
          Mc.Pt.m_u32_2(Mc.Pt.app_3(Mc.Pt.app0(Mc.Pt.r(Pr.K.bpick()), Mc.Pt.r(Mc.Img.name.u32())),
            Mc.Pt.app_2(Mc.Pt.r(Pr.K.ult()), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n))),
            Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(0n)), Mc.Pt.c1(Mc.Img.name.u32(), Mc.Pt.v(1n)))),
          q, x, hq, hb, _ => {==}, ax))
    case 17n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.ushln(), Mc.Pt.u32_shn(Pr.K.ushl(), Pr.K.ushln()), q, x, ek,
        e.drop1(Pr.Ok.u32_shl(ds, Pr.K.ushl()), Pr.HasDef(ds, Pr.K.ushln(), Mc.Pt.u32_shn(Pr.K.ushl(), Pr.K.ushln())), r1),
        hb => e.partial.u32_lam2(ds, Pr.K.ushln(),
          Mc.Pt.m_nat(Mc.Pt.v(0n), Mc.Pt.app(Mc.Pt.r(Pr.K.ushl()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ushln()), Mc.Pt.v(1n), Mc.Pt.v(0n)))),
          q, x, hq, hb, _ => {==}, ax))
    case 18n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.ushrn(), Mc.Pt.u32_shn(Pr.K.ushr(), Pr.K.ushrn()), q, x, ek,
        e.drop1(Pr.Ok.u32_shr(ds, Pr.K.ushr()), Pr.HasDef(ds, Pr.K.ushrn(), Mc.Pt.u32_shn(Pr.K.ushr(), Pr.K.ushrn())), r1),
        hb => e.partial.u32_lam2(ds, Pr.K.ushrn(),
          Mc.Pt.m_nat(Mc.Pt.v(0n), Mc.Pt.app(Mc.Pt.r(Pr.K.ushr()), Mc.Pt.app_2(Mc.Pt.r(Pr.K.ushrn()), Mc.Pt.v(1n), Mc.Pt.v(0n)))),
          q, x, hq, hb, _ => {==}, ax))
    case 19n:
      (ek, r1) = ok
      e.k_body(ds, k, Pr.K.ucmp(), Pr.B.ucmp(), q, x, ek,
        e.drop1(Pr.Ok.wcmp(ds), Pr.HasDef(ds, Pr.K.ucmp(), Pr.B.ucmp()), r1),
        hb => e.partial.u32_m1(ds, Pr.K.ucmp(), Mc.Pt.m_u32(Mc.Pt.app_3(Mc.Pt.r(Pr.K.wcmp()), Mc.Pt.nat(32n), Mc.Pt.v(1n), Mc.Pt.v(0n))), q, x, hq, hb, _ => {==}, ax))
    case 20n+r:
      p.eval_partial.hi(ds, k, r, q, x, hq, ok, ax)
    case 0n:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)
    case 1n:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)
    case 2n:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)
    case 3n:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)
    case 4n:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)
    case 5n:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)
    case 6n:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)
    case 7n:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)
    case 8n:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)
    case 9n:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)
    case 10n:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)
    case 11n:
      Empty.absurd(e.PGoal(ds, k, q, x), ax)

def Pr.eval_partial(ds, k, p, q, x, hq, ok, ax):
  p.eval_partial.nat(ds, k, U32.to_nat(p), q, x, hq, ok, ax)
