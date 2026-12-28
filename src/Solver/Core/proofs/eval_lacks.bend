# The free indexes of a term
# ==========================
#
# E.Lacks.of says that the index 0 is surely not in a term, by a walk that leaves the state as it is.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Nq
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_is.bend as Si
import ./subst_terms.bend as Tm
import ./check_types.bend as Ty

# The tables of the walk
# ----------------------

def form_w5(c0: Bool, c1: Bool, c2: Bool, c3: Bool, c4: Bool) -> {E.Lacks.form(B.W(c0, c1, c2, c3, c4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})) == Mg.Form(U32.to_nat(B.W(c0, c1, c2, c3, c4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}))) : Nat}:
  match c0 c1 c2 c3 c4:
    case True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def form_way(t: U32) -> {E.Lacks.form(S.Ref.kind(t)) == Mg.Form(Mg.Knd(t)) : Nat}:
  match t:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(U32, S.Ref.kind(B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), B.W(b24, b25, b26, b27, b28, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), B.kind_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : {E.Lacks.form(_) == Mg.Form(U32.to_nat(_)) : Nat}
      form_w5(b24, b25, b26, b27, b28)

def dep_w5(c0: Bool, c1: Bool, c2: Bool, c3: Bool, c4: Bool) -> {E.Lacks.dep(B.W(c0, c1, c2, c3, c4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})) == Mg.Dep(U32.to_nat(B.W(c0, c1, c2, c3, c4, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}))) : Nat}:
  match c0 c1 c2 c3 c4:
    case True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{}:
      {==}
    case True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{}:
      {==}
    case True{} True{} False{} False{} False{}:
      {==}
    case True{} False{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{}:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{}:
      {==}
    case False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{}:
      {==}
    case False{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{}:
      {==}
    case False{} False{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} False{}:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def dep_way(t: U32) -> {E.Lacks.dep(S.Ref.kind(t)) == Mg.Dep(Mg.Knd(t)) : Nat}:
  match t:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(U32, S.Ref.kind(B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), B.W(b24, b25, b26, b27, b28, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), B.kind_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)) : {E.Lacks.dep(_) == Mg.Dep(U32.to_nat(_)) : Nat}
      dep_w5(b24, b25, b26, b27, b28)

# The walk
# --------

# when b holds, P does
def Imp(b: Bool, -P: Bool) -> Data:
  match b:
    case True{}:
      {P == True{} : Bool}
    case False{}:
      {P == P : Bool}

def imp_map(b: Bool, -P: Bool, -Q: Bool, h: Imp(b, P), f: {P == True{} : Bool} -> {Q == True{} : Bool}) -> Imp(b, Q):
  match b:
    case True{}:
      f(h)
    case False{}:
      {==}

def imp_and(o: Bool, -L: Bool, l: {L == True{} : Bool}) -> Imp(o, Bool.and(o, L)):
  match o:
    case True{}:
      l
    case False{}:
      {==}

# what the walk gave: the state stays, and when it says b, P holds
type Gone<-m: St.M, -P: Bool, -r: E.Lacked> is Data:
  Gone{b: Bool, e: {r == E.Lacked{St.st(m), b} : E.Lacked}, h: Imp(b, P)}

# the walk of any term, in at most p steps
def Rec(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -p: Nat) -> Type:
  @+t: U32 -> @+X: Bk.Term -> @+pt: St.Is(c, w, t, X) -> @+i: Nat -> @+o: Bool -> Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(p, E.Lacks.look(St.st(m), t, i, o), i)>

def Rec1(-c: St.Ctx, -w: Mg.Rows, -m: St.M, n: Nat) -> Type:
  match n:
    case 0n:
      {0n == 0n : Nat}
    case 1n+p:
      Rec(c, w, m, p)

def gone_imp(-m: St.M, -P: Bool, -Q: Bool, -r: E.Lacked, g: Gone<m, P, r>, f: {P == True{} : Bool} -> {Q == True{} : Bool}) -> Gone<m, Q, r>:
  match g:
    case Gone{+b, e, h}:
      Gone{b, e, imp_map(b, P, Q, h, f)}

def seq_imp(b: Bool, b1: Bool, P: Bool, -y: Bool, h1: Imp(b1, P), h: Imp(b, Bool.and(b1, y))) -> Imp(b, Bool.and(P, y)):
  match b b1:
    case True{} True{}:
      K.and.i(P, y, h1, h)
    case True{} False{}:
      K.ff({Bool.and(P, y) == True{} : Bool}, h)
    case False{} _:
      {==}

def seq_end(-m: St.M, +P: Bool, +b1: Bool, h1: Imp(b1, P), +y: Bool, -r: E.Lacked, g: Gone<m, Bool.and(b1, y), r>) -> Gone<m, Bool.and(P, y), r>:
  match g:
    case Gone{+b, e, h}:
      Gone{b, e, seq_imp(b, b1, P, y, h1, h)}

def and3(o: Bool, x: Bool, -y: Bool, h: {Bool.and(Bool.and(o, x), y) == True{} : Bool}) -> {Bool.and(o, Bool.and(x, y)) == True{} : Bool}:
  match o x:
    case True{} True{}:
      h
    case True{} False{}:
      K.ff({Bool.and(True{}, Bool.and(False{}, y)) == True{} : Bool}, h)
    case False{} _:
      K.ff({Bool.and(False{}, Bool.and(x, y)) == True{} : Bool}, h)

def and4(o: Bool, x: Bool, y: Bool, -z: Bool, h: {Bool.and(Bool.and(Bool.and(o, x), y), z) == True{} : Bool}) -> {Bool.and(o, Bool.and(x, Bool.and(y, z))) == True{} : Bool}:
  match o x y:
    case True{} True{} True{}:
      h
    case True{} True{} False{}:
      K.ff({Bool.and(True{}, Bool.and(True{}, Bool.and(False{}, z))) == True{} : Bool}, h)
    case True{} False{} _:
      K.ff({Bool.and(True{}, Bool.and(False{}, Bool.and(y, z))) == True{} : Bool}, h)
    case False{} _ _:
      K.ff({Bool.and(False{}, Bool.and(x, Bool.and(y, z))) == True{} : Bool}, h)

def le0(i: Nat) -> {Nat.is_le(0n, i) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+_:
      {==}

# a closed term has no index
def closed_lacks(-c: St.Ctx, -w: Mg.Rows, +t: U32, +X: Bk.Term, pt: St.Is(c, w, t, X), h: {S.Ref.is_closed(t) == True{} : Bool}, +i: Nat) -> {Mg.Term.lacks(X, i) == True{} : Bool}:
  Tm.lacks_high(X, i, (%Equal.sym(Nat, Mg.Term.loose(X), 0n, Si.tight(St.Ctx.N(c), w, t, X, pt, h)) : {Nat.is_le(_, i) == True{} : Bool}; le0(i)))

def closed_gone(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +t: U32, +X: Bk.Term, +pt: St.Is(c, w, t, X), +h: {S.Ref.is_closed(t) == True{} : Bool}, +i: Nat, +o: Bool) -> Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(n, E.Lacks{0n, 0n, S.View{St.st(m), 0, 0, 0, 0}, o}, i)>:
  match n:
    case 0n:
      Gone{o, {==}, imp_and(o, Mg.Term.lacks(X, i), closed_lacks(c, w, t, X, pt, h, i))}
    case 1n+_:
      Gone{o, {==}, imp_and(o, Mg.Term.lacks(X, i), closed_lacks(c, w, t, X, pt, h, i))}

# the variable t is not i
def var_lacks(-N: Mg.Names, +t: U32, -X: Bk.Term, +i: Nat, q: {Nat.is_eq(U32.to_nat(S.Ref.at(t)), i) == False{} : Bool}, v: Mg.View0<N, t, 23n, X>) -> {Mg.Term.lacks(X, i) == True{} : Bool}:
  match v:
    case Mg.View0{_, eq, _}:
      %Equal.sym(Bk.Term, X, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}, eq) : {Mg.Term.lacks(_, i) == True{} : Bool}
      %Equal.sym(Bool, Nat.is_eq(U32.to_nat(S.Ref.at(t)), i), False{}, q) : {Bool.not(_) == True{} : Bool}
      {==}

def var_gone(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +t: U32, +X: Bk.Term, +pt: St.Is(c, w, t, X), +h: {S.Ref.is(t, S.K.VAR()) == True{} : Bool}, +i: Nat, +o: Bool, q: Bool, +eq: {Nat.is_eq(U32.to_nat(S.Ref.at(t)), i) == q : Bool}) -> Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(n, E.Lacks{Bool.pick(Nat, q, 1n, 0n), 0n, S.View{St.st(m), 0, 0, 0, 0}, o}, i)>:
  match n q:
    case 0n True{}:
      Gone{False{}, {==}, {==}}
    case 0n False{}:
      Gone{o, {==}, imp_and(o, Mg.Term.lacks(X, i), var_lacks(St.Ctx.N(c), t, X, i, eq, Mg.Is.view(St.Ctx.N(c), w, t, X, pt, 23n, Equal.cong(U32, Nat, y => U32.to_nat(y), S.Ref.kind(t), 23, Nq.eq.of(S.Ref.kind(t), 23, h)))))}
    case 1n+_ True{}:
      Gone{False{}, {==}, {==}}
    case 1n+_ False{}:
      Gone{o, {==}, imp_and(o, Mg.Term.lacks(X, i), var_lacks(St.Ctx.N(c), t, X, i, eq, Mg.Is.view(St.Ctx.N(c), w, t, X, pt, 23n, Equal.cong(U32, Nat, y => U32.to_nat(y), S.Ref.kind(t), 23, Nq.eq.of(S.Ref.kind(t), 23, h)))))}

# a row that the walk does not open
def other_gone(n: Nat, +m: St.M, -P: Bool, +o: Bool, +i: Nat) -> Gone<m, P, E.Lacks.go(n, E.Lacks{1n, 0n, S.View{St.st(m), 0, 0, 0, 0}, o}, i)>:
  match n:
    case 0n:
      Gone{False{}, {==}, {==}}
    case 1n+_:
      Gone{False{}, {==}, {==}}

# the part b after the parts that said b1: the walk stops when b1 is False
def seq_on(b1: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, p: Nat, rec: Rec(c, w, m, p), +P: Bool, h1: Imp(b1, P), +b: U32, +Y: Bk.Term, +pb: St.Is(c, w, b, Y), +j: Nat) -> Gone<m, Bool.and(P, Mg.Term.lacks(Y, j)), E.Lacks.go(p, E.Lacks.next(E.Lacked{St.st(m), b1}, b, j), j)>:
  match b1:
    case True{}:
      seq_end(m, P, True{}, h1, Mg.Term.lacks(Y, j), E.Lacks.go(p, E.Lacks.look(St.st(m), b, j, True{}), j), rec(b, Y, pb, j, True{}))
    case False{}:
      other_gone(p, m, Bool.and(P, Mg.Term.lacks(Y, j)), False{}, j)

# the part b after the parts that gave r
def seq(-c: St.Ctx, -w: Mg.Rows, +m: St.M, p: Nat, rec: Rec(c, w, m, p), +P: Bool, -r: E.Lacked, g: Gone<m, P, r>, +b: U32, +Y: Bk.Term, +pb: St.Is(c, w, b, Y), +j: Nat) -> Gone<m, Bool.and(P, Mg.Term.lacks(Y, j)), E.Lacks.go(p, E.Lacks.next(r, b, j), j)>:
  match g:
    case Gone{b1, e, h}:
      %Equal.sym(E.Lacked, r, E.Lacked{St.st(m), b1}, e) : Gone<m, Bool.and(P, Mg.Term.lacks(Y, j)), E.Lacks.go(p, E.Lacks.next(_, b, j), j)>
      seq_on(b1, c, w, m, p, rec, P, h, b, Y, pb, j)

# the form of the kind of t
def One(+t: U32, ef: {Mg.Form(Mg.Knd(t)) == 1n : Nat}) -> {Tm.One(Mg.Knd(t)) == True{} : Bool}:
  %Equal.sym(Nat, Mg.Form(Mg.Knd(t)), 1n, ef) : {Nat.is_eq(_, 1n) == True{} : Bool}
  {==}

def Two(+t: U32, ef: {Mg.Form(Mg.Knd(t)) == 3n : Nat}) -> {Tm.Two(Mg.Knd(t)) == True{} : Bool}:
  %Equal.sym(Nat, Mg.Form(Mg.Knd(t)), 3n, ef) : {Bool.or(Nat.is_eq(_, 3n), Nat.is_eq(_, 4n)) == True{} : Bool}
  {==}

def Three(+t: U32, ef: {Mg.Form(Mg.Knd(t)) == 5n : Nat}) -> {Tm.Three(Mg.Knd(t)) == True{} : Bool}:
  %Equal.sym(Nat, Mg.Form(Mg.Knd(t)), 5n, ef) : {Nat.is_eq(_, 5n) == True{} : Bool}
  {==}

# a term X == Y says of i what Y says
def lacks_at(-X: Bk.Term, -Y: Bk.Term, +i: Nat, eq: {X == Y : Bk.Term}, -z: Bool, e: {Mg.Term.lacks(Y, i) == z : Bool}) -> {Mg.Term.lacks(X, i) == z : Bool}:
  Equal.trans(Bool, Mg.Term.lacks(X, i), Mg.Term.lacks(Y, i), z, Equal.cong(Bk.Term, Bool, T => Mg.Term.lacks(T, i), X, Y, eq), e)

def row1_is(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +t: U32, -X: Bk.Term, +i: Nat, +o: Bool, rec: Rec1(c, w, m, n), +ef: {Mg.Form(Mg.Knd(t)) == 1n : Nat}, r: Ty.Row1<c, w, m, t, Mg.Knd(t), X>) -> Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(n, E.Lacks{2n, E.Lacks.dep(S.Ref.kind(t)), S.Row.view(St.st(m), t), o}, i)>:
  match n r:
    case 0n Ty.Row1{+mm, +a, +b, +d, _, ev, _, _}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, d}, ev) : Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(0n, E.Lacks{2n, E.Lacks.dep(S.Ref.kind(t)), _, o}, i)>
      Gone{False{}, {==}, {==}}
    case 1n+p Ty.Row1{+mm, +a, +b, +d, +X1, ev, px, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, d}, ev) : Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(1n+p, E.Lacks{2n, E.Lacks.dep(S.Ref.kind(t)), _, o}, i)>
      %Equal.sym(Nat, E.Lacks.dep(S.Ref.kind(t)), Mg.Dep(Mg.Knd(t)), dep_way(t)) : Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(1n+p, E.Lacks{2n, _, S.View{St.st(m), mm, a, b, d}, o}, i)>
      +j: Nat = Nat.add(Mg.Dep(Mg.Knd(t)), i)
      +e: {Mg.Term.lacks(X, i) == Mg.Term.lacks(X1, j) : Bool} = lacks_at(X, Mg.Made1(St.Ctx.N(c), Mg.Knd(t), mm, a, X1), i, eq, Mg.Term.lacks(X1, j), Tm.lacks1(Mg.Knd(t), St.Ctx.N(c), mm, a, X1, i, One(t, ef)))
      gone_imp(m, Bool.and(o, Mg.Term.lacks(X1, j)), Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(p, E.Lacks.look(St.st(m), a, j, o), j), rec(a, X1, px, j, o),
        x => (%Equal.sym(Bool, Mg.Term.lacks(X, i), Mg.Term.lacks(X1, j), e) : {Bool.and(o, _) == True{} : Bool}; x))

def row2_is(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +t: U32, -X: Bk.Term, +i: Nat, +o: Bool, rec1: Rec1(c, w, m, n), rec2: Rec1(c, w, m, n), +ef: {Mg.Form(Mg.Knd(t)) == 3n : Nat}, r: Ty.Row2<c, w, m, t, Mg.Knd(t), X>) -> Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(n, E.Lacks{3n, E.Lacks.dep(S.Ref.kind(t)), S.Row.view(St.st(m), t), o}, i)>:
  match n r:
    case 0n Ty.Row2{+mm, +a, +b, +d, _, _, ev, _, _, _, _}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, d}, ev) : Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(0n, E.Lacks{3n, E.Lacks.dep(S.Ref.kind(t)), _, o}, i)>
      Gone{False{}, {==}, {==}}
    case 1n++p Ty.Row2{+mm, +a, +b, +d, +X1, +Y1, ev, px, py, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, d}, ev) : Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(1n+p, E.Lacks{3n, E.Lacks.dep(S.Ref.kind(t)), _, o}, i)>
      %Equal.sym(Nat, E.Lacks.dep(S.Ref.kind(t)), Mg.Dep(Mg.Knd(t)), dep_way(t)) : Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(1n+p, E.Lacks{3n, _, S.View{St.st(m), mm, a, b, d}, o}, i)>
      +j: Nat = Nat.add(Mg.Dep(Mg.Knd(t)), i)
      +e: {Mg.Term.lacks(X, i) == Bool.and(Mg.Term.lacks(X1, i), Mg.Term.lacks(Y1, j)) : Bool} = lacks_at(X, Mg.Made2(St.Ctx.N(c), Mg.Knd(t), mm, a, X1, Y1), i, eq, Bool.and(Mg.Term.lacks(X1, i), Mg.Term.lacks(Y1, j)), Tm.lacks2(Mg.Knd(t), St.Ctx.N(c), mm, a, X1, Y1, i, Two(t, ef)))
      gone_imp(m, Bool.and(Bool.and(o, Mg.Term.lacks(X1, i)), Mg.Term.lacks(Y1, j)), Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(p, E.Lacks.next(E.Lacks.go(p, E.Lacks.look(St.st(m), a, i, o), i), b, j), j),
        seq(c, w, m, p, rec2, Bool.and(o, Mg.Term.lacks(X1, i)), E.Lacks.go(p, E.Lacks.look(St.st(m), a, i, o), i), rec1(a, X1, px, i, o), b, Y1, py, j),
        x => (%Equal.sym(Bool, Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(X1, i), Mg.Term.lacks(Y1, j)), e) : {Bool.and(o, _) == True{} : Bool}; and3(o, Mg.Term.lacks(X1, i), Mg.Term.lacks(Y1, j), x)))

def row3_is(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +t: U32, -X: Bk.Term, +i: Nat, +o: Bool, rec1: Rec1(c, w, m, n), rec2: Rec1(c, w, m, n), rec3: Rec1(c, w, m, n), +ef: {Mg.Form(Mg.Knd(t)) == 5n : Nat}, r: Ty.Row3<c, w, m, t, Mg.Knd(t), X>) -> Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(n, E.Lacks{4n, E.Lacks.dep(S.Ref.kind(t)), S.Row.view(St.st(m), t), o}, i)>:
  match n r:
    case 0n Ty.Row3{+mm, +a, +b, +d, _, _, _, ev, _, _, _, _}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, d}, ev) : Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(0n, E.Lacks{4n, E.Lacks.dep(S.Ref.kind(t)), _, o}, i)>
      Gone{False{}, {==}, {==}}
    case 1n++p Ty.Row3{+mm, +a, +b, +d, +X1, +Y1, +Z1, ev, px, py, pz, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, d}, ev) : Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(1n+p, E.Lacks{4n, E.Lacks.dep(S.Ref.kind(t)), _, o}, i)>
      %Equal.sym(Nat, E.Lacks.dep(S.Ref.kind(t)), Mg.Dep(Mg.Knd(t)), dep_way(t)) : Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(1n+p, E.Lacks{4n, _, S.View{St.st(m), mm, a, b, d}, o}, i)>
      +j: Nat = Nat.add(Mg.Dep(Mg.Knd(t)), i)
      +e: {Mg.Term.lacks(X, i) == Bool.and(Mg.Term.lacks(X1, i), Bool.and(Mg.Term.lacks(Y1, j), Mg.Term.lacks(Z1, i))) : Bool} = lacks_at(X, Mg.Made3(Mg.Knd(t), X1, Y1, Z1), i, eq, Bool.and(Mg.Term.lacks(X1, i), Bool.and(Mg.Term.lacks(Y1, j), Mg.Term.lacks(Z1, i))), Tm.lacks3(Mg.Knd(t), X1, Y1, Z1, i, Three(t, ef)))
      gone_imp(m, Bool.and(Bool.and(Bool.and(o, Mg.Term.lacks(X1, i)), Mg.Term.lacks(Y1, j)), Mg.Term.lacks(Z1, i)), Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(p, E.Lacks.next(E.Lacks.go(p, E.Lacks.next(E.Lacks.go(p, E.Lacks.look(St.st(m), a, i, o), i), b, j), j), d, i), i),
        seq(c, w, m, p, rec3, Bool.and(Bool.and(o, Mg.Term.lacks(X1, i)), Mg.Term.lacks(Y1, j)), E.Lacks.go(p, E.Lacks.next(E.Lacks.go(p, E.Lacks.look(St.st(m), a, i, o), i), b, j), j), seq(c, w, m, p, rec2, Bool.and(o, Mg.Term.lacks(X1, i)), E.Lacks.go(p, E.Lacks.look(St.st(m), a, i, o), i), rec1(a, X1, px, i, o), b, Y1, py, j), d, Z1, pz, i),
        x => (%Equal.sym(Bool, Mg.Term.lacks(X, i), Bool.and(Mg.Term.lacks(X1, i), Bool.and(Mg.Term.lacks(Y1, j), Mg.Term.lacks(Z1, i))), e) : {Bool.and(o, _) == True{} : Bool}; and4(o, Mg.Term.lacks(X1, i), Mg.Term.lacks(Y1, j), Mg.Term.lacks(Z1, i), x)))

# f: the form of the kind of t, as the meaning has it
def row_is(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +X: Bk.Term, +pt: St.Is(c, w, t, X), +i: Nat, +o: Bool, rec1: Rec1(c, w, m, n), rec2: Rec1(c, w, m, n), rec3: Rec1(c, w, m, n), f: Nat, +ef: {Mg.Form(Mg.Knd(t)) == f : Nat}) -> Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(n, E.Lacks.row(f, St.st(m), t, o), i)>:
  match f:
    case 0n:
      other_gone(n, m, Bool.and(o, Mg.Term.lacks(X, i)), o, i)
    case 1n:
      row1_is(n, c, w, m, t, X, i, o, rec1, ef, Ty.row1(c, w, m, ok, t, X, pt, Mg.Knd(t), {==}, ef))
    case 2n:
      other_gone(n, m, Bool.and(o, Mg.Term.lacks(X, i)), o, i)
    case 3n:
      row2_is(n, c, w, m, t, X, i, o, rec1, rec2, ef, Ty.row2(c, w, m, ok, t, X, pt, Mg.Knd(t), {==}, ef))
    case 4n:
      other_gone(n, m, Bool.and(o, Mg.Term.lacks(X, i)), o, i)
    case 5n:
      row3_is(n, c, w, m, t, X, i, o, rec1, rec2, rec3, ef, Ty.row3(c, w, m, ok, t, X, pt, Mg.Knd(t), {==}, ef))
    case 6n+_:
      other_gone(n, m, Bool.and(o, Mg.Term.lacks(X, i)), o, i)

def at_is(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +X: Bk.Term, +pt: St.Is(c, w, t, X), +i: Nat, +o: Bool, rec1: Rec1(c, w, m, n), rec2: Rec1(c, w, m, n), rec3: Rec1(c, w, m, n),
  cl: Bool, +ec: {S.Ref.is_closed(t) == cl : Bool}, va: Bool, +ev: {S.Ref.is(t, S.K.VAR()) == va : Bool}
) -> Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(n, E.Lacks.at(Bool.pick(Nat, cl, 0n, Bool.pick(Nat, va, 1n, 2n)), St.st(m), t, i, o), i)>:
  match cl va:
    case True{} _:
      closed_gone(n, c, w, m, t, X, pt, ec, i, o)
    case False{} True{}:
      var_gone(n, c, w, m, t, X, pt, ev, i, o, Nat.is_eq(U32.to_nat(S.Ref.at(t)), i), {==})
    case False{} False{}:
      %Equal.sym(Nat, E.Lacks.form(S.Ref.kind(t)), Mg.Form(Mg.Knd(t)), form_way(t)) : Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(n, E.Lacks.row(_, St.st(m), t, o), i)>
      row_is(n, c, w, m, ok, t, X, pt, i, o, rec1, rec2, rec3, Mg.Form(Mg.Knd(t)), {==})

def go_is(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +X: Bk.Term, +pt: St.Is(c, w, t, X), +i: Nat, +o: Bool) -> Gone<m, Bool.and(o, Mg.Term.lacks(X, i)), E.Lacks.go(n, E.Lacks.look(St.st(m), t, i, o), i)>:
  match n:
    case 0n:
      at_is(0n, c, w, m, ok, t, X, pt, i, o, {==}, {==}, {==}, S.Ref.is_closed(t), {==}, S.Ref.is(t, S.K.VAR()), {==})
    case 1n++p:
      at_is(1n+p, c, w, m, ok, t, X, pt, i, o, u => U => pu => j => q => go_is(p, c, w, m, ok, u, U, pu, j, q), u => U => pu => j => q => go_is(p, c, w, m, ok, u, U, pu, j, q), u => U => pu => j => q => go_is(p, c, w, m, ok, u, U, pu, j, q), S.Ref.is_closed(t), {==}, S.Ref.is(t, S.K.VAR()), {==})

# The index 0
# -----------

# what E.Lacks.of gave: the state stays, and when it says b, the index 0 is not in X
type Of<-m: St.M, -X: Bk.Term, -r: S.St & Bool> is Data:
  Of{b: Bool, e: {r == (St.st(m), b) : S.St & Bool}, h: Imp(b, Mg.Term.lacks(X, 0n))}

def of_gone(+m: St.M, -X: Bk.Term, -r: E.Lacked, g: Gone<m, Bool.and(True{}, Mg.Term.lacks(X, 0n)), r>) -> Of<m, X, E.Lacked.of(r)>:
  match g:
    case Gone{+b, e, h}:
      %Equal.sym(E.Lacked, r, E.Lacked{St.st(m), b}, e) : Of<m, X, E.Lacked.of(_)>
      Of{b, {==}, h}

def of_is(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +X: Bk.Term, +pt: St.Is(c, w, t, X)) -> Of<m, X, E.Lacks.of(St.st(m), t)>:
  +n: Nat = U32.to_nat(U32.shr(U32.or(t, 4294967295)))
  of_gone(m, X, E.Lacks.go(n, E.Lacks.look(St.st(m), t, 0n, True{}), 0n), go_is(n, c, w, m, ok, t, X, pt, 0n, True{}))
