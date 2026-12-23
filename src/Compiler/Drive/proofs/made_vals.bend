# Drive: the values that a block gets, one by one
# ===============================================
#
# A block of the optimizer gets terms. Its values env stand for the list ys of K: here both
# are taken apart at once.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as V
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
# the laws of other packages that the proofs use are filled in these files
import ./val_den.bend as Vd

# a value is a term or a list, not both
def term.list(y: Cd.Val, -G: Type, a: R.True(Ks.Val.is_term(y)), b: R.True(Ks.Val.are_terms(y))) -> G:
  match y:
    case Cd.Val.lab{_}:
      K.ff(G, b)
    case Cd.Val.rfl{}:
      K.ff(G, b)
    case Cd.Val.opq{}:
      K.ff(G, b)
    case Cd.Val.tup{_, _, _}:
      K.ff(G, b)
    case Cd.Val.fun{_, _, _}:
      K.ff(G, b)
    case Cd.Val.exp{_, _}:
      K.ff(G, b)
    case Cd.Val.pap{_, _, _}:
      K.ff(G, b)
    case Cd.Val.nil{}:
      K.ff(G, a)
    case Cd.Val.con{_, _}:
      K.ff(G, a)

def succ.no(-G: Type, -n: Nat, l: {1n+n == 0n : Nat}) -> G:
  K.ff(G, Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 1n+n, 0n, l))

def zero.no(-G: Type, -n: Nat, l: {0n == 1n+n : Nat}) -> G:
  K.ft(G, Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 0n, 1n+n, l))

def none.of(rest: Fl.Val, +E: D.Env, +ys: Cd.Val, +d: R.Is(D.Val.den(E, rest), ys), +t: R.True(Ks.Val.are_terms(ys)), l: {Fl.Val.length(rest) == 0n : Nat}) -> R.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}):
  match rest:
    case Fl.Val.nil{}:
      ({==}, Ki.some.inj(Cd.Val, Cd.Val.nil{}, ys, d))
    case Fl.Val.con{+v, +r}:
      succ.no(R.P2({Fl.Val.nil{} == Fl.Val.con{v, r} : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Fl.Val.length(r), l)
    case Fl.Val.lab{+k}:
      term.list(ys, R.P2({Fl.Val.nil{} == Fl.Val.lab{k} : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.lab{k}, ys, d)), t)
    case Fl.Val.rfl{}:
      term.list(ys, R.P2({Fl.Val.nil{} == Fl.Val.rfl{} : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.rfl{}, ys, d)), t)
    case Fl.Val.opq{}:
      term.list(ys, R.P2({Fl.Val.nil{} == Fl.Val.opq{} : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.opq{}, ys, d)), t)
    case Fl.Val.tup{+q, +a, +b}:
      term.list(ys, R.P2({Fl.Val.nil{} == Fl.Val.tup{q, a, b} : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.tup{q, a, b}, ys, d)), t)
    case Fl.Val.ctor{+k, +a}:
      term.list(ys, R.P2({Fl.Val.nil{} == Fl.Val.ctor{k, a} : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.ctor{k, a}, ys, d)), t)
    case Fl.Val.nat{+k}:
      term.list(ys, R.P2({Fl.Val.nil{} == Fl.Val.nat{k} : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.nat{k}, ys, d)), t)
    case Fl.Val.u32{+k}:
      term.list(ys, R.P2({Fl.Val.nil{} == Fl.Val.u32{k} : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.u32{k}, ys, d)), t)
    case Fl.Val.word{+k, +a}:
      term.list(ys, R.P2({Fl.Val.nil{} == Fl.Val.word{k, a} : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.word{k, a}, ys, d)), t)
    case Fl.Val.odd{+k}:
      Sy.no.use(R.P2({Fl.Val.nil{} == Fl.Val.odd{k} : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), ys, d)
    case Fl.Val.fun{+k, +a}:
      term.list(ys, R.P2({Fl.Val.nil{} == Fl.Val.fun{k, a} : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.fun{k, a}, ys, d)), t)
    case Fl.Val.exp{+k, +a}:
      term.list(ys, R.P2({Fl.Val.nil{} == Fl.Val.exp{k, a} : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, Fl.Val.exp{k, a}, ys, d)), t)

# there are no values
def none.use(+env: Fl.Val, +ys: Cd.Val, +E: D.Env, -G: Fl.Val -> Cd.Val -> Type, +d: R.Is(D.Val.den(E, env), ys), +t: R.True(Ks.Val.are_terms(ys)), +l: {Fl.Val.length(env) == 0n : Nat}, f: G(Fl.Val.nil{}, Cd.Val.nil{})) -> G(env, ys):
  %Ki.fst({Fl.Val.nil{} == env : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}, none.of(env, E, ys, d, t, l)) : G(_, ys)
  %Ki.snd({Fl.Val.nil{} == env : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}, none.of(env, E, ys, d, t, l)) : G(Fl.Val.nil{}, _)
  f

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

# there is a first value v, which is y in K, and n more
def more.use(env: Fl.Val, +ys: Cd.Val, +E: D.Env, +n: Nat, -G: Fl.Val -> Cd.Val -> Type, d: R.Is(D.Val.den(E, env), ys), t: R.True(Ks.Val.are_terms(ys)), l: {Fl.Val.length(env) == 1n+n : Nat},
  f: @+v: Fl.Val -> @+rest: Fl.Val -> @+y: Cd.Val -> @+zs: Cd.Val -> @+dv: R.Is(D.Val.den(E, v), y) -> @+dr: R.Is(D.Val.den(E, rest), zs) -> @+ty: R.True(Ks.Val.is_term(y)) -> @+tr: R.True(Ks.Val.are_terms(zs)) ->
    @+lr: {Fl.Val.length(rest) == n : Nat} -> G(Fl.Val.con{v, rest}, Cd.Val.con{y, zs})) -> G(env, ys):
  match env:
    case Fl.Val.con{+v, +rest}:
      Sy.con.use(D.Val.den(E, v), D.Val.den(E, rest), z => @+t: R.True(Ks.Val.are_terms(z)) -> G(Fl.Val.con{v, rest}, z), ys, d,
        y => zs => dv => dr => t => f(v, rest, y, zs, dv, dr, K.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t), K.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t), Equal.cong(Nat, Nat, m => pred(m), 1n+Fl.Val.length(rest), 1n+n, l)))(t)
    case Fl.Val.nil{}:
      zero.no(G(Fl.Val.nil{}, ys), n, l)
    case Fl.Val.lab{+k}:
      zero.no(G(Fl.Val.lab{k}, ys), n, l)
    case Fl.Val.rfl{}:
      zero.no(G(Fl.Val.rfl{}, ys), n, l)
    case Fl.Val.opq{}:
      zero.no(G(Fl.Val.opq{}, ys), n, l)
    case Fl.Val.tup{+q, +a, +b}:
      zero.no(G(Fl.Val.tup{q, a, b}, ys), n, l)
    case Fl.Val.ctor{+k, +a}:
      zero.no(G(Fl.Val.ctor{k, a}, ys), n, l)
    case Fl.Val.nat{+k}:
      zero.no(G(Fl.Val.nat{k}, ys), n, l)
    case Fl.Val.u32{+k}:
      zero.no(G(Fl.Val.u32{k}, ys), n, l)
    case Fl.Val.word{+k, +a}:
      zero.no(G(Fl.Val.word{k, a}, ys), n, l)
    case Fl.Val.odd{+k}:
      zero.no(G(Fl.Val.odd{k}, ys), n, l)
    case Fl.Val.fun{+k, +a}:
      zero.no(G(Fl.Val.fun{k, a}, ys), n, l)
    case Fl.Val.exp{+k, +a}:
      zero.no(G(Fl.Val.exp{k, a}, ys), n, l)
