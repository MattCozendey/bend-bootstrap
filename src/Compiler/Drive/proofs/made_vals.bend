# Drive: the values that a block gets, one by one
# ===============================================
#
# A block of the optimizer gets terms. Its values env stand for the list ys of K: here both
# are taken apart at once.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as V
import ./code_sym.bend as Sy
# the laws of other packages that the proofs use are filled in these files
import ./val_den.bend as Vd
import ../../../Shared/proofs/kit.bend as K1

# a value is a term or a list, not both
def term.list(y: Cd.Val, -G: Type, a: K1.Yes(Ks.Val.is_term(y)), b: K1.Yes(Ks.Val.are_terms(y))) -> G:
  match y:
    case Cd.Val.lab{_}:
      K1.ff(G, b)
    case Cd.Val.rfl{}:
      K1.ff(G, b)
    case Cd.Val.opq{}:
      K1.ff(G, b)
    case Cd.Val.tup{_, _, _}:
      K1.ff(G, b)
    case Cd.Val.fun{_, _, _}:
      K1.ff(G, b)
    case Cd.Val.exp{_, _}:
      K1.ff(G, b)
    case Cd.Val.pap{_, _, _}:
      K1.ff(G, b)
    case Cd.Val.nil{}:
      K1.ff(G, a)
    case Cd.Val.con{_, _}:
      K1.ff(G, a)

def none.of(rest: Fl.Val, +E: D.Env, +ys: Cd.Val, +d: R.Is(D.Val.den(E, rest), ys), +t: K1.Yes(Ks.Val.are_terms(ys)), l: {Fl.Val.length(rest) == 0n : Nat}) -> K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}):
  match rest:
    case Fl.Val.nil{}:
      ({==}, K1.some.inj(Cd.Val, Cd.Val.nil{}, ys, d))
    case Fl.Val.con{+v, +r}:
      K1.succ.zero(K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Fl.Val.length(r), l)
    case Fl.Val.lab{+k}:
      term.list(ys, K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, rest, ys, d)), t)
    case Fl.Val.rfl{}:
      term.list(ys, K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, rest, ys, d)), t)
    case Fl.Val.opq{}:
      term.list(ys, K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, rest, ys, d)), t)
    case Fl.Val.tup{+q, +a, +b}:
      term.list(ys, K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, rest, ys, d)), t)
    case Fl.Val.ctor{+k, +a}:
      term.list(ys, K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, rest, ys, d)), t)
    case Fl.Val.nat{+k}:
      term.list(ys, K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, rest, ys, d)), t)
    case Fl.Val.u32{+k}:
      term.list(ys, K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, rest, ys, d)), t)
    case Fl.Val.word{+k, +a}:
      term.list(ys, K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, rest, ys, d)), t)
    case Fl.Val.odd{+k}:
      Sy.no.use(K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), ys, d)
    case Fl.Val.fun{+k, +a}:
      term.list(ys, K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, rest, ys, d)), t)
    case Fl.Val.exp{+k, +a}:
      term.list(ys, K1.P2({Fl.Val.nil{} == rest : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}), Equal.sym(Bool, True{}, Ks.Val.is_term(ys), V.val.term(E, rest, ys, d)), t)

# there are no values
def none.use(+env: Fl.Val, +ys: Cd.Val, +E: D.Env, -G: Fl.Val -> Cd.Val -> Type, +d: R.Is(D.Val.den(E, env), ys), +t: K1.Yes(Ks.Val.are_terms(ys)), +l: {Fl.Val.length(env) == 0n : Nat}, f: G(Fl.Val.nil{}, Cd.Val.nil{})) -> G(env, ys):
  %K1.p2.fst({Fl.Val.nil{} == env : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}, none.of(env, E, ys, d, t, l)) : G(_, ys)
  %K1.p2.snd({Fl.Val.nil{} == env : Fl.Val}, {Cd.Val.nil{} == ys : Cd.Val}, none.of(env, E, ys, d, t, l)) : G(Fl.Val.nil{}, _)
  f

# there is a first value v, which is y in K, and n more
def more.use(env: Fl.Val, +ys: Cd.Val, +E: D.Env, +n: Nat, -G: Fl.Val -> Cd.Val -> Type, d: R.Is(D.Val.den(E, env), ys), t: K1.Yes(Ks.Val.are_terms(ys)), l: {Fl.Val.length(env) == 1n+n : Nat},
  f: @+v: Fl.Val -> @+rest: Fl.Val -> @+y: Cd.Val -> @+zs: Cd.Val -> @+dv: R.Is(D.Val.den(E, v), y) -> @+dr: R.Is(D.Val.den(E, rest), zs) -> @+ty: K1.Yes(Ks.Val.is_term(y)) -> @+tr: K1.Yes(Ks.Val.are_terms(zs)) ->
    @+lr: {Fl.Val.length(rest) == n : Nat} -> G(Fl.Val.con{v, rest}, Cd.Val.con{y, zs})) -> G(env, ys):
  match env:
    case Fl.Val.con{+v, +rest}:
      Sy.con.use(D.Val.den(E, v), D.Val.den(E, rest), z => @+t: K1.Yes(Ks.Val.are_terms(z)) -> G(env, z), ys, d,
        y => zs => dv => dr => t => f(v, rest, y, zs, dv, dr, K1.and.l(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t), K1.and.r(Ks.Val.is_term(y), Ks.Val.are_terms(zs), t), (%l : {K1.pred(1n+Fl.Val.length(rest)) == K1.pred(_) : Nat}; {==})))(t)
    case Fl.Val.nil{}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.lab{+k}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.rfl{}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.opq{}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.tup{+q, +a, +b}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.ctor{+k, +a}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.nat{+k}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.u32{+k}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.word{+k, +a}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.odd{+k}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.fun{+k, +a}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.exp{+k, +a}:
      K1.zero.succ(G(env, ys), n, l)
