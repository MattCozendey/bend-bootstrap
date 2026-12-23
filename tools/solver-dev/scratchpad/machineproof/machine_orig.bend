import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/par.bend as P
import ../../../Theory/proofs/pars.bend as Ps
import ../impl.bend as T
import ../live.bend as L
import ../show.bend as Sh
import ../meaning.bend as Mn
import ../machine.bend as M
import ../values.bend as V
import ./subst.bend as Sp

# The machine: its steps are steps of the theory
# ==============================================

# the terms of a list of values: the term of the first one, then the terms of the rest
def back_con(-ns: Sh.Names, -l: Nat, v: M.Val, -rest: List<&2, M.Val>) -> {V.Env.back(ns, l, Con{v, rest}) == Con{V.Val.back(ns, l, v), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}:
  match v:
    case M.Val.Rigid{M.Head.Var{i}, Nil{}}:
      {==}
    case M.Val.Rigid{M.Head.Def{d}, Nil{}}:
      {==}
    case M.Val.Rigid{M.Head.Out{k}, Nil{}}:
      {==}
    case M.Val.Rigid{M.Head.Cut{f}, Nil{}}:
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{f, rest}), Con{V.Val.back(ns, l, f), V.Env.back(ns, l, rest)}, back_con(ns, l, f, rest)) : {Con{Ev.Env.sub(_, 0n), V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Rigid{M.Head.Cut{f}, Nil{}}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      {==}
    case M.Val.Rigid{M.Head.Rwt{e, P, f, env}, Nil{}}:
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{e, rest}), Con{V.Val.back(ns, l, e), V.Env.back(ns, l, rest)}, back_con(ns, l, e, rest)) : {Con{Bk.Term.Rwt{Ev.Env.sub(_, 0n), Ev.Term.subst(Mn.Tm.back(ns, P), V.Env.back(ns, l, env), 2n), Ev.Term.subst(Mn.Tm.back(ns, f), V.Env.back(ns, l, env), 0n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Rigid{M.Head.Rwt{e, P, f, env}, Nil{}}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      {==}
    case M.Val.Rigid{h, Con{M.Arg{q, x}, sp}}:
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{M.Val.Rigid{h, sp}, rest}), Con{V.Val.back(ns, l, M.Val.Rigid{h, sp}), V.Env.back(ns, l, rest)}, back_con(ns, l, M.Val.Rigid{h, sp}, rest)) : {Con{Bk.Term.App{q, Ev.Env.sub(_, 0n), Ev.Env.sub(V.Env.back(ns, l, Con{x, rest}), 0n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Rigid{h, Con{M.Arg{q, x}, sp}}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{x, rest}), Con{V.Val.back(ns, l, x), V.Env.back(ns, l, rest)}, back_con(ns, l, x, rest)) : {Con{Bk.Term.App{q, Ev.Env.sub(Con{V.Val.back(ns, l, M.Val.Rigid{h, sp}), V.Env.back(ns, l, rest)}, 0n), Ev.Env.sub(_, 0n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Rigid{h, Con{M.Arg{q, x}, sp}}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      {==}
    case M.Val.Lam{q, f, env}:
      {==}
    case M.Val.Prj{h, env}:
      {==}
    case M.Val.Mat{k, h, m, env}:
      {==}
    case M.Val.Efq{}:
      {==}
    case M.Val.Typ{q}:
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{q, rest}), Con{V.Val.back(ns, l, q), V.Env.back(ns, l, rest)}, back_con(ns, l, q, rest)) : {Con{Bk.Term.Typ{Ev.Env.sub(_, 0n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Typ{q}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      {==}
    case M.Val.Min{a, b}:
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{a, rest}), Con{V.Val.back(ns, l, a), V.Env.back(ns, l, rest)}, back_con(ns, l, a, rest)) : {Con{Bk.Term.Min{Ev.Env.sub(_, 0n), Ev.Env.sub(V.Env.back(ns, l, Con{b, rest}), 0n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Min{a, b}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{b, rest}), Con{V.Val.back(ns, l, b), V.Env.back(ns, l, rest)}, back_con(ns, l, b, rest)) : {Con{Bk.Term.Min{Ev.Env.sub(Con{V.Val.back(ns, l, a), V.Env.back(ns, l, rest)}, 0n), Ev.Env.sub(_, 0n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Min{a, b}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      {==}
    case M.Val.All{q, A, B, env}:
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{A, rest}), Con{V.Val.back(ns, l, A), V.Env.back(ns, l, rest)}, back_con(ns, l, A, rest)) : {Con{Bk.Term.All{q, Ev.Env.sub(_, 0n), Ev.Term.subst(Mn.Tm.back(ns, B), V.Env.back(ns, l, env), 1n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.All{q, A, B, env}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      {==}
    case M.Val.Sig{q, A, B, env}:
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{A, rest}), Con{V.Val.back(ns, l, A), V.Env.back(ns, l, rest)}, back_con(ns, l, A, rest)) : {Con{Bk.Term.Sig{q, Ev.Env.sub(_, 0n), Ev.Term.subst(Mn.Tm.back(ns, B), V.Env.back(ns, l, env), 1n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Sig{q, A, B, env}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      {==}
    case M.Val.Tup{q, a, b}:
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{a, rest}), Con{V.Val.back(ns, l, a), V.Env.back(ns, l, rest)}, back_con(ns, l, a, rest)) : {Con{Bk.Term.Tup{q, Ev.Env.sub(_, 0n), Ev.Env.sub(V.Env.back(ns, l, Con{b, rest}), 0n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Tup{q, a, b}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{b, rest}), Con{V.Val.back(ns, l, b), V.Env.back(ns, l, rest)}, back_con(ns, l, b, rest)) : {Con{Bk.Term.Tup{q, Ev.Env.sub(Con{V.Val.back(ns, l, a), V.Env.back(ns, l, rest)}, 0n), Ev.Env.sub(_, 0n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Tup{q, a, b}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      {==}
    case M.Val.Enu{ks}:
      {==}
    case M.Val.Lab{k}:
      {==}
    case M.Val.Eql{a, b, A}:
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{a, rest}), Con{V.Val.back(ns, l, a), V.Env.back(ns, l, rest)}, back_con(ns, l, a, rest)) : {Con{Bk.Term.Eql{Ev.Env.sub(_, 0n), Ev.Env.sub(V.Env.back(ns, l, Con{b, rest}), 0n), Ev.Env.sub(V.Env.back(ns, l, Con{A, rest}), 0n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Eql{a, b, A}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{b, rest}), Con{V.Val.back(ns, l, b), V.Env.back(ns, l, rest)}, back_con(ns, l, b, rest)) : {Con{Bk.Term.Eql{Ev.Env.sub(Con{V.Val.back(ns, l, a), V.Env.back(ns, l, rest)}, 0n), Ev.Env.sub(_, 0n), Ev.Env.sub(V.Env.back(ns, l, Con{A, rest}), 0n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Eql{a, b, A}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{A, rest}), Con{V.Val.back(ns, l, A), V.Env.back(ns, l, rest)}, back_con(ns, l, A, rest)) : {Con{Bk.Term.Eql{Ev.Env.sub(Con{V.Val.back(ns, l, a), V.Env.back(ns, l, rest)}, 0n), Ev.Env.sub(Con{V.Val.back(ns, l, b), V.Env.back(ns, l, rest)}, 0n), Ev.Env.sub(_, 0n)}, V.Env.back(ns, l, rest)} == Con{V.Val.back(ns, l, M.Val.Eql{a, b, A}), V.Env.back(ns, l, rest)} : List<&2, Bk.Term>}
      {==}
    case M.Val.Rfl{}:
      {==}
    case M.Val.Lazy{t, env}:
      {==}
    case M.Val.Stop{}:
      {==}

def val_of(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -s: Bk.Term, v: M.Val, -k: List<&2, M.Frame>, r: V.Reach(ds, ns, l, s, k, V.Val.back(ns, l, v))) -> V.Reach.val(ds, ns, l, s, v, k):
  match v:
    case M.Val.Stop{}:
      Unit{}
    case M.Val.Rigid{h, sp}:
      r
    case M.Val.Lam{q, f, env}:
      r
    case M.Val.Prj{h, env}:
      r
    case M.Val.Mat{j, h, m, env}:
      r
    case M.Val.Efq{}:
      r
    case M.Val.Typ{q}:
      r
    case M.Val.Min{a, b}:
      r
    case M.Val.All{q, A, B, env}:
      r
    case M.Val.Sig{q, A, B, env}:
      r
    case M.Val.Tup{q, a, b}:
      r
    case M.Val.Enu{ks}:
      r
    case M.Val.Lab{j}:
      r
    case M.Val.Eql{a, b, A}:
      r
    case M.Val.Rfl{}:
      r
    case M.Val.Lazy{t, env}:
      r

# the value of a variable: its term is what the substitution has for the variable
def at_reach(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -s: Bk.Term, env: List<&2, M.Val>, i: Nat, -k: List<&2, M.Frame>, r: V.Reach(ds, ns, l, s, k, Ev.Env.sub(V.Env.back(ns, l, env), i))) -> V.Reach.val(ds, ns, l, s, M.Env.at(env, i), k):
  match env i:
    case Nil{} _:
      Unit{}
    case Con{+v, +rest} 0n:
      val_of(ds, ns, l, s, v, k, (%back_con(ns, l, v, rest) : V.Reach(ds, ns, l, s, k, Ev.Env.sub(_, 0n)); r))
    case Con{+v, +rest} 1n++j:
      at_reach(ds, ns, l, s, rest, j, k, (%back_con(ns, l, v, rest) : V.Reach(ds, ns, l, s, k, Ev.Env.sub(_, 1n+j)); r))

# a term that reduces on goes on in the same frames
def more(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, k: List<&2, M.Frame>, +h: Bk.Term, -h2: Bk.Term, r: V.Reach(ds, ns, l, s, k, h), run: Th.Pars<ds, h, h2>) -> V.Reach(ds, ns, l, s, k, h2):
  match k:
    case Nil{}:
      P.trans(ds, s, h, h2, r, run)
    case Con{M.Frame.arg{+q, +x, +env}, +rest}:
      more(ds, ns, l, s, rest, Bk.Term.App{q, h, V.Tm.close(ns, l, x, env, 0n)}, Bk.Term.App{q, h2, V.Tm.close(ns, l, x, env, 0n)}, r, Ps.app_f(ds, q, V.Tm.close(ns, l, x, env, 0n), h, h2, run, h, {==}))
    case Con{M.Frame.app{+q, +x}, +rest}:
      more(ds, ns, l, s, rest, Bk.Term.App{q, h, V.Val.back(ns, l, x)}, Bk.Term.App{q, h2, V.Val.back(ns, l, x)}, r, Ps.app_f(ds, q, V.Val.back(ns, l, x), h, h2, run, h, {==}))
    case Con{M.Frame.fun{+q, +f}, +rest}:
      more(ds, ns, l, s, rest, Bk.Term.App{q, V.Val.back(ns, l, f), h}, Bk.Term.App{q, V.Val.back(ns, l, f), h2}, r, Ps.app_x(ds, q, V.Val.back(ns, l, f), h, h2, run, h, {==}))
    case Con{M.Frame.let{+f, +env}, +rest}:
      match r:
        case (+q, r2):
          (q, more(ds, ns, l, s, rest, Bk.Term.Let{q, h, V.Tm.close(ns, l, f, env, 1n)}, Bk.Term.Let{q, h2, V.Tm.close(ns, l, f, env, 1n)}, r2, Ps.let_v(ds, q, V.Tm.close(ns, l, f, env, 1n), h, h2, run, h, {==})))
    case Con{M.Frame.rwt{+P, +f, +env}, +rest}:
      more(ds, ns, l, s, rest, Bk.Term.Rwt{h, V.Tm.close(ns, l, P, env, 2n), V.Tm.close(ns, l, f, env, 0n)}, Bk.Term.Rwt{h2, V.Tm.close(ns, l, P, env, 2n), V.Tm.close(ns, l, f, env, 0n)}, r, Ps.rwt_e(ds, V.Tm.close(ns, l, P, env, 2n), V.Tm.close(ns, l, f, env, 0n), h, h2, run, h, {==}))
    case Con{M.Frame.min_a{+b, +env}, +rest}:
      more(ds, ns, l, s, rest, Bk.Term.Min{h, V.Tm.close(ns, l, b, env, 0n)}, Bk.Term.Min{h2, V.Tm.close(ns, l, b, env, 0n)}, r, Ps.min_a(ds, V.Tm.close(ns, l, b, env, 0n), h, h2, run, h, {==}))
    case Con{M.Frame.min_b{+a}, +rest}:
      more(ds, ns, l, s, rest, Bk.Term.Min{V.Val.back(ns, l, a), h}, Bk.Term.Min{V.Val.back(ns, l, a), h2}, r, Ps.min_b(ds, V.Val.back(ns, l, a), h, h2, run, h, {==}))
    case Con{M.Frame.tup_a{+q, +b, +env}, +rest}:
      more(ds, ns, l, s, rest, Bk.Term.Tup{q, h, V.Tm.close(ns, l, b, env, 0n)}, Bk.Term.Tup{q, h2, V.Tm.close(ns, l, b, env, 0n)}, r, Ps.tup_a(ds, q, V.Tm.close(ns, l, b, env, 0n), h, h2, run, h, {==}))
    case Con{M.Frame.tup_b{+q, +a}, +rest}:
      more(ds, ns, l, s, rest, Bk.Term.Tup{q, V.Val.back(ns, l, a), h}, Bk.Term.Tup{q, V.Val.back(ns, l, a), h2}, r, Ps.tup_b(ds, q, V.Val.back(ns, l, a), h, h2, run, h, {==}))
    case Con{M.Frame.walk{+d, +sp, +tree, +env, +q, +args}, +rest}:
      match r:
        case (o, (po, w)):
          (o, (P.trans(ds, o, h, h2, po, run), w))

# Steps
# -----
#
# One lemma for each transition of M.Machine.run that is a step of the theory: the term that
# the state before comes from is a term that the state after comes from.

# an annotation gives its term
def step_unann(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +x: T.Tm, +A: T.Tm, +env: List<&2, M.Val>, k: List<&2, M.Frame>, r: V.State.From(ds, ns, l, s, M.Mode.eval{T.Tm.Ann{x, A}, env}, k)) -> V.State.From(ds, ns, l, s, M.Mode.eval{x, env}, k):
  more(ds, ns, l, s, k, Bk.Term.Ann{V.Tm.close(ns, l, x, env, 0n), V.Tm.close(ns, l, A, env, 0n)}, V.Tm.close(ns, l, x, env, 0n), r, P.one(ds, Bk.Term.Ann{V.Tm.close(ns, l, x, env, 0n), V.Tm.close(ns, l, A, env, 0n)}, V.Tm.close(ns, l, x, env, 0n), Th.Par.unann{V.Tm.close(ns, l, x, env, 0n), V.Tm.close(ns, l, A, env, 0n), P.refl(ds, V.Tm.close(ns, l, x, env, 0n)), {==}}))

# a rewrite by {==} gives its term
def step_cast(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +P: T.Tm, +f: T.Tm, +env: List<&2, M.Val>, k: List<&2, M.Frame>, r: V.State.From(ds, ns, l, s, M.Mode.ret{M.Val.Rfl{}}, Con{M.Frame.rwt{P, f, env}, k})) -> V.State.From(ds, ns, l, s, M.Mode.eval{f, env}, k):
  more(ds, ns, l, s, k, Bk.Term.Rwt{Bk.Term.Rfl{}, V.Tm.close(ns, l, P, env, 2n), V.Tm.close(ns, l, f, env, 0n)}, V.Tm.close(ns, l, f, env, 0n), r, P.one(ds, Bk.Term.Rwt{Bk.Term.Rfl{}, V.Tm.close(ns, l, P, env, 2n), V.Tm.close(ns, l, f, env, 0n)}, V.Tm.close(ns, l, f, env, 0n), Th.Par.cast{V.Tm.close(ns, l, P, env, 2n), V.Tm.close(ns, l, f, env, 0n), P.refl(ds, V.Tm.close(ns, l, f, env, 0n)), {==}}))

# a pair match takes the two fields of a pair
def step_split(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +h: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +p: Bk.Quan, +a: M.Val, +b: M.Val, k: List<&2, M.Frame>, r: V.State.From(ds, ns, l, s, M.Mode.call{M.Val.Prj{h, env}, q, M.Val.Tup{p, a, b}}, k)) -> V.State.From(ds, ns, l, s, M.Mode.eval{h, env}, Con{M.Frame.app{Ev.Quan.fld(p, q), a}, Con{M.Frame.app{q, b}, k}}):
  more(ds, ns, l, s, k, Bk.Term.App{q, Bk.Term.Prj{V.Tm.close(ns, l, h, env, 0n)}, Bk.Term.Tup{p, V.Val.back(ns, l, a), V.Val.back(ns, l, b)}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(p, q), V.Tm.close(ns, l, h, env, 0n), V.Val.back(ns, l, a)}, V.Val.back(ns, l, b)}, r, P.one(ds, Bk.Term.App{q, Bk.Term.Prj{V.Tm.close(ns, l, h, env, 0n)}, Bk.Term.Tup{p, V.Val.back(ns, l, a), V.Val.back(ns, l, b)}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(p, q), V.Tm.close(ns, l, h, env, 0n), V.Val.back(ns, l, a)}, V.Val.back(ns, l, b)}, Th.Par.split{q, p, V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, h, env, 0n), V.Val.back(ns, l, a), V.Val.back(ns, l, a), V.Val.back(ns, l, b), V.Val.back(ns, l, b), P.refl(ds, V.Tm.close(ns, l, h, env, 0n)), P.refl(ds, V.Val.back(ns, l, a)), P.refl(ds, V.Val.back(ns, l, b)), {==}, {==}}))

# a λ-match on its own label gives its case
def step_hit(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +j: T.Label, +h: T.Tm, +m: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +i: T.Label, k: List<&2, M.Frame>, e: {T.Label.is_eq(i, j) == True{} : Bool}, r: V.State.From(ds, ns, l, s, M.Mode.call{M.Val.Mat{j, h, m, env}, q, M.Val.Lab{i}}, k)) -> V.State.From(ds, ns, l, s, M.Mode.mat(True{}, q, i, h, m, env), k):
  more(ds, ns, l, s, k, Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, j)}}, V.Tm.close(ns, l, h, env, 0n), (%Sp.label_same(i, j, e) : V.Reach(ds, ns, l, s, k, Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, _)}}); r), P.one(ds, Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, j)}}, V.Tm.close(ns, l, h, env, 0n), Th.Par.hit{q, Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n), P.refl(ds, V.Tm.close(ns, l, h, env, 0n)), {==}}))

# a λ-match on another label gives its other case on the label: the names of the two labels
# are not the same
def step_miss(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +j: T.Label, +h: T.Tm, +m: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +i: T.Label, k: List<&2, M.Frame>, ap: V.Names.Apart(ns), e: {T.Label.is_eq(i, j) == False{} : Bool}, r: V.State.From(ds, ns, l, s, M.Mode.call{M.Val.Mat{j, h, m, env}, q, M.Val.Lab{i}}, k)) -> V.State.From(ds, ns, l, s, M.Mode.mat(False{}, q, i, h, m, env), k):
  more(ds, ns, l, s, k, Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, i)}}, Bk.Term.App{q, V.Tm.close(ns, l, m, env, 0n), Bk.Term.Lab{Mn.Label.back(ns, i)}}, r, P.one(ds, Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, i)}}, Bk.Term.App{q, V.Tm.close(ns, l, m, env, 0n), Bk.Term.Lab{Mn.Label.back(ns, i)}}, Th.Par.miss{q, Mn.Label.back(ns, i), Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n), V.Tm.close(ns, l, m, env, 0n), P.refl(ds, V.Tm.close(ns, l, m, env, 0n)), ap(i, j, e), {==}, {==}}))

# a def that has a body in the table unfolds to it: the walk of the body starts right. e0 is
# open (see the end of this file): a substitution of no term changes nothing
def step_delta(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +d: Nat, +v: T.Tm, -env: List<&2, M.Val>, -k: List<&2, M.Frame>, ea: V.Body.Agrees(ds, ns, Sh.Names.def(ns, d), v), e0: {Mn.Tm.back(ns, v) == Ev.Term.subst(Mn.Tm.back(ns, v), Nil{}, 0n) : Bk.Term}, r: V.State.From(ds, ns, l, s, M.Mode.eval{T.Tm.Ref{d}, env}, k)) -> V.State.From(ds, ns, l, s, M.Mode.of_def(Some{v}, d, Nil{}), k):
  match ea:
    case (n, (A, (o, (eg, +ec)))):
      (((%e0 : Th.Pars<ds, Bk.Term.Ref{Sh.Names.def(ns, d)}, _>; P.one(ds, Bk.Term.Ref{Sh.Names.def(ns, d)}, Mn.Tm.back(ns, v), Th.Par.delta{Sh.Names.def(ns, d), n, A, o, eg, ec, {==}})), ec), r)

# The arguments that are left at a leaf
# -----------------------------------
#
# M.Mode.on gives the arguments that are left at a leaf of a case tree to the leaf in their
# order. Here the def 0 is λ{(,): g}, for an outside name g, on the pair (5, 6) of two labels:
# the theory gives g(5)(6), and so does the machine (a spine has its last argument first).
# Before 2026-12-23 the machine gave g(6)(5): this lemma failed, and so showed the defect.
def on_keeps() -> {M.Ran.val(M.Machine.run(20n, M.Table.set(T.Tm, 0n, M.Table.none{}, Some{T.Tm.Prj{T.Tm.Out{Nil{}}}}), M.Mode.call{M.Val.Rigid{M.Head.Def{0n}, Nil{}}, Bk.Quan.Q1{}, M.Val.Tup{Bk.Quan.Q1{}, M.Val.Lab{T.Label{5n}}, M.Val.Lab{T.Label{6n}}}}, Nil{}, Nil{})) == M.Val.Rigid{M.Head.Out{Nil{}}, Con{M.Arg{Bk.Quan.Q1{}, M.Val.Lab{T.Label{6n}}}, Con{M.Arg{Bk.Quan.Q1{}, M.Val.Lab{T.Label{5n}}}, Nil{}}}} : M.Val}:
  {==}

# a λ takes its argument. e1 is open (see the end of this file): the body with the values of
# env put in under one binder, and then the argument, is the body with the argument and the
# values of env put in
def step_beta(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +p: Bk.Quan, +f: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +x: M.Val, k: List<&2, M.Frame>, e1: {Ev.Term.inst(V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, x)) == Ev.Term.subst(Mn.Tm.back(ns, f), Con{V.Val.back(ns, l, x), V.Env.back(ns, l, env)}, 0n) : Bk.Term}, r: V.State.From(ds, ns, l, s, M.Mode.call{M.Val.Lam{p, f, env}, q, x}, k)) -> V.State.From(ds, ns, l, s, M.Mode.eval{f, Con{x, env}}, k):
  %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{x, env}), Con{V.Val.back(ns, l, x), V.Env.back(ns, l, env)}, back_con(ns, l, x, env)) : V.Reach(ds, ns, l, s, k, Ev.Term.subst(Mn.Tm.back(ns, f), _, 0n))
  %e1 : V.Reach(ds, ns, l, s, k, _)
  more(ds, ns, l, s, k, Bk.Term.App{q, Bk.Term.Lam{p, V.Tm.close(ns, l, f, env, 1n)}, V.Val.back(ns, l, x)}, Ev.Term.inst(V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, x)), r, P.one(ds, Bk.Term.App{q, Bk.Term.Lam{p, V.Tm.close(ns, l, f, env, 1n)}, V.Val.back(ns, l, x)}, Ev.Term.inst(V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, x)), Th.Par.beta{q, p, V.Tm.close(ns, l, f, env, 1n), V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, x), V.Val.back(ns, l, x), P.refl(ds, V.Tm.close(ns, l, f, env, 1n)), P.refl(ds, V.Val.back(ns, l, x)), {==}, {==}}))

# the value of a let comes back: the let gives its body with the value. e1 is open, as in
# step_beta
def step_unlet(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +f: T.Tm, +env: List<&2, M.Val>, +v: M.Val, k: List<&2, M.Frame>, e1: {Ev.Term.inst(V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, v)) == Ev.Term.subst(Mn.Tm.back(ns, f), Con{V.Val.back(ns, l, v), V.Env.back(ns, l, env)}, 0n) : Bk.Term}, r: V.Reach(ds, ns, l, s, Con{M.Frame.let{f, env}, k}, V.Val.back(ns, l, v))) -> V.State.From(ds, ns, l, s, M.Mode.eval{f, Con{v, env}}, k):
  match r:
    case (+q, r2):
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{v, env}), Con{V.Val.back(ns, l, v), V.Env.back(ns, l, env)}, back_con(ns, l, v, env)) : V.Reach(ds, ns, l, s, k, Ev.Term.subst(Mn.Tm.back(ns, f), _, 0n))
      %e1 : V.Reach(ds, ns, l, s, k, _)
      more(ds, ns, l, s, k, Bk.Term.Let{q, V.Val.back(ns, l, v), V.Tm.close(ns, l, f, env, 1n)}, Ev.Term.inst(V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, v)), r2, P.one(ds, Bk.Term.Let{q, V.Val.back(ns, l, v), V.Tm.close(ns, l, f, env, 1n)}, Ev.Term.inst(V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, v)), Th.Par.unlet{q, V.Val.back(ns, l, v), V.Val.back(ns, l, v), V.Tm.close(ns, l, f, env, 1n), V.Tm.close(ns, l, f, env, 1n), P.refl(ds, V.Val.back(ns, l, v)), P.refl(ds, V.Tm.close(ns, l, f, env, 1n)), {==}, {==}}))

# Open
# ----
#
# Not proven. Each statement is as it would be proven, with what blocks it.
#
# run_pars: a run from a state that the term s reduces to gives, when the fuel did not end, a
# value that s reduces to.
#
#   def run_pars(
#     n: Nat, -ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +tb: M.Table<T.Tm>,
#     ag: V.Table.Agrees(ds, ns, tb), ap: V.Names.Apart(ns), -s: Bk.Term,
#     mode: M.Mode, k: List<&2, M.Frame>, -log: List<&2, Nat>,
#     inv: V.State.From(ds, ns, l, s, mode, k)
#   ) -> V.Ran.From(ds, ns, l, s, M.Machine.run(n, tb, mode, k, log))
#
#   It is FALSE for M.Machine.run as it is: see on_swaps. With M.Mode.on changed to
#   `case Con{Arg{q, x}, rest}: Mode.on(rest, Mode.push{Frame.app{q, x}, mode})` it is an
#   induction on n with the cases of M.Machine.run, each one a step lemma and then the
#   hypothesis of the induction; a case that only moves a frame is to pass inv on as it is
#   (seen to check for M.Mode.push only).
#
# force_pars: run_pars at M.Mode.ret{v} with no frame, where s is V.Val.back(ns, l, v).
#
# What the step lemmas that are left need:
# - subst_inst (e1 of step_beta and step_unlet; also the dead let and the λ of a walk):
#   {Ev.Term.inst(Ev.Term.subst(f, e, 1n), x) == Ev.Term.subst(f, Con{x, e}, 0n)}, for the
#   kernel's terms. It is an induction on f under d binders, with the laws of Nat.is_lt,
#   Nat.sub and Nat.add on the variable.
# - subst_nil (e0 of step_delta): {t == Ev.Term.subst(t, Nil{}, 0n)}, the same kind.
# - the meet (the frame min_b): Th.Pars<ds, Min{back(a), back(v)}, back(M.Val.qmin(a, v))>,
#   by Th.Par.meet. V.Names.Apart gives that a label is a quantity for the machine when its
#   name is one for the theory.
# - the walk (M.Mode.walk and M.Frame.walk): each case keeps V.Walk.Sound. It needs that
#   Th.Pars goes under Ev.Term.spine, that the spine of a call is the kernel's spine of its
#   arguments (M.Args.of), and that a variable of a closed tree has a value (M.Env.at).
# - the leaf of a walk: false for two arguments or more, as above.
# - log_grows: not started.
