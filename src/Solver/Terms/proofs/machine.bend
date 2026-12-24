import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/par.bend as P
import ../../../Theory/proofs/pars.bend as Ps
import ../../../Theory/proofs/subst.bend as Su
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Prims/proofs/kit.bend as Pk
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

# a λ-match on a label: its own case, or its other case on the label
def step_mat(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, same: Bool, +j: T.Label, +h: T.Tm, +m: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +i: T.Label, k: List<&2, M.Frame>, ap: V.Names.Apart(ns), e: {T.Label.is_eq(i, j) == same : Bool}, r: V.State.From(ds, ns, l, s, M.Mode.call{M.Val.Mat{j, h, m, env}, q, M.Val.Lab{i}}, k)) -> V.State.From(ds, ns, l, s, M.Mode.mat(same, q, i, h, m, env), k):
  match same:
    case True{}:
      step_hit(ds, ns, l, s, j, h, m, env, q, i, k, e, r)
    case False{}:
      step_miss(ds, ns, l, s, j, h, m, env, q, i, k, ap, e, r)

# The kernel's terms of a call
# ----------------------------

# a run of steps of a term is one of the term on arguments
def spine_pars(-ds: List<&2, Bk.Def>, xs: List<&2, Ev.Arg>, +t: Bk.Term, -t2: Bk.Term, run: Th.Pars<ds, t, t2>) -> Th.Pars<ds, Ev.Term.spine(xs, t), Ev.Term.spine(xs, t2)>:
  match xs:
    case Nil{}:
      run
    case Con{Ev.Arg{+q, +x}, rest}:
      spine_pars(ds, rest, Bk.Term.App{q, t, x}, Bk.Term.App{q, t2, x}, Ps.app_f(ds, q, x, t, t2, run, t, {==}))

# the term of the call of the def d on the spine sp is the name of d on the arguments of sp,
# the first one first, as the kernel has them
def def_spine(+ns: Sh.Names, +l: Nat, +d: Nat, sp: List<&2, M.Arg>, acc: List<&2, M.Arg>) -> {Ev.Term.spine(V.Args.back(ns, l, M.Args.of(sp, acc)), Bk.Term.Ref{Sh.Names.def(ns, d)}) == Ev.Term.spine(V.Args.back(ns, l, acc), V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp})) : Bk.Term}:
  match sp:
    case Nil{}:
      {==}
    case Con{M.Arg{q, x}, rest}:
      def_spine(ns, l, d, rest, Con{M.Arg{q, x}, acc})

# the value of a variable that env has a value for: its term is what the substitution has
def at_back(+ns: Sh.Names, +l: Nat, env: List<&2, M.Val>, i: Nat, h: {Nat.is_lt(i, V.Env.len(env)) == True{} : Bool}) -> {Ev.Env.sub(V.Env.back(ns, l, env), i) == V.Val.back(ns, l, M.Env.at(env, i)) : Bk.Term}:
  match env i:
    case Nil{} +j:
      K.lt.zero({Ev.Env.sub(V.Env.back(ns, l, Nil{}), j) == V.Val.back(ns, l, M.Env.at(Nil{}, j)) : Bk.Term}, j, h)
    case Con{+v, +rest} 0n:
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{v, rest}), Con{V.Val.back(ns, l, v), V.Env.back(ns, l, rest)}, back_con(ns, l, v, rest)) : {Ev.Env.sub(_, 0n) == V.Val.back(ns, l, v) : Bk.Term}
      {==}
    case Con{+v, +rest} 1n++j:
      %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{v, rest}), Con{V.Val.back(ns, l, v), V.Env.back(ns, l, rest)}, back_con(ns, l, v, rest)) : {Ev.Env.sub(_, 1n+j) == V.Val.back(ns, l, M.Env.at(rest, j)) : Bk.Term}
      at_back(ns, l, rest, j, h)

# a body with the values of env put in under its binder, and then the term of x for the
# binder, is the body with x and the values of env put in
def close_con(+ns: Sh.Names, +l: Nat, +f: T.Tm, +env: List<&2, M.Val>, +x: M.Val) -> {Ev.Term.inst(V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, x)) == V.Tm.close(ns, l, f, Con{x, env}, 0n) : Bk.Term}:
  %Equal.sym(List<&2, Bk.Term>, V.Env.back(ns, l, Con{x, env}), Con{V.Val.back(ns, l, x), V.Env.back(ns, l, env)}, back_con(ns, l, x, env)) : {Ev.Term.inst(V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, x)) == Ev.Term.subst(Mn.Tm.back(ns, f), _, 0n) : Bk.Term}
  Su.subst_inst(Mn.Tm.back(ns, f), V.Env.back(ns, l, env), V.Val.back(ns, l, x))

# a λ on an argument reduces to its body with the argument
def beta_pars(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +p: Bk.Quan, +f: T.Tm, +env: List<&2, M.Val>, +x: M.Val) -> Th.Pars<ds, Bk.Term.App{q, Bk.Term.Lam{p, V.Tm.close(ns, l, f, env, 1n)}, V.Val.back(ns, l, x)}, V.Tm.close(ns, l, f, Con{x, env}, 0n)>:
  %close_con(ns, l, f, env, x) : Th.Pars<ds, Bk.Term.App{q, Bk.Term.Lam{p, V.Tm.close(ns, l, f, env, 1n)}, V.Val.back(ns, l, x)}, _>
  P.one(ds, Bk.Term.App{q, Bk.Term.Lam{p, V.Tm.close(ns, l, f, env, 1n)}, V.Val.back(ns, l, x)}, Ev.Term.inst(V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, x)), Th.Par.beta{q, p, V.Tm.close(ns, l, f, env, 1n), V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, x), V.Val.back(ns, l, x), P.refl(ds, V.Tm.close(ns, l, f, env, 1n)), P.refl(ds, V.Val.back(ns, l, x)), {==}, {==}})

# a def with a body in the table reduces to the body
def delta_pars(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +d: Nat, +v: T.Tm, n: List<&2, Word(8n)>, A: Bk.Term, o: Bool, eg: {Ev.Book.get(ds, Sh.Names.def(ns, d)) == Some{Bk.Def{n, A, Mn.Tm.back(ns, v), o}} : Maybe<Bk.Def>}, ec: {Th.Term.is_closed(Mn.Tm.back(ns, v), 0n) == True{} : Bool}) -> Th.Pars<ds, Bk.Term.Ref{Sh.Names.def(ns, d)}, Ev.Term.subst(Mn.Tm.back(ns, v), Nil{}, 0n)>:
  %Su.subst_nil(Mn.Tm.back(ns, v), 0n) : Th.Pars<ds, Bk.Term.Ref{Sh.Names.def(ns, d)}, _>
  P.one(ds, Bk.Term.Ref{Sh.Names.def(ns, d)}, Mn.Tm.back(ns, v), Th.Par.delta{Sh.Names.def(ns, d), n, A, o, eg, ec, {==}})

# a def that has a body in the table unfolds to it: the walk of the body starts right
def step_delta(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +d: Nat, +v: T.Tm, -env: List<&2, M.Val>, -k: List<&2, M.Frame>, ea: V.Body.Agrees(ds, ns, Sh.Names.def(ns, d), v), r: V.State.From(ds, ns, l, s, M.Mode.eval{T.Tm.Ref{d}, env}, k)) -> V.State.From(ds, ns, l, s, M.Mode.of_def(Some{v}, d, Nil{}), k):
  match ea:
    case (n, (A, (o, (eg, +ec)))):
      ((delta_pars(ds, ns, d, v, n, A, o, eg, ec), ec), r)

# The arguments that are left at a leaf
# -----------------------------------
#
# M.Mode.on gives the arguments that are left at a leaf of a case tree to the leaf in their
# order. Here the def 0 is λ{(,): g}, for an outside name g, on the pair (5, 6) of two labels:
# the theory gives g(5)(6), and so does the machine (a spine has its last argument first).
# Before 2026-12-23 the machine gave g(6)(5): this lemma failed, and so showed the defect.
def on_keeps() -> {M.Ran.val(M.Machine.run(20n, M.Table.set(T.Tm, 0n, M.Table.none{}, Some{T.Tm.Prj{T.Tm.Out{Nil{}}}}), M.Mode.call{M.Val.Rigid{M.Head.Def{0n}, Nil{}}, Bk.Quan.Q1{}, M.Val.Tup{Bk.Quan.Q1{}, M.Val.Lab{T.Label{5n}}, M.Val.Lab{T.Label{6n}}}}, Nil{}, Nil{})) == M.Val.Rigid{M.Head.Out{Nil{}}, Con{M.Arg{Bk.Quan.Q1{}, M.Val.Lab{T.Label{6n}}}, Con{M.Arg{Bk.Quan.Q1{}, M.Val.Lab{T.Label{5n}}}, Nil{}}}} : M.Val}:
  {==}

# a λ takes its argument
def step_beta(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +p: Bk.Quan, +f: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +x: M.Val, k: List<&2, M.Frame>, r: V.State.From(ds, ns, l, s, M.Mode.call{M.Val.Lam{p, f, env}, q, x}, k)) -> V.State.From(ds, ns, l, s, M.Mode.eval{f, Con{x, env}}, k):
  more(ds, ns, l, s, k, Bk.Term.App{q, Bk.Term.Lam{p, V.Tm.close(ns, l, f, env, 1n)}, V.Val.back(ns, l, x)}, V.Tm.close(ns, l, f, Con{x, env}, 0n), r, beta_pars(ds, ns, l, q, p, f, env, x))

# a let reduces to its body with its value
def unlet_pars(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +f: T.Tm, +env: List<&2, M.Val>, +v: M.Val) -> Th.Pars<ds, Bk.Term.Let{q, V.Val.back(ns, l, v), V.Tm.close(ns, l, f, env, 1n)}, V.Tm.close(ns, l, f, Con{v, env}, 0n)>:
  %close_con(ns, l, f, env, v) : Th.Pars<ds, Bk.Term.Let{q, V.Val.back(ns, l, v), V.Tm.close(ns, l, f, env, 1n)}, _>
  P.one(ds, Bk.Term.Let{q, V.Val.back(ns, l, v), V.Tm.close(ns, l, f, env, 1n)}, Ev.Term.inst(V.Tm.close(ns, l, f, env, 1n), V.Val.back(ns, l, v)), Th.Par.unlet{q, V.Val.back(ns, l, v), V.Val.back(ns, l, v), V.Tm.close(ns, l, f, env, 1n), V.Tm.close(ns, l, f, env, 1n), P.refl(ds, V.Val.back(ns, l, v)), P.refl(ds, V.Tm.close(ns, l, f, env, 1n)), {==}, {==}})

# the value of a let comes back: the let gives its body with the value
def step_unlet(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +f: T.Tm, +env: List<&2, M.Val>, +v: M.Val, k: List<&2, M.Frame>, r: V.Reach(ds, ns, l, s, Con{M.Frame.let{f, env}, k}, V.Val.back(ns, l, v))) -> V.State.From(ds, ns, l, s, M.Mode.eval{f, Con{v, env}}, k):
  match r:
    case (+q, r2):
      more(ds, ns, l, s, k, Bk.Term.Let{q, V.Val.back(ns, l, v), V.Tm.close(ns, l, f, env, 1n)}, V.Tm.close(ns, l, f, Con{v, env}, 0n), r2, unlet_pars(ds, ns, l, q, f, env, v))

# a let: a live one reduces its value first, and a dead one gives its body with the value
# as it is
def step_let(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, live: Bool, +q: Bk.Quan, +v: T.Tm, +f: T.Tm, +env: List<&2, M.Val>, k: List<&2, M.Frame>, r: V.State.From(ds, ns, l, s, M.Mode.eval{T.Tm.Let{q, v, f}, env}, k)) -> V.State.From(ds, ns, l, s, M.Mode.bind(live, v, env, M.Frame.let{f, env}, M.Mode.eval{f, Con{M.Val.Lazy{v, env}, env}}), k):
  match live:
    case True{}:
      (q, r)
    case False{}:
      more(ds, ns, l, s, k, Bk.Term.Let{q, V.Tm.close(ns, l, v, env, 0n), V.Tm.close(ns, l, f, env, 1n)}, V.Tm.close(ns, l, f, Con{M.Val.Lazy{v, env}, env}, 0n), r, unlet_pars(ds, ns, l, q, f, env, M.Val.Lazy{v, env}))

# a pair: a live first field is reduced first
def step_tup(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, live: Bool, -q: Bk.Quan, -a: T.Tm, -b: T.Tm, -env: List<&2, M.Val>, -k: List<&2, M.Frame>, r: V.State.From(ds, ns, l, s, M.Mode.eval{T.Tm.Tup{q, a, b}, env}, k)) -> V.State.From(ds, ns, l, s, M.Mode.bind(live, a, env, M.Frame.tup_a{q, b, env}, M.Mode.push{M.Frame.tup_b{q, M.Val.Lazy{a, env}}, M.Mode.eval{b, env}}), k):
  match live:
    case True{}:
      r
    case False{}:
      r

# a function has its value: a live argument is reduced first
def step_arg(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, live: Bool, -q: Bk.Quan, -v: M.Val, -x: T.Tm, -env: List<&2, M.Val>, -k: List<&2, M.Frame>, r: V.Reach(ds, ns, l, s, k, Bk.Term.App{q, V.Val.back(ns, l, v), V.Tm.close(ns, l, x, env, 0n)})) -> V.State.From(ds, ns, l, s, M.Mode.bind(live, x, env, M.Frame.fun{q, v}, M.Mode.call{v, q, M.Val.Lazy{x, env}}), k):
  match live:
    case True{}:
      r
    case False{}:
      r

# the def d on the spine sp: the walk of its body starts right, or the call stays
def step_def(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, body: Maybe<&2, T.Tm>, +d: Nat, +sp: List<&2, M.Arg>, -k: List<&2, M.Frame>, ea: V.Entry.Agrees(ds, ns, d, body), r: V.Reach(ds, ns, l, s, k, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}))) -> V.State.From(ds, ns, l, s, M.Mode.of_def(body, d, sp), k):
  match body:
    case None{}:
      r
    case Some{+v}:
      match ea:
        case (n, (A, (o, (eg, +ec)))):
          (((%def_spine(ns, l, d, sp, Nil{}) : Th.Pars<ds, _, Ev.Term.spine(V.Args.back(ns, l, M.Args.of(sp, Nil{})), V.Tm.close(ns, l, v, Nil{}, 0n))>; spine_pars(ds, V.Args.back(ns, l, M.Args.of(sp, Nil{})), Bk.Term.Ref{Sh.Names.def(ns, d)}, V.Tm.close(ns, l, v, Nil{}, 0n), delta_pars(ds, ns, d, v, n, A, o, eg, ec))), ec), r)

# The meet
# --------

# a value that the machine has as the label of q: its term is that label
def val_quan(+ns: Sh.Names, +l: Nat, v: M.Val, q: Bk.Quan, h: {True{} == M.Val.is_quan(v, q) : Bool}) -> {Th.Term.quan(q) == V.Val.back(ns, l, v) : Bk.Term}:
  match v q:

    case M.Val.Lab{+k} Bk.Quan.Q0{}:
      %Equal.sym(T.Label, k, T.Label{0n}, Sp.label_same(k, T.Label{0n}, Equal.sym(Bool, True{}, T.Label.is_eq(k, T.Label{0n}), h))) : {Th.Term.quan(Bk.Quan.Q0{}) == V.Val.back(ns, l, M.Val.Lab{_}) : Bk.Term}
      {==}

    case M.Val.Lab{+k} Bk.Quan.Q1{}:
      %Equal.sym(T.Label, k, T.Label{1n}, Sp.label_same(k, T.Label{1n}, Equal.sym(Bool, True{}, T.Label.is_eq(k, T.Label{1n}), h))) : {Th.Term.quan(Bk.Quan.Q1{}) == V.Val.back(ns, l, M.Val.Lab{_}) : Bk.Term}
      {==}

    case M.Val.Lab{+k} Bk.Quan.Q2{}:
      %Equal.sym(T.Label, k, T.Label{2n}, Sp.label_same(k, T.Label{2n}, Equal.sym(Bool, True{}, T.Label.is_eq(k, T.Label{2n}), h))) : {Th.Term.quan(Bk.Quan.Q2{}) == V.Val.back(ns, l, M.Val.Lab{_}) : Bk.Term}
      {==}

    case M.Val.Rigid{ah, asp} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Rigid{ah, asp}) : Bk.Term}, h)

    case M.Val.Lam{aq, af, aenv} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Lam{aq, af, aenv}) : Bk.Term}, h)

    case M.Val.Prj{ah, aenv} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Prj{ah, aenv}) : Bk.Term}, h)

    case M.Val.Mat{aj, ah, am, aenv} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Mat{aj, ah, am, aenv}) : Bk.Term}, h)

    case M.Val.Efq{} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Efq{}) : Bk.Term}, h)

    case M.Val.Typ{aq} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Typ{aq}) : Bk.Term}, h)

    case M.Val.Min{aa, ab} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Min{aa, ab}) : Bk.Term}, h)

    case M.Val.All{aq, aA, aB, aenv} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.All{aq, aA, aB, aenv}) : Bk.Term}, h)

    case M.Val.Sig{aq, aA, aB, aenv} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Sig{aq, aA, aB, aenv}) : Bk.Term}, h)

    case M.Val.Tup{aq, aa, ab} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Tup{aq, aa, ab}) : Bk.Term}, h)

    case M.Val.Enu{aks} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Enu{aks}) : Bk.Term}, h)

    case M.Val.Eql{aa, ab, aA} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Eql{aa, ab, aA}) : Bk.Term}, h)

    case M.Val.Rfl{} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Rfl{}) : Bk.Term}, h)

    case M.Val.Lazy{at, aenv} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Lazy{at, aenv}) : Bk.Term}, h)

    case M.Val.Stop{} r:
      K.ft({Th.Term.quan(r) == V.Val.back(ns, l, M.Val.Stop{}) : Bk.Term}, h)

# a term that the theory has as the label of q is that label
def term_quan(t: Bk.Term, +q: Bk.Quan, h: {True{} == Th.Term.is_quan(t, q) : Bool}) -> {Th.Term.quan(q) == t : Bk.Term}:
  match t:
    case Bk.Term.Lab{+k}:
      Equal.cong(List<&2, Word(8n)>, Bk.Term, n => Bk.Term.Lab{n}, Ev.Quan.name(q), k, Equal.sym(List<&2, Word(8n)>, k, Ev.Quan.name(q), Pk.name.eq(k, Ev.Quan.name(q), Equal.sym(Bool, True{}, Sd.Name.is_eq(k, Ev.Quan.name(q)), h))))

    case Bk.Term.Var{p1}:
      K.ft({Th.Term.quan(q) == Bk.Term.Var{p1} : Bk.Term}, h)

    case Bk.Term.Ref{p1}:
      K.ft({Th.Term.quan(q) == Bk.Term.Ref{p1} : Bk.Term}, h)

    case Bk.Term.Ann{p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Ann{p1, p2} : Bk.Term}, h)

    case Bk.Term.Let{p1, p2, p3}:
      K.ft({Th.Term.quan(q) == Bk.Term.Let{p1, p2, p3} : Bk.Term}, h)

    case Bk.Term.Typ{p1}:
      K.ft({Th.Term.quan(q) == Bk.Term.Typ{p1} : Bk.Term}, h)

    case Bk.Term.Min{p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Min{p1, p2} : Bk.Term}, h)

    case Bk.Term.All{p1, p2, p3}:
      K.ft({Th.Term.quan(q) == Bk.Term.All{p1, p2, p3} : Bk.Term}, h)

    case Bk.Term.Lam{p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Lam{p1, p2} : Bk.Term}, h)

    case Bk.Term.App{p1, p2, p3}:
      K.ft({Th.Term.quan(q) == Bk.Term.App{p1, p2, p3} : Bk.Term}, h)

    case Bk.Term.Sig{p1, p2, p3}:
      K.ft({Th.Term.quan(q) == Bk.Term.Sig{p1, p2, p3} : Bk.Term}, h)

    case Bk.Term.Tup{p1, p2, p3}:
      K.ft({Th.Term.quan(q) == Bk.Term.Tup{p1, p2, p3} : Bk.Term}, h)

    case Bk.Term.Prj{p1}:
      K.ft({Th.Term.quan(q) == Bk.Term.Prj{p1} : Bk.Term}, h)

    case Bk.Term.Enu{p1}:
      K.ft({Th.Term.quan(q) == Bk.Term.Enu{p1} : Bk.Term}, h)

    case Bk.Term.Mat{p1, p2, p3}:
      K.ft({Th.Term.quan(q) == Bk.Term.Mat{p1, p2, p3} : Bk.Term}, h)

    case Bk.Term.Efq{}:
      K.ft({Th.Term.quan(q) == Bk.Term.Efq{} : Bk.Term}, h)

    case Bk.Term.Eql{p1, p2, p3}:
      K.ft({Th.Term.quan(q) == Bk.Term.Eql{p1, p2, p3} : Bk.Term}, h)

    case Bk.Term.Rfl{}:
      K.ft({Th.Term.quan(q) == Bk.Term.Rfl{} : Bk.Term}, h)

    case Bk.Term.Rwt{p1, p2, p3}:
      K.ft({Th.Term.quan(q) == Bk.Term.Rwt{p1, p2, p3} : Bk.Term}, h)

# the meet of a term and the label of 2 is the term
def meet_two(t2: Bool, +A: Bk.Term, +e: {t2 == Th.Term.is_quan(A, Bk.Quan.Q2{}) : Bool}) -> {A == Th.Term.qmin(A, Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}:
  match t2:
    case True{}:
      %e : {A == Th.Term.qmin.pick(_, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q2{}), Bk.Quan.Q2{}), Th.Term.is_quan(A, Bk.Quan.Q0{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q2{}), Bk.Quan.Q0{}), Th.Term.is_quan(A, Bk.Quan.Q1{}) && Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q2{}), Bk.Quan.Q1{}), A, Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}
      Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), A, term_quan(A, Bk.Quan.Q2{}, e))
    case False{}:
      %e : {A == Th.Term.qmin.pick(_, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q2{}), Bk.Quan.Q2{}), Th.Term.is_quan(A, Bk.Quan.Q0{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q2{}), Bk.Quan.Q0{}), Th.Term.is_quan(A, Bk.Quan.Q1{}) && Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q2{}), Bk.Quan.Q1{}), A, Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}
      {==}

# the meet of the label of 0 and a term is the label of 0
def meet_zero_a(u2: Bool, +b: Bk.Term, e: {u2 == Th.Term.is_quan(b, Bk.Quan.Q2{}) : Bool}) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), b) : Bk.Term}:
  match u2:
    case True{}:
      %e : {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), _, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Th.Term.is_quan(b, Bk.Quan.Q0{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{}) && Th.Term.is_quan(b, Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q0{}), b) : Bk.Term}
      {==}
    case False{}:
      %e : {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), _, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Th.Term.is_quan(b, Bk.Quan.Q0{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{}) && Th.Term.is_quan(b, Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q0{}), b) : Bk.Term}
      {==}

# the meet of a term and the label of 0 is the label of 0
def meet_zero_b(t2: Bool, t0: Bool, +a: Bk.Term, e2: {t2 == Th.Term.is_quan(a, Bk.Quan.Q2{}) : Bool}, e0: {t0 == Th.Term.is_quan(a, Bk.Quan.Q0{}) : Bool}) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin(a, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}:
  match t2 t0:
    case True{} _:
      %e2 : {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(_, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Th.Term.is_quan(a, Bk.Quan.Q1{}) && Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{}), a, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}
      {==}
    case False{} True{}:
      %e2 : {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(_, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Th.Term.is_quan(a, Bk.Quan.Q1{}) && Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{}), a, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}
      %e0 : {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(False{}, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), _, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Th.Term.is_quan(a, Bk.Quan.Q1{}) && Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{}), a, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}
      {==}
    case False{} False{}:
      %e2 : {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(_, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Th.Term.is_quan(a, Bk.Quan.Q1{}) && Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{}), a, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}
      %e0 : {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(False{}, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), _, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Th.Term.is_quan(a, Bk.Quan.Q1{}) && Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{}), a, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}
      {==}

# the meet of two values, as the machine picks it, is one that the theory reduces to
def meet_pick(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, a2: Bool, b2: Bool, a0: Bool, b0: Bool, both1: Bool, +a: M.Val, +b: M.Val, ha2: {a2 == M.Val.is_quan(a, Bk.Quan.Q2{}) : Bool}, hb2: {b2 == M.Val.is_quan(b, Bk.Quan.Q2{}) : Bool}, ha0: {a0 == M.Val.is_quan(a, Bk.Quan.Q0{}) : Bool}, hb0: {b0 == M.Val.is_quan(b, Bk.Quan.Q0{}) : Bool}, +h1: {both1 == (M.Val.is_quan(a, Bk.Quan.Q1{}) && M.Val.is_quan(b, Bk.Quan.Q1{})) : Bool}) -> Th.Pars<ds, Bk.Term.Min{V.Val.back(ns, l, a), V.Val.back(ns, l, b)}, V.Val.back(ns, l, M.Val.qmin.pick(a2, b2, a0, b0, both1, a, b))>:
  match a2 b2 a0 b0 both1:
    case True{} _ _ _ _:
      %val_quan(ns, l, a, Bk.Quan.Q2{}, ha2) : Th.Pars<ds, Bk.Term.Min{_, V.Val.back(ns, l, b)}, V.Val.back(ns, l, b)>
      P.one(ds, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q2{}), V.Val.back(ns, l, b)}, V.Val.back(ns, l, b), Th.Par.meet{Th.Term.quan(Bk.Quan.Q2{}), Th.Term.quan(Bk.Quan.Q2{}), V.Val.back(ns, l, b), V.Val.back(ns, l, b), P.refl(ds, Th.Term.quan(Bk.Quan.Q2{})), P.refl(ds, V.Val.back(ns, l, b)), {==}, {==}})
    case False{} True{} _ _ _:
      %val_quan(ns, l, b, Bk.Quan.Q2{}, hb2) : Th.Pars<ds, Bk.Term.Min{V.Val.back(ns, l, a), _}, V.Val.back(ns, l, a)>
      P.one(ds, Bk.Term.Min{V.Val.back(ns, l, a), Th.Term.quan(Bk.Quan.Q2{})}, V.Val.back(ns, l, a), Th.Par.meet{V.Val.back(ns, l, a), V.Val.back(ns, l, a), Th.Term.quan(Bk.Quan.Q2{}), Th.Term.quan(Bk.Quan.Q2{}), P.refl(ds, V.Val.back(ns, l, a)), P.refl(ds, Th.Term.quan(Bk.Quan.Q2{})), {==}, meet_two(Th.Term.is_quan(V.Val.back(ns, l, a), Bk.Quan.Q2{}), V.Val.back(ns, l, a), {==})})
    case False{} False{} True{} _ _:
      %val_quan(ns, l, a, Bk.Quan.Q0{}, ha0) : Th.Pars<ds, Bk.Term.Min{_, V.Val.back(ns, l, b)}, Th.Term.quan(Bk.Quan.Q0{})>
      P.one(ds, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q0{}), V.Val.back(ns, l, b)}, Th.Term.quan(Bk.Quan.Q0{}), Th.Par.meet{Th.Term.quan(Bk.Quan.Q0{}), Th.Term.quan(Bk.Quan.Q0{}), V.Val.back(ns, l, b), V.Val.back(ns, l, b), P.refl(ds, Th.Term.quan(Bk.Quan.Q0{})), P.refl(ds, V.Val.back(ns, l, b)), {==}, meet_zero_a(Th.Term.is_quan(V.Val.back(ns, l, b), Bk.Quan.Q2{}), V.Val.back(ns, l, b), {==})})
    case False{} False{} False{} True{} _:
      %val_quan(ns, l, b, Bk.Quan.Q0{}, hb0) : Th.Pars<ds, Bk.Term.Min{V.Val.back(ns, l, a), _}, Th.Term.quan(Bk.Quan.Q0{})>
      P.one(ds, Bk.Term.Min{V.Val.back(ns, l, a), Th.Term.quan(Bk.Quan.Q0{})}, Th.Term.quan(Bk.Quan.Q0{}), Th.Par.meet{V.Val.back(ns, l, a), V.Val.back(ns, l, a), Th.Term.quan(Bk.Quan.Q0{}), Th.Term.quan(Bk.Quan.Q0{}), P.refl(ds, V.Val.back(ns, l, a)), P.refl(ds, Th.Term.quan(Bk.Quan.Q0{})), {==}, meet_zero_b(Th.Term.is_quan(V.Val.back(ns, l, a), Bk.Quan.Q2{}), Th.Term.is_quan(V.Val.back(ns, l, a), Bk.Quan.Q0{}), V.Val.back(ns, l, a), {==}, {==})})
    case False{} False{} False{} False{} True{}:
      %val_quan(ns, l, a, Bk.Quan.Q1{}, Equal.sym(Bool, M.Val.is_quan(a, Bk.Quan.Q1{}), True{}, K.and.l(M.Val.is_quan(a, Bk.Quan.Q1{}), M.Val.is_quan(b, Bk.Quan.Q1{}), Equal.sym(Bool, True{}, Bool.and(M.Val.is_quan(a, Bk.Quan.Q1{}), M.Val.is_quan(b, Bk.Quan.Q1{})), h1)))) : Th.Pars<ds, Bk.Term.Min{_, V.Val.back(ns, l, b)}, Th.Term.quan(Bk.Quan.Q1{})>
      %val_quan(ns, l, b, Bk.Quan.Q1{}, Equal.sym(Bool, M.Val.is_quan(b, Bk.Quan.Q1{}), True{}, K.and.r(M.Val.is_quan(a, Bk.Quan.Q1{}), M.Val.is_quan(b, Bk.Quan.Q1{}), Equal.sym(Bool, True{}, Bool.and(M.Val.is_quan(a, Bk.Quan.Q1{}), M.Val.is_quan(b, Bk.Quan.Q1{})), h1)))) : Th.Pars<ds, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q1{}), _}, Th.Term.quan(Bk.Quan.Q1{})>
      P.one(ds, Bk.Term.Min{Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{})}, Th.Term.quan(Bk.Quan.Q1{}), Th.Par.meet{Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{}), P.refl(ds, Th.Term.quan(Bk.Quan.Q1{})), P.refl(ds, Th.Term.quan(Bk.Quan.Q1{})), {==}, {==}})
    case False{} False{} False{} False{} False{}:
      Th.Pars.refl{{==}}

# the second value of a meet comes back: the meet of the two values
def step_meet(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +a: M.Val, +v: M.Val, k: List<&2, M.Frame>, r: V.Reach(ds, ns, l, s, Con{M.Frame.min_b{a}, k}, V.Val.back(ns, l, v))) -> V.Reach.val(ds, ns, l, s, M.Val.qmin(a, v), k):
  val_of(ds, ns, l, s, M.Val.qmin(a, v), k, more(ds, ns, l, s, k, Bk.Term.Min{V.Val.back(ns, l, a), V.Val.back(ns, l, v)}, V.Val.back(ns, l, M.Val.qmin(a, v)), r, meet_pick(ds, ns, l, M.Val.is_quan(a, Bk.Quan.Q2{}), M.Val.is_quan(v, Bk.Quan.Q2{}), M.Val.is_quan(a, Bk.Quan.Q0{}), M.Val.is_quan(v, Bk.Quan.Q0{}), M.Val.is_quan(a, Bk.Quan.Q1{}) && M.Val.is_quan(v, Bk.Quan.Q1{}), a, v, {==}, {==}, {==}, {==}, {==})))

# The walk of a case tree
# -----------------------

# a pair match on a pair reduces to its body on the two fields
def split_pars(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +r: Bk.Quan, +h: T.Tm, +env: List<&2, M.Val>, +a: M.Val, +b: M.Val) -> Th.Pars<ds, Bk.Term.App{q, Bk.Term.Prj{V.Tm.close(ns, l, h, env, 0n)}, Bk.Term.Tup{r, V.Val.back(ns, l, a), V.Val.back(ns, l, b)}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), V.Tm.close(ns, l, h, env, 0n), V.Val.back(ns, l, a)}, V.Val.back(ns, l, b)}>:
  P.one(ds, Bk.Term.App{q, Bk.Term.Prj{V.Tm.close(ns, l, h, env, 0n)}, Bk.Term.Tup{r, V.Val.back(ns, l, a), V.Val.back(ns, l, b)}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), V.Tm.close(ns, l, h, env, 0n), V.Val.back(ns, l, a)}, V.Val.back(ns, l, b)}, Th.Par.split{q, r, V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, h, env, 0n), V.Val.back(ns, l, a), V.Val.back(ns, l, a), V.Val.back(ns, l, b), V.Val.back(ns, l, b), P.refl(ds, V.Tm.close(ns, l, h, env, 0n)), P.refl(ds, V.Val.back(ns, l, a)), P.refl(ds, V.Val.back(ns, l, b)), {==}, {==}})

# a λ-match on its own label reduces to its case
def hit_pars(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +j: T.Label, +h: T.Tm, +m: T.Tm, +env: List<&2, M.Val>) -> Th.Pars<ds, Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, j)}}, V.Tm.close(ns, l, h, env, 0n)>:
  P.one(ds, Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, j)}}, V.Tm.close(ns, l, h, env, 0n), Th.Par.hit{q, Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n), P.refl(ds, V.Tm.close(ns, l, h, env, 0n)), {==}})

# a λ-match on another label reduces to its other case on the label
def miss_pars(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +q: Bk.Quan, +j: T.Label, +h: T.Tm, +m: T.Tm, +env: List<&2, M.Val>, +i: T.Label, ap: V.Names.Apart(ns), e: {T.Label.is_eq(i, j) == False{} : Bool}) -> Th.Pars<ds, Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, i)}}, Bk.Term.App{q, V.Tm.close(ns, l, m, env, 0n), Bk.Term.Lab{Mn.Label.back(ns, i)}}>:
  P.one(ds, Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, i)}}, Bk.Term.App{q, V.Tm.close(ns, l, m, env, 0n), Bk.Term.Lab{Mn.Label.back(ns, i)}}, Th.Par.miss{q, Mn.Label.back(ns, i), Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n), V.Tm.close(ns, l, m, env, 0n), P.refl(ds, V.Tm.close(ns, l, m, env, 0n)), ap(i, j, e), {==}, {==}})

# the frames of the arguments that are left at a leaf: the first argument is taken first
def Frames.on(args: List<&2, M.Arg>, k: List<&2, M.Frame>) -> List<&2, M.Frame>:
  match args:
    case Nil{}:
      k
    case Con{M.Arg{q, x}, rest}:
      Con{M.Frame.app{q, x}, Frames.on(rest, k)}

# a mode after a frame for each argument comes from what the mode in those frames comes from
def on_from(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, args: List<&2, M.Arg>, -mode: M.Mode, -k: List<&2, M.Frame>, st: V.State.From(ds, ns, l, s, mode, Frames.on(args, k))) -> V.State.From(ds, ns, l, s, M.Mode.on(args, mode), k):
  match args:
    case Nil{}:
      st
    case Con{M.Arg{q, x}, rest}:
      on_from(ds, ns, l, s, rest, M.Mode.push{M.Frame.app{q, x}, mode}, k, st)

# a term on arguments, in the frames k, is the term in the frames of the arguments and then k
def spine_reach(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, args: List<&2, M.Arg>, -k: List<&2, M.Frame>, -h: Bk.Term, r: V.Reach(ds, ns, l, s, k, Ev.Term.spine(V.Args.back(ns, l, args), h))) -> V.Reach(ds, ns, l, s, Frames.on(args, k), h):
  match args:
    case Nil{}:
      r
    case Con{M.Arg{q, x}, rest}:
      spine_reach(ds, ns, l, s, rest, k, Bk.Term.App{q, h, V.Val.back(ns, l, x)}, r)

# a leaf of the tree: the leaf, with the values of env, takes the arguments that are left
def walk_leaf(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +d: Nat, +sp: List<&2, M.Arg>, +leaf: T.Tm, +env: List<&2, M.Val>, +args: List<&2, M.Arg>, +k: List<&2, M.Frame>, st: V.State.From(ds, ns, l, s, M.Mode.walk{d, sp, leaf, env, args}, k)) -> V.State.From(ds, ns, l, s, M.Mode.on(args, M.Mode.eval{leaf, env}), k):
  match st:
    case ((run, ec), r):
      on_from(ds, ns, l, s, args, M.Mode.eval{leaf, env}, k, spine_reach(ds, ns, l, s, args, k, V.Tm.close(ns, l, leaf, env, 0n), more(ds, ns, l, s, k, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}), Ev.Term.spine(V.Args.back(ns, l, args), V.Tm.close(ns, l, leaf, env, 0n)), r, run)))

# a walk that stops: the call stays as it was
def walk_stay(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, -d: Nat, -sp: List<&2, M.Arg>, -tree: T.Tm, -env: List<&2, M.Val>, -args: List<&2, M.Arg>, -k: List<&2, M.Frame>, st: V.State.From(ds, ns, l, s, M.Mode.walk{d, sp, tree, env, args}, k)) -> V.Reach(ds, ns, l, s, k, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp})):
  match st:
    case (w, r):
      r

# a node of the tree needs its argument reduced: the walk goes on when the value comes back
def walk_wait(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, -d: Nat, -sp: List<&2, M.Arg>, -tree: T.Tm, -env: List<&2, M.Val>, -q: Bk.Quan, t: T.Tm, e: List<&2, M.Val>, -args: List<&2, M.Arg>, -k: List<&2, M.Frame>, st: V.State.From(ds, ns, l, s, M.Mode.walk{d, sp, tree, env, Con{M.Arg{q, M.Val.Lazy{t, e}}, args}}, k)) -> V.State.From(ds, ns, l, s, M.Mode.eval{t, e}, Con{M.Frame.walk{d, sp, tree, env, q, args}, k}):
  match st:
    case (w, r):
      (V.Tm.close(ns, l, t, e, 0n), (Th.Pars.refl{{==}}, (w, r)))

# the value of an argument of a walk comes back: the walk has it as its next argument
def walk_arg(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +d: Nat, +sp: List<&2, M.Arg>, +tree: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +args: List<&2, M.Arg>, +v: M.Val, -k: List<&2, M.Frame>, r: V.Reach(ds, ns, l, s, Con{M.Frame.walk{d, sp, tree, env, q, args}, k}, V.Val.back(ns, l, v))) -> V.State.From(ds, ns, l, s, M.Mode.walk{d, sp, tree, env, Con{M.Arg{q, v}, args}}, k):
  match r:
    case (+o, (po, ((run, ec), rk))):
      ((P.trans(ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}), Ev.Term.spine(V.Args.back(ns, l, args), Bk.Term.App{q, V.Tm.close(ns, l, tree, env, 0n), o}), Ev.Term.spine(V.Args.back(ns, l, args), Bk.Term.App{q, V.Tm.close(ns, l, tree, env, 0n), V.Val.back(ns, l, v)}), run, spine_pars(ds, V.Args.back(ns, l, args), Bk.Term.App{q, V.Tm.close(ns, l, tree, env, 0n), o}, Bk.Term.App{q, V.Tm.close(ns, l, tree, env, 0n), V.Val.back(ns, l, v)}, Ps.app_x(ds, q, V.Tm.close(ns, l, tree, env, 0n), o, V.Val.back(ns, l, v), po, o, {==}))), ec), rk)

# a λ of the tree takes the next argument
def walk_lam(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +d: Nat, +sp: List<&2, M.Arg>, +p: Bk.Quan, +f: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +x: M.Val, +args: List<&2, M.Arg>, -k: List<&2, M.Frame>, st: V.State.From(ds, ns, l, s, M.Mode.walk{d, sp, T.Tm.Lam{p, f}, env, Con{M.Arg{q, x}, args}}, k)) -> V.State.From(ds, ns, l, s, M.Mode.walk{d, sp, f, Con{x, env}, args}, k):
  match st:
    case ((run, ec), rk):
      ((P.trans(ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}), Ev.Term.spine(V.Args.back(ns, l, args), Bk.Term.App{q, Bk.Term.Lam{p, V.Tm.close(ns, l, f, env, 1n)}, V.Val.back(ns, l, x)}), Ev.Term.spine(V.Args.back(ns, l, args), V.Tm.close(ns, l, f, Con{x, env}, 0n)), run, spine_pars(ds, V.Args.back(ns, l, args), Bk.Term.App{q, Bk.Term.Lam{p, V.Tm.close(ns, l, f, env, 1n)}, V.Val.back(ns, l, x)}, V.Tm.close(ns, l, f, Con{x, env}, 0n), beta_pars(ds, ns, l, q, p, f, env, x))), ec), rk)

# a pair match of the tree takes the two fields of a pair
def walk_split(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +d: Nat, +sp: List<&2, M.Arg>, +h: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +r: Bk.Quan, +a: M.Val, +b: M.Val, +args: List<&2, M.Arg>, -k: List<&2, M.Frame>, st: V.State.From(ds, ns, l, s, M.Mode.walk{d, sp, T.Tm.Prj{h}, env, Con{M.Arg{q, M.Val.Tup{r, a, b}}, args}}, k)) -> V.State.From(ds, ns, l, s, M.Mode.walk{d, sp, h, env, Con{M.Arg{Ev.Quan.fld(r, q), a}, Con{M.Arg{q, b}, args}}}, k):
  match st:
    case ((run, ec), rk):
      ((P.trans(ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}), Ev.Term.spine(V.Args.back(ns, l, args), Bk.Term.App{q, Bk.Term.Prj{V.Tm.close(ns, l, h, env, 0n)}, Bk.Term.Tup{r, V.Val.back(ns, l, a), V.Val.back(ns, l, b)}}), Ev.Term.spine(V.Args.back(ns, l, args), Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), V.Tm.close(ns, l, h, env, 0n), V.Val.back(ns, l, a)}, V.Val.back(ns, l, b)}), run, spine_pars(ds, V.Args.back(ns, l, args), Bk.Term.App{q, Bk.Term.Prj{V.Tm.close(ns, l, h, env, 0n)}, Bk.Term.Tup{r, V.Val.back(ns, l, a), V.Val.back(ns, l, b)}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), V.Tm.close(ns, l, h, env, 0n), V.Val.back(ns, l, a)}, V.Val.back(ns, l, b)}, split_pars(ds, ns, l, q, r, h, env, a, b))), ec), rk)

# a λ-match of the tree on a label: its own case, or its other case on the label
def walk_mat(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +d: Nat, +sp: List<&2, M.Arg>, same: Bool, +j: T.Label, +h: T.Tm, +m: T.Tm, +env: List<&2, M.Val>, +q: Bk.Quan, +i: T.Label, +args: List<&2, M.Arg>, -k: List<&2, M.Frame>, ap: V.Names.Apart(ns), e: {T.Label.is_eq(i, j) == same : Bool}, st: V.State.From(ds, ns, l, s, M.Mode.walk{d, sp, T.Tm.Mat{j, h, m}, env, Con{M.Arg{q, M.Val.Lab{i}}, args}}, k)) -> V.State.From(ds, ns, l, s, M.Mode.walk_mat(same, d, sp, q, i, h, m, env, args), k):
  match same:
    case True{}:
      match st:
        case ((run, ec), rk):
          ((P.trans(ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}), Ev.Term.spine(V.Args.back(ns, l, args), Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, i)}}), Ev.Term.spine(V.Args.back(ns, l, args), V.Tm.close(ns, l, h, env, 0n)), run, spine_pars(ds, V.Args.back(ns, l, args), Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, i)}}, V.Tm.close(ns, l, h, env, 0n), (%Equal.sym(T.Label, i, j, Sp.label_same(i, j, e)) : Th.Pars<ds, Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, _)}}, V.Tm.close(ns, l, h, env, 0n)>; hit_pars(ds, ns, l, q, j, h, m, env)))), K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, h), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, m), V.Env.len(env)), ec)), rk)
    case False{}:
      match st:
        case ((run, ec), rk):
          ((P.trans(ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}), Ev.Term.spine(V.Args.back(ns, l, args), Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, i)}}), Ev.Term.spine(V.Args.back(ns, l, args), Bk.Term.App{q, V.Tm.close(ns, l, m, env, 0n), Bk.Term.Lab{Mn.Label.back(ns, i)}}), run, spine_pars(ds, V.Args.back(ns, l, args), Bk.Term.App{q, Bk.Term.Mat{Mn.Label.back(ns, j), V.Tm.close(ns, l, h, env, 0n), V.Tm.close(ns, l, m, env, 0n)}, Bk.Term.Lab{Mn.Label.back(ns, i)}}, Bk.Term.App{q, V.Tm.close(ns, l, m, env, 0n), Bk.Term.Lab{Mn.Label.back(ns, i)}}, miss_pars(ds, ns, l, q, j, h, m, env, i, ap, e))), K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, h), V.Env.len(env)), Th.Term.is_closed(Mn.Tm.back(ns, m), V.Env.len(env)), ec)), rk)

# a variable of the tree as the argument of a node: the walk has its value as its next
# argument. On no node it is a leaf
def walk_var(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, -s: Bk.Term, +d: Nat, +sp: List<&2, M.Arg>, node: Bool, +q: Bk.Quan, +f: T.Tm, +v: Nat, +env: List<&2, M.Val>, +args: List<&2, M.Arg>, +k: List<&2, M.Frame>, st: V.State.From(ds, ns, l, s, M.Mode.walk{d, sp, T.Tm.App{q, f, T.Tm.Var{v}}, env, args}, k)) -> V.State.From(ds, ns, l, s, M.Mode.walk_app(node, d, sp, q, f, v, env, args), k):
  match node:
    case True{}:
      match st:
        case ((run, +ec), rk):
          (((%at_back(ns, l, env, v, K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, f), V.Env.len(env)), Nat.is_lt(v, V.Env.len(env)), ec)) : Th.Pars<ds, V.Val.back(ns, l, M.Val.Rigid{M.Head.Def{d}, sp}), Ev.Term.spine(V.Args.back(ns, l, args), Bk.Term.App{q, V.Tm.close(ns, l, f, env, 0n), _})>; run), K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, f), V.Env.len(env)), Nat.is_lt(v, V.Env.len(env)), ec)), rk)
    case False{}:
      walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{q, f, T.Tm.Var{v}}, env, args, k, st)

# The run
# -------

# a run from a state that the term s reduces to gives, when the fuel did not end, a value
# that s reduces to. It takes each hypothesis once for each unit of fuel: a function is used
# once
def run_pars(n: Nat, -ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +tb: M.Table<T.Tm>, ag: V.Many(n, V.Table.Agrees(ds, ns, tb)), ap: V.Many(n, V.Names.Apart(ns)), -s: Bk.Term, mode: M.Mode, k: List<&2, M.Frame>, -log: List<&2, Nat>, inv: V.State.From(ds, ns, l, s, mode, k)) -> V.Ran.From(ds, ns, l, s, M.Machine.run(n, tb, mode, k, log)):
  match n ag ap mode k:
    case 0n _ _ _ _:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.push{frame, then} k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, then, Con{frame, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Var{+ti}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Env.at(env, ti)}, k, log, at_reach(ds, ns, l, s, env, ti, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Ref{+td}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.of_def(M.Table.get(T.Tm, tb, td), td, Nil{}), k, M.Log.put(log, M.Log.body(td)), step_def(ds, ns, l, s, M.Table.get(T.Tm, tb, td), td, Nil{}, k, ag1(td), inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Out{+tj}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Out{tj}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Ann{+tx, +tA}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{tx, env}, k, log, step_unann(ds, ns, l, s, tx, tA, env, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Let{+tq, +tv, +tf}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(tq), tv, env, M.Frame.let{tf, env}, M.Mode.eval{tf, Con{M.Val.Lazy{tv, env}, env}}), k, log, step_let(ds, ns, l, s, Ev.Quan.live(tq), tq, tv, tf, env, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Typ{+tq}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Typ{M.Val.Lazy{tq, env}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Min{+ta, +tb2}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ta, env}, Con{M.Frame.min_a{tb2, env}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.All{+tq, +tA, +tB}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.All{tq, M.Val.Lazy{tA, env}, tB, env}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Lam{+tq, +tf}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Lam{tq, tf, env}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.App{+tq, +tf, +tx}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{tf, env}, Con{M.Frame.arg{tq, tx, env}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Sig{+tq, +tA, +tB}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Sig{tq, M.Val.Lazy{tA, env}, tB, env}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Tup{+tq, +ta, +tb2}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(tq), ta, env, M.Frame.tup_a{tq, tb2, env}, M.Mode.push{M.Frame.tup_b{tq, M.Val.Lazy{ta, env}}, M.Mode.eval{tb2, env}}), k, log, step_tup(ds, ns, l, s, Ev.Quan.live(tq), tq, ta, tb2, env, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Prj{+th}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Prj{th, env}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Enu{+tks}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Enu{tks}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Lab{+tj}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Lab{tj}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Mat{+tj, +th, +tm}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Mat{tj, th, tm, env}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Efq{}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Efq{}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Eql{+ta, +tb2, +tA}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Eql{M.Val.Lazy{ta, env}, M.Val.Lazy{tb2, env}, M.Val.Lazy{tA, env}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Rfl{}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rfl{}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.eval{T.Tm.Rwt{+te, +tP, +tf}, +env} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{te, env}, Con{M.Frame.rwt{tP, tf, env}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Stop{}} Nil{}:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lazy{at, aenv}} Nil{}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{at, aenv}, Nil{}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.arg{+fq, +fx, +fenv}, k}:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{at, aenv}, Con{M.Frame.arg{fq, fx, fenv}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.app{+fq, +fx}, k}:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.app{+fq, +fx}, k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{at, aenv}, Con{M.Frame.app{fq, fx}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.fun{+fq, +ff}, k}:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.fun{+fq, +ff}, k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{at, aenv}, Con{M.Frame.fun{fq, ff}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.let{+ff, +fenv}, k}:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.let{+ff, +fenv}, k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{at, aenv}, Con{M.Frame.let{ff, fenv}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.rwt{+fP, +ff, +fenv}, k}:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{at, aenv}, Con{M.Frame.rwt{fP, ff, fenv}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.min_a{+fb, +fenv}, k}:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.min_a{+fb, +fenv}, k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{at, aenv}, Con{M.Frame.min_a{fb, fenv}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.min_b{+fa}, k}:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.min_b{+fa}, k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{at, aenv}, Con{M.Frame.min_b{fa}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, k}:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{at, aenv}, Con{M.Frame.tup_a{fq, fb, fenv}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.tup_b{+fq, +fa}, k}:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.tup_b{+fq, +fa}, k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{at, aenv}, Con{M.Frame.tup_b{fq, fa}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Stop{}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, k}:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lazy{at, aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{at, aenv}, Con{M.Frame.walk{fd, fsp, ftree, fenv, fq, fargs}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Rigid{ah, asp}}, M.Mode.call{M.Val.Rigid{ah, asp}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Rigid{ah, asp}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Rigid{ah, asp}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Rigid{ah, asp}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Rigid{ah, asp}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Rigid{ah, asp}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Rigid{ah, asp}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Rigid{ah, asp}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Rigid{ah, asp})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Rigid{ah, asp}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Rigid{ah, asp}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Rigid{ah, asp}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rigid{+ah, +asp}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Rigid{ah, asp}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Rigid{ah, asp}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Lam{aq, af, aenv}}, M.Mode.call{M.Val.Lam{aq, af, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Lam{aq, af, aenv}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Lam{aq, af, aenv}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Lam{aq, af, aenv}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Lam{aq, af, aenv}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Lam{aq, af, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Lam{aq, af, aenv}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Lam{aq, af, aenv}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Lam{aq, af, aenv})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Lam{aq, af, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Lam{aq, af, aenv}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Lam{aq, af, aenv}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lam{+aq, +af, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Lam{aq, af, aenv}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Lam{aq, af, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Prj{ah, aenv}}, M.Mode.call{M.Val.Prj{ah, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Prj{ah, aenv}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Prj{ah, aenv}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Prj{ah, aenv}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Prj{ah, aenv}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Prj{ah, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Prj{ah, aenv}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Prj{ah, aenv}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Prj{ah, aenv})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Prj{ah, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Prj{ah, aenv}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Prj{ah, aenv}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Prj{+ah, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Prj{ah, aenv}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Prj{ah, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Mat{aj, ah, am, aenv}}, M.Mode.call{M.Val.Mat{aj, ah, am, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Mat{aj, ah, am, aenv}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Mat{aj, ah, am, aenv}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Mat{aj, ah, am, aenv}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Mat{aj, ah, am, aenv}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Mat{aj, ah, am, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Mat{aj, ah, am, aenv}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Mat{aj, ah, am, aenv}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Mat{aj, ah, am, aenv})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Mat{aj, ah, am, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Mat{aj, ah, am, aenv}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Mat{aj, ah, am, aenv}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Mat{+aj, +ah, +am, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Mat{aj, ah, am, aenv}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Mat{aj, ah, am, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Efq{}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Efq{}}, M.Mode.call{M.Val.Efq{}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Efq{}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Efq{}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Efq{}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Efq{}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Efq{}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Efq{}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Efq{}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Efq{})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Efq{}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Efq{}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Efq{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Efq{}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Efq{}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Efq{}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Typ{+aq}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Typ{aq}}, M.Mode.call{M.Val.Typ{aq}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Typ{aq}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Typ{aq}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Typ{aq}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Typ{aq}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Typ{aq}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Typ{aq}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Typ{aq}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Typ{aq})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Typ{aq}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Typ{aq}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Typ{aq}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Typ{+aq}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Typ{aq}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Typ{aq}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Min{+aa, +ab}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Min{aa, ab}}, M.Mode.call{M.Val.Min{aa, ab}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Min{aa, ab}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Min{aa, ab}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Min{aa, ab}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Min{aa, ab}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Min{aa, ab}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Min{aa, ab}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Min{aa, ab}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Min{aa, ab})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Min{aa, ab}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Min{aa, ab}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Min{aa, ab}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Min{+aa, +ab}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Min{aa, ab}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Min{aa, ab}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.All{aq, aA, aB, aenv}}, M.Mode.call{M.Val.All{aq, aA, aB, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.All{aq, aA, aB, aenv}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.All{aq, aA, aB, aenv}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.All{aq, aA, aB, aenv}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.All{aq, aA, aB, aenv}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.All{aq, aA, aB, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.All{aq, aA, aB, aenv}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.All{aq, aA, aB, aenv}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.All{aq, aA, aB, aenv})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.All{aq, aA, aB, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.All{aq, aA, aB, aenv}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.All{aq, aA, aB, aenv}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.All{+aq, +aA, +aB, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.All{aq, aA, aB, aenv}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.All{aq, aA, aB, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Sig{aq, aA, aB, aenv}}, M.Mode.call{M.Val.Sig{aq, aA, aB, aenv}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Sig{aq, aA, aB, aenv}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Sig{aq, aA, aB, aenv}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Sig{aq, aA, aB, aenv}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Sig{aq, aA, aB, aenv}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Sig{aq, aA, aB, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Sig{aq, aA, aB, aenv}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Sig{aq, aA, aB, aenv}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Sig{aq, aA, aB, aenv})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Sig{aq, aA, aB, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Sig{aq, aA, aB, aenv}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Sig{aq, aA, aB, aenv}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Sig{+aq, +aA, +aB, +aenv}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Sig{aq, aA, aB, aenv}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Sig{aq, aA, aB, aenv}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Tup{aq, aa, ab}}, M.Mode.call{M.Val.Tup{aq, aa, ab}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Tup{aq, aa, ab}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Tup{aq, aa, ab}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Tup{aq, aa, ab}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Tup{aq, aa, ab}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Tup{aq, aa, ab}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Tup{aq, aa, ab}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Tup{aq, aa, ab}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Tup{aq, aa, ab})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Tup{aq, aa, ab}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Tup{aq, aa, ab}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Tup{aq, aa, ab}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Tup{+aq, +aa, +ab}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Tup{aq, aa, ab}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Tup{aq, aa, ab}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Enu{+aks}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Enu{aks}}, M.Mode.call{M.Val.Enu{aks}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Enu{aks}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Enu{aks}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Enu{aks}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Enu{aks}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Enu{aks}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Enu{aks}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Enu{aks}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Enu{aks})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Enu{aks}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Enu{aks}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Enu{aks}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Enu{+aks}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Enu{aks}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Enu{aks}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lab{+aj}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Lab{aj}}, M.Mode.call{M.Val.Lab{aj}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Lab{aj}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Lab{aj}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Lab{aj}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Lab{aj}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Lab{aj}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Lab{aj}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Lab{aj}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Lab{aj})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Lab{aj}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Lab{aj}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Lab{aj}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Lab{+aj}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Lab{aj}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Lab{aj}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Eql{aa, ab, aA}}, M.Mode.call{M.Val.Eql{aa, ab, aA}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Eql{aa, ab, aA}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Eql{aa, ab, aA}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Eql{aa, ab, aA}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Eql{aa, ab, aA}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Eql{aa, ab, aA}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{M.Val.Eql{aa, ab, aA}, fP, ff, fenv}, Nil{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Eql{aa, ab, aA}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Eql{aa, ab, aA})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Eql{aa, ab, aA}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Eql{aa, ab, aA}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Eql{aa, ab, aA}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Eql{+aa, +ab, +aA}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Eql{aa, ab, aA}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Eql{aa, ab, aA}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rfl{}} Nil{}:
      inv

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.arg{+fq, +fx, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.bind(Ev.Quan.live(fq), fx, fenv, M.Frame.fun{fq, M.Val.Rfl{}}, M.Mode.call{M.Val.Rfl{}, fq, M.Val.Lazy{fx, fenv}}), k, log, step_arg(ds, ns, l, s, Ev.Quan.live(fq), fq, M.Val.Rfl{}, fx, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.app{+fq, +fx}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{M.Val.Rfl{}, fq, fx}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.fun{+fq, +ff}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.call{ff, fq, M.Val.Rfl{}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.let{+ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, Con{M.Val.Rfl{}, fenv}}, k, log, step_unlet(ds, ns, l, s, ff, fenv, M.Val.Rfl{}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.rwt{+fP, +ff, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ff, fenv}, k, log, step_cast(ds, ns, l, s, fP, ff, fenv, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.min_a{+fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.min_b{M.Val.Rfl{}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.min_b{+fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.qmin(fa, M.Val.Rfl{})}, k, log, step_meet(ds, ns, l, s, fa, M.Val.Rfl{}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.tup_a{+fq, +fb, +fenv}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{fb, fenv}, Con{M.Frame.tup_b{fq, M.Val.Rfl{}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.tup_b{+fq, +fa}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Tup{fq, fa, M.Val.Rfl{}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.ret{M.Val.Rfl{}} Con{M.Frame.walk{+fd, +fsp, +ftree, +fenv, +fq, +fargs}, +k}:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{fd, fsp, ftree, fenv, Con{M.Arg{fq, M.Val.Rfl{}}, fargs}}, k, log, walk_arg(ds, ns, l, s, fd, fsp, ftree, fenv, fq, fargs, M.Val.Rfl{}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Rigid{M.Head.Var{+hi}, +sp}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Var{hi}, Con{M.Arg{q, x}, sp}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Rigid{M.Head.Def{+hd}, +sp}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.of_def(M.Table.get(T.Tm, tb, hd), hd, Con{M.Arg{q, x}, sp}), k, M.Log.put(log, M.Log.body(hd)), step_def(ds, ns, l, s, M.Table.get(T.Tm, tb, hd), hd, Con{M.Arg{q, x}, sp}, k, ag1(hd), inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Rigid{M.Head.Out{+hj}, +sp}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Out{hj}, Con{M.Arg{q, x}, sp}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Rigid{M.Head.Cut{+hf}, +sp}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{hf}, Con{M.Arg{q, x}, sp}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Rigid{M.Head.Rwt{+he, +hP, +hf, +henv}, +sp}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Rwt{he, hP, hf, henv}, Con{M.Arg{q, x}, sp}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Lam{+aq, +af, +aenv}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{af, Con{x, aenv}}, k, log, step_beta(ds, ns, l, s, aq, af, aenv, q, x, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Rigid{+bh, +bsp}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Rigid{bh, bsp}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Lam{+bq, +bf, +benv}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Lam{bq, bf, benv}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Prj{+bh, +benv}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Prj{bh, benv}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Mat{+bj, +bh, +bm, +benv}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Mat{bj, bh, bm, benv}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Efq{}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Efq{}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Typ{+bq}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Typ{bq}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Min{+ba, +bb}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Min{ba, bb}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.All{+bq, +bA, +bB, +benv}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.All{bq, bA, bB, benv}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Sig{+bq, +bA, +bB, +benv}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Sig{bq, bA, bB, benv}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Tup{+bq, +ba, +bb}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{ah, aenv}, Con{M.Frame.app{Ev.Quan.fld(bq, q), ba}, Con{M.Frame.app{q, bb}, k}}, log, step_split(ds, ns, l, s, ah, aenv, q, bq, ba, bb, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Enu{+bks}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Enu{bks}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Lab{+bj}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Lab{bj}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Eql{+ba, +bb, +bA}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Eql{ba, bb, bA}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Rfl{}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Rfl{}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Lazy{+bt, +benv}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{bt, benv}, Con{M.Frame.fun{q, M.Val.Prj{ah, aenv}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Prj{+ah, +aenv}, +q, M.Val.Stop{}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Prj{ah, aenv}}, Con{M.Arg{q, M.Val.Stop{}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Rigid{+bh, +bsp}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Rigid{bh, bsp}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Lam{+bq, +bf, +benv}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Lam{bq, bf, benv}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Prj{+bh, +benv}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Prj{bh, benv}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Mat{+bj, +bh, +bm, +benv}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Mat{bj, bh, bm, benv}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Efq{}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Efq{}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Typ{+bq}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Typ{bq}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Min{+ba, +bb}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Min{ba, bb}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.All{+bq, +bA, +bB, +benv}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.All{bq, bA, bB, benv}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Sig{+bq, +bA, +bB, +benv}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Sig{bq, bA, bB, benv}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Tup{+bq, +ba, +bb}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Tup{bq, ba, bb}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Enu{+bks}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Enu{bks}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Lab{+bj}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.mat(T.Label.is_eq(bj, aj), q, bj, ah, am, aenv), k, log, step_mat(ds, ns, l, s, T.Label.is_eq(bj, aj), aj, ah, am, aenv, q, bj, k, ap1, {==}, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Eql{+ba, +bb, +bA}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Eql{ba, bb, bA}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Rfl{}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Rfl{}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Lazy{+bt, +benv}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{bt, benv}, Con{M.Frame.fun{q, M.Val.Mat{aj, ah, am, aenv}}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Mat{+aj, +ah, +am, +aenv}, +q, M.Val.Stop{}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Mat{aj, ah, am, aenv}}, Con{M.Arg{q, M.Val.Stop{}}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Efq{}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Efq{}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Typ{+aq}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Typ{aq}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Min{+aa, +ab}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Min{aa, ab}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.All{+aq, +aA, +aB, +aenv}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.All{aq, aA, aB, aenv}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Sig{+aq, +aA, +aB, +aenv}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Sig{aq, aA, aB, aenv}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Tup{+aq, +aa, +ab}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Tup{aq, aa, ab}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Enu{+aks}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Enu{aks}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Lab{+aj}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Lab{aj}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Eql{+aa, +ab, +aA}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Eql{aa, ab, aA}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Rfl{}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Cut{M.Val.Rfl{}}, Con{M.Arg{q, x}, Nil{}}}}, k, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Lazy{+at, +aenv}, +q, +x} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{at, aenv}, Con{M.Frame.app{q, x}, k}, log, inv)

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.call{M.Val.Stop{}, q, x} k:
      Unit{}

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Var{+ti}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Var{ti}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Var{ti}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Ref{+td}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Ref{td}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Ref{td}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Out{+tj}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Out{tj}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Out{tj}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Ann{+tx, +tA}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Ann{tx, tA}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Ann{tx, tA}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Let{+tq, +tv, +tf}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Let{tq, tv, tf}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Let{tq, tv, tf}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Typ{+tq}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Typ{tq}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Typ{tq}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Min{+ta, +tb2}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Min{ta, tb2}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Min{ta, tb2}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.All{+tq, +tA, +tB}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.All{tq, tA, tB}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.All{tq, tA, tB}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Lam{+tq, +tf}, +env, Nil{}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Lam{tq, tf}, env, Nil{}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Lam{+tq, +tf}, +env, Con{M.Arg{+q, +x}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{d, sp, tf, Con{x, env}, rest}, k, log, walk_lam(ds, ns, l, s, d, sp, tq, tf, env, q, x, rest, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Var{+xi}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk_app(L.Term.takes(L.Term.head(tf)), d, sp, tq, tf, xi, env, args), k, log, walk_var(ds, ns, l, s, d, sp, L.Term.takes(L.Term.head(tf)), tq, tf, xi, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Ref{+xd}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Ref{xd}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Ref{xd}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Out{+xj}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Out{xj}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Out{xj}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Ann{+xx, +xA}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Ann{xx, xA}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Ann{xx, xA}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Let{+xq, +xv, +xf}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Let{xq, xv, xf}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Let{xq, xv, xf}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Typ{+xq}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Typ{xq}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Typ{xq}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Min{+xa, +xb2}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Min{xa, xb2}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Min{xa, xb2}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.All{+xq, +xA, +xB}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.All{xq, xA, xB}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.All{xq, xA, xB}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Lam{+xq, +xf}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Lam{xq, xf}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Lam{xq, xf}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.App{+xq, +xf, +xx}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.App{xq, xf, xx}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.App{xq, xf, xx}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Sig{+xq, +xA, +xB}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Sig{xq, xA, xB}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Sig{xq, xA, xB}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Tup{+xq, +xa, +xb2}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Tup{xq, xa, xb2}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Tup{xq, xa, xb2}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Prj{+xh}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Prj{xh}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Prj{xh}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Enu{+xks}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Enu{xks}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Enu{xks}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Lab{+xj}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Lab{xj}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Lab{xj}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Mat{+xj, +xh, +xm}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Mat{xj, xh, xm}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Mat{xj, xh, xm}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Efq{}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Efq{}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Efq{}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Eql{+xa, +xb2, +xA}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Eql{xa, xb2, xA}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Eql{xa, xb2, xA}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Rfl{}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Rfl{}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Rfl{}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.App{+tq, +tf, T.Tm.Rwt{+xe, +xP, +xf}}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.App{tq, tf, T.Tm.Rwt{xe, xP, xf}}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.App{tq, tf, T.Tm.Rwt{xe, xP, xf}}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Sig{+tq, +tA, +tB}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Sig{tq, tA, tB}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Sig{tq, tA, tB}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Tup{+tq, +ta, +tb2}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Tup{tq, ta, tb2}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Tup{tq, ta, tb2}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Nil{}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Nil{}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Rigid{+bh, +bsp}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Rigid{bh, bsp}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Lam{+bq, +bf, +benv}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Lam{bq, bf, benv}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Prj{+bh, +benv}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Prj{bh, benv}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Mat{+bj, +bh, +bm, +benv}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Mat{bj, bh, bm, benv}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Efq{}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Efq{}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Typ{+bq}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Typ{bq}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Min{+ba, +bb}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Min{ba, bb}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.All{+bq, +bA, +bB, +benv}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.All{bq, bA, bB, benv}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Sig{+bq, +bA, +bB, +benv}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Sig{bq, bA, bB, benv}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Tup{+bq, +ba, +bb}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk{d, sp, th, env, Con{M.Arg{Ev.Quan.fld(bq, q), ba}, Con{M.Arg{q, bb}, rest}}}, k, log, walk_split(ds, ns, l, s, d, sp, th, env, q, bq, ba, bb, rest, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Enu{+bks}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Enu{bks}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Lab{+bj}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Lab{bj}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Eql{+ba, +bb, +bA}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Eql{ba, bb, bA}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Rfl{}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Rfl{}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Lazy{+bt, +benv}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{bt, benv}, Con{M.Frame.walk{d, sp, T.Tm.Prj{th}, env, q, rest}, k}, log, walk_wait(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, q, bt, benv, rest, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Prj{+th}, +env, Con{M.Arg{+q, M.Val.Stop{}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Prj{th}, env, Con{M.Arg{q, M.Val.Stop{}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Enu{+tks}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Enu{tks}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Enu{tks}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Lab{+tj}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Lab{tj}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Lab{tj}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Nil{}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Nil{}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Rigid{+bh, +bsp}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Rigid{bh, bsp}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Lam{+bq, +bf, +benv}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Lam{bq, bf, benv}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Prj{+bh, +benv}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Prj{bh, benv}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Mat{+bj, +bh, +bm, +benv}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Mat{bj, bh, bm, benv}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Efq{}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Efq{}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Typ{+bq}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Typ{bq}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Min{+ba, +bb}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Min{ba, bb}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.All{+bq, +bA, +bB, +benv}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.All{bq, bA, bB, benv}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Sig{+bq, +bA, +bB, +benv}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Sig{bq, bA, bB, benv}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Tup{+bq, +ba, +bb}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Tup{bq, ba, bb}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Enu{+bks}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Enu{bks}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Lab{+bj}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.walk_mat(T.Label.is_eq(bj, tj), d, sp, q, bj, th, tm, env, rest), k, log, walk_mat(ds, ns, l, s, d, sp, T.Label.is_eq(bj, tj), tj, th, tm, env, q, bj, rest, k, ap1, {==}, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Eql{+ba, +bb, +bA}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Eql{ba, bb, bA}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Rfl{}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Rfl{}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Lazy{+bt, +benv}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.eval{bt, benv}, Con{M.Frame.walk{d, sp, T.Tm.Mat{tj, th, tm}, env, q, rest}, k}, log, walk_wait(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, q, bt, benv, rest, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Mat{+tj, +th, +tm}, +env, Con{M.Arg{+q, M.Val.Stop{}}, +rest}} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Mat{tj, th, tm}, env, Con{M.Arg{q, M.Val.Stop{}}, rest}, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Efq{}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.ret{M.Val.Rigid{M.Head.Def{d}, sp}}, k, log, walk_stay(ds, ns, l, s, d, sp, T.Tm.Efq{}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Eql{+ta, +tb2, +tA}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Eql{ta, tb2, tA}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Eql{ta, tb2, tA}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Rfl{}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Rfl{}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Rfl{}, env, args, k, inv))

    case 1n+p Tuple{ag1, ags} Tuple{ap1, aps} M.Mode.walk{+d, +sp, T.Tm.Rwt{+te, +tP, +tf}, +env, +args} +k:
      run_pars(p, ds, ns, l, tb, ags, aps, s, M.Mode.on(args, M.Mode.eval{T.Tm.Rwt{te, tP, tf}, env}), k, log, walk_leaf(ds, ns, l, s, d, sp, T.Tm.Rwt{te, tP, tf}, env, args, k, inv))

# the weak head of a value, when the fuel did not end, is a value that the term of the value
# reduces to
def force_pars(n: Nat, -ds: List<&2, Bk.Def>, +ns: Sh.Names, +l: Nat, +tb: M.Table<T.Tm>, ag: V.Many(n, V.Table.Agrees(ds, ns, tb)), ap: V.Many(n, V.Names.Apart(ns)), +v: M.Val, -log: List<&2, Nat>) -> V.Ran.From(ds, ns, l, V.Val.back(ns, l, v), M.Val.force(n, tb, v, log)):
  run_pars(n, ds, ns, l, tb, ag, ap, V.Val.back(ns, l, v), M.Mode.ret{v}, Nil{}, log, val_of(ds, ns, l, V.Val.back(ns, l, v), v, Nil{}, Th.Pars.refl{{==}}))

# Open
# ----
#
# log_grows: not started.
