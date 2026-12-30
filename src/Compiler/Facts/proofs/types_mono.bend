# Facts: more known of the arguments and variables never gives more
# ==================================================================
#
# Where the arguments xs are within ys and the variables e within d, what is known of a term on xs in e is within what
# is known of it on ys in d (Arg.of of ../impl.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/leaf.bend as Lf
import ../../../Book/impl.bend as Bk
import ../../../Book/proofs/view_term.bend as Vt
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as F
import ./types_order.bend as O

# Trees
# -----

def tree.mono(ts: List<&2, Bool>, +t: Lf.Leaf<Bool>, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, +hx: {O.Args.le(xs, ys) == True{} : Bool}) -> {O.Hold.le(F.Tree.look(ts, t, xs), F.Tree.look(ts, t, ys)) == True{} : Bool}:
  match ts t xs ys:
    case Nil{} Lf.Leaf.one{+h} Nil{} Nil{}:
      O.hle.refl(h)
    case Nil{} Lf.Leaf.one{_} Con{_, _} Con{_, _}:
      {==}
    case Nil{} Lf.Leaf.two{_, _} _ _:
      {==}
    case Con{True{}, +rest} Lf.Leaf.two{+no, +yes} Con{+a, +r} Con{+b, +q}:
      O.hle.or(F.Tree.look(rest, no, r), Bool.and(F.Arg.hold(a), F.Tree.look(rest, yes, r)), F.Tree.look(rest, no, q), Bool.and(F.Arg.hold(b), F.Tree.look(rest, yes, q)),
        tree.mono(rest, no, r, q, K.and.r(O.Arg.le(a, b), O.Args.le(r, q), hx)),
        O.hle.and(F.Arg.hold(a), F.Tree.look(rest, yes, r), F.Arg.hold(b), F.Tree.look(rest, yes, q), O.le.hold(a, b, K.and.l(O.Arg.le(a, b), O.Args.le(r, q), hx)),
          tree.mono(rest, yes, r, q, K.and.r(O.Arg.le(a, b), O.Args.le(r, q), hx))))
    case Con{True{}, _} Lf.Leaf.one{_} Con{_, _} Con{_, _}:
      {==}
    case Con{False{}, +rest} +t0 Con{+a, +r} Con{+b, +q}:
      tree.mono(rest, t0, r, q, K.and.r(O.Arg.le(a, b), O.Args.le(r, q), hx))
    case Con{_, _} _ Nil{} Nil{}:
      {==}
    case +ts0 +t0 Nil{} Con{+b, +q}:
      K.ff({O.Hold.le(F.Tree.look(ts0, t0, Nil{}), F.Tree.look(ts0, t0, Con{b, q})) == True{} : Bool}, hx)
    case +ts0 +t0 Con{+a, +r} Nil{}:
      K.ff({O.Hold.le(F.Tree.look(ts0, t0, Con{a, r}), F.Tree.look(ts0, t0, Nil{})) == True{} : Bool}, hx)

def look.mono(m: Maybe<&2, F.Fam>, +xs: List<&2, F.Arg>, +ys: List<&2, F.Arg>, hx: {O.Args.le(xs, ys) == True{} : Bool}) -> {O.Hold.le(F.Fam.look(m, xs), F.Fam.look(m, ys)) == True{} : Bool}:
  match m:
    case Some{F.Fam{+ts, +t}}:
      tree.mono(ts, t, xs, ys, hx)
    case None{}:
      {==}

# Matches
# -------

def pick.le(c: Bool, -a: F.Arg, -b: F.Arg, -x: F.Arg, -y: F.Arg, h: {O.Arg.le(a, b) == True{} : Bool}, g: {O.Arg.le(x, y) == True{} : Bool}) -> {O.Arg.le(Bool.pick(F.Arg, c, a, x), Bool.pick(F.Arg, c, b, y)) == True{} : Bool}:
  match c:
    case True{}:
      h
    case False{}:
      g

# a label against what may be any of the two arms
def pick.any(c: Bool, +a: F.Arg, +x: F.Arg, +p: Bool, +q: Bool, h: {O.Hold.le(F.Arg.hold(a), p) == True{} : Bool}, g: {O.Hold.le(F.Arg.hold(x), q) == True{} : Bool}) -> {O.Arg.le(Bool.pick(F.Arg, c, a, x), F.Arg.any{Bool.or(p, q)}) == True{} : Bool}:
  match c:
    case True{}:
      O.le.any(a, Bool.or(p, q), O.hle.trans(F.Arg.hold(a), p, Bool.or(p, q), h, O.hle.or_l(p, q)))
    case False{}:
      O.le.any(x, Bool.or(p, q), O.hle.trans(F.Arg.hold(x), q, Bool.or(p, q), g, O.hle.or_r(p, q)))

# Terms
# -----

def cong.mat(+a: F.Arg, +b: F.Arg, +k: List<&2, Word(8n)>, +h1: Bk.Term, +m1: Bk.Term, +h2: Bk.Term, +m2: Bk.Term, +r: List<&2, F.Arg>, +q: List<&2, F.Arg>, +e: List<&2, F.Arg>, +d: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>, +hx: {O.Args.le(Con{a, r}, Con{b, q}) == True{} : Bool}, rh: @+r1: List<&2, F.Arg> -> @+q1: List<&2, F.Arg> -> {O.Args.le(r1, q1) == True{} : Bool} -> {O.Arg.le(F.Arg.of(h1, r1, e, tab), F.Arg.of(h2, q1, d, tab)) == True{} : Bool}, rm: @+r1: List<&2, F.Arg> -> @+q1: List<&2, F.Arg> -> {O.Args.le(r1, q1) == True{} : Bool} -> {O.Arg.le(F.Arg.of(m1, r1, e, tab), F.Arg.of(m2, q1, d, tab)) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(Bk.Term.Mat{k, h1, m1}, Con{a, r}, e, tab), F.Arg.of(Bk.Term.Mat{k, h2, m2}, Con{b, q}, d, tab)) == True{} : Bool}:
  match a b:
    case F.Arg.lab{+j} F.Arg.lab{+j2}:
      %Np.name.eq(j, j2, K.and.l(O.Arg.le(F.Arg.lab{j}, F.Arg.lab{j2}), O.Args.le(r, q), hx)) : {O.Arg.le(Bool.pick(F.Arg, Sd.Name.is_eq(j, k), F.Arg.of(h1, r, e, tab), F.Arg.of(m1, Con{F.Arg.lab{j}, r}, e, tab)), Bool.pick(F.Arg, Sd.Name.is_eq(_, k), F.Arg.of(h2, q, d, tab), F.Arg.of(m2, Con{F.Arg.lab{_}, q}, d, tab))) == True{} : Bool}
      pick.le(Sd.Name.is_eq(j, k), F.Arg.of(h1, r, e, tab), F.Arg.of(h2, q, d, tab), F.Arg.of(m1, Con{F.Arg.lab{j}, r}, e, tab), F.Arg.of(m2, Con{F.Arg.lab{j}, q}, d, tab), rh(r, q, K.and.r(O.Arg.le(F.Arg.lab{j}, F.Arg.lab{j2}), O.Args.le(r, q), hx)), rm(Con{F.Arg.lab{j}, r}, Con{F.Arg.lab{j}, q}, O.args.con(F.Arg.lab{j}, F.Arg.lab{j}, r, q, Np.name.refl(j), K.and.r(O.Arg.le(F.Arg.lab{j}, F.Arg.lab{j2}), O.Args.le(r, q), hx))))
    case F.Arg.lab{+j} F.Arg.any{+hb}:
      pick.any(Sd.Name.is_eq(j, k), F.Arg.of(h1, r, e, tab), F.Arg.of(m1, Con{F.Arg.lab{j}, r}, e, tab), F.Arg.hold(F.Arg.of(h2, q, d, tab)), F.Arg.hold(F.Arg.of(m2, Con{F.Arg.any{hb}, q}, d, tab)), O.le.hold(F.Arg.of(h1, r, e, tab), F.Arg.of(h2, q, d, tab), rh(r, q, K.and.r(O.Arg.le(F.Arg.lab{j}, F.Arg.any{hb}), O.Args.le(r, q), hx))), O.le.hold(F.Arg.of(m1, Con{F.Arg.lab{j}, r}, e, tab), F.Arg.of(m2, Con{F.Arg.any{hb}, q}, d, tab), rm(Con{F.Arg.lab{j}, r}, Con{F.Arg.any{hb}, q}, hx)))
    case F.Arg.any{+ha} F.Arg.any{+hb}:
      O.hle.or(F.Arg.hold(F.Arg.of(h1, r, e, tab)), F.Arg.hold(F.Arg.of(m1, Con{F.Arg.any{ha}, r}, e, tab)), F.Arg.hold(F.Arg.of(h2, q, d, tab)), F.Arg.hold(F.Arg.of(m2, Con{F.Arg.any{hb}, q}, d, tab)), O.le.hold(F.Arg.of(h1, r, e, tab), F.Arg.of(h2, q, d, tab), rh(r, q, K.and.r(O.Arg.le(F.Arg.any{ha}, F.Arg.any{hb}), O.Args.le(r, q), hx))), O.le.hold(F.Arg.of(m1, Con{F.Arg.any{ha}, r}, e, tab), F.Arg.of(m2, Con{F.Arg.any{hb}, q}, d, tab), rm(Con{F.Arg.any{ha}, r}, Con{F.Arg.any{hb}, q}, hx)))
    case F.Arg.tup{+a1, +a2} F.Arg.any{+hb}:
      O.hle.or(F.Arg.hold(F.Arg.of(h1, r, e, tab)), F.Arg.hold(F.Arg.of(m1, Con{F.Arg.tup{a1, a2}, r}, e, tab)), F.Arg.hold(F.Arg.of(h2, q, d, tab)), F.Arg.hold(F.Arg.of(m2, Con{F.Arg.any{hb}, q}, d, tab)), O.le.hold(F.Arg.of(h1, r, e, tab), F.Arg.of(h2, q, d, tab), rh(r, q, K.and.r(O.Arg.le(F.Arg.tup{a1, a2}, F.Arg.any{hb}), O.Args.le(r, q), hx))), O.le.hold(F.Arg.of(m1, Con{F.Arg.tup{a1, a2}, r}, e, tab), F.Arg.of(m2, Con{F.Arg.any{hb}, q}, d, tab), rm(Con{F.Arg.tup{a1, a2}, r}, Con{F.Arg.any{hb}, q}, hx)))
    case F.Arg.tup{+a1, +a2} F.Arg.tup{+b1, +b2}:
      O.hle.or(F.Arg.hold(F.Arg.of(h1, r, e, tab)), F.Arg.hold(F.Arg.of(m1, Con{F.Arg.tup{a1, a2}, r}, e, tab)), F.Arg.hold(F.Arg.of(h2, q, d, tab)), F.Arg.hold(F.Arg.of(m2, Con{F.Arg.tup{b1, b2}, q}, d, tab)), O.le.hold(F.Arg.of(h1, r, e, tab), F.Arg.of(h2, q, d, tab), rh(r, q, K.and.r(O.Arg.le(F.Arg.tup{a1, a2}, F.Arg.tup{b1, b2}), O.Args.le(r, q), hx))), O.le.hold(F.Arg.of(m1, Con{F.Arg.tup{a1, a2}, r}, e, tab), F.Arg.of(m2, Con{F.Arg.tup{b1, b2}, q}, d, tab), rm(Con{F.Arg.tup{a1, a2}, r}, Con{F.Arg.tup{b1, b2}, q}, hx)))
    case F.Arg.lab{+j} F.Arg.tup{+b1, +b2}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Mat{k, h1, m1}, Con{F.Arg.lab{j}, r}, e, tab), F.Arg.of(Bk.Term.Mat{k, h2, m2}, Con{F.Arg.tup{b1, b2}, q}, d, tab)) == True{} : Bool}, hx)
    case F.Arg.any{+ha} F.Arg.lab{+j}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Mat{k, h1, m1}, Con{F.Arg.any{ha}, r}, e, tab), F.Arg.of(Bk.Term.Mat{k, h2, m2}, Con{F.Arg.lab{j}, q}, d, tab)) == True{} : Bool}, hx)
    case F.Arg.any{+ha} F.Arg.tup{+b1, +b2}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Mat{k, h1, m1}, Con{F.Arg.any{ha}, r}, e, tab), F.Arg.of(Bk.Term.Mat{k, h2, m2}, Con{F.Arg.tup{b1, b2}, q}, d, tab)) == True{} : Bool}, hx)
    case F.Arg.tup{+a1, +a2} F.Arg.lab{+j}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Mat{k, h1, m1}, Con{F.Arg.tup{a1, a2}, r}, e, tab), F.Arg.of(Bk.Term.Mat{k, h2, m2}, Con{F.Arg.lab{j}, q}, d, tab)) == True{} : Bool}, hx)

def cong.prj(+a: F.Arg, +b: F.Arg, +h1: Bk.Term, +h2: Bk.Term, +r: List<&2, F.Arg>, +q: List<&2, F.Arg>, +e: List<&2, F.Arg>, +d: List<&2, F.Arg>, +tab: Nm.Trie<F.Fam>, +hx: {O.Args.le(Con{a, r}, Con{b, q}) == True{} : Bool}, rh: @+r1: List<&2, F.Arg> -> @+q1: List<&2, F.Arg> -> {O.Args.le(r1, q1) == True{} : Bool} -> {O.Arg.le(F.Arg.of(h1, r1, e, tab), F.Arg.of(h2, q1, d, tab)) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(Bk.Term.Prj{h1}, Con{a, r}, e, tab), F.Arg.of(Bk.Term.Prj{h2}, Con{b, q}, d, tab)) == True{} : Bool}:
  match a b:
    case F.Arg.tup{+a1, +a2} F.Arg.tup{+b1, +b2}:
      rh(Con{a1, Con{a2, r}}, Con{b1, Con{b2, q}}, O.args.con(a1, b1, Con{a2, r}, Con{b2, q}, K.and.l(O.Arg.le(a1, b1), O.Arg.le(a2, b2), K.and.l(O.Arg.le(F.Arg.tup{a1, a2}, F.Arg.tup{b1, b2}), O.Args.le(r, q), hx)), O.args.con(a2, b2, r, q, K.and.r(O.Arg.le(a1, b1), O.Arg.le(a2, b2), K.and.l(O.Arg.le(F.Arg.tup{a1, a2}, F.Arg.tup{b1, b2}), O.Args.le(r, q), hx)), K.and.r(O.Arg.le(F.Arg.tup{a1, a2}, F.Arg.tup{b1, b2}), O.Args.le(r, q), hx))))
    case F.Arg.tup{+a1, +a2} F.Arg.any{+hb}:
      rh(Con{a1, Con{a2, r}}, Con{F.Arg.top(), Con{F.Arg.top(), q}}, O.args.con(a1, F.Arg.top(), Con{a2, r}, Con{F.Arg.top(), q}, O.le.top(a1), O.args.con(a2, F.Arg.top(), r, q, O.le.top(a2), K.and.r(O.Arg.le(F.Arg.tup{a1, a2}, F.Arg.any{hb}), O.Args.le(r, q), hx))))
    case F.Arg.any{+ha} F.Arg.any{+hb}:
      rh(Con{F.Arg.top(), Con{F.Arg.top(), r}}, Con{F.Arg.top(), Con{F.Arg.top(), q}}, O.args.con(F.Arg.top(), F.Arg.top(), Con{F.Arg.top(), r}, Con{F.Arg.top(), q}, {==}, O.args.con(F.Arg.top(), F.Arg.top(), r, q, {==}, K.and.r(O.Arg.le(F.Arg.any{ha}, F.Arg.any{hb}), O.Args.le(r, q), hx))))
    case F.Arg.lab{+j} F.Arg.any{+hb}:
      rh(Con{F.Arg.top(), Con{F.Arg.top(), r}}, Con{F.Arg.top(), Con{F.Arg.top(), q}}, O.args.con(F.Arg.top(), F.Arg.top(), Con{F.Arg.top(), r}, Con{F.Arg.top(), q}, {==}, O.args.con(F.Arg.top(), F.Arg.top(), r, q, {==}, K.and.r(O.Arg.le(F.Arg.lab{j}, F.Arg.any{hb}), O.Args.le(r, q), hx))))
    case F.Arg.lab{+j} F.Arg.lab{+j2}:
      rh(Con{F.Arg.top(), Con{F.Arg.top(), r}}, Con{F.Arg.top(), Con{F.Arg.top(), q}}, O.args.con(F.Arg.top(), F.Arg.top(), Con{F.Arg.top(), r}, Con{F.Arg.top(), q}, {==}, O.args.con(F.Arg.top(), F.Arg.top(), r, q, {==}, K.and.r(O.Arg.le(F.Arg.lab{j}, F.Arg.lab{j2}), O.Args.le(r, q), hx))))
    case F.Arg.tup{+a1, +a2} F.Arg.lab{+j}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Prj{h1}, Con{F.Arg.tup{a1, a2}, r}, e, tab), F.Arg.of(Bk.Term.Prj{h2}, Con{F.Arg.lab{j}, q}, d, tab)) == True{} : Bool}, hx)
    case F.Arg.any{+ha} F.Arg.lab{+j}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Prj{h1}, Con{F.Arg.any{ha}, r}, e, tab), F.Arg.of(Bk.Term.Prj{h2}, Con{F.Arg.lab{j}, q}, d, tab)) == True{} : Bool}, hx)
    case F.Arg.any{+ha} F.Arg.tup{+b1, +b2}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Prj{h1}, Con{F.Arg.any{ha}, r}, e, tab), F.Arg.of(Bk.Term.Prj{h2}, Con{F.Arg.tup{b1, b2}, q}, d, tab)) == True{} : Bool}, hx)
    case F.Arg.lab{+j} F.Arg.tup{+b1, +b2}:
      K.ff({O.Arg.le(F.Arg.of(Bk.Term.Prj{h1}, Con{F.Arg.lab{j}, r}, e, tab), F.Arg.of(Bk.Term.Prj{h2}, Con{F.Arg.tup{b1, b2}, q}, d, tab)) == True{} : Bool}, hx)

def Env() -> Data:
  List<&2, F.Arg>

def tr_step(~C: Data, ~fv: C -> Nat -> Nat -> Bk.Term, ~tr: C -> Nat -> Bk.Term -> Bk.Term, +c: C, +d: Nat) -> Bk.Term -> Bk.Term:
  \{Bk.Term.Var: i => fv(c, d, i);
  \{Bk.Term.Ref: k => Bk.Term.Ref{k};
  \{Bk.Term.Ann: x => T => Bk.Term.Ann{tr(c, d, x), tr(c, d, T)};
  \{Bk.Term.Let: q => v => fn => Bk.Term.Let{q, tr(c, d, v), tr(c, 1n+d, fn)};
  \{Bk.Term.Typ: q => Bk.Term.Typ{tr(c, d, q)};
  \{Bk.Term.Min: a => b => Bk.Term.Min{tr(c, d, a), tr(c, d, b)};
  \{Bk.Term.All: q => A => B => Bk.Term.All{q, tr(c, d, A), tr(c, 1n+d, B)};
  \{Bk.Term.Lam: q => fn => Bk.Term.Lam{q, tr(c, 1n+d, fn)};
  \{Bk.Term.App: q => fn => x => Bk.Term.App{q, tr(c, d, fn), tr(c, d, x)};
  \{Bk.Term.Sig: q => A => B => Bk.Term.Sig{q, tr(c, d, A), tr(c, 1n+d, B)};
  \{Bk.Term.Tup: q => a => b => Bk.Term.Tup{q, tr(c, d, a), tr(c, d, b)};
  \{Bk.Term.Prj: h => Bk.Term.Prj{tr(c, d, h)};
  \{Bk.Term.Enu: ks => Bk.Term.Enu{ks};
  \{Bk.Term.Lab: k => Bk.Term.Lab{k};
  \{Bk.Term.Mat: k => h => m => Bk.Term.Mat{k, tr(c, d, h), tr(c, d, m)};
  \{Bk.Term.Efq: Bk.Term.Efq{};
  \{Bk.Term.Eql: a => b => T => Bk.Term.Eql{tr(c, d, a), tr(c, d, b), tr(c, d, T)};
  \{Bk.Term.Rfl: Bk.Term.Rfl{};
  \{Bk.Term.Rwt: e => P0 => fn => Bk.Term.Rwt{tr(c, d, e), tr(c, 2n+d, P0), tr(c, d, fn)}; \{}}}}}}}}}}}}}}}}}}}}

def tr_wrap(-u: Bk.Term, -v: Bk.Term, -xs: Env(), -e1: Env(), -r: F.Arg, -tab: Nm.Trie<F.Fam>,
  e: {u == v : Bk.Term}, h: {O.Arg.le(F.Arg.of(v, xs, e1, tab), r) == True{} : Bool}) -> {O.Arg.le(F.Arg.of(u, xs, e1, tab), r) == True{} : Bool}:
  %Equal.sym(Bk.Term, u, v, e) : {O.Arg.le(F.Arg.of(_, xs, e1, tab), r) == True{} : Bool}
  h

def arg_of.ind(
  ~C: Data, ~E1: C -> Env() -> Env(), ~E2: C -> Env() -> Env() -> Nm.Trie<F.Fam> -> Env(),
  ~fv: C -> Nat -> Nat -> Bk.Term, ~tr: C -> Nat -> Bk.Term -> Bk.Term,
  ~etr: @+c: C -> @+d: Nat -> {Vt.term.def_f(Bk.Term, u => tr(c, d, u)) == tr_step(~C, ~fv, ~tr, c, d) : Bk.Term -> Bk.Term},
  ~hvar: @+c: C -> @+D1: Env() -> @+D2: Env() -> @+e1: Env() -> @+e2: Env() -> @+tab: Nm.Trie<F.Fam> -> @+i: Nat -> @+hd: {O.Args.le(D1, D2) == True{} : Bool} -> @+he: {O.Env.le(e1, e2) == True{} : Bool} -> {O.Arg.le(F.Arg.of(fv(c, K.len(F.Arg, D1), i), Nil{}, K.app(F.Arg, D1, E1(c, e1)), tab), F.Env.get(K.app(F.Arg, D2, E2(c, e1, e2, tab)), i)) == True{} : Bool},
  t: Bk.Term, +c: C, +C1: Env(), +C2: Env(), +e1: Env(), +e2: Env(), +xs: Env(), +ys: Env(), +tab: Nm.Trie<F.Fam>,
  +hc: {O.Args.le(C1, C2) == True{} : Bool}, +he: {O.Env.le(e1, e2) == True{} : Bool}, +hx: {O.Args.le(xs, ys) == True{} : Bool}) ->
  {O.Arg.le(F.Arg.of(tr(c, K.len(F.Arg, C1), t), xs, K.app(F.Arg, C1, E1(c, e1)), tab), F.Arg.of(t, ys, K.app(F.Arg, C2, E2(c, e1, e2, tab)), tab)) == True{} : Bool}:
  match t xs ys:
    case Bk.Term.Var{+i} Nil{} Nil{}:
      +d = K.len(F.Arg, C1)
      tr_wrap(tr(c, d, Bk.Term.Var{i}), fv(c, d, i), Nil{}, K.app(F.Arg, C1, E1(c, e1)), F.Env.get(K.app(F.Arg, C2, E2(c, e1, e2, tab)), i), tab, Equal.cong(Bk.Term -> Bk.Term, Bk.Term, g => g(Bk.Term.Var{i}), Vt.term.def_f(Bk.Term, u => tr(c, d, u)), tr_step(~C, ~fv, ~tr, c, d), etr(c, d)), hvar(c, C1, C2, e1, e2, tab, i, hc, he))
    case Bk.Term.Lab{+k} Nil{} Nil{}:
      +d = K.len(F.Arg, C1)
      tr_wrap(tr(c, d, Bk.Term.Lab{k}), Bk.Term.Lab{k}, Nil{}, K.app(F.Arg, C1, E1(c, e1)), F.Arg.lab{k}, tab, Equal.cong(Bk.Term -> Bk.Term, Bk.Term, g => g(Bk.Term.Lab{k}), Vt.term.def_f(Bk.Term, u => tr(c, d, u)), tr_step(~C, ~fv, ~tr, c, d), etr(c, d)), Np.name.refl(k))
    case Bk.Term.Tup{+q, +a, +b} Nil{} Nil{}:
      +d = K.len(F.Arg, C1)
      +A1 = K.app(F.Arg, C1, E1(c, e1))
      +A2 = K.app(F.Arg, C2, E2(c, e1, e2, tab))
      tr_wrap(tr(c, d, Bk.Term.Tup{q, a, b}), Bk.Term.Tup{q, tr(c, d, a), tr(c, d, b)}, Nil{}, A1, F.Arg.tup{F.Arg.of(a, Nil{}, A2, tab), F.Arg.of(b, Nil{}, A2, tab)}, tab, Equal.cong(Bk.Term -> Bk.Term, Bk.Term, g => g(Bk.Term.Tup{q, a, b}), Vt.term.def_f(Bk.Term, u => tr(c, d, u)), tr_step(~C, ~fv, ~tr, c, d), etr(c, d)),
        K.and.i(O.Arg.le(F.Arg.of(tr(c, d, a), Nil{}, A1, tab), F.Arg.of(a, Nil{}, A2, tab)), O.Arg.le(F.Arg.of(tr(c, d, b), Nil{}, A1, tab), F.Arg.of(b, Nil{}, A2, tab)),
          arg_of.ind(~C, ~E1, ~E2, ~fv, ~tr, ~etr, ~hvar, a, c, C1, C2, e1, e2, Nil{}, Nil{}, tab, hc, he, {==}),
          arg_of.ind(~C, ~E1, ~E2, ~fv, ~tr, ~etr, ~hvar, b, c, C1, C2, e1, e2, Nil{}, Nil{}, tab, hc, he, {==})))
    case Bk.Term.App{+q, +f, +y} +xs0 +ys0:
      +d = K.len(F.Arg, C1)
      +A1 = K.app(F.Arg, C1, E1(c, e1))
      +A2 = K.app(F.Arg, C2, E2(c, e1, e2, tab))
      tr_wrap(tr(c, d, Bk.Term.App{q, f, y}), Bk.Term.App{q, tr(c, d, f), tr(c, d, y)}, xs0, A1, F.Arg.of(f, Con{F.Arg.of(y, Nil{}, A2, tab), ys0}, A2, tab), tab, Equal.cong(Bk.Term -> Bk.Term, Bk.Term, g => g(Bk.Term.App{q, f, y}), Vt.term.def_f(Bk.Term, u => tr(c, d, u)), tr_step(~C, ~fv, ~tr, c, d), etr(c, d)),
        arg_of.ind(~C, ~E1, ~E2, ~fv, ~tr, ~etr, ~hvar, f, c, C1, C2, e1, e2, Con{F.Arg.of(tr(c, d, y), Nil{}, A1, tab), xs0}, Con{F.Arg.of(y, Nil{}, A2, tab), ys0}, tab, hc, he,
          O.args.con(F.Arg.of(tr(c, d, y), Nil{}, A1, tab), F.Arg.of(y, Nil{}, A2, tab), xs0, ys0, arg_of.ind(~C, ~E1, ~E2, ~fv, ~tr, ~etr, ~hvar, y, c, C1, C2, e1, e2, Nil{}, Nil{}, tab, hc, he, {==}), hx)))
    case Bk.Term.Lam{+q, +f} Con{+a, +r} Con{+b, +q0}:
      +d = K.len(F.Arg, C1)
      tr_wrap(tr(c, d, Bk.Term.Lam{q, f}), Bk.Term.Lam{q, tr(c, 1n+d, f)}, Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), F.Arg.of(f, q0, Con{b, K.app(F.Arg, C2, E2(c, e1, e2, tab))}, tab), tab, Equal.cong(Bk.Term -> Bk.Term, Bk.Term, g => g(Bk.Term.Lam{q, f}), Vt.term.def_f(Bk.Term, u => tr(c, d, u)), tr_step(~C, ~fv, ~tr, c, d), etr(c, d)),
        arg_of.ind(~C, ~E1, ~E2, ~fv, ~tr, ~etr, ~hvar, f, c, Con{a, C1}, Con{b, C2}, e1, e2, r, q0, tab, O.args.con(a, b, C1, C2, K.and.l(O.Arg.le(a, b), O.Args.le(r, q0), hx), hc), he, K.and.r(O.Arg.le(a, b), O.Args.le(r, q0), hx)))
    case Bk.Term.Mat{+k, +h, +m} Con{+a, +r} Con{+b, +q0}:
      +d = K.len(F.Arg, C1)
      +A1 = K.app(F.Arg, C1, E1(c, e1))
      +A2 = K.app(F.Arg, C2, E2(c, e1, e2, tab))
      tr_wrap(tr(c, d, Bk.Term.Mat{k, h, m}), Bk.Term.Mat{k, tr(c, d, h), tr(c, d, m)}, Con{a, r}, A1, F.Arg.of(Bk.Term.Mat{k, h, m}, Con{b, q0}, A2, tab), tab, Equal.cong(Bk.Term -> Bk.Term, Bk.Term, g => g(Bk.Term.Mat{k, h, m}), Vt.term.def_f(Bk.Term, u => tr(c, d, u)), tr_step(~C, ~fv, ~tr, c, d), etr(c, d)),
        cong.mat(a, b, k, tr(c, d, h), tr(c, d, m), h, m, r, q0, A1, A2, tab, hx,
          +r1 => +q1 => hr => arg_of.ind(~C, ~E1, ~E2, ~fv, ~tr, ~etr, ~hvar, h, c, C1, C2, e1, e2, r1, q1, tab, hc, he, hr),
          +r1 => +q1 => hr => arg_of.ind(~C, ~E1, ~E2, ~fv, ~tr, ~etr, ~hvar, m, c, C1, C2, e1, e2, r1, q1, tab, hc, he, hr)))
    case Bk.Term.Prj{+h} Con{+a, +r} Con{+b, +q0}:
      +d = K.len(F.Arg, C1)
      +A1 = K.app(F.Arg, C1, E1(c, e1))
      +A2 = K.app(F.Arg, C2, E2(c, e1, e2, tab))
      tr_wrap(tr(c, d, Bk.Term.Prj{h}), Bk.Term.Prj{tr(c, d, h)}, Con{a, r}, A1, F.Arg.of(Bk.Term.Prj{h}, Con{b, q0}, A2, tab), tab, Equal.cong(Bk.Term -> Bk.Term, Bk.Term, g => g(Bk.Term.Prj{h}), Vt.term.def_f(Bk.Term, u => tr(c, d, u)), tr_step(~C, ~fv, ~tr, c, d), etr(c, d)),
        cong.prj(a, b, tr(c, d, h), h, r, q0, A1, A2, tab, hx,
          +r1 => +q1 => hr => arg_of.ind(~C, ~E1, ~E2, ~fv, ~tr, ~etr, ~hvar, h, c, C1, C2, e1, e2, r1, q1, tab, hc, he, hr)))
    case Bk.Term.Ref{+k} +xs0 +ys0:
      +d = K.len(F.Arg, C1)
      tr_wrap(tr(c, d, Bk.Term.Ref{k}), Bk.Term.Ref{k}, xs0, K.app(F.Arg, C1, E1(c, e1)), F.Arg.any{F.Fam.look(Nm.Trie.get(F.Fam, k, tab), ys0)}, tab, Equal.cong(Bk.Term -> Bk.Term, Bk.Term, g => g(Bk.Term.Ref{k}), Vt.term.def_f(Bk.Term, u => tr(c, d, u)), tr_step(~C, ~fv, ~tr, c, d), etr(c, d)),
        look.mono(Nm.Trie.get(F.Fam, k, tab), xs0, ys0, hx))
    case Bk.Term.Sig{+q, +A, +B} Nil{} Nil{}:
      +d = K.len(F.Arg, C1)
      +A1 = K.app(F.Arg, C1, E1(c, e1))
      +A2 = K.app(F.Arg, C2, E2(c, e1, e2, tab))
      tr_wrap(tr(c, d, Bk.Term.Sig{q, A, B}), Bk.Term.Sig{q, tr(c, d, A), tr(c, 1n+d, B)}, Nil{}, A1, F.Arg.of(Bk.Term.Sig{q, A, B}, Nil{}, A2, tab), tab, Equal.cong(Bk.Term -> Bk.Term, Bk.Term, g => g(Bk.Term.Sig{q, A, B}), Vt.term.def_f(Bk.Term, u => tr(c, d, u)), tr_step(~C, ~fv, ~tr, c, d), etr(c, d)),
        O.hle.or(F.Arg.hold(F.Arg.of(tr(c, d, A), Nil{}, A1, tab)), F.Arg.hold(F.Arg.of(tr(c, 1n+d, B), Nil{}, Con{F.Arg.top(), A1}, tab)), F.Arg.hold(F.Arg.of(A, Nil{}, A2, tab)), F.Arg.hold(F.Arg.of(B, Nil{}, Con{F.Arg.top(), A2}, tab)),
          O.le.hold(F.Arg.of(tr(c, d, A), Nil{}, A1, tab), F.Arg.of(A, Nil{}, A2, tab), arg_of.ind(~C, ~E1, ~E2, ~fv, ~tr, ~etr, ~hvar, A, c, C1, C2, e1, e2, Nil{}, Nil{}, tab, hc, he, {==})),
          O.le.hold(F.Arg.of(tr(c, 1n+d, B), Nil{}, Con{F.Arg.top(), A1}, tab), F.Arg.of(B, Nil{}, Con{F.Arg.top(), A2}, tab),
            arg_of.ind(~C, ~E1, ~E2, ~fv, ~tr, ~etr, ~hvar, B, c, Con{F.Arg.top(), C1}, Con{F.Arg.top(), C2}, e1, e2, Nil{}, Nil{}, tab, O.args.con(F.Arg.top(), F.Arg.top(), C1, C2, {==}, hc), he, {==}))))
    case Bk.Term.Enu{+ks} Nil{} Nil{}:
      +d = K.len(F.Arg, C1)
      tr_wrap(tr(c, d, Bk.Term.Enu{ks}), Bk.Term.Enu{ks}, Nil{}, K.app(F.Arg, C1, E1(c, e1)), F.Arg.any{F.Labels.hold(ks)}, tab, Equal.cong(Bk.Term -> Bk.Term, Bk.Term, g => g(Bk.Term.Enu{ks}), Vt.term.def_f(Bk.Term, u => tr(c, d, u)), tr_step(~C, ~fv, ~tr, c, d), etr(c, d)), O.hle.refl(F.Labels.hold(ks)))
    case Bk.Term.Efq{} Con{+a, +r} Con{+b, +q}:
      +d = K.len(F.Arg, C1)
      tr_wrap(tr(c, d, Bk.Term.Efq{}), Bk.Term.Efq{}, Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), F.Arg.of(Bk.Term.Efq{}, Con{b, q}, K.app(F.Arg, C2, E2(c, e1, e2, tab)), tab), tab, Equal.cong(Bk.Term -> Bk.Term, Bk.Term, g => g(Bk.Term.Efq{}), Vt.term.def_f(Bk.Term, u => tr(c, d, u)), tr_step(~C, ~fv, ~tr, c, d), etr(c, d)), {==})
    case +t0 Nil{} Con{+b, +q}:
      K.ff({O.Arg.le(F.Arg.of(tr(c, K.len(F.Arg, C1), t0), Nil{}, K.app(F.Arg, C1, E1(c, e1)), tab), F.Arg.of(t0, Con{b, q}, K.app(F.Arg, C2, E2(c, e1, e2, tab)), tab)) == True{} : Bool}, hx)
    case +t0 Con{+a, +r} Nil{}:
      K.ff({O.Arg.le(F.Arg.of(tr(c, K.len(F.Arg, C1), t0), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab), F.Arg.of(t0, Nil{}, K.app(F.Arg, C2, E2(c, e1, e2, tab)), tab)) == True{} : Bool}, hx)
    case Bk.Term.Ann{+z0, +z1} Nil{} Nil{}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Ann{z0, z1}), Nil{}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Let{+z0, +z1, +z2} Nil{} Nil{}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Let{z0, z1, z2}), Nil{}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Typ{+z0} Nil{} Nil{}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Typ{z0}), Nil{}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Min{+z0, +z1} Nil{} Nil{}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Min{z0, z1}), Nil{}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.All{+z0, +z1, +z2} Nil{} Nil{}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.All{z0, z1, z2}), Nil{}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Rfl{} Nil{} Nil{}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Rfl{}), Nil{}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Rwt{+z0, +z1, +z2} Nil{} Nil{}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Rwt{z0, z1, z2}), Nil{}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Lam{+z0, +z1} Nil{} Nil{}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Lam{z0, z1}), Nil{}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Mat{+z0, +z1, +z2} Nil{} Nil{}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Mat{z0, z1, z2}), Nil{}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Prj{+z0} Nil{} Nil{}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Prj{z0}), Nil{}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Efq{} Nil{} Nil{}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Efq{}), Nil{}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Eql{+a, +b, +T} Nil{} Nil{}:
      +d = K.len(F.Arg, C1)
      tr_wrap(tr(c, d, Bk.Term.Eql{a, b, T}), Bk.Term.Eql{tr(c, d, a), tr(c, d, b), tr(c, d, T)}, Nil{}, K.app(F.Arg, C1, E1(c, e1)), F.Arg.any{False{}}, tab, Equal.cong(Bk.Term -> Bk.Term, Bk.Term, g => g(Bk.Term.Eql{a, b, T}), Vt.term.def_f(Bk.Term, u => tr(c, d, u)), tr_step(~C, ~fv, ~tr, c, d), etr(c, d)), {==})
    case Bk.Term.Ann{+z0, +z1} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Ann{z0, z1}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Let{+z0, +z1, +z2} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Let{z0, z1, z2}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Typ{+z0} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Typ{z0}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Min{+z0, +z1} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Min{z0, z1}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.All{+z0, +z1, +z2} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.All{z0, z1, z2}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Rfl{} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Rfl{}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Rwt{+z0, +z1, +z2} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Rwt{z0, z1, z2}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Eql{+z0, +z1, +z2} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Eql{z0, z1, z2}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Var{+z0} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Var{z0}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Lab{+z0} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Lab{z0}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Tup{+z0, +z1, +z2} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Tup{z0, z1, z2}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Sig{+z0, +z1, +z2} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Sig{z0, z1, z2}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))
    case Bk.Term.Enu{+z0} Con{+a, +r} Con{+b, +q}:
      O.le.top(F.Arg.of(tr(c, K.len(F.Arg, C1), Bk.Term.Enu{z0}), Con{a, r}, K.app(F.Arg, C1, E1(c, e1)), tab))

def env.app(C1: Env(), C2: Env(), +e1: Env(), +e2: Env(), +hc: {O.Args.le(C1, C2) == True{} : Bool}, +he: {O.Env.le(e1, e2) == True{} : Bool}) -> {O.Env.le(K.app(F.Arg, C1, e1), K.app(F.Arg, C2, e2)) == True{} : Bool}:
  match C1 C2:
    case Nil{} Nil{}:
      he
    case Con{+a, +r} Con{+b, +q}:
      O.env.con(a, b, K.app(F.Arg, r, e1), K.app(F.Arg, q, e2), K.and.l(O.Arg.le(a, b), O.Args.le(r, q), hc), env.app(r, q, e1, e2, K.and.r(O.Arg.le(a, b), O.Args.le(r, q), hc), he))
    case Nil{} Con{+b, +q}:
      K.ff({O.Env.le(K.app(F.Arg, Nil{}, e1), K.app(F.Arg, Con{b, q}, e2)) == True{} : Bool}, hc)
    case Con{+a, +r} Nil{}:
      K.ff({O.Env.le(K.app(F.Arg, Con{a, r}, e1), K.app(F.Arg, Nil{}, e2)) == True{} : Bool}, hc)

def mono(t: Bk.Term, +xs: Env(), +ys: Env(), +e: Env(), +d: Env(), +tab: Nm.Trie<F.Fam>, +hx: {O.Args.le(xs, ys) == True{} : Bool}, +he: {O.Env.le(e, d) == True{} : Bool}) ->
  {O.Arg.le(F.Arg.of(t, xs, e, tab), F.Arg.of(t, ys, d, tab)) == True{} : Bool}:
  arg_of.ind(~Unit, ~(_ => e1 => e1), ~(_ => _ => e2 => _ => e2), ~(_ => _ => i => Bk.Term.Var{i}), ~(_ => _ => u => u), ~(_ => _ => {==}),
    ~(_ => +D1 => +D2 => +e1 => +e2 => _ => +i => +hd => +he0 => O.env.get(K.app(F.Arg, D1, e1), K.app(F.Arg, D2, e2), i, env.app(D1, D2, e1, e2, hd, he0))),
    t, Unit{}, Nil{}, Nil{}, e, d, xs, ys, tab, {==}, he, hx)
