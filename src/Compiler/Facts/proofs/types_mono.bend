# Facts: more known of the arguments and variables never gives more
# ==================================================================
#
# Where the arguments xs are within ys and the variables e within d, what is known of a term on xs in e is within what
# is known of it on ys in d (Arg.of of ../impl.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/leaf.bend as Lf
import ../../../Book/impl.bend as Bk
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
  match t xs ys:
    case Bk.Term.Var{+i} Nil{} Nil{}:
      O.env.get(e, d, i, he)
    case Bk.Term.Lab{+k} Nil{} Nil{}:
      Np.name.refl(k)
    case Bk.Term.Tup{_, +a, +b} Nil{} Nil{}:
      %Equal.sym(Bool, O.Arg.le(F.Arg.of(a, Nil{}, e, tab), F.Arg.of(a, Nil{}, d, tab)), True{}, mono(a, Nil{}, Nil{}, e, d, tab, {==}, he)) : {Bool.and(_, O.Arg.le(F.Arg.of(b, Nil{}, e, tab), F.Arg.of(b, Nil{}, d, tab))) == True{} : Bool}
      mono(b, Nil{}, Nil{}, e, d, tab, {==}, he)
    case Bk.Term.App{_, +f, +x} +xs0 +ys0:
      mono(f, Con{F.Arg.of(x, Nil{}, e, tab), xs0}, Con{F.Arg.of(x, Nil{}, d, tab), ys0}, e, d, tab,
        O.args.con(F.Arg.of(x, Nil{}, e, tab), F.Arg.of(x, Nil{}, d, tab), xs0, ys0, mono(x, Nil{}, Nil{}, e, d, tab, {==}, he), hx), he)
    case Bk.Term.Lam{_, +f} Con{+a, +r} Con{+b, +q}:
      mono(f, r, q, Con{a, e}, Con{b, d}, tab, K.and.r(O.Arg.le(a, b), O.Args.le(r, q), hx), O.env.con(a, b, e, d, K.and.l(O.Arg.le(a, b), O.Args.le(r, q), hx), he))
    case Bk.Term.Mat{+k, +h, +m} Con{+a, +r} Con{+b, +q}:
      cong.mat(a, b, k, h, m, h, m, r, q, e, d, tab, hx, +r1 => +q1 => hr => mono(h, r1, q1, e, d, tab, hr, he), +r1 => +q1 => hr => mono(m, r1, q1, e, d, tab, hr, he))
    case Bk.Term.Prj{+h} Con{+a, +r} Con{+b, +q}:
      cong.prj(a, b, h, h, r, q, e, d, tab, hx, +r1 => +q1 => hr => mono(h, r1, q1, e, d, tab, hr, he))
    case Bk.Term.Ref{+k} +xs0 +ys0:
      look.mono(Nm.Trie.get(F.Fam, k, tab), xs0, ys0, hx)
    case Bk.Term.Sig{_, +A, +B} Nil{} Nil{}:
      O.hle.or(F.Arg.hold(F.Arg.of(A, Nil{}, e, tab)), F.Arg.hold(F.Arg.of(B, Nil{}, Con{F.Arg.top(), e}, tab)), F.Arg.hold(F.Arg.of(A, Nil{}, d, tab)), F.Arg.hold(F.Arg.of(B, Nil{}, Con{F.Arg.top(), d}, tab)),
        O.le.hold(F.Arg.of(A, Nil{}, e, tab), F.Arg.of(A, Nil{}, d, tab), mono(A, Nil{}, Nil{}, e, d, tab, {==}, he)),
        O.le.hold(F.Arg.of(B, Nil{}, Con{F.Arg.top(), e}, tab), F.Arg.of(B, Nil{}, Con{F.Arg.top(), d}, tab), mono(B, Nil{}, Nil{}, Con{F.Arg.top(), e}, Con{F.Arg.top(), d}, tab, {==}, O.env.con(F.Arg.top(), F.Arg.top(), e, d, {==}, he))))
    case Bk.Term.Enu{+ks} Nil{} Nil{}:
      O.hle.refl(F.Labels.hold(ks))
    case Bk.Term.Ann{_, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Let{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Typ{_} Nil{} Nil{}:
      {==}
    case Bk.Term.Min{_, _} Nil{} Nil{}:
      {==}
    case Bk.Term.All{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Rfl{} Nil{} Nil{}:
      {==}
    case Bk.Term.Rwt{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Lam{_, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Mat{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Prj{_} Nil{} Nil{}:
      {==}
    case Bk.Term.Efq{} Nil{} Nil{}:
      {==}
    case Bk.Term.Eql{_, _, _} Nil{} Nil{}:
      {==}
    case Bk.Term.Ann{_, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Let{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Typ{_} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Min{_, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.All{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Rfl{} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Rwt{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Efq{} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Eql{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Var{_} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Lab{_} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Tup{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Sig{_, _, _} Con{_, _} Con{_, _}:
      {==}
    case Bk.Term.Enu{_} Con{_, _} Con{_, _}:
      {==}
    case +t0 Nil{} Con{+b, +q}:
      K.ff({O.Arg.le(F.Arg.of(t0, Nil{}, e, tab), F.Arg.of(t0, Con{b, q}, d, tab)) == True{} : Bool}, hx)
    case +t0 Con{+a, +r} Nil{}:
      K.ff({O.Arg.le(F.Arg.of(t0, Con{a, r}, e, tab), F.Arg.of(t0, Nil{}, d, tab)) == True{} : Bool}, hx)
