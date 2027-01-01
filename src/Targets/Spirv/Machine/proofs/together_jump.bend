import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/exp.bend as X
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Shader/proofs/jump.bend as J
import ./together.bend as T
import ./together_order.bend as Or
import ./together_exp.bend as Xt

# What a jump touches
# ===================
#
# As ../../Shader/proofs/jump.bend, and no step touches a word that is not in ts.

def goes.le(+ts: T.Touches(), a: Nat, b: Nat, +c: Ln.Code, +me: Mm.Self, +t: Mm.Buffers, +l: Ln.Lane, +bs: Mm.Buffers, le: L.Le(a, b), h: Or.Goes(a, c, me, ts, t, l, bs)) -> Or.Goes(b, c, me, ts, t, l, bs):
  match a b h:
    case 0n _ z:
      Empty.absurd(Or.Goes(b, c, me, ts, t, l, bs), z)
    case 1n+p 0n _:
      Tp.clash(Empty, Equal.sym(Bool, False{}, True{}, le))
    case 1n++p 1n++q Tuple{f, x}:
      (f, J.after.le(Ln.Lane.step(l, c, bs), m => ds => Or.Goes(p, c, me, ts, t, m, ds), m => ds => Or.Goes(q, c, me, ts, t, m, ds), t, x, m => ds => y => goes.le(ts, p, q, c, me, t, m, ds, le, y)))

# from the start of the tail t on, wherever it is, r steps are enough
def Then(+ts: T.Touches(), +f: F.Fix, +t: Tt.Tail, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat) -> Type:
  @+vt: F.Vals() -> @+b: U32 -> Xt.Next(ts, X.Here{f, b, Tt.Tail.end(t), vs, vt, m}, Tt.Tail.code(t), Nil{}, Nil{}, r)

# from a jump to the block to on
def Jump(+ts: T.Touches(), +f: F.Fix, +to: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat) -> Type:
  @+vt: F.Vals() -> @+b: U32 -> @+e: Sx.Term -> @+vals: F.Vals() -> @+bs: Mm.Buffers -> @+left: Nat -> @+env: X.Env(X.Here{f, b, e, vs, vt, m}, Nil{}, Nil{}, vals, bs) ->
    @+le: L.Le(r, left) -> L.After(Ln.Stepped.on(Ln.Lane.goto(X.At(X.Here{f, b, e, vs, vt, m}, vals, Nil{}, left), F.Fix.c(f), to), bs),
      x => ds => Or.Goes(r, F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), x, ds), F.Fix.t(f))

def jump.le(+ts: T.Touches(), +f: F.Fix, +to: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +a: Nat, +b: Nat, +h: L.Le(a, b), next: Jump(ts, f, to, vs, m, a)) -> Jump(ts, f, to, vs, m, b):
  vt => q => e => vals => bs => left => env => le =>
    J.after.le(Ln.Stepped.on(Ln.Lane.goto(X.At(X.Here{f, q, e, vs, vt, m}, vals, Nil{}, left), F.Fix.c(f), to), bs),
      x => ds => Or.Goes(a, F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), x, ds), x => ds => Or.Goes(b, F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), x, ds), F.Fix.t(f), next(vt)(q)(e)(vals)(bs)(left)(env)(K.le.trans(a, b, left, h, le)),
      x => ds => g => goes.le(ts, a, b, F.Fix.c(f), F.Fix.me(f), F.Fix.t(f), x, ds, h, g))

# The ends of a block
# -------------------

def jump(+ts: T.Touches(), +f: F.Fix, +l: U32, t: Tt.Tail, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +h: J.Block.at(f, l, t), next: Then(ts, f, t, vs, m, r)) -> Jump(ts, f, l, vs, m, r):
  match t:
    case Tt.Tail{+code, +g, +end}:
      vt => b => e => vals => bs => left => env => le =>
        %Equal.sym(Maybe<&2, Sx.Block>, Ln.Code.block(F.Fix.c(f), l), Some{Sx.Block{l, Nil{}, code, g, end}}, h) :
          L.After(Ln.Stepped.on(Maybe.bind(&2, Sx.Block, Ln.Lane, _, +k => Maybe.map(&2, Tr.Tree<Sx.Val>, Ln.Lane,
            ws => Ln.Lane.enter(X.At(X.Here{f, b, e, vs, vt, m}, vals, Nil{}, left), ws, k),
            Ln.Phis.go(Ln.Block.phis(k), vals, X.At(X.Here{f, b, e, vs, vt, m}, vals, Nil{}, left), F.Fix.c(f), b))), bs),
            x => ds => Or.Goes(r, F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), x, ds), F.Fix.t(f))
        next(vt)(l)(vals)(bs)(left)(env)(le)

def branch.go(+ts: T.Touches(), left: Nat, +f: F.Fix, +to: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +vt: F.Vals(), +b: U32, +vals: F.Vals(), +bs: Mm.Buffers,
  +env: X.Env(X.Here{f, b, Sx.Term.branch{to}, vs, vt, m}, Nil{}, Nil{}, vals, bs), +le: L.Le(1n+r, left), next: Jump(ts, f, to, vs, m, r)) ->
  Xt.Go(ts, X.Here{f, b, Sx.Term.branch{to}, vs, vt, m}, 1n+r, vals, Nil{}, left, bs):
  match left:
    case 0n:
      Tp.clash(Xt.Go(ts, X.Here{f, b, Sx.Term.branch{to}, vs, vt, m}, 1n+r, vals, Nil{}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++p:
      ({==}, next(vt)(b)(Sx.Term.branch{to})(vals)(bs)(p)(env)(le))

def goto(+ts: T.Touches(), +f: F.Fix, +to: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, next: Jump(ts, f, to, vs, m, r)) -> Then(ts, f, Tt.Tail.goto(to), vs, m, 1n+r):
  vt => b => vals => bs => left => env => le => branch.go(ts, left, f, to, vs, m, r, vt, b, vals, bs, env, le, next)

# a jump by the bool x
def cond.go(+ts: T.Touches(), left: Nat, +f: F.Fix, +x: U32, +yes: U32, +no: U32, +q: Bool, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +vt: F.Vals(), +b: U32, +vals: F.Vals(), +bs: Mm.Buffers,
  +env: X.Env(X.Here{f, b, Sx.Term.cond{x, yes, no}, vs, vt, m}, [x], [Sx.Val.bool{q}], vals, bs), +le: L.Le(1n+r, left), next: Jump(ts, f, Bool.pick(U32, q, yes, no), vs, m, r)) ->
  Xt.Go(ts, X.Here{f, b, Sx.Term.cond{x, yes, no}, vs, vt, m}, 1n+r, vals, Nil{}, left, bs):
  match left:
    case 0n:
      Tp.clash(Xt.Go(ts, X.Here{f, b, Sx.Term.cond{x, yes, no}, vs, vt, m}, 1n+r, vals, Nil{}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++p:
      +w = X.At(X.Here{f, b, Sx.Term.cond{x, yes, no}, vs, vt, m}, vals, Nil{}, p)
      ({==}, (%Equal.sym(Maybe<&2, Sx.Val>, F.Val(f, vals, x), Some{Sx.Val.bool{q}}, X.top(f, x, Nil{}, Sx.Val.bool{q}, Nil{}, vals,
        X.env.regs(X.Here{f, b, Sx.Term.cond{x, yes, no}, vs, vt, m}, [x], [Sx.Val.bool{q}], vals, bs, env))) :
        L.After(Maybe.bind(&2, Bool, Ln.Stepped, Maybe.bind(&2, Sx.Val, Bool, _, v => Ln.Val.bool(v)),
          y => Ln.Stepped.on(Ln.Lane.goto(w, F.Fix.c(f), Bool.pick(U32, y, yes, no)), bs)), l => ds => Or.Goes(r, F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), l, ds), F.Fix.t(f));
      next(vt)(b)(Sx.Term.cond{x, yes, no})(vals)(bs)(p)(J.env.drop(X.Here{f, b, Sx.Term.cond{x, yes, no}, vs, vt, m}, Nil{}, Nil{}, vals, bs, x, Sx.Val.bool{q}, env))(le)))

# a jump by the word x
def switch.go(+ts: T.Touches(), left: Nat, +f: F.Fix, +x: U32, +d: U32, +cs: List<&2, Sx.Case>, +k: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +vt: F.Vals(), +b: U32, +vals: F.Vals(), +bs: Mm.Buffers,
  +env: X.Env(X.Here{f, b, Sx.Term.switch{x, d, cs}, vs, vt, m}, [x], [Sp.Lit(k)], vals, bs), +le: L.Le(1n+r, left),
  next: Jump(ts, f, Ln.Case.find(cs, Sd.Word.pad(Nu.n32(), Nu.n32(), Me.Word.of(k)), d), vs, m, r)) ->
  Xt.Go(ts, X.Here{f, b, Sx.Term.switch{x, d, cs}, vs, vt, m}, 1n+r, vals, Nil{}, left, bs):
  match left:
    case 0n:
      Tp.clash(Xt.Go(ts, X.Here{f, b, Sx.Term.switch{x, d, cs}, vs, vt, m}, 1n+r, vals, Nil{}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++p:
      +w = X.At(X.Here{f, b, Sx.Term.switch{x, d, cs}, vs, vt, m}, vals, Nil{}, p)
      ({==}, (%Equal.sym(Maybe<&2, Sx.Val>, F.Val(f, vals, x), Some{Sp.Lit(k)}, X.top(f, x, Nil{}, Sp.Lit(k), Nil{}, vals,
        X.env.regs(X.Here{f, b, Sx.Term.switch{x, d, cs}, vs, vt, m}, [x], [Sp.Lit(k)], vals, bs, env))) :
        L.After(Maybe.bind(&2, U32, Ln.Stepped, Maybe.bind(&2, Sx.Val, U32, _, v => Ln.Val.choose(v, cs, d)),
          y => Ln.Stepped.on(Ln.Lane.goto(w, F.Fix.c(f), y), bs)), l => ds => Or.Goes(r, F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), l, ds), F.Fix.t(f));
      next(vt)(b)(Sx.Term.switch{x, d, cs})(vals)(bs)(p)(J.env.drop(X.Here{f, b, Sx.Term.switch{x, d, cs}, vs, vt, m}, Nil{}, Nil{}, vals, bs, x, Sp.Lit(k), env))(le)))
