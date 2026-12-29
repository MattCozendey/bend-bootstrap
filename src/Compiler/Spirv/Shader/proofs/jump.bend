import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../impl.bend as Sh
import ./tree.bend as Tt
import ./meaning.bend as Me
import ./lane.bend as L
import ./steps.bend as Sp
import ./facts.bend as F
import ./env.bend as E
import ./exp.bend as X

# From one block to the next
# ==========================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# More steps are fine
# -------------------

def after.le(s: Maybe<&2, Ln.Stepped>, -f: Ln.Lane -> Mm.Buffers -> Data, -g: Ln.Lane -> Mm.Buffers -> Data, -t: Mm.Buffers, h: L.After(s, f, t),
  k: @+l: Ln.Lane -> @+bs: Mm.Buffers -> @x: f(l)(bs) -> g(l)(bs)) -> L.After(s, g, t):
  match s:
    case None{}:
      h
    case Some{Ln.Stepped{None{}, bs}}:
      h
    case Some{Ln.Stepped{Some{+l}, +bs}}:
      k(l)(bs)(h)

def goes.le(a: Nat, b: Nat, +c: Ln.Code, +t: Mm.Buffers, +l: Ln.Lane, +bs: Mm.Buffers, le: L.Le(a, b), h: L.Goes(a, c, t, l, bs)) -> L.Goes(b, c, t, l, bs):
  match a b:
    case 0n _:
      Empty.absurd(L.Goes(b, c, t, l, bs), h)
    case 1n+p 0n:
      T.clash(Empty, Equal.sym(Bool, False{}, True{}, le))
    case 1n++p 1n++q:
      after.le(Ln.Lane.step(l, c, bs), m => ds => L.Goes(p, c, t, m, ds), m => ds => L.Goes(q, c, t, m, ds), t, h, m => ds => x => goes.le(p, q, c, t, m, ds, le, x))

# What comes after
# ----------------

# from the start of the tail t on, wherever it is, r steps are enough
def Then(+f: F.Fix, +t: Tt.Tail, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat) -> Type:
  @+vt: F.Vals() -> @+b: U32 -> X.Next(X.Here{f, b, Tt.Tail.end(t), vs, vt, m}, Tt.Tail.code(t), Nil{}, Nil{}, r)

# from a jump to the block to on
def Jump(+f: F.Fix, +to: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat) -> Type:
  @+vt: F.Vals() -> @+b: U32 -> @+e: Sx.Term -> @+vals: F.Vals() -> @+bs: Mm.Buffers -> @+left: Nat -> @+env: X.Env(X.Here{f, b, e, vs, vt, m}, Nil{}, Nil{}, vals, bs) ->
    @+le: L.Le(r, left) -> L.After(Ln.Stepped.on(Ln.Lane.goto(X.At(X.Here{f, b, e, vs, vt, m}, vals, Nil{}, left), F.Fix.c(f), to), bs),
      x => ds => L.Goes(r, F.Fix.c(f), F.Fix.t(f), x, ds), F.Fix.t(f))

def then.le(+f: F.Fix, +t: Tt.Tail, +vs: List<&2, U32>, +m: Mm.Buffers, +a: Nat, +b: Nat, +h: L.Le(a, b), next: Then(f, t, vs, m, a)) -> Then(f, t, vs, m, b):
  vt => q => vals => bs => left => env => le => goes.le(a, b, F.Fix.c(f), F.Fix.t(f), X.At(X.Here{f, q, Tt.Tail.end(t), vs, vt, m}, vals, Tt.Tail.code(t), left), bs, h,
    next(vt)(q)(vals)(bs)(left)(env)(K.le.trans(a, b, left, h, le)))

def jump.le(+f: F.Fix, +to: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +a: Nat, +b: Nat, +h: L.Le(a, b), next: Jump(f, to, vs, m, a)) -> Jump(f, to, vs, m, b):
  vt => q => e => vals => bs => left => env => le =>
    after.le(Ln.Stepped.on(Ln.Lane.goto(X.At(X.Here{f, q, e, vs, vt, m}, vals, Nil{}, left), F.Fix.c(f), to), bs),
      x => ds => L.Goes(a, F.Fix.c(f), F.Fix.t(f), x, ds), x => ds => L.Goes(b, F.Fix.c(f), F.Fix.t(f), x, ds), F.Fix.t(f), next(vt)(q)(e)(vals)(bs)(left)(env)(K.le.trans(a, b, left, h, le)),
      x => ds => g => goes.le(a, b, F.Fix.c(f), F.Fix.t(f), x, ds, h, g))

# The ends of a block
# -------------------

# the block with the label l is in the module, and it is the tail t
def Block.at(f: F.Fix, +l: U32, t: Tt.Tail) -> Data:
  {Ln.Code.block(F.Fix.c(f), l) == Some{Tt.Tail.block(l, t)} : Maybe<&2, Sx.Block>}

def jump(+f: F.Fix, +l: U32, t: Tt.Tail, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +h: Block.at(f, l, t), next: Then(f, t, vs, m, r)) -> Jump(f, l, vs, m, r):
  match t:
    case Tt.Tail{+code, +g, +end}:
      vt => b => e => vals => bs => left => env => le =>
        %Equal.sym(Maybe<&2, Sx.Block>, Ln.Code.block(F.Fix.c(f), l), Some{Sx.Block{l, Nil{}, code, g, end}}, h) :
          L.After(Ln.Stepped.on(Maybe.bind(&2, Sx.Block, Ln.Lane, _, +k => Maybe.map(&2, Tr.Tree<Sx.Val>, Ln.Lane,
            ws => Ln.Lane.enter(X.At(X.Here{f, b, e, vs, vt, m}, vals, Nil{}, left), ws, k),
            Ln.Phis.go(Ln.Block.phis(k), vals, X.At(X.Here{f, b, e, vs, vt, m}, vals, Nil{}, left), F.Fix.c(f), b))), bs),
            x => ds => L.Goes(r, F.Fix.c(f), F.Fix.t(f), x, ds), F.Fix.t(f))
        next(vt)(l)(vals)(bs)(left)(env)(le)

def branch.go(left: Nat, +f: F.Fix, +to: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +vt: F.Vals(), +b: U32, +vals: F.Vals(), +bs: Mm.Buffers,
  +env: X.Env(X.Here{f, b, Sx.Term.branch{to}, vs, vt, m}, Nil{}, Nil{}, vals, bs), +le: L.Le(1n+r, left), next: Jump(f, to, vs, m, r)) ->
  X.Go(X.Here{f, b, Sx.Term.branch{to}, vs, vt, m}, 1n+r, vals, Nil{}, left, bs):
  match left:
    case 0n:
      T.clash(X.Go(X.Here{f, b, Sx.Term.branch{to}, vs, vt, m}, 1n+r, vals, Nil{}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++p:
      next(vt)(b)(Sx.Term.branch{to})(vals)(bs)(p)(env)(le)

def goto(+f: F.Fix, +to: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, next: Jump(f, to, vs, m, r)) -> Then(f, Tt.Tail.goto(to), vs, m, 1n+r):
  vt => b => vals => bs => left => env => le => branch.go(left, f, to, vs, m, r, vt, b, vals, bs, env, le, next)

def env.drop(-w: X.Here, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -vals: F.Vals(), -bs: Mm.Buffers, -i: U32, -x: Sx.Val, h: X.Env(w, Con{i, ks}, Con{x, xs}, vals, bs)) ->
  X.Env(w, ks, xs, vals, bs):
  match h:
    case (((g, (_, t)), s), m):
      (((g, t), s), m)

# a jump by the bool x
def cond.go(left: Nat, +f: F.Fix, +x: U32, +yes: U32, +no: U32, +q: Bool, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +vt: F.Vals(), +b: U32, +vals: F.Vals(), +bs: Mm.Buffers,
  +env: X.Env(X.Here{f, b, Sx.Term.cond{x, yes, no}, vs, vt, m}, [x], [Sx.Val.bool{q}], vals, bs), +le: L.Le(1n+r, left), next: Jump(f, Bool.pick(U32, q, yes, no), vs, m, r)) ->
  X.Go(X.Here{f, b, Sx.Term.cond{x, yes, no}, vs, vt, m}, 1n+r, vals, Nil{}, left, bs):
  match left:
    case 0n:
      T.clash(X.Go(X.Here{f, b, Sx.Term.cond{x, yes, no}, vs, vt, m}, 1n+r, vals, Nil{}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++p:
      +w = X.At(X.Here{f, b, Sx.Term.cond{x, yes, no}, vs, vt, m}, vals, Nil{}, p)
      %Equal.sym(Maybe<&2, Sx.Val>, F.Val(f, vals, x), Some{Sx.Val.bool{q}}, X.top(f, x, Nil{}, Sx.Val.bool{q}, Nil{}, vals,
        X.env.regs(X.Here{f, b, Sx.Term.cond{x, yes, no}, vs, vt, m}, [x], [Sx.Val.bool{q}], vals, bs, env))) :
        L.After(Maybe.bind(&2, Bool, Ln.Stepped, Maybe.bind(&2, Sx.Val, Bool, _, v => Ln.Val.bool(v)),
          y => Ln.Stepped.on(Ln.Lane.goto(w, F.Fix.c(f), Bool.pick(U32, y, yes, no)), bs)), l => ds => L.Goes(r, F.Fix.c(f), F.Fix.t(f), l, ds), F.Fix.t(f))
      next(vt)(b)(Sx.Term.cond{x, yes, no})(vals)(bs)(p)(env.drop(X.Here{f, b, Sx.Term.cond{x, yes, no}, vs, vt, m}, Nil{}, Nil{}, vals, bs, x, Sx.Val.bool{q}, env))(le)

# a jump by the word x
def switch.go(left: Nat, +f: F.Fix, +x: U32, +d: U32, +cs: List<&2, Sx.Case>, +k: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +vt: F.Vals(), +b: U32, +vals: F.Vals(), +bs: Mm.Buffers,
  +env: X.Env(X.Here{f, b, Sx.Term.switch{x, d, cs}, vs, vt, m}, [x], [Sp.Lit(k)], vals, bs), +le: L.Le(1n+r, left),
  next: Jump(f, Ln.Case.find(cs, Sd.Word.pad(32n, 32n, Me.Word.of(k)), d), vs, m, r)) ->
  X.Go(X.Here{f, b, Sx.Term.switch{x, d, cs}, vs, vt, m}, 1n+r, vals, Nil{}, left, bs):
  match left:
    case 0n:
      T.clash(X.Go(X.Here{f, b, Sx.Term.switch{x, d, cs}, vs, vt, m}, 1n+r, vals, Nil{}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++p:
      +w = X.At(X.Here{f, b, Sx.Term.switch{x, d, cs}, vs, vt, m}, vals, Nil{}, p)
      %Equal.sym(Maybe<&2, Sx.Val>, F.Val(f, vals, x), Some{Sp.Lit(k)}, X.top(f, x, Nil{}, Sp.Lit(k), Nil{}, vals,
        X.env.regs(X.Here{f, b, Sx.Term.switch{x, d, cs}, vs, vt, m}, [x], [Sp.Lit(k)], vals, bs, env))) :
        L.After(Maybe.bind(&2, U32, Ln.Stepped, Maybe.bind(&2, Sx.Val, U32, _, v => Ln.Val.choose(v, cs, d)),
          y => Ln.Stepped.on(Ln.Lane.goto(w, F.Fix.c(f), y), bs)), l => ds => L.Goes(r, F.Fix.c(f), F.Fix.t(f), l, ds), F.Fix.t(f))
      next(vt)(b)(Sx.Term.switch{x, d, cs})(vals)(bs)(p)(env.drop(X.Here{f, b, Sx.Term.switch{x, d, cs}, vs, vt, m}, Nil{}, Nil{}, vals, bs, x, Sp.Lit(k), env))(le)
