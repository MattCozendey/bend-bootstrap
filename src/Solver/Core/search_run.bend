import Base
import ./store.bend as S
import ./eval.bend as E
import ./search_kit.bend as K
import ./search_goal.bend as G
import ./search_law.bend as Lw
import ./search_close.bend as Cs
import ./search_way.bend as Wy
import ../../Shared/ctrl.bend as Ct
import ./rest.bend as Y

# Search
# ======
#
# A body for a hole whose type is a law. A goal is closed by the equations in reach (search_close.bend), or else it
# is split on a variable that a call of it waits for. The search goes one level deeper each time that a depth gave
# nothing. Nothing here is trusted: a body is a proposal, and the core decides.
#
# The state is a value between two ticks: a goal, and the frames around it. So the search stops at any tick and goes
# on there, and the frames show what is proven and what is left.

# Types
# -----

# what is around the goal in work. split: the case arm is in work, those of left come after it, and made are done.
# others: the variables that the goal g of the depth d can be split on when this split fails
# call: a proof of a premise is in work. f: the rule on the arguments es, the last one first. b: the type that is left
# under them, ts: the arguments that are left, self and down: as in Lw.Fill, i: the number of this one, u: its quantity
# first: the first part of a pair is in work, b: the type of the second one under a binder. second: a is the first one
# ws: the ways for the goal g of the depth d that are left when this one fails
type Frame is Data:
  Frame.lam{v: G.V}
  Frame.split{x: G.V, ds: List<&2, G.V>, arm: G.Arm, left: List<&2, G.Arm>, made: List<&2, G.Made>, g: G.Goal, d: U32, others: List<&2, G.V>}
  Frame.call{f: U32, es: List<&2, U32>, later: List<&2, U32>, b: U32, ts: List<&2, U32>, down: U32, i: U32, u: U32, g: G.Goal, d: U32, ws: List<&2, Wy.Way>}
  Frame.first{u: U32, b: U32, g: G.Goal, d: U32, ws: List<&2, Wy.Way>}
  Frame.second{u: U32, a: U32, g: G.Goal, d: U32, ws: List<&2, Wy.Way>}
  # a premise that was put off is in work: its proof takes the place of the meta variable m in f and es
  Frame.later{f: U32, es: List<&2, U32>, m: U32, later: List<&2, U32>, g: G.Goal, d: U32, ws: List<&2, Wy.Way>}

type Go is Data:
  Go.enter{g: G.Goal, d: U32}
  # t is a body for the goal in work
  Go.give{t: U32}
  Go.fail{}
  # the ways to build g, and after them the splits
  Go.ways{g: G.Goal, d: U32, ws: List<&2, Wy.Way>}
  # the variables of g to split on
  Go.split{g: G.Goal, d: U32, xs: List<&2, G.V>}

# d: the depth of this round. t: the type of the hole
type Search is Type:
  Search{q: K.Q, go: Go, fs: List<&2, Frame>, d: U32, t: U32}

# says: 0 the fuel ended, 1 t is a proposal, 2 there is nothing more to try
type Told is Type:
  Told{x: Search, says: U32, t: U32}

# What a call waits for
# ---------------------

type Wait is Data:
  Wait.term{t: U32}
  # the case tree t with the values e of its variables on the arguments ys
  Wait.tree{t: U32, e: List<&2, U32>, ys: E.Args}

type Spine is Type:
  Spine{q: K.Q, h: U32, ys: E.Args}

def Spine.on(-R: Type, x: Spine, k: K.Q -> U32 -> E.Args -> R) -> R:
  match x:
    case Spine{q, h, ys}:
      k(q, h, ys)

def Spine.of(n: Nat, q: K.Q, +t: U32, +ys: E.Args) -> Spine:
  match n:
    case 0n:
      Spine{q, t, ys}
    case 1n++p:
      K.If(Spine, K.is_call(t), q,
        q => K.Row(Spine, q, t, q => +u => +f => +x => _ =>
        Spine.of(p, q, f, E.Args.arg{u, x, ys})),
        q => Spine{q, t, ys})

# the variable that the evaluation of a term waits for, or the def with no body, or 0
def Wait.go(n: Nat, q: K.Q, w: Wait) -> K.Q & U32:
  match n w:
    case 0n _:
      (q, 0)
    case 1n++p Wait.term{+t}:
      K.On(K.Q & U32, K.Q.weak(q, t), q => +h =>
      K.If(K.Q & U32, S.Ref.is(h, S.K.FVR()), q,
        q => (q, h),
        q => K.If(K.Q & U32, Bool.not(K.is_call(h)), q,
          q => (q, 0),
          q => Spine.on(K.Q & U32, Spine.of(4096n, q, h, E.Args.nil{}), q => +f => +ys =>
          K.If(K.Q & U32, Bool.not(S.Ref.is(f, S.K.REF())), q,
            q => Wait.go(p, q, Wait.tree{f, Nil{}, ys}),
            q => K.Body(K.Q & U32, q, S.Ref.at(f), q => +b =>
            K.If(K.Q & U32, U32.is_zero(b), q,
              q => (q, f),
              q => Wait.go(p, q, Wait.tree{b, Nil{}, ys}))))))))
    case 1n++p Wait.tree{+t, +e, E.Args.nil{}}:
      K.If(K.Q & U32, Bool.not(K.is_call(t)), q,
        q => (q, 0),
        q => K.Row(K.Q & U32, q, t, q => +u => +f => +x => _ =>
        K.If(K.Q & U32, Bool.not(S.Ref.is(x, S.K.VAR())), q,
          q => (q, 0),
          q => Wait.go(p, q, Wait.tree{f, e, E.Args.arg{u, E.Env.get(e, S.Ref.at(x)), E.Args.nil{}}}))))
    case 1n++p Wait.tree{+t, +e, E.Args.arg{+u, +x, +ys}}:
      K.If(K.Q & U32, S.Ref.is(t, S.K.LAM()), q,
        q => K.Row(K.Q & U32, q, t, q => _ => +f => _ => _ =>
        Wait.go(p, q, Wait.tree{f, Con{x, e}, ys})),
        q => K.If(K.Q & U32, S.Ref.is(t, S.K.PRJ()), q,
          q => K.Row(K.Q & U32, q, t, q => _ => +f => _ => _ =>
          K.On(K.Q & U32, K.Q.weak(q, x), q => +v =>
          K.If(K.Q & U32, Bool.not(S.Ref.is_pair(v)), q,
            q => Wait.go(p, q, Wait.term{v}),
            q => K.Parts(K.Q & U32, q, v, q => +r => +a => +b =>
            Wait.go(p, q, Wait.tree{f, e, E.Args.arg{S.Quan.fld(r, u), a, E.Args.arg{u, b, ys}}}))))),
          q => K.If(K.Q & U32, S.Ref.is(t, S.K.MAT()), q,
            q => K.Row(K.Q & U32, q, t, q => _ => +k => +f => +g =>
            K.On(K.Q & U32, K.Q.weak(q, x), q => +v =>
            K.If(K.Q & U32, Bool.not(S.Ref.is(v, S.K.LAB())), q,
              q => Wait.go(p, q, Wait.term{v}),
              q => K.If(K.Q & U32, U32.is_eq(S.Ref.at(v), k), q,
                q => Wait.go(p, q, Wait.tree{f, e, ys}),
                q => Wait.go(p, q, Wait.tree{g, e, E.Args.arg{u, v, ys}}))))),
            q => K.If(K.Q & U32, K.is_call(t), q,
              q => K.Row(K.Q & U32, q, t, q => +r => +f => +y => _ =>
              K.If(K.Q & U32, Bool.not(S.Ref.is(y, S.K.VAR())), q,
                q => (q, 0),
                q => Wait.go(p, q, Wait.tree{f, e, E.Args.arg{r, E.Env.get(e, S.Ref.at(y)), E.Args.arg{u, x, ys}}}))),
              q => (q, 0)))))

def Put.one.go(xs: List<&2, U32>, hit: Bool, +x: U32) -> List<&2, U32>:
  match xs hit:
    case xs True{}: xs
    case Nil{} False{}: Con{x, Nil{}}
    case Con{+y, Nil{}} False{}: Con{y, Con{x, Nil{}}}
    case Con{+y, Con{+y2, +rest2}} False{}: Con{y, Put.one.go(Con{y2, rest2}, U32.is_eq(x, y2), x)}

def Put.one(xs: List<&2, U32>, +x: U32) -> List<&2, U32>:
  match xs:
    case Nil{}: Con{x, Nil{}}
    case Con{+y, +rest}: Put.one.go(Con{y, rest}, U32.is_eq(x, y), x)

def Put.some.if(zero: Bool, +xs: List<&2, U32>, +x: U32) -> List<&2, U32>:
  match zero:
    case True{}: xs
    case False{}: Put.one(xs, x)

def Put.some(+xs: List<&2, U32>, +x: U32) -> List<&2, U32>:
  Put.some.if(U32.is_zero(x), xs, x)

# what the parts of t wait for, after xs. t is evaluated
def Waits(n: Nat, q: K.Q, +t: U32, +xs: List<&2, U32>) -> G.Terms:
  match n:
    case 0n:
      G.Terms{q, xs}
    case 1n++p:
      K.On(G.Terms, K.Q.left(q), q => +left =>
      q = K.Q.tick(q)
      K.If(G.Terms, U32.is_zero(left), q,
        q => G.Terms{q, xs},
        q => K.If(G.Terms, S.Ref.is(t, S.K.FVR()), q,
          q => G.Terms{q, Put.some(xs, t)},
          q => K.If(G.Terms, K.is_call(t), q,
            q => K.Row(G.Terms, q, t, q => _ => +f => +x => _ =>
            K.On(G.Terms, Wait.go(4096n, q, Wait.term{t}), q => +v =>
            G.Terms.on(G.Terms, Waits(p, q, f, Put.some(xs, v)), q => +ys =>
            Waits(p, q, x, ys)))),
            q => K.If(G.Terms, S.Ref.is(t, S.K.TUP()), q,
              q => K.Row(G.Terms, q, t, q => _ => +a => +b => _ =>
              G.Terms.on(G.Terms, Waits(p, q, a, xs), q => +ys =>
              Waits(p, q, b, ys))),
              q => K.If(G.Terms, S.Ref.is(t, S.K.SUC()), q,
                q => K.Row(G.Terms, q, t, q => _ => _ => +x => _ =>
                Waits(p, q, x, xs)),
                q => G.Terms{q, xs}))))))

# what an equation, or another type, waits for
def Waits.type(q: K.Q, +t: U32, +xs: List<&2, U32>) -> G.Terms:
  K.On(G.Terms, K.Q.weak(q, t), q => +w =>
  K.If(G.Terms, Bool.not(S.Ref.is(w, S.K.EQL())), q,
    q => K.On(G.Terms, K.Q.norm(q, w), q => +v =>
    Waits(24n, q, v, xs)),
    q => K.Row(G.Terms, q, w, q => _ => +a => +b => _ =>
    K.On(G.Terms, K.Q.norm(q, a), q => +x =>
    K.On(G.Terms, K.Q.norm(q, b), q => +y =>
    K.On(G.Terms, Wait.go(4096n, q, Wait.term{x}), q => +u =>
    K.On(G.Terms, Wait.go(4096n, q, Wait.term{y}), q => +v =>
    G.Terms.on(G.Terms, Waits(24n, q, x, Put.some(Put.some(xs, u), v)), q => +ys =>
    Waits(24n, q, y, ys)))))))))

def Waits.vars(vs: List<&2, G.V>, q: K.Q, +xs: List<&2, U32>) -> G.Terms:
  match vs:
    case Nil{}:
      G.Terms{q, xs}
    case Con{G.V{_, +t, +u, _, _}, +rest}:
      K.If(G.Terms, U32.is_zero(u), q,
        q => Waits.vars(rest, q, xs),
        q => G.Terms.on(G.Terms, Waits.type(q, t, xs), q => +ys =>
        Waits.vars(rest, q, ys)))

# how many labels the type t has: 0 none, 1 one, also for a pair, 2 more, 3 it has no constructors
def Labels.count(q: K.Q, +t: U32) -> K.Q & U32:
  K.On(K.Q & U32, K.Q.weak(q, t), q => +w =>
  K.If(K.Q & U32, Bool.not(S.Ref.is(w, S.K.SIG())), q,
    q => (q, 3),
    q => K.Row(K.Q & U32, q, w, q => _ => +a => _ => _ =>
    K.On(K.Q & U32, K.Q.weak(q, a), q => +e =>
    K.If(K.Q & U32, Bool.not(S.Ref.is(e, S.K.ENU())), q,
      q => (q, 1),
      q => K.If(K.Q & U32, U32.is_zero(S.Ref.at(e)), q,
        q => (q, 0),
        q => K.Row(K.Q & U32, q, e, q => _ => _ => +rest => _ =>
        (q, Bool.pick(U32, U32.is_zero(S.Ref.at(rest)), 1, 2)))))))))

def Is.whole(v: G.V) -> Bool:
  match v:
    case G.V{_, _, _, org, sub}:
      Bool.and(K.is_some(org), U32.is_zero(sub))

# the variables to split on, by their terms. When the first one, which the evaluation waits for, has one constructor, it
# is the only one, as this loses nothing; else first those that are a whole argument of the hole
def Order(xs: List<&2, U32>, q: K.Q, +vs: List<&2, G.V>, +whole: List<&2, G.V>, +parts: List<&2, G.V>) -> G.Vars:
  match xs:
    case Nil{}:
      G.Vars{q, List.append(&2, G.V, List.reverse(&2, G.V, whole), List.reverse(&2, G.V, parts))}
    case Con{+x, +rest}:
      +v: G.V = G.Vars.get(vs, x)
      K.If(G.Vars, U32.is_zero(G.V.quan(v)), q,
        q => Order(rest, q, vs, whole, parts),
        q => K.On(G.Vars, Labels.count(q, G.V.type(v)), q => +n =>
        K.If(G.Vars, U32.is_eq(n, 3), q,
          q => Order(rest, q, vs, whole, parts),
          q => K.If(G.Vars, Bool.and(U32.is_lt(n, 2), Bool.and(List.is_empty(&2, G.V, whole), List.is_empty(&2, G.V, parts))), q,
            q => G.Vars{q, Con{v, Nil{}}},
            q => K.If(G.Vars, Is.whole(v), q,
              q => Order(rest, q, vs, Con{v, whole}, parts),
              q => Order(rest, q, vs, whole, Con{v, parts}))))))

# The machine
# -----------

def Arm.goal(x: G.Arm) -> G.Goal:
  match x:
    case G.Arm{g, _, _, _, _}:
      g

def Goal.type(g: G.Goal) -> U32:
  match g:
    case G.Goal{_, t, _, _}:
      t

def Goal.args(g: G.Goal) -> List<&2, U32>:
  match g:
    case G.Goal{_, _, args, _}:
      args

def Arm.label(x: G.Arm) -> U32:
  match x:
    case G.Arm{_, lab, _, _, _}:
      lab

def DEPTH() -> U32:
  12

# the greatest depth of the first pass
def FIRST() -> U32:
  8

def Search.at(q: K.Q, go: Go, fs: List<&2, Frame>, d: U32, t: U32) -> Told:
  Told{Search{q, go, fs, d, t}, 0, 0}

# the first level of a round
def Start(+t: U32, +d: U32) -> Go:
  Go.enter{G.Goal{Nil{}, t, Nil{}, 0}, d}

# a level of its own for the variables that a function takes
def Tick.lam(q: K.Q, g: G.Goal, +w: U32, +d: U32, +fs: List<&2, Frame>, +max: U32, +t: U32) -> Told:
  match g:
    case G.Goal{+vs, _, +args, +new}:
      K.Row(Told, q, w, q => +u => +a0 => +b => _ =>
      K.On(Told, Lw.Type.eql(q, a0), q => +a =>
      K.On(Told, G.Many(q, vs, new, a, u), q => +many =>
      +y = S.Ref.free(new)
      +v: G.V = G.V{y, a, many, U32.inc(U32.from_nat(List.length(&2, U32, args))), 0}
      K.On(Told, K.Q.inst(q, b, Con{y, Nil{}}), q => +b2 =>
      Search.at(q, Go.enter{G.Goal{Con{v, vs}, b2, Con{y, args}, U32.inc(new)}, d}, Con{Frame.lam{v}, fs}, max, t)))))

# whether the type t has one constructor and an equation or a predicate in it, or a function that gives an equation: then a split loses nothing. l: the
# level of the next variable
def Has.proof(n: Nat, q: K.Q, +t: U32, +l: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.On(K.Q & U32, K.Q.left(q), q => +left =>
      K.If(K.Q & U32, U32.is_zero(left), q,
        q => (q, 0),
        q => K.On(K.Q & U32, K.Q.weak(K.Q.tick(q), t), q => +w =>
        K.If(K.Q & U32, Bool.or(S.Ref.is(w, S.K.EQL()), K.is_call(w)), q,
          q => (q, 1),
          q => K.If(K.Q & U32, S.Ref.is(w, S.K.ALL()), q,
            q => Lw.Under.on(K.Q & U32, Lw.Under.eql(q, w), q => +c => _ =>
            (q, Bool.pick(U32, S.Ref.is(c, S.K.EQL()), 1, 0))),
            q => K.If(K.Q & U32, Bool.not(S.Ref.is(w, S.K.SIG())), q,
              q => (q, 0),
              q => K.Row(K.Q & U32, q, w, q => _ => +a => +b => _ =>
              K.On(K.Q & U32, K.Q.weak(q, a), q => +e =>
              K.If(K.Q & U32, Bool.and(S.Ref.is(e, S.K.ENU()), U32.is_zero(S.Ref.at(e))), q,
                q => (q, 0),
                q => K.If(K.Q & U32, S.Ref.is(e, S.K.ENU()), q,
                  q => K.Row(K.Q & U32, q, e, q => _ => +lab => +rest => _ =>
                  K.If(K.Q & U32, K.is_some(S.Ref.at(rest)), q,
                    q => (q, 0),
                    q => K.On(K.Q & U32, K.Q.inst(q, b, Con{S.Ref.lab(lab), Nil{}}), q => +f =>
                    Has.proof(p, q, f, l)))),
                  q => K.On(K.Q & U32, Has.proof(p, q, a, l), q => +one =>
                  K.If(K.Q & U32, U32.is_eq(one, 1), q,
                    q => (q, 1),
                    q => K.On(K.Q & U32, K.Q.inst(q, b, Con{S.Ref.free(l), Nil{}}), q => +r =>
                    Has.proof(p, q, r, U32.inc(l)))))))))))))))

# the steps to see this: a type may be a tree of types
def LOOK() -> U32:
  300

# Has.proof of the type w, kept for the ask: the types of the variables come again at each goal under them. 4096
# places of 2 numbers from 160000 on: w, and the ask with the answer in its low bit
def Has.proof.kept(q: K.Q, +w: U32, +l: U32) -> K.Q & U32:
  +slot = U32.add(160000, U32.shl(U32.shrn(U32.mul(w, 2654435761), 20n)))
  K.On(K.Q & U32, K.Q.get(q, K.Reg.ask()), q => +ask =>
  K.On(K.Q & U32, K.Q.get(q, slot), q => +had =>
  K.On(K.Q & U32, K.Q.get(q, U32.inc(slot)), q => +said =>
  K.If(K.Q & U32, Bool.and(U32.is_eq(had, w), U32.is_eq(U32.shrn(said, 1n), ask)), q,
    q => (q, U32.and(said, 1)),
    q => K.On(K.Q & U32, K.Within(q, LOOK(), q => Has.proof(24n, q, w, l)), q => +has =>
    (K.Q.set(K.Q.set(q, slot, w), U32.inc(slot), U32.or(U32.shln(ask, 1n), U32.and(has, 1))), has))))))

# the first variable with such a type
def Vars.proof(vs: List<&2, G.V>, q: K.Q, +l: U32) -> G.Vars:
  match vs:
    case Nil{}:
      G.Vars{q, Nil{}}
    case Con{G.V{+v, +t, +u, +org, +sub}, +rest}:
      K.On(G.Vars, K.Q.weak(q, t), q => +w =>
      K.If(G.Vars, Bool.or(U32.is_zero(u), Bool.not(S.Ref.is(w, S.K.SIG()))), q,
        q => Vars.proof(rest, q, l),
        q => K.On(G.Vars, Has.proof.kept(q, w, l), q => +has =>
        K.If(G.Vars, U32.is_eq(has, 1), q,
          q => G.Vars{q, [G.V{v, t, u, org, sub}]},
          q => Vars.proof(rest, q, l)))))

def Goal.level(g: G.Goal) -> U32:
  match g:
    case G.Goal{_, _, _, new}:
      new

def Take.if(first: Bool, +zs: List<&2, G.V>, +wide: U32) -> List<&2, G.V>:
  match first:
    case True{}: List.take(&2, G.V, zs, U32.to_nat(wide))
    case False{}: zs

# the variables to split g on
def Tick.waits(q: K.Q, +g: G.Goal, +d: U32, +fs: List<&2, Frame>, +max: U32, +t: U32) -> Told:
  K.If(Told, U32.is_zero(d), q,
    q => Search.at(K.Q.set(q, K.Reg.deep(), 1), Go.fail{}, fs, max, t),
    q => K.On(Told, K.Q.weak(q, Goal.type(g)), q => +w =>
    K.On(Told, K.Q.get(q, K.Reg.first()), q => +first =>
    G.Terms.on(Told, Waits.type(q, w, Nil{}), q => +xs =>
    G.Terms.on(Told, Waits.vars(Cs.Goal.vars(g), q, xs), q => +ys =>
    G.Vars.on(Told, Order(ys, q, Cs.Goal.vars(g), Nil{}, Nil{}), q => +zs =>
    K.On(Told, K.Q.get(q, K.Reg.wide()), q => +wide =>
    Search.at(q, Go.split{g, d, Take.if(U32.is_eq(first, 1), zs, wide)}, fs, max, t))))))))

# a hash of two numbers
def Mix(+h: U32, +x: U32) -> U32:
  +y = U32.mul(U32.xor(h, x), 2654435761)
  U32.xor(y, U32.shrn(y, 15n))

# The table of goals of one question. A goal is its type, the variables around it and the pass; it keeps a
# proof, or the most rounds that gave none. It holds while the ask stays: the terms of a store are kept until then
def Memo.sig(vs: List<&2, G.V>, +h: U32) -> U32:
  match vs:
    case Nil{}:
      h
    case Con{G.V{+v, +t, +u, _, _}, rest}:
      Memo.sig(rest, Mix(Mix(Mix(h, v), t), u))

def FAILED() -> U32:
  4294967040

def Memo.keep(r: K.Q & U32, +slot: U32, +a: U32, +b: U32, +ask: U32, +n: U32) -> K.Q & U32:
  K.On(K.Q & U32, r, q => +pf =>
  +v = Bool.pick(U32, K.is_some(pf), pf, U32.add(FAILED(), n))
  (K.Q.set(K.Q.set(K.Q.set(K.Q.set(q, slot, a), U32.inc(slot), b), U32.add(slot, 2), ask), U32.add(slot, 3), v), pf))

def Memo.close(q: K.Q, +g: G.Goal, +w: U32, +n: Nat) -> K.Q & U32:
  +vs = Cs.Goal.vars(g)
  +a = Goal.type(g)
  K.On(K.Q & U32, K.Q.get(q, K.Reg.ask()), q => +ask =>
  K.On(K.Q & U32, K.Q.get(q, K.Reg.first()), q => +first =>
  +b = U32.or(Memo.sig(vs, Mix(Goal.level(g), first)), 1)
  +slot = U32.add(400000, U32.shln(U32.and(Mix(a, b), 4095), 2n))
  +k = U32.from_nat(n)
  K.On(K.Q & U32, K.Q.get(q, slot), q => +a2 =>
  K.On(K.Q & U32, K.Q.get(q, U32.inc(slot)), q => +b2 =>
  K.On(K.Q & U32, K.Q.get(q, U32.add(slot, 2)), q => +ask2 =>
  K.On(K.Q & U32, K.Q.get(q, U32.add(slot, 3)), q => +v =>
  +hit = Bool.and(Bool.and(U32.is_eq(a, a2), U32.is_eq(b, b2)), U32.is_eq(ask, ask2))
  +known = Bool.and(hit, Bool.or(U32.is_lt(v, FAILED()), U32.is_le(k, U32.sub(v, FAILED()))))
  K.If(K.Q & U32, known, q,
    q => (q, Bool.pick(U32, U32.is_lt(v, FAILED()), v, 0)),
    q => Memo.keep(Cs.Goal.close(q, g, w, n), slot, a, b, ask, k))))))))

def First.v(vs: List<&2, G.V>) -> G.V:
  match vs:
    case Con{v, _}:
      v
    case Nil{}:
      G.V{0, 0, 0, 0, 0}

def First.whole(vs: List<&2, G.V>) -> U32:
  match vs:
    case Nil{}: 0
    case Con{v, _}: Bool.pick(U32, Is.whole(v), 1, 0)

# 1 when the evaluation of the goal g waits for a variable that is a whole argument of the hole: a split of it, an
# induction, then comes after only FEW ways
def Waits.whole(q: K.Q, +g: G.Goal, +w: U32) -> K.Q & U32:
  G.Terms.on(K.Q & U32, Waits.type(q, w, Nil{}), q => +xs =>
  G.Terms.on(K.Q & U32, Waits.vars(Cs.Goal.vars(g), q, xs), q => +ys =>
  G.Vars.on(K.Q & U32, Order(ys, q, Cs.Goal.vars(g), Nil{}, Nil{}), q => +zs =>
  (q, First.whole(zs)))))

def FEW() -> U32:
  4

# a proof of the goal g by what is in reach, or else the ways to build it
def Tick.enter(q: K.Q, +g: G.Goal, +d: U32, +fs: List<&2, Frame>, +max: U32, +t: U32) -> Told:
  K.On(Told, K.Q.weak(q, Goal.type(g)), q => +w =>
  K.If(Told, S.Ref.is(w, S.K.ALL()), q,
    q => Tick.lam(q, g, w, d, fs, max, t),
    q => G.Vars.on(Told, Vars.proof(Cs.Goal.vars(g), q, Goal.level(g)), q => +ps =>
    K.If(Told, Bool.not(List.is_empty(&2, G.V, ps)), q,
      q => Search.at(q, Go.split{g, d, ps}, fs, max, t),
      q => K.On(Told, K.Q.get(q, K.Reg.first()), q => +first =>
      K.On(Told, K.Q.get(q, K.Reg.rounds()), q => +most =>
      +rounds = Bool.pick(U32, U32.is_eq(first, 1), 1, most)
      # the rounds of laws grow with the depth that is left, one more than it: a shallow goal stays cheap, and the table
      # keeps the most rounds that gave no proof
      K.On(Told, Memo.close(q, g, w, U32.to_nat(U32.min(U32.inc(d), rounds))), q => +pf =>
      K.If(Told, K.is_some(pf), q,
        q => Search.at(q, Go.give{pf}, fs, max, t),
        q => K.On(Told, G.Is.unit(q, w), q => +unit =>
        K.If(Told, U32.is_eq(unit, 1), q,
          q => Search.at(q, Go.give{S.Lab.unit()}, fs, max, t),
          q => K.On(Told, Waits.whole(q, g, w), q => +stuck =>
          K.On(Told, K.Q.get(q, K.Reg.ways()), q => +most =>
          Wy.Ways.on(Told, Wy.Goal.ways(K.Q.set(q, K.Reg.ways(), Bool.pick(U32, U32.is_eq(stuck, 1), U32.min(most, FEW()), most)), g, w, d), q => +ws =>
          Search.at(K.Q.set(q, K.Reg.ways(), most), Go.ways{g, d, ws}, fs, max, t))))))))))))))

# the cases of a split are the next goals. With one case the depth stays
def Tick.arms(q: K.Q, arms: List<&2, G.Arm>, +g: G.Goal, +d: U32, +x: G.V, +ds: List<&2, G.V>, +rest: List<&2, G.V>, +fs: List<&2, Frame>, +max: U32, +t: U32) -> Told:
  match arms:
    case Nil{}:
      K.On(Told, G.Split.body(q, x, ds, Nil{}), q => +r =>
      Search.at(q, Go.give{r}, fs, max, t))
    case Con{+arm, +left}:
      +e = Bool.pick(U32, List.is_empty(&2, G.Arm, left), d, U32.sub(d, 1))
      Search.at(q, Go.enter{Arm.goal(arm), e}, Con{Frame.split{x, ds, arm, left, Nil{}, g, d, rest}, fs}, max, t)

# the split of g on x
def Tick.split(q: K.Q, +g: G.Goal, +d: U32, +x: G.V, +rest: List<&2, G.V>, +fs: List<&2, Frame>, +max: U32, +t: U32) -> Told:
  G.Deps.on(Told, G.Deps.of(Cs.Goal.vars(g), q, G.V.term(x)), q => +ds => +keep =>
  G.Arms.on(Told, G.Split(q, g, x, ds, keep), q => +ok => +arms =>
  K.If(Told, Bool.not(ok), q,
    q => Search.at(q, Go.split{g, d, rest}, fs, max, t),
    q => Tick.arms(q, arms, g, d, x, ds, rest, fs, max, t))))

# the numbers of the arguments of a rule start here when its arguments get no meta variables: they count only for a
# call of the hole itself, which never gets them
def NOMV() -> U32:
  1048576

# Meta variables for the arguments that only later premises say, as in L(f(x), x, {==}) or L(x, y, h): an
# equation of a premise with a meta variable as a side gives its value, and a premise that a hypothesis matches gives
# the values of the meta variables in it
def MV.base() -> U32:
  16000001

def MV.at(+k: U32) -> U32:
  S.Ref.free(U32.add(MV.base(), k))

def Is.mv(+t: U32) -> Bool:
  Bool.and(S.Ref.is(t, S.K.FVR()), Bool.and(U32.is_le(MV.base(), S.Ref.at(t)), U32.is_lt(S.Ref.at(t), U32.add(MV.base(), 64))))

def Mv.count(es: List<&2, U32>) -> U32:
  match es:
    case Nil{}:
      0
    case Con{+e, rest}:
      U32.add(Bool.pick(U32, Is.mv(e), 1, 0), Mv.count(rest))

def Has.mv.go(es: List<&2, U32>, hit: Bool) -> Bool:
  match es hit:
    case _ True{}: True{}
    case Nil{} False{}: False{}
    case Con{+e, rest} False{}: Has.mv.go(rest, Is.mv(e))

def Has.mv(es: List<&2, U32>) -> Bool:
  Has.mv.go(es, False{})

def Mv.swap(es: List<&2, U32>, +m: U32, +e: U32) -> List<&2, U32>:
  match es:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      Con{Bool.pick(U32, U32.is_eq(x, m), e, x), Mv.swap(rest, m, e)}

# the value of the meta variable m in the pairs bs, or 0
def Mv.get.go(bs: List<&2, U32>, hit: Bool, +val: U32, +m: U32) -> U32:
  match bs hit:
    case _ True{}: val
    case Con{+k, Con{+v, rest}} False{}: Mv.get.go(rest, U32.is_eq(k, m), v, m)
    case _ False{}: 0

def Mv.get(bs: List<&2, U32>, +m: U32) -> U32:
  Mv.get.go(bs, False{}, 0, m)

# a first-order match of the pattern p, whose meta variables are free, with the term t. bs: pairs of a meta
# variable and its value
type Uni is Type:
  Uni{q: K.Q, ok: Bool, bs: List<&2, U32>}

def Uni.on(-R: Type, x: Uni, k: K.Q -> Bool -> List<&2, U32> -> R) -> R:
  match x:
    case Uni{q, ok, bs}:
      k(q, ok, bs)

def Unify(n: Nat, q: K.Q, +p: U32, +t: U32, +bs: List<&2, U32>) -> Uni:
  match n:
    case 0n:
      Uni{q, False{}, bs}
    case 1n++n:
      K.If(Uni, U32.is_eq(p, t), q,
        q => Uni{q, True{}, bs},
        q => K.If(Uni, Is.mv(p), q,
          q => +had = Mv.get(bs, p)
          Uni{q, Bool.or(U32.is_zero(had), U32.is_eq(had, t)), Bool.pick(List<&2, U32>, U32.is_zero(had), Con{p, Con{t, bs}}, bs)},
          q => K.If(Uni, Bool.or(U32.is_lt(p, 2147483648), Bool.not(U32.is_eq(S.Ref.kind(p), S.Ref.kind(t)))), q,
            q => Uni{q, False{}, bs},
            q => K.If(Uni, Bool.or(K.is_call(p), S.Ref.is(p, S.K.TUP())), q,
              q => K.Row(Uni, q, p, q => _ => +a => +b => _ =>
              K.Row(Uni, q, t, q => _ => +x => +y => _ =>
              Uni.on(Uni, Unify(n, q, a, x, bs), q => +ok => +bs =>
              K.If(Uni, ok, q, q => Unify(n, q, b, y, bs), q => Uni{q, False{}, bs})))),
              q => K.If(Uni, S.Ref.is(p, S.K.EQL()), q,
                q => K.Row(Uni, q, p, q => _ => +a => +b => _ =>
                K.Row(Uni, q, t, q => _ => +x => +y => _ =>
                Uni.on(Uni, Unify(n, q, a, x, bs), q => +ok => +bs =>
              K.If(Uni, ok, q, q => Unify(n, q, b, y, bs), q => Uni{q, False{}, bs})))),
                q => K.If(Uni, S.Ref.is(p, S.K.SUC()), q,
                  q => K.Row(Uni, q, p, q => _ => +a => +b => _ =>
                  K.Row(Uni, q, t, q => _ => +x => +y => _ =>
                  K.If(Uni, U32.is_eq(a, x), q, q => Unify(n, q, b, y, bs), q => Uni{q, False{}, bs}))),
                  q => Uni{q, False{}, bs}))))))

# a hypothesis whose type the premise ty matches, and the values of the meta variables
type Hyp is Type:
  Hyp{q: K.Q, v: U32, bs: List<&2, U32>}

def Hyp.of(vs: List<&2, G.V>, q: K.Q, +ty: U32) -> Hyp:
  match vs:
    case Nil{}:
      Hyp{q, 0, Nil{}}
    case Con{G.V{+v, +t, +u, _, _}, +rest}:
      K.If(Hyp, U32.is_zero(u), q,
        q => Hyp.of(rest, q, ty),
        q => Uni.on(Hyp, Unify(64n, q, ty, t, Nil{}), q => +ok => +bs =>
        K.If(Hyp, ok, q, q => Hyp{q, v, bs}, q => Hyp.of(rest, q, ty))))

def Hyp.on(-R: Type, x: Hyp, k: K.Q -> U32 -> List<&2, U32> -> R) -> R:
  match x:
    case Hyp{q, v, bs}:
      k(q, v, bs)

# f and es with the values bs of their meta variables
type Bound is Type:
  Bound{q: K.Q, f: U32, es: List<&2, U32>}

def Bound.on(-R: Type, x: Bound, k: K.Q -> U32 -> List<&2, U32> -> R) -> R:
  match x:
    case Bound{q, f, es}:
      k(q, f, es)

def Mv.apply(bs: List<&2, U32>, q: K.Q, +f: U32, +es: List<&2, U32>) -> Bound:
  match bs:
    case Con{+m, Con{+e, rest}}:
      K.On(Bound, K.Q.swap(q, f, m, e), q => +f2 =>
      Mv.apply(rest, q, f2, Mv.swap(es, m, e)))
    case _:
      Bound{q, f, es}

# the side of the equation ty that is not a meta variable, when the other one is one, as a binding
def Mv.of(q: K.Q, has: Bool, +ty: U32) -> Uni:
  K.If(Uni, Bool.not(has), q,
    q => Uni{q, False{}, Nil{}},
    q => K.On(Uni, K.Q.weak(q, ty), q => +w =>
    K.If(Uni, Bool.not(S.Ref.is(w, S.K.EQL())), q,
      q => Uni{q, False{}, Nil{}},
      q => K.Row(Uni, q, w, q => _ => +a => +b => _ =>
      K.If(Uni, Bool.and(Is.mv(b), Bool.not(Is.mv(a))), q,
        q => Uni{q, True{}, [b, a]},
        q => K.If(Uni, Bool.and(Is.mv(a), Bool.not(Is.mv(b))), q,
          q => Uni{q, True{}, [a, b]},
          q => Uni{q, False{}, Nil{}}))))))

# the arguments ts of a rule. A premise that says something is a new goal; for any other one that is not known a variable
# of the context has to do
# the premises that were put off: triples of a meta variable, the type of the premise under the binders of the
# arguments before it, and how many these are
def Later.count(ls: List<&2, U32>) -> U32:
  match ls:
    case Con{_, Con{_, Con{_, rest}}}:
      U32.inc(Later.count(rest))
    case _:
      0

def Tick.call.done(ok: Bool, +es: List<&2, U32>, +f: U32, +g: G.Goal, +d: U32, +ws: List<&2, Wy.Way>) -> Go:
  match ok:
    case False{}: Go.ways{g, d, ws}
    case True{}: Bool.pick(Go, Has.mv(es), Go.ways{g, d, ws}, Go.give{f})

def Tick.call.mv(try_mv: Bool, +es: List<&2, U32>, +y0: U32) -> U32:
  match try_mv:
    case False{}: y0
    case True{}:
      +mc = Mv.count(es)
      Bool.pick(U32, U32.is_lt(mc, 8), MV.at(mc), y0)

def Tick.call(ts: List<&2, U32>, q: K.Q, +f: U32, +es: List<&2, U32>, +later: List<&2, U32>, +b: U32, +down: U32, +i: U32, +g: G.Goal, +d: U32, +ws: List<&2, Wy.Way>, +fs: List<&2, Frame>, +max: U32, +t: U32) -> Told:
  match ts later g:
    case Nil{} Nil{} g:
      Search.at(q, Tick.call.done(U32.is_eq(down, 1), es, f, g, d, ws), fs, max, t)
    case Nil{} Con{+pm, Con{+a, Con{+k, +more}}} G.Goal{+vs, +gt, +args, +new}:
      # the premises that were put off, once each meta variable of data has its value. A premise is under the
      # binders of the k arguments before it, which are the first ones of es from its end
      K.If(Told, U32.is_eq(Mv.count(es), U32.inc(Later.count(more))), q,
        q => K.On(Told, K.Q.inst(q, a, List.drop(&2, U32, es, Nat.sub(List.length(&2, U32, es), U32.to_nat(k)))), q => +ty =>
        K.On(Told, K.Q.get(q, K.Reg.price()), q => +price =>
        Search.at(q, Go.enter{G.Goal{vs, ty, args, new}, U32.sub(d, U32.min(d, price))}, Con{Frame.later{f, es, pm, more, G.Goal{vs, gt, args, new}, d, ws}, fs}, max, t))),
        q => Search.at(q, Go.ways{G.Goal{vs, gt, args, new}, d, ws}, fs, max, t))
    case Nil{} _ g:
      Search.at(q, Go.ways{g, d, ws}, fs, max, t)
    case Con{+x, +rest} later G.Goal{+vs, +gt, +args, +new}:
      K.Row(Told, q, b, q => +u => +a => +b2 => _ =>
      K.If(Told, Bool.not(S.Ref.is(b, S.K.ALL())), q,
        q => Search.at(q, Go.ways{G.Goal{vs, gt, args, new}, d, ws}, fs, max, t),
        q => K.If(Told, K.is_some(x), q,
          q => K.On(Told, Lw.Arg.down(q, vs, args, u, x, i, down), q => +down2 =>
          K.If(Told, U32.is_eq(down2, 2), q,
            q => Search.at(q, Go.ways{G.Goal{vs, gt, args, new}, d, ws}, fs, max, t),
            q => K.On(Told, K.Q.app(q, u, f, x), q => +f2 =>
            Tick.call(rest, q, f2, Con{x, es}, later, b2, down2, U32.inc(i), G.Goal{vs, gt, args, new}, d, ws, fs, max, t)))),
          q => K.On(Told, K.Q.inst(q, a, es), q => +ty =>
          K.On(Told, Wy.Is.claim(64n, q, ty, new), q => +claim =>
          K.On(Told, K.Q.weak(q, ty), q => +wt =>
          # a value of data that the goal does not give is a meta variable, for the premises after it to say
          K.If(Told, Bool.and(Bool.or(S.Ref.is(wt, S.K.SIG()), S.Ref.is(wt, S.K.ENU())), Bool.and(Bool.and(U32.is_eq(down, 1), U32.is_lt(i, NOMV())), U32.is_lt(Mv.count(es), 8))), q,
            q => +mv = MV.at(Mv.count(es))
            K.On(Told, K.Q.app(q, u, f, mv), q => +f2 =>
            Tick.call(rest, q, f2, Con{mv, es}, later, b2, down, U32.inc(i), G.Goal{vs, gt, args, new}, d, ws, fs, max, t)),
          # the way with a guess takes data from the context only: to build a value of data is what the way with
          # meta variables leaves to the premises
          q => K.If(Told, Bool.and(U32.is_eq(claim, 1), Bool.not(Bool.and(U32.is_le(NOMV(), i), Bool.or(S.Ref.is(wt, S.K.SIG()), S.Ref.is(wt, S.K.ENU()))))), q,
            q => +has = Has.mv(es)
            Uni.on(Told, Mv.of(q, has, ty), q => +eq => +bs =>
            K.If(Told, eq, q,
              q => Bound.on(Told, Mv.apply(bs, q, f, es), q => +f1 => +es1 =>
              K.On(Told, K.Q.app(q, u, f1, S.RFL()), q => +f2 =>
              Tick.call(rest, q, f2, Con{S.RFL(), es1}, later, b2, down, U32.inc(i), G.Goal{vs, gt, args, new}, d, ws, fs, max, t))),
              q => Hyp.on(Told, K.If(Hyp, has, q, q => Hyp.of(vs, q, ty), q => Hyp{q, 0, Nil{}}), q => +v => +hs =>
              K.If(Told, K.is_some(v), q,
                q => Bound.on(Told, Mv.apply(hs, q, f, es), q => +f1 => +es1 =>
                K.On(Told, K.Q.app(q, u, f1, v), q => +f2 =>
                Tick.call(rest, q, f2, Con{v, es1}, later, b2, down, U32.inc(i), G.Goal{vs, gt, args, new}, d, ws, fs, max, t))),
                # a premise with a meta variable that no hypothesis gives is put off, for the premises after it to say it
                q => K.If(Told, Bool.and(has, U32.is_lt(Mv.count(es), 8)), q,
                  q => +pm = MV.at(Mv.count(es))
                  K.On(Told, K.Q.app(q, u, f, pm), q => +f2 =>
                  Tick.call(rest, q, f2, Con{pm, es}, Con{pm, Con{a, Con{U32.from_nat(List.length(&2, U32, es)), later}}}, b2, down, U32.inc(i), G.Goal{vs, gt, args, new}, d, ws, fs, max, t)),
                  q => K.On(Told, K.Q.get(q, K.Reg.price()), q => +price =>
                  Search.at(q, Go.enter{G.Goal{vs, ty, args, new}, U32.sub(d, U32.min(d, price))}, Con{Frame.call{f, es, later, b2, rest, down, i, u, G.Goal{vs, gt, args, new}, d, ws}, fs}, max, t))))))),
            q => K.On(Told, Lw.Fact(q, vs, new, ty), q => +y0 =>
            +y = Tick.call.mv(Bool.and(U32.is_zero(y0), Bool.and(U32.is_eq(down, 1), U32.is_lt(i, NOMV()))), es, y0)
            K.On(Told, Lw.Arg.down(q, vs, args, u, y, i, down), q => +down2 =>
            K.If(Told, Bool.or(U32.is_zero(y), U32.is_eq(down2, 2)), q,
              q => Search.at(q, Go.ways{G.Goal{vs, gt, args, new}, d, ws}, fs, max, t),
              q => K.On(Told, K.Q.app(q, u, f, y), q => +f2 =>
              Tick.call(rest, q, f2, Con{y, es}, later, b2, down2, U32.inc(i), G.Goal{vs, gt, args, new}, d, ws, fs, max, t)))))))))))))

# the parts of the pair with the first part a, or with one that is still to find
def Tick.make(q: K.Q, +lab: U32, +g: G.Goal, +d: U32, +ws: List<&2, Wy.Way>, +fs: List<&2, Frame>, +max: U32, +t: U32) -> Told:
  match g:
    case G.Goal{+vs, +gt, +args, +new}:
      K.On(Told, K.Q.weak(q, gt), q => +w =>
      K.Row(Told, q, w, q => +u => +a => +b => _ =>
      +e = Bool.pick(U32, List.is_empty(&2, Wy.Way, ws), d, U32.sub(d, 1))
      K.If(Told, U32.is_zero(lab), q,
        q => K.On(Told, Wy.Is.claim(64n, q, a, new), q => +claim =>
        +e2 = Bool.pick(U32, U32.is_eq(claim, 1), e, U32.sub(e, 1))
        Search.at(q, Go.enter{G.Goal{vs, a, args, new}, e2}, Con{Frame.first{u, b, G.Goal{vs, gt, args, new}, e, ws}, fs}, max, t)),
        q => K.On(Told, K.Q.inst(q, b, Con{S.Ref.lab(lab), Nil{}}), q => +f =>
        Search.at(q, Go.enter{G.Goal{vs, f, args, new}, e}, Con{Frame.second{u, S.Ref.lab(lab), G.Goal{vs, gt, args, new}, d, ws}, fs}, max, t)))))

# the second part, whose type is b under a binder for the first one, a
def Tick.second(q: K.Q, +u: U32, +a: U32, +b: U32, +g: G.Goal, +d: U32, +ws: List<&2, Wy.Way>, +fs: List<&2, Frame>, +max: U32, +t: U32) -> Told:
  match g:
    case G.Goal{+vs, +gt, +args, +new}:
      K.On(Told, K.Q.inst(q, b, Con{a, Nil{}}), q => +r =>
      Search.at(q, Go.enter{G.Goal{vs, r, args, new}, d}, Con{Frame.second{u, a, G.Goal{vs, gt, args, new}, d, ws}, fs}, max, t))

# the search with all laws, from the start
def Second(q: K.Q, +t: U32) -> Told:
  Search.at(K.Q.set(K.Q.set(q, K.Reg.deep(), 0), K.Reg.first(), 0), Start(t, 0), Nil{}, 0, t)

# one move
def Tick(x: Search) -> Told:
  match x:
    case Search{q, Go.enter{+g, +d}, +fs, +max, +t}:
      Tick.enter(q, g, d, fs, max, t)
    case Search{q, Go.ways{+g, +d, Nil{}}, +fs, +max, +t}:
      Tick.waits(q, g, d, fs, max, t)
    case Search{q, Go.ways{+g, +d, Con{Wy.Way.rule{+e, +b, +ts, +self}, +ws}}, +fs, +max, +t}:
      Tick.call(ts, q, e, Nil{}, Nil{}, b, U32.sub(1, U32.and(self, 1)), Bool.pick(U32, U32.is_lt(1, self), U32.inc(NOMV()), 1), g, d, ws, fs, max, t)
    case Search{q, Go.ways{+g, +d, Con{Wy.Way.make{+lab}, +ws}}, +fs, +max, +t}:
      Tick.make(q, lab, g, d, ws, fs, max, t)
    case Search{q, Go.split{+g, +d, Nil{}}, +fs, +max, +t}:
      Search.at(q, Go.fail{}, fs, max, t)
    case Search{q, Go.split{+g, +d, Con{+x, +rest}}, +fs, +max, +t}:
      Tick.split(q, g, d, x, rest, fs, max, t)
    case Search{q, Go.give{+b}, Nil{}, +max, +t}:
      Told{Search{q, Go.fail{}, Nil{}, max, t}, 1, b}
    case Search{q, Go.give{+b}, Con{Frame.lam{+v}, +fs}, +max, +t}:
      K.On(Told, K.Q.abst(q, G.V.quan(v), b, G.V.term(v)), q => +r =>
      Search.at(q, Go.give{r}, fs, max, t))
    case Search{q, Go.give{+b}, Con{Frame.split{+v, +ds, +arm, Nil{}, +made, _, _, _}, +fs}, +max, +t}:
      K.On(Told, G.Arm.wrap(q, arm, b), q => +r =>
      K.On(Told, G.Split.body(q, v, ds, Con{G.Made{Arm.label(arm), r}, made}), q => +r2 =>
      Search.at(q, Go.give{r2}, fs, max, t)))
    case Search{q, Go.give{+b}, Con{Frame.split{+v, +ds, +arm, Con{+next, +left}, +made, +g, +d, +others}, +fs}, +max, +t}:
      K.On(Told, G.Arm.wrap(q, arm, b), q => +r =>
      Search.at(q, Go.enter{Arm.goal(next), U32.sub(d, 1)}, Con{Frame.split{v, ds, next, left, Con{G.Made{Arm.label(arm), r}, made}, g, d, others}, fs}, max, t))
    case Search{q, Go.give{+a}, Con{Frame.call{+f, +es, +later, +b, +ts, +down, +i, +u, +g, +d, +ws}, +fs}, +max, +t}:
      K.On(Told, Lw.Arg.down(q, Cs.Goal.vars(g), Goal.args(g), u, a, i, down), q => +down2 =>
      K.If(Told, U32.is_eq(down2, 2), q,
        q => Search.at(q, Go.ways{g, d, ws}, fs, max, t),
        q => K.On(Told, K.Q.app(q, u, f, a), q => +f2 =>
        Tick.call(ts, q, f2, Con{a, es}, later, b, down2, U32.inc(i), g, d, ws, fs, max, t))))
    case Search{q, Go.give{+a}, Con{Frame.first{+u, +b, +g, +d, +ws}, +fs}, +max, +t}:
      Tick.second(q, u, a, b, g, d, ws, fs, max, t)
    case Search{q, Go.give{+b}, Con{Frame.second{+u, +a, _, _, _}, +fs}, +max, +t}:
      K.On(Told, K.Q.tup(q, u, a, b), q => +r =>
      Search.at(q, Go.give{r}, fs, max, t))
    case Search{q, Go.fail{}, Con{Frame.call{_, _, _, _, _, _, _, _, +g, +d, +ws}, +fs}, +max, +t}:
      Search.at(q, Go.ways{g, d, ws}, fs, max, t)
    case Search{q, Go.give{+a}, Con{Frame.later{+f, +es, +m, +later, +g, +d, +ws}, +fs}, +max, +t}:
      K.On(Told, K.Q.swap(q, f, m, a), q => +f2 =>
      Tick.call(Nil{}, q, f2, Mv.swap(es, m, a), later, 0, 1, 0, g, d, ws, fs, max, t))
    case Search{q, Go.fail{}, Con{Frame.later{_, _, _, _, +g, +d, +ws}, +fs}, +max, +t}:
      Search.at(q, Go.ways{g, d, ws}, fs, max, t)
    case Search{q, Go.fail{}, Con{Frame.first{_, _, +g, +d, +ws}, +fs}, +max, +t}:
      Search.at(q, Go.ways{g, d, ws}, fs, max, t)
    case Search{q, Go.fail{}, Con{Frame.second{_, _, +g, +d, +ws}, +fs}, +max, +t}:
      Search.at(q, Go.ways{g, d, ws}, fs, max, t)
    case Search{q, Go.fail{}, Con{Frame.lam{_}, +fs}, +max, +t}:
      Search.at(q, Go.fail{}, fs, max, t)
    case Search{q, Go.fail{}, Con{Frame.split{_, _, _, _, _, +g, +d, +others}, +fs}, +max, +t}:
      Search.at(q, Go.split{g, d, others}, fs, max, t)
    case Search{q, Go.fail{}, Nil{}, +max, +t}:
      K.On(Told, K.Q.get(q, K.Reg.deep()), q => +deep =>
      K.On(Told, K.Q.get(q, K.Reg.first()), q => +first =>
      K.If(Told, Bool.and(U32.is_eq(first, 1), Bool.or(U32.is_zero(deep), U32.is_le(FIRST(), max))), q,
        q => Second(q, t),
        q => K.If(Told, Bool.or(U32.is_zero(deep), U32.is_le(DEPTH(), max)), q,
          q => Told{Search{q, Go.fail{}, Nil{}, max, t}, 2, 0},
          q => Search.at(K.Q.set(q, K.Reg.deep(), 0), Start(t, U32.inc(max)), Nil{}, U32.inc(max), t)))))

# after a move in which the steps ended, all that it says may be wrong: the search stands where it was before the move
def Tick.whole(x: Told, go: Go, fs: List<&2, Frame>, d: U32, +had: U32) -> Told:
  match x:
    case Told{Search{q, +go2, +fs2, +d2, +t}, +says, +b}:
      K.On(Told, K.Q.left(q), q => +left =>
      K.If(Told, U32.is_zero(left), q,
        q => Told{Search{q, go, fs, d, t}, 0, 0},
        q => K.On(Told, K.Q.get(q, K.Reg.first()), q => +first =>
        K.If(Told, Bool.or(U32.is_zero(first), U32.is_eq(says, 1)), q,
          q => Told{Search{q, go2, fs2, d2, t}, says, b},
          q => K.On(Told, K.Q.get(q, K.Reg.took()), q => +took =>
          K.On(Told, K.Q.get(q, K.Reg.pass()), q => +pass =>
          +now = U32.add(took, U32.sub(had, left))
          K.If(Told, U32.is_lt(now, pass), q,
            q => Told{Search{K.Q.set(q, K.Reg.took(), now), go2, fs2, d2, t}, says, b},
            q => Second(q, t))))))))

# at most n moves
def Search.go(n: Nat, x: Told) -> Told:
  match n x:
    case 0n x:
      x
    case 1n++p Told{Search{q, +go, +fs, +d, +t}, 0, b}:
      K.On(Told, K.Q.left(q), q => +left =>
      K.If(Told, U32.is_zero(left), q,
        q => Told{Search{q, go, fs, d, t}, 0, b},
        q => Search.go(p, Tick.whole(Tick(Search{q, go, fs, d, t}), go, fs, d, left))))
    case 1n+_ x:
      x

# a search without its store
type Rest is Data:
  Rest{go: Go, fs: List<&2, Frame>, d: U32, t: U32}

def Rest.with(x: Rest, q: K.Q) -> Search:
  match x:
    case Rest{go, fs, d, t}:
      Search{q, go, fs, d, t}

# goes on until the store has no steps left, or there is a proposal
def Search.run(x: Search) -> Told:
  match x:
    case Search{q, go, fs, d, t}:
      Search.go(1000000n, Search.at(q, go, fs, d, t))

# what the first pass knows of the hole
def Self.set(q: K.Q, +t: U32) -> K.Q:
  Lw.Under.on(K.Q, Lw.Under.eql(q, t), q => +c => +n =>
  K.If(K.Q, Bool.not(S.Ref.is(c, S.K.EQL())), q,
    q => K.Q.set(q, K.Reg.self(), 0),
    q => K.Row(K.Q, q, c, q => _ => +a => +b => _ =>
    K.On(K.Q, Lw.Side.norm(q, a, n), q => +x =>
    K.On(K.Q, Lw.Side.norm(q, b, n), q => +y =>
    K.Q.set(K.Q.set(K.Q.set(K.Q.set(q, K.Reg.self(), c), U32.add(K.Reg.self(), 1), n), U32.add(K.Reg.self(), 2), x), U32.add(K.Reg.self(), 3), y))))))

# the search for a body of the def k, which is of the place place and has the type t
def Search.new(q: K.Q, +k: U32, +place: U32, +t: U32) -> Search:
  Search{K.Q.set(K.Q.set(K.Q.set(K.Q.set(K.Q.set(Self.set(q, t), K.Reg.took(), 0), K.Reg.root(), k), K.Reg.place(), place), K.Reg.deep(), 0), K.Reg.first(), 1), Start(t, 0), Nil{}, 0, t}
