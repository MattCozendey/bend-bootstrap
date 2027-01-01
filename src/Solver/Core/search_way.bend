import Base
import ./store.bend as S
import ./search_kit.bend as K
import ./search_goal.bend as G
import ./search_law.bend as Lw
import ./search_class.bend as Cl
import ./search_close.bend as Cs
import ../../Shared/ctrl.bend as Ct
import ./rest.bend as Y

# Search: ways to build a goal
# ============================
#
# A goal that no equation closes can be the end of a law, or of a hypothesis: then what its premises say is what is left
# to prove. And a goal that is a type with constructors can be built from one. Each such way is a value, and the machine
# (search_run.bend) goes on with it. Nothing here is trusted (search_kit.bend).

# rule: the term e of the type t, on the arguments ts, the first one first: 0 is one that is not known. self: 1 for the
# hole, and 2 more when the arguments that are not known get no meta variables. make: the constructor lab, or 0 for a pair
type Way is Data:
  Way.rule{e: U32, t: U32, ts: List<&2, U32>, self: U32}
  Way.make{lab: U32}

type Ways is Type:
  Ways{q: K.Q, ws: List<&2, Way>}

def Ways.on(-R: Type, x: Ways, k: K.Q -> List<&2, Way> -> R) -> R:
  match x:
    case Ways{q, ws}:
      k(q, ws)

# What a type says
# ----------------

# whether the type t says something, so that any value of it is as good as another one: an equation, a type with no value
# or one value, a predicate that waits for a variable, a function or a pair with one of these. l: the level of the next
# variable
def Is.claim(n: Nat, q: K.Q, +t: U32, +l: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.On(K.Q & U32, K.Q.left(q), q => +left =>
      K.If(K.Q & U32, U32.is_zero(left), q,
        q => (q, 0),
        q => K.On(K.Q & U32, K.Q.weak(K.Q.tick(q), t), q => +w =>
        K.On(K.Q & U32, G.Is.unit(q, w), q => +unit =>
        K.If(K.Q & U32, Bool.or(U32.is_eq(unit, 1), Bool.or(U32.is_eq(w, S.EMPTY()), Bool.or(S.Ref.is(w, S.K.EQL()), K.is_call(w)))), q,
          q => (q, 1),
          q => K.If(K.Q & U32, S.Ref.is(w, S.K.ALL()), q,
            q => K.Row(K.Q & U32, q, w, q => _ => _ => +b => _ =>
            K.On(K.Q & U32, K.Q.inst(q, b, Con{S.Ref.free(l), Nil{}}), q => +r =>
            Is.claim(p, q, r, U32.inc(l)))),
            q => K.If(K.Q & U32, Bool.not(S.Ref.is(w, S.K.SIG())), q,
              q => (q, 0),
              q => K.Row(K.Q & U32, q, w, q => _ => +a => +b => _ =>
              K.On(K.Q & U32, K.Q.weak(q, a), q => +e =>
              K.If(K.Q & U32, S.Ref.is(e, S.K.ENU()), q,
                q => K.If(K.Q & U32, U32.is_zero(S.Ref.at(e)), q,
                  q => (q, 1),
                  q => K.Row(K.Q & U32, q, e, q => _ => +lab => +rest => _ =>
                  K.If(K.Q & U32, K.is_some(S.Ref.at(rest)), q,
                    q => (q, 0),
                    q => K.On(K.Q & U32, K.Q.inst(q, b, Con{S.Ref.lab(lab), Nil{}}), q => +f =>
                    Is.claim(p, q, f, l))))),
                q => K.On(K.Q & U32, Is.claim(p, q, a, l), q => +one =>
                K.If(K.Q & U32, U32.is_eq(one, 1), q,
                  q => (q, 1),
                  q => K.On(K.Q & U32, K.Q.inst(q, b, Con{S.Ref.free(l), Nil{}}), q => +r =>
                  Is.claim(p, q, r, U32.inc(l)))))))))))))))

# whether the type t ends in a type of types: then its values are types, and no search is for these
def Is.kind(n: Nat, q: K.Q, +t: U32, +l: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 1)
    case 1n+p:
      K.On(K.Q & U32, K.Q.weak(q, t), q => +w =>
      K.If(K.Q & U32, Bool.not(S.Ref.is(w, S.K.ALL())), q,
        q => (q, Bool.pick(U32, S.Ref.is(w, S.K.TYP()), 1, 0)),
        q => K.Row(K.Q & U32, q, w, q => _ => _ => +b => _ =>
        K.On(K.Q & U32, K.Q.inst(q, b, Con{S.Ref.free(l), Nil{}}), q => +r =>
        Is.kind(p, q, r, U32.inc(l))))))

# Rules
# -----

# how many of the terms are not known
def Terms.open(ts: List<&2, U32>) -> U32:
  match ts:
    case Nil{}:
      0
    case Con{t, rest}:
      U32.add(Bool.pick(U32, U32.is_zero(t), 1, 0), Terms.open(rest))

def Way.open(w: Way) -> U32:
  match w:
    case Way.rule{_, _, ts, _}:
      Terms.open(ts)
    case Way.make{_}:
      0

# w before the ways with fewer terms that are not known, so that the best one comes last. n: how many it has
def Way.put.go(ws: List<&2, Way>, here: Bool, +w: Way, +n: U32) -> List<&2, Way>:
  match ws here:
    case ws True{}: Con{w, ws}
    case Nil{} False{}: Con{w, Nil{}}
    case Con{+v, Nil{}} False{}: Con{v, Con{w, Nil{}}}
    case Con{+v, Con{+v2, +rest2}} False{}: Con{v, Way.put.go(Con{v2, rest2}, U32.is_le(Way.open(v2), n), w, n)}

def Way.put(ws: List<&2, Way>, +w: Way, +n: U32) -> List<&2, Way>:
  match ws:
    case Nil{}: Con{w, Nil{}}
    case Con{+v, +rest}: Way.put.go(Con{v, rest}, U32.is_le(Way.open(v), n), w, n)

def Rule.put.mv(skip: Bool, +mv: List<&2, Way>, +e: U32, +t: U32, +rts: List<&2, U32>, +self: U32, +open: U32) -> List<&2, Way>:
  match skip:
    case True{}: mv
    case False{}: Way.put(mv, Way.rule{e, t, rts, U32.add(self, 2)}, open)

def Rule.put(ws: List<&2, List<&2, U32>>, q: K.Q, +e: U32, +t: U32, +self: U32, +out: List<&2, Way>) -> Ways:
  match ws:
    case Nil{}:
      Ways{q, out}
    case Con{+w, rest}:
      G.Terms.on(Ways, Cs.Way.terms(w, q), q => +ts =>
      +open = Terms.open(ts)
      +rts = List.reverse(&2, U32, ts)
      +w: Way = Way.rule{e, t, rts, self}
      # a rule with arguments that the goal does not give comes twice: with meta variables, and with a guess from the
      # context for each one (self + 2)
      +mv: List<&2, Way> = Way.put(out, w, open)
      Rule.put(rest, q, e, t, self, Rule.put.mv(Bool.or(U32.is_zero(open), U32.is_eq(self, 1)), mv, e, t, rts, self, open)))

# the term e of the type t, whose end under n binders is c, for the goal of the node x; or of the nodes x and y, for an
# equation. out: the ways before, the best one last
def Rule.ways(q: K.Q, +e: U32, +t: U32, +c: U32, +n: U32, +self: U32, +x: U32, +y: U32, +out: List<&2, Way>) -> Ways:
  +none: List<&2, List<&2, U32>> = Con{List.replicate(U32, U32.to_nat(n), 0), Nil{}}
  K.If(Ways, U32.is_zero(y), q,
    q => Lw.Ways.on(Ways, Lw.Match(4096n, q, Lw.Work.at{c, x}, none), q => +ws =>
    Rule.put(ws, q, e, t, self, out)),
    q => K.If(Ways, Bool.not(S.Ref.is(c, S.K.EQL())), q,
      q => Ways{q, out},
      q => K.Row(Ways, q, c, q => _ => +a => +b => _ =>
      Lw.Ways.on(Ways, Lw.Match(4096n, q, Lw.Work.at{a, x}, none), q => +ws =>
      Lw.Ways.on(Ways, Lw.Match(4096n, q, Lw.Work.at{b, y}, ws), q => +ws =>
      Rule.put(ws, q, e, t, self, out))))))

def Way.seen.go(ws: List<&2, Way>, hit: Bool, +e: U32) -> Bool:
  match ws hit:
    case _ True{}: True{}
    case Nil{} False{}: False{}
    case Con{Way.rule{+f, _, _, _}, rest} False{}: Way.seen.go(rest, U32.is_eq(f, e), e)
    case Con{_, rest} False{}: Way.seen.go(rest, False{}, e)

def Way.seen(ws: List<&2, Way>, +e: U32) -> Bool:
  Way.seen.go(ws, False{}, e)

def Chain.skip(skip: Bool, +out: List<&2, Way>, +k: U32) -> Bool:
  match skip:
    case True{}: True{}
    case False{}: Way.seen(out, S.Ref.ref(k))

# the laws of the entry i and those after it, the ones that end as the goal does
def Chain(n: Nat, q: K.Q, +i: U32, +root: U32, +place: U32, +x: U32, +y: U32, +most: U32, +out: List<&2, Way>) -> Ways:
  match n:
    case 0n:
      Ways{q, out}
    case 1n++p:
      K.On(Ways, K.Q.left(q), q => +left =>
      +full = U32.is_le(most, U32.from_nat(List.length(&2, Way, out)))
      K.If(Ways, Bool.or(full, Bool.or(U32.is_zero(i), U32.is_zero(left))), q,
        q => Ways{q, out},
        q => K.On(Ways, K.Q.get(K.Q.tick(q), Lw.Entry(i, 2)), q => +next =>
        K.On(Ways, K.Q.get(q, Lw.Entry(i, 4)), q => +at =>
        K.On(Ways, K.Q.get(q, Lw.Entry(i, 0)), q => +k =>
        K.On(Ways, K.Q.get(q, Lw.Entry(i, 1)), q => +c =>
        K.On(Ways, K.Q.get(q, Lw.Entry(i, 3)), q => +n =>
        K.On(Ways, K.Q.get(q, Lw.Entry(i, 5)), q => +side =>
        # each law once, by any entry: a side as it stands or evaluated, or a premise of a law whose end says what a
        # variable is
        K.On(Ways, Lw.End.first(q, c), q => +first =>
        K.If(Ways, Chain.skip(Bool.or(U32.is_lt(place, at), Bool.and(U32.is_zero(y), S.Ref.is(c, S.K.EQL()))), out, k), q,
          q => Chain(p, q, next, root, place, x, y, most, out),
          q => K.Type.of(Ways, q, k, q => +t =>
          Ways.on(Ways, Rule.ways(q, S.Ref.ref(k), t, c, n, Bool.pick(U32, U32.is_eq(k, root), 1, 0), x, y, out), q => +out =>
          Chain(p, q, next, root, place, x, y, most, out)))))))))))))

# the functions of the context
def Hyps(vs: List<&2, G.V>, q: K.Q, +x: U32, +y: U32, +out: List<&2, Way>) -> Ways:
  match vs:
    case Nil{}:
      Ways{q, out}
    case Con{G.V{+v, +t, +u, _, _}, +rest}:
      K.If(Ways, Bool.or(U32.is_zero(u), Bool.not(S.Ref.is(t, S.K.ALL()))), q,
        q => Hyps(rest, q, x, y, out),
        q => Lw.Under.on(Ways, Lw.Under.of(1024n, q, t, 0), q => +c => +n =>
        Ways.on(Ways, Rule.ways(q, v, t, c, n, 0, x, y, out), q => +out =>
        Hyps(rest, q, x, y, out))))

# the laws under the head h, after out
def Rules.head(q: K.Q, +h: U32, +x: U32, +y: U32, +out: List<&2, Way>) -> Ways:
  K.If(Ways, U32.is_zero(h), q,
    q => Ways{q, out},
    q => K.On(Ways, K.Q.get(q, K.Reg.root()), q => +root =>
    K.On(Ways, K.Q.get(q, K.Reg.place()), q => +place =>
    K.On(Ways, K.Q.get(q, U32.add(262144, h)), q => +i =>
    K.On(Ways, K.Q.get(q, K.Reg.ways()), q => +most =>
    Chain(4096n, q, i, root, place, x, y, most, out))))))

def Is.in.go(hs: List<&2, U32>, hit: Bool, +h: U32) -> Bool:
  match hs hit:
    case _ True{}: True{}
    case Nil{} False{}: False{}
    case Con{+g, rest} False{}: Is.in.go(rest, U32.is_eq(g, h), h)

def Is.in(hs: List<&2, U32>, +h: U32) -> Bool:
  Is.in.go(hs, False{}, h)

def Heads.add.if(zero: Bool, +hs: List<&2, U32>, +h: U32) -> List<&2, U32>:
  match zero:
    case True{}: hs
    case False{}: Bool.pick(List<&2, U32>, Is.in(hs, h), hs, Con{h, hs})

# the heads of the term t, as it stands and evaluated, that are not in hs
def Heads.of(q: K.Q, +t: U32, +hs: List<&2, U32>) -> G.Terms:
  K.If(G.Terms, U32.is_zero(t), q,
    q => G.Terms{q, hs},
    q => K.On(G.Terms, Lw.Head(1024n, q, t), q => +h =>
    K.On(G.Terms, K.Q.norm(q, t), q => +v =>
    K.On(G.Terms, Lw.Head(1024n, q, v), q => +g =>
    +hs2 = Heads.add.if(U32.is_zero(h), hs, h)
    G.Terms{q, Heads.add.if(U32.is_zero(g), hs2, g)}))))

def Rules.heads(hs: List<&2, U32>, q: K.Q, +x: U32, +y: U32, +out: List<&2, Way>) -> Ways:
  match hs:
    case Nil{}:
      Ways{q, out}
    case Con{+h, rest}:
      Ways.on(Ways, Rules.head(q, h, x, y, out), q => +out =>
      Rules.heads(rest, q, x, y, out))

# side, other: the sides of the goal, or its type and 0. The laws come by the heads of both sides, as they stand and
# evaluated
def Rules(q: K.Q, +vs: List<&2, G.V>, +x: U32, +y: U32, +side: U32, +other: U32) -> Ways:
  Ways.on(Ways, Hyps(vs, q, x, y, Nil{}), q => +out =>
  G.Terms.on(Ways, Heads.of(q, side, Nil{}), q => +hs =>
  G.Terms.on(Ways, Heads.of(q, other, hs), q => +hs =>
  Rules.heads(List.reverse(&2, U32, hs), q, x, y, out))))

# Constructors
# ------------

def Makes(n: Nat, q: K.Q, +ks: U32) -> Ways:
  match n:
    case 0n:
      Ways{q, Nil{}}
    case 1n++p:
      K.If(Ways, U32.is_zero(S.Ref.at(ks)), q,
        q => Ways{q, Nil{}},
        q => K.Row(Ways, q, ks, q => _ => +j => +rest => _ =>
        Ways.on(Ways, Makes(p, q, rest), q => +ws =>
        Ways{q, Con{Way.make{j}, ws}})))

# w: the weak head of the goal
def Goal.makes(q: K.Q, +w: U32) -> Ways:
  K.If(Ways, Bool.not(S.Ref.is(w, S.K.SIG())), q,
    q => Ways{q, Nil{}},
    q => K.Row(Ways, q, w, q => _ => +a => _ => _ =>
    K.On(Ways, K.Q.weak(q, a), q => +e =>
    K.If(Ways, Bool.not(S.Ref.is(e, S.K.ENU())), q,
      q => Ways{q, Con{Way.make{0}, Nil{}}},
      q => Makes(256n, q, e)))))

# The ways for a goal
# -------------------

def Ways.one(ws: List<&2, Way>) -> Bool:
  match ws:
    case Con{_, Nil{}}:
      True{}
    case _:
      False{}

# with no depth left there is one constructor, when the type has no other: this loses nothing. w: the weak head of the
# type of the goal
def Goal.ways.of(q: K.Q, +g: G.Goal, +w: U32, +d: U32) -> Ways:
  match g:
    case G.Goal{+vs, +t, _, _}:
      Ways.on(Ways, Goal.makes(q, w), q => +ms =>
      K.If(Ways, U32.is_zero(d), q,
        q => Ways{q, Bool.pick(List<&2, Way>, Ways.one(ms), ms, Nil{})},
        q => q = Cl.Clear(q)
        K.If(Ways, S.Ref.is(w, S.K.EQL()), q,
          q => K.Row(Ways, q, w, q => _ => +a => +b => _ =>
          K.On(Ways, Cl.Put.deep(3n, q, a), q => +x =>
          K.On(Ways, Cl.Put.deep(3n, q, b), q => +y =>
          K.If(Ways, Bool.or(U32.is_zero(x), U32.is_zero(y)), q,
            q => Ways{q, Nil{}},
            q => Ways.on(Ways, Rules(q, vs, x, y, a, b), q => +rs =>
            Ways{q, List.reverse(&2, Way, rs)}))))),
          q => K.On(Ways, Cl.Put.deep(3n, q, t), q => +x =>
          K.If(Ways, U32.is_zero(x), q,
            q => Ways{q, ms},
            q => Ways.on(Ways, Rules(q, vs, x, 0, t, 0), q => +rs =>
            Ways{q, List.append(&2, Way, List.reverse(&2, Way, rs), ms)}))))))

def Goal.ways(q: K.Q, +g: G.Goal, +w: U32, +d: U32) -> Ways:
  K.On(Ways, K.Q.get(q, K.Reg.price()), q => +price =>
  Goal.ways.of(q, g, w, U32.sub(U32.max(U32.inc(d), price), price)))
