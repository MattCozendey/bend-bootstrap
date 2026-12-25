import Base
import ./store.bend as S
import ./read.bend as R
import ./search_kit.bend as K
import ./search_goal.bend as G
import ./search_law.bend as Lw
import ./search.bend as Sr

# Search: programs, in the store
# ==============================
#
# A body that is under way is a def with no body of its own for each part that is still to find: a hole. It takes the
# variables that are in reach there. The laws of the program are tried on small closed values, and a value that waits
# for a hole says which part comes next. Nothing here is trusted (search_kit.bend).

# Values
# ------

# the terms of the list, as long as there is room for them
def Terms.cap(n: Nat, ts: List<&2, U32>) -> List<&2, U32>:
  List.take(&2, U32, ts, n)

# how many values of a type there are at most
def VALUES() -> Nat:
  7n

# the labels of the list ks
def Labels.go(n: Nat, q: K.Q, +ks: U32) -> G.Terms:
  match n:
    case 0n:
      G.Terms{q, Nil{}}
    case 1n+p:
      K.If(G.Terms, U32.is_zero(S.Ref.at(ks)), q,
        q => G.Terms{q, Nil{}},
        q => K.Row(G.Terms, q, ks, q => _ => +j => +rest => _ =>
        G.Terms.on(G.Terms, Labels.go(p, q, rest), q => +more =>
        G.Terms{q, Con{S.Ref.lab(j), more}})))

# the pairs of a with each term of ys, before the terms acc
def Pairs.go(ys: List<&2, U32>, q: K.Q, +r: U32, +a: U32, +acc: List<&2, U32>) -> G.Terms:
  match ys:
    case Nil{}:
      G.Terms{q, acc}
    case Con{y, rest}:
      K.On(G.Terms, K.Q.tup(q, r, a, y), q => +p =>
      Pairs.go(rest, q, r, a, Con{p, acc}))

# one of each list by turns
def Terms.mix(n: Nat, a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  match n a:
    case 0n a:
      a
    case 1n+_ Nil{}:
      b
    case 1n+p Con{x, rest}:
      Con{x, Terms.mix(p, b, rest)}

# λ for each term, which speaks of no argument
def Consts.go(ts: List<&2, U32>, q: K.Q, +u: U32) -> G.Terms:
  match ts:
    case Nil{}:
      G.Terms{q, Nil{}}
    case Con{t, rest}:
      K.On(G.Terms, K.Q.lam(q, u, t), q => +r =>
      G.Terms.on(G.Terms, Consts.go(rest, q, u), q => +more =>
      G.Terms{q, Con{r, more}}))

# what is to list: the values of the type t, or the pairs of each term of xs with the values of its type b
type Want is Data:
  Want.type{t: U32}
  Want.pairs{r: U32, b: U32, xs: List<&2, U32>}

# small closed values, the smaller ones first. n: how deep a value may be, and at most so many. nat: a type for a
# variable that is one
def Values(n: Nat, q: K.Q, w: Want, +nat: U32) -> G.Terms:
  match n w:
    case 0n _:
      G.Terms{q, Nil{}}
    case 1n++p Want.type{+t}:
      K.On(G.Terms, K.Q.weak(q, t), q => +h =>
      K.If(G.Terms, S.Ref.is(h, S.K.ENU()), q,
        q => G.Terms.on(G.Terms, Labels.go(VALUES(), q, S.Labels.list(h)), q => +ls =>
        G.Terms{q, ls}),
        q => K.If(G.Terms, S.Ref.is(h, S.K.SIG()), q,
          q => K.Row(G.Terms, q, h, q => +r => +a => +b => _ =>
          G.Terms.on(G.Terms, Values(p, q, Want.type{a}, nat), q => +xs =>
          G.Terms.on(G.Terms, Values(p, q, Want.pairs{S.Quan.of(r), b, xs}, nat), q => +ts =>
          G.Terms{q, Terms.cap(VALUES(), ts)}))),
          q => K.If(G.Terms, S.Ref.is(h, S.K.EQL()), q,
            q => K.Row(G.Terms, q, h, q => _ => +a => +b => _ =>
            K.On(G.Terms, K.Q.conv(q, 0, a, b), q => +same =>
            G.Terms{q, Bool.pick(List<&2, U32>, U32.is_eq(same, 1), Con{S.RFL(), Nil{}}, Nil{})})),
            q => K.If(G.Terms, S.Ref.is(h, S.K.ALL()), q,
              q => K.Row(G.Terms, q, h, q => +r => _ => +b => _ =>
              K.If(G.Terms, Bool.not(S.Ref.is_closed(b)), q,
                q => G.Terms{q, Nil{}},
                q => G.Terms.on(G.Terms, Values(p, q, Want.type{b}, nat), q => +ts =>
                Consts.go(Terms.cap(2n, ts), q, S.Quan.of(r))))),
              q => G.Terms{q, Bool.pick(List<&2, U32>, S.Ref.is(h, S.K.TYP()), Con{nat, Nil{}}, Nil{})})))))
    case 1n++p Want.pairs{r, b, Nil{}}:
      G.Terms{q, Nil{}}
    case 1n++p Want.pairs{+r, +b, Con{+x, +rest}}:
      K.On(G.Terms, K.Q.inst(q, b, Con{x, Nil{}}), q => +t =>
      G.Terms.on(G.Terms, Values(p, q, Want.type{t}, nat), q => +ys =>
      G.Terms.on(G.Terms, Pairs.go(List.reverse(&2, U32, ys), q, r, x, Nil{}), q => +ps =>
      G.Terms.on(G.Terms, Values(p, q, Want.pairs{r, b, rest}, nat), q => +more =>
      G.Terms{q, Terms.mix(64n, ps, more)}))))

# Cases of a law
# --------------

# both sides of a law for some closed values
type Case is Data:
  Case{a: U32, b: U32}

type Cases is Type:
  Cases{q: K.Q, cs: List<&2, Case>}

def Cases.on(-R: Type, x: Cases, k: K.Q -> List<&2, Case> -> R) -> R:
  match x:
    case Cases{q, cs}:
      k(q, cs)

def List.at(xs: List<&2, U32>, +i: U32) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{x, rest}:
      Bool.pick(U32, U32.is_zero(i), x, List.at(rest, U32.sub(i, 1)))

# the case of the number m for the law type t. h: a number that says which values it has. 0n for a: there is none
def Case.of(n: Nat, q: K.Q, +t: U32, +h: U32, +nat: U32) -> Cases:
  match n:
    case 0n:
      Cases{q, Nil{}}
    case 1n+p:
      K.On(Cases, K.Q.weak(q, t), q => +w =>
      K.If(Cases, S.Ref.is(w, S.K.EQL()), q,
        q => K.Row(Cases, q, w, q => _ => +a => +b => _ =>
        Cases{q, Con{Case{a, b}, Nil{}}}),
        q => K.If(Cases, Bool.not(S.Ref.is(w, S.K.ALL())), q,
          q => Cases{q, Nil{}},
          q => K.Row(Cases, q, w, q => _ => +a => +b => _ =>
          G.Terms.on(Cases, Values(12n, q, Want.type{a}, nat), q => +vs =>
          +len = U32.from_nat(List.length(&2, U32, vs))
          K.If(Cases, U32.is_zero(len), q,
            q => Cases{q, Nil{}},
            q => K.On(Cases, K.Q.inst(q, b, Con{List.at(vs, U32.mod(U32.shrn(h, 8n), len)), Nil{}}), q => +b2 =>
            Case.of(p, q, b2, Bool.pick(U32, U32.is_zero(h), 0, U32.add(U32.mul(h, 1664525), 1013904223)), nat))))))))

def Case.has(cs: List<&2, Case>, +a: U32, +b: U32) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{Case{x, y}, rest}:
      Bool.or(Bool.and(U32.is_eq(a, x), U32.is_eq(b, y)), Case.has(rest, a, b))

def Case.add(new: List<&2, Case>, +cs: List<&2, Case>) -> List<&2, Case>:
  match new:
    case Con{Case{+a, +b}, _}:
      Bool.pick(List<&2, Case>, Case.has(cs, a, b), cs, Con{Case{a, b}, cs})
    case Nil{}:
      cs

# the cases of the numbers from m on, until there are most of them; the last one first
def Cases.of(n: Nat, q: K.Q, +t: U32, +m: U32, +most: U32, +nat: U32, +cs: List<&2, Case>) -> Cases:
  match n:
    case 0n:
      Cases{q, cs}
    case 1n+p:
      K.On(Cases, K.Q.left(q), q => +left =>
      K.If(Cases, Bool.or(U32.is_zero(left), U32.is_le(most, U32.from_nat(List.length(&2, Case, cs)))), q,
        q => Cases{q, cs},
        q => Cases.on(Cases, Case.of(32n, q, t, U32.mul(m, 2654435769), nat), q => +c =>
        Cases.of(p, q, t, U32.inc(m), most, nat, Case.add(c, cs)))))

# Trying a case
# -------------

# what two sides say: 0 they are the same, 1 they never are, 2 nothing, or else the hole that comes next
def Says.join(+a: U32, +b: U32) -> U32:
  Bool.pick(U32, Bool.or(U32.is_eq(a, 1), U32.is_eq(b, 1)), 1, Bool.pick(U32, U32.is_lt(2, a), a, Bool.pick(U32, U32.is_lt(2, b), b, U32.max(a, b))))

# whether a value is made by a constructor
def Is.made(+t: U32) -> Bool:
  Bool.or(S.Ref.is_pair(t), S.Ref.is(t, S.K.LAB()))

# the hole that the value t, which is no constructor, waits for; 2 when there is none
def Side.waits(q: K.Q, +t: U32) -> K.Q & U32:
  K.If(K.Q & U32, Is.made(t), q,
    q => (q, 2),
    q => K.On(K.Q & U32, Sr.Wait.go(4096n, q, Sr.Wait.term{t}), q => +w =>
    (q, Bool.pick(U32, S.Ref.is(w, S.K.REF()), w, 2))))

def Sides(n: Nat, q: K.Q, +a: U32, +b: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 2)
    case 1n++p:
      K.On(K.Q & U32, K.Q.weak(K.Q.tick(q), a), q => +x =>
      K.On(K.Q & U32, K.Q.weak(q, b), q => +y =>
      K.On(K.Q & U32, K.Q.left(q), q => +left =>
      K.If(K.Q & U32, U32.is_zero(left), q,
        q => (q, 2),
        q => K.If(K.Q & U32, U32.is_eq(x, y), q,
          q => (q, 0),
          q => K.If(K.Q & U32, Bool.not(Bool.and(Is.made(x), Is.made(y))), q,
            q => K.On(K.Q & U32, Side.waits(q, x), q => +v =>
            K.On(K.Q & U32, Side.waits(q, y), q => +w =>
            K.If(K.Q & U32, U32.is_lt(2, Says.join(v, w)), q,
              q => (q, Says.join(v, w)),
              q => K.On(K.Q & U32, K.Q.conv(q, 0, x, y), q => +same =>
              (q, Bool.pick(U32, U32.is_eq(same, 1), 0, 2)))))),
            q => K.If(K.Q & U32, Bool.not(Bool.and(S.Ref.is_pair(x), S.Ref.is_pair(y))), q,
              q => (q, 1),
              q => K.Parts(K.Q & U32, q, x, q => _ => +a1 => +b1 =>
              K.Parts(K.Q & U32, q, y, q => _ => +a2 => +b2 =>
              K.On(K.Q & U32, Sides(p, q, a1, a2), q => +one =>
              K.If(K.Q & U32, U32.is_eq(one, 1), q,
                q => (q, 1),
                q => K.On(K.Q & U32, Sides(p, q, b1, b2), q => +two =>
                (q, Says.join(one, two))))))))))))))

# what two sides say, and 1 more
def Sides.one(q: K.Q, a: U32, b: U32) -> K.Q & U32:
  K.On(K.Q & U32, Sides(64n, q, a, b), q => +says =>
  (q, U32.inc(says)))

# all cases: 1 when one of them never holds. most: the steps for one case
def Cases.say(cs: List<&2, Case>, q: K.Q, +most: U32, +says: U32) -> K.Q & U32:
  match cs:
    case Nil{}:
      (q, says)
    case Con{Case{+a, +b}, +rest}:
      K.On(K.Q & U32, K.Q.left(q), q => +left =>
      K.If(K.Q & U32, U32.is_zero(left), q,
        q => (q, 2),
        q => K.On(K.Q & U32, K.Within(q, most, q => Sides.one(q, a, b)), q => +one =>
        K.If(K.Q & U32, U32.is_eq(one, 2), q,
          q => (q, 1),
          q => Cases.say(rest, q, most, Says.join(says, Bool.pick(U32, U32.is_zero(one), 2, U32.sub(one, 1))))))))

# Moves
# -----
#
# A move gives a hole a body, with new holes in it. A hole is a def whose type is the one of its body under all the
# variables that are in reach.

# x: a variable. con: the constructor of the number i. lab: a label. rfl: {==}. split: the cases of a variable. rec: the
# program itself, with a part of its argument in the place i. call: the def of the name k
type Move is Data:
  Move.x{v: U32}
  Move.con{i: U32}
  Move.lab{k: U32}
  Move.split{v: U32}
  Move.rec{i: U32, v: U32}
  Move.call{k: U32}

# a new hole: its type, and what is known of the variables that it takes, the last one first (Mark.of)
type New is Data:
  New{t: U32, marks: List<&2, U32>, deep: Bool}

# a body for a hole and its new holes, the last one first
type Made is Type:
  Made{q: K.Q, b: U32, news: List<&2, New>, next: U32}

def Made.on(-R: Type, x: Made, k: K.Q -> U32 -> List<&2, New> -> U32 -> R) -> R:
  match x:
    case Made{q, b, news, next}:
      k(q, b, news, next)

# of which argument of the program a variable is a part, or that it is one
def Mark.of(v: G.V) -> U32:
  match v:
    case G.V{_, _, _, org, sub}:
      U32.add(U32.mul(org, 2), sub)

def Marks.of(vs: List<&2, G.V>) -> List<&2, U32>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, rest}:
      Con{Mark.of(v), Marks.of(rest)}

# ∀ for each variable, the last one first
def Alls(vs: List<&2, G.V>, q: K.Q, +t: U32) -> K.Q & U32:
  match vs:
    case Nil{}:
      (q, t)
    case Con{G.V{+v, +a, +u, _, _}, rest}:
      K.On(K.Q & U32, K.Q.pick(q, t, v), q => +b =>
      K.On(K.Q & U32, K.Q.two(q, S.K.ALL(), R.Bound.mask(u, b), a, b, 1), q => +r =>
      Alls(rest, q, r)))

# a new hole of the type t in the context vs: the call of it. next: the name that it gets
def Hole.new(q: K.Q, +vs: List<&2, G.V>, +t: U32, +next: U32, +news: List<&2, New>, +deep: Bool) -> Made:
  K.On(Made, Alls(vs, q, t), q => +a =>
  K.On(Made, G.Calls(List.reverse(&2, G.V, vs), q, S.Ref.ref(next)), q => +r =>
  Made{q, r, Con{New{a, Marks.of(vs), deep}, news}, U32.inc(next)}))

type Under is Type:
  Under{q: K.Q, g: G.Goal}

def Under.on(-R: Type, x: Under, k: K.Q -> G.Goal -> R) -> R:
  match x:
    case Under{q, g}:
      k(q, g)

# a goal under the binders of its type. marks: of the variables, the first one first
def Goal.under(n: Nat, q: K.Q, g: G.Goal, +marks: List<&2, U32>, +i: U32) -> Under:
  match n g:
    case 0n g:
      Under{q, g}
    case 1n+p G.Goal{+vs, +t, +args, +new}:
      K.On(Under, K.Q.weak(q, t), q => +w =>
      K.If(Under, Bool.not(S.Ref.is(w, S.K.ALL())), q,
        q => Under{q, G.Goal{vs, t, args, new}},
        q => K.Row(Under, q, w, q => +u => +a => +b => _ =>
        K.On(Under, G.Many(q, vs, new, a, S.Quan.of(u)), q => +many =>
        +y = S.Ref.free(new)
        K.On(Under, K.Q.inst(q, b, Con{y, Nil{}}), q => +b2 =>
        +m = List.at(marks, i)
        Goal.under(p, q, G.Goal{Con{G.V{y, a, many, U32.shrn(m, 1n), U32.and(m, 1)}, vs}, b2, Con{y, args}, U32.inc(new)}, marks, U32.inc(i)))))))

# the marks of the arguments of the program: each one is itself
def Marks.own(n: Nat, +i: U32) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{U32.mul(i, 2), Marks.own(p, U32.inc(i))}

# in the place of each field a new hole. fs: the first one first. t: the value that they make
def Fields.holes(n: Nat, fs: List<&2, G.V>, q: K.Q, +vs: List<&2, G.V>, +t: U32, +next: U32, +news: List<&2, New>) -> Made:
  match n fs:
    case 0n _:
      Made{q, t, news, next}
    case 1n+_ Nil{}:
      Made{q, t, news, next}
    case 1n++p Con{G.V{+f, +a, _, _, _}, +rest}:
      Made.on(Made, Hole.new(q, vs, a, next, news, False{}), q => +call => +news => +next =>
      K.On(Made, K.Q.swap(q, t, f, call), q => +t2 =>
      G.Vars.on(Made, G.Vars.swap(rest, q, f, call), q => +rest2 =>
      Fields.holes(p, rest2, q, vs, t2, next, news))))

def Arm.at(xs: List<&2, G.Arm>, +i: U32) -> Maybe<&2, G.Arm>:
  match xs:
    case Nil{}:
      None{}
    case Con{+x, rest}:
      Bool.pick(Maybe<&2, G.Arm>, U32.is_zero(i), Some{x}, Arm.at(rest, U32.sub(i, 1)))

def Args.first(xs: List<&2, U32>) -> U32:
  List.at(xs, 0)

def Con.arm(x: Maybe<&2, G.Arm>, q: K.Q, +vs: List<&2, G.V>, +next: U32) -> Made:
  match x:
    case None{}:
      Made{q, 0, Nil{}, next}
    case Some{G.Arm{G.Goal{_, _, +args, _}, _, _, +fs, _}}:
      Fields.holes(64n, List.reverse(&2, G.V, fs), q, vs, Args.first(args), next, Nil{})

# the constructors of the type t, as the cases of a variable of it: each case has the value as its argument
def Cons.of(q: K.Q, +vs: List<&2, G.V>, +t: U32, +new: U32) -> G.Arms:
  +z = S.Ref.free(new)
  G.Split(q, G.Goal{vs, t, Con{z, Nil{}}, U32.inc(new)}, G.V{z, t, 1, 0, 0}, Nil{}, vs)

# a hole for each case of a split, in the order of the cases
def Arms.holes(xs: List<&2, G.Arm>, q: K.Q, +next: U32, +news: List<&2, New>, +ts: List<&2, G.Made>, +x: G.V, +ds: List<&2, G.V>) -> Made:
  match xs:
    case Nil{}:
      K.On(Made, G.Split.body(q, x, ds, ts), q => +r =>
      Made{q, r, news, next})
    case Con{G.Arm{G.Goal{+vs, +t, +args, +new}, +lab, +unit, +fs, +ds2}, +rest}:
      Made.on(Made, Hole.new(q, vs, t, next, news, True{}), q => +call => +news => +next =>
      K.On(Made, G.Arm.wrap(q, G.Arm{G.Goal{vs, t, args, new}, lab, unit, fs, ds2}, call), q => +r =>
      Arms.holes(rest, q, next, news, Con{G.Made{lab, r}, ts}, x, ds)))

# the variable of the context that is the argument i of the program, whole
def Vars.whole(vs: List<&2, G.V>, +i: U32) -> U32:
  match vs:
    case Nil{}:
      0
    case Con{G.V{+v, _, _, +org, +sub}, rest}:
      Bool.pick(U32, Bool.and(U32.is_eq(org, i), U32.is_zero(sub)), v, Vars.whole(rest, i))

# the call f of the type t, with a new hole for each argument. In the place at stands the variable part. An argument
# that is erased is the same one as in the program, or the one that env has
def Args.holes(n: Nat, q: K.Q, +vs: List<&2, G.V>, +f: U32, +t: U32, +i: U32, +at: U32, +part: U32, +env: List<&2, U32>, +goal: U32, +next: U32, +news: List<&2, New>) -> Made:
  match n:
    case 0n:
      Made{q, 0, Nil{}, next}
    case 1n++p:
      K.On(Made, K.Q.weak(q, t), q => +w =>
      K.If(Made, Bool.not(S.Ref.is(w, S.K.ALL())), q,
        q => K.On(Made, K.Q.conv(q, 0, w, goal), q => +same =>
        Made{q, Bool.pick(U32, U32.is_eq(same, 1), f, 0), news, next}),
        q => K.Row(Made, q, w, q => +u => +a => +b => _ =>
        +r = S.Quan.of(u)
        +known = Bool.pick(U32, U32.is_eq(i, at), part, Bool.pick(U32, U32.is_zero(r), Bool.pick(U32, U32.is_zero(at), List.at(env, U32.sub(i, 1)), Vars.whole(vs, i)), 0))
        K.If(Made, K.is_some(known), q,
          q => K.On(Made, K.Q.app(q, r, f, known), q => +f2 =>
          K.On(Made, K.Q.inst(q, b, Con{known, Nil{}}), q => +t2 =>
          Args.holes(p, q, vs, f2, t2, U32.inc(i), at, part, env, goal, next, news))),
          q => K.If(Made, U32.is_zero(r), q,
            q => Made{q, 0, Nil{}, next},
            q => Made.on(Made, Hole.new(q, vs, a, next, news, False{}), q => +call => +news => +next =>
            K.On(Made, K.Q.app(q, r, f, call), q => +f2 =>
            K.On(Made, K.Q.inst(q, b, Con{call, Nil{}}), q => +t2 =>
            Args.holes(p, q, vs, f2, t2, U32.inc(i), at, part, env, goal, next, news)))))))))

# Calls of other defs
# -------------------

# what the variables of a type are, by their indexes: 0 is not known. ok: the type fits so far
type Fit is Type:
  Fit{q: K.Q, ok: Bool, env: List<&2, U32>}

def Fit.on(-R: Type, x: Fit, k: K.Q -> Bool -> List<&2, U32> -> R) -> R:
  match x:
    case Fit{q, ok, env}:
      k(q, ok, env)

def List.put(xs: List<&2, U32>, +i: U32, +x: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+y, +rest}:
      Bool.pick(List<&2, U32>, U32.is_zero(i), Con{x, rest}, Con{y, List.put(rest, U32.sub(i, 1), x)})

# the type p of a def, under its binders, against the type t
def Fits(n: Nat, q: K.Q, +p: U32, +t: U32, +env: List<&2, U32>) -> Fit:
  match n:
    case 0n:
      Fit{q, False{}, env}
    case 1n++m:
      K.If(Fit, S.Ref.is(p, S.K.VAR()), q,
        q => +old = List.at(env, S.Ref.at(p))
        Fit{q, Bool.or(U32.is_zero(old), U32.is_eq(old, t)), List.put(env, S.Ref.at(p), t)},
        q => K.If(Fit, U32.is_eq(p, t), q,
          q => Fit{q, True{}, env},
          q => K.If(Fit, Bool.not(Bool.and(K.is_call(p), K.is_call(t))), q,
            q => Fit{q, False{}, env},
            q => K.Row(Fit, q, p, q => _ => +f => +x => _ =>
            K.Row(Fit, q, t, q => _ => +g => +y => _ =>
            Fit.on(Fit, Fits(m, q, f, g, env), q => +ok => +env =>
            K.If(Fit, Bool.not(ok), q,
              q => Fit{q, False{}, env},
              q => Fits(m, q, x, y, env))))))))

# the call of the def k for the goal of the type t
def Call.of(q: K.Q, +vs: List<&2, G.V>, +t: U32, +k: U32, +next: U32) -> Made:
  K.Type.of(Made, q, k, q => +a =>
  Lw.Under.on(Made, Lw.Under.of(32n, q, a, 0), q => +c => +n =>
  Fit.on(Made, Fits(32n, q, c, t, List.replicate(U32, U32.to_nat(n), 0)), q => +ok => +env =>
  K.If(Made, Bool.not(ok), q,
    q => Made{q, 0, Nil{}, next},
    q => Args.holes(32n, q, vs, S.Ref.ref(k), a, 1, 0, 0, List.reverse(&2, U32, env), t, next, Nil{})))))

# All moves
# ---------

type Moves is Type:
  Moves{q: K.Q, ms: List<&2, Move>}

def Moves.on(-R: Type, x: Moves, k: K.Q -> List<&2, Move> -> R) -> R:
  match x:
    case Moves{q, ms}:
      k(q, ms)

# the variables of the type t
def Moves.vars(vs: List<&2, G.V>, q: K.Q, +t: U32, +l: U32) -> Moves:
  match vs:
    case Nil{}:
      Moves{q, Nil{}}
    case Con{G.V{+v, +a, +u, _, _}, rest}:
      Moves.on(Moves, Moves.vars(rest, q, t, l), q => +ms =>
      K.If(Moves, U32.is_zero(u), q,
        q => Moves{q, ms},
        q => K.On(Moves, K.Q.conv(q, l, a, t), q => +same =>
        Moves{q, Bool.pick(List<&2, Move>, U32.is_eq(same, 1), Con{Move.x{v}, ms}, ms)})))

# the program on a part of its argument
def Moves.rec(vs: List<&2, G.V>) -> List<&2, Move>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{G.V{+v, _, +u, +org, +sub}, rest}:
      Bool.pick(
        List<&2, Move> -> List<&2, Move>, Bool.or(U32.is_zero(u), Bool.or(U32.is_zero(sub), U32.is_zero(org))),
        ms => ms, ms => Con{Move.rec{org, v}, ms})(Moves.rec(rest))

# the variables with cases
def Moves.split(vs: List<&2, G.V>, q: K.Q) -> Moves:
  match vs:
    case Nil{}:
      Moves{q, Nil{}}
    case Con{G.V{+v, +a, +u, _, _}, rest}:
      Moves.on(Moves, Moves.split(rest, q), q => +ms =>
      K.If(Moves, U32.is_zero(u), q,
        q => Moves{q, ms},
        q => K.On(Moves, K.Q.weak(q, a), q => +w =>
        Moves{q, Bool.pick(List<&2, Move>, S.Ref.is(w, S.K.SIG()), Con{Move.split{v}, ms}, ms)})))

def Moves.cons(n: Nat, +i: U32) -> List<&2, Move>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Move.con{i}, Moves.cons(p, U32.inc(i))}

def Moves.labs(ls: List<&2, U32>) -> List<&2, Move>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Move.lab{k}, Moves.labs(rest)}

def Moves.calls(ks: List<&2, U32>) -> List<&2, Move>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Move.call{k}, Moves.calls(rest)}

# the values that can stand for the type t
def Moves.made(q: K.Q, +vs: List<&2, G.V>, +t: U32, +l: U32) -> Moves:
  K.On(Moves, K.Q.weak(q, t), q => +w =>
  K.If(Moves, S.Ref.is(w, S.K.SIG()), q,
    q => G.Arms.on(Moves, Cons.of(q, vs, w, l), q => +ok => +xs =>
    Moves{q, Bool.pick(List<&2, Move>, ok, Moves.cons(List.length(&2, G.Arm, xs), 0), Nil{})}),
    q => K.If(Moves, S.Ref.is(w, S.K.ENU()), q,
      q => G.Terms.on(Moves, Labels.go(64n, q, S.Labels.list(w)), q => +ls =>
      Moves{q, Moves.labs(ls)}),
      q => Moves{q, Bool.pick(List<&2, Move>, S.Ref.is(w, S.K.EQL()), Con{Move.lab{0}, Nil{}}, Nil{})})))

def List.if(-A: Data, c: Bool, xs: List<&2, A>) -> List<&2, A>:
  Bool.pick(List<&2, A>, c, xs, Nil{})

# all moves for a goal, the ones that are tried first first. calls: the defs that may be called. deep: the hole is no
# argument, so it may be split
def Moves.of(q: K.Q, g: G.Goal, +calls: List<&2, U32>, +deep: Bool) -> Moves:
  match g:
    case G.Goal{+vs, +t, _, +l}:
      Moves.on(Moves, Moves.vars(vs, q, t, l), q => +xs =>
      Moves.on(Moves, Moves.made(q, vs, t, l), q => +cs =>
      Moves.on(Moves, Moves.split(List.if(G.V, deep, vs), q), q => +ss =>
      Moves{q, List.append(&2, Move, xs, List.append(&2, Move, Moves.rec(vs), List.append(&2, Move, cs, List.append(&2, Move, ss, Moves.calls(calls)))))})))

# the body for the move under the binders vs, or 0. root: the program, and rt its type
def Move.open(q: K.Q, m: Move, g: G.Goal, +root: U32, +rt: U32, +next: U32) -> Made:
  match m g:
    case Move.x{v} _:
      Made{q, v, Nil{}, next}
    case Move.lab{+k} _:
      Made{q, Bool.pick(U32, U32.is_zero(k), S.RFL(), k), Nil{}, next}
    case Move.con{+i} G.Goal{+vs, +t, _, +l}:
      K.On(Made, K.Q.weak(q, t), q => +w =>
      G.Arms.on(Made, Cons.of(q, vs, w, l), q => _ => +xs =>
      Con.arm(Arm.at(xs, i), q, vs, next)))
    case Move.split{+v} G.Goal{+vs, +t, +args, +new}:
      G.Deps.on(Made, G.Deps.of(vs, q, v), q => +ds => +keep =>
      +x: G.V = G.Vars.get(vs, v)
      G.Arms.on(Made, G.Split(q, G.Goal{vs, t, args, new}, x, ds, keep), q => _ => +xs =>
      Arms.holes(xs, q, next, Nil{}, Nil{}, x, ds)))
    case Move.rec{+i, +v} G.Goal{+vs, +t, _, _}:
      Args.holes(32n, q, vs, S.Ref.ref(root), rt, 1, i, v, Nil{}, t, next, Nil{})
    case Move.call{+k} G.Goal{+vs, +t, _, _}:
      Call.of(q, vs, t, k, next)

def Goal.vars(g: G.Goal) -> List<&2, G.V>:
  match g:
    case G.Goal{vs, _, _, _}:
      vs

# the closed body
def Move.made(q: K.Q, m: Move, +g: G.Goal, +root: U32, +rt: U32, +next: U32) -> Made:
  Made.on(Made, Move.open(q, m, g, root, rt, next), q => +b => +news => +next =>
  K.If(Made, U32.is_zero(b), q,
    q => Made{q, 0, Nil{}, next},
    q => K.On(Made, G.Lams(Goal.vars(g), q, b), q => +r =>
    Made{q, r, news, next})))
