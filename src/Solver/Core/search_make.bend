import Base
import ./store.bend as S
import ./read.bend as R
import ./impl.bend as C
import ./search_kit.bend as K
import ./search_goal.bend as G
import ./search_law.bend as Lw
import ./search_run.bend as Sr
import ../../Shared/ctrl.bend as Ct
import ./rest.bend as Y

# Search: programs, in the store
# ==============================
#
# A body that is under way is a def with no body of its own for each part that is still to find: a hole. It takes the
# variables that are in reach there. The laws of the program are tried on small closed values, and a value that waits
# for a hole says which part comes next. Nothing here is trusted (search_kit.bend).

# Values
# ------

# how many values of a type there are at most
def VALUES() -> U32:
  7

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

# what is to list: most values of the type t, or most pairs of a term of xs with a value of its type b
type Want is Data:
  Want.type{t: U32, most: U32}
  Want.pairs{r: U32, b: U32, xs: List<&2, U32>, most: U32}

# small closed values, the smaller ones first. n: how deep a value may be. nat: a type for a variable that is one. The
# terms of xs share the number of values, so that the work for a word goes with its length, not with its values
def Values(n: Nat, q: K.Q, w: Want, +nat: U32) -> G.Terms:
  match n w:
    case 0n _:
      G.Terms{q, Nil{}}
    case 1n++p Want.type{+t, +most}:
      K.On(G.Terms, K.Q.weak(q, t), q => +h =>
      K.If(G.Terms, S.Ref.is(h, S.K.ENU()), q,
        q => Labels.go(U32.to_nat(most), q, S.Labels.list(h)),
        q => K.If(G.Terms, S.Ref.is(h, S.K.SIG()), q,
          q => K.Row(G.Terms, q, h, q => +r => +a => +b => _ =>
          G.Terms.on(G.Terms, Values(p, q, Want.type{a, most}, nat), q => +xs =>
          Values(p, q, Want.pairs{S.Quan.of(r), b, xs, most}, nat))),
          q => K.If(G.Terms, S.Ref.is(h, S.K.EQL()), q,
            q => K.Row(G.Terms, q, h, q => _ => +a => +b => _ =>
            K.On(G.Terms, K.Q.conv(q, 0, a, b), q => +same =>
            G.Terms{q, Bool.pick(List<&2, U32>, U32.is_eq(same, 1), Con{S.RFL(), Nil{}}, Nil{})})),
            q => K.If(G.Terms, S.Ref.is(h, S.K.ALL()), q,
              q => K.Row(G.Terms, q, h, q => +r => _ => +b => _ =>
              K.If(G.Terms, Bool.not(S.Ref.is_closed(b)), q,
                q => G.Terms{q, Nil{}},
                q => G.Terms.on(G.Terms, Values(p, q, Want.type{b, U32.min(2, most)}, nat), q => +ts =>
                Consts.go(ts, q, S.Quan.of(r))))),
              q => G.Terms{q, Bool.pick(List<&2, U32>, S.Ref.is(h, S.K.TYP()), Con{nat, Nil{}}, Nil{})})))))
    case 1n++p Want.pairs{r, b, Nil{}, _}:
      G.Terms{q, Nil{}}
    case 1n++p Want.pairs{+r, +b, Con{+x, +rest}, +most}:
      K.If(G.Terms, U32.is_zero(most), q,
        q => G.Terms{q, Nil{}},
        q => K.On(G.Terms, K.Q.inst(q, b, Con{x, Nil{}}), q => +t =>
        G.Terms.on(G.Terms, Values(p, q, Want.type{t, Bool.pick(U32, List.is_empty(&2, U32, rest), most, U32.sub(most, U32.div(most, 2)))}, nat), q => +ys =>
        G.Terms.on(G.Terms, Pairs.go(List.reverse(&2, U32, ys), q, r, x, Nil{}), q => +ps =>
        G.Terms.on(G.Terms, Values(p, q, Want.pairs{r, b, rest, U32.sub(most, U32.min(most, U32.from_nat(List.length(&2, U32, ps))))}, nat), q => +more =>
        G.Terms{q, Terms.mix(64n, ps, more)})))))

# Each search keeps the values of a closed type: its number, the count of the check, how many there are, and the values
def Slot(+t: U32) -> U32:
  U32.add(131072, U32.shln(U32.and(U32.xor(t, U32.shrn(t, 6n)), 63), 4n))

def Slot.read(n: Nat, q: K.Q, +i: U32) -> G.Terms:
  match n:
    case 0n:
      G.Terms{q, Nil{}}
    case 1n+p:
      K.On(G.Terms, K.Q.get(q, i), q => +v =>
      G.Terms.on(G.Terms, Slot.read(p, q, U32.inc(i)), q => +more =>
      G.Terms{q, Con{v, more}}))

def Slot.write(vs: List<&2, U32>, q: K.Q, +i: U32) -> K.Q:
  match vs:
    case Nil{}:
      q
    case Con{v, rest}:
      Slot.write(rest, K.Q.set(q, i, v), U32.inc(i))

def Values.of(q: K.Q, +t: U32, +nat: U32) -> G.Terms:
  K.If(G.Terms, Bool.not(S.Ref.is_closed(t)), q,
    q => Values(400n, q, Want.type{t, VALUES()}, nat),
    q => +i = Slot(t)
    K.On(G.Terms, K.Q.get(q, i), q => +key =>
    K.On(G.Terms, K.Q.get(q, K.Reg.ask()), q => +ask =>
    K.On(G.Terms, K.Q.get(q, U32.add(i, 1)), q => +at =>
    K.On(G.Terms, K.Q.get(q, U32.add(i, 2)), q => +n =>
    K.If(G.Terms, Bool.and(U32.is_eq(key, t), U32.is_eq(at, ask)), q,
      q => Slot.read(U32.to_nat(n), q, U32.add(i, 3)),
      q => G.Terms.on(G.Terms, Values(400n, q, Want.type{t, VALUES()}, nat), q => +vs =>
      q = K.Q.set(K.Q.set(K.Q.set(q, i, t), U32.add(i, 1), ask), U32.add(i, 2), U32.from_nat(List.length(&2, U32, vs)))
      G.Terms{Slot.write(vs, q, U32.add(i, 3)), vs})))))))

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

def List.at.go(xs: List<&2, U32>, hit: Bool, +val: U32, +i: U32) -> U32:
  match xs hit:
    case _ True{}: val
    case Nil{} False{}: 0
    case Con{x, rest} False{}: List.at.go(rest, U32.is_zero(i), x, U32.sub(i, 1))

def List.at(xs: List<&2, U32>, +i: U32) -> U32:
  List.at.go(xs, False{}, 0, i)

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
          G.Terms.on(Cases, Values.of(q, a, nat), q => +vs =>
          +len = U32.from_nat(List.length(&2, U32, vs))
          K.If(Cases, U32.is_zero(len), q,
            q => Cases{q, Nil{}},
            q => K.On(Cases, K.Q.inst(q, b, Con{List.at(vs, U32.mod(U32.shrn(h, 8n), len)), Nil{}}), q => +b2 =>
            Case.of(p, q, b2, Bool.pick(U32, U32.is_zero(h), 0, U32.add(U32.mul(h, 1664525), 1013904223)), nat))))))))

def Case.has.go(cs: List<&2, Case>, hit: Bool, +a: U32, +b: U32) -> Bool:
  match cs hit:
    case _ True{}: True{}
    case Nil{} False{}: False{}
    case Con{Case{x, y}, rest} False{}: Case.has.go(rest, Bool.and(U32.is_eq(a, x), U32.is_eq(b, y)), a, b)

def Case.has(cs: List<&2, Case>, +a: U32, +b: U32) -> Bool:
  Case.has.go(cs, False{}, a, b)

def Case.add.if(has: Bool, cs: List<&2, Case>, a: U32, b: U32) -> List<&2, Case>:
  match has:
    case True{}: cs
    case False{}: Con{Case{a, b}, cs}

def Case.add(new: List<&2, Case>, +cs: List<&2, Case>) -> List<&2, Case>:
  match new:
    case Con{Case{+a, +b}, _}: Case.add.if(Case.has(cs, a, b), cs, a, b)
    case Nil{}: cs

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
def Says.join.lt2(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}: b
    case False{}: U32.max(a, b)

def Says.join.lt1(c: Bool, +a: U32, +b: U32) -> U32:
  match c:
    case True{}: a
    case False{}: Says.join.lt2(U32.is_lt(2, b), a, b)

def Says.join.eq(c: Bool, +a: U32, +b: U32) -> U32:
  match c:
    case True{}: 1
    case False{}: Says.join.lt1(U32.is_lt(2, a), a, b)

def Says.join(+a: U32, +b: U32) -> U32:
  Says.join.eq(Bool.or(U32.is_eq(a, 1), U32.is_eq(b, 1)), a, b)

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

# a case that is not decided, and the hole that it waits for: 0 when it was not tried yet, 2 when nothing says which
type Due is Data:
  Due{a: U32, b: U32, h: U32}

# ok: no case failed. ws: those that are not decided
type Dues is Type:
  Dues{q: K.Q, ok: Bool, ws: List<&2, Due>}

def Dues.on(-R: Type, x: Dues, k: K.Q -> Bool -> List<&2, Due> -> R) -> R:
  match x:
    case Dues{q, ok, ws}:
      k(q, ok, ws)

def Dues.of(cs: List<&2, Case>) -> List<&2, Due>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Case{a, b}, rest}:
      Con{Due{a, b, 0}, Dues.of(rest)}

# the cases after the hole k got a body. most: the steps for one case. A case that waits for another hole
# is as before. A case that needs more steps is left out
def Cases.say(ws: List<&2, Due>, q: K.Q, +most: U32, +k: U32) -> Dues:
  match ws:
    case Nil{}:
      Dues{q, True{}, Nil{}}
    case Con{Due{+a, +b, +h}, +rest}:
      K.If(Dues, Bool.and(U32.is_lt(2, h), Bool.not(U32.is_eq(h, k))), q,
        q => Dues.on(Dues, Cases.say(rest, q, most, k), q => +ok => +more =>
        Dues{q, ok, Con{Due{a, b, h}, more}}),
        q => K.On(Dues, K.Within(q, most, q => Sides.one(q, a, b)), q => +one =>
        K.If(Dues, U32.is_eq(one, 2), q,
          q => Dues{q, False{}, Nil{}},
          q => K.On(Dues, K.Q.get(q, K.Reg.count()), q => +had =>
          q = K.Q.set(q, K.Reg.count(), U32.add(had, Bool.pick(U32, U32.is_eq(one, 1), 1, 0)))
          Dues.on(Dues, Cases.say(rest, q, most, k), q => +ok => +more =>
          K.If(Dues, U32.is_lt(one, 2), q,
            q => Dues{q, ok, more},
            q => Dues{q, ok, Con{Due{a, b, Bool.pick(U32, U32.is_lt(3, one), S.Ref.at(U32.sub(one, 1)), 2)}, more}}))))))

# Moves
# -----
#
# A move gives a hole a body, with new holes in it. A hole is a def whose type is the one of its body under all the
# variables that are in reach.

# x: a variable. con: the constructor of the number i. lab: a label. rfl: {==}. split: the cases of a variable. rec: the
# program itself, with a part of its argument in the place i. call: the def of the name k. law: the other side of the
# law k, whose side with the program is the second one when flip is 1
type Move is Data:
  Move.x{v: U32}
  Move.con{i: U32}
  Move.lab{k: U32}
  Move.split{v: U32}
  Move.rec{i: U32, v: U32}
  Move.call{k: U32}
  Move.law{k: U32, flip: U32}

# a new hole: its type, and what is known of the variables that it takes, the last one first (Mark.of). call: the call of
# the program that it gives the value of, under the same variables, or 0 when it is only a part of one
type New is Data:
  New{t: U32, marks: List<&2, U32>, call: U32}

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
def Hole.new(q: K.Q, +vs: List<&2, G.V>, +t: U32, +next: U32, +news: List<&2, New>, +call: U32) -> Made:
  K.On(Made, Alls(vs, q, t), q => +a =>
  K.On(Made, G.Calls(List.reverse(&2, G.V, vs), q, S.Ref.ref(next)), q => +r =>
  Made{q, r, Con{New{a, Marks.of(vs), call}, news}, U32.inc(next)}))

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
      Made.on(Made, Hole.new(q, vs, a, next, news, 0), q => +call => +news => +next =>
      K.On(Made, K.Q.swap(q, t, f, call), q => +t2 =>
      G.Vars.on(Made, G.Vars.swap(rest, q, f, call), q => +rest2 =>
      Fields.holes(p, rest2, q, vs, t2, next, news))))

def Arm.at.go(xs: List<&2, G.Arm>, hit: Bool, +val: Maybe<&2, G.Arm>, +i: U32) -> Maybe<&2, G.Arm>:
  match xs hit:
    case _ True{}: val
    case Nil{} False{}: None{}
    case Con{+x, rest} False{}: Arm.at.go(rest, U32.is_zero(i), Some{x}, U32.sub(i, 1))

def Arm.at(xs: List<&2, G.Arm>, +i: U32) -> Maybe<&2, G.Arm>:
  Arm.at.go(xs, False{}, None{}, i)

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

# the call of f, whose quantities do not count
def Args.call(ys: List<&2, U32>, q: K.Q, +f: U32) -> K.Q & U32:
  match ys:
    case Nil{}:
      (q, f)
    case Con{y, rest}:
      K.On(K.Q & U32, K.Q.app(q, 1, f, y), q => +r =>
      Args.call(rest, q, r))

# the arguments of a call, the last one first
def Args.of(n: Nat, q: K.Q, +t: U32) -> G.Terms:
  match n:
    case 0n:
      G.Terms{q, Nil{}}
    case 1n++p:
      K.If(G.Terms, K.is_call(t), q,
        q => K.Row(G.Terms, q, t, q => _ => +f => +x => _ =>
        G.Terms.on(G.Terms, Args.of(p, q, f), q => +ys =>
        G.Terms{q, Con{x, ys}})),
        q => G.Terms{q, Nil{}})

# f with the variables vs, the last one first, for its λ
def Lams.open(vs: List<&2, G.V>, q: K.Q, +f: U32) -> K.Q & U32:
  match vs:
    case Nil{}:
      (q, f)
    case Con{G.V{+v, _, _, _, _}, rest}:
      K.On(K.Q & U32, Lams.open(rest, q, f), q => +g =>
      K.Row(K.Q & U32, q, g, q => _ => +b => _ => _ =>
      K.Q.inst(q, b, Con{v, Nil{}})))

def Goal.args(g: G.Goal, q: K.Q, +call: U32) -> Under:
  match g:
    case G.Goal{+vs, +t, +args, +new}:
      K.If(Under, U32.is_zero(call), q,
        q => Under{q, G.Goal{vs, t, args, new}},
        q => K.On(Under, Lams.open(vs, q, call), q => +c =>
        G.Terms.on(Under, Args.of(64n, q, c), q => +ys =>
        Under{q, G.Goal{vs, t, ys, new}})))

# the goal of a hole. call: as in New
def Goal.hole(q: K.Q, +t: U32, +marks: List<&2, U32>, +call: U32) -> Under:
  Under.on(Under, Goal.under(64n, q, G.Goal{Nil{}, t, Nil{}, 0}, marks, 0), q => +g =>
  Goal.args(g, q, call))

# a hole for each case of a split, in the order of the cases
def Arms.holes(xs: List<&2, G.Arm>, q: K.Q, +root: U32, +next: U32, +news: List<&2, New>, +ts: List<&2, G.Made>, +x: G.V, +ds: List<&2, G.V>) -> Made:
  match xs:
    case Nil{}:
      K.On(Made, G.Split.body(q, x, ds, ts), q => +r =>
      Made{q, r, news, next})
    case Con{G.Arm{G.Goal{+vs, +t, +args, +new}, +lab, +unit, +fs, +ds2}, +rest}:
      K.On(Made, Args.call(List.reverse(&2, U32, args), q, S.Ref.ref(root)), q => +c =>
      K.On(Made, G.Lams(vs, q, c), q => +c =>
      Made.on(Made, Hole.new(q, vs, t, next, news, c), q => +call => +news => +next =>
      K.On(Made, G.Arm.wrap(q, G.Arm{G.Goal{vs, t, args, new}, lab, unit, fs, ds2}, call), q => +r =>
      Arms.holes(rest, q, root, next, news, Con{G.Made{lab, r}, ts}, x, ds)))))

# the variable of the context that is the argument i of the program, whole
def Vars.whole.go(vs: List<&2, G.V>, hit: Bool, +val: U32, +i: U32) -> U32:
  match vs hit:
    case _ True{}: val
    case Nil{} False{}: 0
    case Con{G.V{+v, _, _, +org, +sub}, rest} False{}: Vars.whole.go(rest, Bool.and(U32.is_eq(org, i), U32.is_zero(sub)), v, i)

def Vars.whole(vs: List<&2, G.V>, +i: U32) -> U32:
  Vars.whole.go(vs, False{}, 0, i)

def Known.erased(zero_at: Bool, +vs: List<&2, G.V>, +env: List<&2, U32>, +i: U32) -> U32:
  match zero_at:
    case True{}: List.at(env, U32.sub(i, 1))
    case False{}: Vars.whole(vs, i)

def Known.arg(is_at: Bool, zero_r: Bool, +part: U32, +at: U32, +vs: List<&2, G.V>, +env: List<&2, U32>, +i: U32) -> U32:
  match is_at zero_r:
    case True{} _: part
    case False{} True{}: Known.erased(U32.is_zero(at), vs, env, i)
    case False{} False{}: 0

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
        +known = Known.arg(U32.is_eq(i, at), U32.is_zero(r), part, at, vs, env, i)
        K.If(Made, K.is_some(known), q,
          q => K.On(Made, K.Q.app(q, r, f, known), q => +f2 =>
          K.On(Made, K.Q.inst(q, b, Con{known, Nil{}}), q => +t2 =>
          Args.holes(p, q, vs, f2, t2, U32.inc(i), at, part, env, goal, next, news))),
          q => K.If(Made, U32.is_zero(r), q,
            q => Made{q, 0, Nil{}, next},
            q => Made.on(Made, Hole.new(q, vs, a, next, news, 0), q => +call => +news => +next =>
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

def List.put.go(xs: List<&2, U32>, here: Bool, +i: U32, +x: U32) -> List<&2, U32>:
  match xs here:
    case Nil{} _: Nil{}
    case Con{_, rest} True{}: Con{x, rest}
    case Con{+y, Nil{}} False{}: Con{y, Nil{}}
    case Con{+y, Con{+y2, +rest2}} False{}: Con{y, List.put.go(Con{y2, rest2}, U32.is_zero(U32.sub(i, 1)), U32.sub(i, 1), x)}

def List.put(xs: List<&2, U32>, +i: U32, +x: U32) -> List<&2, U32>:
  match xs:
    case Nil{}: Nil{}
    case Con{+y, +rest}: List.put.go(Con{y, rest}, U32.is_zero(i), i, x)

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
          q => K.If(Fit, Bool.and(S.Ref.is_pair(p), S.Ref.is_pair(t)), q,
            q => K.Parts(Fit, q, p, q => _ => +a => +b =>
            K.Parts(Fit, q, t, q => _ => +x => +y =>
            Fit.on(Fit, Fits(m, q, a, x, env), q => +ok => +env =>
            K.If(Fit, Bool.not(ok), q,
              q => Fit{q, False{}, env},
              q => Fits(m, q, b, y, env))))),
            q => K.If(Fit, Bool.not(Bool.and(K.is_call(p), K.is_call(t))), q,
              q => Fit{q, False{}, env},
              q => K.Row(Fit, q, p, q => _ => +f => +x => _ =>
              K.Row(Fit, q, t, q => _ => +g => +y => _ =>
              Fit.on(Fit, Fits(m, q, f, g, env), q => +ok => +env =>
              K.If(Fit, Bool.not(ok), q,
                q => Fit{q, False{}, env},
                q => Fits(m, q, x, y, env)))))))))

# the call of the def k for the goal of the type t
def Call.of(q: K.Q, +vs: List<&2, G.V>, +t: U32, +k: U32, +next: U32) -> Made:
  K.Type.of(Made, q, k, q => +a =>
  Lw.Under.on(Made, Lw.Under.of(32n, q, a, 0), q => +c => +n =>
  Fit.on(Made, Fits(32n, q, c, t, List.replicate(U32, U32.to_nat(n), 0)), q => +ok => +env =>
  K.If(Made, Bool.not(ok), q,
    q => Made{q, 0, Nil{}, next},
    q => Args.holes(32n, q, vs, S.Ref.ref(k), a, 1, 0, 0, List.reverse(&2, U32, env), t, next, Nil{})))))

# Defs of the book
# ----------------

type Def is Type:
  Def{q: K.Q, i: U32, t: U32, v: U32}

def Def.on(-R: Type, x: Def, k: K.Q -> U32 -> U32 -> U32 -> R) -> R:
  match x:
    case Def{q, i, t, v}:
      k(q, i, t, v)

def Def.found(r: C.Found, m: Array<U32>) -> Def:
  match r:
    case C.Found{s, S.Def{i, t, v, _}}:
      Def{K.Q{s, m}, i, t, v}

def Def.of(q: K.Q, k: U32) -> Def:
  match q:
    case K.Q{s, m}:
      Def.found(C.Def.of(s, k), m)

# whether a program of the place i may call the def k: it stands before it, has a body, and is no type
def Is.before(q: K.Q, +k: U32, +i: U32) -> K.Q & U32:
  Def.on(K.Q & U32, Def.of(q, k), q => +j => +t => +v =>
  Lw.Under.on(K.Q & U32, Lw.Under.of(64n, q, t, 0), q => +c => _ =>
  (q, Bool.pick(U32, Bool.and(Bool.and(U32.is_lt(j, i), Bool.not(U32.is_zero(v))), Bool.not(Bool.or(S.Ref.is(c, S.K.TYP()), S.Ref.is(c, S.K.EQL())))), 1, 0))))

# whether the def k is a type
def Is.type(q: K.Q, +k: U32) -> K.Q & U32:
  K.Type.of(K.Q & U32, q, k, q => +t =>
  Lw.Under.on(K.Q & U32, Lw.Under.of(64n, q, t, 0), q => +c => _ =>
  (q, Bool.pick(U32, S.Ref.is(c, S.K.TYP()), 1, 0))))

# those of ks that a program of the place i may call
def Calls.of(ks: List<&2, U32>, q: K.Q, +i: U32) -> G.Terms:
  match ks:
    case Nil{}:
      G.Terms{q, Nil{}}
    case Con{+k, rest}:
      G.Terms.on(G.Terms, Calls.of(rest, q, i), q => +more =>
      K.On(G.Terms, Is.before(q, k, i), q => +ok =>
      G.Terms{q, Bool.pick(List<&2, U32>, U32.is_eq(ok, 1), Con{k, more}, more)}))

# Laws as bodies
# --------------

# the patterns of a side of a law against the arguments; both the last one first
def Fits.args(ps: List<&2, U32>, ts: List<&2, U32>, q: K.Q, +env: List<&2, U32>) -> Fit:
  match ps ts:
    case Nil{} Nil{}:
      Fit{q, True{}, env}
    case Con{p, more} Con{t, +rest}:
      Fit.on(Fit, Fits(32n, q, p, t, env), q => +ok => +env =>
      K.If(Fit, Bool.not(ok), q,
        q => Fit{q, False{}, env},
        q => Fits.args(more, rest, q, env)))
    case _ _:
      Fit{q, False{}, env}

# no variable of the law is left open: a premise would be one
def Env.whole.go(env: List<&2, U32>, ok: Bool) -> Bool:
  match env ok:
    case _ False{}: False{}
    case Nil{} True{}: True{}
    case Con{x, rest} True{}: Env.whole.go(rest, Bool.not(U32.is_zero(x)))

def Env.whole(env: List<&2, U32>) -> Bool:
  Env.whole.go(env, True{})

def Head(n: Nat, q: K.Q, +t: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.If(K.Q & U32, K.is_call(t), q,
        q => K.Row(K.Q & U32, q, t, q => _ => +f => _ => _ =>
        Head(p, q, f)),
        q => (q, t))

def Law.side.ok(ok: Bool, env: List<&2, U32>) -> Bool:
  match ok:
    case False{}: True{}
    case True{}: Bool.not(Env.whole(env))

# b with what the arguments say of its variables, when a is a call of the program root; or 0
def Law.side(q: K.Q, +a: U32, +b: U32, +args: List<&2, U32>, +root: U32, +n: U32) -> K.Q & U32:
  K.On(K.Q & U32, Head(64n, q, a), q => +f =>
  K.If(K.Q & U32, Bool.not(U32.is_eq(f, S.Ref.ref(root))), q,
    q => (q, 0),
    q => G.Terms.on(K.Q & U32, Args.of(64n, q, a), q => +ps =>
    Fit.on(K.Q & U32, Fits.args(ps, args, q, List.replicate(U32, U32.to_nat(n), 0)), q => +ok => +env =>
    K.If(K.Q & U32, Law.side.ok(ok, env), q,
      q => (q, 0),
      q => K.Q.inst(q, b, env))))))

# whether each call of the program root in t gets a variable for an argument that is a constructor in args: such a
# program ends, most of the time
def Args.less.go(ys: List<&2, U32>, hit: Bool, xs: List<&2, U32>) -> Bool:
  match ys hit xs:
    case _ True{} _: True{}
    case Con{y, more} False{} Con{x, rest}: Args.less.go(more, Bool.and(S.Ref.is(y, S.K.FVR()), S.Ref.is_pair(x)), rest)
    case _ False{} _: False{}

def Args.less(ys: List<&2, U32>, xs: List<&2, U32>) -> Bool:
  Args.less.go(ys, False{}, xs)

def Is.less.bad(same: Bool, ys: List<&2, U32>, args: List<&2, U32>) -> Bool:
  match same:
    case False{}: False{}
    case True{}: Bool.not(Args.less(ys, args))

def Is.less(n: Nat, q: K.Q, +t: U32, +args: List<&2, U32>, +root: U32) -> K.Q & U32:
  match n:
    case 0n:
      (q, 0)
    case 1n++p:
      K.If(K.Q & U32, K.is_call(t), q,
        q => K.On(K.Q & U32, Head(64n, q, t), q => +f =>
        G.Terms.on(K.Q & U32, Args.of(64n, q, t), q => +ys =>
        K.If(K.Q & U32, Is.less.bad(U32.is_eq(f, S.Ref.ref(root)), ys, args), q,
          q => (q, 0),
          q => K.Row(K.Q & U32, q, t, q => _ => +g => +x => _ =>
          K.If(K.Q & U32, Bool.or(U32.is_eq(g, S.Ref.ref(root)), Bool.and(K.is_call(g), U32.is_eq(f, S.Ref.ref(root)))), q,
            q => Is.less(p, q, x, args, root),
            q => K.On(K.Q & U32, Is.less(p, q, g, args, root), q => +one =>
            K.If(K.Q & U32, U32.is_zero(one), q,
              q => (q, 0),
              q => Is.less(p, q, x, args, root)))))))),
        q => K.If(K.Q & U32, S.Ref.is_pair(t), q,
          q => K.Parts(K.Q & U32, q, t, q => _ => +a => +b =>
          K.On(K.Q & U32, Is.less(p, q, a, args, root), q => +one =>
          K.If(K.Q & U32, U32.is_zero(one), q,
            q => (q, 0),
            q => Is.less(p, q, b, args, root)))),
          q => K.If(K.Q & U32, Bool.not(S.Ref.is(t, S.K.REF())), q,
            q => (q, 1),
            q => # a def that stands after the program may call it
            K.On(K.Q & U32, Is.type(q, S.Ref.at(t)), q => +ty =>
            Def.on(K.Q & U32, Def.of(q, root), q => +i => _ => _ =>
            K.On(K.Q & U32, Is.before(q, S.Ref.at(t), i), q => +before =>
            (q, U32.or(ty, before))))))))

# the body that the law k gives for the program root on args, or 0
def Law.body(q: K.Q, +k: U32, +flip: U32, +args: List<&2, U32>, +root: U32) -> K.Q & U32:
  K.Type.of(K.Q & U32, q, k, q => +t =>
  Lw.Under.on(K.Q & U32, Lw.Under.of(1024n, q, t, 0), q => +c => +n =>
  K.If(K.Q & U32, Bool.not(S.Ref.is(c, S.K.EQL())), q,
    q => (q, 0),
    q => K.Row(K.Q & U32, q, c, q => _ => +a => +b => _ =>
    Law.side(q, Bool.pick(U32, U32.is_zero(flip), a, b), Bool.pick(U32, U32.is_zero(flip), b, a), args, root, n)))))

def Law.less(q: K.Q, +k: U32, flip: U32, +args: List<&2, U32>, +root: U32) -> K.Q & U32:
  K.On(K.Q & U32, Law.body(q, k, flip, args, root), q => +b =>
  K.If(K.Q & U32, U32.is_zero(b), q,
    q => (q, 0),
    q => Is.less(256n, q, b, args, root)))

type Moves is Type:
  Moves{q: K.Q, ms: List<&2, Move>}

def Moves.on(-R: Type, x: Moves, k: K.Q -> List<&2, Move> -> R) -> R:
  match x:
    case Moves{q, ms}:
      k(q, ms)

# the first law that says what the program gives for args: there is no other body then
def Moves.laws(ks: List<&2, U32>, q: K.Q, +args: List<&2, U32>, +root: U32) -> Moves:
  match ks:
    case Nil{}:
      Moves{q, Nil{}}
    case Con{+k, +rest}:
      K.On(Moves, Law.less(q, k, 0, args, root), q => +a =>
      K.If(Moves, K.is_some(a), q,
        q => Moves{q, Con{Move.law{k, 0}, Nil{}}},
        q => K.On(Moves, Law.less(q, k, 1, args, root), q => +b =>
        K.If(Moves, K.is_some(b), q,
          q => Moves{q, Con{Move.law{k, 1}, Nil{}}},
          q => Moves.laws(rest, q, args, root)))))

# All moves
# ---------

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

def Moves.cons.if(ok: Bool, xs: List<&2, G.Arm>) -> List<&2, Move>:
  match ok:
    case True{}: Moves.cons(List.length(&2, G.Arm, xs), 0)
    case False{}: Nil{}

# the values that can stand for the type t
def Moves.made(q: K.Q, +vs: List<&2, G.V>, +t: U32, +l: U32) -> Moves:
  K.On(Moves, K.Q.weak(q, t), q => +w =>
  K.If(Moves, S.Ref.is(w, S.K.SIG()), q,
    q => G.Arms.on(Moves, Cons.of(q, vs, w, l), q => +ok => +xs =>
    Moves{q, Moves.cons.if(ok, xs)}),
    q => K.If(Moves, S.Ref.is(w, S.K.ENU()), q,
      q => G.Terms.on(Moves, Labels.go(64n, q, S.Labels.list(w)), q => +ls =>
      Moves{q, Moves.labs(ls)}),
      q => Moves{q, Bool.pick(List<&2, Move>, S.Ref.is(w, S.K.EQL()), Con{Move.lab{0}, Nil{}}, Nil{})})))

def List.if(-A: Data, c: Bool, xs: List<&2, A>) -> List<&2, A>:
  match c:
    case True{}: xs
    case False{}: Nil{}

# all moves for a goal, the ones that are tried first first. calls: the defs that may be called. laws: those of the
# program. deep: the hole is no argument, so it may be split
def Moves.of(q: K.Q, g: G.Goal, +calls: List<&2, U32>, +laws: List<&2, U32>, +deep: Bool, +root: U32) -> Moves:
  match g:
    case G.Goal{+vs, +t, +args, +l}:
      Moves.on(Moves, Moves.laws(List.if(U32, deep, laws), q, args, root), q => +ls =>
      K.If(Moves, Bool.not(List.is_empty(&2, Move, ls)), q,
        q => Moves{q, ls},
        q => Moves.on(Moves, Moves.vars(vs, q, t, l), q => +xs =>
        Moves.on(Moves, Moves.made(q, vs, t, l), q => +cs =>
        Moves.on(Moves, Moves.split(List.if(G.V, deep, vs), q), q => +ss =>
        Moves{q, List.append(&2, Move, xs, List.append(&2, Move, Moves.rec(vs), List.append(&2, Move, cs, List.append(&2, Move, ss, Moves.calls(calls)))))})))))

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
      Arms.holes(xs, q, root, next, Nil{}, Nil{}, x, ds)))
    case Move.rec{+i, +v} G.Goal{+vs, +t, _, _}:
      Args.holes(32n, q, vs, S.Ref.ref(root), rt, 1, i, v, Nil{}, t, next, Nil{})
    case Move.law{+k, +flip} G.Goal{_, _, +args, _}:
      K.On(Made, Law.body(q, k, flip, args, root), q => +b =>
      Made{q, b, Nil{}, next})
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
