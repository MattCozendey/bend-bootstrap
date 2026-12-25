import Base
import ./store.bend as S
import ./read.bend as R
import ./check.bend as Ch
import ./search_kit.bend as K

# Goals
# =====
#
# A type to prove in a context, and the split of a goal by the constructors of a variable. Nothing here is trusted
# (search_kit.bend).

# Types
# -----

# a variable: a free one, its type and its quantity. org: the argument of the hole, from 1 on, that it is or is a
# part of, or 0. sub: 1 when it is a part
type V is Data:
  V{v: U32, t: U32, u: U32, org: U32, sub: U32}

# vs: the variables, the last one first. args: the arguments of the hole as they are known here, the last one
# first. new: the level of the next variable
type Goal is Data:
  Goal{vs: List<&2, V>, t: U32, args: List<&2, U32>, new: U32}

# a case of a split: its goal, and what its body is under: the λ-match on the label lab (0: on a pair), the fields
# (the last one first), the λ-match on () when unit is 1, and the variables that move into it, the last one first
type Arm is Data:
  Arm{g: Goal, lab: U32, unit: U32, fs: List<&2, V>, ds: List<&2, V>}

type Arms is Type:
  Arms{q: K.Q, ok: Bool, xs: List<&2, Arm>}

# the fields of a constructor. us: the quantity of the pair that each one is in, the last one first
type Fields is Type:
  Fields{q: K.Q, fs: List<&2, V>, us: List<&2, U32>, unit: U32, new: U32}

# the variables that a split moves, and those that stay; the last one first
type Deps is Type:
  Deps{q: K.Q, ds: List<&2, V>, keep: List<&2, V>}

type Moved is Type:
  Moved{q: K.Q, ds: List<&2, V>, t: U32, args: List<&2, U32>, new: U32}

type Vars is Type:
  Vars{q: K.Q, vs: List<&2, V>}

type Terms is Type:
  Terms{q: K.Q, ts: List<&2, U32>}

# Goes on with a record
# ---------------------

def Arms.on(-R: Type, x: Arms, k: K.Q -> Bool -> List<&2, Arm> -> R) -> R:
  match x:
    case Arms{q, ok, xs}:
      k(q, ok, xs)

def Fields.on(-R: Type, x: Fields, k: K.Q -> List<&2, V> -> List<&2, U32> -> U32 -> U32 -> R) -> R:
  match x:
    case Fields{q, fs, us, unit, new}:
      k(q, fs, us, unit, new)

def Deps.on(-R: Type, x: Deps, k: K.Q -> List<&2, V> -> List<&2, V> -> R) -> R:
  match x:
    case Deps{q, ds, keep}:
      k(q, ds, keep)

def Moved.on(-R: Type, x: Moved, k: K.Q -> List<&2, V> -> U32 -> List<&2, U32> -> U32 -> R) -> R:
  match x:
    case Moved{q, ds, t, args, new}:
      k(q, ds, t, args, new)

def Terms.on(-R: Type, x: Terms, k: K.Q -> List<&2, U32> -> R) -> R:
  match x:
    case Terms{q, ts}:
      k(q, ts)

def Vars.on(-R: Type, x: Vars, k: K.Q -> List<&2, V> -> R) -> R:
  match x:
    case Vars{q, vs}:
      k(q, vs)

# Variables
# ---------

def V.term(v: V) -> U32:
  match v:
    case V{v, _, _, _, _}:
      v

def V.type(v: V) -> U32:
  match v:
    case V{_, t, _, _, _}:
      t

def V.quan(v: V) -> U32:
  match v:
    case V{_, _, u, _, _}:
      u

def V.none() -> V:
  V{0, 0, 0, 0, 0}

# the variable x of the context, or V.none
def Vars.get(vs: List<&2, V>, +x: U32) -> V:
  match vs:
    case Nil{}:
      V.none()
    case Con{V{+v, t, u, org, sub}, rest}:
      Bool.pick(V, U32.is_eq(v, x), V{v, t, u, org, sub}, Vars.get(rest, x))

# the types of the levels from l on, up to n more, the last one first
def Vars.types(n: Nat, +vs: List<&2, V>, +l: U32, ts: List<&2, Ch.Ty>) -> List<&2, Ch.Ty>:
  match n:
    case 0n:
      ts
    case 1n+p:
      +x = S.Ref.free(l)
      Vars.types(p, vs, U32.inc(l), Con{Ch.Ty{x, V.type(Vars.get(vs, x)), Nil{}}, ts})

def Vars.free(n: Nat, +l: U32, es: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      es
    case 1n+p:
      Vars.free(p, U32.inc(l), Con{S.Ref.free(l), es})

def Got.data(g: Ch.Got, m: Array<U32>) -> K.Q & U32:
  K.Q.is(Ch.Got.ok(g), m)

# whether t has the type y in the context
def Vars.check(q: K.Q, +vs: List<&2, V>, +l: U32, +t: U32, y: U32) -> K.Q & U32:
  match q:
    case K.Q{s, m}:
      Got.data(Ch.Job.run(S.Steps.of(t), Ch.Job.check{s, Ch.Cx{l, Vars.free(U32.to_nat(l), 0, Nil{}), Vars.types(U32.to_nat(l), vs, 0, Nil{})}, t, Ch.Ex.of(y)}), m)

def Many.slot(+t: U32) -> U32:
  U32.add(114688, U32.mul(U32.and(U32.xor(t, U32.shrn(t, 12n)), 4095), 3))

# the quantity of a binder of the type t: a value of Data may be used at will
def Many(q: K.Q, +vs: List<&2, V>, +l: U32, +t: U32, +u: U32) -> K.Q & U32:
  K.If(K.Q & U32, Bool.not(U32.is_eq(u, 1)), q,
    q => (q, u),
    q => +i = Many.slot(t)
    K.On(K.Q & U32, K.Q.get(q, K.Reg.ask()), q => +ask =>
    K.On(K.Q & U32, K.Q.get(q, i), q => +a =>
    K.On(K.Q & U32, K.Q.get(q, U32.inc(i)), q => +b =>
    K.If(K.Q & U32, Bool.and(U32.is_eq(a, ask), U32.is_eq(b, t)), q,
      q => K.Q.get(q, U32.add(i, 2)),
      q => K.On(K.Q & U32, K.Q.weak(q, t), q => +h =>
      K.On(K.Q & U32, Vars.check(q, vs, l, h, S.T2()), q => +ok =>
      (K.Q.set(K.Q.set(K.Q.set(q, i, ask), U32.inc(i), t), U32.add(i, 2), U32.inc(ok)), U32.inc(ok)))))))))

# Splits
# ------

# whether the type t, a weak head, has one value: ()
def Is.unit(q: K.Q, +t: U32) -> K.Q & U32:
  K.If(K.Q & U32, Bool.or(Bool.not(S.Ref.is(t, S.K.ENU())), U32.is_zero(S.Ref.at(t))), q,
    q => (q, 0),
    q => K.Row(K.Q & U32, q, t, q => _ => +j => +rest => _ =>
    (q, Bool.pick(U32, Bool.and(U32.is_eq(j, 4), U32.is_zero(S.Ref.at(rest))), 1, 0))))

# the fields of the type f. more: 1 while a Σ is taken apart
def Fields.go(n: Nat, q: K.Q, +vs: List<&2, V>, +x: V, +f: U32, +more: U32, +fs: List<&2, V>, +us: List<&2, U32>, +new: U32) -> Fields:
  match n x:
    case 0n _:
      Fields{q, fs, us, 0, new}
    case 1n++p V{+v, +t, +u, +org, +sub}:
      K.On(Fields, K.Q.weak(q, f), q => +e =>
      K.On(Fields, Is.unit(q, e), q => +unit =>
      +part = Bool.pick(U32, U32.is_zero(org), 0, 1)
      K.If(Fields, U32.is_eq(unit, 1), q,
        q => Fields{q, fs, us, 1, new},
        q => K.If(Fields, Bool.and(U32.is_eq(more, 1), S.Ref.is(e, S.K.SIG())), q,
          q => K.Row(Fields, q, e, q => +r => +a => +b => _ =>
          K.On(Fields, Many(q, vs, new, a, S.Quan.fld(r, u)), q => +w =>
          +y = S.Ref.free(new)
          K.On(Fields, K.Q.inst(q, b, Con{y, Nil{}}), q => +b2 =>
          +z: V = V{y, a, w, org, part}
          Fields.go(p, q, Con{z, vs}, V{v, t, u, org, sub}, b2, 1, Con{z, fs}, Con{r, us}, U32.inc(new))))),
          q => K.On(Fields, Many(q, vs, new, f, u), q => +w =>
          Fields{q, Con{V{S.Ref.free(new), f, w, org, part}, fs}, us, 0, U32.inc(new)})))))

# r, in the pairs with the fields before it
def Fields.value.go(fs: List<&2, V>, us: List<&2, U32>, q: K.Q, +r: U32) -> K.Q & U32:
  match fs us:
    case Con{V{v, _, _, _, _}, +rest} Con{u, +more}:
      K.On(K.Q & U32, K.Q.tup(q, u, v, r), q => +r2 =>
      Fields.value.go(rest, more, q, r2))
    case _ _:
      (q, r)

# the value that the fields make
def Fields.value(q: K.Q, fs: List<&2, V>, us: List<&2, U32>, +unit: U32) -> K.Q & U32:
  match fs unit:
    case Con{V{v, _, _, _, _}, rest} 0:
      Fields.value.go(rest, us, q, v)
    case fs _:
      Fields.value.go(fs, us, q, S.Lab.unit())

# the pair of the label lab and y; y itself when there is none
def Q.tag(q: K.Q, +lab: U32, +r: U32, +y: U32) -> K.Q & U32:
  K.If(K.Q & U32, U32.is_zero(lab), q,
    q => (q, y),
    q => K.Q.tup(q, r, S.Ref.lab(lab), y))

# t under the λ-match on ()
def Unit.wrap(q: K.Q, +unit: U32, +t: U32) -> K.Q & U32:
  K.If(K.Q & U32, U32.is_zero(unit), q,
    q => (q, t),
    q => K.Q.mat(q, 4, t, S.EFQ()))

# whether t speaks of the free variable x
def Has(q: K.Q, +t: U32, +x: U32) -> K.Q & U32:
  K.On(K.Q & U32, K.Q.pick(q, t, x), q => +r =>
  (q, Bool.pick(U32, U32.is_eq(r, t), 0, 1)))

# vs: the last one first. A variable of the quantity 1 goes into the cases, as each of them may use it
def Deps.of(vs: List<&2, V>, q: K.Q, +x: U32) -> Deps:
  match vs:
    case Nil{}:
      Deps{q, Nil{}, Nil{}}
    case Con{V{+v, +t, +u, +org, +sub}, rest}:
      Deps.on(Deps, Deps.of(rest, q, x), q => +ds => +keep =>
      K.On(Deps, Has(q, t, x), q => +has =>
      K.If(Deps, U32.is_eq(v, x), q,
        q => Deps{q, ds, keep},
        q => K.If(Deps, Bool.or(U32.is_eq(u, 1), U32.is_eq(has, 1)), q,
          q => Deps{q, Con{V{v, t, u, org, sub}, ds}, keep},
          q => Deps{q, ds, Con{V{v, t, u, org, sub}, keep}}))))

def Terms.swap(ts: List<&2, U32>, q: K.Q, +x: U32, +y: U32) -> Terms:
  match ts:
    case Nil{}:
      Terms{q, Nil{}}
    case Con{+t, rest}:
      Terms.on(Terms, Terms.swap(rest, q, x, y), q => +more =>
      K.On(Terms, K.Q.swap(q, t, x, y), q => +r =>
      Terms{q, Con{r, more}}))

def Vars.swap(ds: List<&2, V>, q: K.Q, +x: U32, +y: U32) -> Vars:
  match ds:
    case Nil{}:
      Vars{q, Nil{}}
    case Con{V{+v, +t, +u, +org, +sub}, rest}:
      Vars.on(Vars, Vars.swap(rest, q, x, y), q => +more =>
      K.On(Vars, K.Q.swap(q, t, x, y), q => +r =>
      Vars{q, Con{V{v, r, u, org, sub}, more}}))

# y in place of x in t, in args and in the types of the variables ds, the first one first, and these get new names.
# made: those that have one already
def Move(n: Nat, q: K.Q, ds: List<&2, V>, +x: U32, +y: U32, +t: U32, +args: List<&2, U32>, +new: U32, +made: List<&2, V>) -> Moved:
  match n ds:
    case 0n _:
      Moved{q, made, t, args, new}
    case 1n++p Nil{}:
      K.On(Moved, K.Q.swap(q, t, x, y), q => +t2 =>
      Terms.on(Moved, Terms.swap(args, q, x, y), q => +args2 =>
      Moved{q, made, t2, args2, new}))
    case 1n++p Con{V{+v, +a, +u, +org, +sub}, +rest}:
      K.On(Moved, K.Q.swap(q, t, x, y), q => +t2 =>
      Terms.on(Moved, Terms.swap(args, q, x, y), q => +args2 =>
      K.On(Moved, K.Q.swap(q, a, x, y), q => +a2 =>
      Vars.on(Moved, Vars.swap(rest, q, x, y), q => +rest2 =>
      +z = S.Ref.free(new)
      Move(p, q, rest2, v, z, t2, args2, U32.inc(new), Con{V{z, a2, u, org, sub}, made})))))

# the case of x for the type f of its fields. lab: its label, or 0 for a pair, whose quantity is r
def Arm.of(q: K.Q, g: Goal, +x: V, +lab: U32, +r: U32, +f: U32, +ds: List<&2, V>, +keep: List<&2, V>) -> Arms:
  match g:
    case Goal{_, +t, +args, +new}:
      Fields.on(Arms, Fields.go(30n, q, keep, x, f, 1, Nil{}, Nil{}, new), q => +fs => +us => +unit => +new2 =>
      K.On(Arms, Fields.value(q, fs, us, unit), q => +y =>
      K.On(Arms, Q.tag(q, lab, r, y), q => +z =>
      Moved.on(Arms, Move(64n, q, List.reverse(&2, V, ds), V.term(x), z, t, args, new2, Nil{}), q => +ds2 => +t2 => +args2 => +new3 =>
      Arms{q, True{}, Con{Arm{Goal{List.append(&2, V, ds2, List.append(&2, V, fs, keep)), t2, args2, new3}, lab, unit, fs, ds2}, Nil{}}}))))

# a case for each label of ks. b: the type of the fields, under a binder for the label
def Arm.each(n: Nat, q: K.Q, +g: Goal, +x: V, +ks: U32, +r: U32, +b: U32, +ds: List<&2, V>, +keep: List<&2, V>) -> Arms:
  match n:
    case 0n:
      Arms{q, False{}, Nil{}}
    case 1n++p:
      K.If(Arms, U32.is_zero(S.Ref.at(ks)), q,
        q => Arms{q, True{}, Nil{}},
        q => K.Row(Arms, q, ks, q => _ => +j => +rest => _ =>
        K.On(Arms, K.Q.inst(q, b, Con{S.Ref.lab(j), Nil{}}), q => +f =>
        Arms.on(Arms, Arm.of(q, g, x, j, r, f, ds, keep), q => _ => +one =>
        Arms.on(Arms, Arm.each(p, q, g, x, rest, r, b, ds, keep), q => +ok => +more =>
        Arms{q, ok, List.append(&2, Arm, one, more)})))))

# the cases of the variable x. False: its type has no constructors
def Split(q: K.Q, +g: Goal, +x: V, +ds: List<&2, V>, +keep: List<&2, V>) -> Arms:
  K.On(Arms, K.Q.weak(q, V.type(x)), q => +w =>
  K.If(Arms, Bool.not(S.Ref.is(w, S.K.SIG())), q,
    q => Arms{q, False{}, Nil{}},
    q => K.Row(Arms, q, w, q => +r => +a => +b => _ =>
    K.On(Arms, K.Q.weak(q, a), q => +e =>
    K.If(Arms, S.Ref.is(e, S.K.ENU()), q,
      q => Arm.each(256n, q, g, x, e, r, b, ds, keep),
      q => Arm.of(q, g, x, 0, r, w, ds, keep))))))

# Bodies
# ------

# λ for each variable, the last one first
def Lams(vs: List<&2, V>, q: K.Q, +t: U32) -> K.Q & U32:
  match vs:
    case Nil{}:
      (q, t)
    case Con{V{v, _, +u, _, _}, rest}:
      K.On(K.Q & U32, K.Q.abst(q, u, t, v), q => +r =>
      Lams(rest, q, r))

# the fields fs, the last one first, each a λ-match on a pair but the last one when it has none after it
def Fields.lams(fs: List<&2, V>, q: K.Q, +pair: U32, +t: U32, +bare: U32) -> K.Q & U32:
  match fs:
    case Nil{}:
      (q, t)
    case Con{V{v, _, +u, _, _}, +rest}:
      K.On(K.Q & U32, K.Q.abst(q, u, t, v), q => +r =>
      K.If(K.Q & U32, Bool.or(U32.is_eq(bare, 1), Bool.and(U32.is_eq(pair, 1), List.is_empty(&2, V, rest))), q,
        q => Fields.lams(rest, q, pair, r, 0),
        q => K.On(K.Q & U32, K.Q.prj(q, r), q => +r2 =>
        Fields.lams(rest, q, pair, r2, 0))))

# t is a body for the goal of the case; the result is the function for its constructor
def Arm.wrap(q: K.Q, x: Arm, +t: U32) -> K.Q & U32:
  match x:
    case Arm{_, +lab, +unit, +fs, ds}:
      K.On(K.Q & U32, Lams(ds, q, t), q => +r =>
      K.On(K.Q & U32, Unit.wrap(q, unit, r), q => +r2 =>
      Fields.lams(fs, q, Bool.pick(U32, U32.is_zero(lab), 1, 0), r2, U32.sub(1, unit))))

# a body that was made, and the label of its case
type Made is Data:
  Made{lab: U32, t: U32}

# the λ-matches on the labels, the last one first
def Mats(ts: List<&2, Made>, q: K.Q, +f: U32) -> K.Q & U32:
  match ts:
    case Nil{}:
      (q, f)
    case Con{Made{+lab, +t}, rest}:
      K.If(K.Q & U32, U32.is_zero(lab), q,
        q => (q, t),
        q => K.On(K.Q & U32, K.Q.mat(q, lab, t, f), q => +r =>
        Mats(rest, q, r)))

# f on the variables, the first one first
def Calls(vs: List<&2, V>, q: K.Q, +f: U32) -> K.Q & U32:
  match vs:
    case Nil{}:
      (q, f)
    case Con{V{+v, _, +u, _, _}, rest}:
      K.On(K.Q & U32, K.Q.app(q, u, f, v), q => +r =>
      Calls(rest, q, r))

# the body of a goal that was split on x, from those of its cases, the last one first. ds: the variables that
# moved, the last one first
def Split.body(q: K.Q, x: V, ds: List<&2, V>, ts: List<&2, Made>) -> K.Q & U32:
  match x:
    case V{+v, _, +u, _, _}:
      K.On(K.Q & U32, Mats(ts, q, S.EFQ()), q => +f =>
      K.On(K.Q & U32, K.Q.prj(q, f), q => +h =>
      K.On(K.Q & U32, K.Q.app(q, u, h, v), q => +r =>
      Calls(List.reverse(&2, V, ds), q, r))))

# The goal by itself
# ------------------

# for all variables vs, the last one first, t: a type with no free variable
def Goal.whole(vs: List<&2, V>, q: K.Q, +t: U32) -> K.Q & U32:
  match vs:
    case Nil{}:
      (q, t)
    case Con{V{+v, +a, +u, _, _}, +rest}:
      K.On(K.Q & U32, K.Q.pick(q, t, v), q => +b =>
      K.On(K.Q & U32, K.Q.two(q, S.K.ALL(), R.Bound.mask(u, b), a, b, 1), q => +r =>
      Goal.whole(rest, q, r)))
