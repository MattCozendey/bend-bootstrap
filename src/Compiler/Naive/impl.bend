import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../Names/impl.bend as Nm
import ../Code/impl.bend as Cd

# Naive code
# ==========
#
# The code of a term, with no optimization: one frame for each part of a term
# that waits. Its size is linear in the size of the book. The values of a
# term's free variables come in one list, the environment list: exactly those
# that the term needs, the variable 0 first. So a code never holds a value
# that the term it stands for does not hold.
#
# Eval may look into a dead argument, and it does not evaluate it: a case
# tree can match on a dead variable. So a dead argument is a raw value: a pair
# or a label as the term writes it, and a thunk for a term that has to run.
# Code.eval runs a raw value. A variable is tainted when its value is raw.
#
# A def's case tree takes its arguments in one walk, which looks into the raw
# value of a variable (the tree mode); elsewhere a term evaluates a variable
# first.

# Types
# -----

# what the compiler knows of a def that it calls
type Sig is Data:
  # a function: it takes at least n arguments on each path
  Sig.fun{n: Nat}
  # a code to run
  Sig.run{}

# what the code knows of the arguments that wait, the next one first. They
# come in one list, the pending list. t: a live value is raw
type Pend is Data:
  # an argument, which is two entries: a label, Q0 when it is dead, and a value
  Pend.arg{t: Bool}
  # the two components of one live pair: one entry, the pair
  Pend.two{t: Bool}
  # one field of a constructor, which is live: one entry, the value
  Pend.field{t: Bool}
  # n fields and the label ()
  Pend.fields{n: Nat, t: Bool}

# a call of the def k with the arguments ds, dead or not, the last one first; it
# takes r more on each path
type Spine is Data:
  Spine.none{}
  Spine.of{k: List<&2, Word(8n)>, ds: List<&2, Bool>, r: Nat}

# the code of a term, in the environment of its environment list
type Out is Data:
  Out{
    # which variables it needs
    s: List<&2, Bool>,
    # ends with the term's value
    c: Cd.Code,
    # ends with the raw value
    r: Cd.Code,
    # of a spine: ends with the list of its arguments, the last one first
    a: Cd.Code,
    p: Spine}

# an instruction that binds values
type Op is Data:
  Op.open{a: Cd.Atom}
  Op.con{a: Cd.Atom, b: Cd.Atom}
  Op.unpair{a: Cd.Atom}

# the instructions ops, the last one first; the atom that they give; and the
# next level
type Ops is Data:
  Ops{ops: List<&2, Op>, a: Cd.Atom, n: Nat}

# Masks
# -----
#
# A set of variables: whether it has the variable i, for each i up to its last
# variable.

# the set of i alone
def Mask.one(i: Nat) -> List<&2, Bool>:
  match i:
    case 0n:
      [True{}]
    case 1n+p:
      Con{False{}, Mask.one(p)}

def Mask.or(a: List<&2, Bool>, b: List<&2, Bool>) -> List<&2, Bool>:
  match a b:
    case Nil{} ys:
      ys
    case Con{x, xs} Nil{}:
      Con{x, xs}
    case Con{x, xs} Con{y, ys}:
      Con{Bool.or(x, y), Mask.or(xs, ys)}

def Mask.head(a: List<&2, Bool>) -> Bool:
  match a:
    case Nil{}:
      False{}
    case Con{x, _}:
      x

def Mask.tail(a: List<&2, Bool>) -> List<&2, Bool>:
  match a:
    case Nil{}:
      Nil{}
    case Con{_, xs}:
      xs

# how many variables below i a has
def Mask.rank(a: List<&2, Bool>, i: Nat) -> Nat:
  match a i:
    case Con{True{}, xs} 1n+p:
      1n+Mask.rank(xs, p)
    case Con{False{}, xs} 1n+p:
      Mask.rank(xs, p)
    case _ _:
      0n

# how many variables of b are not in a, up to the last one of a, and one more
# when b goes on
def Mask.gone(a: List<&2, Bool>, b: List<&2, Bool>) -> Nat:
  match a b:
    case Nil{} Nil{}:
      0n
    case Nil{} Con{_, _}:
      1n
    case Con{_, _} Nil{}:
      0n
    case Con{False{}, xs} Con{True{}, ys}:
      1n+Mask.gone(xs, ys)
    case Con{_, xs} Con{_, ys}:
      Mask.gone(xs, ys)

# Lists of values
# ---------------

# the instructions ops, then c
def Ops.code(ops: List<&2, Op>, c: Cd.Code) -> Cd.Code:
  match ops:
    case Nil{}:
      c
    case Con{Op.open{a}, rest}:
      Ops.code(rest, Cd.Code.open{a, c})
    case Con{Op.con{a, b}, rest}:
      Ops.code(rest, Cd.Code.con{a, b, c})
    case Con{Op.unpair{a}, rest}:
      Ops.code(rest, Cd.Code.unpair{a, c})

# the entry p of the list e
def Ops.entry(p: Nat, e: Cd.Atom, +n: Nat, ops: List<&2, Op>) -> Ops:
  match p:
    case 0n:
      Ops{Con{Op.open{e}, ops}, Cd.Atom.loc{n}, 2n+n}
    case 1n+q:
      Ops.entry(q, Cd.Atom.loc{1n+n}, 2n+n, Con{Op.open{e}, ops})

# the entries xs, the last one first, before the list b
def Ops.rebuild(xs: List<&2, Cd.Atom>, b: Cd.Atom, +n: Nat, ops: List<&2, Op>) -> Ops:
  match xs:
    case Nil{}:
      Ops{ops, b, n}
    case Con{x, rest}:
      Ops.rebuild(rest, Cd.Atom.loc{n}, 1n+n, Con{Op.con{x, b}, ops})

# the part a of the list e, which has the variables of a and of b; r entries
# are to go
def Ops.trim.go(a: List<&2, Bool>, b: List<&2, Bool>, r: Nat, e: Cd.Atom, +n: Nat, ops: List<&2, Op>, xs: List<&2, Cd.Atom>) -> Ops:
  match a b r:
    case _ _ 0n:
      Ops.rebuild(xs, e, n, ops)
    case Con{True{}, a2} b2 1n+r2:
      Ops.trim.go(a2, Mask.tail(b2), 1n+r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Op.open{e}, ops}, Con{Cd.Atom.loc{n}, xs})
    case Con{False{}, a2} Con{True{}, b2} 1n+r2:
      Ops.trim.go(a2, b2, r2, Cd.Atom.loc{1n+n}, 2n+n, Con{Op.open{e}, ops}, xs)
    case Con{False{}, a2} b2 1n+r2:
      Ops.trim.go(a2, Mask.tail(b2), 1n+r2, e, n, ops, xs)
    case Nil{} _ 1n+_:
      Ops.rebuild(xs, Cd.Atom.nil{}, n, ops)

def Ops.trim(+a: List<&2, Bool>, +b: List<&2, Bool>, e: Cd.Atom, n: Nat, ops: List<&2, Op>) -> Ops:
  Ops.trim.go(a, b, Mask.gone(a, b), e, n, ops, Nil{})

# the list e with x before it, when has
def Ops.bind(has: Bool, x: Cd.Atom, e: Cd.Atom, +n: Nat, ops: List<&2, Op>) -> Ops:
  match has:
    case True{}:
      Ops{Con{Op.con{x, e}, ops}, Cd.Atom.loc{n}, 1n+n}
    case False{}:
      Ops{ops, e, n}

# Environments
# ------------
#
# The code of a term has its environment list as the value 0. When arguments
# wait, it has two values more: the pending list, and a list that is only used in
# the case tree of a def (me: which one), where it is the list of all arguments
# that the def got. There the pending list goes on after the arguments that the
# code knows of, so a code has the three values also when it knows of none.

def Atom.e() -> Cd.Atom:
  Cd.Atom.loc{0n}

def Atom.p() -> Cd.Atom:
  Cd.Atom.loc{1n}

def Atom.all() -> Cd.Atom:
  Cd.Atom.loc{2n}

# c with the lists a and p, from three values
def Code.enter(ds: List<&2, Pend>, me: Maybe<&2, List<&2, Word(8n)>>, a: Cd.Atom, p: Cd.Atom, c: Cd.Code) -> Cd.Code:
  match ds me:
    case Nil{} None{}:
      Cd.Code.cut{[a], c}
    case _ _:
      Cd.Code.cut{[a, p, Atom.all()], c}

# the instructions of o, then c with the list that they give and with p
def Ops.enter(me: Maybe<&2, List<&2, Word(8n)>>, o: Ops, ds: List<&2, Pend>, p: Cd.Atom, c: Cd.Code) -> Cd.Code:
  match o:
    case Ops{ops, a, _}:
      Ops.code(ops, Code.enter(ds, me, a, p, c))

# c with the part a of the list e, which has the variables of a and of b, and
# with p; the environment has n values
def Code.trim(me: Maybe<&2, List<&2, Word(8n)>>, +a: List<&2, Bool>, +b: List<&2, Bool>, e: Cd.Atom, n: Nat, ds: List<&2, Pend>, p: Cd.Atom, c: Cd.Code) -> Cd.Code:
  Ops.enter(me, Ops.trim(a, b, e, n, Nil{}), ds, p, c)

def Code.wait.of(o: Ops, a: List<&2, Bool>, b: List<&2, Bool>, f: Cd.Code, c: Cd.Code) -> Cd.Code:
  match o:
    case Ops{ops, x, n}:
      Ops.code(ops, Cd.Code.push{f, [x], Code.trim(None{}, b, a, Atom.e(), n, Nil{}, Atom.p(), c)})

# c with a frame of the code f: of the environment list, f has the part a, and
# c the part b
def Code.wait(+a: List<&2, Bool>, +b: List<&2, Bool>, f: Cd.Code, c: Cd.Code) -> Cd.Code:
  Code.wait.of(Ops.trim(a, b, Atom.e(), 1n, Nil{}), a, b, f, c)

# the code of a frame that has an environment list, and that waited for a
# value: c with this list, and a frame of the code f that has the value
def Code.then(f: Cd.Code, c: Cd.Code) -> Cd.Code:
  Cd.Code.push{f, [Cd.Atom.loc{1n}], Cd.Code.cut{[Atom.e()], c}}

# Pending arguments
# -----------------

# the label of an argument
def Atom.flag(dead: Bool) -> Cd.Atom:
  Cd.Atom.lab{Cd.Name.quan(dead)}

def Pend.is_raw(ds: List<&2, Pend>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{Pend.arg{t}, rest}:
      Bool.or(t, Pend.is_raw(rest))
    case Con{Pend.two{t}, rest}:
      Bool.or(t, Pend.is_raw(rest))
    case Con{Pend.field{t}, rest}:
      Bool.or(t, Pend.is_raw(rest))
    case Con{Pend.fields{_, t}, rest}:
      Bool.or(t, Pend.is_raw(rest))

# the arguments with no pair in one entry
def Pend.args(ds: List<&2, Pend>) -> List<&2, Pend>:
  match ds:
    case Con{Pend.two{+t}, rest}:
      Con{Pend.arg{t}, Con{Pend.arg{t}, rest}}
    case ds0:
      ds0

# the pending list of these arguments, from the one of ds
def Pend.args.ops(ds: List<&2, Pend>, p: Cd.Atom, +n: Nat, ops: List<&2, Op>) -> Ops:
  match ds:
    case Con{Pend.two{_}, _}:
      Ops{Con{Op.con{Cd.Atom.loc{2n+n}, Cd.Atom.loc{7n+n}},
          Con{Op.con{Cd.Atom.loc{3n+n}, Cd.Atom.loc{6n+n}},
          Con{Op.con{Atom.flag(False{}), Cd.Atom.loc{5n+n}},
          Con{Op.con{Cd.Atom.loc{4n+n}, Cd.Atom.loc{1n+n}},
          Con{Op.unpair{Cd.Atom.loc{n}},
          Con{Op.open{p}, ops}}}}}}, Cd.Atom.loc{8n+n}, 9n+n}
    case _:
      Ops{ops, p, n}

def Pend.leaf.of(o: Ops, t: Bool, c: Cd.Code) -> Cd.Code:
  match o:
    case Ops{ops, p, _}:
      Ops.code(ops, Cd.Code.push{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [p], Cd.Code.cut{[Atom.e()], c}})

# the code of a term that takes no argument apart, from its code c with no
# pending argument
def Pend.leaf(+ds: List<&2, Pend>, me: Maybe<&2, List<&2, Word(8n)>>, c: Cd.Code) -> Cd.Code:
  match ds me:
    case Nil{} None{}:
      c
    case Nil{} Some{_}:
      Cd.Code.cut{[Atom.e()], c}
    case Con{d, rest} _:
      Pend.leaf.of(Pend.args.ops(Con{d, rest}, Atom.p(), 3n, Nil{}), Pend.is_raw(Con{d, rest}), c)

# the arguments of a term that takes one: when none waits, the function's own
def Pend.some(ds: List<&2, Pend>) -> List<&2, Pend>:
  match ds:
    case Nil{}:
      [Pend.arg{False{}}]
    case ds0:
      ds0

# Functions
# ---------
#
# A term that takes an argument, with its next arguments in the pending list.

# the code of a function from the code c of its body, which finds the argument
# in the pending list
def Fun.code(dead: Bool, c: Cd.Code) -> Cd.Code:
  Cd.Code.con{Cd.Atom.loc{1n}, Cd.Atom.nil{},
    Cd.Code.con{Atom.flag(dead), Cd.Atom.loc{2n},
      Cd.Code.cut{[Atom.e(), Cd.Atom.loc{3n}, Cd.Atom.nil{}], c}}}

# the code of a term that is a value
def Out.value(s: List<&2, Bool>, +c: Cd.Code) -> Out:
  Out{s, c, c, Cd.Code.stuck{}, Spine.none{}}

# the code of a term that has to run
def Out.run(s: List<&2, Bool>, +c: Cd.Code) -> Out:
  Out{s, c, Cd.Code.exp{c, [Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, Cd.Code.stuck{}, Spine.none{}}

# the code of a call, from the code a of its arguments
def Out.call(s: List<&2, Bool>, +c: Cd.Code, a: Cd.Code, p: Spine) -> Out:
  Out{s, c, Cd.Code.exp{c, [Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}}, a, p}

def Out.leaf.with(ds: List<&2, Pend>, me: Maybe<&2, List<&2, Word(8n)>>, o: Out) -> Out:
  match o:
    case Out{s, c, _, _, _}:
      Out.value(s, Pend.leaf(ds, me, c))

# the code of a term that takes no argument apart, with the arguments ds
def Out.leaf(ds: List<&2, Pend>, me: Maybe<&2, List<&2, Word(8n)>>, o: Out) -> Out:
  match ds me:
    case Nil{} None{}:
      o
    case ds0 me0:
      Out.leaf.with(ds0, me0, o)

# a term that takes an argument, from its code c with its next arguments:
# with none, it is a value
def Fun.out(ds: List<&2, Pend>, me: Maybe<&2, List<&2, Word(8n)>>, +dead: Bool, s: List<&2, Bool>, c: Cd.Code) -> Out:
  match ds me:
    case Nil{} None{}:
      Out.value(s, Cd.Code.clo{dead, Fun.code(dead, c), [Atom.e()], Cd.Code.ret{Cd.Atom.loc{1n}}})
    case Nil{} Some{k}:
      Out.value(s, Cd.Code.more{Atom.p(), c, Cd.Code.pap{k, dead, Atom.all(), Cd.Code.ret{Cd.Atom.loc{3n}}}})
    case Con{_, _} _:
      Out.value(s, c)

# c, once x is Data when its binder says so
def Lam.data(q: Bk.Quan, x: Cd.Atom, c: Cd.Code) -> Cd.Code:
  match q:
    case Bk.Quan.Q2{}:
      Cd.Code.data{x, c}
    case _:
      c

# c, the code of a body that needs the variables s, with x as its variable 0
def Lam.bind(me: Maybe<&2, List<&2, Word(8n)>>, q: Bk.Quan, s: List<&2, Bool>, +x: Cd.Atom, n: Nat, ds: List<&2, Pend>, p: Cd.Atom, c: Cd.Code) -> Cd.Code:
  Lam.data(q, x, Ops.enter(me, Ops.bind(Mask.head(s), x, Atom.e(), n, Nil{}), ds, p, c))

# the arguments that a Lam leaves
def Lam.rest(ds: List<&2, Pend>) -> List<&2, Pend>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Pend.two{t}, rest}:
      Con{Pend.arg{t}, rest}
    case Con{_, rest}:
      rest

# whether the value of a Lam's variable is raw
def Lam.is_raw(dead: Bool, ds: List<&2, Pend>) -> Bool:
  match dead ds:
    case True{} _:
      True{}
    case False{} Con{Pend.arg{t}, _}:
      t
    case False{} Con{Pend.two{t}, _}:
      t
    case False{} Con{Pend.field{t}, _}:
      t
    case False{} _:
      False{}

# c when the argument of the label a is dead, or else live, and stuck when not
def Code.expect(dead: Bool, a: Cd.Atom, c: Cd.Code) -> Cd.Code:
  match dead:
    case True{}:
      Cd.Code.mat{a, Cd.Name.quan(True{}), c, Cd.Code.stuck{}}
    case False{}:
      Cd.Code.mat{a, Cd.Name.quan(True{}), Cd.Code.stuck{}, c}

def Lam.code(+me: Maybe<&2, List<&2, Word(8n)>>, +q: Bk.Quan, +ds: List<&2, Pend>, s: List<&2, Bool>, c: Cd.Code) -> Cd.Code:
  match ds:
    case Con{Pend.arg{_}, rest}:
      Cd.Code.open{Atom.p(), Code.expect(Cd.Quan.is_dead(q), Cd.Atom.loc{3n},
        Cd.Code.open{Cd.Atom.loc{4n}, Lam.bind(me, q, s, Cd.Atom.loc{5n}, 7n, rest, Cd.Atom.loc{6n}, c)})}
    case Con{Pend.two{t}, rest}:
      Cd.Code.open{Atom.p(), Cd.Code.split{Cd.Quan.is_dead(q), Cd.Atom.loc{3n},
        Cd.Code.con{Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Cd.Code.con{Atom.flag(False{}), Cd.Atom.loc{7n},
          Lam.bind(me, q, s, Cd.Atom.loc{5n}, 9n, Con{Pend.arg{t}, rest}, Cd.Atom.loc{8n}, c)}}}}
    case Con{Pend.field{_}, rest}:
      Cd.Code.open{Atom.p(), Lam.bind(me, q, s, Cd.Atom.loc{3n}, 5n, rest, Cd.Atom.loc{4n}, c)}
    case _:
      Cd.Code.stuck{}

# the arguments that a Prj leaves: the components of the next one
def Prj.rest(ds: List<&2, Pend>) -> List<&2, Pend>:
  match ds:
    case Con{Pend.arg{t}, rest}:
      Con{Pend.two{t}, rest}
    case Con{Pend.two{+t}, rest}:
      Con{Pend.two{t}, Con{Pend.arg{t}, rest}}
    case Con{Pend.fields{1n+n, +t}, rest}:
      Con{Pend.field{t}, Con{Pend.fields{n, t}, rest}}
    case _:
      Nil{}

def Prj.code(ds: List<&2, Pend>, c: Cd.Code) -> Cd.Code:
  match ds:
    case Con{Pend.arg{_}, _}:
      Cd.Code.open{Atom.p(), Code.expect(False{}, Cd.Atom.loc{3n}, Cd.Code.cut{[Atom.e(), Cd.Atom.loc{4n}, Atom.all()], c})}
    case Con{Pend.two{_}, _}:
      Cd.Code.open{Atom.p(), Cd.Code.split{False{}, Cd.Atom.loc{3n},
        Cd.Code.con{Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Cd.Code.con{Atom.flag(False{}), Cd.Atom.loc{7n},
          Cd.Code.con{Cd.Atom.loc{5n}, Cd.Atom.loc{8n}, Cd.Code.cut{[Atom.e(), Cd.Atom.loc{9n}, Atom.all()], c}}}}}}
    case Con{Pend.fields{1n+_, _}, _}:
      c
    case _:
      Cd.Code.stuck{}

# Matches
# -------

# how a Mat takes its next argument
type Mode is Data:
  # it stands alone
  Mode.one{}
  # it is the first component of a pair
  Mode.two{}
  # it is the head of a pair, whose rest is the n fields of a constructor
  Mode.case{n: Nat}
  # it is the label (), which the code knows
  Mode.unit{}
  # no program gets here
  Mode.none{}

def Mat.fields.end(ok: Bool) -> Maybe<&2, Nat>:
  match ok:
    case True{}:
      Some{0n}
    case False{}:
      None{}

def Mat.fields.lam(dead: Bool, n: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match dead n:
    case False{} Some{m}:
      Some{1n+m}
    case _ _:
      None{}

# how many fields the case h of a match takes, when it takes the live fields
# of one constructor first: a pair and a live Lam for each, then the label ()
def Mat.fields(h: Bk.Term) -> Maybe<&2, Nat>:
  match h:
    case Bk.Term.Prj{Bk.Term.Lam{q, b}}:
      Mat.fields.lam(Cd.Quan.is_dead(q), Mat.fields(b))
    case Bk.Term.Mat{k, _, Bk.Term.Efq{}}:
      Mat.fields.end(Sd.Name.is_eq(k, Cd.Name.unit()))
    case _:
      None{}

def Mat.mode.case(few: Bool, n: Nat) -> Mode:
  match few:
    case True{}:
      Mode.case{n}
    case False{}:
      Mode.two{}

# how a Mat whose case takes the fields n takes the next argument
def Mat.mode(ds: List<&2, Pend>, n: Maybe<&2, Nat>) -> Mode:
  match ds n:
    case Con{Pend.arg{_}, _} _:
      Mode.one{}
    case Con{Pend.two{_}, _} Some{+m}:
      Mat.mode.case(Nat.is_lt(m, 16n), m)
    case Con{Pend.two{_}, _} None{}:
      Mode.two{}
    case Con{Pend.fields{0n, _}, _} _:
      Mode.unit{}
    case _ _:
      Mode.none{}

# the arguments of the case
def Mat.hit(o: Mode, ds: List<&2, Pend>) -> List<&2, Pend>:
  match o ds:
    case Mode.two{} Con{Pend.two{t}, rest}:
      Con{Pend.arg{t}, rest}
    case Mode.case{n} Con{Pend.two{t}, rest}:
      Con{Pend.fields{n, t}, rest}
    case _ Con{_, rest}:
      rest
    case _ Nil{}:
      Nil{}

# the arguments of the default
def Mat.miss(o: Mode, ds: List<&2, Pend>) -> List<&2, Pend>:
  match o:
    case Mode.two{}:
      Pend.args(ds)
    case _:
      ds

# the n values from the level i, the last one first, before xs
def Atoms.from(n: Nat, +i: Nat, xs: List<&2, Cd.Atom>) -> List<&2, Cd.Atom>:
  match n:
    case 0n:
      xs
    case 1n+p:
      Atoms.from(p, 1n+i, Con{Cd.Atom.loc{i}, xs})

# the case of a constructor of n fields: its pending list is the fields, then
# the arguments that waited
def Mat.case.code(me: Maybe<&2, List<&2, Word(8n)>>, o: Ops, s: List<&2, Bool>, s2: List<&2, Bool>, ds: List<&2, Pend>, c: Cd.Code) -> Cd.Code:
  match o:
    case Ops{ops, p, n}:
      Ops.code(ops, Code.trim(me, s, s2, Atom.e(), n, ds, p, c))

# the code of Mat k h m, from the codes ch and cm of h and m, which need the
# variables sh and sm
def Mat.code(+me: Maybe<&2, List<&2, Word(8n)>>, +o: Mode, k: List<&2, Word(8n)>, +ds: List<&2, Pend>, +sh: List<&2, Bool>, ch: Cd.Code, +sm: List<&2, Bool>, cm: Cd.Code) -> Cd.Code:
  match o:
    case Mode.one{}:
      Cd.Code.open{Atom.p(), Code.expect(False{}, Cd.Atom.loc{3n}, Cd.Code.open{Cd.Atom.loc{4n},
        Cd.Code.mat{Cd.Atom.loc{5n}, k,
          Code.trim(me, sh, sm, Atom.e(), 7n, Mat.hit(o, ds), Cd.Atom.loc{6n}, ch),
          Code.trim(me, sm, sh, Atom.e(), 7n, Mat.miss(o, ds), Atom.p(), cm)}})}
    case Mode.two{}:
      Cd.Code.open{Atom.p(), Cd.Code.split{False{}, Cd.Atom.loc{3n},
        Cd.Code.con{Cd.Atom.loc{6n}, Cd.Atom.loc{4n}, Cd.Code.con{Atom.flag(False{}), Cd.Atom.loc{7n},
          Cd.Code.mat{Cd.Atom.loc{5n}, k,
            Code.trim(me, sh, sm, Atom.e(), 9n, Mat.hit(o, ds), Cd.Atom.loc{8n}, ch),
            Cd.Code.con{Cd.Atom.loc{5n}, Cd.Atom.loc{8n}, Cd.Code.con{Atom.flag(False{}), Cd.Atom.loc{9n},
              Code.trim(me, sm, sh, Atom.e(), 11n, Mat.miss(o, ds), Cd.Atom.loc{10n}, cm)}}}}}}}
    case Mode.case{+n}:
      Cd.Code.open{Atom.p(), Cd.Code.case{Cd.Atom.loc{3n}, k, n,
        Mat.case.code(me, Ops.rebuild(Atoms.from(n, 5n, Nil{}), Cd.Atom.loc{4n}, Nat.add(5n, n), Nil{}), sh, sm, Mat.hit(o, ds), ch),
        Code.trim(me, sm, sh, Atom.e(), 5n, Mat.miss(o, ds), Atom.p(), cm)}}
    case Mode.unit{}:
      Code.enter(Mat.hit(o, ds), me, Atom.e(), Atom.p(), ch)
    case Mode.none{}:
      Cd.Code.stuck{}

# the variables that it needs
def Mat.needs(o: Mode, sh: List<&2, Bool>, sm: List<&2, Bool>) -> List<&2, Bool>:
  match o:
    case Mode.unit{}:
      sh
    case Mode.none{}:
      Nil{}
    case _:
      Mask.or(sh, sm)

def Mat.out(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Pend>, +o: Mode, k: List<&2, Word(8n)>, h: Out, m: Out) -> Out:
  match h m:
    case Out{+sh, ch, _, _, _} Out{+sm, cm, _, _, _}:
      Fun.out(ds, me, False{}, Mat.needs(o, sh, sm), Mat.code(me, o, k, Pend.some(ds), sh, ch, sm, cm))

def Lam.out(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Pend>, +q: Bk.Quan, b: Out) -> Out:
  match b:
    case Out{+s, c, _, _, _}:
      Fun.out(ds, me, Cd.Quan.is_dead(q), Mask.tail(s), Lam.code(me, q, Pend.some(ds), s, c))

def Prj.out(+me: Maybe<&2, List<&2, Word(8n)>>, +ds: List<&2, Pend>, h: Out) -> Out:
  match h:
    case Out{s, c, _, _, _}:
      Fun.out(ds, me, False{}, s, Prj.code(Pend.some(ds), c))

# Applications
# ------------

# how App q f x is run
type Call is Data:
  # x is a variable that f, a case tree, takes: with its position when it has a
  # binder; t: its value is raw
  Call.arg{v: Maybe<&2, Nat>, t: Bool}
  # f and x run first
  Call.run{}

def Call.mode.raw(raw_ok: Bool, v: Maybe<&2, Nat>) -> Call:
  match raw_ok:
    case True{}:
      Call.arg{v, True{}}
    case False{}:
      Call.run{}

# raw_ok: a raw value may be the argument
def Call.mode.var(raw_ok: Bool, v: Nat, t: Maybe<&2, Bool>) -> Call:
  match t:
    case Some{False{}}:
      Call.arg{Some{v}, False{}}
    case Some{True{}}:
      Call.mode.raw(raw_ok, Some{v})
    case None{}:
      Call.mode.raw(raw_ok, None{})

def Call.mode(takes: Bool, raw_ok: Bool, x: Bk.Term, tn: List<&2, Bool>) -> Call:
  match takes x:
    case True{} Bk.Term.Var{+v}:
      Call.mode.var(raw_ok, v, List.get(&2, Bool, tn, v))
    case _ _:
      Call.run{}

# the arguments of f
def Call.args(o: Call, ds: List<&2, Pend>) -> List<&2, Pend>:
  match o:
    case Call.arg{_, t}:
      Con{Pend.arg{t}, Pend.args(ds)}
    case Call.run{}:
      Nil{}

def Call.in_tree(o: Call, me: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match o:
    case Call.arg{_, _}:
      me
    case Call.run{}:
      None{}

def Me.tree(me: Maybe<&2, List<&2, Word(8n)>>) -> Bool:
  match me:
    case Some{_}:
      True{}
    case None{}:
      False{}

def Call.arg.enter(me: Maybe<&2, List<&2, Word(8n)>>, o: Ops, dead: Bool, s: List<&2, Bool>, v: List<&2, Bool>, x: Cd.Atom, ds: List<&2, Pend>, c: Cd.Code) -> Cd.Code:
  match o:
    case Ops{ops, p, +n}:
      Ops.code(ops, Cd.Code.con{x, p, Cd.Code.con{Atom.flag(dead), Cd.Atom.loc{n},
        Code.trim(me, s, v, Atom.e(), 2n+n, ds, Cd.Atom.loc{1n+n}, c)}})

def Call.arg.found(+me: Maybe<&2, List<&2, Word(8n)>>, o: Ops, dead: Bool, s: List<&2, Bool>, v: List<&2, Bool>, +t: Bool, +ds: List<&2, Pend>, c: Cd.Code) -> Cd.Code:
  match o:
    case Ops{ops, x, n}:
      Call.arg.enter(me, Pend.args.ops(ds, Atom.p(), n, ops), dead, s, v, x, Con{Pend.arg{t}, Pend.args(ds)}, c)

# the code of App q f x from the code c of f, which needs the variables s
def Call.arg.code(+me: Maybe<&2, List<&2, Word(8n)>>, v: Maybe<&2, Nat>, dead: Bool, +s: List<&2, Bool>, t: Bool, +ds: List<&2, Pend>, c: Cd.Code) -> Cd.Code:
  match v:
    case Some{+i}:
      +one = Mask.one(i)
      Call.arg.found(me, Ops.entry(Mask.rank(s, i), Atom.e(), 3n, Nil{}), dead, s, one, t, ds, c)
    case None{}:
      Call.arg.found(me, Ops{Nil{}, Cd.Atom.bad{}, 3n}, dead, s, Nil{}, t, ds, c)

def Call.arg.needs(v: Maybe<&2, Nat>, s: List<&2, Bool>) -> List<&2, Bool>:
  match v:
    case Some{i}:
      Mask.or(s, Mask.one(i))
    case None{}:
      s

# the code c has the variable in front of the arguments that wait
def Call.arg.out(ds: List<&2, Pend>, me: Maybe<&2, List<&2, Word(8n)>>, s: List<&2, Bool>, c: Cd.Code) -> Out:
  match ds me:
    case Nil{} None{}:
      Out.run(s, Cd.Code.cut{[Atom.e(), Cd.Atom.nil{}, Cd.Atom.nil{}], c})
    case _ _:
      Out.value(s, c)

# the code of a call of k with the arguments ds, from the list l of their values,
# the last one first; as: the arguments after them
def Spine.call(ds: List<&2, Bool>, l: Cd.Atom, +n: Nat, k: List<&2, Word(8n)>, as: List<&2, Cd.Atom>) -> Cd.Code:
  match ds:
    case Nil{}:
      Cd.Code.call{k, as}
    case Con{d, rest}:
      Cd.Code.open{l, Spine.call(rest, Cd.Atom.loc{1n+n}, 2n+n, k, Con{Atom.flag(d), Con{Cd.Atom.loc{n}, as}})}

# the code of a frame that waits for the first argument of a call
def Spine.first() -> Cd.Code:
  Cd.Code.con{Cd.Atom.loc{0n}, Cd.Atom.nil{}, Cd.Code.ret{Cd.Atom.loc{1n}}}

# the code of a frame that has the list of the arguments before, and waits
# for the next one
def Spine.next() -> Cd.Code:
  Cd.Code.con{Cd.Atom.loc{1n}, Cd.Atom.loc{0n}, Cd.Code.ret{Cd.Atom.loc{2n}}}

# the code of the arguments of a call: a, the code of the arguments ds, and x,
# the code of the next one; a needs the variables sf, and x needs sx
def Spine.args(ds: List<&2, Bool>, +sf: List<&2, Bool>, a: Cd.Code, +sx: List<&2, Bool>, x: Cd.Code) -> Cd.Code:
  match ds:
    case Nil{}:
      Cd.Code.push{Spine.first(), Nil{}, x}
    case Con{_, _}:
      Code.wait(sx, sf, Code.then(Spine.next(), x), a)

# the code of the call: x is the code of its last argument, and a that of all of
# them, which are dead or not as d and ds say
def Spine.run(ds: List<&2, Bool>, k: List<&2, Word(8n)>, d: Bool, a: Cd.Code, x: Cd.Code) -> Cd.Code:
  match ds:
    case Nil{}:
      Cd.Code.push{Cd.Code.call{k, [Atom.flag(d), Cd.Atom.loc{0n}]}, Nil{}, x}
    case Con{e, rest}:
      Cd.Code.push{Spine.call(Con{d, Con{e, rest}}, Atom.e(), 1n, k, Nil{}), Nil{}, a}

def Spine.out(+ds: List<&2, Bool>, +k: List<&2, Word(8n)>, r: Nat, +d: Bool, s: List<&2, Bool>, +a: Cd.Code, x: Cd.Code) -> Out:
  Out.call(s, Spine.run(ds, k, d, a, x), a, Spine.of{k, Con{d, ds}, r})

# App q f x when f and x run first; x: the code of the argument
def Call.run.out(+dead: Bool, p: Spine, +sf: List<&2, Bool>, cf: Cd.Code, af: Cd.Code, +sx: List<&2, Bool>, +x: Cd.Code) -> Out:
  match p:
    case Spine.of{k, +ds, 1n+r}:
      Spine.out(ds, k, r, dead, Mask.or(sf, sx), Spine.args(ds, sf, af, sx, x), x)
    case _:
      Out.run(Mask.or(sf, sx), Code.wait(sx, sf, Code.then(Cd.Code.app{dead, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, x), cf))

def Code.pick(raw: Bool, c: Cd.Code, r: Cd.Code) -> Cd.Code:
  match raw:
    case True{}:
      r
    case False{}:
      c

def App.out(+me: Maybe<&2, List<&2, Word(8n)>>, o: Call, +dead: Bool, +ds: List<&2, Pend>, f: Out, x: Out) -> Out:
  match o f x:
    case Call.arg{+v, t} Out{+s, c, _, _, _} _:
      Call.arg.out(ds, me, Call.arg.needs(v, s), Call.arg.code(me, v, dead, s, t, ds, c))
    case Call.run{} Out{sf, cf, _, af, p} Out{sx, cx, rx, _, _}:
      Out.leaf(ds, me, Call.run.out(dead, p, sf, cf, af, sx, Code.pick(dead, cx, rx)))

# Other terms
# -----------

# the code of the variable i
def Var.out(i: Nat, t: Maybe<&2, Bool>) -> Out:
  match t:
    case Some{False{}}:
      Out.value(Mask.one(i), Cd.Code.open{Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}})
    case Some{True{}}:
      Out{Mask.one(i), Cd.Code.open{Atom.e(), Cd.Code.eval{Cd.Atom.loc{1n}}}, Cd.Code.open{Atom.e(), Cd.Code.ret{Cd.Atom.loc{1n}}},
        Cd.Code.stuck{}, Spine.none{}}
    case None{}:
      Out{Nil{}, Cd.Code.stuck{}, Cd.Code.ret{Cd.Atom.bad{}}, Cd.Code.stuck{}, Spine.none{}}

def Ref.out(+k: List<&2, Word(8n)>, g: Maybe<&2, Sig>) -> Out:
  match g:
    case Some{Sig.fun{n}}:
      Out{Nil{}, Cd.Code.ret{Cd.Atom.glo{k}}, Cd.Code.ret{Cd.Atom.glo{k}}, Cd.Code.ret{Cd.Atom.nil{}}, Spine.of{k, Nil{}, n}}
    case Some{Sig.run{}}:
      Out.run(Nil{}, Cd.Code.jump{k})
    case None{}:
      Out.run(Nil{}, Cd.Code.stuck{})

def Ann.out(x: Out) -> Out:
  match x:
    case Out{s, c, _, _, _}:
      Out.run(s, c)

def Let.dead(has: Bool, +sf: List<&2, Bool>, cf: Cd.Code, +sv: List<&2, Bool>, rv: Cd.Code) -> Out:
  match has:
    case True{}:
      +s = Mask.tail(sf)
      Out.run(Mask.or(s, sv), Code.wait(s, sv, Lam.bind(None{}, Bk.Quan.Q0{}, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Atom.p(), cf), rv))
    case False{}:
      Out.run(Mask.tail(sf), cf)

def Let.live(+q: Bk.Quan, +sf: List<&2, Bool>, cf: Cd.Code, +sv: List<&2, Bool>, cv: Cd.Code) -> Out:
  +s = Mask.tail(sf)
  Out.run(Mask.or(s, sv), Code.wait(s, sv, Lam.bind(None{}, q, sf, Cd.Atom.loc{1n}, 2n, Nil{}, Atom.p(), cf), cv))

def Let.out(+q: Bk.Quan, v: Out, f: Out) -> Out:
  match q v f:
    case Bk.Quan.Q0{} Out{sv, _, rv, _, _} Out{+sf, cf, _, _, _}:
      Let.dead(Mask.head(sf), sf, cf, sv, rv)
    case q1 Out{sv, cv, _, _, _} Out{sf, cf, _, _, _}:
      Let.live(q1, sf, cf, sv, cv)

# the constant that the code c ends with
def Code.const(c: Cd.Code) -> Maybe<&2, Cd.Val>:
  match c:
    case Cd.Code.ret{Cd.Atom.lab{k}}:
      Some{Cd.Val.lab{k}}
    case Cd.Code.ret{Cd.Atom.rfl{}}:
      Some{Cd.Val.rfl{}}
    case Cd.Code.lit{v}:
      Some{v}
    case _:
      None{}

# the pair of two constants, when its first component is live
def Tup.const(q: Bk.Quan, a: Maybe<&2, Cd.Val>, b: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match q a b:
    case Bk.Quan.Q0{} _ _:
      None{}
    case q1 Some{x} Some{y}:
      Some{Cd.Val.tup{q1, x, y}}
    case _ _ _:
      None{}

def Tup.out.of(v: Maybe<&2, Cd.Val>, +q: Bk.Quan, +sa: List<&2, Bool>, ca: Cd.Code, +ra: Cd.Code, +sb: List<&2, Bool>, cb: Cd.Code, rb: Cd.Code) -> Out:
  match v:
    case Some{x}:
      Out.value(Nil{}, Cd.Code.lit{x})
    case None{}:
      Out{Mask.or(sa, sb),
        Code.wait(sb, sa, Code.then(Cd.Code.pair_b(q), cb), Code.pick(Cd.Quan.is_dead(q), ca, ra)),
        Code.wait(sb, sa, Code.then(Cd.Code.pair_b(q), rb), ra),
        Cd.Code.stuck{}, Spine.none{}}

# A pair of labels, of Rfl and of such pairs is one constant. (The raw code of
# another term makes a thunk of it.)
def Tup.out(+q: Bk.Quan, a: Out, b: Out) -> Out:
  match a b:
    case Out{sa, ca, +ra, _, _} Out{sb, cb, +rb, _, _}:
      Tup.out.of(Tup.const(q, Code.const(ra), Code.const(rb)), q, sa, ca, ra, sb, cb, rb)

def Rwt.out(e: Out, f: Out) -> Out:
  match e f:
    case Out{+se, ce, _, _, _} Out{+sf, cf, _, _, _}:
      Out.run(Mask.or(se, sf), Code.wait(sf, se, Cd.Code.rfl{Cd.Atom.loc{1n}, Cd.Code.cut{[Atom.e()], cf}}, ce))

def Min.out(a: Out, b: Out) -> Out:
  match a b:
    case Out{+sa, ca, _, _, _} Out{+sb, cb, _, _, _}:
      Out.run(Mask.or(sa, sb), Code.wait(sb, sa, Code.then(Cd.Code.min{Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, cb), ca))

# Terms
# -----

def Head.takes(h: Maybe<&2, Bool>, f: Bk.Term) -> Bool:
  match h:
    case Some{b}:
      b
    case None{}:
      El.Term.takes(El.Term.head(f))

# the code of the term t with the arguments ds. sg: the defs. tn: which
# variables are tainted. tree: the tree mode. hd: whether the head of the
# spine t takes an argument, when the caller knows it
def Term.out(+sg: Nm.Trie<Sig>, t: Bk.Term, +tn: List<&2, Bool>, +me: Maybe<&2, List<&2, Word(8n)>>, hd: Maybe<&2, Bool>, +ds: List<&2, Pend>) -> Out:
  match t:
    case Bk.Term.Var{+i}:
      Out.leaf(ds, me, Var.out(i, List.get(&2, Bool, tn, i)))
    case Bk.Term.Ref{+k}:
      Out.leaf(ds, me, Ref.out(k, Nm.Trie.get(Sig, k, sg)))
    case Bk.Term.Ann{x, _}:
      Out.leaf(ds, me, Ann.out(Term.out(sg, x, tn, None{}, None{}, Nil{})))
    case Bk.Term.Let{+q, v, f}:
      Out.leaf(ds, me, Let.out(q, Term.out(sg, v, tn, None{}, None{}, Nil{}), Term.out(sg, f, Con{Cd.Quan.is_dead(q), tn}, None{}, None{}, Nil{})))
    case Bk.Term.Min{a, b}:
      Out.leaf(ds, me, Min.out(Term.out(sg, a, tn, None{}, None{}, Nil{}), Term.out(sg, b, tn, None{}, None{}, Nil{})))
    case Bk.Term.Lam{+q, b}:
      +ds1 = Pend.some(ds)
      Lam.out(me, ds, q, Term.out(sg, b, Con{Lam.is_raw(Cd.Quan.is_dead(q), ds1), tn}, me, None{}, Lam.rest(ds1)))
    case Bk.Term.App{+q, +f, +x}:
      +tk = Head.takes(hd, f)
      +dead = Cd.Quan.is_dead(q)
      +o = Call.mode(tk, Bool.or(Me.tree(me), dead), x, tn)
      App.out(me, o, dead, ds, Term.out(sg, f, tn, Call.in_tree(o, me), Some{tk}, Call.args(o, ds)), Term.out(sg, x, tn, None{}, None{}, Nil{}))
    case Bk.Term.Tup{+q, a, b}:
      Out.leaf(ds, me, Tup.out(q, Term.out(sg, a, tn, None{}, None{}, Nil{}), Term.out(sg, b, tn, None{}, None{}, Nil{})))
    case Bk.Term.Prj{h}:
      Prj.out(me, ds, Term.out(sg, h, tn, me, None{}, Prj.rest(Pend.some(ds))))
    case Bk.Term.Mat{k, +h, m}:
      +ds1 = Pend.some(ds)
      +o = Mat.mode(ds1, Mat.fields(h))
      Mat.out(me, ds, o, k, Term.out(sg, h, tn, me, None{}, Mat.hit(o, ds1)), Term.out(sg, m, tn, me, None{}, Mat.miss(o, ds1)))
    case Bk.Term.Efq{}:
      Fun.out(ds, me, False{}, Nil{}, Cd.Code.stuck{})
    case Bk.Term.Lab{k}:
      Out.leaf(ds, me, Out.value(Nil{}, Cd.Code.ret{Cd.Atom.lab{k}}))
    case Bk.Term.Rfl{}:
      Out.leaf(ds, me, Out.value(Nil{}, Cd.Code.ret{Cd.Atom.rfl{}}))
    case Bk.Term.Rwt{e, _, f}:
      Out.leaf(ds, me, Rwt.out(Term.out(sg, e, tn, None{}, None{}, Nil{}), Term.out(sg, f, tn, None{}, None{}, Nil{})))
    case _:
      Out.leaf(ds, me, Out.value(Nil{}, Cd.Code.ret{Cd.Atom.opq{}}))

# Programs
# --------

# the number of arguments: None{} when no path ends
def Arity.lam(n: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match n:
    case Some{m}:
      Some{1n+m}
    case None{}:
      None{}

def Arity.prj(n: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match n:
    case Some{2n+m}:
      Some{1n+m}
    case Some{_}:
      Some{1n}
    case None{}:
      None{}

def Arity.mat(h: Maybe<&2, Nat>, m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match h m:
    case Some{x} Some{0n}:
      Some{1n}
    case Some{x} Some{1n+y}:
      Some{1n+Nat.min(x, y)}
    case Some{x} None{}:
      Some{1n+x}
    case None{} Some{0n}:
      Some{1n}
    case None{} Some{1n+y}:
      Some{1n+y}
    case None{} None{}:
      None{}

def Arity.app(n: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match n:
    case Some{1n+m}:
      Some{m}
    case r:
      r

# with fewer arguments, the walk of the case tree t waits or finds no case
def Term.arity(t: Bk.Term) -> Maybe<&2, Nat>:
  match t:
    case Bk.Term.Lam{_, b}:
      Arity.lam(Term.arity(b))
    case Bk.Term.Prj{h}:
      Arity.prj(Term.arity(h))
    case Bk.Term.Mat{_, h, m}:
      Arity.mat(Term.arity(h), Term.arity(m))
    case Bk.Term.Efq{}:
      None{}
    case Bk.Term.App{_, f, Bk.Term.Var{_}}:
      Arity.app(Term.arity(f))
    case _:
      Some{0n}

# the most arguments that a call gives at once
def Sig.limit() -> Nat:
  16n

def Sig.of(takes: Bool, n: Maybe<&2, Nat>) -> Sig:
  match takes n:
    case True{} Some{1n+m}:
      Sig.fun{Nat.min(1n+m, Sig.limit())}
    case True{} _:
      Sig.fun{1n}
    case False{} _:
      Sig.run{}

# Whether a def of the body t is a function: its walk needs an argument
# (El.Eval.callWalk). The body can also be a call of a case tree with variables
# that no binder has: Eval walks into it.
def Term.is_fun(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.App{q, f, Bk.Term.Var{v}}:
      El.Eval.waits(El.Eval.walk(Bk.Term.App{q, f, Bk.Term.Var{v}}, Nil{}, Nil{}))
    case t0:
      El.Term.takes(t0)

# the signatures of ds: the first def of a name counts
def Sigs.of(ds: List<&2, Bk.Def>) -> Nm.Trie<Sig>:
  match ds:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{Bk.Def{k, _, +v, _}, rest}:
      Nm.Trie.set(Sig, k, Some{Sig.of(Term.is_fun(v), Term.arity(v))}, Sigs.of(rest))

# whether the argument is dead that the walk of t needs after n variables
def Term.dead_at(t: Bk.Term, n: Nat) -> Bool:
  match t n:
    case Bk.Term.Lam{q, _} 0n:
      Cd.Quan.is_dead(q)
    case Bk.Term.Lam{_, b} 1n+m:
      Term.dead_at(b, m)
    case Bk.Term.App{_, f, Bk.Term.Var{_}} m:
      Term.dead_at(f, 1n+m)
    case _ _:
      False{}

def Term.is_dead_fun(t: Bk.Term) -> Bool:
  Term.dead_at(t, 0n)

def Out.code(o: Out) -> Cd.Code:
  match o:
    case Out{_, c, _, _, _}:
      c

def Def.code.of(g: Sig, +sg: Nm.Trie<Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term) -> Cd.Def:
  match g:
    case Sig.fun{_}:
      Cd.Def.fun{k, Term.is_dead_fun(v), Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.loc{0n}, Cd.Atom.loc{0n}], Out.code(Term.out(sg, v, Nil{}, Some{k}, None{}, [Pend.arg{False{}}]))}}
    case Sig.run{}:
      Cd.Def.run{k, Cd.Code.cut{[Cd.Atom.nil{}, Cd.Atom.nil{}, Cd.Atom.nil{}], Out.code(Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{}))}}

# the code of a def
def Def.code(+sg: Nm.Trie<Sig>, d: Bk.Def) -> Cd.Def:
  match d:
    case Bk.Def{k, _, +v, _}:
      Def.code.of(Sig.of(Term.is_fun(v), Term.arity(v)), sg, k, v)

def Book.code.go(ds: List<&2, Bk.Def>, +sg: Nm.Trie<Sig>) -> List<&2, Cd.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Def.code(sg, d), Book.code.go(rest, sg)}

# the code of the book ds
def Book.code(+ds: List<&2, Bk.Def>) -> List<&2, Cd.Def>:
  Book.code.go(ds, Sigs.of(ds))

# the code that calls the def k with the value 0 of the environment
def Book.start(sg: Nm.Trie<Sig>, +k: List<&2, Word(8n)>) -> Cd.Code:
  Cd.Code.push{Cd.Code.app{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Cd.Atom.loc{0n}],
    Cd.Code.cut{[Cd.Atom.nil{}], Out.code(Ref.out(k, Nm.Trie.get(Sig, k, sg)))}}
