import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El

# Code
# ====
#
# The compiler's middle language: the code of an abstract machine with an
# environment and a stack of frames. A code names the values of its
# environment by their levels (0 is the first), and each instruction that
# binds a value puts it at the end. A code that a function, a thunk or a
# frame holds starts with the values that it captured; a function's argument,
# and the value that a frame waited for, come after them.

# Types
# -----

type Atom is Data:
  # the value at the level i
  Atom.loc{i: Nat}
  Atom.lab{k: List<&2, Word(8n)>}
  Atom.rfl{}
  # a type, which no program can look into
  Atom.opq{}
  # the list of no values
  Atom.nil{}
  # the def k, a function
  Atom.glo{k: List<&2, Word(8n)>}
  # the thunk of a variable that has no binder: it is stuck when it runs
  Atom.bad{}

type Code is Data:
  # end with the value a
  Code.ret{a: Atom}
  # end with the constant v, which is Data
  Code.lit{v: Val}
  # end with the value of the unevaluated a
  Code.eval{a: Atom}
  # call the function f; d: x is dead
  Code.app{d: Bool, f: Atom, x: Atom}
  # call the function f with the list p of its arguments: each comes after a
  # label, Q0 when it is dead. t: a live argument is unevaluated, and runs first
  Code.apply{t: Bool, f: Atom, p: Atom}
  # call the def k, a function, with arguments: as has a label and a value for
  # each (Code.apply)
  Code.call{k: List<&2, Word(8n)>, as: List<&2, Atom>}
  # go on with the def k, which is no function
  Code.jump{k: List<&2, Word(8n)>}
  # run c with a frame of the code f
  Code.push{f: Code, as: List<&2, Atom>, c: Code}
  # bind a pair, a list of values, a function (d: of a dead argument), a thunk
  Code.tup{q: Bk.Quan, a: Atom, b: Atom, c: Code}
  Code.con{a: Atom, b: Atom, c: Code}
  Code.clo{d: Bool, f: Code, as: List<&2, Atom>, c: Code}
  Code.exp{f: Code, as: List<&2, Atom>, c: Code}
  # bind the def k on the list a of its first arguments; d: the next one is dead
  Code.pap{k: List<&2, Word(8n)>, d: Bool, a: Atom, c: Code}
  # bind the head and the tail of the list a
  Code.open{a: Atom, c: Code}
  # bind the components of a, a pair whose first component is dead (d) or not
  Code.split{d: Bool, a: Atom, c: Code}
  # bind the name of the first component's quantity (Q0 when dead, else Q1),
  # and the components
  Code.unpair{a: Atom, c: Code}
  # a must be Data
  Code.data{a: Atom, c: Code}
  # h if a is the label k, else m
  Code.mat{a: Atom, k: List<&2, Word(8n)>, h: Code, m: Code}
  # h with its n fields if a is the constructor k, else m
  Code.case{a: Atom, k: List<&2, Word(8n)>, n: Nat, h: Code, m: Code}
  # a must be Rfl
  Code.rfl{a: Atom, c: Code}
  # end with the label that a and b meet at
  Code.min{a: Atom, b: Atom}
  # go on with only the values as
  Code.cut{as: List<&2, Atom>, c: Code}
  # h when the list a has a value, else m
  Code.more{a: Atom, h: Code, m: Code}
  Code.stuck{}

type Val is Data:
  Val.lab{k: List<&2, Word(8n)>}
  Val.rfl{}
  Val.opq{}
  Val.tup{q: Bk.Quan, a: Val, b: Val}
  Val.fun{d: Bool, f: Code, vs: Val}
  Val.exp{f: Code, vs: Val}
  # the function that the def k is once it has the list vs of its first arguments,
  # each after its label (Code.apply). The next one is dead (d) or not
  Val.pap{k: List<&2, Word(8n)>, d: Bool, vs: Val}
  # a list of values: what an environment is, and what a code captures
  Val.nil{}
  Val.con{a: Val, b: Val}

type Frame is Data:
  Frame{f: Code, vs: Val}

type State is Data:
  State{c: Code, e: Val, fs: List<&2, Frame>}

type Step is Data:
  Step.next{s: State}
  # the last value
  Step.done{v: Val}
  # the program has no result
  Step.stuck{}
  # no code of the compiler does this
  Step.wrong{}

# a def of a program
type Def is Data:
  # a function, whose first argument is dead (d) or not: its code starts with the
  # list of its arguments. With too few of them it ends with Val.pap
  Def.fun{k: List<&2, Word(8n)>, d: Bool, c: Code}
  # a code to run, which starts with the list of no values
  Def.run{k: List<&2, Word(8n)>, c: Code}

# Names
# -----

# the name "()" of the label that ends the fields of a constructor
def Name.unit() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(40), Sd.Byte.from_u32(41)]

# the name of the quantity of a component
def Name.quan(dead: Bool) -> List<&2, Word(8n)>:
  match dead:
    case True{}:
      El.Quan.name(Bk.Quan.Q0{})
    case False{}:
      El.Quan.name(Bk.Quan.Q1{})

# Values
# ------

# the value at the level i
def Val.at(e: Val, i: Nat) -> Maybe<&2, Val>:
  match e:
    case Val.con{a, b}:
      match i:
        case 0n:
          Some{a}
        case 1n+p:
          Val.at(b, p)
    case _:
      None{}

# the values of e, then x
def Val.snoc(e: Val, x: Val) -> Val:
  match e:
    case Val.con{a, b}:
      Val.con{a, Val.snoc(b, x)}
    case _:
      Val.con{x, Val.nil{}}

# the values of e, then those of vs
def Val.append(e: Val, vs: Val) -> Val:
  match e:
    case Val.con{a, b}:
      Val.con{a, Val.append(b, vs)}
    case _:
      vs

def Quan.is_dead(q: Bk.Quan) -> Bool:
  match q:
    case Bk.Quan.Q0{}:
      True{}
    case _:
      False{}

# v is Data (El.Term.is_data): it holds no function, type or thunk, but in
# dead components
def Val.is_data(v: Val) -> Bool:
  match v:
    case Val.lab{_}:
      True{}
    case Val.rfl{}:
      True{}
    case Val.tup{q, a, b}:
      Bool.or(Quan.is_dead(q), Val.is_data(a)) && Val.is_data(b)
    case _:
      False{}

def Val.is_unit(v: Val) -> Bool:
  match v:
    case Val.lab{k}:
      Sd.Name.is_eq(k, Name.unit())
    case _:
      False{}

def Val.fields.end(ok: Bool) -> Maybe<&2, Val>:
  match ok:
    case True{}:
      Some{Val.nil{}}
    case False{}:
      None{}

def Val.fields.con(dead: Bool, a: Val, r: Maybe<&2, Val>) -> Maybe<&2, Val>:
  match dead r:
    case False{} Some{vs}:
      Some{Val.con{a, vs}}
    case _ _:
      None{}

# the n fields that v is: n live pairs that end with the label ()
def Val.fields(n: Nat, v: Val) -> Maybe<&2, Val>:
  match n v:
    case 0n v0:
      Val.fields.end(Val.is_unit(v0))
    case 1n+p Val.tup{q, a, b}:
      Val.fields.con(Quan.is_dead(q), a, Val.fields(p, b))
    case _ _:
      None{}

# Program
# -------

def Def.find.if(hit: Bool, d: Def, rest: Unit -> Maybe<&2, Def>) -> Maybe<&2, Def>:
  match hit:
    case True{}:
      Some{d}
    case False{}:
      rest(Unit{})

def Def.name(d: Def) -> List<&2, Word(8n)>:
  match d:
    case Def.fun{k, _, _}:
      k
    case Def.run{k, _}:
      k

# the first def of the name k
def Def.find(ds: List<&2, Def>, +k: List<&2, Word(8n)>) -> Maybe<&2, Def>:
  match ds:
    case Nil{}:
      None{}
    case Con{+d, rest}:
      Def.find.if(Sd.Name.is_eq(Def.name(d), k), d, u => Def.find(rest, k))

def Val.glo(d: Maybe<&2, Def>) -> Maybe<&2, Val>:
  match d:
    case Some{Def.fun{k, dead, _}}:
      Some{Val.pap{k, dead, Val.nil{}}}
    case _:
      None{}

# the value of an atom
def Atom.val(+ds: List<&2, Def>, e: Val, a: Atom) -> Maybe<&2, Val>:
  match a:
    case Atom.loc{i}:
      Val.at(e, i)
    case Atom.lab{k}:
      Some{Val.lab{k}}
    case Atom.rfl{}:
      Some{Val.rfl{}}
    case Atom.opq{}:
      Some{Val.opq{}}
    case Atom.nil{}:
      Some{Val.nil{}}
    case Atom.glo{k}:
      Val.glo(Def.find(ds, k))
    case Atom.bad{}:
      Some{Val.exp{Code.stuck{}, Val.nil{}}}

def Atom.vals.con(a: Maybe<&2, Val>, b: Maybe<&2, Val>) -> Maybe<&2, Val>:
  match a b:
    case Some{x} Some{xs}:
      Some{Val.con{x, xs}}
    case _ _:
      None{}

# the list of the values of the atoms
def Atom.vals(+ds: List<&2, Def>, +e: Val, as: List<&2, Atom>) -> Maybe<&2, Val>:
  match as:
    case Nil{}:
      Some{Val.nil{}}
    case Con{a, rest}:
      Atom.vals.con(Atom.val(ds, e, a), Atom.vals(ds, e, rest))

# Steps
# -----

# the code of a frame that holds the first component of a pair of the
# quantity q, and waits for the second
def Code.pair_b(q: Bk.Quan) -> Code:
  Code.tup{q, Atom.loc{0n}, Atom.loc{1n}, Code.ret{Atom.loc{2n}}}

# the code of a frame that holds the unevaluated second component, and waits
# for the first
def Code.pair_a(q: Bk.Quan) -> Code:
  Code.push{Code.pair_b(q), [Atom.loc{1n}], Code.eval{Atom.loc{0n}}}

# end with the value v
def Step.ret(v: Val, fs: List<&2, Frame>) -> Step:
  match fs:
    case Nil{}:
      Step.done{v}
    case Con{Frame{f, vs}, rest}:
      Step.next{State{f, Val.snoc(vs, v), rest}}

# end with the constant v: a pair is built from its components
def Step.lit(v: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.tup{q, a, b}:
      Step.next{State{Code.lit{a}, Val.nil{}, Con{Frame{Code.push{Code.pair_b(q), [Atom.loc{0n}], Code.lit{b}}, Val.nil{}}, fs}}}
    case v0:
      Step.ret(v0, fs)

# end with the value of the unevaluated v, a pair of the quantity q when
# dead: only its second component runs
def Step.eval.tup(dead: Bool, q: Bk.Quan, a: Val, b: Val, fs: List<&2, Frame>) -> Step:
  match dead:
    case True{}:
      Step.next{State{Code.eval{Atom.loc{0n}}, Val.con{b, Val.nil{}}, Con{Frame{Code.pair_b(q), Val.con{a, Val.nil{}}}, fs}}}
    case False{}:
      Step.next{State{Code.eval{Atom.loc{0n}}, Val.con{a, Val.nil{}}, Con{Frame{Code.pair_a(q), Val.con{b, Val.nil{}}}, fs}}}

def Step.eval(v: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.exp{f, vs}:
      Step.next{State{f, vs, fs}}
    case Val.tup{+q, a, b}:
      Step.eval.tup(Quan.is_dead(q), q, a, b, fs)
    case v0:
      Step.ret(v0, fs)

def Bool.is_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

def Step.if(ok: Bool, s: State) -> Step:
  match ok:
    case True{}:
      Step.next{s}
    case False{}:
      Step.stuck{}

# go on with the code of a def that is no function
def Step.jump(d: Maybe<&2, Def>, fs: List<&2, Frame>) -> Step:
  match d:
    case Some{Def.run{_, c}}:
      Step.next{State{c, Val.con{Val.nil{}, Val.nil{}}, fs}}
    case _:
      Step.wrong{}

# call a def with the list vs of its arguments
def Step.call(d: Maybe<&2, Def>, vs: Val, fs: List<&2, Frame>) -> Step:
  match d:
    case Some{Def.fun{_, _, c}}:
      Step.next{State{c, Val.con{vs, Val.nil{}}, fs}}
    case _:
      Step.wrong{}

# call the def k, which has the list vs of its first arguments, with x; ok: x is
# dead when it must be, and only then
def Step.app.pap(ok: Bool, +ds: List<&2, Def>, k: List<&2, Word(8n)>, vs: Val, d: Bool, x: Val, fs: List<&2, Frame>) -> Step:
  match ok:
    case True{}:
      Step.call(Def.find(ds, k), Val.append(vs, Val.con{Val.lab{Name.quan(d)}, Val.con{x, Val.nil{}}}), fs)
    case False{}:
      Step.stuck{}

# call f with x; d: x is dead
def Step.app(+ds: List<&2, Def>, +d: Bool, f: Val, x: Val, fs: List<&2, Frame>) -> Step:
  match f:
    case Val.fun{d2, g, vs}:
      Step.if(Bool.is_eq(d, d2), State{g, Val.snoc(vs, x), fs})
    case Val.pap{k, d2, vs}:
      Step.app.pap(Bool.is_eq(d, d2), ds, k, vs, d, x, fs)
    case _:
      Step.stuck{}

# fs, with a frame that calls the function it waits for with the list xs
def Step.apply.rest(t: Bool, xs: Val, fs: List<&2, Frame>) -> List<&2, Frame>:
  match xs:
    case Val.con{a, b}:
      Con{Frame{Code.apply{t, Atom.loc{1n}, Atom.loc{0n}}, Val.con{Val.con{a, b}, Val.nil{}}}, fs}
    case _:
      fs

def Step.apply.if(+ds: List<&2, Def>, dead: Bool, t: Bool, f: Val, x: Val, fs: List<&2, Frame>) -> Step:
  match dead t:
    case True{} _:
      Step.app(ds, True{}, f, x, fs)
    case False{} False{}:
      Step.app(ds, False{}, f, x, fs)
    case False{} True{}:
      Step.next{State{Code.eval{Atom.loc{0n}}, Val.con{x, Val.nil{}},
        Con{Frame{Code.app{False{}, Atom.loc{0n}, Atom.loc{1n}}, Val.con{f, Val.nil{}}}, fs}}}

# call f with the list xs of its arguments
def Step.apply(+ds: List<&2, Def>, +t: Bool, f: Val, xs: Val, fs: List<&2, Frame>) -> Step:
  match xs:
    case Val.nil{}:
      Step.ret(f, fs)
    case Val.con{Val.lab{q}, Val.con{x, rest}}:
      Step.apply.if(ds, Sd.Name.is_eq(q, Name.quan(True{})), t, f, x, Step.apply.rest(t, rest, fs))
    case _:
      Step.wrong{}

def Step.more(v: Val, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.con{_, _}:
      Step.next{State{h, e, fs}}
    case Val.nil{}:
      Step.next{State{m, e, fs}}
    case _:
      Step.wrong{}

def Step.open(v: Val, c: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.con{a, b}:
      Step.next{State{c, Val.snoc(Val.snoc(e, a), b), fs}}
    case _:
      Step.wrong{}

def Step.split(d: Bool, v: Val, c: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.tup{q, a, b}:
      Step.if(Bool.is_eq(d, Quan.is_dead(q)), State{c, Val.snoc(Val.snoc(e, a), b), fs})
    case _:
      Step.stuck{}

def Step.unpair(v: Val, c: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.tup{q, a, b}:
      Step.next{State{c, Val.snoc(Val.snoc(Val.snoc(e, Val.lab{Name.quan(Quan.is_dead(q))}), a), b), fs}}
    case _:
      Step.stuck{}

def Step.pick(hit: Bool, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match hit:
    case True{}:
      Step.next{State{h, e, fs}}
    case False{}:
      Step.next{State{m, e, fs}}

def Step.mat(v: Val, k: List<&2, Word(8n)>, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.lab{j}:
      Step.pick(Sd.Name.is_eq(j, k), h, m, e, fs)
    case _:
      Step.stuck{}

def Step.case.hit(vs: Maybe<&2, Val>, h: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match vs:
    case Some{xs}:
      Step.next{State{h, Val.append(e, xs), fs}}
    case None{}:
      Step.stuck{}

def Step.case.if(hit: Bool, vs: Maybe<&2, Val>, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match hit:
    case True{}:
      Step.case.hit(vs, h, e, fs)
    case False{}:
      Step.next{State{m, e, fs}}

def Step.case(v: Val, k: List<&2, Word(8n)>, n: Nat, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.tup{Bk.Quan.Q0{}, _, _}:
      Step.stuck{}
    case Val.tup{_, Val.lab{j}, t}:
      Step.case.if(Sd.Name.is_eq(j, k), Val.fields(n, t), h, m, e, fs)
    case _:
      Step.stuck{}

def Step.rfl(v: Val, s: State) -> Step:
  match v:
    case Val.rfl{}:
      Step.next{s}
    case _:
      Step.stuck{}

def Step.min.of(m: Maybe<Bk.Term>, fs: List<&2, Frame>) -> Step:
  match m:
    case Some{Bk.Term.Lab{k}}:
      Step.ret(Val.lab{k}, fs)
    case _:
      Step.stuck{}

def Step.min(a: Val, b: Val, fs: List<&2, Frame>) -> Step:
  match a b:
    case Val.lab{i} Val.lab{j}:
      Step.min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), fs)
    case _ _:
      Step.stuck{}

def Step.with(v: Maybe<&2, Val>, f: Val -> Step) -> Step:
  match v:
    case Some{x}:
      f(x)
    case None{}:
      Step.wrong{}

def Step.with2(v: Maybe<&2, Val>, w: Maybe<&2, Val>, f: Val -> Val -> Step) -> Step:
  match v w:
    case Some{x} Some{y}:
      f(x, y)
    case _ _:
      Step.wrong{}

# one step of the program ds
def State.step(+ds: List<&2, Def>, s: State) -> Step:
  match s:
    case State{c, +e, fs}:
      match c:
        case Code.ret{a}:
          Step.with(Atom.val(ds, e, a), v => Step.ret(v, fs))
        case Code.lit{v}:
          Step.lit(v, fs)
        case Code.eval{a}:
          Step.with(Atom.val(ds, e, a), v => Step.eval(v, fs))
        case Code.app{d, f, x}:
          Step.with2(Atom.val(ds, e, f), Atom.val(ds, e, x), g => y => Step.app(ds, d, g, y, fs))
        case Code.apply{t, f, p}:
          Step.with2(Atom.val(ds, e, f), Atom.val(ds, e, p), g => xs => Step.apply(ds, t, g, xs, fs))
        case Code.call{k, as}:
          Step.with(Atom.vals(ds, e, as), vs => Step.call(Def.find(ds, k), vs, fs))
        case Code.jump{k}:
          Step.jump(Def.find(ds, k), fs)
        case Code.push{f, as, c2}:
          Step.with(Atom.vals(ds, e, as), vs => Step.next{State{c2, e, Con{Frame{f, vs}, fs}}})
        case Code.tup{q, a, b, c2}:
          Step.with2(Atom.val(ds, e, a), Atom.val(ds, e, b), x => y => Step.next{State{c2, Val.snoc(e, Val.tup{q, x, y}), fs}})
        case Code.con{a, b, c2}:
          Step.with2(Atom.val(ds, e, a), Atom.val(ds, e, b), x => y => Step.next{State{c2, Val.snoc(e, Val.con{x, y}), fs}})
        case Code.clo{d, f, as, c2}:
          Step.with(Atom.vals(ds, e, as), vs => Step.next{State{c2, Val.snoc(e, Val.fun{d, f, vs}), fs}})
        case Code.exp{f, as, c2}:
          Step.with(Atom.vals(ds, e, as), vs => Step.next{State{c2, Val.snoc(e, Val.exp{f, vs}), fs}})
        case Code.pap{k, d, a, c2}:
          Step.with(Atom.val(ds, e, a), xs => Step.next{State{c2, Val.snoc(e, Val.pap{k, d, xs}), fs}})
        case Code.open{a, c2}:
          Step.with(Atom.val(ds, e, a), v => Step.open(v, c2, e, fs))
        case Code.split{d, a, c2}:
          Step.with(Atom.val(ds, e, a), v => Step.split(d, v, c2, e, fs))
        case Code.unpair{a, c2}:
          Step.with(Atom.val(ds, e, a), v => Step.unpair(v, c2, e, fs))
        case Code.data{a, c2}:
          Step.with(Atom.val(ds, e, a), v => Step.if(Val.is_data(v), State{c2, e, fs}))
        case Code.mat{a, k, h, m}:
          Step.with(Atom.val(ds, e, a), v => Step.mat(v, k, h, m, e, fs))
        case Code.case{a, k, n, h, m}:
          Step.with(Atom.val(ds, e, a), v => Step.case(v, k, n, h, m, e, fs))
        case Code.rfl{a, c2}:
          Step.with(Atom.val(ds, e, a), v => Step.rfl(v, State{c2, e, fs}))
        case Code.min{a, b}:
          Step.with2(Atom.val(ds, e, a), Atom.val(ds, e, b), x => y => Step.min(x, y, fs))
        case Code.cut{as, c2}:
          Step.with(Atom.vals(ds, e, as), vs => Step.next{State{c2, vs, fs}})
        case Code.more{a, h, m}:
          Step.with(Atom.val(ds, e, a), v => Step.more(v, h, m, e, fs))
        case Code.stuck{}:
          Step.stuck{}

# what the step s gives after at most n more steps
def State.run(n: Nat, +ds: List<&2, Def>, s: Step) -> Step:
  match n s:
    case 1n+m Step.next{t}:
      State.run(m, ds, State.step(ds, t))
    case _ s2:
      s2

# Wholes
# ------

# q, but Q1 when it is Q2: a step tells Q1 and Q2 apart only by whether they are dead
def Quan.whole(q: Bk.Quan) -> Bk.Quan:
  match q:
    case Bk.Quan.Q2{}:
      Bk.Quan.Q1{}
    case q0:
      q0

# the constant v, which is Data (Code.lit), with Quan.whole on each of its pairs
def Val.whole(v: Val) -> Val:
  match v:
    case Val.tup{q, a, b}:
      Val.tup{Quan.whole(q), Val.whole(a), Val.whole(b)}
    case Val.con{a, b}:
      Val.con{Val.whole(a), Val.whole(b)}
    case v0:
      v0

# c, with Quan.whole on each pair that it builds or holds
def Code.whole(c: Code) -> Code:
  match c:
    case Code.lit{v}:
      Code.lit{Val.whole(v)}
    case Code.push{f, as, c2}:
      Code.push{Code.whole(f), as, Code.whole(c2)}
    case Code.tup{q, a, b, c2}:
      Code.tup{Quan.whole(q), a, b, Code.whole(c2)}
    case Code.con{a, b, c2}:
      Code.con{a, b, Code.whole(c2)}
    case Code.clo{d, f, as, c2}:
      Code.clo{d, Code.whole(f), as, Code.whole(c2)}
    case Code.exp{f, as, c2}:
      Code.exp{Code.whole(f), as, Code.whole(c2)}
    case Code.pap{k, d, a, c2}:
      Code.pap{k, d, a, Code.whole(c2)}
    case Code.open{a, c2}:
      Code.open{a, Code.whole(c2)}
    case Code.split{d, a, c2}:
      Code.split{d, a, Code.whole(c2)}
    case Code.unpair{a, c2}:
      Code.unpair{a, Code.whole(c2)}
    case Code.data{a, c2}:
      Code.data{a, Code.whole(c2)}
    case Code.mat{a, k, h, m}:
      Code.mat{a, k, Code.whole(h), Code.whole(m)}
    case Code.case{a, k, n, h, m}:
      Code.case{a, k, n, Code.whole(h), Code.whole(m)}
    case Code.rfl{a, c2}:
      Code.rfl{a, Code.whole(c2)}
    case Code.cut{as, c2}:
      Code.cut{as, Code.whole(c2)}
    case Code.more{a, h, m}:
      Code.more{a, Code.whole(h), Code.whole(m)}
    case c0:
      c0

def Def.whole(d: Def) -> Def:
  match d:
    case Def.fun{k, b, c}:
      Def.fun{k, b, Code.whole(c)}
    case Def.run{k, c}:
      Def.run{k, Code.whole(c)}
