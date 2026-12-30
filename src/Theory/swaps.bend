import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Book/Same/impl.bend as Sm
import ../Eval/impl.bend as Ev
import ../Program/impl.bend as Pg
import ../Session/impl.bend as Ss
import ../Solver/spec.bend as Sv
import ./impl.bend as Th
import ./form.bend as Fo
import ./live.bend as Lv
import ./claims.bend as Cl
import ./ends.bend as En
import ./rewrites.bend as Rw
import ./proofs/typed_data.bend as TD

# Laws as rewrites of a program
# =============================
#
# A rule is a law that the user proved, slow(x1 .. xn) == b or b == slow(x1 .. xn). Here any call of slow in a book may
# become b at the arguments of the call, or stay: es is ds with some calls swapped. es needs no
# type, and has none in general: slow(x) and fast(x) are equal by a proof, and a type that names
# one of them does not convert with the same type at the other.
#
#   Claim.held           a rule that passes the test holds
#   Claim.same_end       a term and the same term with swapped calls both run to a value, and the
#                        values are again the same up to swapped calls
#   Claim.same_run       so they run to the same plain value
#   Claim.same_program   the program of es gives what the program of ds gives
#   Claim.same_session   and so does its session, whose turns hand on a function

# Rules
# -----

# an argument of slow: its quantity r in the law, its quantity q in slow, and its type
type Bind is Data:
  Bind{r: Bk.Quan, q: Bk.Quan, D: Bk.Term}

# slow is the def k, and the law is the def n: for all the arguments bs, k(x1 .. xn) == b : A when
# first, and else b == k(x1 .. xn) : A. R is the type of what slow gives. In b, A and R, the last
# argument is the variable 0
type Rule is Data:
  Rule{first: Bool, k: List<&2, Word(8n)>, n: List<&2, Word(8n)>, bs: List<&2, Bind>, b: Bk.Term, A: Bk.Term, R: Bk.Term}

# the equation of slow and b, with slow on the left when first
def Rule.equation(first: Bool, slow: Bk.Term, b: Bk.Term, A: Bk.Term) -> Bk.Term:
  match first:
    case True{}:
      Bk.Term.Eql{slow, b, A}
    case False{}:
      Bk.Term.Eql{b, slow, A}

# the variables of the arguments bs, as arguments of slow
def Binds.args(bs: List<&2, Bind>) -> List<&2, Ev.Arg>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Bind{_, q, _}, +rest}:
      Con{Ev.Arg{q, Bk.Term.Var{List.length(&2, Bind, rest)}}, Binds.args(rest)}

# for all bs, T: the type of the law
def Binds.law(bs: List<&2, Bind>, T: Bk.Term) -> Bk.Term:
  match bs:
    case Nil{}:
      T
    case Con{Bind{r, _, D}, rest}:
      Bk.Term.All{r, D, Binds.law(rest, T)}

# the type of a function that takes bs and gives a T: the type of slow
def Binds.fun(bs: List<&2, Bind>, T: Bk.Term) -> Bk.Term:
  match bs:
    case Nil{}:
      T
    case Con{Bind{_, q, D}, rest}:
      Bk.Term.All{q, D, Binds.fun(rest, T)}

# the function that takes bs, as slow does, and gives t
def Binds.lam(bs: List<&2, Bind>, t: Bk.Term) -> Bk.Term:
  match bs:
    case Nil{}:
      t
    case Con{Bind{_, q, _}, rest}:
      Bk.Term.Lam{q, Binds.lam(rest, t)}

# where the law takes a live argument, slow does
def Binds.fit(bs: List<&2, Bind>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Bind{r, q, _}, rest}:
      (Bool.not(Ev.Quan.live(r)) || Ev.Quan.live(q)) && Binds.fit(rest)

# the def k of the book ds has the type T
def Has(ds: List<&2, Bk.Def>, k: List<&2, Word(8n)>, T: Bk.Term) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, n => Sigma<&2, &2, Bk.Term, v => Sigma<&2, &2, Bool, o =>
    {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}>>>

# the book ds has slow and the law, and b is live: it uses no argument more than slow may. The law
# states its equation at the type of what slow gives: at a wider one b may not go where slow does
def Rule.Holds(+ds: List<&2, Bk.Def>, r: Rule) -> Data:
  match r:
    case Rule{+first, +k, +n, +bs, +b, +A, +R}:
      Sigma<&2, &2, Has(ds, k, Binds.fun(bs, R)), _ =>
        Sigma<&2, &2, Has(ds, n, Binds.law(bs, Rule.equation(first, Ev.Term.spine(Binds.args(bs), Bk.Term.Ref{k}), b, A))), _ =>
          Sigma<&2, &2, TD.ConvD<ds, A, R>, _ => Sigma<&2, &2, {Binds.fit(bs) == True{} : Bool}, _ => {Cl.Term.is_live(ds, Binds.lam(bs, b)) == True{} : Bool}>>>>

def Rules.Hold(+ds: List<&2, Bk.Def>, rs: List<&2, Rule>) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{r, rest}:
      Sigma<&2, &2, Rule.Holds(ds, r), _ => Rules.Hold(ds, rest)>

# Tested rules
# ------------
#
# Rule.Holds as a test: the types in the book are the types of the rule as written, and so is A
# the type R. A conversion between them is not looked for.

def Term.is_eq(t: Bk.Term, u: Bk.Term) -> Bool:
  Sm.Term.same(t, u)

# the def d has the type T
def Def.is_of(d: Maybe<Bk.Def>, T: Bk.Term) -> Bool:
  match d:
    case Some{Bk.Def{_, U, _, _}}:
      Term.is_eq(U, T)
    case None{}:
      False{}

def Rule.is_held(+ds: List<&2, Bk.Def>, r: Rule) -> Bool:
  match r:
    case Rule{+first, +k, +n, +bs, +b, +A, +R}:
      Def.is_of(Ev.Book.get(ds, k), Binds.fun(bs, R))
      && Def.is_of(Ev.Book.get(ds, n), Binds.law(bs, Rule.equation(first, Ev.Term.spine(Binds.args(bs), Bk.Term.Ref{k}), b, A)))
      && Term.is_eq(A, R)
      && Binds.fit(bs)
      && Cl.Term.is_live(ds, Binds.lam(bs, b))

def Rules.are_held(+ds: List<&2, Bk.Def>, rs: List<&2, Rule>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{r, rest}:
      Rule.is_held(ds, r) && Rules.are_held(ds, rest)

def Claim.held() -> Type:
  @+ds: List<&2, Bk.Def> -> @+rs: List<&2, Rule> -> @+held: {Rules.are_held(ds, rs) == True{} : Bool} -> Rules.Hold(ds, rs)

# Swapped terms
# -------------

# xs are as many arguments as bs, at the quantities of slow
def Binds.take(bs: List<&2, Bind>, xs: List<&2, Ev.Arg>) -> Bool:
  match bs xs:
    case Nil{} Nil{}:
      True{}
    case Con{Bind{_, q, _}, rest} Con{Ev.Arg{p, _}, more}:
      Th.Quan.is_eq(q, p) && Binds.take(rest, more)
    case _ _:
      False{}

# the terms of xs, the last one first, in front of e
def Args.env(xs: List<&2, Ev.Arg>, e: List<&2, Bk.Term>) -> List<&2, Bk.Term>:
  match xs:
    case Nil{}:
      e
    case Con{Ev.Arg{_, x}, rest}:
      Args.env(rest, Con{x, e})

def Rules.at(rs: List<&2, Rule>, i: Nat) -> Maybe<&2, Rule>:
  match rs i:
    case Nil{} _:
      None{}
    case Con{r, _} 0n:
      Some{r}
    case Con{_, rest} 1n+j:
      Rules.at(rest, j)

# a type by its form: Eval does not look into it
def Term.is_type(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Typ{_}:
      True{}
    case Bk.Term.All{_, _, _}:
      True{}
    case Bk.Term.Sig{_, _, _}:
      True{}
    case Bk.Term.Enu{_}:
      True{}
    case Bk.Term.Eql{_, _, _}:
      True{}
    case _:
      False{}

# u is t with calls swapped by the rules rs: any calls, also none, in arguments of each other,
# and in what a rule gives. A type may become any type
type Swap<-rs: List<&2, Rule>, -t: Bk.Term, -u: Bk.Term> is Data:
  Swap.rule{
    i: Nat,
    first: Bool,
    k: List<&2, Word(8n)>,
    n: List<&2, Word(8n)>,
    bs: List<&2, Bind>,
    b: Bk.Term,
    A: Bk.Term,
    R: Bk.Term,
    xs: List<&2, Ev.Arg>,
    at: {Rules.at(rs, i) == Some{Rule{first, k, n, bs, b, A, R}} : Maybe<&2, Rule>},
    full: {Binds.take(bs, xs) == True{} : Bool},
    et: {t == Ev.Term.spine(xs, Bk.Term.Ref{k}) : Bk.Term},
    s: Swap<rs, Ev.Term.subst(b, Args.env(xs, Nil{}), 0n), u>
  }
  Swap.type{a: Bk.Term, b: Bk.Term, ha: {Term.is_type(a) == True{} : Bool}, hb: {Term.is_type(b) == True{} : Bool}, et: {t == a : Bk.Term}, eu: {u == b : Bk.Term}}
  Swap.var{i: Nat, et: {t == Bk.Term.Var{i} : Bk.Term}, eu: {u == Bk.Term.Var{i} : Bk.Term}}
  Swap.ref{k: List<&2, Word(8n)>, et: {t == Bk.Term.Ref{k} : Bk.Term}, eu: {u == Bk.Term.Ref{k} : Bk.Term}}
  Swap.lab{k: List<&2, Word(8n)>, et: {t == Bk.Term.Lab{k} : Bk.Term}, eu: {u == Bk.Term.Lab{k} : Bk.Term}}
  Swap.rfl{et: {t == Bk.Term.Rfl{} : Bk.Term}, eu: {u == Bk.Term.Rfl{} : Bk.Term}}
  Swap.efq{et: {t == Bk.Term.Efq{} : Bk.Term}, eu: {u == Bk.Term.Efq{} : Bk.Term}}
  Swap.ann{x: Bk.Term, x2: Bk.Term, T: Bk.Term, T2: Bk.Term, sx: Swap<rs, x, x2>, et: {t == Bk.Term.Ann{x, T} : Bk.Term}, eu: {u == Bk.Term.Ann{x2, T2} : Bk.Term}}
  Swap.lett{q: Bk.Quan, v: Bk.Term, v2: Bk.Term, f: Bk.Term, f2: Bk.Term, sv: Swap<rs, v, v2>, sf: Swap<rs, f, f2>, et: {t == Bk.Term.Let{q, v, f} : Bk.Term}, eu: {u == Bk.Term.Let{q, v2, f2} : Bk.Term}}
  Swap.min{a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, sa: Swap<rs, a, a2>, sb: Swap<rs, b, b2>, et: {t == Bk.Term.Min{a, b} : Bk.Term}, eu: {u == Bk.Term.Min{a2, b2} : Bk.Term}}
  Swap.lam{q: Bk.Quan, f: Bk.Term, f2: Bk.Term, sf: Swap<rs, f, f2>, et: {t == Bk.Term.Lam{q, f} : Bk.Term}, eu: {u == Bk.Term.Lam{q, f2} : Bk.Term}}
  Swap.app{q: Bk.Quan, f: Bk.Term, f2: Bk.Term, x: Bk.Term, x2: Bk.Term, sf: Swap<rs, f, f2>, sx: Swap<rs, x, x2>, et: {t == Bk.Term.App{q, f, x} : Bk.Term}, eu: {u == Bk.Term.App{q, f2, x2} : Bk.Term}}
  Swap.tup{q: Bk.Quan, a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, sa: Swap<rs, a, a2>, sb: Swap<rs, b, b2>, et: {t == Bk.Term.Tup{q, a, b} : Bk.Term}, eu: {u == Bk.Term.Tup{q, a2, b2} : Bk.Term}}
  Swap.prj{h: Bk.Term, h2: Bk.Term, sh: Swap<rs, h, h2>, et: {t == Bk.Term.Prj{h} : Bk.Term}, eu: {u == Bk.Term.Prj{h2} : Bk.Term}}
  Swap.mat{k: List<&2, Word(8n)>, h: Bk.Term, h2: Bk.Term, m: Bk.Term, m2: Bk.Term, sh: Swap<rs, h, h2>, sm: Swap<rs, m, m2>, et: {t == Bk.Term.Mat{k, h, m} : Bk.Term}, eu: {u == Bk.Term.Mat{k, h2, m2} : Bk.Term}}
  Swap.rwt{e: Bk.Term, e2: Bk.Term, P: Bk.Term, P2: Bk.Term, f: Bk.Term, f2: Bk.Term, se: Swap<rs, e, e2>, sf: Swap<rs, f, f2>, et: {t == Bk.Term.Rwt{e, P, f} : Bk.Term}, eu: {u == Bk.Term.Rwt{e2, P2, f2} : Bk.Term}}

# Swapped books
# -------------

# u is the body t with calls swapped in the leaves of its case tree, and each leaf stays one: a
# call takes the arguments that the case tree takes, so slow at a leaf may not become a λ
type Tree<-rs: List<&2, Rule>, -t: Bk.Term, -u: Bk.Term> is Data:
  Tree.leaf{ht: {Lv.Term.node(t) == False{} : Bool}, hu: {Lv.Term.node(u) == False{} : Bool}, s: Swap<rs, t, u>}
  Tree.lam{q: Bk.Quan, f: Bk.Term, f2: Bk.Term, sf: Tree<rs, f, f2>, et: {t == Bk.Term.Lam{q, f} : Bk.Term}, eu: {u == Bk.Term.Lam{q, f2} : Bk.Term}}
  Tree.prj{h: Bk.Term, h2: Bk.Term, sh: Tree<rs, h, h2>, et: {t == Bk.Term.Prj{h} : Bk.Term}, eu: {u == Bk.Term.Prj{h2} : Bk.Term}}
  Tree.mat{k: List<&2, Word(8n)>, h: Bk.Term, h2: Bk.Term, m: Bk.Term, m2: Bk.Term, sh: Tree<rs, h, h2>, sm: Tree<rs, m, m2>, et: {t == Bk.Term.Mat{k, h, m} : Bk.Term}, eu: {u == Bk.Term.Mat{k, h2, m2} : Bk.Term}}
  Tree.efq{et: {t == Bk.Term.Efq{} : Bk.Term}, eu: {u == Bk.Term.Efq{} : Bk.Term}}
  # a case tree that takes a variable of its own again
  Tree.app{q: Bk.Quan, f: Bk.Term, f2: Bk.Term, v: Nat, sf: Tree<rs, f, f2>, ht: {Lv.Term.node(t) == True{} : Bool}, hu: {Lv.Term.node(u) == True{} : Bool}, et: {t == Bk.Term.App{q, f, Bk.Term.Var{v}} : Bk.Term}, eu: {u == Bk.Term.App{q, f2, Bk.Term.Var{v}} : Bk.Term}}

# each of the defs rest has in es, by its name, a def whose body is the swapped one: the order of
# es, its types and what else it has are free
def Defs.Swapped(-rs: List<&2, Rule>, +es: List<&2, Bk.Def>, rest: List<&2, Bk.Def>) -> Data:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{+k, _, v, _}, tail}:
      Sigma<&2, &2,
        Sigma<&2, &2, List<&2, Word(8n)>, n => Sigma<&2, &2, Bk.Term, T => Sigma<&2, &2, Bk.Term, w => Sigma<&2, &2, Bool, o =>
          Sigma<&2, &2, {Ev.Book.get(es, k) == Some{Bk.Def{n, T, w, o}} : Maybe<Bk.Def>}, _ => Tree<rs, v, w>>>>>>,
        _ => Defs.Swapped(rs, es, tail)>

# The claims
# ----------

# t of the book ds stands for t2 of the book es: t converts with a term that is t2 before the
# swaps, both of the type T, and each is live in its book
type Same<-ds: List<&2, Bk.Def>, -rs: List<&2, Rule>, -es: List<&2, Bk.Def>, -T: Bk.Term, -t: Bk.Term, -t2: Bk.Term> is Data:
  Same{
    s: Bk.Term,
    c: TD.ConvD<ds, t, s>,
    pt: TD.TypedD<ds, Nil{}, t, T>,
    ps: TD.TypedD<ds, Nil{}, s, T>,
    lt: {Cl.Term.is_live(ds, t) == True{} : Bool},
    ls: {Cl.Term.is_live(ds, s) == True{} : Bool},
    l2: {Cl.Term.is_live(es, t2) == True{} : Bool},
    w: Swap<rs, s, t2>
  }

# t runs to the value u
type Ends<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term> is Data:
  Ends{
    n: Nat,
    e: {Ev.Eval.steps(n, ds, t) == Some{u} : Maybe<Bk.Term>},
    v: {Ev.Eval.vals(ds, u, False{}) == True{} : Bool}
  }

# both books are live and short, ds is typed, and es is ds with calls swapped by its laws rs
type Swapped<-ds: List<&2, Bk.Def>, -rs: List<&2, Rule>, -es: List<&2, Bk.Def>> is Data:
  Swapped{
    typed: Cl.Defs.Typed(ds, ds),
    live: {Cl.Book.is_live(ds) == True{} : Bool},
    short: {En.Book.is_short(ds) == True{} : Bool},
    hold: Rules.Hold(ds, rs),
    defs: Defs.Swapped(rs, es, ds),
    live2: {Cl.Book.is_live(es) == True{} : Bool},
    short2: {En.Book.is_short(es) == True{} : Bool}
  }

# both runs end, and their values stand for each other: also values that hold functions
def Claim.same_end() -> Type:
  @+ds: List<&2, Bk.Def> -> @+rs: List<&2, Rule> -> @+es: List<&2, Bk.Def> -> @+book: Swapped<ds, rs, es> ->
  @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Same<ds, rs, es, T, t, t2> ->
  Sigma<Bk.Term, u => Sigma<Bk.Term, u2 => Sigma<Ends<ds, t, u>, _ => Sigma<Ends<es, t2, u2>, _ => Same<ds, rs, es, T, u, u2>>>>>

# when A holds, B does, and back
def Iff(-A: Type, -B: Type) -> Type:
  Sigma<(A -> B), _ => (B -> A)>

def Claim.same_run() -> Type:
  @+ds: List<&2, Bk.Def> -> @+rs: List<&2, Rule> -> @+es: List<&2, Bk.Def> -> @+book: Swapped<ds, rs, es> ->
  @+T: Bk.Term -> @+t: Bk.Term -> @+t2: Bk.Term -> @+same: Same<ds, rs, es, T, t, t2> ->
  @+u: Bk.Term -> @+plain: {Sv.Term.is_plain(u) == True{} : Bool} ->
  Iff(Rw.Runs(ds, t, u), Rw.Runs(es, t2, u))

# Programs and sessions
# ---------------------
#
# In the forms that the laws of the compiler (src/Targets/Wasm/spec.bend) ask of a book. Program.start
# is one term for both books, main at the quantity 1; main may take its input at any live quantity
# q, and it is typed at that one alone. What the compiler must give besides Swapped is one test:
#
#   Claim.fits           Fo.Main.fits, of the types of ds alone, gives each hypothesis below: for all
#                        inputs and all answers
#   Claim.same           so both books give the same, as programs and as sessions

# main on the input i, at the quantity q
def Main.at(q: Bk.Quan, i: List<&2, Word(8n)>) -> Bk.Term:
  Bk.Term.App{q, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i)}

def Gives(-ds: List<&2, Bk.Def>, -i: List<&2, Word(8n)>, -o: List<&2, Word(8n)>) -> Type:
  Sigma<Nat, n => {Pg.Program.result(ds, Ev.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>

def Claim.same_program() -> Type:
  @+ds: List<&2, Bk.Def> -> @+rs: List<&2, Rule> -> @+es: List<&2, Bk.Def> -> @+book: Swapped<ds, rs, es> ->
  @+q: Bk.Quan -> @+lives: {Ev.Quan.live(q) == True{} : Bool} ->
  @+i: List<&2, Word(8n)> -> @+T: Bk.Term -> @+typed: TD.TypedD<ds, Nil{}, Main.at(q, i), T> ->
  @+live: {Cl.Term.is_live(ds, Pg.Program.start(i)) == True{} : Bool} -> @+live2: {Cl.Term.is_live(es, Pg.Program.start(i)) == True{} : Bool} ->
  @+o: List<&2, Word(8n)> ->
  Iff(Gives(ds, i, o), Gives(es, i, o))

# what a turn of the type T does with the answer r, by T: it hands on a function that takes r, whose
# type is X, and gives a turn of the type U, for each request; or it has no Do and halts
type Turn<-ds: List<&2, Bk.Def>, -T: Bk.Term, -r: List<&2, Word(8n)>, -U: Bk.Term> is Data:
  Turn.asks{
    A: Bk.Term,
    B: Bk.Term,
    R: Bk.Term,
    C: Bk.Term,
    p: Bk.Quan,
    X: Bk.Term,
    E: Bk.Term,
    cT: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, A, B}>,
    cB: TD.ConvD<ds, Ev.Term.inst(B, Bk.Term.Lab{Ss.Session.name.do()}), Bk.Term.Sig{Bk.Quan.Q1{}, R, C}>,
    cC: TD.ConvD<ds, C, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.All{p, X, U}, E}>,
    lives: {Ev.Quan.live(p) == True{} : Bool},
    kX: {Th.Term.is_closed(X, 0n) == True{} : Bool},
    kU: {Th.Term.is_closed(U, 0n) == True{} : Bool},
    pr: TD.TypedD<ds, Nil{}, Pg.Program.bytes(r), X>
  }
  Turn.halts{
    ks: List<&2, List<&2, Word(8n)>>,
    B: Bk.Term,
    cT: TD.ConvD<ds, T, Bk.Term.Sig{Bk.Quan.Q1{}, Bk.Term.Enu{ks}, B}>,
    no: {Th.Names.has(ks, Ss.Session.name.do()) == False{} : Bool}
  }

# the turns of a session on the answers rs, from one of the type T. The type of the term that a turn
# starts from is not enough: a λ that ignores its argument has a type at an argument that the type of
# main does not allow, and the swapped λ, equal at the type that main has, may stop on it
def Turns.Typed(+ds: List<&2, Bk.Def>, rs: List<&2, List<&2, Word(8n)>>, +T: Bk.Term) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{+r, rest}:
      Sigma<&2, &2, Bk.Term, U => Sigma<&2, &2, Turn<ds, T, r, U>, _ => Turns.Typed(ds, rest, U)>>

def Traces(-ds: List<&2, Bk.Def>, -i: List<&2, Word(8n)>, -rs: List<&2, List<&2, Word(8n)>>, -tr: Ss.Session.Trace) -> Type:
  Sigma<List<&2, Nat>, ns => {Ss.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Ss.Session.Trace>}>

def Claim.same_session() -> Type:
  @+ds: List<&2, Bk.Def> -> @+rs: List<&2, Rule> -> @+es: List<&2, Bk.Def> -> @+book: Swapped<ds, rs, es> ->
  @+q: Bk.Quan -> @+lives: {Ev.Quan.live(q) == True{} : Bool} ->
  @+i: List<&2, Word(8n)> -> @+as: List<&2, List<&2, Word(8n)>> -> @+T: Bk.Term -> @+typed: TD.TypedD<ds, Nil{}, Main.at(q, i), T> -> @+turns: Turns.Typed(ds, as, T) ->
  @+live: {Cl.Term.is_live(ds, Pg.Program.start(i)) == True{} : Bool} -> @+live2: {Cl.Term.is_live(es, Pg.Program.start(i)) == True{} : Bool} ->
  @+tr: Ss.Session.Trace ->
  Iff(Traces(ds, i, as, tr), Traces(es, i, as, tr))

# main is typed at q for each input, its turns are for each list of answers, and it is live
type Fit<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -T: Bk.Term> is Type:
  Fit{
    lives: {Ev.Quan.live(q) == True{} : Bool},
    typed: @+i: List<&2, Word(8n)> -> TD.TypedD<ds, Nil{}, Main.at(q, i), T>,
    turns: @+as: List<&2, List<&2, Word(8n)>> -> Turns.Typed(ds, as, T),
    live: @+i: List<&2, Word(8n)> -> {Cl.Term.is_live(ds, Pg.Program.start(i)) == True{} : Bool}
  }

def Claim.fits() -> Type:
  @+ds: List<&2, Bk.Def> -> @+typed: Cl.Defs.Typed(ds, ds) -> @+live: {Cl.Book.is_live(ds) == True{} : Bool} ->
  @+fits: {Fo.Main.fits(ds) == True{} : Bool} ->
  Sigma<Bk.Quan, q => Sigma<Bk.Term, T => Fit<ds, q, T>>>

# the program and the session of es are those of ds
def Claim.same() -> Type:
  @+ds: List<&2, Bk.Def> -> @+rs: List<&2, Rule> -> @+es: List<&2, Bk.Def> -> @+book: Swapped<ds, rs, es> ->
  @+fits: {Fo.Main.fits(ds) == True{} : Bool} -> @+i: List<&2, Word(8n)> ->
  Sigma<(@+o: List<&2, Word(8n)> -> Iff(Gives(ds, i, o), Gives(es, i, o))), _ =>
    (@+as: List<&2, List<&2, Word(8n)>> -> @+tr: Ss.Session.Trace -> Iff(Traces(ds, i, as, tr), Traces(es, i, as, tr)))>
