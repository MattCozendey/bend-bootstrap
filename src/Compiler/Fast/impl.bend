import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Theory/live.bend as Lv
import ../../Theory/claims.bend as Cl
import ../../Theory/ends.bend as En
import ../../Theory/swaps.bend as Sw
import ../../Theory/form.bend as Fo
import ../Facts/impl.bend as Fx
import ../Names/impl.bend as Nm
import ../../Program/impl.bend as Pg

# Fast
# ====
#
# The laws that the def %fast lists (Facts) as rules of src/Theory/swaps.bend: each full call of
# slow, at a leaf of the case tree of a body, becomes the other side of its law. Sw.Claim.same says
# that the book with these calls gives what the book gives.

# Rules
# -----

# the binders that a type starts with, and the type after them
type Binders is Data:
  Binders{rs: List<&2, Bk.Quan>, Ds: List<&2, Bk.Term>, B: Bk.Term}

def Binders.con(q: Bk.Quan, D: Bk.Term, b: Binders) -> Binders:
  match b:
    case Binders{rs, Ds, B}:
      Binders{Con{q, rs}, Con{D, Ds}, B}

def Binders.of(T: Bk.Term) -> Binders:
  match T:
    case Bk.Term.All{q, D, B}:
      Binders.con(q, D, Binders.of(B))
    case u:
      Binders{Nil{}, Nil{}, u}

# the first n binders of T, and the type after them
def Binders.take(n: Nat, T: Bk.Term) -> Binders:
  match n T:
    case 1n+m Bk.Term.All{q, D, B}:
      Binders.con(q, D, Binders.take(m, B))
    case _ u:
      Binders{Nil{}, Nil{}, u}

def Call.if(b: Bool, rs: List<&2, Bk.Quan>) -> Maybe<&2, List<&2, Bk.Quan>>:
  match b:
    case True{}:
      Some{rs}
    case False{}:
      None{}

def Call.then(b: Bool, m: Maybe<&2, List<&2, Bk.Quan>>) -> Maybe<&2, List<&2, Bk.Quan>>:
  match b:
    case True{}:
      m
    case False{}:
      None{}

# t is the call of k on the variables of n binders, the first one's first: the quantities of the
# calls, the first argument's first, after rs; i: the variable of the last of them
def Call.quans(t: Bk.Term, +k: List<&2, Word(8n)>, +i: Nat, rs: List<&2, Bk.Quan>) -> Maybe<&2, List<&2, Bk.Quan>>:
  match t:
    case Bk.Term.Ref{j}:
      Call.if(Sd.Name.is_eq(j, k), rs)
    case Bk.Term.App{q, f, Bk.Term.Var{v}}:
      Call.then(Nat.is_eq(v, i), Call.quans(f, k, 1n+i, Con{q, rs}))
    case _:
      None{}

def Binds.of(rs: List<&2, Bk.Quan>, qs: List<&2, Bk.Quan>, Ds: List<&2, Bk.Term>) -> List<&2, Sw.Bind>:
  match rs qs Ds:
    case Con{r, rr} Con{q, qr} Con{D, Dr}:
      Con{Sw.Bind{r, q, D}, Binds.of(rr, qr, Dr)}
    case _ _ _:
      Nil{}

def Rule.with(+n: List<&2, Word(8n)>, first: Bool, +k: List<&2, Word(8n)>, bs: List<&2, Sw.Bind>, s: Binders, b: Bk.Term, A: Bk.Term) -> Maybe<&2, Sw.Rule>:
  match s:
    case Binders{_, _, R}:
      Some{Sw.Rule{first, k, n, bs, b, A, R}}

# the rule for slow k, whose type is S, of the law n with the binders l and the equation of a and
# b at A, slow on the side first. The test (Sw.Rule.is_held) checks it
def Rule.at(+n: List<&2, Word(8n)>, first: Bool, +k: List<&2, Word(8n)>, l: Binders, qs: List<&2, Bk.Quan>, S: Maybe<Bk.Def>, b: Bk.Term, A: Bk.Term) -> Maybe<&2, Sw.Rule>:
  match l S:
    case Binders{rs, +Ds, _} Some{Bk.Def{_, T, _, _}}:
      Rule.with(n, first, k, Binds.of(rs, qs, Ds), Binders.take(List.length(&2, Bk.Term, Ds), T), b, A)
    case _ _:
      None{}

def Rule.quans(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, first: Bool, +k: List<&2, Word(8n)>, l: Binders, m: Maybe<&2, List<&2, Bk.Quan>>, b: Bk.Term, A: Bk.Term) -> Maybe<&2, Sw.Rule>:
  match m:
    case Some{qs}:
      Rule.at(n, first, k, l, qs, Ev.Book.get(ds, k), b, A)
    case None{}:
      None{}

# the side a, which calls slow, against the other side b
def Rule.side(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, first: Bool, +l: Binders, a: Bk.Term, b: Bk.Term, A: Bk.Term, h: Bk.Term) -> Maybe<&2, Sw.Rule>:
  match h:
    case Bk.Term.Ref{+k}:
      Rule.quans(ds, n, first, k, l, Call.quans(a, k, 0n, Nil{}), b, A)
    case _:
      None{}

def Rule.or(m: Maybe<&2, Sw.Rule>, other: Unit -> Maybe<&2, Sw.Rule>) -> Maybe<&2, Sw.Rule>:
  match m:
    case Some{r}:
      Some{r}
    case None{}:
      other(Unit{})

# the rule of the law of the name n and the binders l, whose equation is E: slow on the left, or
# else on the right
def Rule.eq(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +l: Binders, E: Bk.Term) -> Maybe<&2, Sw.Rule>:
  match E:
    case Bk.Term.Eql{+a, +b, +A}:
      Rule.or(Rule.side(ds, n, True{}, l, a, b, A, Ev.Term.head(a)), u => Rule.side(ds, n, False{}, l, b, a, A, Ev.Term.head(b)))
    case _:
      None{}

def Rule.binders(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +l: Binders) -> Maybe<&2, Sw.Rule>:
  match l:
    case Binders{_, _, E}:
      Rule.eq(ds, n, l, E)

def Rule.law(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, d: Maybe<Bk.Def>) -> Maybe<&2, Sw.Rule>:
  match d:
    case Some{Bk.Def{_, T, _, _}}:
      Rule.binders(ds, n, Binders.of(T))
    case None{}:
      None{}

def Rule.keep(b: Bool, r: Sw.Rule) -> Maybe<&2, Sw.Rule>:
  match b:
    case True{}:
      Some{r}
    case False{}:
      None{}

def Rule.held(+ds: List<&2, Bk.Def>, m: Maybe<&2, Sw.Rule>) -> Maybe<&2, Sw.Rule>:
  match m:
    case Some{+r}:
      Rule.keep(Sw.Rule.is_held(ds, r), r)
    case None{}:
      None{}

# the rule of the law n of the book ds, when it passes the test
def Rule.of(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>) -> Maybe<&2, Sw.Rule>:
  Rule.held(ds, Rule.law(ds, n, Ev.Book.get(ds, n)))

def Rules.put(m: Maybe<&2, Sw.Rule>, rs: List<&2, Sw.Rule>) -> List<&2, Sw.Rule>:
  match m:
    case Some{r}:
      Con{r, rs}
    case None{}:
      rs

# the rules of the laws ns of the book ds that pass the test
def Rules.of(+ds: List<&2, Bk.Def>, ns: List<&2, List<&2, Word(8n)>>) -> List<&2, Sw.Rule>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{+n, rest}:
      Rules.put(Rule.of(ds, n), Rules.of(ds, rest))

# Swaps
# -----

# the rule for the call of k on xs, and its index in rs
type Hit is Data:
  Hit{i: Nat, r: Sw.Rule}

def Hit.next(m: Maybe<&2, Hit>) -> Maybe<&2, Hit>:
  match m:
    case Some{Hit{i, r}}:
      Some{Hit{1n+i, r}}
    case None{}:
      None{}

def Hit.if(b: Bool, +r: Sw.Rule, other: Unit -> Maybe<&2, Hit>) -> Maybe<&2, Hit>:
  match b:
    case True{}:
      Some{Hit{0n, r}}
    case False{}:
      Hit.next(other(Unit{}))

def Rules.hit(rs: List<&2, Sw.Rule>, +k: List<&2, Word(8n)>, +xs: List<&2, Ev.Arg>) -> Maybe<&2, Hit>:
  match rs:
    case Nil{}:
      None{}
    case Con{Sw.Rule{+first, +j, +n, +bs, +b, +A, +R}, rest}:
      Hit.if(Sd.Name.is_eq(j, k) && Sw.Binds.take(bs, xs), Sw.Rule{first, j, n, bs, b, A, R}, u => Rules.hit(rest, k, xs))

def Hit.term(m: Maybe<&2, Hit>, xs: List<&2, Ev.Arg>) -> Maybe<Bk.Term>:
  match m:
    case Some{Hit{_, Sw.Rule{_, _, _, _, b, _, _}}}:
      Some{Ev.Term.subst(b, Sw.Args.env(xs, Nil{}), 0n)}
    case None{}:
      None{}

# the call t, of the head h on xs: the other side of its rule at xs, when it has one
def Call.swap(+rs: List<&2, Sw.Rule>, h: Bk.Term, +xs: List<&2, Ev.Arg>) -> Maybe<Bk.Term>:
  match h:
    case Bk.Term.Ref{+k}:
      Hit.term(Rules.hit(rs, k, xs), xs)
    case _:
      None{}

def Term.pick(m: Maybe<Bk.Term>, t: Unit -> Bk.Term) -> Bk.Term:
  match m:
    case Some{u}:
      u
    case None{}:
      t(Unit{})

# t with the full calls of rs swapped: a call that a rule takes becomes its other side, with its
# arguments as they are; the rest is walked into. Types stay
def Term.swap(+rs: List<&2, Sw.Rule>, t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      Term.pick(Call.swap(rs, Ev.Term.head(Bk.Term.App{q, f, x}), Ev.Term.args(Bk.Term.App{q, f, x}, Nil{})), u => Bk.Term.App{q, Term.swap(rs, f), Term.swap(rs, x)})
    case Bk.Term.Ref{+k}:
      Term.pick(Call.swap(rs, Bk.Term.Ref{k}, Nil{}), u => Bk.Term.Ref{k})
    case Bk.Term.Ann{x, T}:
      Bk.Term.Ann{Term.swap(rs, x), T}
    case Bk.Term.Let{q, v, f}:
      Bk.Term.Let{q, Term.swap(rs, v), Term.swap(rs, f)}
    case Bk.Term.Min{a, b}:
      Bk.Term.Min{Term.swap(rs, a), Term.swap(rs, b)}
    case Bk.Term.Lam{q, f}:
      Bk.Term.Lam{q, Term.swap(rs, f)}
    case Bk.Term.Tup{q, a, b}:
      Bk.Term.Tup{q, Term.swap(rs, a), Term.swap(rs, b)}
    case Bk.Term.Prj{h}:
      Bk.Term.Prj{Term.swap(rs, h)}
    case Bk.Term.Mat{k, h, m}:
      Bk.Term.Mat{k, Term.swap(rs, h), Term.swap(rs, m)}
    case Bk.Term.Rwt{e, P, f}:
      Bk.Term.Rwt{Term.swap(rs, e), P, Term.swap(rs, f)}
    case u:
      u

# a leaf t of a case tree, swapped when it stays a leaf: t, when the test of a leaf fails for t or
# for what it becomes
def Leaf.if(bt: Bool, bu: Bool, t: Bk.Term, u: Bk.Term) -> Bk.Term:
  match bt bu:
    case False{} False{}:
      u
    case _ _:
      t

def Leaf.swap(+rs: List<&2, Sw.Rule>, +t: Bk.Term) -> Bk.Term:
  +u = Term.swap(rs, t)
  Leaf.if(Lv.Term.node(t), Lv.Term.node(u), t, u)

def Node.pick(b: Bool, node: Unit -> Bk.Term, leaf: Unit -> Bk.Term) -> Bk.Term:
  match b:
    case True{}:
      node(Unit{})
    case False{}:
      leaf(Unit{})

# u, when it is a node of a case tree as t is; else t
def Node.keep(b: Bool, t: Bk.Term, u: Bk.Term) -> Bk.Term:
  match b:
    case True{}:
      u
    case False{}:
      t

# the body t with its leaves swapped (Sw.Tree)
def Body.swap(+rs: List<&2, Sw.Rule>, t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Lam{q, f}:
      Bk.Term.Lam{q, Body.swap(rs, f)}
    case Bk.Term.Prj{h}:
      Bk.Term.Prj{Body.swap(rs, h)}
    case Bk.Term.Mat{k, h, m}:
      Bk.Term.Mat{k, Body.swap(rs, h), Body.swap(rs, m)}
    case Bk.Term.Efq{}:
      Bk.Term.Efq{}
    case Bk.Term.App{+q, +f, Bk.Term.Var{+v}}:
      +u = {Bk.Term.App{q, Body.swap(rs, f), Bk.Term.Var{v}} : Bk.Term}
      Node.pick(Lv.Term.node(Bk.Term.App{q, f, Bk.Term.Var{v}}),
        x => Node.keep(Lv.Term.node(u), Bk.Term.App{q, f, Bk.Term.Var{v}}, u), x => Leaf.swap(rs, Bk.Term.App{q, f, Bk.Term.Var{v}}))
    case +u:
      Leaf.swap(rs, u)

def Defs.swap(+rs: List<&2, Sw.Rule>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{k, T, v, o}, rest}:
      Con{Bk.Def{k, T, Body.swap(rs, v), o}, Defs.swap(rs, rest)}

# the book ds with the calls of the rules rs swapped; ds itself when there is no rule
def Book.swap(rs: List<&2, Sw.Rule>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match rs:
    case Nil{}:
      ds
    case Con{r, rest}:
      Defs.swap(Con{r, rest}, ds)

# The gate
# --------
#
# The compiler swaps calls only in a book for which Sw.Claim.same holds: the solver found the
# book es of main and the laws (Facts), the rules pass their test in es, main of es is a program
# (a session can not run again from its start: its requests are out), and es and es swapped are
# live and short. The rules are then those of es; the compiler swaps them in its own book, which
# agrees with es on all that main and the laws use.

# main of the book takes bytes and gives a list: a program, and no session
def Main.is_program(d: Maybe<Bk.Def>) -> Bool:
  match d:
    case Some{Bk.Def{_, Bk.Term.All{_, _, C}, _, _}}:
      Fx.Term.is_list(C)
    case _:
      False{}

# the walk's defs, the first one first, then the rest; none when the walk fails
def Walk.defs(w: Fx.Walk) -> List<&2, Bk.Def>:
  match w:
    case Fx.Walk{_, out, _, True{}}:
      Fx.Defs.back(out, Nil{})
    case Fx.Walk{_, _, _, False{}}:
      Nil{}

# fs in an order in which a def comes after those that its body calls, as Facts' walk from main and
# the laws js puts them down; then all of fs again, which changes no def of a name
def Book.order(+js: List<&2, List<&2, Word(8n)>>, +fs: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  List.append(&2, Bk.Def, Walk.defs(Fx.Used.walk.from(Fx.Walk.room(), Fx.Defs.of(fs), Con{Pg.Program.name.main(), js})), fs)

def Gate.fits(+js: List<&2, List<&2, Word(8n)>>, +es: List<&2, Bk.Def>, +rs: List<&2, Sw.Rule>) -> Bool:
  +fs = Book.order(js, Book.swap(rs, es))
  Main.is_program(Ev.Book.get(es, Pg.Program.name.main())) && Fo.Main.fits(es) && En.Book.is_short(es) && Cl.Book.is_live(fs) && En.Book.is_short(fs)

def Gate.rules(ok: Bool, rs: List<&2, Sw.Rule>) -> List<&2, Sw.Rule>:
  match ok:
    case True{}:
      rs
    case False{}:
      Nil{}

def Gate.of(+js: List<&2, List<&2, Word(8n)>>, +es: List<&2, Bk.Def>, +rs: List<&2, Sw.Rule>) -> List<&2, Sw.Rule>:
  Gate.rules(Gate.fits(js, es, rs), rs)

def Gate.found(ok: Bool, +es: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>) -> List<&2, Sw.Rule>:
  match ok:
    case True{}:
      Gate.of(js, es, Rules.of(es, js))
    case False{}:
      Nil{}

# the rules of the question q of the laws js, when the solver finds it with the work k
def Gate.asked(k: Nat, +js: List<&2, List<&2, Word(8n)>>, q: Maybe<&2, Fx.Question>) -> List<&2, Sw.Rule>:
  match k q:
    case 1n+p Some{Fx.Question{+es, +ls}}:
      Gate.found(Fx.Defs.are_found(U32.from_nat(1n+p), es, ls), es, js)
    case _ _:
      Nil{}

# the work that the solver may do on a book with laws: that of %steps, or else Gate.effort. A
# rule never fires without the solver's answer
def Gate.effort() -> Nat:
  20n

def Gate.work(k: Nat) -> Nat:
  match k:
    case 0n:
      Gate.effort()
    case 1n+p:
      1n+p

def Gate.laws(+t: Nm.Trie<Bk.Def>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, Sw.Rule>:
  match js:
    case Nil{}:
      Nil{}
    case Con{+j, +rest}:
      Gate.asked(Gate.work(Fx.Trie.steps(t)), Con{j, rest}, Fx.Laws.book(t, Con{j, rest}))

# the rules that the compiler swaps in the book ds
def Fast.rules(+ds: List<&2, Bk.Def>) -> List<&2, Sw.Rule>:
  +t = Fx.Defs.of(ds)
  Gate.laws(t, Fx.Trie.laws(t))

# the book that the compiler compiles in place of ds
def Fast.book(+ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  Book.swap(Fast.rules(ds), ds)

# Later: a retry for enough_memory
# --------------------------------
#
# Not built. A swapped book may need more memory than Session.need asks, which only the plain book's
# run bounds (README 4.2 keeps "enough" free of the compiler). So the compiler of README 2.5 uses no
# rule yet, and a compile with rules is the entry of measure/fastdefs/compiler.bend. The plan, for a
# program (a session can not run again: its requests are out):
#   (a) one module links both books; the names of the swapped one get a prefix that no source
#       writes (%), so that their homes differ;
#   (b) Export.run starts the swapped program; on Status.memory it resets the registers of the heap
#       and starts the plain one;
#   (c) the input bytes outlive the first run: run copies them first to a region that no
#       collection reaches (alloc puts them in the heap today), or the host hands them in again;
#   (d) proofs: Mo.Holds for the two runs (the first one's outcome, then the second from a fresh
#       heap), and the start, export and link proofs for two programs. About 3 to 8 thousand lines.
