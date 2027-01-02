# Drive: the program of a book, turn after turn
# =============================================
#
# The laws of ../../Build/program.bend on what the program of a book says, whether it is
# ever wrong, and what it holds: from the laws of one turn (run_turn.bend), by induction on
# the answers of the host. Each turn needs its own number of steps, and a session has one
# for all turns: so each claim holds from some number on.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/turns.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/program.bend as Bp
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_book.bend as B
import ./run_steps.bend as M
import ./run_turn.bend as U

# The program of the book ds
# --------------------------

# p is the program of the book ds with some homes, and E has the templates of its blocks
def Of(-ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env) -> Data:
  Sigma<&2, &2, Nat, n => Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    R.P3({p == Bp.Book.prog(n, ds, hs) : Fs.Prog}, {E == B.Book.env(n, ds, hs) : D.Env}, Bp.Homes.are_ok(n, ds, hs))>>

# how the turn of k ends after m steps, the turn of u ends after some
def Sound(-ds: List<&2, Bk.Def>, p: Fs.Prog, -E: D.Env) -> Type:
  @+js: List<&2, List<&2, Word(8n)>> -> @+k: Maybe<&2, Fl.Val> -> @+u: Maybe<&2, Cd.Val> -> @w: Nu.Waits(js, u, ds) -> @h: B.Waiting(k, u, E, p) -> @+i: List<&2, Word(8n)> -> @+m: Nat ->
    @o: R.True(B.Turn.is_over(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i))) -> Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, ds, u, i), E, p)>

def of.sound(+ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(ds, p, E)) -> Sound(ds, p, E):
  (+n, (+hs, (ep, (ee, ok0)))) = o
  +ok = {ok0 : Bp.Homes.are_ok(n, ds, hs)}
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(n, ds, hs), ep) : Sound(ds, _, E)
  %Equal.sym(D.Env, E, B.Book.env(n, ds, hs), ee) : Sound(ds, Bp.Book.prog(n, ds, hs), _)
  js => k => u => +w => +h => i => m => o1 => U.sound.env(B.Book.env(n, ds, hs), m, ds, Bp.Book.prog(n, ds, hs), U.book.defs(n, ds, hs), U.book.whole(n, ds, hs, ok), js, k, u, i, w, h, B.turn.begins(n, ds, hs, ok, js, k, u, w, h, i), o1)

def Complete(-ds: List<&2, Bk.Def>, p: Fs.Prog, -E: D.Env) -> Type:
  @+js: List<&2, List<&2, Word(8n)>> -> @+k: Maybe<&2, Fl.Val> -> @+u: Maybe<&2, Cd.Val> -> @w: Nu.Waits(js, u, ds) -> @h: B.Waiting(k, u, E, p) -> @+i: List<&2, Word(8n)> -> @+j: Nat ->
    @o: R.True(B.Turn.is_past(Nu.Book.turn(j, ds, u, i))) -> Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, ds, u, i), E, p)>

def of.complete(+ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(ds, p, E)) -> Complete(ds, p, E):
  (+n, (+hs, (ep, (ee, ok0)))) = o
  +ok = {ok0 : Bp.Homes.are_ok(n, ds, hs)}
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(n, ds, hs), ep) : Complete(ds, _, E)
  %Equal.sym(D.Env, E, B.Book.env(n, ds, hs), ee) : Complete(ds, Bp.Book.prog(n, ds, hs), _)
  js => k => u => +w => +h => i => j => o1 => U.complete.env(B.Book.env(n, ds, hs), j, ds, Bp.Book.prog(n, ds, hs), U.book.defs(n, ds, hs), U.book.whole(n, ds, hs, ok), js, k, u, i, w, h, B.turn.begins(n, ds, hs, ok, js, k, u, w, h, i), o1)

def Words(-ds: List<&2, Bk.Def>, p: Fs.Prog, -E: D.Env) -> Type:
  @+js: List<&2, List<&2, Word(8n)>> -> @+k: Maybe<&2, Fl.Val> -> @+u: Maybe<&2, Cd.Val> -> @w: Nu.Waits(js, u, ds) -> @h: B.Waiting(k, u, E, p) -> @+i: List<&2, Word(8n)> -> @+m: Nat ->
    Sigma<&2, &2, Nat, j => T.Le(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 8n+Nu.Turn.words(j, ds, u, i))>

def of.words(+ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(ds, p, E)) -> Words(ds, p, E):
  (+n, (+hs, (ep, (ee, ok0)))) = o
  +ok = {ok0 : Bp.Homes.are_ok(n, ds, hs)}
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(n, ds, hs), ep) : Words(ds, _, E)
  %Equal.sym(D.Env, E, B.Book.env(n, ds, hs), ee) : Words(ds, Bp.Book.prog(n, ds, hs), _)
  js => k => u => +w => +h => i => m => U.words.env(B.Book.env(n, ds, hs), m, ds, Bp.Book.prog(n, ds, hs), U.book.defs(n, ds, hs), U.book.whole(n, ds, hs, ok), js, k, u, i, w, h, B.turn.begins(n, ds, hs, ok, js, k, u, w, h, i))

# Turns that are over stay so
# ---------------------------

def turn.later(+n: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +t: Nu.Turn, e: {Nu.Book.turn(n, ds, u, i) == t : Nu.Turn}, o: R.True(B.Turn.is_past(t)), l: T.Le(n, m)) -> {Nu.Book.turn(m, ds, u, i) == t : Nu.Turn}:
  +e1 = {e : {Nu.Book.turn(n, ds, u, i) == t : Nu.Turn}}
  %Equal.sym(Cd.Step, Cd.State.run(m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)), Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)),
    M.k.stays(n, m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i), U.past.end(Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)), (%Equal.sym(Nu.Turn, Nu.Book.turn(n, ds, u, i), t, e1) : R.True(B.Turn.is_past(_)); o)), l)) :
    {Nu.Step.turn(_) == t : Nu.Turn}
  e1

def flow.later(+n: Nat, +m: Nat, +bs: List<&2, Fl.Block>, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +t: Fs.Turn, e: {Fs.Flow.turn(n, bs, k, i) == t : Fs.Turn}, o: R.True(B.Turn.is_over(t)), l: T.Le(n, m)) -> {Fs.Flow.turn(m, bs, k, i) == t : Fs.Turn}:
  +e1 = {e : {Fs.Flow.turn(n, bs, k, i) == t : Fs.Turn}}
  %Equal.sym(Fl.Step, Fl.State.run(m, bs, Fl.Step.next{Fs.Turn.start(k, i)}), Fl.State.run(n, bs, Fl.Step.next{Fs.Turn.start(k, i)}),
    M.run.stays(n, m, bs, Fl.Step.next{Fs.Turn.start(k, i)}, U.over.end(Fl.State.run(n, bs, Fl.Step.next{Fs.Turn.start(k, i)}), (%Equal.sym(Fs.Turn, Fs.Flow.turn(n, bs, k, i), t, e1) : R.True(B.Turn.is_over(_)); o)), l)) :
    {Fs.Step.turn(_) == t : Fs.Turn}
  e1

# Answers
# -------

def no.answer(-G: Type, e: R.True(False{})) -> G:
  K.ff(G, e)

# what comes after a request is an answer only when the rest is
def after.answer(-q: List<&2, Word(8n)>, e: Nt.End, h: R.True(Bp.End.is_answer(Nt.End.after(q, e)))) -> R.True(Bp.End.is_answer(e)):
  match e:
    case Nt.End.halt{_, _}:
      {==}
    case Nt.End.yield{_}:
      {==}
    case Nt.End.memory{}:
      h
    case Nt.End.none{}:
      h
    case Nt.End.trap{}:
      h
    case Nt.End.wrong{}:
      h
    case Nt.End.more{}:
      h

def is_wrong(e: Nt.End) -> Bool:
  match e:
    case Nt.End.wrong{}:
      True{}
    case _:
      False{}

# Turn by turn
# ------------

# what a turn t of k says of the turn of u, if it is over
def Known(t: Fs.Turn, -ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>) -> Data:
  match t:
    case Fs.Turn.more{}:
      Unit
    case t0:
      Sigma<&2, &2, Nat, j => B.Turn.same(t0, Nu.Book.turn(j, ds, u, i), E, p)>

def known.of(t: Fs.Turn, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(ds, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, w: Nu.Waits(js, u, ds), h: B.Waiting(k, u, E, p), +i: List<&2, Word(8n)>, +m: Nat,
  +e: {Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == t : Fs.Turn}) -> Known(t, ds, p, E, u, i):
  match t:
    case Fs.Turn.more{}:
      Unit{}
    case Fs.Turn.halt{+a}:
      %e : Sigma<&2, &2, Nat, j => B.Turn.same(_, Nu.Book.turn(j, ds, u, i), E, p)>
      of.sound(ds, p, E, o)(js, k, u, w, h, i, m, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), t, e) : R.True(B.Turn.is_over(_)); {==}))
    case Fs.Turn.ask{+a, +b}:
      %e : Sigma<&2, &2, Nat, j => B.Turn.same(_, Nu.Book.turn(j, ds, u, i), E, p)>
      of.sound(ds, p, E, o)(js, k, u, w, h, i, m, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), t, e) : R.True(B.Turn.is_over(_)); {==}))
    case Fs.Turn.none{}:
      %e : Sigma<&2, &2, Nat, j => B.Turn.same(_, Nu.Book.turn(j, ds, u, i), E, p)>
      of.sound(ds, p, E, o)(js, k, u, w, h, i, m, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), t, e) : R.True(B.Turn.is_over(_)); {==}))
    case Fs.Turn.wrong{}:
      %e : Sigma<&2, &2, Nat, j => B.Turn.same(_, Nu.Book.turn(j, ds, u, i), E, p)>
      of.sound(ds, p, E, o)(js, k, u, w, h, i, m, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), t, e) : R.True(B.Turn.is_over(_)); {==}))

# the turn of u gives the same bytes
def Halts(-a: List<&2, Word(8n)>, -ds: List<&2, Bk.Def>, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, j => {Nu.Book.turn(j, ds, u, i) == Nu.Turn.halt{a} : Nu.Turn}>

def halts.of(+a: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: Known(Fs.Turn.halt{a}, ds, p, E, u, i)) -> Halts(a, ds, u, i):
  (+j, g) = h
  {\{Nu.Turn.halt: +a2 => e2 => h2 => (j, (%Equal.sym(List<&2, Word(8n)>, a, a2, h2) : {Nu.Book.turn(j, ds, u, i) == Nu.Turn.halt{_} : Nu.Turn}; e2)); \{Nu.Turn.ask: _ => _ => e2 => h2 => Empty.absurd(Halts(a, ds, u, i), h2); \{Nu.Turn.none: e2 => h2 => Empty.absurd(Halts(a, ds, u, i), h2); \{Nu.Turn.wrong: e2 => h2 => Empty.absurd(Halts(a, ds, u, i), h2); \{Nu.Turn.more: e2 => h2 => Empty.absurd(Halts(a, ds, u, i), h2); \{}}}}}} : @b2: Nu.Turn -> @e2: {Nu.Book.turn(j, ds, u, i) == b2 : Nu.Turn} -> @h2: B.Turn.same(Fs.Turn.halt{a}, b2, E, p) -> Halts(a, ds, u, i)}(Nu.Book.turn(j, ds, u, i), {==}, g)

# the turn of u asks for the same, and the two functions wait for the same answer
def Asks(-q: List<&2, Word(8n)>, -f: Fl.Val, -ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, Cd.Val, g => R.P2({Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{q, g} : Nu.Turn}, B.Waiting(Some{f}, Some{g}, E, p))>>

def asks.of(+q: List<&2, Word(8n)>, -f: Fl.Val, +ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: Known(Fs.Turn.ask{q, f}, ds, p, E, u, i)) -> Asks(q, f, ds, p, E, u, i):
  (+j, g) = h
  {\{Nu.Turn.ask: +q2 => +g2 => e2 => \{Tuple: eq => w => (j, (g2, ((%Equal.sym(List<&2, Word(8n)>, q, q2, eq) : {Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{_, g2} : Nu.Turn}; e2), w))); \{}}; \{Nu.Turn.halt: _ => e2 => h2 => Empty.absurd(Asks(q, f, ds, p, E, u, i), h2); \{Nu.Turn.none: e2 => h2 => Empty.absurd(Asks(q, f, ds, p, E, u, i), h2); \{Nu.Turn.wrong: e2 => h2 => Empty.absurd(Asks(q, f, ds, p, E, u, i), h2); \{Nu.Turn.more: e2 => h2 => Empty.absurd(Asks(q, f, ds, p, E, u, i), h2); \{}}}}}} : @b2: Nu.Turn -> @e2: {Nu.Book.turn(j, ds, u, i) == b2 : Nu.Turn} -> @h2: B.Turn.same(Fs.Turn.ask{q, f}, b2, E, p) -> Asks(q, f, ds, p, E, u, i)}(Nu.Book.turn(j, ds, u, i), {==}, g)

# g waits for the next input
def waits.next(+js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +j: Nat, +q: List<&2, Word(8n)>, +g: Cd.Val, w: Nu.Waits(js, u, ds), e: {Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{q, g} : Nu.Turn}) -> Nu.Waits(Con{i, js}, Some{g}, ds):
  (u, (j, (q, (g, (w, (e, {==}))))))

# What the program answers, the plain code does
# ---------------------------------------------

# from some number of steps on, the session of u ends with e
def Till(-rs: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>, -e: Nt.End) -> Type:
  Sigma<&2, &1, Nat, n => @+k: Nat -> @l: T.Le(n, k) -> {Nu.Book.turns(rs, Nu.Book.turn(k, ds, u, i), k, ds) == e : Nt.End}>

def till.halt(+rs: List<&2, List<&2, Word(8n)>>, +a: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: Halts(a, ds, u, i)) -> Till(rs, ds, u, i, Nt.End.halt{Nil{}, a}):
  (+j, +e) = h
  (j, k => l => (%Equal.sym(Nu.Turn, Nu.Book.turn(k, ds, u, i), Nu.Turn.halt{a}, turn.later(j, k, ds, u, i, Nu.Turn.halt{a}, e, {==}, l)) : {Nu.Book.turns(rs, _, k, ds) == Nt.End.halt{Nil{}, a} : Nt.End}; {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @rs2: List<&2, List<&2, Word(8n)>> -> {Nu.Book.turns(rs2, Nu.Turn.halt{a}, k, ds) == Nt.End.halt{Nil{}, a} : Nt.End}}(rs)))

# the claim for the turns after the answer r
def After(+m: Nat, -r: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, -E: D.Env, js: List<&2, List<&2, Word(8n)>>) -> Type:
  @+f: Fl.Val -> @+g: Cd.Val -> @w: Nu.Waits(js, Some{g}, ds) -> @h: B.Waiting(Some{f}, Some{g}, E, p) -> @o: R.True(Bp.End.is_answer(Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f}, r), m, Fs.Prog.blocks(p)))) ->
    Till(rest, ds, Some{g}, r, Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f}, r), m, Fs.Prog.blocks(p)))

def sound.all(rs: List<&2, List<&2, Word(8n)>>, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +a: Of(ds, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +w: Nu.Waits(js, u, ds), h: B.Waiting(k, u, E, p), +i: List<&2, Word(8n)>,
  o: R.True(Bp.End.is_answer(Fs.Flow.turns(rs, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), m, Fs.Prog.blocks(p))))) -> Till(rs, ds, u, i, Fs.Flow.turns(rs, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), m, Fs.Prog.blocks(p))):
  match rs:
    case Nil{}:
      +t = Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)
      {\{Fs.Turn.halt: +a4 => h5 => o2 => till.halt(Nil{}, a4, ds, u, i, halts.of(a4, ds, p, E, u, i, h5)); \{Fs.Turn.ask: +q2 => +f => h5 => o2 => {\{Tuple: +j2 => \{Tuple: +g => \{Tuple: e02 => _ => (+e2 = {e02 : {Nu.Book.turn(j2, ds, u, i) == Nu.Turn.ask{q2, g} : Nu.Turn}}; (j2, k3 => l2 => (%Equal.sym(Nu.Turn, Nu.Book.turn(k3, ds, u, i), Nu.Turn.ask{q2, g}, turn.later(j2, k3, ds, u, i, Nu.Turn.ask{q2, g}, e2, {==}, l2)) : {Nu.Book.turns(Nil{}, _, k3, ds) == Nt.End.yield{[q2]} : Nt.End}; {==}))); \{}}; \{}}; \{}} : @h2: Asks(q2, f, ds, p, E, u, i) -> Till(Nil{}, ds, u, i, Nt.End.yield{[q2]})}(asks.of(q2, f, ds, p, E, u, i, h5)); \{Fs.Turn.none: h5 => o2 => no.answer(Till(Nil{}, ds, u, i, Nt.End.none{}), o2); \{Fs.Turn.wrong: h5 => o2 => no.answer(Till(Nil{}, ds, u, i, Nt.End.wrong{}), o2); \{Fs.Turn.more: h5 => o2 => no.answer(Till(Nil{}, ds, u, i, Nt.End.more{}), o2); \{}}}}}} : @t3: Fs.Turn -> @h5: Known(t3, ds, p, E, u, i) -> @o2: R.True(Bp.End.is_answer(Fs.Flow.turns(Nil{}, t3, m, Fs.Prog.blocks(p)))) -> Till(Nil{}, ds, u, i, Fs.Flow.turns(Nil{}, t3, m, Fs.Prog.blocks(p)))}(t, known.of(t, ds, p, E, a, js, k, u, w, h, i, m, {==}), o)
    case Con{+r, +rest}:
      +t = Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)
      {\{Fs.Turn.halt: +a3 => h4 => o3 => till.halt(Con{r, rest}, a3, ds, u, i, halts.of(a3, ds, p, E, u, i, h4)); \{Fs.Turn.ask: +q => +f3 => h4 => o3 => {\{Tuple: +j => \{Tuple: +g2 => \{Tuple: e0 => h3 => (+e = {e0 : {Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{q, g2} : Nu.Turn}}; +x = Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f3}, r), m, Fs.Prog.blocks(p)); {\{Tuple: +n => f2 => (Nat.add(j, n), k2 => +l => (%Equal.sym(Nu.Turn, Nu.Book.turn(k2, ds, u, i), Nu.Turn.ask{q, g2}, turn.later(j, k2, ds, u, i, Nu.Turn.ask{q, g2}, e, {==}, T.le.trans(j, Nat.add(j, n), k2, M.add.le.l(j, n), l))) : {Nu.Book.turns(Con{r, rest}, _, k2, ds) == Nt.End.after(q, x) : Nt.End}; (%Equal.sym(Nt.End, Nu.Book.turns(rest, Nu.Book.turn(k2, ds, Some{g2}, r), k2, ds), x, f2(k2, T.le.trans(n, Nat.add(j, n), k2, T.le.more(j, n), l))) : {Nt.End.after(q, _) == Nt.End.after(q, x) : Nt.End}; {==}))); \{}} : @h22: Till(rest, ds, Some{g2}, r, x) -> Till(Con{r, rest}, ds, u, i, Nt.End.after(q, x))}(sound.all(rest, m, ds, p, E, a, Con{i, js}, Some{f3}, Some{g2}, waits.next(js, u, ds, i, j, q, g2, w, e), h3, r, after.answer(q, x, o3)))); \{}}; \{}}; \{}} : @a2: Asks(q, f3, ds, p, E, u, i) -> Till(Con{r, rest}, ds, u, i, Nt.End.after(q, Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f3}, r), m, Fs.Prog.blocks(p))))}(asks.of(q, f3, ds, p, E, u, i, h4)); \{Fs.Turn.none: h4 => o3 => no.answer(Till(Con{r, rest}, ds, u, i, Nt.End.none{}), o3); \{Fs.Turn.wrong: h4 => o3 => no.answer(Till(Con{r, rest}, ds, u, i, Nt.End.wrong{}), o3); \{Fs.Turn.more: h4 => o3 => no.answer(Till(Con{r, rest}, ds, u, i, Nt.End.more{}), o3); \{}}}}}} : @t2: Fs.Turn -> @h4: Known(t2, ds, p, E, u, i) -> @o3: R.True(Bp.End.is_answer(Fs.Flow.turns(Con{r, rest}, t2, m, Fs.Prog.blocks(p)))) -> Till(Con{r, rest}, ds, u, i, Fs.Flow.turns(Con{r, rest}, t2, m, Fs.Prog.blocks(p)))}(t, known.of(t, ds, p, E, a, js, k, u, w, h, i, m, {==}), o)

# the claim for the turns after the answer r
def AfterSafe(+m: Nat, -r: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, -E: D.Env, js: List<&2, List<&2, Word(8n)>>) -> Type:
  @+f: Fl.Val -> @+g: Cd.Val -> @w: Nu.Waits(js, Some{g}, ds) -> @h: B.Waiting(Some{f}, Some{g}, E, p) -> @o: R.True(is_wrong(Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f}, r), m, Fs.Prog.blocks(p)))) -> Empty

def safe.all(rs: List<&2, List<&2, Word(8n)>>, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +a: Of(ds, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +w: Nu.Waits(js, u, ds), h: B.Waiting(k, u, E, p), +i: List<&2, Word(8n)>,
  o: R.True(is_wrong(Fs.Flow.turns(rs, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), m, Fs.Prog.blocks(p))))) -> Empty:
  match rs:
    case Nil{}:
      +t = Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)
      {\{Fs.Turn.halt: _ => h3 => o3 => K.ff(Empty, o3); \{Fs.Turn.ask: _ => _ => h3 => o3 => K.ff(Empty, o3); \{Fs.Turn.none: h3 => o3 => K.ff(Empty, o3); \{Fs.Turn.wrong: \{Tuple: _ => g2 => o3 => g2; \{}}; \{Fs.Turn.more: h3 => o3 => K.ff(Empty, o3); \{}}}}}} : @t2: Fs.Turn -> @h3: Known(t2, ds, p, E, u, i) -> @o3: R.True(is_wrong(Fs.Flow.turns(Nil{}, t2, m, Fs.Prog.blocks(p)))) -> Empty}(t, known.of(t, ds, p, E, a, js, k, u, w, h, i, m, {==}), o)
    case Con{+r, +rest}:
      +t = Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)
      {\{Fs.Turn.halt: _ => h4 => o4 => K.ff(Empty, o4); \{Fs.Turn.ask: +q => +f2 => h4 => o4 => {\{Tuple: +j => \{Tuple: +g22 => \{Tuple: e => h32 => safe.all(rest, m, ds, p, E, a, Con{i, js}, Some{f2}, Some{g22}, waits.next(js, u, ds, i, j, q, g22, w, e), h32, r, {\{Nt.End.halt: _ => _ => h22 => h22; \{Nt.End.yield: _ => h22 => h22; \{Nt.End.memory: h22 => h22; \{Nt.End.none: h22 => h22; \{Nt.End.trap: h22 => h22; \{Nt.End.wrong: h22 => {==}; \{Nt.End.more: h22 => h22; \{}}}}}}}} : @e2: Nt.End -> @h22: R.True(is_wrong(Nt.End.after(q, e2))) -> R.True(is_wrong(e2))}(Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f2}, r), m, Fs.Prog.blocks(p)), o4)); \{}}; \{}}; \{}} : @a2: Asks(q, f2, ds, p, E, u, i) -> Empty}(asks.of(q, f2, ds, p, E, u, i, h4)); \{Fs.Turn.none: h4 => o4 => K.ff(Empty, o4); \{Fs.Turn.wrong: \{Tuple: _ => g3 => o4 => g3; \{}}; \{Fs.Turn.more: h4 => o4 => K.ff(Empty, o4); \{}}}}}} : @t3: Fs.Turn -> @h4: Known(t3, ds, p, E, u, i) -> @o4: R.True(is_wrong(Fs.Flow.turns(Con{r, rest}, t3, m, Fs.Prog.blocks(p)))) -> Empty}(t, known.of(t, ds, p, E, a, js, k, u, w, h, i, m, {==}), o)

# What the plain code answers, the program does
# ---------------------------------------------

# what a turn t of u says of the turn of k, if it is over
def KnownK(t: Nu.Turn, p: Fs.Prog, -E: D.Env, k: Maybe<&2, Fl.Val>, i: List<&2, Word(8n)>) -> Data:
  match t:
    case Nu.Turn.more{}:
      Unit
    case t0:
      Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), t0, E, p)>

def knownk.of(t: Nu.Turn, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(ds, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, w: Nu.Waits(js, u, ds), h: B.Waiting(k, u, E, p), +i: List<&2, Word(8n)>, +j: Nat,
  +e: {Nu.Book.turn(j, ds, u, i) == t : Nu.Turn}) -> KnownK(t, p, E, k, i):
  match t:
    case Nu.Turn.more{}:
      Unit{}
    case Nu.Turn.halt{+a}:
      %e : Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), _, E, p)>
      of.complete(ds, p, E, o)(js, k, u, w, h, i, j, (%Equal.sym(Nu.Turn, Nu.Book.turn(j, ds, u, i), t, e) : R.True(B.Turn.is_past(_)); {==}))
    case Nu.Turn.ask{+a, +b}:
      %e : Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), _, E, p)>
      of.complete(ds, p, E, o)(js, k, u, w, h, i, j, (%Equal.sym(Nu.Turn, Nu.Book.turn(j, ds, u, i), t, e) : R.True(B.Turn.is_past(_)); {==}))
    case Nu.Turn.none{}:
      %e : Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), _, E, p)>
      of.complete(ds, p, E, o)(js, k, u, w, h, i, j, (%Equal.sym(Nu.Turn, Nu.Book.turn(j, ds, u, i), t, e) : R.True(B.Turn.is_past(_)); {==}))
    case Nu.Turn.wrong{}:
      %e : Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), _, E, p)>
      of.complete(ds, p, E, o)(js, k, u, w, h, i, j, (%Equal.sym(Nu.Turn, Nu.Book.turn(j, ds, u, i), t, e) : R.True(B.Turn.is_past(_)); {==}))

def HaltsK(-a: List<&2, Word(8n)>, -p: Fs.Prog, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, m => {Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == Fs.Turn.halt{a} : Fs.Turn}>

def haltsk.of(+a: List<&2, Word(8n)>, +p: Fs.Prog, -E: D.Env, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, h: KnownK(Nu.Turn.halt{a}, p, E, k, i)) -> HaltsK(a, p, k, i):
  (+m, g) = h
  {\{Fs.Turn.halt: _ => e2 => h2 => (m, (%h2 : {Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == Fs.Turn.halt{_} : Fs.Turn}; e2)); \{Fs.Turn.ask: _ => _ => e2 => h2 => Empty.absurd(HaltsK(a, p, k, i), h2); \{Fs.Turn.none: e2 => h2 => Empty.absurd(HaltsK(a, p, k, i), h2); \{Fs.Turn.wrong: e2 => h2 => Empty.absurd(HaltsK(a, p, k, i), h2); \{Fs.Turn.more: e2 => h2 => Empty.absurd(HaltsK(a, p, k, i), h2); \{}}}}}} : @b2: Fs.Turn -> @e2: {Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == b2 : Fs.Turn} -> @h2: B.Turn.same(b2, Nu.Turn.halt{a}, E, p) -> HaltsK(a, p, k, i)}(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), {==}, g)

def AsksK(-q: List<&2, Word(8n)>, -g: Cd.Val, -p: Fs.Prog, -E: D.Env, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Fl.Val, f => R.P2({Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == Fs.Turn.ask{q, f} : Fs.Turn}, B.Waiting(Some{f}, Some{g}, E, p))>>

def asksk.of(+q: List<&2, Word(8n)>, +g: Cd.Val, +p: Fs.Prog, -E: D.Env, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, h: KnownK(Nu.Turn.ask{q, g}, p, E, k, i)) -> AsksK(q, g, p, E, k, i):
  (+m, w) = h
  {\{Fs.Turn.ask: _ => +f => e2 => \{Tuple: eq => w2 => (m, (f, ((%eq : {Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == Fs.Turn.ask{_, f} : Fs.Turn}; e2), w2))); \{}}; \{Fs.Turn.halt: _ => e2 => h2 => Empty.absurd(AsksK(q, g, p, E, k, i), h2); \{Fs.Turn.none: e2 => h2 => Empty.absurd(AsksK(q, g, p, E, k, i), h2); \{Fs.Turn.wrong: e2 => h2 => Empty.absurd(AsksK(q, g, p, E, k, i), h2); \{Fs.Turn.more: e2 => h2 => Empty.absurd(AsksK(q, g, p, E, k, i), h2); \{}}}}}} : @b2: Fs.Turn -> @e2: {Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == b2 : Fs.Turn} -> @h2: B.Turn.same(b2, Nu.Turn.ask{q, g}, E, p) -> AsksK(q, g, p, E, k, i)}(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), {==}, w)

# from some number of steps on, the run of k ends with e
def TillK(-rs: List<&2, List<&2, Word(8n)>>, -p: Fs.Prog, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>, -e: Nt.End) -> Type:
  Sigma<&2, &1, Nat, n => @+m: Nat -> @l: T.Le(n, m) -> {Fs.Flow.turns(rs, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), m, Fs.Prog.blocks(p)) == e : Nt.End}>

def tillk.halt(+rs: List<&2, List<&2, Word(8n)>>, +a: List<&2, Word(8n)>, +p: Fs.Prog, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, h: HaltsK(a, p, k, i)) -> TillK(rs, p, k, i, Nt.End.halt{Nil{}, a}):
  (+n, +e) = h
  +bs = Fs.Prog.blocks(p)
  (n, m => l => (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, bs, k, i), Fs.Turn.halt{a}, flow.later(n, m, bs, k, i, Fs.Turn.halt{a}, e, {==}, l)) : {Fs.Flow.turns(rs, _, m, bs) == Nt.End.halt{Nil{}, a} : Nt.End}; {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @rs2: List<&2, List<&2, Word(8n)>> -> {Fs.Flow.turns(rs2, Fs.Turn.halt{a}, m, bs) == Nt.End.halt{Nil{}, a} : Nt.End}}(rs)))

def AfterK(+j: Nat, r: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, js: List<&2, List<&2, Word(8n)>>) -> Type:
  @+f: Fl.Val -> @+g: Cd.Val -> @w: Nu.Waits(js, Some{g}, ds) -> @h: B.Waiting(Some{f}, Some{g}, E, p) -> @o: R.True(Bp.End.is_answer(Nu.Book.turns(rest, Nu.Book.turn(j, ds, Some{g}, r), j, ds))) ->
    TillK(rest, p, Some{f}, r, Nu.Book.turns(rest, Nu.Book.turn(j, ds, Some{g}, r), j, ds))

def complete.all(rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +a: Of(ds, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +w: Nu.Waits(js, u, ds), h: B.Waiting(k, u, E, p), +i: List<&2, Word(8n)>,
  o: R.True(Bp.End.is_answer(Nu.Book.turns(rs, Nu.Book.turn(j, ds, u, i), j, ds)))) -> TillK(rs, p, k, i, Nu.Book.turns(rs, Nu.Book.turn(j, ds, u, i), j, ds)):
  match rs:
    case Nil{}:
      +t = Nu.Book.turn(j, ds, u, i)
      {\{Nu.Turn.halt: +a4 => h5 => o2 => tillk.halt(Nil{}, a4, p, k, i, haltsk.of(a4, p, E, k, i, h5)); \{Nu.Turn.ask: +q2 => +g => h5 => o2 => {\{Tuple: +n3 => \{Tuple: +f => \{Tuple: e02 => _ => (+bs2 = Fs.Prog.blocks(p); +e = {e02 : {Fs.Flow.turn(n3, bs2, k, i) == Fs.Turn.ask{q2, f} : Fs.Turn}}; (n3, m2 => l2 => (%Equal.sym(Fs.Turn, Fs.Flow.turn(m2, bs2, k, i), Fs.Turn.ask{q2, f}, flow.later(n3, m2, bs2, k, i, Fs.Turn.ask{q2, f}, e, {==}, l2)) : {Fs.Flow.turns(Nil{}, _, m2, bs2) == Nt.End.yield{[q2]} : Nt.End}; {==}))); \{}}; \{}}; \{}} : @h2: AsksK(q2, g, p, E, k, i) -> TillK(Nil{}, p, k, i, Nt.End.yield{[q2]})}(asksk.of(q2, g, p, E, k, i, h5)); \{Nu.Turn.none: h5 => o2 => no.answer(TillK(Nil{}, p, k, i, Nt.End.none{}), o2); \{Nu.Turn.wrong: h5 => o2 => no.answer(TillK(Nil{}, p, k, i, Nt.End.wrong{}), o2); \{Nu.Turn.more: h5 => o2 => no.answer(TillK(Nil{}, p, k, i, Nt.End.more{}), o2); \{}}}}}} : @t3: Nu.Turn -> @h5: KnownK(t3, p, E, k, i) -> @o2: R.True(Bp.End.is_answer(Nu.Book.turns(Nil{}, t3, j, ds))) -> TillK(Nil{}, p, k, i, Nu.Book.turns(Nil{}, t3, j, ds))}(t, knownk.of(t, ds, p, E, a, js, k, u, w, h, i, j, {==}), o)
    case Con{+r, +rest}:
      +t = Nu.Book.turn(j, ds, u, i)
      {\{Nu.Turn.halt: +a3 => h4 => e2 => o3 => tillk.halt(Con{r, rest}, a3, p, k, i, haltsk.of(a3, p, E, k, i, h4)); \{Nu.Turn.ask: +q => +g2 => h4 => e2 => o3 => {\{Tuple: +n => \{Tuple: +f2 => \{Tuple: e0 => h3 => (+x = Nu.Book.turns(rest, Nu.Book.turn(j, ds, Some{g2}, r), j, ds); {\{Tuple: +n2 => c => (+bs = Fs.Prog.blocks(p); (Nat.add(n, n2), m => +l => (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, bs, k, i), Fs.Turn.ask{q, f2}, flow.later(n, m, bs, k, i, Fs.Turn.ask{q, f2}, e0, {==}, T.le.trans(n, Nat.add(n, n2), m, M.add.le.l(n, n2), l))) : {Fs.Flow.turns(Con{r, rest}, _, m, bs) == Nt.End.after(q, x) : Nt.End}; (%Equal.sym(Nt.End, Fs.Flow.turns(rest, Fs.Flow.turn(m, bs, Some{f2}, r), m, bs), x, c(m, T.le.trans(n2, Nat.add(n, n2), m, T.le.more(n, n2), l))) : {Nt.End.after(q, _) == Nt.End.after(q, x) : Nt.End}; {==})))); \{}} : @h22: TillK(rest, p, Some{f2}, r, x) -> TillK(Con{r, rest}, p, k, i, Nt.End.after(q, x))}(complete.all(rest, j, ds, p, E, a, Con{i, js}, Some{f2}, Some{g2}, waits.next(js, u, ds, i, j, q, g2, w, e2), h3, r, after.answer(q, x, o3)))); \{}}; \{}}; \{}} : @a2: AsksK(q, g2, p, E, k, i) -> TillK(Con{r, rest}, p, k, i, Nt.End.after(q, Nu.Book.turns(rest, Nu.Book.turn(j, ds, Some{g2}, r), j, ds)))}(asksk.of(q, g2, p, E, k, i, h4)); \{Nu.Turn.none: h4 => e2 => o3 => no.answer(TillK(Con{r, rest}, p, k, i, Nt.End.none{}), o3); \{Nu.Turn.wrong: h4 => e2 => o3 => no.answer(TillK(Con{r, rest}, p, k, i, Nt.End.wrong{}), o3); \{Nu.Turn.more: h4 => e2 => o3 => no.answer(TillK(Con{r, rest}, p, k, i, Nt.End.more{}), o3); \{}}}}}} : @t2: Nu.Turn -> @h4: KnownK(t2, p, E, k, i) -> @e2: {Nu.Book.turn(j, ds, u, i) == t2 : Nu.Turn} -> @o3: R.True(Bp.End.is_answer(Nu.Book.turns(Con{r, rest}, t2, j, ds))) -> TillK(Con{r, rest}, p, k, i, Nu.Book.turns(Con{r, rest}, t2, j, ds))}(t, knownk.of(t, ds, p, E, a, js, k, u, w, h, i, j, {==}), {==}, o)

# What the program holds
# ----------------------

def max.le(a: Nat, b: Nat, c: Nat, l: T.Le(a, c), k: T.Le(b, c)) -> T.Le(Nat.max(a, b), c):
  match a b c:
    case 0n _ _:
      k
    case 1n+_ 0n _:
      l
    case 1n+a0 1n+_ 0n:
      K.ff(T.Le(Nat.max(a, b), 0n), l)
    case 1n+a0 1n+b0 1n+c0:
      max.le(a0, b0, c0, l, k)

# a longer run of the plain code holds at least as much
def words.mono(n: Nat, m: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, l: T.Le(n, m)) -> T.Le(Nu.Run.words(n, kd, s), Nu.Run.words(m, kd, s)):
  match n m s:
    case 0n +m0 +s0:
      T.le.zero(Nu.Run.words(m0, kd, s0))
    case 1n+n0 0n +s0:
      K.ff(T.Le(Nu.Run.words(1n+n0, kd, s0), 0n), l)
    case 1n+(+n0) 1n+(+m0) Cd.Step.next{+t}:
      +a = Nu.Words.or(Sp.State.words(kd, t))
      +b = Nu.Run.words(n0, kd, Cd.State.step(kd, t))
      +c = Nu.Run.words(m0, kd, Cd.State.step(kd, t))
      max.le(a, b, Nat.max(a, c), Rk.max.l(a, c), T.le.trans(b, c, Nat.max(a, c), words.mono(n0, m0, kd, Cd.State.step(kd, t), l), Rk.max.r(a, c)))
    case 1n+_ 1n+_ Cd.Step.done{_}:
      {==}
    case 1n+_ 1n+_ Cd.Step.stuck{}:
      {==}
    case 1n+_ 1n+_ Cd.Step.wrong{}:
      {==}

# from some number of steps on, the session of u holds w words but for 8
def Holds(-w: Nat, rs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> Type:
  Sigma<&2, &1, Nat, n => @+k: Nat -> @l: T.Le(n, k) -> T.Le(w, 8n+Nat.max(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)))>

# the same of the turns after this one
def Rest(-w: Nat, rs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> Type:
  Sigma<&2, &1, Nat, n => @+k: Nat -> @l: T.Le(n, k) -> T.Le(w, 8n+Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds))>

def holds.join(+v: Nat, +w: Nat, +rs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, a: Sigma<&2, &2, Nat, j => T.Le(v, 8n+Nu.Turn.words(j, ds, u, i))>, b: Rest(w, rs, ds, u, i)) -> Holds(Nat.max(v, w), rs, ds, u, i):
  (+j, +g) = a
  (+n, f) = b
  (Nat.add(j, n), +k => +l => max.le(v, w, 8n+Nat.max(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)),
    T.le.trans(v, 8n+Nu.Turn.words(j, ds, u, i), 8n+Nat.max(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)), g,
      T.le.trans(Nu.Turn.words(j, ds, u, i), Nu.Turn.words(k, ds, u, i), Nat.max(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)),
        (+a2 = Nu.Start.words(u, i); +b2 = Nu.Run.words(j, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)); +c = Nu.Run.words(k, Nv.Book.code(ds), Nu.Turn.start(u, ds, i)); max.le(a2, b2, Nat.max(a2, c), Rk.max.l(a2, c), T.le.trans(b2, c, Nat.max(a2, c), words.mono(j, k, Nv.Book.code(ds), Nu.Turn.start(u, ds, i), T.le.trans(j, Nat.add(j, n), k, M.add.le.l(j, n), l)), Rk.max.r(a2, c)))), Rk.max.l(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)))),
    T.le.trans(w, 8n+Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds), 8n+Nat.max(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)),
      f(k, T.le.trans(n, Nat.add(j, n), k, T.le.more(j, n), l)), Rk.max.r(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)))))

def rest.none(+rs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> Rest(0n, rs, ds, u, i):
  (0n, k => l => T.le.zero(8n+Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)))

# the words of the turns from the one of k on
def Flow.held(rs: List<&2, List<&2, Word(8n)>>, +m: Nat, +bs: List<&2, Fl.Block>, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>) -> Nat:
  Nat.max(Fs.Turn.words(m, bs, k, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(m, bs, k, i), m, bs))

def AfterWords(+m: Nat, +r: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, -E: D.Env, js: List<&2, List<&2, Word(8n)>>) -> Type:
  @+f: Fl.Val -> @+g: Cd.Val -> @w: Nu.Waits(js, Some{g}, ds) -> @h: B.Waiting(Some{f}, Some{g}, E, p) -> Holds(Flow.held(rest, m, Fs.Prog.blocks(p), Some{f}, r), rest, ds, Some{g}, r)

def words.all(rs: List<&2, List<&2, Word(8n)>>, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +a: Of(ds, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +w: Nu.Waits(js, u, ds), +h: B.Waiting(k, u, E, p), +i: List<&2, Word(8n)>) ->
  Holds(Flow.held(rs, m, Fs.Prog.blocks(p), k, i), rs, ds, u, i):
  match rs:
    case Nil{}:
      holds.join(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 0n, rs, ds, u, i, of.words(ds, p, E, a)(js, k, u, w, h, i, m), rest.none(rs, ds, u, i))
    case Con{+r, +rest}:
      +t = Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)
      holds.join(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), Fs.Flow.turns.words(rs, t, m, Fs.Prog.blocks(p)), rs, ds, u, i, of.words(ds, p, E, a)(js, k, u, w, h, i, m),
        {\{Fs.Turn.ask: +q => +f3 => h4 => {\{Tuple: +j => \{Tuple: +g2 => \{Tuple: e0 => h3 => (+e = {e0 : {Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{q, g2} : Nu.Turn}}; {\{Tuple: +n => f2 => (Nat.add(j, n), k2 => +l => (%Equal.sym(Nu.Turn, Nu.Book.turn(k2, ds, u, i), Nu.Turn.ask{q, g2}, turn.later(j, k2, ds, u, i, Nu.Turn.ask{q, g2}, e, {==}, T.le.trans(j, Nat.add(j, n), k2, M.add.le.l(j, n), l))) : T.Le(Flow.held(rest, m, Fs.Prog.blocks(p), Some{f3}, r), 8n+Nu.Book.turns.words(Con{r, rest}, _, k2, ds)); f2(k2, T.le.trans(n, Nat.add(j, n), k2, T.le.more(j, n), l)))); \{}} : @h22: Holds(Flow.held(rest, m, Fs.Prog.blocks(p), Some{f3}, r), rest, ds, Some{g2}, r) -> Rest(Flow.held(rest, m, Fs.Prog.blocks(p), Some{f3}, r), Con{r, rest}, ds, u, i)}(words.all(rest, m, ds, p, E, a, Con{i, js}, Some{f3}, Some{g2}, waits.next(js, u, ds, i, j, q, g2, w, e), h3, r))); \{}}; \{}}; \{}} : @a2: Asks(q, f3, ds, p, E, u, i) -> Rest(Flow.held(rest, m, Fs.Prog.blocks(p), Some{f3}, r), Con{r, rest}, ds, u, i)}(asks.of(q, f3, ds, p, E, u, i, h4)); \{Fs.Turn.halt: _ => h4 => rest.none(Con{r, rest}, ds, u, i); \{Fs.Turn.none: h4 => rest.none(Con{r, rest}, ds, u, i); \{Fs.Turn.wrong: h4 => rest.none(Con{r, rest}, ds, u, i); \{Fs.Turn.more: h4 => rest.none(Con{r, rest}, ds, u, i); \{}}}}}} : @t2: Fs.Turn -> @h4: Known(t2, ds, p, E, u, i) -> Rest(Fs.Flow.turns.words(Con{r, rest}, t2, m, Fs.Prog.blocks(p)), Con{r, rest}, ds, u, i)}(t, known.of(t, ds, p, E, a, js, k, u, w, h, i, m, {==})))
