# Drive: the program of a book, turn after turn
# =============================================
#
# The laws of ../../Build/program.bend on what the program of a book says, whether it is
# ever wrong, and what it holds: from the laws of one turn (run_turn.bend), by induction on
# the answers of the host. Each turn needs its own number of steps, and a session has one
# for all turns: so each claim holds from some number on.

import Base
import ../../shared.bend as Cfg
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
def Of(~limits: Cfg.Limits, -ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env) -> Data:
  Sigma<&2, &2, Nat, n => Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    R.P3({p == Bp.Book.prog(~limits, n, ds, hs) : Fs.Prog}, {E == B.Book.env(~limits, n, ds, hs) : D.Env}, Bp.Homes.are_ok(~limits, n, ds, hs))>>

# how the turn of k ends after m steps, the turn of u ends after some
def Sound(-ds: List<&2, Bk.Def>, p: Fs.Prog, -E: D.Env) -> Type:
  @+js: List<&2, List<&2, Word(8n)>> -> @+k: Maybe<&2, Fl.Val> -> @+u: Maybe<&2, Cd.Val> -> @w: Nu.Waits(js, u, ds) -> @h: B.Waiting(k, u, E, p) -> @+i: List<&2, Word(8n)> -> @+m: Nat ->
    @o: R.True(B.Turn.is_over(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i))) -> Sigma<&2, &2, Nat, j => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, ds, u, i), E, p)>

def of.sound(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(~limits, ds, p, E)) -> Sound(ds, p, E):
  (+n, (+hs, (ep, (ee, ok0)))) = o
  +ok = {ok0 : Bp.Homes.are_ok(~limits, n, ds, hs)}
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(~limits, n, ds, hs), ep) : Sound(ds, _, E)
  %Equal.sym(D.Env, E, B.Book.env(~limits, n, ds, hs), ee) : Sound(ds, Bp.Book.prog(~limits, n, ds, hs), _)
  js => k => u => +w => +h => i => m => o1 => U.sound.env(~limits, B.Book.env(~limits, n, ds, hs), m, ds, Bp.Book.prog(~limits, n, ds, hs), U.book.defs(~limits, n, ds, hs), U.book.whole(~limits, n, ds, hs, ok), js, k, u, i, w, h, B.turn.begins(~limits, n, ds, hs, ok, js, k, u, w, h, i), o1)

def Complete(-ds: List<&2, Bk.Def>, p: Fs.Prog, -E: D.Env) -> Type:
  @+js: List<&2, List<&2, Word(8n)>> -> @+k: Maybe<&2, Fl.Val> -> @+u: Maybe<&2, Cd.Val> -> @w: Nu.Waits(js, u, ds) -> @h: B.Waiting(k, u, E, p) -> @+i: List<&2, Word(8n)> -> @+j: Nat ->
    @o: R.True(B.Turn.is_past(Nu.Book.turn(j, ds, u, i))) -> Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Nu.Book.turn(j, ds, u, i), E, p)>

def of.complete(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(~limits, ds, p, E)) -> Complete(ds, p, E):
  (+n, (+hs, (ep, (ee, ok0)))) = o
  +ok = {ok0 : Bp.Homes.are_ok(~limits, n, ds, hs)}
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(~limits, n, ds, hs), ep) : Complete(ds, _, E)
  %Equal.sym(D.Env, E, B.Book.env(~limits, n, ds, hs), ee) : Complete(ds, Bp.Book.prog(~limits, n, ds, hs), _)
  js => k => u => +w => +h => i => j => o1 => U.complete.env(~limits, B.Book.env(~limits, n, ds, hs), j, ds, Bp.Book.prog(~limits, n, ds, hs), U.book.defs(~limits, n, ds, hs), U.book.whole(~limits, n, ds, hs, ok), js, k, u, i, w, h, B.turn.begins(~limits, n, ds, hs, ok, js, k, u, w, h, i), o1)

def Words(-ds: List<&2, Bk.Def>, p: Fs.Prog, -E: D.Env) -> Type:
  @+js: List<&2, List<&2, Word(8n)>> -> @+k: Maybe<&2, Fl.Val> -> @+u: Maybe<&2, Cd.Val> -> @w: Nu.Waits(js, u, ds) -> @h: B.Waiting(k, u, E, p) -> @+i: List<&2, Word(8n)> -> @+m: Nat ->
    Sigma<&2, &2, Nat, j => T.Le(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 8n+Nu.Turn.words(j, ds, u, i))>

def of.words(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(~limits, ds, p, E)) -> Words(ds, p, E):
  (+n, (+hs, (ep, (ee, ok0)))) = o
  +ok = {ok0 : Bp.Homes.are_ok(~limits, n, ds, hs)}
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(~limits, n, ds, hs), ep) : Words(ds, _, E)
  %Equal.sym(D.Env, E, B.Book.env(~limits, n, ds, hs), ee) : Words(ds, Bp.Book.prog(~limits, n, ds, hs), _)
  js => k => u => +w => +h => i => m => U.words.env(~limits, B.Book.env(~limits, n, ds, hs), m, ds, Bp.Book.prog(~limits, n, ds, hs), U.book.defs(~limits, n, ds, hs), U.book.whole(~limits, n, ds, hs, ok), js, k, u, i, w, h, B.turn.begins(~limits, n, ds, hs, ok, js, k, u, w, h, i))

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

# it is wrong only when the rest is
def after.wrong(-q: List<&2, Word(8n)>, e: Nt.End, h: R.True(is_wrong(Nt.End.after(q, e)))) -> R.True(is_wrong(e)):
  match e:
    case Nt.End.halt{_, _}:
      h
    case Nt.End.yield{_}:
      h
    case Nt.End.memory{}:
      h
    case Nt.End.none{}:
      h
    case Nt.End.trap{}:
      h
    case Nt.End.wrong{}:
      {==}
    case Nt.End.more{}:
      h

# Turn by turn
# ------------

# what a turn t of k says of the turn of u, if it is over
def Known(t: Fs.Turn, -ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>) -> Data:
  match t:
    case Fs.Turn.more{}:
      Unit
    case t0:
      Sigma<&2, &2, Nat, j => B.Turn.same(t0, Nu.Book.turn(j, ds, u, i), E, p)>

def known.of(~limits: Cfg.Limits, t: Fs.Turn, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(~limits, ds, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, w: Nu.Waits(js, u, ds), h: B.Waiting(k, u, E, p), +i: List<&2, Word(8n)>, +m: Nat,
  +e: {Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == t : Fs.Turn}) -> Known(t, ds, p, E, u, i):
  match t:
    case Fs.Turn.more{}:
      Unit{}
    case Fs.Turn.halt{+a}:
      %e : Sigma<&2, &2, Nat, j => B.Turn.same(_, Nu.Book.turn(j, ds, u, i), E, p)>
      of.sound(~limits, ds, p, E, o)(js, k, u, w, h, i, m, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Fs.Turn.halt{a}, e) : R.True(B.Turn.is_over(_)); {==}))
    case Fs.Turn.ask{+a, +b}:
      %e : Sigma<&2, &2, Nat, j => B.Turn.same(_, Nu.Book.turn(j, ds, u, i), E, p)>
      of.sound(~limits, ds, p, E, o)(js, k, u, w, h, i, m, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Fs.Turn.ask{a, b}, e) : R.True(B.Turn.is_over(_)); {==}))
    case Fs.Turn.none{}:
      %e : Sigma<&2, &2, Nat, j => B.Turn.same(_, Nu.Book.turn(j, ds, u, i), E, p)>
      of.sound(~limits, ds, p, E, o)(js, k, u, w, h, i, m, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Fs.Turn.none{}, e) : R.True(B.Turn.is_over(_)); {==}))
    case Fs.Turn.wrong{}:
      %e : Sigma<&2, &2, Nat, j => B.Turn.same(_, Nu.Book.turn(j, ds, u, i), E, p)>
      of.sound(~limits, ds, p, E, o)(js, k, u, w, h, i, m, (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), Fs.Turn.wrong{}, e) : R.True(B.Turn.is_over(_)); {==}))

# the turn of u gives the same bytes
def Halts(-a: List<&2, Word(8n)>, -ds: List<&2, Bk.Def>, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, j => {Nu.Book.turn(j, ds, u, i) == Nu.Turn.halt{a} : Nu.Turn}>

def halts.at(b: Nu.Turn, +a: List<&2, Word(8n)>, -ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>, +j: Nat, e: {Nu.Book.turn(j, ds, u, i) == b : Nu.Turn}, h: B.Turn.same(Fs.Turn.halt{a}, b, E, p)) -> Halts(a, ds, u, i):
  match b:
    case Nu.Turn.halt{+a2}:
      (j, (%Equal.sym(List<&2, Word(8n)>, a, a2, h) : {Nu.Book.turn(j, ds, u, i) == Nu.Turn.halt{_} : Nu.Turn}; e))
    case Nu.Turn.ask{_, _}:
      Empty.absurd(Halts(a, ds, u, i), h)
    case Nu.Turn.none{}:
      Empty.absurd(Halts(a, ds, u, i), h)
    case Nu.Turn.wrong{}:
      Empty.absurd(Halts(a, ds, u, i), h)
    case Nu.Turn.more{}:
      Empty.absurd(Halts(a, ds, u, i), h)

def halts.of(+a: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: Known(Fs.Turn.halt{a}, ds, p, E, u, i)) -> Halts(a, ds, u, i):
  (+j, g) = h
  halts.at(Nu.Book.turn(j, ds, u, i), a, ds, p, E, u, i, j, {==}, g)

# the turn of u asks for the same, and the two functions wait for the same answer
def Asks(-q: List<&2, Word(8n)>, -f: Fl.Val, -ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, Cd.Val, g => R.P2({Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{q, g} : Nu.Turn}, B.Waiting(Some{f}, Some{g}, E, p))>>

def asks.at(b: Nu.Turn, +q: List<&2, Word(8n)>, -f: Fl.Val, -ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>, +j: Nat, e: {Nu.Book.turn(j, ds, u, i) == b : Nu.Turn}, h: B.Turn.same(Fs.Turn.ask{q, f}, b, E, p)) -> Asks(q, f, ds, p, E, u, i):
  match b:
    case Nu.Turn.ask{+q2, +g}:
      (eq, w) = h
      (j, (g, ((%Equal.sym(List<&2, Word(8n)>, q, q2, eq) : {Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{_, g} : Nu.Turn}; e), w)))
    case Nu.Turn.halt{_}:
      Empty.absurd(Asks(q, f, ds, p, E, u, i), h)
    case Nu.Turn.none{}:
      Empty.absurd(Asks(q, f, ds, p, E, u, i), h)
    case Nu.Turn.wrong{}:
      Empty.absurd(Asks(q, f, ds, p, E, u, i), h)
    case Nu.Turn.more{}:
      Empty.absurd(Asks(q, f, ds, p, E, u, i), h)

def asks.of(+q: List<&2, Word(8n)>, -f: Fl.Val, +ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: Known(Fs.Turn.ask{q, f}, ds, p, E, u, i)) -> Asks(q, f, ds, p, E, u, i):
  (+j, g) = h
  asks.at(Nu.Book.turn(j, ds, u, i), q, f, ds, p, E, u, i, j, {==}, g)

# g waits for the next input
def waits.next(+js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +j: Nat, +q: List<&2, Word(8n)>, +g: Cd.Val, w: Nu.Waits(js, u, ds), e: {Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{q, g} : Nu.Turn}) -> Nu.Waits(Con{i, js}, Some{g}, ds):
  (u, (j, (q, (g, (w, (e, {==}))))))

# What the program answers, the plain code does
# ---------------------------------------------

# from some number of steps on, the session of u ends with e
def Till(-rs: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -u: Maybe<&2, Cd.Val>, -i: List<&2, Word(8n)>, -e: Nt.End) -> Type:
  Sigma<&2, &1, Nat, n => @+k: Nat -> @l: T.Le(n, k) -> {Nu.Book.turns(rs, Nu.Book.turn(k, ds, u, i), k, ds) == e : Nt.End}>

def turns.halt(rs: List<&2, List<&2, Word(8n)>>, +a: List<&2, Word(8n)>, -k: Nat, -ds: List<&2, Bk.Def>) -> {Nu.Book.turns(rs, Nu.Turn.halt{a}, k, ds) == Nt.End.halt{Nil{}, a} : Nt.End}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def till.halt(+rs: List<&2, List<&2, Word(8n)>>, +a: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: Halts(a, ds, u, i)) -> Till(rs, ds, u, i, Nt.End.halt{Nil{}, a}):
  (+j, +e) = h
  (j, k => l => (%Equal.sym(Nu.Turn, Nu.Book.turn(k, ds, u, i), Nu.Turn.halt{a}, turn.later(j, k, ds, u, i, Nu.Turn.halt{a}, e, {==}, l)) : {Nu.Book.turns(rs, _, k, ds) == Nt.End.halt{Nil{}, a} : Nt.End}; turns.halt(rs, a, k, ds)))

def till.last(+q: List<&2, Word(8n)>, -f: Fl.Val, +ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: Asks(q, f, ds, p, E, u, i)) -> Till(Nil{}, ds, u, i, Nt.End.yield{[q]}):
  (+j, (+g, (e0, _))) = h
  +e = {e0 : {Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{q, g} : Nu.Turn}}
  (j, k => l => (%Equal.sym(Nu.Turn, Nu.Book.turn(k, ds, u, i), Nu.Turn.ask{q, g}, turn.later(j, k, ds, u, i, Nu.Turn.ask{q, g}, e, {==}, l)) : {Nu.Book.turns(Nil{}, _, k, ds) == Nt.End.yield{[q]} : Nt.End}; {==}))

def till.join(+q: List<&2, Word(8n)>, +g: Cd.Val, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +j: Nat, +e: {Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{q, g} : Nu.Turn}, +x: Nt.End, h: Till(rest, ds, Some{g}, r, x)) ->
  Till(Con{r, rest}, ds, u, i, Nt.End.after(q, x)):
  (+n, f) = h
  (Nat.add(j, n), k => +l => (%Equal.sym(Nu.Turn, Nu.Book.turn(k, ds, u, i), Nu.Turn.ask{q, g}, turn.later(j, k, ds, u, i, Nu.Turn.ask{q, g}, e, {==}, T.le.trans(j, Nat.add(j, n), k, M.add.le.l(j, n), l))) : {Nu.Book.turns(Con{r, rest}, _, k, ds) == Nt.End.after(q, x) : Nt.End};
    (%Equal.sym(Nt.End, Nu.Book.turns(rest, Nu.Book.turn(k, ds, Some{g}, r), k, ds), x, f(k, T.le.trans(n, Nat.add(j, n), k, T.le.more(j, n), l))) : {Nt.End.after(q, _) == Nt.End.after(q, x) : Nt.End}; {==})))

# the claim for the turns after the answer r
def After(+m: Nat, -r: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, -E: D.Env, js: List<&2, List<&2, Word(8n)>>) -> Type:
  @+f: Fl.Val -> @+g: Cd.Val -> @w: Nu.Waits(js, Some{g}, ds) -> @h: B.Waiting(Some{f}, Some{g}, E, p) -> @o: R.True(Bp.End.is_answer(Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f}, r), m, Fs.Prog.blocks(p)))) ->
    Till(rest, ds, Some{g}, r, Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f}, r), m, Fs.Prog.blocks(p)))

def sound.next(+m: Nat, +q: List<&2, Word(8n)>, +f: Fl.Val, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, w: Nu.Waits(js, u, ds),
  a: Asks(q, f, ds, p, E, u, i), o: R.True(Bp.End.is_answer(Nt.End.after(q, Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f}, r), m, Fs.Prog.blocks(p))))), ih: After(m, r, rest, ds, p, E, Con{i, js})) ->
  Till(Con{r, rest}, ds, u, i, Nt.End.after(q, Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f}, r), m, Fs.Prog.blocks(p)))):
  (+j, (+g, (e0, h))) = a
  +e = {e0 : {Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{q, g} : Nu.Turn}}
  +x = Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f}, r), m, Fs.Prog.blocks(p))
  till.join(q, g, r, rest, ds, u, i, j, e, x, ih(f, g, waits.next(js, u, ds, i, j, q, g, w, e), h, after.answer(q, x, o)))

def sound.con(t: Fs.Turn, +m: Nat, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, w: Nu.Waits(js, u, ds),
  h: Known(t, ds, p, E, u, i), o: R.True(Bp.End.is_answer(Fs.Flow.turns(Con{r, rest}, t, m, Fs.Prog.blocks(p)))), ih: After(m, r, rest, ds, p, E, Con{i, js})) -> Till(Con{r, rest}, ds, u, i, Fs.Flow.turns(Con{r, rest}, t, m, Fs.Prog.blocks(p))):
  match t:
    case Fs.Turn.halt{+a}:
      till.halt(Con{r, rest}, a, ds, u, i, halts.of(a, ds, p, E, u, i, h))
    case Fs.Turn.ask{+q, +f}:
      sound.next(m, q, f, r, rest, ds, p, E, js, u, i, w, asks.of(q, f, ds, p, E, u, i, h), o, ih)
    case Fs.Turn.none{}:
      no.answer(Till(Con{r, rest}, ds, u, i, Nt.End.none{}), o)
    case Fs.Turn.wrong{}:
      no.answer(Till(Con{r, rest}, ds, u, i, Nt.End.wrong{}), o)
    case Fs.Turn.more{}:
      no.answer(Till(Con{r, rest}, ds, u, i, Nt.End.more{}), o)

def sound.nil(t: Fs.Turn, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: Known(t, ds, p, E, u, i), o: R.True(Bp.End.is_answer(Fs.Flow.turns(Nil{}, t, m, Fs.Prog.blocks(p))))) -> Till(Nil{}, ds, u, i, Fs.Flow.turns(Nil{}, t, m, Fs.Prog.blocks(p))):
  match t:
    case Fs.Turn.halt{+a}:
      till.halt(Nil{}, a, ds, u, i, halts.of(a, ds, p, E, u, i, h))
    case Fs.Turn.ask{+q, +f}:
      till.last(q, f, ds, p, E, u, i, asks.of(q, f, ds, p, E, u, i, h))
    case Fs.Turn.none{}:
      no.answer(Till(Nil{}, ds, u, i, Nt.End.none{}), o)
    case Fs.Turn.wrong{}:
      no.answer(Till(Nil{}, ds, u, i, Nt.End.wrong{}), o)
    case Fs.Turn.more{}:
      no.answer(Till(Nil{}, ds, u, i, Nt.End.more{}), o)

def sound.all(~limits: Cfg.Limits, rs: List<&2, List<&2, Word(8n)>>, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +a: Of(~limits, ds, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +w: Nu.Waits(js, u, ds), h: B.Waiting(k, u, E, p), +i: List<&2, Word(8n)>,
  o: R.True(Bp.End.is_answer(Fs.Flow.turns(rs, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), m, Fs.Prog.blocks(p))))) -> Till(rs, ds, u, i, Fs.Flow.turns(rs, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), m, Fs.Prog.blocks(p))):
  match rs:
    case Nil{}:
      +t = Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)
      sound.nil(t, m, ds, p, E, u, i, known.of(~limits, t, ds, p, E, a, js, k, u, w, h, i, m, {==}), o)
    case Con{+r, +rest}:
      +t = Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)
      sound.con(t, m, r, rest, ds, p, E, js, u, i, w, known.of(~limits, t, ds, p, E, a, js, k, u, w, h, i, m, {==}), o,
        f => g => +w2 => h2 => o2 => sound.all(~limits, rest, m, ds, p, E, a, Con{i, js}, Some{f}, Some{g}, w2, h2, r, o2))

# The program is never wrong
# --------------------------

def safe.nil(t: Fs.Turn, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, h: Known(t, ds, p, E, u, i), o: R.True(is_wrong(Fs.Flow.turns(Nil{}, t, m, Fs.Prog.blocks(p))))) -> Empty:
  match t:
    case Fs.Turn.halt{_}:
      K.ff(Empty, o)
    case Fs.Turn.ask{_, _}:
      K.ff(Empty, o)
    case Fs.Turn.none{}:
      K.ff(Empty, o)
    case Fs.Turn.wrong{}:
      (_, g) = h
      g
    case Fs.Turn.more{}:
      K.ff(Empty, o)

# the claim for the turns after the answer r
def AfterSafe(+m: Nat, -r: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, -E: D.Env, js: List<&2, List<&2, Word(8n)>>) -> Type:
  @+f: Fl.Val -> @+g: Cd.Val -> @w: Nu.Waits(js, Some{g}, ds) -> @h: B.Waiting(Some{f}, Some{g}, E, p) -> @o: R.True(is_wrong(Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f}, r), m, Fs.Prog.blocks(p)))) -> Empty

def safe.next(+m: Nat, +q: List<&2, Word(8n)>, +f: Fl.Val, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, w: Nu.Waits(js, u, ds),
  a: Asks(q, f, ds, p, E, u, i), o: R.True(is_wrong(Nt.End.after(q, Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f}, r), m, Fs.Prog.blocks(p))))), ih: AfterSafe(m, r, rest, ds, p, E, Con{i, js})) -> Empty:
  (+j, (+g, (e, h))) = a
  ih(f, g, waits.next(js, u, ds, i, j, q, g, w, e), h, after.wrong(q, Fs.Flow.turns(rest, Fs.Flow.turn(m, Fs.Prog.blocks(p), Some{f}, r), m, Fs.Prog.blocks(p)), o))

def safe.con(t: Fs.Turn, +m: Nat, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, w: Nu.Waits(js, u, ds),
  h: Known(t, ds, p, E, u, i), o: R.True(is_wrong(Fs.Flow.turns(Con{r, rest}, t, m, Fs.Prog.blocks(p)))), ih: AfterSafe(m, r, rest, ds, p, E, Con{i, js})) -> Empty:
  match t:
    case Fs.Turn.halt{_}:
      K.ff(Empty, o)
    case Fs.Turn.ask{+q, +f}:
      safe.next(m, q, f, r, rest, ds, p, E, js, u, i, w, asks.of(q, f, ds, p, E, u, i, h), o, ih)
    case Fs.Turn.none{}:
      K.ff(Empty, o)
    case Fs.Turn.wrong{}:
      (_, g) = h
      g
    case Fs.Turn.more{}:
      K.ff(Empty, o)

def safe.all(~limits: Cfg.Limits, rs: List<&2, List<&2, Word(8n)>>, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +a: Of(~limits, ds, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +w: Nu.Waits(js, u, ds), h: B.Waiting(k, u, E, p), +i: List<&2, Word(8n)>,
  o: R.True(is_wrong(Fs.Flow.turns(rs, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), m, Fs.Prog.blocks(p))))) -> Empty:
  match rs:
    case Nil{}:
      +t = Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)
      safe.nil(t, m, ds, p, E, u, i, known.of(~limits, t, ds, p, E, a, js, k, u, w, h, i, m, {==}), o)
    case Con{+r, +rest}:
      +t = Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)
      safe.con(t, m, r, rest, ds, p, E, js, u, i, w, known.of(~limits, t, ds, p, E, a, js, k, u, w, h, i, m, {==}), o,
        f => g => +w2 => h2 => o2 => safe.all(~limits, rest, m, ds, p, E, a, Con{i, js}, Some{f}, Some{g}, w2, h2, r, o2))

# What the plain code answers, the program does
# ---------------------------------------------

# what a turn t of u says of the turn of k, if it is over
def KnownK(t: Nu.Turn, p: Fs.Prog, -E: D.Env, k: Maybe<&2, Fl.Val>, i: List<&2, Word(8n)>) -> Data:
  match t:
    case Nu.Turn.more{}:
      Unit
    case t0:
      Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), t0, E, p)>

def knownk.of(~limits: Cfg.Limits, t: Nu.Turn, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, o: Of(~limits, ds, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, w: Nu.Waits(js, u, ds), h: B.Waiting(k, u, E, p), +i: List<&2, Word(8n)>, +j: Nat,
  +e: {Nu.Book.turn(j, ds, u, i) == t : Nu.Turn}) -> KnownK(t, p, E, k, i):
  match t:
    case Nu.Turn.more{}:
      Unit{}
    case Nu.Turn.halt{+a}:
      %e : Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), _, E, p)>
      of.complete(~limits, ds, p, E, o)(js, k, u, w, h, i, j, (%Equal.sym(Nu.Turn, Nu.Book.turn(j, ds, u, i), Nu.Turn.halt{a}, e) : R.True(B.Turn.is_past(_)); {==}))
    case Nu.Turn.ask{+a, +b}:
      %e : Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), _, E, p)>
      of.complete(~limits, ds, p, E, o)(js, k, u, w, h, i, j, (%Equal.sym(Nu.Turn, Nu.Book.turn(j, ds, u, i), Nu.Turn.ask{a, b}, e) : R.True(B.Turn.is_past(_)); {==}))
    case Nu.Turn.none{}:
      %e : Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), _, E, p)>
      of.complete(~limits, ds, p, E, o)(js, k, u, w, h, i, j, (%Equal.sym(Nu.Turn, Nu.Book.turn(j, ds, u, i), Nu.Turn.none{}, e) : R.True(B.Turn.is_past(_)); {==}))
    case Nu.Turn.wrong{}:
      %e : Sigma<&2, &2, Nat, m => B.Turn.same(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), _, E, p)>
      of.complete(~limits, ds, p, E, o)(js, k, u, w, h, i, j, (%Equal.sym(Nu.Turn, Nu.Book.turn(j, ds, u, i), Nu.Turn.wrong{}, e) : R.True(B.Turn.is_past(_)); {==}))

def HaltsK(-a: List<&2, Word(8n)>, -p: Fs.Prog, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, m => {Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == Fs.Turn.halt{a} : Fs.Turn}>

def haltsk.at(b: Fs.Turn, +a: List<&2, Word(8n)>, -p: Fs.Prog, -E: D.Env, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>, +m: Nat, e: {Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == b : Fs.Turn}, h: B.Turn.same(b, Nu.Turn.halt{a}, E, p)) -> HaltsK(a, p, k, i):
  match b:
    case Fs.Turn.halt{+a2}:
      (m, (%h : {Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == Fs.Turn.halt{_} : Fs.Turn}; e))
    case Fs.Turn.ask{_, _}:
      Empty.absurd(HaltsK(a, p, k, i), h)
    case Fs.Turn.none{}:
      Empty.absurd(HaltsK(a, p, k, i), h)
    case Fs.Turn.wrong{}:
      Empty.absurd(HaltsK(a, p, k, i), h)
    case Fs.Turn.more{}:
      Empty.absurd(HaltsK(a, p, k, i), h)

def haltsk.of(+a: List<&2, Word(8n)>, +p: Fs.Prog, -E: D.Env, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, h: KnownK(Nu.Turn.halt{a}, p, E, k, i)) -> HaltsK(a, p, k, i):
  (+m, g) = h
  haltsk.at(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), a, p, E, k, i, m, {==}, g)

def AsksK(-q: List<&2, Word(8n)>, -g: Cd.Val, -p: Fs.Prog, -E: D.Env, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Fl.Val, f => R.P2({Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == Fs.Turn.ask{q, f} : Fs.Turn}, B.Waiting(Some{f}, Some{g}, E, p))>>

def asksk.at(b: Fs.Turn, +q: List<&2, Word(8n)>, -g: Cd.Val, -p: Fs.Prog, -E: D.Env, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>, +m: Nat, e: {Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == b : Fs.Turn}, h: B.Turn.same(b, Nu.Turn.ask{q, g}, E, p)) -> AsksK(q, g, p, E, k, i):
  match b:
    case Fs.Turn.ask{+q2, +f}:
      (eq, w) = h
      (m, (f, ((%eq : {Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i) == Fs.Turn.ask{_, f} : Fs.Turn}; e), w)))
    case Fs.Turn.halt{_}:
      Empty.absurd(AsksK(q, g, p, E, k, i), h)
    case Fs.Turn.none{}:
      Empty.absurd(AsksK(q, g, p, E, k, i), h)
    case Fs.Turn.wrong{}:
      Empty.absurd(AsksK(q, g, p, E, k, i), h)
    case Fs.Turn.more{}:
      Empty.absurd(AsksK(q, g, p, E, k, i), h)

def asksk.of(+q: List<&2, Word(8n)>, +g: Cd.Val, +p: Fs.Prog, -E: D.Env, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, h: KnownK(Nu.Turn.ask{q, g}, p, E, k, i)) -> AsksK(q, g, p, E, k, i):
  (+m, w) = h
  asksk.at(Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), q, g, p, E, k, i, m, {==}, w)

# from some number of steps on, the run of k ends with e
def TillK(-rs: List<&2, List<&2, Word(8n)>>, -p: Fs.Prog, -k: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>, -e: Nt.End) -> Type:
  Sigma<&2, &1, Nat, n => @+m: Nat -> @l: T.Le(n, m) -> {Fs.Flow.turns(rs, Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i), m, Fs.Prog.blocks(p)) == e : Nt.End}>

def flow.halt(rs: List<&2, List<&2, Word(8n)>>, +a: List<&2, Word(8n)>, -m: Nat, -bs: List<&2, Fl.Block>) -> {Fs.Flow.turns(rs, Fs.Turn.halt{a}, m, bs) == Nt.End.halt{Nil{}, a} : Nt.End}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def tillk.halt(+rs: List<&2, List<&2, Word(8n)>>, +a: List<&2, Word(8n)>, +p: Fs.Prog, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, h: HaltsK(a, p, k, i)) -> TillK(rs, p, k, i, Nt.End.halt{Nil{}, a}):
  (+n, +e) = h
  +bs = Fs.Prog.blocks(p)
  (n, m => l => (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, bs, k, i), Fs.Turn.halt{a}, flow.later(n, m, bs, k, i, Fs.Turn.halt{a}, e, {==}, l)) : {Fs.Flow.turns(rs, _, m, bs) == Nt.End.halt{Nil{}, a} : Nt.End}; flow.halt(rs, a, m, bs)))

def tillk.last(+q: List<&2, Word(8n)>, -g: Cd.Val, +p: Fs.Prog, -E: D.Env, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, h: AsksK(q, g, p, E, k, i)) -> TillK(Nil{}, p, k, i, Nt.End.yield{[q]}):
  (+n, (+f, (e0, _))) = h
  +bs = Fs.Prog.blocks(p)
  +e = {e0 : {Fs.Flow.turn(n, bs, k, i) == Fs.Turn.ask{q, f} : Fs.Turn}}
  (n, m => l => (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, bs, k, i), Fs.Turn.ask{q, f}, flow.later(n, m, bs, k, i, Fs.Turn.ask{q, f}, e, {==}, l)) : {Fs.Flow.turns(Nil{}, _, m, bs) == Nt.End.yield{[q]} : Nt.End}; {==}))

def tillk.join(+q: List<&2, Word(8n)>, +f: Fl.Val, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +p: Fs.Prog, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +j: Nat, +e: {Fs.Flow.turn(j, Fs.Prog.blocks(p), k, i) == Fs.Turn.ask{q, f} : Fs.Turn}, +x: Nt.End, h: TillK(rest, p, Some{f}, r, x)) ->
  TillK(Con{r, rest}, p, k, i, Nt.End.after(q, x)):
  (+n, c) = h
  +bs = Fs.Prog.blocks(p)
  (Nat.add(j, n), m => +l => (%Equal.sym(Fs.Turn, Fs.Flow.turn(m, bs, k, i), Fs.Turn.ask{q, f}, flow.later(j, m, bs, k, i, Fs.Turn.ask{q, f}, e, {==}, T.le.trans(j, Nat.add(j, n), m, M.add.le.l(j, n), l))) : {Fs.Flow.turns(Con{r, rest}, _, m, bs) == Nt.End.after(q, x) : Nt.End};
    (%Equal.sym(Nt.End, Fs.Flow.turns(rest, Fs.Flow.turn(m, bs, Some{f}, r), m, bs), x, c(m, T.le.trans(n, Nat.add(j, n), m, T.le.more(j, n), l))) : {Nt.End.after(q, _) == Nt.End.after(q, x) : Nt.End}; {==})))

def AfterK(+j: Nat, r: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, -p: Fs.Prog, -E: D.Env, js: List<&2, List<&2, Word(8n)>>) -> Type:
  @+f: Fl.Val -> @+g: Cd.Val -> @w: Nu.Waits(js, Some{g}, ds) -> @h: B.Waiting(Some{f}, Some{g}, E, p) -> @o: R.True(Bp.End.is_answer(Nu.Book.turns(rest, Nu.Book.turn(j, ds, Some{g}, r), j, ds))) ->
    TillK(rest, p, Some{f}, r, Nu.Book.turns(rest, Nu.Book.turn(j, ds, Some{g}, r), j, ds))

def complete.next(+j: Nat, +q: List<&2, Word(8n)>, +g: Cd.Val, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, w: Nu.Waits(js, u, ds),
  a: AsksK(q, g, p, E, k, i), e: {Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{q, g} : Nu.Turn}, o: R.True(Bp.End.is_answer(Nt.End.after(q, Nu.Book.turns(rest, Nu.Book.turn(j, ds, Some{g}, r), j, ds)))), ih: AfterK(j, r, rest, ds, p, E, Con{i, js})) ->
  TillK(Con{r, rest}, p, k, i, Nt.End.after(q, Nu.Book.turns(rest, Nu.Book.turn(j, ds, Some{g}, r), j, ds))):
  (+n, (+f, (e0, h))) = a
  +x = Nu.Book.turns(rest, Nu.Book.turn(j, ds, Some{g}, r), j, ds)
  tillk.join(q, f, r, rest, p, k, i, n, e0, x, ih(f, g, waits.next(js, u, ds, i, j, q, g, w, e), h, after.answer(q, x, o)))

def complete.con(t: Nu.Turn, +j: Nat, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, w: Nu.Waits(js, u, ds),
  h: KnownK(t, p, E, k, i), e: {Nu.Book.turn(j, ds, u, i) == t : Nu.Turn}, o: R.True(Bp.End.is_answer(Nu.Book.turns(Con{r, rest}, t, j, ds))), ih: AfterK(j, r, rest, ds, p, E, Con{i, js})) -> TillK(Con{r, rest}, p, k, i, Nu.Book.turns(Con{r, rest}, t, j, ds)):
  match t:
    case Nu.Turn.halt{+a}:
      tillk.halt(Con{r, rest}, a, p, k, i, haltsk.of(a, p, E, k, i, h))
    case Nu.Turn.ask{+q, +g}:
      complete.next(j, q, g, r, rest, ds, p, E, js, k, u, i, w, asksk.of(q, g, p, E, k, i, h), e, o, ih)
    case Nu.Turn.none{}:
      no.answer(TillK(Con{r, rest}, p, k, i, Nt.End.none{}), o)
    case Nu.Turn.wrong{}:
      no.answer(TillK(Con{r, rest}, p, k, i, Nt.End.wrong{}), o)
    case Nu.Turn.more{}:
      no.answer(TillK(Con{r, rest}, p, k, i, Nt.End.more{}), o)

def complete.nil(t: Nu.Turn, +j: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, h: KnownK(t, p, E, k, i), o: R.True(Bp.End.is_answer(Nu.Book.turns(Nil{}, t, j, ds)))) -> TillK(Nil{}, p, k, i, Nu.Book.turns(Nil{}, t, j, ds)):
  match t:
    case Nu.Turn.halt{+a}:
      tillk.halt(Nil{}, a, p, k, i, haltsk.of(a, p, E, k, i, h))
    case Nu.Turn.ask{+q, +g}:
      tillk.last(q, g, p, E, k, i, asksk.of(q, g, p, E, k, i, h))
    case Nu.Turn.none{}:
      no.answer(TillK(Nil{}, p, k, i, Nt.End.none{}), o)
    case Nu.Turn.wrong{}:
      no.answer(TillK(Nil{}, p, k, i, Nt.End.wrong{}), o)
    case Nu.Turn.more{}:
      no.answer(TillK(Nil{}, p, k, i, Nt.End.more{}), o)

def complete.all(~limits: Cfg.Limits, rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +a: Of(~limits, ds, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +w: Nu.Waits(js, u, ds), h: B.Waiting(k, u, E, p), +i: List<&2, Word(8n)>,
  o: R.True(Bp.End.is_answer(Nu.Book.turns(rs, Nu.Book.turn(j, ds, u, i), j, ds)))) -> TillK(rs, p, k, i, Nu.Book.turns(rs, Nu.Book.turn(j, ds, u, i), j, ds)):
  match rs:
    case Nil{}:
      +t = Nu.Book.turn(j, ds, u, i)
      complete.nil(t, j, ds, p, E, k, i, knownk.of(~limits, t, ds, p, E, a, js, k, u, w, h, i, j, {==}), o)
    case Con{+r, +rest}:
      +t = Nu.Book.turn(j, ds, u, i)
      complete.con(t, j, r, rest, ds, p, E, js, k, u, i, w, knownk.of(~limits, t, ds, p, E, a, js, k, u, w, h, i, j, {==}), {==}, o,
        f => g => +w2 => h2 => o2 => complete.all(~limits, rest, j, ds, p, E, a, Con{i, js}, Some{f}, Some{g}, w2, h2, r, o2))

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

def turn.mono(+n: Nat, +m: Nat, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, l: T.Le(n, m)) -> T.Le(Nu.Turn.words(n, ds, u, i), Nu.Turn.words(m, ds, u, i)):
  +a = Nu.Start.words(u, i)
  +b = Nu.Run.words(n, Nv.Book.code(ds), Nu.Turn.start(u, ds, i))
  +c = Nu.Run.words(m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i))
  max.le(a, b, Nat.max(a, c), Rk.max.l(a, c), T.le.trans(b, c, Nat.max(a, c), words.mono(n, m, Nv.Book.code(ds), Nu.Turn.start(u, ds, i), l), Rk.max.r(a, c)))

# from some number of steps on, the session of u holds w words but for 8
def Holds(-w: Nat, rs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> Type:
  Sigma<&2, &1, Nat, n => @+k: Nat -> @l: T.Le(n, k) -> T.Le(w, 8n+Nat.max(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)))>

# the same of the turns after this one
def Rest(-w: Nat, rs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> Type:
  Sigma<&2, &1, Nat, n => @+k: Nat -> @l: T.Le(n, k) -> T.Le(w, 8n+Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds))>

def holds.join(+v: Nat, +w: Nat, +rs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, a: Sigma<&2, &2, Nat, j => T.Le(v, 8n+Nu.Turn.words(j, ds, u, i))>, b: Rest(w, rs, ds, u, i)) -> Holds(Nat.max(v, w), rs, ds, u, i):
  (+j, +g) = a
  (+n, f) = b
  (Nat.add(j, n), k => +l => max.le(v, w, 8n+Nat.max(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)),
    T.le.trans(v, 8n+Nu.Turn.words(j, ds, u, i), 8n+Nat.max(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)), g,
      T.le.trans(Nu.Turn.words(j, ds, u, i), Nu.Turn.words(k, ds, u, i), Nat.max(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)),
        turn.mono(j, k, ds, u, i, T.le.trans(j, Nat.add(j, n), k, M.add.le.l(j, n), l)), Rk.max.l(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)))),
    T.le.trans(w, 8n+Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds), 8n+Nat.max(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)),
      f(k, T.le.trans(n, Nat.add(j, n), k, T.le.more(j, n), l)), Rk.max.r(Nu.Turn.words(k, ds, u, i), Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)))))

def rest.none(+rs: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> Rest(0n, rs, ds, u, i):
  (0n, k => l => T.le.zero(8n+Nu.Book.turns.words(rs, Nu.Book.turn(k, ds, u, i), k, ds)))

def rest.ask(+w: Nat, +q: List<&2, Word(8n)>, +g: Cd.Val, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +j: Nat, +e: {Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{q, g} : Nu.Turn}, h: Holds(w, rest, ds, Some{g}, r)) ->
  Rest(w, Con{r, rest}, ds, u, i):
  (+n, f) = h
  (Nat.add(j, n), k => +l => (%Equal.sym(Nu.Turn, Nu.Book.turn(k, ds, u, i), Nu.Turn.ask{q, g}, turn.later(j, k, ds, u, i, Nu.Turn.ask{q, g}, e, {==}, T.le.trans(j, Nat.add(j, n), k, M.add.le.l(j, n), l))) : T.Le(w, 8n+Nu.Book.turns.words(Con{r, rest}, _, k, ds));
    f(k, T.le.trans(n, Nat.add(j, n), k, T.le.more(j, n), l))))

# the words of the turns from the one of k on
def Flow.held(rs: List<&2, List<&2, Word(8n)>>, +m: Nat, +bs: List<&2, Fl.Block>, +k: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>) -> Nat:
  Nat.max(Fs.Turn.words(m, bs, k, i), Fs.Flow.turns.words(rs, Fs.Flow.turn(m, bs, k, i), m, bs))

def AfterWords(+m: Nat, +r: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, -E: D.Env, js: List<&2, List<&2, Word(8n)>>) -> Type:
  @+f: Fl.Val -> @+g: Cd.Val -> @w: Nu.Waits(js, Some{g}, ds) -> @h: B.Waiting(Some{f}, Some{g}, E, p) -> Holds(Flow.held(rest, m, Fs.Prog.blocks(p), Some{f}, r), rest, ds, Some{g}, r)

def rest.next(+m: Nat, +q: List<&2, Word(8n)>, +f: Fl.Val, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, w: Nu.Waits(js, u, ds),
  a: Asks(q, f, ds, p, E, u, i), ih: AfterWords(m, r, rest, ds, p, E, Con{i, js})) -> Rest(Flow.held(rest, m, Fs.Prog.blocks(p), Some{f}, r), Con{r, rest}, ds, u, i):
  (+j, (+g, (e0, h))) = a
  +e = {e0 : {Nu.Book.turn(j, ds, u, i) == Nu.Turn.ask{q, g} : Nu.Turn}}
  rest.ask(Flow.held(rest, m, Fs.Prog.blocks(p), Some{f}, r), q, g, r, rest, ds, u, i, j, e, ih(f, g, waits.next(js, u, ds, i, j, q, g, w, e), h))

def rest.of(t: Fs.Turn, +m: Nat, +r: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +js: List<&2, List<&2, Word(8n)>>, +u: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, w: Nu.Waits(js, u, ds),
  h: Known(t, ds, p, E, u, i), ih: AfterWords(m, r, rest, ds, p, E, Con{i, js})) -> Rest(Fs.Flow.turns.words(Con{r, rest}, t, m, Fs.Prog.blocks(p)), Con{r, rest}, ds, u, i):
  match t:
    case Fs.Turn.ask{+q, +f}:
      rest.next(m, q, f, r, rest, ds, p, E, js, u, i, w, asks.of(q, f, ds, p, E, u, i, h), ih)
    case Fs.Turn.halt{_}:
      rest.none(Con{r, rest}, ds, u, i)
    case Fs.Turn.none{}:
      rest.none(Con{r, rest}, ds, u, i)
    case Fs.Turn.wrong{}:
      rest.none(Con{r, rest}, ds, u, i)
    case Fs.Turn.more{}:
      rest.none(Con{r, rest}, ds, u, i)

def words.all(~limits: Cfg.Limits, rs: List<&2, List<&2, Word(8n)>>, +m: Nat, +ds: List<&2, Bk.Def>, +p: Fs.Prog, +E: D.Env, +a: Of(~limits, ds, p, E), +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Fl.Val>, +u: Maybe<&2, Cd.Val>, +w: Nu.Waits(js, u, ds), +h: B.Waiting(k, u, E, p), +i: List<&2, Word(8n)>) ->
  Holds(Flow.held(rs, m, Fs.Prog.blocks(p), k, i), rs, ds, u, i):
  match rs:
    case Nil{}:
      holds.join(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), 0n, Nil{}, ds, u, i, of.words(~limits, ds, p, E, a)(js, k, u, w, h, i, m), rest.none(Nil{}, ds, u, i))
    case Con{+r, +rest}:
      +t = Fs.Flow.turn(m, Fs.Prog.blocks(p), k, i)
      holds.join(Fs.Turn.words(m, Fs.Prog.blocks(p), k, i), Fs.Flow.turns.words(Con{r, rest}, t, m, Fs.Prog.blocks(p)), Con{r, rest}, ds, u, i, of.words(~limits, ds, p, E, a)(js, k, u, w, h, i, m),
        rest.of(t, m, r, rest, ds, p, E, js, u, i, w, known.of(~limits, t, ds, p, E, a, js, k, u, w, h, i, m, {==}), f => g => +w2 => +h2 => words.all(~limits, rest, m, ds, p, E, a, Con{i, js}, Some{f}, Some{g}, w2, h2, r)))
