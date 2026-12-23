# Kinds: the turns of a session
# =============================
#
# A turn after the first one starts with the call of a function that the turn before
# gave, on the next input (../../Naive/turns.bend). Such a start is well formed, so each
# state of the turn is fine, and so on for the next turn.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Session/impl.bend as Sn
import ../../../Shared/shared.bend as Sd
import ../impl.bend as Cd
import ../spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Naive/turns.bend as Nu
import ./kinds.bend as K
import ./run.bend as R
import ./fine.bend as F
import ./book.bend as B
import ./starts.bend as St

# Values that a run gives
# -----------------------

# the last value of a run
def end.wf(+n: Nat, +kd: List<&2, Cd.Def>, +s: Cd.Step, -v: Cd.Val, p: K.Dfs(kd, kd), w: K.Wp(s, kd), h: {Cd.State.run(n, kd, s) == Cd.Step.done{v} : Cd.Step}) ->
  K.Wf(v, kd, K.Shape.one{K.Sort.term{}}):
  (%h : K.Wp(_, kd); R.run.wp(n, kd, s, p, w) : K.Wp(Cd.Step.done{v}, kd))

# the components of a pair
def pair.fst(-q: Bk.Quan, -a: Cd.Val, -b: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(Cd.Val.tup{q, a, b}, kd, K.Shape.one{K.Sort.term{}})) -> K.Wf(a, kd, K.Shape.one{K.Sort.term{}}):
  (wa, _) = w
  wa

def pair.snd(-q: Bk.Quan, -a: Cd.Val, -b: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(Cd.Val.tup{q, a, b}, kd, K.Shape.one{K.Sort.term{}})) -> K.Wf(b, kd, K.Shape.one{K.Sort.term{}}):
  (_, wb) = w
  wb

# Calls
# -----

# an input
def input.wf(i: List<&2, Word(8n)>, -kd: List<&2, Cd.Def>) -> K.Wf(Sp.Val.of(Pg.Program.bytes(i)), kd, K.Shape.one{K.Sort.term{}}):
  B.data.wf(Pg.Program.bytes(i), kd)

# the value f on the value x, with no frames; d: x is dead
def call.wp(+ds: List<&2, Bk.Def>, +d: Bool, +f: Cd.Val, +x: Cd.Val, wf: K.Wf(f, Nv.Book.code(ds), K.Shape.one{K.Sort.term{}}), wx: K.Wf(x, Nv.Book.code(ds), K.Shape.one{K.Sort.term{}})) ->
  K.Wp(Cd.Step.app(Nv.Book.code(ds), d, f, x, Nil{}), Nv.Book.code(ds)):
  St.fun.wp(ds, d, f, x, Nil{}, wf, wx, {==})

# Turns
# -----

# the function k that waits for the input of a turn, if any, is well formed
def Wk(k: Maybe<&2, Cd.Val>, -kd: List<&2, Cd.Def>) -> Data:
  match k:
    case Some{f}:
      K.Wf(f, kd, K.Shape.one{K.Sort.term{}})
    case None{}:
      Unit

# the start of a turn
def turn.wp(+ds: List<&2, Bk.Def>, k: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, w: Wk(k, Nv.Book.code(ds))) -> K.Wp(Nu.Turn.start(k, ds, i), Nv.Book.code(ds)):
  match k:
    case Some{+f}:
      call.wp(ds, False{}, f, Sp.Val.of(Pg.Program.bytes(i)), w, input.wf(i, Nv.Book.code(ds)))
    case None{}:
      B.begin.wp(ds, i)

# each state of a turn is fine, when the function that waits is well formed
def start.fine(+ds: List<&2, Bk.Def>, +k: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, +n: Nat, +t: Cd.State, w: Wk(k, Nv.Book.code(ds)),
  h: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)) == Cd.Step.next{t} : Cd.Step}) -> K.True(Ks.State.is_fine(Nv.Book.code(ds), t)):
  F.run.fine(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i), t, B.book.k(ds), turn.wp(ds, k, i, w), h)

# Requests
# --------

# the function that the turn t gives for the next one, if any, is well formed
def Wt(t: Nu.Turn, -kd: List<&2, Cd.Def>) -> Data:
  match t:
    case Nu.Turn.ask{_, f}:
      K.Wf(f, kd, K.Shape.one{K.Sort.term{}})
    case _:
      Unit

def ask.if(ok: Bool, req: Maybe<&2, List<&2, Word(8n)>>, -k: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(k, kd, K.Shape.one{K.Sort.term{}})) -> Wt(Nu.Ask.if(ok, req, k), kd):
  match ok req:
    case True{} Some{_}:
      w
    case True{} None{}:
      Unit{}
    case False{} _:
      Unit{}

def ask.end(e: Cd.Val, +j: List<&2, Word(8n)>, +r: Cd.Val, +k: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(k, kd, K.Shape.one{K.Sort.term{}})) ->
  Wt(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, r, Cd.Val.tup{Bk.Quan.Q1{}, k, e}}}), kd):
  match e:
    case Cd.Val.lab{+u}:
      ask.if(Sd.Name.is_eq(j, Sn.Session.name.do()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Sp.Val.bytes(r), k, kd, w)
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

def ask.fun(c: Cd.Val, +j: List<&2, Word(8n)>, +r: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(c, kd, K.Shape.one{K.Sort.term{}})) ->
  Wt(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, r, c}}), kd):
  match c:
    case Cd.Val.tup{Bk.Quan.Q1{}, +k, +e}:
      (wk, _) = w
      ask.end(e, j, r, k, kd, wk)
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

def ask.req(b: Cd.Val, +j: List<&2, Word(8n)>, -kd: List<&2, Cd.Def>, w: K.Wf(b, kd, K.Shape.one{K.Sort.term{}})) -> Wt(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, b}), kd):
  match b:
    case Cd.Val.tup{Bk.Quan.Q1{}, +r, +c}:
      (_, wc) = w
      ask.fun(c, j, r, kd, wc)
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

def ask.lab(a: Cd.Val, +b: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(b, kd, K.Shape.one{K.Sort.term{}})) -> Wt(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, a, b}), kd):
  match a:
    case Cd.Val.lab{+j}:
      ask.req(b, j, kd, w)
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.tup{_, _, _}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

# the function of the request that v is
def ask.wf(v: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(v, kd, K.Shape.one{K.Sort.term{}})) -> Wt(Nu.Val.ask(v), kd):
  match v:
    case Cd.Val.tup{Bk.Quan.Q1{}, +a, +b}:
      (_, wb) = w
      ask.lab(a, b, kd, wb)
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _}:
      Unit{}
    case Cd.Val.tup{Bk.Quan.Q2{}, _, _}:
      Unit{}
    case Cd.Val.lab{_}:
      Unit{}
    case Cd.Val.rfl{}:
      Unit{}
    case Cd.Val.opq{}:
      Unit{}
    case Cd.Val.fun{_, _, _}:
      Unit{}
    case Cd.Val.exp{_, _}:
      Unit{}
    case Cd.Val.pap{_, _, _}:
      Unit{}
    case Cd.Val.nil{}:
      Unit{}
    case Cd.Val.con{_, _}:
      Unit{}

def turn.of(bs: Maybe<&2, List<&2, Word(8n)>>, +v: Cd.Val, -kd: List<&2, Cd.Def>, w: K.Wf(v, kd, K.Shape.one{K.Sort.term{}})) -> Wt(Nu.Val.turn.of(bs, v), kd):
  match bs:
    case Some{_}:
      Unit{}
    case None{}:
      ask.wf(v, kd, w)

def step.turn(s: Cd.Step, -kd: List<&2, Cd.Def>, w: K.Wp(s, kd)) -> Wt(Nu.Step.turn(s), kd):
  match s:
    case Cd.Step.next{_}:
      Unit{}
    case Cd.Step.done{+v}:
      turn.of(Sp.Val.bytes(v), v, kd, w)
    case Cd.Step.stuck{}:
      Unit{}
    case Cd.Step.wrong{}:
      Unit{}

# the function that a turn gives for the next one
def turn.next(+ds: List<&2, Bk.Def>, +n: Nat, +k: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, w: Wk(k, Nv.Book.code(ds))) -> Wt(Nu.Book.turn(n, ds, k, i), Nv.Book.code(ds)):
  step.turn(Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)), Nv.Book.code(ds), R.run.wp(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i), B.book.k(ds), turn.wp(ds, k, i, w)))

# the same, when the turn is known
def turn.ask(+ds: List<&2, Bk.Def>, +n: Nat, +k: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>, -req: List<&2, Word(8n)>, -f: Cd.Val, w: Wk(k, Nv.Book.code(ds)),
  h: {Nu.Book.turn(n, ds, k, i) == Nu.Turn.ask{req, f} : Nu.Turn}) -> Wk(Some{f}, Nv.Book.code(ds)):
  (%h : Wt(_, Nv.Book.code(ds)); turn.next(ds, n, k, i, w) : Wt(Nu.Turn.ask{req, f}, Nv.Book.code(ds)))

# The law
# -------

# the function that waits after the turns with the inputs js
def waits.wk(js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, -k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds)) -> Wk(k, Nv.Book.code(ds)):
  match js:
    case Nil{}:
      %Equal.sym(Maybe<&2, Cd.Val>, k, None{}, w) : Wk(_, Nv.Book.code(ds))
      Unit{}
    case Con{+i, rest}:
      (+k0, +n, req, f, w0, e, ek) = w
      %Equal.sym(Maybe<&2, Cd.Val>, k, Some{f}, ek) : Wk(_, Nv.Book.code(ds))
      turn.ask(ds, n, k0, i, req, f, waits.wk(rest, ds, k0, w0), e)

def Nu.turn.fine(ds, js, k, w, i, n, s, h):
  start.fine(ds, k, i, n, s, waits.wk(js, ds, k, w), h)

# What a turn holds
# -----------------

# each place of a turn is well formed: so is what its states hold (starts.bend), and its
# last value
def turn.at(+ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds), +i: List<&2, Word(8n)>, +n: Nat, -s: Cd.Step,
  h: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)) == s : Cd.Step}) -> K.Wp(s, Nv.Book.code(ds)):
  %h : K.Wp(_, Nv.Book.code(ds))
  R.run.wp(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i), B.book.k(ds), turn.wp(ds, k, i, waits.wk(js, ds, k, w)))

# the value of a term that a state of a turn names holds no list
def turn.clean(+ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +k: Maybe<&2, Cd.Val>, w: Nu.Waits(js, k, ds), +i: List<&2, Word(8n)>, +n: Nat, +c: Cd.Code, +e: Cd.Val, +fs: List<&2, Cd.Frame>,
  +a: Cd.Atom, +v: Cd.Val, h: {Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k, ds, i)) == Cd.Step.next{Cd.State{c, e, fs}} : Cd.Step},
  hv: {Cd.Atom.val(Nv.Book.code(ds), e, a) == Some{v} : Maybe<&2, Cd.Val>}, t: K.True(Ks.Val.is_term(v))) -> K.True(Ks.Val.is_clean(v)):
  St.held.clean(v, Nv.Book.code(ds), St.state.held(Nv.Book.code(ds), c, e, fs, a, v, turn.at(ds, js, k, w, i, n, Cd.Step.next{Cd.State{c, e, fs}}, h), hv), t)
