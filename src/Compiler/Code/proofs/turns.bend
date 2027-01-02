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
import ../../../Shared/proofs/split.bend as By

# Values that a run gives
# -----------------------

# Calls
# -----

# an input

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
      St.fun.wp(ds, False{}, f, Sp.Val.of(Pg.Program.bytes(i)), Nil{}, w, B.data.wf(Pg.Program.bytes(i), Nv.Book.code(ds)), {==})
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

def step.turn(s: Cd.Step, -kd: List<&2, Cd.Def>, w: K.Wp(s, kd)) -> Wt(Nu.Step.turn(s), kd):
  match s:
    case Cd.Step.next{_}:
      Unit{}
    case Cd.Step.done{+v}:
      By.maybe(List<&2, Word(8n)>, Sp.Val.bytes(v), bs => Wt(Nu.Val.turn.of(bs, v), kd), {\{Cd.Val.tup: \{Bk.Quan.Q1: +a => +b => \{Tuple: _ => wb => {\{Cd.Val.lab: +j => \{Cd.Val.tup: \{Bk.Quan.Q1: +r => +c => \{Tuple: _ => wc => {\{Cd.Val.tup: \{Bk.Quan.Q1: +k => +e => \{Tuple: wk => _ => {\{Cd.Val.lab: +u => By.bool(Sd.Name.is_eq(j, Sn.Session.name.do()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), ok => Wt(Nu.Ask.if(ok, Sp.Val.bytes(r), k), kd), By.maybe(List<&2, Word(8n)>, Sp.Val.bytes(r), req => Wt(Nu.Ask.if(True{}, req, k), kd), Unit{}, _ => wk), By.maybe(List<&2, Word(8n)>, Sp.Val.bytes(r), req => Wt(Nu.Ask.if(False{}, req, k), kd), Unit{}, _ => Unit{})); \{Cd.Val.rfl: Unit{}; \{Cd.Val.opq: Unit{}; \{Cd.Val.tup: _ => _ => _ => Unit{}; \{Cd.Val.fun: _ => _ => _ => Unit{}; \{Cd.Val.exp: _ => _ => Unit{}; \{Cd.Val.pap: _ => _ => _ => Unit{}; \{Cd.Val.nil: Unit{}; \{Cd.Val.con: _ => _ => Unit{}; \{}}}}}}}}}} : @e2: Cd.Val -> Wt(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, r, Cd.Val.tup{Bk.Quan.Q1{}, k, e2}}}), kd)}(e); \{}}; \{Bk.Quan.Q0: _ => _ => w2 => Unit{}; \{Bk.Quan.Q2: _ => _ => w2 => Unit{}; \{}}}}; \{Cd.Val.lab: _ => w2 => Unit{}; \{Cd.Val.rfl: w2 => Unit{}; \{Cd.Val.opq: w2 => Unit{}; \{Cd.Val.fun: _ => _ => _ => w2 => Unit{}; \{Cd.Val.exp: _ => _ => w2 => Unit{}; \{Cd.Val.pap: _ => _ => _ => w2 => Unit{}; \{Cd.Val.nil: w2 => Unit{}; \{Cd.Val.con: _ => _ => w2 => Unit{}; \{}}}}}}}}}} : @c2: Cd.Val -> @w2: K.Wf(c2, kd, K.Shape.one{K.Sort.term{}}) -> Wt(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{j}, Cd.Val.tup{Bk.Quan.Q1{}, r, c2}}), kd)}(c, wc); \{}}; \{Bk.Quan.Q0: _ => _ => w3 => Unit{}; \{Bk.Quan.Q2: _ => _ => w3 => Unit{}; \{}}}}; \{Cd.Val.lab: _ => w3 => Unit{}; \{Cd.Val.rfl: w3 => Unit{}; \{Cd.Val.opq: w3 => Unit{}; \{Cd.Val.fun: _ => _ => _ => w3 => Unit{}; \{Cd.Val.exp: _ => _ => w3 => Unit{}; \{Cd.Val.pap: _ => _ => _ => w3 => Unit{}; \{Cd.Val.nil: w3 => Unit{}; \{Cd.Val.con: _ => _ => w3 => Unit{}; \{}}}}}}}}}}; \{Cd.Val.rfl: +b2 => w3 => Unit{}; \{Cd.Val.opq: +b2 => w3 => Unit{}; \{Cd.Val.tup: _ => _ => _ => +b2 => w3 => Unit{}; \{Cd.Val.fun: _ => _ => _ => +b2 => w3 => Unit{}; \{Cd.Val.exp: _ => _ => +b2 => w3 => Unit{}; \{Cd.Val.pap: _ => _ => _ => +b2 => w3 => Unit{}; \{Cd.Val.nil: +b2 => w3 => Unit{}; \{Cd.Val.con: _ => _ => +b2 => w3 => Unit{}; \{}}}}}}}}}} : @a2: Cd.Val -> @+b2: Cd.Val -> @w3: K.Wf(b2, kd, K.Shape.one{K.Sort.term{}}) -> Wt(Nu.Val.ask(Cd.Val.tup{Bk.Quan.Q1{}, a2, b2}), kd)}(a, b, wb); \{}}; \{Bk.Quan.Q0: _ => _ => w4 => Unit{}; \{Bk.Quan.Q2: _ => _ => w4 => Unit{}; \{}}}}; \{Cd.Val.lab: _ => w4 => Unit{}; \{Cd.Val.rfl: w4 => Unit{}; \{Cd.Val.opq: w4 => Unit{}; \{Cd.Val.fun: _ => _ => _ => w4 => Unit{}; \{Cd.Val.exp: _ => _ => w4 => Unit{}; \{Cd.Val.pap: _ => _ => _ => w4 => Unit{}; \{Cd.Val.nil: w4 => Unit{}; \{Cd.Val.con: _ => _ => w4 => Unit{}; \{}}}}}}}}}} : @v2: Cd.Val -> @w4: K.Wf(v2, kd, K.Shape.one{K.Sort.term{}}) -> Wt(Nu.Val.ask(v2), kd)}(v, w), _ => Unit{})
    case Cd.Step.stuck{}:
      Unit{}
    case Cd.Step.wrong{}:
      Unit{}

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
      (%e : Wt(_, Nv.Book.code(ds)); step.turn(Cd.State.run(n, Nv.Book.code(ds), Nu.Turn.start(k0, ds, i)), Nv.Book.code(ds), R.run.wp(n, Nv.Book.code(ds), Nu.Turn.start(k0, ds, i), B.book.k(ds), turn.wp(ds, k0, i, waits.wk(rest, ds, k0, w0)))) : Wt(Nu.Turn.ask{req, f}, Nv.Book.code(ds)))

def Nu.turn.fine(ds, js, k, w, i, n, s, h):
  start.fine(ds, k, i, n, s, waits.wk(js, ds, k, w), h)

# What a turn holds
# -----------------
