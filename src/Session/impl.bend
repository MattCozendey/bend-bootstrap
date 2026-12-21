import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg

# Session
# =======
#
# Pure interaction-protocol semantics for sessions and effects on untouched
# Eval (README 1.2). A session program starts from Program.start(i) and at
# each turn stops at either:
#   bytes        -- plain list of bytes (session ends with final output bytes)
#   Do{req, k}   -- emit request bytes req; resume on response bytes r via
#                   App Q1 k (Program.bytes(r))
#
# Never-ending multi-agent servers are specified on every finite prefix of
# host responses via Session.Trace.yield.

# Types
# -----

# one stopped turn of a session program
type Session.Step is Data:
  Session.Step.halt{out: List<&2, Word(8n)>}
  Session.Step.do{req: List<&2, Word(8n)>, k: Bk.Term}

# observable trace on a finite list of host responses: emitted requests in
# order, ending either in Halt with final bytes or in a yield prefix
type Session.Trace is Data:
  Session.Trace.halt{reqs: List<&2, List<&2, Word(8n)>>, out: List<&2, Word(8n)>}
  Session.Trace.yield{reqs: List<&2, List<&2, Word(8n)>>}

# Constructor Names
# -----------------

def Session.name.do() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(68), Sd.Byte.from_u32(111)]

# Step Decoding
# -------------

type Session.DoPayload is Data:
  Session.DoPayload.mk{req: List<&2, Word(8n)>, k: Bk.Term}

def Session.unstep.do(ok: Bool, req: Maybe<&2, List<&2, Word(8n)>>, k: Bk.Term) -> Maybe<&2, Session.DoPayload>:
  match ok req:
    case True{} Some{bs}:
      Some{Session.DoPayload.mk{bs, k}}
    case _ _:
      None{}

def Session.unstep.as_do(t: Bk.Term) -> Maybe<&2, Session.DoPayload>:
  match t:
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k},
        Bk.Term.Tup{Bk.Quan.Q1{}, req, Bk.Term.Tup{Bk.Quan.Q1{}, cont, Bk.Term.Lab{+u}}}}:
      Session.unstep.do(
        Sd.Name.is_eq(k, Session.name.do()) && Sd.Name.is_eq(u, Pg.Program.name.unit()),
        Pg.Program.unbytes(req), cont)
    case _:
      None{}

def Session.unstep.from_do(d: Maybe<&2, Session.DoPayload>) -> Maybe<&2, Session.Step>:
  match d:
    case None{}:
      None{}
    case Some{Session.DoPayload.mk{bs, k}}:
      Some{Session.Step.do{bs, k}}

def Session.unstep.or_do(bs: Maybe<&2, List<&2, Word(8n)>>, t: Bk.Term) -> Maybe<&2, Session.Step>:
  match bs:
    case Some{out}:
      Some{Session.Step.halt{out}}
    case None{}:
      Session.unstep.from_do(Session.unstep.as_do(t))

# decode a stopped Bend2 value into plain bytes (halt) or Do{req, k}
def Session.unstep(+t: Bk.Term) -> Maybe<&2, Session.Step>:
  Session.unstep.or_do(Pg.Program.unbytes(t), t)

def Session.step_of.if(ok: Bool, v: Bk.Term) -> Maybe<&2, Session.Step>:
  match ok:
    case True{}:
      Session.unstep(v)
    case False{}:
      None{}

def Session.step_of(ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>) -> Maybe<&2, Session.Step>:
  match r:
    case None{}:
      None{}
    case Some{+v}:
      Session.step_of.if(El.Eval.vals(ds, v, False{}), v)

# Trace Semantics
# ---------------

def Session.trace.cons(req: List<&2, Word(8n)>, tr: Maybe<&2, Session.Trace>) -> Maybe<&2, Session.Trace>:
  match tr:
    case None{}:
      None{}
    case Some{Session.Trace.halt{reqs, out}}:
      Some{Session.Trace.halt{Con{req, reqs}, out}}
    case Some{Session.Trace.yield{reqs}}:
      Some{Session.Trace.yield{Con{req, reqs}}}

def Session.resume(k: Bk.Term, resp: List<&2, Word(8n)>) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, k, Pg.Program.bytes(resp)}

def Session.gives.turn(
  +ds: List<&2, Bk.Def>,
  rs: List<&2, List<&2, Word(8n)>>,
  st: Maybe<&2, Session.Step>,
  ns: List<&2, Nat>
) -> Maybe<&2, Session.Trace>:
  match rs st:
    case _ None{}:
      None{}
    case _ Some{Session.Step.halt{out}}:
      Some{Session.Trace.halt{[], out}}
    case Nil{} Some{Session.Step.do{req, _}}:
      Some{Session.Trace.yield{[req]}}
    case Con{r, rs2} Some{Session.Step.do{req, k}}:
      match ns:
        case Nil{}:
          None{}
        case Con{n, ns2}:
          Session.trace.cons(req,
            Session.gives.turn(ds, rs2, Session.step_of(ds, El.Eval.steps(n, ds, Session.resume(k, r))), ns2))

def Session.gives.of(
  r: Maybe<List<&2, Bk.Def>>,
  ns: List<&2, Nat>,
  i: List<&2, Word(8n)>,
  rs: List<&2, List<&2, Word(8n)>>
) -> Maybe<&2, Session.Trace>:
  match r ns:
    case Some{+ds} Con{n0, ns2}:
      Session.gives.turn(ds, rs, Session.step_of(ds, El.Eval.steps(n0, ds, Pg.Program.start(i))), ns2)
    case _ _:
      None{}

# what the session program of book bytes p gives on initial input i and
# subsequent host responses rs, taking exactly the per-turn Eval steps ns
def Session.gives(
  p: List<&2, Word(8n)>,
  i: List<&2, Word(8n)>,
  rs: List<&2, List<&2, Word(8n)>>,
  ns: List<&2, Nat>
) -> Maybe<&2, Session.Trace>:
  Session.gives.of(Bk.Book.read(p), ns, i, rs)

# Enough Bounds (README 4.2)
# --------------------------

def Session.largest.turn(
  +ds: List<&2, Bk.Def>,
  rs: List<&2, List<&2, Word(8n)>>,
  st: Maybe<&2, Session.Step>,
  ns: List<&2, Nat>
) -> Nat:
  match rs st:
    case Con{r, rs2} Some{Session.Step.do{_, k}}:
      match ns:
        case Nil{}:
          0n
        case Con{+n, ns2}:
          +t = Session.resume(k, r)
          Nat.max(Pg.Program.largest.go(n, ds, t),
            Session.largest.turn(ds, rs2, Session.step_of(ds, El.Eval.steps(n, ds, t)), ns2))
    case _ _:
      0n

def Session.largest.of(
  r: Maybe<List<&2, Bk.Def>>,
  ns: List<&2, Nat>,
  i: List<&2, Word(8n)>,
  rs: List<&2, List<&2, Word(8n)>>
) -> Nat:
  match r ns:
    case Some{+ds} Con{+n0, ns2}:
      +t0 = Pg.Program.start(i)
      Nat.max(Pg.Program.largest.go(n0, ds, t0),
        Session.largest.turn(ds, rs, Session.step_of(ds, El.Eval.steps(n0, ds, t0)), ns2))
    case _ _:
      0n

# the largest term reached across all turns of a session run
def Session.largest(
  p: List<&2, Word(8n)>,
  i: List<&2, Word(8n)>,
  rs: List<&2, List<&2, Word(8n)>>,
  ns: List<&2, Nat>
) -> Nat:
  Session.largest.of(Bk.Book.read(p), ns, i, rs)

# memory budget for a session run: depends only on p, i, rs and ns (README 4.2)
def Session.need(
  +p: List<&2, Word(8n)>,
  i: List<&2, Word(8n)>,
  rs: List<&2, List<&2, Word(8n)>>,
  ns: List<&2, Nat>
) -> Nat:
  Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size(p), Session.largest(p, i, rs, ns))), 16777216n)
