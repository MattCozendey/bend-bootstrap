# The parts of a step of a pair
# =============================
#
# What pair_role.bend needs of the link, one def for each part. Not one of them speaks of the machines of the roles, but Told and Heard, that read a message.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./rows.bend as R
import ./roles.bend as Rk
import ./grows.bend as Gr
import ./supply.bend as Su
import ./says_law.bend as Sl
import ./pair_state.bend as Ps

def Heap() -> Data:
  Ne.Heap<T.Bytes()>

# main: whether the pair is main
type Env is Data:
  Env{r: Ro.Run, main: Bool, ns: Bo.Names, d: Ps.Dues}

def Env.r(e: Env) -> Ro.Run:
  match e:
    case Env{x, _, _, _}:
      x

def Env.main(e: Env) -> Bool:
  match e:
    case Env{_, x, _, _}:
      x

def Env.ns(e: Env) -> Bo.Names:
  match e:
    case Env{_, _, x, _}:
      x

def Env.d(e: Env) -> Ps.Dues:
  match e:
    case Env{_, _, _, x}:
      x

def Env.all(e: Env) -> Ro.Due:
  Ps.Dues.all(Env.d(e))

def Env.one(e: Env) -> Ro.Due:
  Ps.Dues.one(Env.d(e))

def Env.two(e: Env) -> Ro.Due:
  Ps.Dues.two(Env.d(e))

# Two states
# ----------

def fix(e: Env, +t: Ro.Talk, +l: L.Link, h: Heap(), +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks()) -> R.Fix:
  match e h:
    case Env{r, main, ns, _} Ne.Heap{names, b}:
      R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, b}

# in a step. t: the talk of the outside, a, b: those of the roles
def Good(+e: Env, +t: Ro.Talk, +l: L.Link, +h: Heap(), +a: Ro.Talk, +b: Ro.Talk) -> Type:
  Sigma<I.Items(), d => Sigma<I.Ranks(), g => Sigma<I.Ranks(), z => Sigma<I.Ranks(), o => Ps.Mid(fix(e, t, l, h, d, g, z, o), a, b) & Ps.Sized(Env.d(e), h, l)>>>>

# between two steps
def Begin(+e: Env, +t: Ro.Talk, +l: L.Link, +h: Heap(), +a: Ro.Talk, +b: Ro.Talk) -> Type:
  Sigma<I.Items(), d => Sigma<I.Ranks(), g => Sigma<I.Ranks(), z => Sigma<I.Ranks(), o => Ps.Start(fix(e, t, l, h, d, g, z, o), a, b) & Ps.Sized(Env.d(e), h, l)>>>>

# there is a number left for the next call, and for the next body
def Free(+l: L.Link, +h: Heap()) -> Data:
  {L.Link.is_full(l) || Ne.Heap.is_full(T.Bytes(), h) == False{} : Bool}

# What holds always
# -----------------

def Flags(-l: L.Link, -m: L.Link, -v: L.Who) -> Data:
  K.P2({I.s.runs(m, v) == I.s.runs(l, v) : Bool}, {I.s.dead(m, v) == I.s.dead(l, v) : Bool})

# from l to m no step starts or ends, and a full link stays full. It needs nothing of l
def Calm(-l: L.Link, -m: L.Link) -> Data:
  K.P2({L.Link.main(m) == L.Link.main(l) : Bool}, K.P2(Gr.On(l, m), K.P2(Flags(l, m, L.Who.one{}), K.P2(Flags(l, m, L.Who.two{}), Flags(l, m, L.Who.out{})))))

# The talk of a role
# ------------------

def pick(w: L.Who, a: Ro.Talk, b: Ro.Talk) -> Ro.Talk:
  match w:
    case L.Who.one{}:
      a
    case _:
      b

def put.one(w: L.Who, a: Ro.Talk, v: Ro.Talk) -> Ro.Talk:
  match w:
    case L.Who.one{}:
      v
    case _:
      a

def put.two(w: L.Who, b: Ro.Talk, v: Ro.Talk) -> Ro.Talk:
  match w:
    case L.Who.one{}:
      b
    case _:
      v

def due(+e: Env, w: L.Who) -> Ro.Due:
  match w:
    case L.Who.one{}:
      Env.one(e)
    case _:
      Env.two(e)

# whether the role w is main
def leads(+e: Env, w: L.Who) -> Bool:
  match w:
    case L.Who.one{}:
      Env.main(e)
    case _:
      False{}

# The row of the outside
# ----------------------

def Hear(-u: Unit) -> Type:
  @+e: Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+ss: List<&2, Ro.Say<T.Bytes()>> -> @+ps: List<&2, L.Who> -> @+u: Ro.Talk -> @+cs: List<&2, Ro.Claim> ->
    Begin(e, t, l, h, a, b) -> {Ro.Says.hear(ss, Env.main(e), Env.ns(e), t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>} -> Ro.Claims.hold(Env.r(e), cs) -> Ps.Fits(Env.all(e), Ro.size(Ro.Says.bytes(ss))) ->
    Free(Sl.said(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{h, Nil{}}), L.Link.next(l, ps)), Sl.heap.of(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{h, Nil{}}))) ->
    Good(e, u, Sl.said(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{h, Nil{}}), L.Link.next(l, ps)), Sl.heap.of(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{h, Nil{}})), a, b)

def Hear.calm(-u: Unit) -> Type:
  @+l: L.Link -> @+ss: List<&2, Ro.Say<L.Body>> -> @+ps: List<&2, L.Who> -> Calm(l, L.Link.says(ss, L.Link.next(l, ps)))

# The next act
# ------------

def act.link(x: L.Acting) -> L.Link:
  match x:
    case L.Acting{l, _}:
      l

# the step of a role that runs
def Takes(x: L.Acting) -> Data:
  match x:
    case L.Acting{+m, L.Act.take{L.Who.one{}}}:
      {I.s.runs(m, L.Who.one{}) == True{} : Bool}
    case L.Acting{+m, L.Act.take{L.Who.two{}}}:
      {I.s.runs(m, L.Who.two{}) == True{} : Bool}
    case L.Acting{_, L.Act.take{L.Who.out{}}}:
      Empty
    case _:
      Unit

def Act(-u: Unit) -> Type:
  @+e: Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+w: L.Who -> Good(e, t, l, h, a, b) -> Good(e, t, act.link(L.Link.act(l, w)), h, a, b)

def Act.calm(-u: Unit) -> Type:
  @+l: L.Link -> @+w: L.Who -> {I.s.runs(l, L.Who.out{}) == False{} : Bool} -> K.P2(Calm(l, act.link(L.Link.act(l, w))), Takes(L.Link.act(l, w)))

def Wake(-u: Unit) -> Type:
  @+e: Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+c: U32 -> Good(e, t, l, h, a, b) -> Good(e, t, L.Link.wake(l, c), h, a, b)

def Wake.calm(-u: Unit) -> Type:
  @+l: L.Link -> @+c: U32 -> Calm(l, L.Link.wake(l, c))

# A role that ends
# ----------------

# the role w ends, and is not the main of the pair
def Died(-u: Unit) -> Type:
  @+e: Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+w: L.Who -> Rk.is.role(w) -> {leads(e, w) == False{} : Bool} -> Good(e, t, l, h, a, b) -> Good(e, t, L.Link.died(l, w), h, a, b)

# the other one does not see it
def Died.calm(-u: Unit) -> Type:
  @+l: L.Link -> @+w: L.Who -> Rk.is.role(w) ->
    K.P2({L.Link.main(L.Link.died(l, w)) == L.Link.main(l) : Bool}, K.P2(Gr.On(l, L.Link.died(l, w)), K.P2({I.s.dead(L.Link.died(l, w), w) == True{} : Bool}, K.P2({I.s.runs(L.Link.died(l, w), w) == False{} : Bool}, K.P2(Flags(l, L.Link.died(l, w), L.Who.other(w)), Flags(l, L.Link.died(l, w), L.Who.out{}))))))

# A step of a role
# ----------------

# w ran, and ended in this step
def Fell(-u: Unit) -> Type:
  @+e: Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+w: L.Who -> Rk.is.role(w) -> {leads(e, w) == False{} : Bool} -> {I.s.runs(l, w) == True{} : Bool} -> Good(e, t, l, h, a, b) -> Good(e, t, L.Link.died(L.Link.taken(l, w), w), h, a, b)

def Taken.calm(-u: Unit) -> Type:
  @+l: L.Link -> @+w: L.Who -> Rk.is.role(w) ->
    K.P2({L.Link.main(L.Link.taken(l, w)) == L.Link.main(l) : Bool}, K.P2(Gr.On(l, L.Link.taken(l, w)), K.P2({I.s.runs(L.Link.taken(l, w), w) == False{} : Bool}, K.P2({I.s.dead(L.Link.taken(l, w), w) == I.s.dead(l, w) : Bool}, K.P2(Flags(l, L.Link.taken(l, w), L.Who.other(w)), Flags(l, L.Link.taken(l, w), L.Who.out{}))))))

# The message of a role
# ---------------------

type Now is Data:
  Now{l: L.Link, h: Ne.Heap<T.Bytes()>}

def Now.l(x: Now) -> L.Link:
  match x:
    case Now{l, _}:
      l

def Now.h(x: Now) -> Heap():
  match x:
    case Now{_, h}:
      h

def now.parts(p: Ne.Parts<T.Bytes()>, l: L.Link, w: L.Who, ns: List<&2, Ro.Note>, last: Ro.Last, q: Maybe<&2, L.Body>) -> Now:
  match p:
    case Ne.Parts{h, ps}:
      Now{L.Link.told(l, w, ps, ns, last, q), h}

def now.asked(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, k: Ne.Asked<T.Bytes()>, y: X, l: L.Link, w: L.Who, es: List<&2, Ro.Entry>, ns: List<&2, Ro.Note>, last: Ro.Last) -> Now:
  match k:
    case Ne.Asked{h, q}:
      now.parts(Ne.Parts.name(~T.Bytes(), ~X, ~read, ~Nil{}, es, y, Ne.Parts{h, Nil{}}), l, w, ns, last, q)

# the link and the bodies after the message m of w. y: the role after its step
def now(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Ro.Tell, +y: X, l: L.Link, h: Heap(), w: L.Who) -> Now:
  match m:
    case Ro.Tell{es, ns, +last}:
      now.asked(~X, ~read, Ne.Last.name(~T.Bytes(), ~X, ~read, ~Nil{}, last, y, h), y, l, w, es, ns, last)

def entries(m: Ro.Tell) -> List<&2, Ro.Entry>:
  match m:
    case Ro.Tell{es, _, _}:
      es

# L3. w ran, and its step is taken in with its message
def Told(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Type:
  @+e: Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+w: L.Who -> @+m: Ro.Tell -> @+y: X -> @-N: (Ro.Talk -> Type) -> Rk.is.role(w) -> Good(e, t, l, h, a, b) -> {I.s.runs(l, w) == True{} : Bool} ->
    Free(Now.l(now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Now.h(now(~X, ~read, m, y, L.Link.taken(l, w), h, w))) -> {Ro.Due.is_kept(due(e, w), Nat.add(Ro.size(Ro.Tell.bytes(m)), Ro.Tell.size(m))) == True{} : Bool} -> Ro.Tell.is_right(~X, ~read, m, Env.r(e), leads(e, w), Env.ns(e), y, pick(w, a, b), N) ->
    Sigma<Ro.Talk, v => N(v) & {Ro.Talk.lent(v) == Ne.Entries.lend(entries(m), Ro.Talk.lent(pick(w, a, b))) : List<&2, Ro.Spot>} & Good(e, t, Now.l(now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), Now.h(now(~X, ~read, m, y, L.Link.taken(l, w), h, w)), put.one(w, a, v), put.two(w, b, v))>

# a right message alone gives the talk after it
def Heard(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Type:
  @+r: Ro.Run -> @+main: Bool -> @+ns: Bo.Names -> @+m: Ro.Tell -> @+y: X -> @+u: Ro.Talk -> @-N: (Ro.Talk -> Type) -> Ro.Tell.is_right(~X, ~read, m, r, main, ns, y, u, N) ->
    Sigma<Ro.Talk, v => N(v) & {Ro.Talk.lent(v) == Ne.Entries.lend(entries(m), Ro.Talk.lent(u)) : List<&2, Ro.Spot>}>

def Told.calm(-u: Unit) -> Type:
  @+l: L.Link -> @+w: L.Who -> @+ps: List<&2, L.Part> -> @+ns: List<&2, Ro.Note> -> @+last: Ro.Last -> @+q: Maybe<&2, L.Body> -> Calm(l, L.Link.told(l, w, ps, ns, last, q))

# Before the pair speaks
# ----------------------

def Give(-u: Unit) -> Type:
  @+e: Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+w: L.Who -> @+k: U32 -> Good(e, t, l, h, a, b) -> Good(e, t, L.Link.give_up(l, w, k), h, a, b)

def Give.calm(-u: Unit) -> Type:
  @+l: L.Link -> @+w: L.Who -> @+k: U32 -> Calm(l, L.Link.give_up(l, w, k))

def Clean(-u: Unit) -> Type:
  @+e: Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> Good(e, t, l, h, a, b) -> Good(e, t, L.Link.clean(l), h, a, b)

def Clean.calm(-u: Unit) -> Type:
  @+l: L.Link -> Calm(l, L.Link.clean(l))

# The rows of the roles
# ---------------------

def Launch.link(x: L.Launch) -> L.Link:
  match x:
    case L.Launch{l, _}:
      l

# the role w starts, or not. Then no word of the user is left for it
def Launched(+e: Env, +t: Ro.Talk, +l: L.Link, +h: Heap(), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, x: L.Launch) -> Type:
  match x:
    case L.Launch{+m, None{}}:
      Good(e, t, m, h, a, b) & K.P2({I.s.word(m, w) == False{} : Bool}, K.P2(Flags(l, m, L.Who.one{}), Flags(l, m, L.Who.two{})))
    case L.Launch{+m, Some{+ss}}:
      Sigma<Ro.Talk, v => Sigma<List<&2, Ro.Claim>, cs => {Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, h), leads(e, w), Env.ns(e), pick(w, a, b)) == Some{Ro.Heard{v, cs}} : Maybe<&2, Ro.Heard>} & Ro.Claims.hold(Env.r(e), cs) & Ps.Fits(due(e, w), Ro.size(Ro.Says.bytes(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, h)))) &
        Good(e, t, m, h, put.one(w, a, v), put.two(w, b, v)) & K.P2({I.s.word(m, w) == False{} : Bool}, K.P2(Flags(l, m, L.Who.other(w)), K.P2({I.s.runs(l, w) == False{} : Bool}, K.P2({I.s.dead(l, w) == False{} : Bool}, K.P2({I.s.runs(m, w) == True{} : Bool}, {I.s.dead(m, w) == False{} : Bool})))))>>

def Launch(-u: Unit) -> Type:
  @+e: Env -> Ps.Covers(Env.d(e)) -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+w: L.Who -> Rk.is.role(w) -> Good(e, t, l, h, a, b) -> Launched(e, t, l, h, a, b, w, L.Link.launch(l, w))

def Launch.full(-u: Unit) -> Type:
  @+l: L.Link -> @+w: L.Who -> Gr.On(l, Launch.link(L.Link.launch(l, w)))

# The message to the outside
# --------------------------

def Out.link(x: L.Out) -> L.Link:
  match x:
    case L.Out{l, _}:
      l

# the heap reads a body by its number
def look(x: Heap(), a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  Ro.Bytes.exact(Ne.Heap.get(~T.Bytes(), x, U32.from_nat(a)), n)

# the bodies that nobody needs are gone, and the message can be read in the heap that is left
def Sent(+e: Env, +t: Ro.Talk, +l: L.Link, +h: Heap(), +a: Ro.Talk, +b: Ro.Talk, x: L.Out) -> Type:
  match x:
    case L.Out{+m, +w}:
      Sigma<Ro.Talk, v => (@-N: (Ro.Talk -> Type) -> N(v) -> Ro.Tell.is_right(~Heap(), ~look, w, Env.r(e), Env.main(e), Env.ns(e), Ne.Heap.free(~T.Bytes(), L.Link.gone(m), h), t, N)) &
        Begin(e, v, L.Link.with_gone(m, Nil{}), Ne.Heap.free(~T.Bytes(), L.Link.gone(m), h), a, b) & K.P2({Ro.Due.is_kept(Env.all(e), Nat.add(Ro.size(Ro.Tell.bytes(w)), Ro.Tell.size(w))) == True{} : Bool}, K.P2(Flags(l, m, L.Who.one{}), Flags(l, m, L.Who.two{})))>

def Say(-u: Unit) -> Type:
  @+e: Env -> Ps.Covers(Env.d(e)) -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> @+is_last: Bool -> Good(e, t, l, h, a, b) -> {I.s.word(l, L.Who.one{}) == False{} : Bool} -> Sent(e, t, l, h, a, b, L.Link.out_of(l, is_last))

def Say.full(-u: Unit) -> Type:
  @+l: L.Link -> @+is_last: Bool -> Gr.On(l, Out.link(L.Link.out_of(l, is_last)))

# The first state
# ---------------

def First(-u: Unit) -> Type:
  @+r: Ro.Run -> @+main: Bool -> @+ns: Bo.Names -> @+rs: List<&2, T.Bytes()> -> @+cap: Nat -> @+slots: U32 -> @+all: Ro.Due -> @+one: Ro.Due -> @+two: Ro.Due ->
    Begin(Env{r, main, ns, Ps.Dues{all, one, two, cap}}, Ro.Talk.new(main, rs), L.Link.new(main, cap, slots), Ne.Heap{L.Supply.new(), Tr.Tree.none{}}, Ro.Talk.new(main, rs), Ro.Talk.new(False{}, rs))
