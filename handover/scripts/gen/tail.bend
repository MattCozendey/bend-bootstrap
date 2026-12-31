
# The tables of the talk of a role w
# ----------------------------------

# w has the call: its row brought it, and w did not hear yet that nobody needs it
def is_with(r: L.Runs, +w: L.Who) -> Bool:
  match r:
    case L.Runs.at{v}:
      L.Who.is_same(v, w)
    case L.Runs.stop{v}:
      L.Who.is_same(v, w)
    case _:
      False{}

def role.got(d: Items(), l: L.Link, w: L.Who, k: U32) -> Maybe<&2, Bo.Item>:
  by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), n => item(d, n))

def role.sent(d: Items(), l: L.Link, w: L.Who, k: U32) -> Maybe<&2, Bo.Item>:
  by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), n => item(d, n))

def opened(p: Maybe<&2, U32>, o: Maybe<&2, Pa.Offer>) -> Maybe<&2, Ro.Open>:
  by(Pa.Offer, Ro.Open, o, t => Some{Ro.Open{p, t}})

def role.open(d: Items(), +l: L.Link, w: L.Who, t: U32) -> Maybe<&2, Ro.Open>:
  by(U32, Ro.Open, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), t), c => by(L.Call, Ro.Open, call(l, c), (+x) => opened(L.Call.under(x), offer(d, x))))

def role.work(d: Items(), l: L.Link, w: L.Who, c: U32) -> Maybe<&2, Pa.Offer>:
  by(L.Call, Pa.Offer, call(l, c), (+x) => Bool.pick(Maybe<&2, Pa.Offer>, is_with(L.Call.runs(x), w), offer(d, x), None{}))

# The tables of the talk of the outside, for which the pair is the role
# ---------------------------------------------------------------------

def out.got(d: Items(), l: L.Link, k: U32) -> Maybe<&2, Bo.Item>:
  role.sent(d, l, L.Who.out{}, k)

def out.sent(d: Items(), l: L.Link, k: U32) -> Maybe<&2, Bo.Item>:
  role.got(d, l, L.Who.out{}, k)

def ticket(l: L.Link, root: Maybe<&2, U32>) -> Maybe<&2, U32>:
  by(U32, U32, root, r => by(L.Call, U32, call(l, r), x => Some{L.Call.t(x)}))

def out.open(d: Items(), +l: L.Link, c: U32) -> Maybe<&2, Ro.Open>:
  by(L.Call, Ro.Open, call(l, c), (+x) => Bool.pick(Maybe<&2, Ro.Open>, is_with(L.Call.runs(x), L.Who.out{}), opened(ticket(l, L.Call.root(x)), offer(d, x)), None{}))

def out.work(d: Items(), +l: L.Link, t: U32) -> Maybe<&2, Pa.Offer>:
  by(U32, Pa.Offer, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, L.Who.out{})), t), c => by(L.Call, Pa.Offer, call(l, c), x => offer(d, x)))

# What a role waits for
# ---------------------

def tickets(cs: L.Us(), +l: L.Link, ts: L.Us()) -> L.Us():
  match cs:
    case Nil{}:
      ts
    case Con{c, rest}:
      tickets(rest, l, Con{Maybe.default(&2, U32, by(L.Call, U32, call(l, c), x => Some{L.Call.t(x)}), 0), ts})

# The users of a node
# -------------------

def times(ns: L.Us(), +n: U32) -> Nat:
  match ns:
    case Nil{}:
      0n
    case Con{k, rest}:
      Nat.add(Bool.pick(Nat, U32.is_eq(k, n), 1n, 0n), times(rest, n))

def sum(~A: Data, ~f: U32 -> A -> Nat, t: L.Dict(A), +n: U32) -> Nat:
  match t:
    case Tr.Tree.none{}:
      0n
    case Tr.Tree.node{None{}, lo, hi}:
      Nat.add(sum(~A, ~f, lo, n), sum(~A, ~f, hi, n))
    case Tr.Tree.node{Some{x}, lo, hi}:
      Nat.add(f(n, x), Nat.add(sum(~A, ~f, lo, n), sum(~A, ~f, hi, n)))

def one_if(b: Bool) -> Nat:
  Bool.pick(Nat, b, 1n, 0n)

def key.uses(n: U32, k: U32) -> Nat:
  one_if(U32.is_eq(k, n))

def shape.uses(n: U32, x: L.Shape) -> Nat:
  times(L.Shape.kids(x), n)

def answer.uses(a: L.Answer, n: U32) -> Nat:
  match a:
    case L.Answer.value{v}:
      one_if(U32.is_eq(v, n))
    case _:
      0n

def call.uses(+n: U32, +x: L.Call) -> Nat:
  Nat.add(one_if(U32.is_eq(L.Call.node(x), n)), answer.uses(L.Call.answer(x), n))

def keys.uses(l: L.Link, w: L.Who, n: U32) -> Nat:
  sum(~U32, ~key.uses, L.Side.keys(L.Link.side(l, w)), n)

# the count of a node is what uses it, and what was lost and is not counted yet
def uses(+l: L.Link, +n: U32) -> Nat:
  Nat.add(keys.uses(l, L.Who.one{}, n), Nat.add(keys.uses(l, L.Who.two{}, n), Nat.add(keys.uses(l, L.Who.out{}, n),
    Nat.add(sum(~L.Shape, ~shape.uses, L.Link.shapes(l), n), Nat.add(sum(~L.Call, ~call.uses, L.Link.calls(l), n), times(L.Link.loose(l), n))))))

# The numbers of bodies
# ---------------------

def user.body(s: Maybe<&2, Ro.Say<L.Body>>) -> L.Us():
  match s:
    case Some{x}:
      L.Say.body(x)
    case None{}:
      Nil{}

def asked(l: L.Link) -> L.Us():
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, asked, _, _}:
      asked

# how often a body is in use: as a node, as a word of the user, or as a request
def body.uses(+l: L.Link, +n: U32) -> Nat:
  Nat.add(one_if(l.node(l, n)), Nat.add(times(user.body(L.Side.user(L.Link.side(l, L.Who.one{}))), n), Nat.add(times(L.Body.name(L.Link.ask(l)), n), Nat.add(times(asked(l), n), times(L.Link.gone(l), n)))))

# What a role waits for, by its talk and by the link
# --------------------------------------------------

def Us.are_one(a: L.Us(), b: L.Us()) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      U32.is_eq(x, y) && Us.are_one(xs, ys)
    case _ _:
      False{}

# u: the talk of the role. A role that runs waits for nothing
def is.waiting(runs: Bool, x: L.Wait, y: Ro.Wait, open: Ro.Table(Ro.Open), l: L.Link) -> Bool:
  match runs x y:
    case True{} _ Ro.Wait.none{}:
      True{}
    case False{} L.Wait.none{} Ro.Wait.none{}:
      True{}
    case False{} L.Wait.user{} Ro.Wait.begin{}:
      True{}
    case False{} L.Wait.user{} Ro.Wait.response{}:
      True{}
    case False{} L.Wait.named{+cs, _} Ro.Wait.any{ts}:
      L.Us.are(cs) && Us.are_one(tickets(cs, l, Nil{}), ts)
    case False{} L.Wait.any{} Ro.Wait.any{+ts}:
      L.Us.are(ts) && Us.are_one(Ro.Opens.names(open), ts)
    case _ _ _:
      False{}

def Wait.is_asking(w: Ro.Wait) -> Bool:
  match w:
    case Ro.Wait.begin{}:
      True{}
    case Ro.Wait.response{}:
      True{}
    case _:
      False{}

def Wait.is_begin(w: Ro.Wait) -> Bool:
  match w:
    case Ro.Wait.begin{}:
      True{}
    case _:
      False{}

def Bs() -> Data:
  List<&2, Word(8n)>

# the pair waits for the user when its main does, and has not got the word
def is.asked(+l: L.Link, aw: Ro.Wait, +tw: Ro.Wait) -> Bool:
  +s = L.Link.side(l, L.Who.one{})
  Tt.same(is_user(L.Side.wait(s)) && Bool.not(L.Side.runs(s)) && Bool.not(s.word(l, L.Who.one{})), Wait.is_asking(tw)) && Tt.so(Wait.is_asking(tw), Tt.same(Wait.is_begin(aw), Wait.is_begin(tw)))
