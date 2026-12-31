import re,sys
from dsl import *
B='WORKTREE/src/Targets/Pair/proofs/link/'
old=open(B+'inv.bend').read() if len(sys.argv)<2 else open(sys.argv[1]).read()
head='''# What the state of a link means
# ==============================
#
# Three talks go on: that of role one, that of role two, and that of the outside. Here is what each field of the link says of them, and what
# holds inside of the link. Inv is all of it. There is no proof here, so a run can test it.
#
# d: the item of each node. g: how deep each call is in the calls that it is a part of. A talk of a role is the one after its last message, and after the row of the step that runs.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../partner.bend as Pa
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./every.bend as Ev

def Items() -> Data:
  L.Dict(Bo.Item)

def by(-A: Data, -B: Data, m: Maybe<&2, A>, f: A -> Maybe<&2, B>) -> Maybe<&2, B>:
  match m:
    case Some{x}:
      f(x)
    case None{}:
      None{}

# it is there, and is right
def there(-A: Data, m: Maybe<&2, A>, f: A -> Bool) -> Bool:
  match m:
    case Some{x}:
      f(x)
    case None{}:
      False{}

def is_at(m: Maybe<&2, U32>, +k: U32) -> Bool:
  there(U32, m, n => U32.is_eq(n, k))

def has(ks: L.Us(), +k: U32) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      U32.is_eq(j, k) || has(rest, k)

def in_queue(q: L.Queue, +k: U32) -> Bool:
  match q:
    case L.Queue{todo, late}:
      has(todo, k) || has(late, k)

def answers(n: L.News) -> L.Queue:
  match n:
    case L.News{a, _, _}:
      a

def submits(n: L.News) -> L.Queue:
  match n:
    case L.News{_, s, _}:
      s

def cancels(n: L.News) -> L.Queue:
  match n:
    case L.News{_, _, c}:
      c

def item(d: Items(), n: U32) -> Maybe<&2, Bo.Item>:
  Tr.Tree.get(~Bo.Item, d, n)

def call(l: L.Link, c: U32) -> Maybe<&2, L.Call>:
  Tr.Tree.get(~L.Call, L.Link.calls(l), c)

def offer(d: Items(), x: L.Call) -> Maybe<&2, Pa.Offer>:
  Ro.Item.offer(item(d, L.Call.node(x)))

# What a call c has
# -----------------

def of(l: L.Link, c: U32, p: L.Call -> Bool) -> Bool:
  there(L.Call, call(l, c), p)

def c.has(l: L.Link, c: U32) -> Bool:
  L.Dict.has(~L.Call, L.Link.calls(l), c)

def c.open(l: L.Link, c: U32) -> Bool:
  of(l, c, x => L.Call.is_open(x))

def c.from(l: L.Link, c: U32, +w: L.Who) -> Bool:
  of(l, c, x => L.Who.is_same(L.Call.from(x), w))

def c.ticket(l: L.Link, c: U32, +t: U32) -> Bool:
  of(l, c, x => U32.is_eq(L.Call.t(x), t))

def c.under(l: L.Link, c: U32, +k: U32) -> Bool:
  of(l, c, x => is_at(L.Call.under(x), k))

def c.is_part(l: L.Link, c: U32) -> Bool:
  of(l, c, x => Maybe.is_some(&2, U32, L.Call.under(x)))

def c.root(l: L.Link, c: U32, +r: U32) -> Bool:
  of(l, c, x => is_at(L.Call.root(x), r))

def c.is_rooted(l: L.Link, c: U32) -> Bool:
  of(l, c, x => Maybe.is_some(&2, U32, L.Call.root(x)))

# w did not hear of it yet
def c.new(l: L.Link, c: U32, +w: L.Who) -> Bool:
  of(l, c, x => L.Runs.is_new(L.Call.runs(x), w))

# w has it: its row brought it
def c.at(l: L.Link, c: U32, +w: L.Who) -> Bool:
  of(l, c, x => L.Runs.is_at(L.Call.runs(x), w))

# w has it, and did not hear yet that nobody needs it
def c.stop(l: L.Link, c: U32, +w: L.Who) -> Bool:
  of(l, c, x => L.Runs.is_stop(L.Call.runs(x), w))

def c.idle(l: L.Link, c: U32) -> Bool:
  of(l, c, x => L.Runs.is_none(L.Call.runs(x)))

def Runs.goes(r: L.Runs) -> Bool:
  match r:
    case L.Runs.new{_}:
      True{}
    case L.Runs.at{_}:
      True{}
    case L.Runs.stop{_}:
      False{}
    case L.Runs.none{}:
      False{}

def c.goes(l: L.Link, c: U32) -> Bool:
  of(l, c, x => Runs.goes(L.Call.runs(x)))

def Runs.stops(r: L.Runs) -> Bool:
  match r:
    case L.Runs.stop{_}:
      True{}
    case L.Runs.new{_}:
      False{}
    case L.Runs.at{_}:
      False{}
    case L.Runs.none{}:
      False{}

def c.stops(l: L.Link, c: U32) -> Bool:
  of(l, c, x => Runs.stops(L.Call.runs(x)))

def c.near(l: L.Link, c: U32) -> Bool:
  of(l, c, x => L.Runs.is_near(L.Call.runs(x)))

# it has no answer yet
def c.silent(l: L.Link, c: U32) -> Bool:
  of(l, c, x => L.Answer.is_none(L.Call.answer(x)))

def Answer.at(a: L.Answer, +n: U32) -> Bool:
  match a:
    case L.Answer.value{v}:
      U32.is_eq(v, n)
    case L.Answer.none{}:
      False{}
    case L.Answer.local{}:
      False{}

def c.value(l: L.Link, c: U32, +n: U32) -> Bool:
  of(l, c, x => Answer.at(L.Call.answer(x), n))

def c.node(l: L.Link, c: U32, +n: U32) -> Bool:
  of(l, c, x => U32.is_eq(L.Call.node(x), n))

def c.part(l: L.Link, c: U32, +e: U32) -> Bool:
  of(l, c, x => L.Dict.has(~Unit, L.Call.parts(x), e))

def c.away(l: L.Link, c: U32, +e: U32) -> Bool:
  of(l, c, x => L.Dict.has(~Unit, L.Call.away(x), e))

# What a side w has
# -----------------

def s.open(l: L.Link, w: L.Who, t: U32, +c: U32) -> Bool:
  is_at(Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), t), c)

def s.work(l: L.Link, w: L.Who, c: U32) -> Bool:
  L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c)

def s.near(l: L.Link, w: L.Who, c: U32) -> Bool:
  L.Dict.has(~Unit, L.Side.near(L.Link.side(l, w)), c)

def s.awaits(l: L.Link, w: L.Who, c: U32) -> Bool:
  L.Dict.has(~Unit, L.Side.awaits(L.Link.side(l, w)), c)

def s.first(l: L.Link, w: L.Who, +c: U32) -> Bool:
  has(L.Side.first(L.Link.side(l, w)), c)

def s.answers(l: L.Link, w: L.Who, +c: U32) -> Bool:
  in_queue(answers(L.Side.news(L.Link.side(l, w))), c)

def s.submits(l: L.Link, w: L.Who, +c: U32) -> Bool:
  in_queue(submits(L.Side.news(L.Link.side(l, w))), c)

def s.cancels(l: L.Link, w: L.Who, +c: U32) -> Bool:
  in_queue(cancels(L.Side.news(L.Link.side(l, w))), c)

def s.dead(l: L.Link, w: L.Who) -> Bool:
  L.Side.is_dead(L.Link.side(l, w))

def s.runs(l: L.Link, w: L.Who) -> Bool:
  L.Side.runs(L.Link.side(l, w))

def Wait.names(x: L.Wait) -> L.Us():
  match x:
    case L.Wait.named{cs, _}:
      cs
    case _:
      Nil{}

def Wait.wakes(x: L.Wait) -> L.Us():
  match x:
    case L.Wait.named{_, wake}:
      wake
    case _:
      Nil{}

def s.named(l: L.Link, w: L.Who, +c: U32) -> Bool:
  has(Wait.names(L.Side.wait(L.Link.side(l, w))), c)

# it waits for c, and did not look yet whether the other role has it
def s.wakes(l: L.Link, w: L.Who, +c: U32) -> Bool:
  has(Wait.wakes(L.Side.wait(L.Link.side(l, w))), c)

def is_user(x: L.Wait) -> Bool:
  match x:
    case L.Wait.user{}:
      True{}
    case _:
      False{}

def s.waits_user(l: L.Link, w: L.Who) -> Bool:
  is_user(L.Side.wait(L.Link.side(l, w)))

# it has a word of the user
def s.word(l: L.Link, w: L.Who) -> Bool:
  Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(L.Link.side(l, w)))

def s.cell(l: L.Link, w: L.Who, k: U32, +n: U32) -> Bool:
  is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), n)

def s.has(l: L.Link, w: L.Who, n: U32, +k: U32) -> Bool:
  is_at(Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Link.side(l, w))), n), k)

def s.key(l: L.Link, w: L.Who, k: U32, +n: U32) -> Bool:
  is_at(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), n)

# Nodes and what they say
# -----------------------

def shape(l: L.Link, n: U32) -> Maybe<&2, L.Shape>:
  Tr.Tree.get(~L.Shape, L.Link.shapes(l), n)

def l.node(l: L.Link, n: U32) -> Bool:
  Maybe.is_some(&2, L.Shape, shape(l, n))

def l.kid(l: L.Link, n: U32, +k: U32) -> Bool:
  there(L.Shape, shape(l, n), x => has(L.Shape.kids(x), k))

def d.item(d: Items(), n: U32) -> Bool:
  Maybe.is_some(&2, Bo.Item, item(d, n))

def d.value(d: Items(), n: U32) -> Bool:
  Maybe.is_some(&2, Fl.Val, Ro.Item.value(item(d, n)))

def d.offer(l: L.Link, +d: Items(), c: U32) -> Bool:
  of(l, c, x => Maybe.is_some(&2, Pa.Offer, offer(d, x)))

def Answer.says(a: L.Answer, d: Items()) -> Bool:
  match a:
    case L.Answer.value{v}:
      d.value(d, v)
    case L.Answer.none{}:
      True{}
    case L.Answer.local{}:
      True{}

def d.answer(l: L.Link, +d: Items(), c: U32) -> Bool:
  of(l, c, x => Answer.says(L.Call.answer(x), d))

# How deep a call is
# ------------------

def Ranks() -> Data:
  L.Dict(Nat)

def rank(g: Ranks(), c: U32) -> Nat:
  Maybe.default(&2, Nat, Tr.Tree.get(~Nat, g, c), 0n)

def g.less(+g: Ranks(), a: U32, b: U32) -> Bool:
  Nat.is_lt(rank(g, a), rank(g, b))

# What may be wrong for a while
# -----------------------------
#
# In the middle of a step. stops: calls that nobody needs, still to be stopped. tidies: calls that are over, still to be taken out. freed: roots
# whose calls outside are gone, still to be stopped. outs: calls outside, still to be freed. parts: calls whose parent does not list them any longer, still to be closed. bares: calls
# whose parts are gone. over: a side whose wait ends with the row that is made now. dies: a side that is ending. row: the side that gets a row now, and
# what was in its queues before (answers, new calls, calls that nobody needs, and answers that it waits for by their names)

type Row is Data:
  Row{w: L.Who, as: L.Us(), ss: L.Us(), cs: L.Us(), fs: L.Us()}

type Due is Data:
  Due{dies: Maybe<&2, L.Who>, row: Maybe<&2, Row>}

type X is Data:
  X{stops: L.Us(), tidies: L.Us(), freed: L.Us(), outs: L.Us(), parts: L.Us(), bares: L.Us(), over: Maybe<&2, L.Who>, due: Due}

def X.none() -> X:
  X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, Due{None{}, None{}}}

def is_who(m: Maybe<&2, L.Who>, +w: L.Who) -> Bool:
  there(L.Who, m, v => L.Who.is_same(v, w))

def x.stops(x: X, +c: U32) -> Bool:
  match x:
    case X{cs, _, _, _, _, _, _, _}:
      has(cs, c)

def x.tidies(x: X, +c: U32) -> Bool:
  match x:
    case X{_, cs, _, _, _, _, _, _}:
      has(cs, c)

def x.is_freed(x: X, +c: U32) -> Bool:
  match x:
    case X{_, _, cs, _, _, _, _, _}:
      has(cs, c)

def x.freed(l: L.Link, +x: X, c: U32) -> Bool:
  of(l, c, y => there(U32, L.Call.root(y), (+r) => x.is_freed(x, r)))

def x.outs(x: X, +c: U32) -> Bool:
  match x:
    case X{_, _, _, cs, _, _, _, _}:
      has(cs, c)

def x.parts(x: X, +c: U32) -> Bool:
  match x:
    case X{_, _, _, _, cs, _, _, _}:
      has(cs, c)

def x.bares(x: X, +c: U32) -> Bool:
  match x:
    case X{_, _, _, _, _, cs, _, _}:
      has(cs, c)

def x.over(x: X, +w: L.Who) -> Bool:
  match x:
    case X{_, _, _, _, _, _, m, _}:
      is_who(m, w)

def x.due(x: X) -> Due:
  match x:
    case X{_, _, _, _, _, _, _, u}:
      u

def Due.dies(u: Due) -> Maybe<&2, L.Who>:
  match u:
    case Due{m, _}:
      m

def Due.row(u: Due) -> Maybe<&2, Row>:
  match u:
    case Due{_, m}:
      m

def x.dies(x: X, +w: L.Who) -> Bool:
  is_who(Due.dies(x.due(x)), w)

def row_a(m: Maybe<&2, Row>, +w: L.Who, +c: U32) -> Bool:
  match m:
    case Some{Row{v, q, _, _, _}}:
      L.Who.is_same(v, w) && has(q, c)
    case None{}:
      False{}

def x.row_a(x: X, +w: L.Who, +c: U32) -> Bool:
  row_a(Due.row(x.due(x)), w, c)

def row_s(m: Maybe<&2, Row>, +w: L.Who, +c: U32) -> Bool:
  match m:
    case Some{Row{v, _, q, _, _}}:
      L.Who.is_same(v, w) && has(q, c)
    case None{}:
      False{}

def x.row_s(x: X, +w: L.Who, +c: U32) -> Bool:
  row_s(Due.row(x.due(x)), w, c)

def row_c(m: Maybe<&2, Row>, +w: L.Who, +c: U32) -> Bool:
  match m:
    case Some{Row{v, _, _, q, _}}:
      L.Who.is_same(v, w) && has(q, c)
    case None{}:
      False{}

def x.row_c(x: X, +w: L.Who, +c: U32) -> Bool:
  row_c(Due.row(x.due(x)), w, c)

def row_f(m: Maybe<&2, Row>, +w: L.Who, +c: U32) -> Bool:
  match m:
    case Some{Row{v, _, _, _, q}}:
      L.Who.is_same(v, w) && has(q, c)
    case None{}:
      False{}

def x.row_f(x: X, +w: L.Who, +c: U32) -> Bool:
  row_f(Due.row(x.due(x)), w, c)

# What holds for a side v and the numbers c, k and r
# --------------------------------------------------

type Spots is Data:
  Spots{v: L.Who, c: U32, k: U32, r: U32}
'''
VS=[('l','L.Link'),('d','Items()'),('g','Ranks()'),('x','X'),('v','L.Who'),('c','U32'),('k','U32'),('r','U32')]
def params(f):
    n={}
    for at_ in atoms(f):
        for q in list(ATOMS[at_[1]][0])+[z for z in at_[2:] if z not in WHO]: n[q]=n.get(q,0)+1
    return n
out=[head]
for name,doc,f in CL:
    n=params(f)
    ps=', '.join(f"{'+' if q in n else '-'}{q}: {t}" for q,t in VS)
    b=bend(f,dict(l='l',d='d',g='g',x='x')).replace('I.','')
    if b.startswith('(') and b.endswith(')') : b=b
    out.append(f"\n# {doc}\ndef is.{name}({ps}) -> Bool:\n  {b}\n")
call=lambda n:f"is.{n}(l, d, g, x, v, c, k, r)"
out.append('''
# each of them, so that a run can say which one fails
def fails.at(+l: L.Link, +d: Items(), +g: Ranks(), +x: X, y: Spots) -> L.Us():
  match y:
    case Spots{+v, +c, +k, +r}:
      '''+''.join(f"no({call(n)}, {i}, " for i,(n,_,_) in enumerate(CL))+'Nil{}'+')'*len(CL)+'\n')
out[-1]=out[-1].replace("\n# each of them","""
def no(b: Bool, n: U32, rest: L.Us()) -> L.Us():
  match b:
    case True{}:
      rest
    case False{}:
      Con{n, rest}

# each of them""",1)
ty='Unit'
for n,_,_ in reversed(CL): ty=f"K.P2({{{call(n)} == True{{}} : Bool}}, {ty})"
out.append(f'''
def Local(-l: L.Link, -d: Items(), -g: Ranks(), -x: X, y: Spots) -> Data:
  match y:
    case Spots{{+v, +c, +k, +r}}:
      {ty}
''')
open(B+'inv.bend','w').write(''.join(out)+(open('tail.bend').read() if __import__('os').path.exists('tail.bend') else ''))
