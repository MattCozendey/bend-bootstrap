exec(open('handover/scripts/gen/keep.py').read())
s=open(P+'homes.bend').read()
cutA=s.index('def role(-v'); 
s0=s[cutA:]
def rm(s,name):
    m=re.search(r'^def '+re.escape(name)+r'\(',s,re.M); assert m,name
    a=m.start(); n=re.search(r'^(?:def |type |#)',s[m.end():],re.M); b=m.end()+n.start()
    return s[:a]+s[b:]
for n in ['homes','none','solo.of','solo','At0','put.know','put.goal','not.pick','put.each','add','del.know','del.goal','del.each','cut','there','call','like','answer.far','parts.far','away.far','three','new.of','Fine','runs.far','closed.of','closed.far','stop.fine','at.of','at.fine','next.homes','next.none','new.fine','role.far','put','move','next','tail','take','edit.if']: s0=rm(s0,n)
s0=s0.replace('type Q is Data:\n  Q{cs: Ma.Calls(), c: U32, y: L.Call}\n\n','')
head='''# What the outside has does not grow in a step, when no place is the outside
# =========================================================================
#
# Home(b, v, l): between b and l no call came to the outside, and its blocks are the same (the number is that of outs.bend). v: a role, the one that a row is for.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At
import ./marks.bend as Ma
import ./marks_end.bend as Me0
import ./marks_call.bend as Mc
import ./falls.bend as F0
import ./outs.bend as Tu
import ./outs_less.bend as Le0

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def NoOut(ws: List<&2, L.Who>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{+w, rest}:
      K.P2(So(Bool.not(L.Who.is_same(w, L.Who.out{}))), NoOut(rest))

type Out is Data:
  Out{has: L.Dict(U32), places: List<&2, L.Who>}

def side(s: L.Side, ws: List<&2, L.Who>) -> Out:
  match s:
    case L.Side{view, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Out{L.View.has(view), ws}

def places(l: L.Link) -> List<&2, L.Who>:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, ws, _, _, _, _}:
      ws

def out(+l: L.Link) -> Out:
  side(L.Link.side(l, L.Who.out{}), places(l))

# calls: the calls of some link before, has: the blocks that the outside had there
type Base is Data:
  Base{calls: Tu.Calls(), has: L.Dict(U32)}

def Base.calls(b: Base) -> Tu.Calls():
  match b:
    case Base{x, _}:
      x

def Base.has(b: Base) -> L.Dict(U32):
  match b:
    case Base{_, x}:
      x

def was(l: L.Link) -> Base:
  match l:
    case L.Link{_, _, _, _, _, calls, _, _, L.Side{view, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      Base{calls, L.View.has(view)}

def Same.out(b: Base, o: Out) -> Data:
  match b o:
    case Base{_, k} Out{h, ws}:
      K.P2({h == k : L.Dict(U32)}, NoOut(ws))

def Home(+b: Base, +v: L.Who, +l: L.Link) -> Data:
  K.P2(So(Bool.not(L.Who.is_same(v, L.Who.out{}))), K.P2(Tu.Under(L.Link.calls(l), Base.calls(b)), Same.out(b, out(l))))

'''
P2='''def under(-b: Base, -v: L.Who, -l: L.Link, h: Home(b, v, l)) -> Tu.Under(L.Link.calls(l), Base.calls(b)):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def none(-b: Base, -v: L.Who, -l: L.Link, h: Home(b, v, l)) -> Same.out(b, out(l)):
  match h:
    case Tuple{_, Tuple{_, a}}:
      a

def start.of(l: L.Link, h: NoOut(places(l))) -> Same.out(was(l), out(l)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      Tuple{{==}, h}

def start.calls(l: L.Link) -> {L.Link.calls(l) == Base.calls(was(l)) : Tu.Calls()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _}:
      {==}

# LAW: it holds at first
def start(+v: L.Who, +l: L.Link, g: So(Bool.not(L.Who.is_same(v, L.Who.out{}))), h: NoOut(places(l))) -> Home(was(l), v, l):
  Tuple{g, Tuple{(%start.calls(l) : Tu.Under(L.Link.calls(l), _); Tu.under.self(L.Link.calls(l))), start.of(l, h)}}

def has.of(b: Base, l: L.Link, h: Same.out(b, out(l))) -> {L.View.has(L.Side.view(L.Link.side(l, L.Who.out{}))) == Base.has(b) : L.Dict(U32)}:
  match b l h:
    case Base{_, _} L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} Tuple{e, _}:
      e

# LAW: what it says: not more calls, and the same blocks
def says.calls(+b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> Tu.Le(Tu.of(l), Tu.total(Base.calls(b))):
  Tu.total.le(L.Link.calls(l), Base.calls(b), under(b, v, l, h))

def says.has(+b: Base, +v: L.Who, +l: L.Link, h: Home(b, v, l)) -> {L.View.has(L.Side.view(L.Link.side(l, L.Who.out{}))) == Base.has(b) : L.Dict(U32)}:
  has.of(b, l, none(b, v, l, h))

def move(+b: Base, +v: L.Who, +l: L.Link, +m: L.Link, +h: Home(b, v, l), e: {L.Link.calls(m) == L.Link.calls(l) : Tu.Calls()}, f: {out(m) == out(l) : Out}) -> Home(b, v, m):
  Tuple{role(b, v, l, h), Tuple{(%Equal.sym(Tu.Calls(), L.Link.calls(m), L.Link.calls(l), e) : Tu.Under(_, Base.calls(b)); under(b, v, l, h)), (%Equal.sym(Out, out(m), out(l), f) : Same.out(b, _); none(b, v, l, h))}}

'''
CALL='''def old(+b: Base, +c: U32) -> Tu.Opt():
  Tu.get(Base.calls(b), c)

# y is not more than what was there
def Ok(-m: Tu.Opt(), -y: L.Call) -> Data:
  Tu.Less(Some{y}, m)

def put(+b: Base, +v: L.Who, +l: L.Link, +c: U32, +y: L.Call, +h: Home(b, v, l), g: Ok(old(b, c), y)) -> Home(b, v, L.Link.put(l, c, y)):
  +m = {L.Link.put(l, c, y) : L.Link}
  Tuple{role(b, v, l, h), Tuple{(%Le0.put.calls(l, c, y) : Tu.Under(_, Base.calls(b)); Tu.add(L.Link.calls(l), Base.calls(b), c, y, under(b, v, l, h), g)), (%Equal.sym(Out, out(m), out(l), put.out(l, c, y)) : Same.out(b, _); none(b, v, l, h))}}

# One call
# --------

def there(m: Tu.Opt(), -n: Tu.Opt(), h: Tu.Less(m, n)) -> Ok(n, Maybe.default(&2, L.Call, m, L.Call.none())):
  match m:
    case Some{_}:
      h
    case None{}:
      h

def call(+b: Base, +v: L.Who, +l: L.Link, +c: U32, h: Home(b, v, l)) -> Ok(old(b, c), L.Link.call(l, c)):
  there(Tu.get(L.Link.calls(l), c), old(b, c), Tu.at(L.Link.calls(l), Base.calls(b), c, under(b, v, l, h)))

def less(+m: Tu.Opt(), +x: L.Call, +y: L.Call, g: Ok(Some{x}, y), h: Ok(m, x)) -> Ok(m, y):
  Tu.less.then(Some{y}, Some{x}, m, g, h)

# the outside does not have a call that is so
def Fine(-k: L.Runs) -> Data:
  {Tu.Runs.out(k) == 0n : Nat}

def runs.fine(+m: Tu.Opt(), +x: L.Call, +k: L.Runs, h: Ok(m, x), g: Fine(k)) -> Ok(m, L.Call.with_runs(x, k)):
  less(m, x, L.Call.with_runs(x, k), Le0.runs.less(x, k, (%Equal.sym(Nat, Tu.Runs.out(k), 0n, g) : Tu.Le(_, Tu.Runs.out(L.Call.runs(x))); K.le.of_zero(Tu.Runs.out(L.Call.runs(x))))), h)

def stop.fine(+m: Tu.Opt(), +x: L.Call, +w: L.Who, e: {L.Call.runs(x) == L.Runs.at{w} : L.Runs}, h: Ok(m, x)) -> Ok(m, L.Call.with_runs(x, L.Runs.stop{w})):
  less(m, x, L.Call.with_runs(x, L.Runs.stop{w}), Le0.runs.less(x, L.Runs.stop{w}, (%Equal.sym(L.Runs, L.Call.runs(x), L.Runs.at{w}, e) : Tu.Le(Tu.Runs.out(L.Runs.stop{w}), Tu.Runs.out(_)); Le0.stop.at(w))), h)

def edit.if(c0: Bool, +b: Base, +v: L.Who, +l: L.Link, +c: U32, +y: L.Call, +h: Home(b, v, l), g: Ok(old(b, c), y)) -> Home(b, v, L.Link.edit.if(c0, l, c, y)):
  match c0:
    case True{}:
      put(b, v, l, c, y, h, g)
    case False{}:
      h

def new.fine(w: L.Who, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> Fine(L.Runs.new{w}):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      K.ff(Fine(L.Runs.new{L.Who.out{}}), g)

def take(+b: Base, +v: L.Who, +l: L.Link, +c: U32, +h: Home(b, v, l)) -> Home(b, v, Me0.taken(l, c)):
  +m = {Me0.taken(l, c) : L.Link}
  Tuple{role(b, v, l, h), Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(m), Tr.Tree.del(~L.Call, L.Link.calls(l), c), taken.calls(l, c)) : Tu.Under(_, Base.calls(b)); Tu.del(L.Link.calls(l), Base.calls(b), c, under(b, v, l, h))), (%Equal.sym(Out, out(m), out(l), taken.out(l, c)) : Same.out(b, _); none(b, v, l, h))}}

def none.less(+m: Tu.Opt(), +n: Nat, +k: Nat, e: {n == 0n : Nat}, f: {k == 0n : Nat}) -> K.P2(Tu.Le(n, Tu.opens(m)), Tu.Le(k, Tu.goes(m))):
  %Equal.sym(Nat, n, 0n, e) : K.P2(Tu.Le(_, Tu.opens(m)), Tu.Le(k, Tu.goes(m)))
  %Equal.sym(Nat, k, 0n, f) : K.P2(Tu.Le(0n, Tu.opens(m)), Tu.Le(_, Tu.goes(m)))
  Tuple{K.le.of_zero(Tu.opens(m)), K.le.of_zero(Tu.goes(m))}

def role.asks(w: L.Who, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> {I.one_if(True{} && L.Who.is_same(w, L.Who.out{})) == 0n : Nat}:
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      K.ff({1n == 0n : Nat}, g)

# a new call of a role
def role.far(+m: Tu.Opt(), +w: L.Who, -n: U32, -t: U32, -p: Maybe<&2, U32>, -r: Maybe<&2, U32>, g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> Ok(m, L.Call{n, w, t, p, r, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}):
  none.less(m, I.one_if(True{} && L.Who.is_same(w, L.Who.out{})), 0n, role.asks(w, g), {==})

def next.home(b: Base, +v: L.Who, l: L.Link, +ws: List<&2, L.Who>, g: NoOut(ws), h: Home(b, v, l)) -> Home(b, v, L.Link.next(l, ws)):
  match b l h:
    case Base{_, _} L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} Tuple{a, Tuple{u, Tuple{k, _}}}:
      Tuple{a, Tuple{u, Tuple{k, g}}}

# LAW: the next row of the outside. All its places are roles
def next(+b: Base, +v: L.Who, +l: L.Link, +ws: List<&2, L.Who>, +h: Home(b, v, l), g: NoOut(ws)) -> Home(b, v, L.Link.next(l, ws)):
  next.home(b, v, l, ws, g, h)

def tail(b: Base, -v: L.Who, m0: Bool, c0: Nat, s0: U32, n0: L.Supply, sh: L.Dict(L.Shape), +cs: L.Dict(L.Call), x1: L.Side, x2: L.Side, +x3: L.Side, +w: L.Who, +r: List<&2, L.Who>, q: Maybe<&2, L.Body>, qs: L.Us(), lo: L.Us(), go: L.Us(), h: Home(b, v, L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, Con{w, r}, q, qs, lo, go})) ->
  K.P2(So(Bool.not(L.Who.is_same(w, L.Who.out{}))), Home(b, v, L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, r, q, qs, lo, go})):
  match b x3 h:
    case Base{_, _} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} Tuple{a, Tuple{u, Tuple{k, Tuple{g, t}}}}:
      Tuple{g, Tuple{a, Tuple{u, Tuple{k, t}}}}

'''
# rows by hand: far facts in the chain
def r1(a,b_,n=1):
    global s0
    assert s0.count(a)==n,(a,s0.count(a)); s0=s0.replace(a,b_)
r1('like(x, L.Call.with_away(x, t), away.far(x, t), call(v, l, r, h))','less(old(b, r), x, L.Call.with_away(x, t), Le0.away.less(x, t), call(v, l, r, h))')
r1('like(x, L.Call.with_parts(x, t), parts.far(x, t), call(v, l, r, h))','less(old(b, r), x, L.Call.with_parts(x, t), Le0.parts.less(x, t), call(v, l, r, h))')
r1('runs.far(x, t, call(v, l, r, h), g)','runs.fine(old(b, r), x, t, call(v, l, r, h), g)')
r1('like(x, y, answer.far(x, a), ','less(old(b, c), x, y, Le0.answer.less(x, a), ')
s0=s0.replace(': So(Bool.not(So0.far(_)));',': Ok(old(b, c), _);').replace(': So(Bool.not(So0.far(x)))}',': Ok(old(b, c), x)}')
r1('runs.far(x, L.Runs.none{}, (','runs.fine(old(b, c), x, L.Runs.none{}, (')
r1('runs.far(x, L.Runs.stop{w}, g, at.fine(x, w, q, g))','stop.fine(old(b, c), x, w, q, g)')
r1('runs.far(x, L.Runs.none{}, call(v, l, c, h), {==})','runs.fine(old(b, c), x, L.Runs.none{}, call(v, l, c, h), {==})')
r1('closed.far(x, g)','less(old(b, c), x, L.Call.closed(x), Le0.closed.less(x), g)')
r1('role.far(v, n, t, p, r, role(v, l, h))','role.far(old(b, Mc.number(k)), v, n, t, p, r, role(v, l, h))')
s0=freeb(s0)
i=s0.index('def put.out('); j=s0.index('# One call\n'); 
s0=s0[:j]+s0[s0.index('# Sides\n# -----'):] if False else s0
loc=defs(s0)
for n,k in dict(move=0,put=0,call=0,take=0,next=0).items(): loc[n]=k
loc['edit.if']=1; loc['Home']=0; loc['tail']=0
s0=conv(s0,loc,{})
# insert after put.out
m=re.search(r'^def put\.out\(.*?\n\n',s0,re.M|re.S); 
s0=s0[:m.end()]+'@@'+s0[m.end():]
s0=s0.replace('# One call\n# --------\n\n','')
tk=[re.search(r'^def taken\.'+n+r'\(.*?\n\n',s0,re.M|re.S).group(0) for n in('out','calls')]
for x in tk: s0=s0.replace(x,'')
s0=s0.replace('@@',''.join(tk)+CALL)
k=s0.index('def right('); s0=s0[:k]+P2+s0[k:]
s0=s0.replace('-b: Base, -v: L.Who, +w: L.Who, g','-b: Base, -v: L.Who, +w: L.Who, g')
open(P+'outs_keep.bend','w').write(head+s0)
