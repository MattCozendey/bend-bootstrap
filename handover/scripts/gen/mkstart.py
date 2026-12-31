# mkstart.py: writes row_start.bend: the row of a side begins
from talkhead import *
U14=lambda n: 'L.Side{'+', '.join('_' for _ in range(14))+'}'
SF=['view','keys','open','work','count','wait','awaits','near','drops','user','first','news','runs','is_dead']
LF=['main','cap','slots','names','shapes','calls','one','two','out','places','ask','asked','loose','gone']
def sd(p,**k): return 'L.Side{'+', '.join(k.get(f,'+'+f+p) for f in SF)+'}'
SE=['a','k1','k2','k3','lo','f','ak','as','gn','v1','v2','v3','nm']
SEP='Re.Seen{'+', '.join('+'+x for x in SE)+'}'
SE1='Re.Seen{'+', '.join(SE)+'}'
SE2='Re.Seen{'+', '.join({'f':'Nil{}','gn':'List.append(&2, U32, f, gn)'}.get(x,x) for x in SE)+'}'
MB='Maybe<&2, Ro.Say<L.Body>>'
US='L.Us()'
X0='I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}'
def X1(l,ov='None{}'): return f'I.X{{Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, {ov}, I.Due{{None{{}}, Some{{row0({l}, w)}}}}}}'
def spots(l,x): return f'W.Spots(y => I.Local({l}, d, g, {x}, y))'
L3='l, m, w'
SIDE='L.Link.side(l, w)'
Q=lambda n:f'I.{n}(L.Side.news({SIDE}))'
t=f'''# The row of a side begins
# ========================
#
# Written by mkstart.py. All that waits in the queues goes into the row, and a word of the user goes out at once. Its body is gone with that.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./supply.bend as Su
import ./atoms.bend as At
import ./look.bend as Lo
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./release_rest.bend as Rr
import ./release_run.bend as Rn
import ./stops.bend as St
import ./alike.bend as Al
import ./unheard.bend as Un
import ./to_over.bend as To
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./rows.bend as R

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

# the queue, the first one first
def order(q: L.Queue) -> {US}:
  match q:
    case L.Queue{{todo, late}}:
      List.append(&2, U32, todo, List.reverse(&2, U32, late))

def has.go(xs: {US}, +acc: {US}, +j: U32) -> {{I.has(List.reverse.go(&2, U32, xs, acc), j) == (I.has(xs, j) || I.has(acc, j)) : Bool}}:
  match xs:
    case Nil{{}}:
      {{==}}
    case Con{{+x, +r}}:
      %Equal.sym(Bool, I.has(List.reverse.go(&2, U32, r, Con{{x, acc}}), j), I.has(r, j) || (U32.is_eq(x, j) || I.has(acc, j)), has.go(r, Con{{x, acc}}, j)) : {{_ == (U32.is_eq(x, j) || I.has(r, j)) || I.has(acc, j) : Bool}}
      Tt.same.eq(I.has(r, j) || (U32.is_eq(x, j) || I.has(acc, j)), (U32.is_eq(x, j) || I.has(r, j)) || I.has(acc, j), SWAP)

def order.has(q: L.Queue, +j: U32) -> {{I.has(order(q), j) == I.in_queue(q, j) : Bool}}:
  match q:
    case L.Queue{{+todo, +late}}:
      %Equal.sym(Bool, I.has(List.append(&2, U32, todo, List.reverse(&2, U32, late)), j), I.has(todo, j) || I.has(List.reverse(&2, U32, late), j), At.in.append(todo, List.reverse(&2, U32, late), j)) : {{_ == I.has(todo, j) || I.has(late, j) : Bool}}
      %Equal.sym(Bool, I.has(List.reverse(&2, U32, late), j), I.has(late, j) || False{{}}, has.go(late, Nil{{}}, j)) : {{I.has(todo, j) || _ == I.has(todo, j) || I.has(late, j) : Bool}}
      %Equal.sym(Bool, I.has(late, j) || False{{}}, I.has(late, j), or.no(I.has(late, j))) : {{I.has(todo, j) || _ == I.has(todo, j) || I.has(late, j) : Bool}}
      {{==}}

# all that waits for w
def row0(+l: L.Link, +w: L.Who) -> I.Row:
  I.Row{{w, order({Q('answers')}), order({Q('submits')}), order({Q('cancels')}), L.Side.first({SIDE})}}

def Said(-l: L.Link, +w: L.Who) -> Data:
  W.Unless(L.Who.is_same(w, L.Who.one{{}}), {{L.Side.user({SIDE}) == None{{}} : {MB}}})

# the link when the row begins
def started(+l: L.Link, +w: L.Who) -> L.Link:
  L.Link.gone_too(Un.unheard.s1(l, w), I.user.body(L.Side.user({SIDE})))

# The queues
# ----------

type Two is Data:
  Two{{l: L.Link, w: L.Who}}

'''
t=t.replace('SWAP','swap(I.has(r, j), U32.is_eq(x, j), I.has(acc, j))').replace('def has.go(','''def or.no(b: Bool) -> {b || False{} == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def swap(a: Bool, b: Bool, -c: Bool) -> {a || (b || c) == (b || a) || c : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def so.same(b: Bool) -> {Tt.so(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def same.same(b: Bool) -> {Tt.same(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def has.go(''',1)
t=t.replace("Tt.same.eq(I.has(r, j) || (U32.is_eq(x, j) || I.has(acc, j)), (U32.is_eq(x, j) || I.has(r, j)) || I.has(acc, j), swap(I.has(r, j), U32.is_eq(x, j), I.has(acc, j)))","swap(I.has(r, j), U32.is_eq(x, j), I.has(acc, j))")
t+='''def none.know(q: Two) -> Data:
  Unit

'''
for n in ('answers','submits','cancels'):
    t+=f'''def {n}.goal(q: Two, j: U32) -> Data:
  match q:
    case Two{{+l, +w}}:
      {{Tt.so(I.s.{n}(l, w, j), I.has(order({Q(n)}), j)) == True{{}} : Bool}}

def {n}.each(+q: Two, +h: none.know(q), +j: U32) -> {n}.goal(q, j):
  match q:
    case Two{{+l, +w}}:
      %Equal.sym(Bool, I.has(order({Q(n)}), j), I.in_queue({Q(n)}, j), order.has({Q(n)}, j)) : {{Tt.so(I.s.{n}(l, w, j), _) == True{{}} : Bool}}
      so.same(I.s.{n}(l, w, j))

'''
t+=f'''def first.goal(q: Two, j: U32) -> Data:
  match q:
    case Two{{+l, +w}}:
      {{Tt.same(I.s.first(l, w, j), I.has(L.Side.first({SIDE}), j)) == True{{}} : Bool}}

def first.each(+q: Two, +h: none.know(q), +j: U32) -> first.goal(q, j):
  match q:
    case Two{{+l, +w}}:
      same.same(I.s.first(l, w, j))

def spots(+l: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +old: {spots('l',X0)}) -> {spots('Un.unheard.s1(l, w)',X1('l'))}:
  Un.unheard(l, d, g, w, order({Q('answers')}), order({Q('submits')}), order({Q('cancels')}), L.Side.first({SIDE}), Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, None{{}}, old,
    Ev.in(~Two, ~none.know, ~answers.goal, ~answers.each, Two{{l, w}}, Unit{{}}), Ev.in(~Two, ~none.know, ~submits.goal, ~submits.each, Two{{l, w}}, Unit{{}}), Ev.in(~Two, ~none.know, ~cancels.goal, ~cancels.each, Two{{l, w}}, Unit{{}}), Ev.in(~Two, ~none.know, ~first.goal, ~first.each, Two{{l, w}}, Unit{{}}))

# The word goes
# -------------

def gone.hush(l: L.Link, -ns: {US}) -> {{Rn.hush(L.Link.gone_too(l, ns)) == Rn.hush(l) : Rn.Hush}}:
  match l:
    case L.Link{{{', '.join(['_']*14)}}}:
      {{==}}

def gone.shapes(l: L.Link, -ns: {US}) -> {{L.Link.shapes(L.Link.gone_too(l, ns)) == L.Link.shapes(l) : L.Dict(L.Shape)}}:
  match l:
    case L.Link{{{', '.join(['_']*14)}}}:
      {{==}}

def spots.gone(+l: L.Link, +ns: {US}, +d: I.Items(), +g: I.Ranks(), +row: I.Row, +ov: Maybe<&2, L.Who>, +old: {spots('l','I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, I.Due{None{}, Some{row}}}')}) -> {spots('L.Link.gone_too(l, ns)','I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, I.Due{None{}, Some{row}}}')}:
  +m = {{L.Link.gone_too(l, ns) : L.Link}}
  +e = {{gone.shapes(l, ns) : {{L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}}}}
  Al.alike(l, d, g, m, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, ov, I.Due{{None{{}}, Some{{row}}}}, old, Rn.alike(l, m, gone.hush(l, ns), Rn.nodes.eq(l, m, e), Rn.kids.eq(l, m, e)))

# the counts of the bodies
type Node is Data:
  Node{{s: Re.Seen, t: L.Dict(L.Call), h: Re.Held}}

# the word is said
def said(s: Re.Seen) -> Re.Seen:
  match s:
    case {SEP}:
      {SE2}

def node.know(q: Node) -> Data:
  match q:
    case Node{{s, t, +h}}:
      Ev.Every(n => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, n), h, n))

def node.goal(q: Node, +n: U32) -> Data:
  match q:
    case Node{{s, t, +h}}:
      Re.Node.of(said(s), I.sum(~L.Call, ~I.call.uses, t, n), h, n)

def said.bodies(s: Re.Seen, +n: U32) -> {{Re.bodies(said(s), n) == Re.bodies(s, n) : Nat}}:
  match s:
    case {SEP}:
      %Equal.sym(Nat, I.times(List.append(&2, U32, f, gn), n), Nat.add(I.times(f, n), I.times(gn, n)), Rr.times.append(f, gn, n)) :
        {{Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), Nat.add(I.times(L.Body.name(ak), n), Nat.add(I.times(as, n), _))) ==
          Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), Nat.add(I.times(f, n), Nat.add(I.times(L.Body.name(ak), n), Nat.add(I.times(as, n), I.times(gn, n))))) : Nat}}
      Li.eq([I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), I.times(L.Body.name(ak), n), I.times(as, n), I.times(f, n), I.times(gn, n)], Nil{{}},
        Li.E.a{{Li.E.v{{0n}}, Li.E.a{{Li.E.v{{1n}}, Li.E.a{{Li.E.v{{2n}}, Li.E.a{{Li.E.v{{3n}}, Li.E.v{{4n}}}}}}}}}}, Li.E.a{{Li.E.v{{0n}}, Li.E.a{{Li.E.v{{3n}}, Li.E.a{{Li.E.v{{1n}}, Li.E.a{{Li.E.v{{2n}}, Li.E.v{{4n}}}}}}}}}}, Unit{{}}, {{==}}, {{==}})

def said.shape(s: Re.Seen, -n: U32) -> {{Re.shape(said(s), n) == Re.shape(s, n) : Maybe<&2, L.Shape>}}:
  match s:
    case Re.Seen{{{', '.join(['_']*13)}}}:
      {{==}}

def said.others(s: Re.Seen, -x: Nat, -n: U32) -> {{Re.others(said(s), x, n) == Re.others(s, x, n) : Nat}}:
  match s:
    case Re.Seen{{{', '.join(['_']*13)}}}:
      {{==}}

def node.said(+s: Re.Seen, +x: Nat, +h: Re.Held, +n: U32, o: Re.Node.of(s, x, h, n)) -> Re.Node.of(said(s), x, h, n):
  match o:
    case Tuple{{p, e}}:
      Tuple{{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(said(s), n), Re.shape(s, n), said.shape(s, n)) : W.Node.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), n), Re.others(said(s), Re.owed(h, x, n), n));
          %Equal.sym(Nat, Re.others(said(s), Re.owed(h, x, n), n), Re.others(s, Re.owed(h, x, n), n), said.others(s, Re.owed(h, x, n), n)) : W.Node.is(Re.shape(s, n), Tr.Tree.get(~Nat, Re.Held.h(h), n), _); p),
        Equal.trans(Nat, Re.bodies(said(s), n), Re.bodies(s, n), I.one_if(L.Dict.has(~Nat, Re.Held.h(h), n)), said.bodies(s, n), e)}}

def node.each(+q: Node, +o: node.know(q), +n: U32) -> node.goal(q, n):
  match q:
    case Node{{+s, +t, +h}}:
      node.said(s, I.sum(~L.Call, ~I.call.uses, t, n), h, n, Ev.out(j => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, j), o, n))

def said.spare(s: Re.Seen) -> {{Re.spare(said(s)) == Re.spare(s) : L.Supply}}:
  match s:
    case Re.Seen{{{', '.join(['_']*13)}}}:
      {{==}}

def said.views(s: Re.Seen, h: Re.Views(s)) -> Re.Views(said(s)):
  match s:
    case Re.Seen{{{', '.join(['_']*13)}}}:
      h

def table.said(+s: Re.Seen, +t: L.Dict(L.Call), +h: Re.Held, -p: Nat, -o: Nat, x: Re.Table(s, t, h, p, o)) -> Re.Table(said(s), t, h, p, o):
  match x:
    case Tuple{{a, Tuple{{+b, Tuple{{c, Tuple{{e, v}}}}}}}}:
      Tuple{{a, Tuple{{Ev.in(~Node, ~node.know, ~node.goal, ~node.each, Node{{s, t, h}}, b), Tuple{{(%Equal.sym(L.Supply, Re.spare(said(s)), Re.spare(s), said.spare(s)) : Re.Count(_, t, p, o); c),
        Tuple{{(%Equal.sym(L.Supply, Re.spare(said(s)), Re.spare(s), said.spare(s)) : Su.Free(~L.Call, _, t); e), said.views(s, v)}}}}}}}}

def fit.unheard(s: L.Side, h: W.Fits.side(s)) -> W.Fits.side(L.Side.unheard(s)):
  match s:
    case {U14(0)}:
      h

def fitted.gone(l: L.Link, -ns: {US}, h: Rs.Fitted(l)) -> Rs.Fitted(L.Link.gone_too(l, ns)):
  match l h:
    case L.Link{{{', '.join(['_']*14)}}} W.Three{{x, y, z}}:
      W.Three{{x, y, z}}

'''
def lk(w,**k):
    d={f:('+'+f if f not in('one','two','out') else '+'+f) for f in LF}; d[w]=sd('',user=k.get('user','+user')).replace('+is_dead','+is_dead')
    # the names of the side clash with those of the link
    return 'L.Link{'+', '.join({'names':'+names','main':'+main'}.get(f,d[f]) if f!=w else d[f] for f in LF)+'}'
t+='# the link that is seen\n'
t+=f'''def seen.one(l: L.Link) -> {{Re.seen(started(l, L.Who.one{{}})) == said(Re.seen(l)) : Re.Seen}}:
  match l:
    case {lk('one')}:
      {{==}}

'''
for w in ('two','out'):
    t+=f'''def seen.{w}(l: L.Link, h: Said(l, L.Who.{w}{{}})) -> {{Re.seen(started(l, L.Who.{w}{{}})) == Re.seen(l) : Re.Seen}}:
  match l:
    case {lk(w)}:
      %Equal.sym({MB}, user, None{{}}, h) : {{Re.seen(L.Link.gone_too(Un.unheard.s1({lk(w).replace('+','')}, L.Who.{w}{{}}), I.user.body(_))) == Re.seen({lk(w).replace('+','')}) : Re.Seen}}
      {{==}}

'''
t+=f'''def calls.is(+l: L.Link, +w: L.Who) -> {{L.Link.calls(started(l, w)) == L.Link.calls(l) : L.Dict(L.Call)}}:
  Equal.trans(L.Dict(L.Call), L.Link.calls(started(l, w)), L.Link.calls(Un.unheard.s1(l, w)), L.Link.calls(l), Rn.calls.eq(Un.unheard.s1(l, w), started(l, w), gone.hush(Un.unheard.s1(l, w), I.user.body(L.Side.user({SIDE})))), At.set.calls(l, w, L.Side.unheard({SIDE})))

def table.is(w: L.Who, +l: L.Link, +h: Re.Held, -p: Nat, -o: Nat, hu: Said(l, w), x: Re.Table(Re.seen(l), L.Link.calls(l), h, p, o)) -> Re.Table(Re.seen(started(l, w)), L.Link.calls(l), h, p, o):
  match w:
    case L.Who.one{{}}:
      %Equal.sym(Re.Seen, Re.seen(started(l, L.Who.one{{}})), said(Re.seen(l)), seen.one(l)) : Re.Table(_, L.Link.calls(l), h, p, o)
      table.said(Re.seen(l), L.Link.calls(l), h, p, o, x)
    case L.Who.two{{}}:
      %Equal.sym(Re.Seen, Re.seen(started(l, L.Who.two{{}})), Re.seen(l), seen.two(l, hu)) : Re.Table(_, L.Link.calls(l), h, p, o)
      x
    case L.Who.out{{}}:
      %Equal.sym(Re.Seen, Re.seen(started(l, L.Who.out{{}})), Re.seen(l), seen.out(l, hu)) : Re.Table(_, L.Link.calls(l), h, p, o)
      x

def rest(+l: L.Link, +w: L.Who, +h: Re.Held, -p: Nat, -o: Nat, hu: Said(l, w), x: Rs.Rest(l, h, p, o)) -> Rs.Rest(started(l, w), h, p, o):
  match x:
    case Tuple{{t, +f}}:
      Tuple{{(%Equal.sym(L.Dict(L.Call), L.Link.calls(started(l, w)), L.Link.calls(l), calls.is(l, w)) : Re.Table(Re.seen(started(l, w)), _, h, p, o); table.is(w, l, h, p, o, hu, t)),
        fitted.gone(Un.unheard.s1(l, w), I.user.body(L.Side.user({SIDE})), Rs.fitted.set(l, w, L.Side.unheard({SIDE}), fit.unheard({SIDE}, Rs.fitted.at(l, w, f)), f))}}

# only main hears the user
def said.two(l: L.Link, w: L.Who, +m: {MB}, hm: {{L.Side.user(L.Link.side(l, w)) == m : {MB}}}, h: So(Tt.so(Maybe.is_some(&2, Ro.Say<L.Body>, m) || HERE)) ) -> Said(l, w):
  hm

'''
i=t.index('def said.two('); t=t[:i].rstrip().rsplit('\n',1)[0]+'\n'
C='Tc.CalmSide{view, keys, wait, awaits, Nil{}, user, runs, is_dead}'
t+='''def of.side(s: L.Side) -> Tc.CalmSide:
  R.less(Tc.calm.side(s))

def bare.less(s: L.Side) -> {of.side(Lo.bare(s)) == R.less(Tc.calm.side(s)) : Tc.CalmSide}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# what the others see of a link, read from all that is not hushed
def of.hush(h: Rn.Hush, w: L.Who) -> Tc.Calm:
  match h w:
'''
for w in ('one','two','out'):
    t+=f"    case Rn.Hush{{main, cap, slots, _, _, {', '.join('_' if x==w else x for x in ('one','two','out'))}, places, ask, asked}} L.Who.{w}{{}}:\n      Tc.Calm{{main, cap, slots, Tr.Tree.none{{}}, {', '.join('R.nothing()' if x==w else f'of.side({x})' for x in ('one','two','out'))}, places, ask, asked, Nil{{}}}}\n"
t+='''
def hush.aside(l: L.Link, w: L.Who) -> {of.hush(Rn.hush(l), w) == R.aside(Tc.calm(l), w) : Tc.Calm}:
  match l w:
'''
for w in ('one','two','out'):
    o=[x for x in ('one','two','out') if x!=w]
    g=lambda a,b: f"Tc.Calm{{main, cap, slots, Tr.Tree.none{{}}, {', '.join('R.nothing()' if x==w else (a if x==o[0] else b) for x in ('one','two','out'))}, places, ask, asked, Nil{{}}}}"
    c=lambda x:f"R.less(Tc.calm.side({x}))"
    b=lambda x:f"of.side(Lo.bare({x}))"
    t+=f"    case L.Link{{+main, +cap, +slots, _, _, _, +one, +two, +out, +places, +ask, +asked, _, _}} L.Who.{w}{{}}:\n"
    t+=f"      %bare.less({o[0]}) : {{{g(b(o[0]),b(o[1]))} == {g('_',c(o[1]))} : Tc.Calm}}\n      %bare.less({o[1]}) : {{{g(b(o[0]),b(o[1]))} == {g(b(o[0]),'_')} : Tc.Calm}}\n      {{==}}\n"
t+='\n'+open('start_tail.bend').read()
open(B0+'row_start.bend','w').write(t)
