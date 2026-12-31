# mkcuts.py: writes cuts.bend
from taut import *
B0='WORKTREE/src/Targets/Pair/proofs/link/'
U=lambda n:', '.join(['_']*n)
M='Maybe<&2, U32>'
G=lambda f,v,c:f'Tr.Tree.get(~U32, L.View.{f}({v}), {c})'
FI=lambda v:f'St.Fine(Ec.with(l, w, {v}), q, cs, p, o)'
PAR='+l: L.Link, +w: L.Who, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat'
ARG='l, w, q, cs, p, o'
QX='St.Mid.d(q), St.Mid.g(q), St.Mid.x(q, cs)'
t=f'''# The blocks of a row mean what the link says
# ==========================================
#
# Written by mkcuts.py. After Link.cut the side has the blocks: the view of the link and the table of the talk grow together.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lists.bend as Ll
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./opens.bend as Op
import ./supply.bend as Su
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./view.bend as Vw
import ./take.bend as Tk
import ./evict.bend as Ec
import ./blocks.bend as Bl
import ./cut.bend as Cu

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

# The view with one node more
# ---------------------------

def take.cells(v: L.View, b: Bool, +n: U32, +c: U32) -> {{{G('cells','L.View.take(v, b, n)','c')} == Tb.pick(U32, U32.is_eq(L.View.next(v, b, n), c), Some{{n}}, {G('cells','v','c')}) : {M}}}:
  match v b:
    case L.View{{_, +cells, _}} True{{}}:
      Tb.dict.add(~U32, cells, n, n, c)
    case L.View{{_, +cells, +names}} False{{}}:
      Tb.dict.add(~U32, cells, L.Supply.next(names), n, c)

def take.has(v: L.View, b: Bool, +n: U32, +c: U32) -> {{{G('has','L.View.take(v, b, n)','c')} == Tb.pick(U32, U32.is_eq(n, c), Some{{L.View.next(v, b, n)}}, {G('has','v','c')}) : {M}}}:
  match v b:
    case L.View{{+has, _, _}} True{{}}:
      Tb.dict.add(~U32, has, n, n, c)
    case L.View{{+has, _, +names}} False{{}}:
      Tb.dict.add(~U32, has, n, L.Supply.next(names), c)

def at.pick(b: Bool, +n: U32, m: {M}, +j: U32) -> {{I.is_at(Tb.pick(U32, b, Some{{n}}, m), j) == Tt.pick(b, U32.is_eq(n, j), I.is_at(m, j)) : Bool}}:
  match b:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}

type Take is Data:
  Take{{l: L.Link, w: L.Who, v: L.View, b: Bool, n: U32, c: U32}}
'''
for nm,f,key,val,qq,ty in (('cel','cells','L.View.next(v, b, n)','n','I.s.cell','Celled'),('hav','has','n','L.View.next(v, b, n)','I.s.has','Haved')):
    st=lambda c,j:f"{{I.is_at({G(f,'L.View.take(v, b, n)',c)}, {j}) == Tt.pick(U32.is_eq({key}, {c}), U32.is_eq({val}, {j}), {qq}(l, w, {c}, {j})) : Bool}}"
    t+=f'''
def {nm}.know(q: Take) -> Data:
  match q:
    case Take{{+l, +w, +v, _, _, _}}:
      {{L.Side.view(L.Link.side(l, w)) == v : L.View}}

def {nm}.goal(q: Take, +j: U32) -> Data:
  match q:
    case Take{{+l, +w, +v, +b, +n, +c}}:
      {st('c','j')}

def {nm}.one(+q: Take, +e: {nm}.know(q), +j: U32) -> {nm}.goal(q, j):
  match q:
    case Take{{+l, +w, +v, +b, +n, +c}}:
      %Equal.sym(L.View, L.Side.view(L.Link.side(l, w)), v, e) : {{I.is_at({G(f,'L.View.take(v, b, n)','c')}, j) == Tt.pick(U32.is_eq({key}, c), U32.is_eq({val}, j), I.is_at({G(f,'_','c')}, j)) : Bool}}
      %Equal.sym({M}, {G(f,'L.View.take(v, b, n)','c')}, Tb.pick(U32, U32.is_eq({key}, c), Some{{{val}}}, {G(f,'v','c')}), take.{f}(v, b, n, c)) : {{I.is_at(_, j) == Tt.pick(U32.is_eq({key}, c), U32.is_eq({val}, j), I.is_at({G(f,'v','c')}, j)) : Bool}}
      at.pick(U32.is_eq({key}, c), {val}, {G(f,'v','c')}, j)

def {nm}.all(q: Take, +c: U32) -> Data:
  match q:
    case Take{{+l, +w, +v, +b, +n, _}}:
      Ev.Every(j => {st('c','j')})

def {nm}.each(+q: Take, +e: {nm}.know(q), +c: U32) -> {nm}.all(q, c):
  match q:
    case Take{{+l, +w, +v, +b, +n, _}}:
      Ev.in(~Take, ~{nm}.know, ~{nm}.goal, ~{nm}.one, Take{{l, w, v, b, n, c}}, e)

def {nm}.of(+l: L.Link, +w: L.Who, +v: L.View, +b: Bool, +n: U32, +e: {{L.Side.view(L.Link.side(l, w)) == v : L.View}}) -> Vw.{ty}(l, w, L.View.take(v, b, n), n, L.View.next(v, b, n)):
  Ev.in(~Take, ~{nm}.know, ~{nm}.all, ~{nm}.each, Take{{l, w, v, b, n, 0}}, e)
'''
sn=lambda v,k:A(f'Cu.seen({v}, {k})')
eq=lambda j,k:A(f'U32.is_eq({j}, {k})')
t+=f'''
def some.pick(b: Bool, -n: U32, m: {M}) -> So(Tt.same(Maybe.is_some(&2, U32, Tb.pick(U32, b, Some{{n}}, m)), b || Maybe.is_some(&2, U32, m))):
  match b m:
    case True{{}} _:
      {{==}}
    case False{{}} Some{{_}}:
      {{==}}
    case False{{}} None{{}}:
      {{==}}

# what is seen now
def seen.is(+v: L.View, +b: Bool, +n: U32, +k: U32) -> So({bend(same(sn('L.View.take(v, b, n)','k'),o(eq('n','k'),sn('v','k'))))}):
  %Equal.sym({M}, {G('has','L.View.take(v, b, n)','k')}, Tb.pick(U32, U32.is_eq(n, k), Some{{L.View.next(v, b, n)}}, {G('has','v','k')}), take.has(v, b, n, k)) : So(Tt.same(Maybe.is_some(&2, U32, _), U32.is_eq(n, k) || Cu.seen(v, k)))
  some.pick(U32.is_eq(n, k), L.View.next(v, b, n), {G('has','v','k')})

def take.fit(v: L.View, b: Bool, +n: U32, h: Ks.Fit(U32, L.View.has(v))) -> Ks.Fit(U32, L.View.has(L.View.take(v, b, n))):
  match v b:
    case L.View{{+has, _, _}} True{{}}:
      Ks.fit.add(~U32, has, n, n, h)
    case L.View{{+has, _, +names}} False{{}}:
      Ks.fit.add(~U32, has, n, L.Supply.next(names), h)

def no.max(+a: U32, +s: U32, h: So(U32.is_lt(a, s))) -> Su.Fa(U32.is_eq(a, 4294967295)):
  Q.lt.ne(a, 4294967295, Q.lt.le.trans(a, s, 4294967295, h, Or.never.le(s)))

def take.free(v: L.View, b: Bool, +n: U32, +s: U32, h: Su.Free(~U32, W.names(v), L.View.cells(v)), e: {{b == False{{}} : Bool}}, g: So(U32.is_lt(L.View.next(v, b, n), s))) -> Su.Free(~U32, W.names(L.View.take(v, b, n)), L.View.cells(L.View.take(v, b, n))):
  match v b:
    case L.View{{_, _, _}} True{{}}:
      K.ft(Su.Free(~U32, W.names(L.View.take(v, True{{}}, n)), L.View.cells(L.View.take(v, True{{}}, n))), e)
    case L.View{{_, +cells, +names}} False{{}}:
      Su.take(~U32, names, cells, n, h, no.max(L.Supply.next(names), s, g))

# Nothing is in the way
# ---------------------

def at.some(m: {M}, j: U32) -> So(Tt.so(I.is_at(m, j), Maybe.is_some(&2, U32, m))):
  match m:
    case Some{{u}}:
      so.true(I.is_at(Some{{u}}, j))
    case None{{}}:
      {{==}}

def free.next(v: L.View, +c: U32, +n: U32, h: Su.Free(~U32, W.names(v), L.View.cells(v)), ec: {{L.View.next(v, False{{}}, n) == c : U32}}) -> Su.Fa(L.Dict.has(~U32, L.View.cells(v), c)):
  match v:
    case L.View{{_, +cells, +names}}:
      %ec : Su.Fa(L.Dict.has(~U32, cells, _))
      Su.next(~U32, names, cells, h)

type Room is Data:
  Room{{l: L.Link, w: L.Who, n: U32, k: U32, q: St.Mid, cs: L.Us()}}

def room.know(r: Room) -> Data:
  match r:
    case Room{{+l, +w, +n, +k, +q, +cs}}:
      K.P2(St.Spots(l, q, cs), K.P2(So(Bool.not(Cu.seen(L.Side.view(L.Link.side(l, w)), n))), {{(L.Who.is_same(w, L.Who.out{{}}) && U32.is_eq(k, n)) || Bool.not(L.Dict.has(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k)) == True{{}} : Bool}}))

def room.goal(r: Room, +j: U32) -> Data:
  match r:
    case Room{{+l, +w, +n, +k, _, _}}:
      Vw.None.at(l, w, n, k, j)

def cell.move(b: Bool, +l: L.Link, +w: L.Who, +n: U32, +j: U32, e: {{U32.is_eq(j, n) == b : Bool}}) -> So(Tt.so(b, Tt.so(I.s.has(l, w, j, n), I.s.has(l, w, n, n)))):
  match b:
    case True{{}}:
      %Q.eq.of(j, n, e) : So(Tt.so(I.s.has(l, w, j, _), I.s.has(l, w, _, _)))
      so.self(I.s.has(l, w, j, j))
    case False{{}}:
      {{==}}

def key.move(b: Bool, +l: L.Link, +w: L.Who, +n: U32, +k: U32, +j: U32, e: {{U32.is_eq(k, n) == b : Bool}}) -> So(Tt.so(b, Tt.so(I.s.cell(l, w, k, j), I.s.cell(l, w, n, j)))):
  match b:
    case True{{}}:
      %Q.eq.of(k, n, e) : So(Tt.so(I.s.cell(l, w, k, j), I.s.cell(l, w, _, j)))
      so.self(I.s.cell(l, w, k, j))
    case False{{}}:
      {{==}}

def room.each(+r: Room, +hs: room.know(r), +j: U32) -> room.goal(r, j):
  match r hs:
    case Room{{+l, +w, +n, +k, +q, +cs}} Tuple{{+old, Tuple{{+hs, +hk}}}}:
'''
wo=A('L.Who.is_same(w, L.Who.out{})')
hv=lambda a_,b_:A(f'I.s.has(l, w, {a_}, {b_})'); ce=lambda a_,b_:A(f'I.s.cell(l, w, {a_}, {b_})')
se=A('Cu.seen(L.Side.view(L.Link.side(l, w)), n)'); dh=A('L.Dict.has(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k)')
hh='Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Link.side(l, w))), n)'
t+='      '+tb(an(no(hv('n','j')),no(ce('k','j'))),[(no(se),'hs'),(o(an(wo,eq('k','n')),no(dh)),'hk'),(so(hv('n','j'),se),f'at.some({hh}, j)'),(so(hv('n','n'),se),f'at.some({hh}, n)'),
  (so(ce('k','j'),dh),'at.some(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), j)'),
  (so(eq('k','n'),so(ce('k','j'),ce('n','j'))),'key.move(U32.is_eq(k, n), l, w, n, k, j, {==})'),
  (so(ce('n','j'),an(A('I.l.node(l, j)'),hv('j','n'),so(wo,eq('j','n')))),f'Ge.cell_node(l, {QX}, old, w, n, j, 0)'),
  (so(eq('j','n'),so(hv('j','n'),hv('n','n'))),'cell.move(U32.is_eq(j, n), l, w, n, j, {==})')])+'\n'
t+=f'''
# One block
# ---------

def dead.with(l: L.Link, w: L.Who, -v: L.View) -> {{I.s.dead(Ec.with(l, w, v), w) == I.s.dead(l, w) : Bool}}:
  match l w:
'''
W3=(('one',6),('two',7),('out',8))
def lk(i,s='L.Side{%s}'%U(14)):
    a=['_']*14; a[i]=s; return 'L.Link{%s}'%', '.join(a)
case3=''.join(f"    case {lk(i)} L.Who.{w}{{}}:\n      {{==}}\n" for w,i in W3)
t+=case3+f'''
def with.with(l: L.Link, w: L.Who, -v: L.View, -u: L.View) -> {{Ec.with(Ec.with(l, w, v), w, u) == Ec.with(l, w, u) : L.Link}}:
  match l w:
{case3}
def out.next(v: L.View, +n: U32) -> {{L.View.next(v, True{{}}, n) == n : U32}}:
  match v:
    case L.View{{_, _, _}}:
      {{==}}

def key.free(b: Bool, +v: L.View, +n: U32, h: {{b == False{{}} : Bool}} -> Su.Free(~U32, W.names(v), L.View.cells(v))) -> {{(b && U32.is_eq(L.View.next(v, b, n), n)) || Bool.not(L.Dict.has(~U32, L.View.cells(v), L.View.next(v, b, n))) == True{{}} : Bool}}:
  match b:
    case True{{}}:
      Fr.or.left(U32.is_eq(L.View.next(v, True{{}}, n), n), Bool.not(L.Dict.has(~U32, L.View.cells(v), L.View.next(v, True{{}}, n))), (%Equal.sym(U32, L.View.next(v, True{{}}, n), n, out.next(v, n)) : So(U32.is_eq(_, n)); At.eq.refl(n)))
    case False{{}}:
      not.fa(L.Dict.has(~U32, L.View.cells(v), L.View.next(v, False{{}}, n)), free.next(v, L.View.next(v, False{{}}, n), n, h({{==}}), {{==}}))

def out.key(b: Bool, +v: L.View, +n: U32) -> So(Tt.so(b, U32.is_eq(L.View.next(v, b, n), n))):
  match b:
    case True{{}}:
      %Equal.sym(U32, L.View.next(v, True{{}}, n), n, out.next(v, n)) : So(U32.is_eq(_, n))
      At.eq.refl(n)
    case False{{}}:
      {{==}}

def slot.of(b: Bool, -c: Bool, e: {{b == False{{}} : Bool}}, h: So(b || c)) -> So(c):
  match b:
    case True{{}}:
      K.ft(So(c), e)
    case False{{}}:
      h

# the side w takes the node n. s: how many slots it has
def taken(+l: L.Link, +w: L.Who, +n: U32, +s: U32, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +hn: So(I.l.node(l, n)), +hs: So(Bool.not(Cu.seen(L.Side.view(L.Link.side(l, w)), n))), +hd: So(Bool.not(I.s.dead(l, w))),
  +hl: So(L.Who.is_same(w, L.Who.out{{}}) || U32.is_lt(L.View.next(L.Side.view(L.Link.side(l, w)), L.Who.is_same(w, L.Who.out{{}}), n), s)), f: St.Fine(l, q, cs, p, o)) ->
  St.Fine(Ec.with(l, w, L.View.take(L.Side.view(L.Link.side(l, w)), L.Who.is_same(w, L.Who.out{{}}), n)), q, cs, p, o):
  match f:
    case Tuple{{+old, +r}}:
      +v = {{L.Side.view(L.Link.side(l, w)) : L.View}}
      +b = {{L.Who.is_same(w, L.Who.out{{}}) : Bool}}
      +k = {{L.View.next(v, b, n) : U32}}
      Tuple{{Tk.take(l, St.Mid.d(q), St.Mid.g(q), w, L.View.take(v, b, n), n, k, cs, St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, cel.of(l, w, v, b, n, {{==}}), hav.of(l, w, v, b, n, {{==}}),
          Ev.in(~Room, ~room.know, ~room.goal, ~room.each, Room{{l, w, n, k, q, cs}}, Tuple{{old, Tuple{{hs, key.free(b, v, n, i => Ec.views.at(l, w, Ec.views.of(l, St.Mid.h(q), p, o, r), i))}}}}), hn, out.key(b, v, n), hd),
        Ec.rest.with(l, w, L.View.take(v, b, n), St.Mid.h(q), p, o, +i => take.free(v, b, n, s, Ec.views.at(l, w, Ec.views.of(l, St.Mid.h(q), p, o, r), i), i, slot.of(b, U32.is_lt(k, s), i, hl)), take.fit(v, b, n, Ec.fit.has(L.Link.side(l, w), Rs.fitted.at(l, w, Ec.fits.of(l, St.Mid.h(q), p, o, r)))), r)}}
'''
t=t.replace("type Take is Data","""def so.true(a: Bool) -> So(Tt.so(a, True{})):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def so.self(a: Bool) -> So(Tt.so(a, a)):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def not.fa(a: Bool, h: Su.Fa(a)) -> So(Bool.not(a)):
  match a:
    case True{}:
      K.ft(So(False{}), h)
    case False{}:
      {==}

type Take is Data""",1).replace("import ./evict.bend as Ec\n","import ./free.bend as Fr\nimport ./evict.bend as Ec\n").replace("import ../../../../Shared/proofs/lists.bend as Ll\n","")
open(B0+'cuts.bend','w').write(t)
