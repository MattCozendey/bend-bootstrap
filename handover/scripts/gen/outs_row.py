P='src/Targets/Pair/proofs/link/'
t=open(P+'goes_out.bend').read()
W='L.Who.out{}'
head='''# What a row for the outside does with its queues, in the number of outs.bend
# =========================================================================
#
# As goes_out.bend: what the outside has gets less, or all is as it was. x: the row, w is the outside.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./outs.bend as Tu
import ./outs_less.bend as Le0
import ./goes.bend as G

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def out() -> L.Who:
  L.Who.out{}

# t: the number before the row
def moved(+t: Nat, x: L.Line) -> Bool:
  match x:
    case L.Line{l, _, _, _}:
      Nat.is_lt(Tu.of(l), t)

def Moves(+t: Nat, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{z}:
      So(moved(t, z))
    case None{}:
      Unit

# another link of which the outside has not more
def with.moved(+t: Nat, x: L.Line, +m: L.Link, d: Le0.Down(L.Line.link(x), m), h: So(moved(t, x))) -> So(moved(t, L.Line.with_link(x, m))):
  match x d:
    case L.Line{+l, _, _, _} Tuple{_, u}:
      K.le.lt.lt(Tu.of(m), Tu.of(l), t, Tu.total.le(L.Link.calls(m), L.Link.calls(l), u), h)

# One entry
# ---------

# m: the row after an entry of the row x
def Cost(-x: L.Line, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{z}:
      G.Alt<Le0.Spent(L.Line.link(x), L.Line.link(z)), {z == x : L.Line}>
    case None{}:
      Unit

def with.link(x: L.Line, -m: L.Link) -> {m == L.Line.link(L.Line.with_link(x, m)) : L.Link}:
  match x:
    case L.Line{_, _, _, _}:
      {==}

def short(b: Bool, x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, h: Le0.Spent(L.Line.link(x), f(L.Line.link(x)))) -> Cost(x, L.Line.short.if(b, x, ends, f, p)):
  match b x:
    case True{} L.Line{_, _, _, _}:
      G.Alt.l{h}
    case False{} L.Line{_, _, _, _}:
      Unit{}

def viewed(+l: L.Link, +u: L.View) -> L.Link:
  L.Link.set(l, out(), L.Side.with_view(L.Link.side(l, out()), u))

def long(c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: @+u: L.View -> Le0.Spent(L.Line.link(x), f(viewed(L.Line.link(x), u))), i: Cost(x, none(x))) ->
  Cost(x, L.Line.long(c, b, x, ends, out(), n, f, p, none)):
  match c b x:
    case Some{L.Cut{+u, _, _}} _ L.Line{_, _, _, _}:
      G.Alt.l{h(u)}
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      Unit{}

def view(+l: L.Link, +u: L.View) -> Le0.Down(l, viewed(l, u)):
  Le0.set(l, out(), L.Side.with_view(L.Link.side(l, out()), u), Le0.view(L.Link.side(l, out()), u))

# first less, then not more
def after(+l: L.Link, +k: L.Link, +m: L.Link, a: Le0.Down(l, k), b: Le0.Spent(k, m)) -> Le0.Spent(l, m):
  match a b:
    case Tuple{e, u} Tuple{f, h}:
      Tuple{Equal.trans(Le0.Still, Le0.still(m), Le0.still(k), Le0.still(l), f, e), K.le.trans(1n+Tu.of(m), Tu.of(k), Tu.of(l), h, Tu.total.le(L.Link.calls(k), L.Link.calls(l), u))}

def view.call(+l: L.Link, +u: L.View, +c: U32) -> {L.Link.call(l, c) == L.Link.call(viewed(l, u), c) : L.Call}:
  %Le0.set.calls(l, out(), L.Side.with_view(L.Link.side(l, out()), u)) : {L.Link.call(l, c) == Maybe.default(&2, L.Call, Tu.get(_, c), L.Call.none()) : L.Call}
  {==}

def gone(+l: L.Link, +c: U32) -> L.Link:
  L.Link.no(L.Link.free(l, c), c)

def new.has(+x: L.Call, h: Le0.is.new(x)) -> Le0.Has(x):
  K.le.trans(1n, 2n, Tu.Runs.out(L.Call.runs(x)), {==}, Le0.new.less(x, h))

def gone.spent(+l: L.Link, +c: U32, h: Le0.is.new(L.Link.call(l, c))) -> Le0.Spent(l, gone(l, c)):
  +m = {L.Link.free(l, c) : L.Link}
  Le0.spent.then(l, m, gone(l, c), Le0.freeing(L.Call.runs(L.Link.call(l, c)), l, l, c, L.Link.call(l, c), {==}, Le0.self(l), new.has(L.Link.call(l, c), h), {==}), Le0.answer(m, c))

def sent(+l: L.Link, +u: L.View, +c: U32, +root: Maybe<&2, U32>, h: Le0.is.new(L.Link.call(l, c))) -> Le0.Spent(l, L.Link.away(L.Link.edit(viewed(l, u), c, z => L.Call.with_runs(z, L.Runs.at{out()})), out(), root, c)):
  +k = {viewed(l, u) : L.Link}
  +m = {L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{L.Who.out{}})) : L.Link}
  after(l, k, L.Link.away(m, out(), root, c), view(l, u), Le0.spent.then(k, m, L.Link.away(m, out(), root, c), Le0.sent(k, c, (%view.call(l, u, c) : Le0.is.new(_); h)), Le0.away(out(), root, m, c)))

def submit(b: Bool, +x: L.Line, +c: U32, +y: L.Call, +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}, +hb: {L.Runs.is_new(L.Call.runs(y), out()) == b : Bool}) -> Cost(x, L.Line.submit(b, x, out(), c, y)):
  match b:
    case False{}:
      G.Alt.r{{==}}
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      +h = {(%hy : Le0.is.new(_); hb) : Le0.is.new(L.Link.call(l, c))}
      long(L.Link.cut(l, out(), L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, L.Call.node(y), k => L.Link.away(L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{out()})), out(), L.Call.root(y), c), cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), l), c, cell, ss},
        z => Some{L.Line.with_link(z, gone(l, c))}, +u => sent(l, u, c, L.Call.root(y), h), G.Alt.l{(%with.link(x, gone(l, c)) : Le0.Spent(l, _); gone.spent(l, c, h))})

def stop.has(r: L.Runs, h: So(L.Runs.is_stop(r, out()))) -> Tu.Le(1n, Tu.Runs.out(r)):
  match r:
    case L.Runs.stop{L.Who.out{}}:
      {==}
    case L.Runs.stop{L.Who.one{}}:
      h
    case L.Runs.stop{L.Who.two{}}:
      h
    case L.Runs.none{}:
      h
    case L.Runs.at{+v}:
      K.ff(Tu.Le(1n, Tu.Runs.out(L.Runs.at{v})), h)
    case L.Runs.new{+v}:
      K.ff(Tu.Le(1n, Tu.Runs.out(L.Runs.new{v})), h)

def cancel(b: Bool, +x: L.Line, +c: U32, +y: L.Call, +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}, +hb: {L.Runs.is_stop(L.Call.runs(y), out()) == b : Bool}) -> Cost(x, L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      G.Alt.r{{==}}
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      short(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, False{}, k => L.Link.tidy(L.Link.over(k, c), c), L.Put.stop{c},
        Le0.spent.then(l, L.Link.over(l, c), L.Link.tidy(L.Link.over(l, c), c), Le0.over.spent(l, c, (%hy : Le0.Has(_); stop.has(L.Call.runs(y), hb))), Le0.tidy(L.Link.over(l, c), c)))

def asks.is(y: L.Call, h: So(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), out()))) -> So(Tu.Call.asks(y)):
  match y:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      h

def closed(+l: L.Link, +c: U32, +y: L.Call, +hy: {y == L.Link.call(l, c) : L.Call}, h: So(Tu.Call.asks(y))) -> Le0.Spent(l, L.Link.close(l, c)):
  Le0.close.spent(l, c, (%hy : So(Tu.Call.asks(_)); h))

def answer(b: Bool, a: L.Answer, +x: L.Line, +ends: Bool, +c: U32, +k: U32, +y: L.Call, +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}, +hb: {L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), out()) == b : Bool}) -> Cost(x, L.Line.answer(b, a, x, ends, out(), c, k)):
  match b a:
    case False{} _:
      G.Alt.r{{==}}
    case True{} L.Answer.none{}:
      G.Alt.r{{==}}
    case True{} L.Answer.local{}:
      short(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{k}, closed(L.Line.link(x), c, y, hy, asks.is(y, hb)))
    case True{} L.Answer.value{+n}:
      +l = {L.Line.link(x) : L.Link}
      +h = {asks.is(y, hb) : So(Tu.Call.asks(y))}
      long(L.Link.cut(l, out(), n, L.Line.room(x)), L.Line.is_empty(x), x, ends, n, j => L.Link.close(j, c), cell => ss => L.Put.value{k, cell, ss}, z => L.Line.short(z, ends, j => L.Link.close(j, c), L.Put.local{k}),
        +u => after(l, viewed(l, u), L.Link.close(viewed(l, u), c), view(l, u), closed(viewed(l, u), c, y, Equal.trans(L.Call, y, L.Link.call(l, c), L.Link.call(viewed(l, u), c), hy, view.call(l, u, c)), h)),
        short(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, j => L.Link.close(j, c), L.Put.local{k}, closed(l, c, y, hy, h)))

def one(d: L.What, +x: L.Line, +c: U32, +y: L.Call, +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}) -> Cost(x, L.Line.one.of(d, out(), x, c, y)):
  match d:
    case L.What.submit{}:
      submit(L.Runs.is_new(L.Call.runs(y), out()), x, c, y, hy, {==})
    case L.What.cancel{}:
      cancel(L.Runs.is_stop(L.Call.runs(y), out()), x, c, y, hy, {==})
    case L.What.answer{}:
      answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), out()), L.Call.answer(y), x, L.Side.ends(L.Link.side(L.Line.link(x), out()), c), c, L.Call.t(y), y, hy, {==})

# An empty row has room for each entry
# ------------------------------------

def Some.is(m: Maybe<&2, L.Line>) -> Data:
  So(Maybe.is_some(&2, L.Line, m))

def fits.short(x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, e: So(L.Line.is_empty(x))) -> Some.is(L.Line.short.if(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, f, p)):
  match x:
    case L.Line{_, Nil{}, _, _}:
      {==}
    case L.Line{+l, Con{+q, +r}, +room, +o}:
      K.ff(Some.is(L.Line.short.if(False{} || Nat.is_le(16n, room), L.Line{l, Con{q, r}, room, o}, ends, f, p)), e)

def fits.long(c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, e: So(b), i: Some.is(none(x))) -> Some.is(L.Line.long(c, b, x, ends, out(), n, f, p, none)):
  match c b x:
    case Some{L.Cut{_, _, _}} _ L.Line{_, _, _, _}:
      {==}
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      e

def fits.submit(b: Bool, +x: L.Line, +c: U32, +y: L.Call, e: So(L.Line.is_empty(x))) -> Some.is(L.Line.submit(b, x, out(), c, y)):
  match b:
    case False{}:
      {==}
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      fits.long(L.Link.cut(l, out(), L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, L.Call.node(y), k => L.Link.away(L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{out()})), out(), L.Call.root(y), c), cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), l), c, cell, ss},
        z => Some{L.Line.with_link(z, gone(l, c))}, e, {==})

def fits.cancel(b: Bool, +x: L.Line, +c: U32, e: So(L.Line.is_empty(x))) -> Some.is(L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      {==}
    case True{}:
      fits.short(x, False{}, k => L.Link.tidy(L.Link.over(k, c), c), L.Put.stop{c}, e)

def fits.answer(b: Bool, a: L.Answer, +x: L.Line, +ends: Bool, +c: U32, +k: U32, +e: So(L.Line.is_empty(x))) -> Some.is(L.Line.answer(b, a, x, ends, out(), c, k)):
  match b a:
    case False{} _:
      {==}
    case True{} L.Answer.none{}:
      {==}
    case True{} L.Answer.local{}:
      fits.short(x, ends, l => L.Link.close(l, c), L.Put.local{k}, e)
    case True{} L.Answer.value{+n}:
      fits.long(L.Link.cut(L.Line.link(x), out(), n, L.Line.room(x)), L.Line.is_empty(x), x, ends, n, j => L.Link.close(j, c), cell => ss => L.Put.value{k, cell, ss}, z => L.Line.short(z, ends, j => L.Link.close(j, c), L.Put.local{k}), e, fits.short(x, ends, j => L.Link.close(j, c), L.Put.local{k}, e))

def fits(d: L.What, +x: L.Line, +c: U32, +y: L.Call, e: So(L.Line.is_empty(x))) -> Some.is(L.Line.one.of(d, out(), x, c, y)):
  match d:
    case L.What.submit{}:
      fits.submit(L.Runs.is_new(L.Call.runs(y), out()), x, c, y, e)
    case L.What.cancel{}:
      fits.cancel(L.Runs.is_stop(L.Call.runs(y), out()), x, c, e)
    case L.What.answer{}:
      fits.answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), out()), L.Call.answer(y), x, L.Side.ends(L.Link.side(L.Line.link(x), out()), c), c, L.Call.t(y), e)

# What the entry says of the number
# ---------------------------------

def back(+t: Nat, x: L.Line, z: L.Line, s: Le0.Spent(L.Line.link(x), L.Line.link(z)), g: Tu.Le(Tu.of(L.Line.link(x)), t)) -> So(moved(t, z)):
  match x z s:
    case L.Line{+l, _, _, _} L.Line{+m, _, _, _} Tuple{_, u}:
      K.le.lt(Tu.of(m), t, K.le.trans(1n+Tu.of(m), Tu.of(l), t, u, g))

def lt.le(+t: Nat, x: L.Line, h: So(moved(t, x))) -> Tu.Le(Tu.of(L.Line.link(x)), t):
  match x:
    case L.Line{+l, _, _, _}:
      K.le.trans(Tu.of(l), 1n+Tu.of(l), t, K.le.succ(Tu.of(l), Tu.of(l), K.le.refl(Tu.of(l))), K.lt.le(Tu.of(l), t, h))

def stays(+t: Nat, m: Maybe<&2, L.Line>, +x: L.Line, a: Cost(x, m), +h: So(moved(t, x))) -> Moves(t, m):
  match m a:
    case Some{+z} G.Alt.l{s}:
      back(t, x, z, s, lt.le(t, x, h))
    case Some{+z} G.Alt.r{e}:
      %Equal.sym(L.Line, z, x, e) : So(moved(t, _))
      h
    case None{} _:
      Unit{}

def stay.one(d: L.What, +t: Nat, +w: L.Who, +x: L.Line, +c: U32, +y: L.Call, +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}, h: So(moved(t, x))) -> Moves(t, L.Line.one.of(d, out(), x, c, y)):
  stays(t, L.Line.one.of(d, out(), x, c, y), x, one(d, x, c, y, hy), h)

def Strong(+t: Nat, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{z}:
      So(moved(t, z))
    case None{}:
      {False{} == True{} : Bool}

def Step(+t: Nat, +x: L.Line, -m: Maybe<&2, L.Line>) -> Data:
  G.Alt<Strong(t, m), {m == Some{x} : Maybe<&2, L.Line>}>

def steps(+t: Nat, m: Maybe<&2, L.Line>, +x: L.Line, a: Cost(x, m), f: Some.is(m), g: Tu.Le(Tu.of(L.Line.link(x)), t)) -> Step(t, x, m):
  match m a:
    case Some{+z} G.Alt.l{s}:
      G.Alt.l{back(t, x, z, s, g)}
    case Some{+z} G.Alt.r{e}:
      G.Alt.r{Equal.cong(L.Line, Maybe<&2, L.Line>, j => Some{j}, z, x, e)}
    case None{} _:
      G.Alt.l{f}

def one.of(d: L.What, +t: Nat, +x: L.Line, +c: U32, +y: L.Call, e: So(L.Line.is_empty(x)), g: Tu.Le(Tu.of(L.Line.link(x)), t), +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}) -> Step(t, x, L.Line.one.of(d, out(), x, c, y)):
  +z = {d : L.What}
  steps(t, L.Line.one.of(z, out(), x, c, y), x, one(z, x, c, y, hy), fits(z, x, c, y, e), g)

'''
head=head.replace('def one.of(d: L.What,','def one.of(+d: L.What,').replace('  +z = {d : L.What}\n','').replace('(z, out(), x, c, y)','(d, out(), x, c, y)').replace('one(z, x','one(d, x').replace('fits(z, x','fits(d, x').replace('def stay.one(d: L.What, +t: Nat, +w: L.Who,','def stay.one(+d: L.What, +t: Nat,')
r=t[t.index('# The lists\n'):]
r=r.replace('Sz.turns(','Tu.of(')
r=r.replace('stay.one(d, t, w, x, c, L.Link.call(L.Line.link(x), c), h)','stay.one(d, t, x, c, L.Link.call(L.Line.link(x), c), {==}, h)').replace('one.of(d, t, w, x, c, L.Link.call(L.Line.link(x), c), e, g, {==})','one.of(d, t, x, c, L.Link.call(L.Line.link(x), c), e, g, {==})')
import re
r=re.sub(r'(def [^\n]*?)\+w: L\.Who, ',r'\1',r); r=re.sub(r'(def [^\n]*?)-w: L\.Who, ',r'\1',r)
# uses of w
out=[]
for ln in r.split('\n'):
    ln=re.sub(r'(?<![\w.])w(?![\w.])','out()',ln)
    out.append(ln)
r='\n'.join(out)
import re
loc=set(re.findall(r'^def ([\w.]+)\(',r,re.M))|{'stay.one'}
def strip(r):
    i=0
    while True:
        m=re.compile(r'(?<![\w.])([A-Za-z][\w.]*)\(').search(r,i)
        if not m: return r
        i=m.end()
        if m.group(1) not in loc or r[max(0,m.start()-4):m.start()]=='def ': continue
        d=1;j=i;args=[];a=i
        while d:
            ch=r[j]
            if ch in '([{': d+=1
            elif ch in ')]}':
                d-=1
                if d==0: args.append(r[a:j])
            elif ch=='<' and False: pass
            elif ch==',' and d==1: args.append(r[a:j]); a=j+1
            j+=1
        args=[x for x in args if x.strip()!='out()']
        r=r[:i]+','.join(args).lstrip()+r[j-1:]
r=strip(r)
open(P+'outs_row.bend','w').write(head+r)
