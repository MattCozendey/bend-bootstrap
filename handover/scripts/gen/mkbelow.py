# mkbelow.py: writes below.bend out of below_head.txt and grows.bend
import os,re
R0=os.path.dirname(os.path.abspath(__file__))+'/'; R='WORKTREE/src/Targets/Pair/proofs/link/'
t=open(R+'grows.bend').read(); t=t[t.index('def edit.if('):]
def sub(a,b,n=1):
  global t
  assert t.count(a)>=1,a
  t=t.replace(a,b) if n==0 else t.replace(a,b,n)
def keep(name,args,expr):
  return f'''def keep.{name}(s: L.Side, {args}) -> {{has({expr}) == has(s) : L.Dict(U32)}}:
  match s:
    case L.Side{{_, _, _, _, _, _, _, _, _, _, _, _, _, _}}:
      {{==}}

'''
K=''.join([keep('near','-x: L.Marks()','L.Side.with_near(s, x)'),keep('open','-x: L.Dict(U32)','L.Side.with_open(s, x)'),keep('add_work','-c: U32','L.Side.add_work(s, c)'),keep('keys','-x: L.Dict(U32)','L.Side.with_keys(s, x)'),
 keep('rests','-x: L.Wait, -a: L.Marks(), -f: L.Us()','L.Side.rests(s, x, a, f)'),keep('user','-u: Maybe<&2, Ro.Say<L.Body>>','L.Side.with_user(s, u)'),keep('runs','-r: Bool','L.Side.with_runs(s, r)'),keep('news','-n: L.News','L.Side.with_news(s, n)'),keep('first','-n: L.Us()','L.Side.with_first(s, n)'),keep('drops','-n: L.Us()','L.Side.with_drops(s, n)'),keep('wait','-n: L.Wait','L.Side.with_wait(s, n)')])
K+='''def keep.waits(s: L.Side, w: L.Waits) -> {has(L.Side.waits(s, w)) == has(s) : L.Dict(U32)}:
  match s w:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Waits{_, _, _}:
      {==}

def keep.push(s: L.Side, -b: Bool, -x: L.What, -c: U32) -> {has(L.Side.push(s, b, x, c)) == has(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.del_work(b: Bool, s: L.Side, -c: U32) -> {has(L.Side.del_work.if(b, s, c)) == has(s) : L.Dict(U32)}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} _:
      {==}

# The end of calls
# ----------------

'''
sub('-c: U32, -y: L.Call) -> On(l, L.Link.edit.if(b, l, c, y))','+c: U32, +y: L.Call, +hy: New(l, c, y)) -> On(l, L.Link.edit.if(b, l, c, y))')
sub('      put(l, c, y)\n','      put(l, l, c, y, self(l), hy)\n')
sub('def edit(+l: L.Link, +c: U32, -f: L.Call -> L.Call) -> On(l, L.Link.edit(l, c, f)):\n  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, f(L.Link.call(l, c)))',
 'def edit(+l: L.Link, +c: U32, -f: L.Call -> L.Call, +y: L.Call, e: {y == f(L.Link.call(l, c)) : L.Call}, +hy: New(l, c, y)) -> On(l, L.Link.edit(l, c, f)):\n  %e : On(l, L.Link.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, _))\n  edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, y, hy)')
sub('+w: L.Who, -s: L.Side) -> On(l, L.Link.push.if(b, l, w, s))','+w: L.Who, +s: L.Side, e: {has(s) == has(L.Link.side(l, w)) : L.Dict(U32)}) -> On(l, L.Link.push.if(b, l, w, s))')
sub('      set(l, w, s)\n','      set(l, w, s, e)\n')
sub('L.Side.push(L.Link.side(l, w), b, x, c))\n\ndef far','L.Side.push(L.Link.side(l, w), b, x, c), keep.push(L.Link.side(l, w), b, x, c))\n\ndef far')
def setk(old,k):
  global t
  n=re.sub(r'(?<!L\.Link\.)\bset\('+re.escape(old)+r'\)',lambda m:'set('+old+', '+k+')',t)
  assert n!=t,old
  t=n
near='L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c))'
setk('l, w, '+near,'keep.near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c))')
# answers
sub('+c: U32, +x: L.Call) -> On(l, L.Link.answer.if(b, l, c, x, L.Answer.local{}))','+c: U32, +x: L.Call, +hx: New(l, c, x)) -> On(l, L.Link.answer.if(b, l, c, x, L.Answer.local{}))')
sub('put(l, c, L.Call.with_answer(x, L.Answer.local{})), far','put(l, l, c, L.Call.with_answer(x, L.Answer.local{}), self(l), like.new(l, c, x, L.Call.with_answer(x, L.Answer.local{}), answer.new(x, L.Answer.local{}), hx)), far')
sub('l, c, L.Link.call(l, c))\n\ndef del_work','l, c, L.Link.call(l, c), old(l, c))\n\ndef del_work')
setk('l, w, L.Side.del_work(L.Link.side(l, w), c)','keep.del_work(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c), L.Link.side(l, w), c)')
sub('put(l, c, L.Call.with_runs(x, L.Runs.none{})), del_work','put(l, l, c, L.Call.with_runs(x, L.Runs.none{}), self(l), no.new(l, c, L.Call.with_runs(x, L.Runs.none{}), none.new(x))), del_work')
sub('put(l, c, L.Call.with_runs(x, L.Runs.stop{w})), push','put(l, l, c, L.Call.with_runs(x, L.Runs.stop{w}), self(l), like.new(l, c, x, L.Call.with_runs(x, L.Runs.stop{w}), stop.new(x, w, e), hx)), push')
# like with the fields of a link
def prim(sig_start,expr,params=''):
  global t
  i=t.index(sig_start); j=t.index('\n\n',i); s=t[i:j]
  return i,j,s
def rep(name,new):
  global t
  i=t.index('def '+name+'('); j=t.index('\n\n',i); t=t[:i]+new.strip('\n')+t[j:]
def likes(name,args,expr,call):
  rep(name,f'''def {name}.is(l: L.Link, {args}) -> {{bw.link({expr}) == bw.link(l) : Bw}}:
  match l:
    case L.Link{{_, _, _, _, _, _, _, _, _, _, _, _, _, _}}:
      {{==}}

def {name}(+l: L.Link, {args}) -> On(l, {expr}):
  like(l, {expr}, {name}.is(l, {call}))''')
likes('lose','+n: U32','L.Link.lose(l, n)','n')
likes('with_shapes','+x: L.Dict(L.Shape)','L.Link.with_shapes(l, x)','x')
likes('with_ask','+q: Maybe<&2, L.Body>','L.Link.with_ask(l, q)','q')
likes('next','+places: List<&2, L.Who>','L.Link.next(l, places)','places')
rep('add','''def add.is(l: L.Link, -x: L.Call) -> {bw.link(Named.link(L.Link.add(l, x))) == with_calls(bw.link(l), Tr.Tree.add(~L.Call, Bw.calls(bw.link(l)), L.Supply.next(L.Link.names(l)), x)) : Bw}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def add(+l: L.Link, +x: L.Call, +e: {news(x) == False{} : Bool}) -> On(l, Named.link(L.Link.add(l, x))):
  +c = {L.Supply.next(L.Link.names(l)) : U32}
  %bw.is(Named.link(L.Link.add(l, x))) : Of(bw(l), _)
  %Equal.sym(Bw, bw.link(Named.link(L.Link.add(l, x))), with_calls(bw.link(l), Tr.Tree.add(~L.Call, Bw.calls(bw.link(l)), c, x)), add.is(l, x)) : Of(bw(l), _)
  %Equal.sym(Bw, bw.link(l), bw(l), bw.is(l)) : Of(bw(l), with_calls(_, Tr.Tree.add(~L.Call, Bw.calls(_), c, x)))
  put.of(bw(l), bw(l), c, x, self(l), no.new(l, c, x, e))''')
rep('tidied.same','''def tidied.is2(l: L.Link, -c: U32) -> {bw.link(tidied(l, c)) == with_calls(bw.link(l), Tr.Tree.del(~L.Call, Bw.calls(bw.link(l)), c)) : Bw}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def tidied.same(+l: L.Link, +c: U32) -> On(l, tidied(l, c)):
  %bw.is(tidied(l, c)) : Of(bw(l), _)
  %Equal.sym(Bw, bw.link(tidied(l, c)), with_calls(bw.link(l), Tr.Tree.del(~L.Call, Bw.calls(bw.link(l)), c)), tidied.is2(l, c)) : Of(bw(l), _)
  %Equal.sym(Bw, bw.link(l), bw(l), bw.is(l)) : Of(bw(l), with_calls(_, Tr.Tree.del(~L.Call, Bw.calls(_), c)))
  del.of(bw(l), c)''')
rep('use.of','''def use.is(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> {bw.link(L.Link.use.of(m, l, n)) == bw.link(l) : Bw}:
  match m l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def use.of(+m: Maybe<&2, L.Shape>, +l: L.Link, +n: U32) -> On(l, L.Link.use.of(m, l, n)):
  like(l, L.Link.use.of(m, l, n), use.is(m, l, n))''')
# edits
def ed(old,x,lem):
  sub('edit('+old+')','edit('+old+', '+x+')')
ed('l, r, (+x) => L.Call.with_away(x, Tr.Tree.del(~Unit, L.Call.away(x), c))','L.Call.with_away(L.Link.call(l, r), Tr.Tree.del(~Unit, L.Call.away(L.Link.call(l, r)), c)), {==}, like.new(l, r, L.Link.call(l, r), L.Call.with_away(L.Link.call(l, r), Tr.Tree.del(~Unit, L.Call.away(L.Link.call(l, r)), c)), away.new(L.Link.call(l, r), Tr.Tree.del(~Unit, L.Call.away(L.Link.call(l, r)), c)), old(l, r))','')
for a in ('Tr.Tree.del(~Unit, L.Call.parts(%s), c)','L.Marks.add(L.Call.parts(%s), c)'):
  y='L.Link.call(l, k)'; z=a%y
  ed('l, k, (+x) => L.Call.with_parts(x, '+a%'x'+')',f'L.Call.with_parts({y}, {z}), {{==}}, like.new(l, k, {y}, L.Call.with_parts({y}, {z}), parts.new({y}, {z}), old(l, k))','')
sub('edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}))','edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}), L.Call.with_parts(L.Link.call(l, c), Tr.Tree.none{}), {==}, like.new(l, c, L.Link.call(l, c), L.Call.with_parts(L.Link.call(l, c), Tr.Tree.none{}), parts.new(L.Link.call(l, c), Tr.Tree.none{}), old(l, c)))')
t=t.replace('L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}), L.Call.with_parts(L.Link.call(l, c), Tr.Tree.none{}), {==}, like.new(l, c, L.Link.call(l, c), L.Call.with_parts(L.Link.call(l, c), Tr.Tree.none{}), parts.new(L.Link.call(l, c), Tr.Tree.none{}), old(l, c)))','L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}))')
if 'then(l, m, n, edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})),' in t:
  sub('then(l, m, n, edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{})),','then(l, m, n, edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}), L.Call.with_parts(L.Link.call(l, c), Tr.Tree.none{}), {==}, like.new(l, c, L.Link.call(l, c), L.Call.with_parts(L.Link.call(l, c), Tr.Tree.none{}), parts.new(L.Link.call(l, c), Tr.Tree.none{}), old(l, c))),')
# free
sub('+root: Maybe<&2, U32>) -> On(l, L.Link.back(L.Link.del_work(L.Link.put(l, c, y)','+root: Maybe<&2, U32>, +hy: New(l, c, y)) -> On(l, L.Link.back(L.Link.del_work(L.Link.put(l, c, y)')
sub('put(l, c, y), del_work(m, w, c)','put(l, l, c, y, self(l), hy), del_work(m, w, c)')
sub('w, L.Call.root(x))\n','w, L.Call.root(x), no.new(l, c, L.Call.with_runs(x, L.Runs.none{}), none.new(x)))\n',0)
# close
sub('+x: L.Call) -> On(l, L.Link.close.if(b, l, c, x))','+x: L.Call, +hx: New(l, c, x)) -> On(l, L.Link.close.if(b, l, c, x))')
sub('then(l, m1, m2, free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l), put(m1, c, L.Call.closed(x)))','put(l, m1, c, L.Call.closed(x), free_all(Tr.Tree.keys(~Unit, L.Call.away(x)), l), like.new(l, c, x, L.Call.closed(x), closed.new(x), hx))')
op='L.Side.with_open(L.Link.side(m3, L.Call.from(x)), Tr.Tree.del(~U32, L.Side.open(L.Link.side(m3, L.Call.from(x))), L.Call.t(x)))'
setk('m3, L.Call.from(x), '+op,'keep.open(L.Link.side(m3, L.Call.from(x)), Tr.Tree.del(~U32, L.Side.open(L.Link.side(m3, L.Call.from(x))), L.Call.t(x)))')
sub('  close.if(L.Call.is_open(L.Link.call(l, c)), l, c, L.Link.call(l, c))','  close.if(L.Call.is_open(L.Link.call(l, c)), l, c, L.Link.call(l, c), old(l, c))')
# answer with a value
sub('+x: L.Call, +a: L.Answer) -> On(l, L.Link.answer.if(b, l, c, x, a))','+x: L.Call, +a: L.Answer, +hx: New(l, c, x)) -> On(l, L.Link.answer.if(b, l, c, x, a))')
sub('put(l, c, L.Call.with_answer(x, a)), then','put(l, l, c, L.Call.with_answer(x, a), self(l), like.new(l, c, x, L.Call.with_answer(x, a), answer.new(x, a), hx)), then')
sub('l, c, L.Link.call(l, c), a)\n','l, c, L.Link.call(l, c), a, old(l, c))\n')
setk('l, v, L.Side.with_near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c))','keep.near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c))')
# who gets a call
sub('def send(b: Bool, +l: L.Link, +c: U32, +w: L.Who, -other: L.Link -> L.Link, h: On(l, other(l)))','''def sent.new(x: L.Call, w: L.Who) -> {news(L.Call.with_runs(x, L.Runs.new{w})) == Bool.not(L.Who.is_same(w, L.Who.out{})) : Bool}:
  match x w:
    case L.Call{_, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Call{_, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Call{_, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

# the outside gets it, or its number is below the slots
def Fits(+l: L.Link, +c: U32, +w: L.Who) -> Bool:
  L.Who.is_same(w, L.Who.out{}) || U32.is_lt(c, L.Link.slots(l))

def sent.fits(o: Bool, b: Bool, g: Bool, h: So(o || g)) -> So(Tt.so(Bool.not(o), b || g)):
  match o:
    case True{}:
      {==}
    case False{}:
      or.right(b, g, h)

def sent(+l: L.Link, +c: U32, +w: L.Who, h: So(Fits(l, c, w))) -> New(l, c, L.Call.with_runs(L.Link.call(l, c), L.Runs.new{w})):
  %Equal.sym(Bool, news(L.Call.with_runs(L.Link.call(l, c), L.Runs.new{w})), Bool.not(L.Who.is_same(w, L.Who.out{})), sent.new(L.Link.call(l, c), w)) : So(Tt.so(_, new.at(l, c) || U32.is_lt(c, L.Link.slots(l))))
  sent.fits(L.Who.is_same(w, L.Who.out{}), new.at(l, c), U32.is_lt(c, L.Link.slots(l)), h)

def send(b: Bool, +l: L.Link, +c: U32, +w: L.Who, -other: L.Link -> L.Link, g: So(Tt.so(b, Fits(l, c, w))), h: On(l, other(l)))''')
sub('push(n, w, False{}, L.What.submit{}, c)))\n    case False{}:\n      h','push(n, w, False{}, L.What.submit{}, c)))\n    case False{}:\n      h')
sub('edit(l, c, x => L.Call.with_runs(x, L.Runs.new{w})), then','edit(l, c, x => L.Call.with_runs(x, L.Runs.new{w}), L.Call.with_runs(L.Link.call(l, c), L.Runs.new{w}), {==}, sent(l, c, w, g)), then')
setk('m, w, L.Side.add_work(L.Link.side(m, w), c)','keep.add_work(L.Link.side(m, w), c)')
rep('place','''def fewer(-main: Bool, -cap: Nat, -slots: U32, -names: L.Supply, -shapes: L.Dict(L.Shape), -calls: L.Dict(L.Call), -one: L.Side, -two: L.Side, -out: L.Side, -w: L.Who, -places: List<&2, L.Who>, -ask: Maybe<&2, L.Body>, -asked: L.Us(), -loose: L.Us(), -gone: L.Us()) -> {bw.link(L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone}) == bw.link(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Con{w, places}, ask, asked, loose, gone}) : Bw}:
  {==}

def place(l: L.Link, next: L.Who -> L.Link -> L.Link, -none: L.Link -> L.Link, h: @+w: L.Who -> @+m: L.Link -> On(m, next(w)(m)), g: @+m: L.Link -> On(m, none(m))) -> On(l, L.Place.take(l, next, none)):
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Con{+w, +places}, +ask, +asked, +loose, +gone}:
      +m = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone} : L.Link}
      +k = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, Con{w, places}, ask, asked, loose, gone} : L.Link}
      then(k, m, next(w)(m), like(k, m, fewer(main, cap, slots, names, shapes, calls, one, two, out, w, places, ask, asked, loose, gone)), h(w)(m))
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, Nil{}, +ask, +asked, +loose, +gone}:
      g(L.Link{main, cap, slots, names, shapes, calls, one, two, out, Nil{}, ask, asked, loose, gone})''')
setk('l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c))','keep.open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c))')
setk('l, w, L.Side.unkey(s, k)','keep.keys(s, Tr.Tree.del(~U32, L.Side.keys(s), k))')
for x in ('none','user','any'):
  setk('l, w, L.Side.rests(L.Link.side(l, w), L.Wait.%s{}, Tr.Tree.none{}, Nil{})'%x,'keep.rests(L.Link.side(l, w), L.Wait.%s{}, Tr.Tree.none{}, Nil{})'%x)
W='L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}})'
setk('l, w, L.Side.waits(L.Link.side(l, w), '+W+')','keep.waits(L.Link.side(l, w), '+W+')')
setk('l, L.Who.one{}, L.Side.with_user(L.Link.side(l, L.Who.one{}), Some{s})','keep.user(L.Link.side(l, L.Who.one{}), Some{s})')
setk('l, w, L.Side.with_runs(L.Link.side(l, w), False{})','keep.runs(L.Link.side(l, w), False{})')
setk('a, w, L.Side.key(v, k, n)','key.same(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}), w, k, n)')
sub('def block(','''def shapes.side(l: L.Link, -t: L.Dict(L.Shape), w: L.Who) -> {L.Link.side(L.Link.with_shapes(l, t), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def key.same(+l: L.Link, +t: L.Dict(L.Shape), +w: L.Who, +k: U32, +n: U32) -> {has(L.Side.key(L.Link.side(l, w), k, n)) == has(L.Link.side(L.Link.with_shapes(l, t), w)) : L.Dict(U32)}:
  %Equal.sym(L.Side, L.Link.side(L.Link.with_shapes(l, t), w), L.Link.side(l, w), shapes.side(l, t, w)) : {has(L.Side.key(L.Link.side(l, w), k, n)) == has(_) : L.Dict(U32)}
  keep.keys(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n))

def block(''')
# who can get it
sub('def offer(','''def can.of(a: Bool, b: Bool, o: Bool) -> So(Tt.so(a && b, o || b)):
  match a b o:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} _:
      {==}
    case False{} _ _:
      {==}

def can.fits(+l: L.Link, +w: L.Who, +c: U32) -> So(Tt.so(L.Link.can(l, w, c), Fits(l, c, w))):
  can.of(L.Link.is_helper(l, w), U32.is_lt(c, L.Link.slots(l)), L.Who.is_same(w, L.Who.out{}))

def goes.of(a: Bool, o: Bool, h: Bool, b: Bool) -> So(Tt.so(a && (o || (h && b)), o || b)):
  match a o h b:
    case False{} _ _ _:
      {==}
    case True{} True{} _ _:
      {==}
    case True{} False{} False{} _:
      {==}
    case True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{}:
      {==}

def goes.fits(+m: L.Link, +w: L.Who, +v: L.Who, +c: U32) -> So(Tt.so(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), Fits(L.Link.nears(L.Link.can(m, w, c), m, v, c), c, w))):
  %Equal.sym(U32, L.Link.slots(L.Link.nears(L.Link.can(m, w, c), m, v, c)), L.Link.slots(m), eq.on(m, L.Link.nears(L.Link.can(m, w, c), m, v, c), nears(L.Link.can(m, w, c), m, v, c))) : So(Tt.so(Bool.not(L.Who.is_same(v, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Who.is_same(w, L.Who.out{}) || U32.is_lt(c, _)))
  goes.of(Bool.not(L.Who.is_same(v, w)), L.Who.is_same(w, L.Who.out{}), L.Link.is_helper(m, w), U32.is_lt(c, L.Link.slots(m)))

def offer(''')
sub('k => L.Link.no(k, c), no(L.Link.nears','k => L.Link.no(k, c), goes.fits(m, w, v, c), no(L.Link.nears')
sub('j => L.Link.no(j, c))),\n    send(','j => L.Link.no(j, c))), can.fits(l, w, c),\n    send(')
sub('j => L.Link.no(j, c)),\n      send(','j => L.Link.no(j, c)), can.fits(l, L.Who.two{}, c),\n      send(')
sub('j => L.Link.no(j, c), no(l, c)','j => L.Link.no(j, c), can.fits(l, L.Who.one{}, c), no(l, c)')
sub('+rest: L.Us(), -next: L.Us()','+rest: L.Us(), next: L.Us()')
sub('Tr.Tree.none{}, Tr.Tree.none{}}),\n    fork.named','Tr.Tree.none{}, Tr.Tree.none{}}, {==}),\n    fork.named')
sub('Tr.Tree.none{}, Tr.Tree.none{}}), serve.named','Tr.Tree.none{}, Tr.Tree.none{}}, {==}), serve.named')
sub('def stop.by(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call)','def stop.by(r: L.Runs, +l: L.Link, +c: U32, +x: L.Call, e: {r == L.Call.runs(x) : L.Runs}, +hx: New(l, c, x))')
sub('a, c, L.Link.call(a, c))','a, c, L.Link.call(a, c), {==}, old(a, c))')
open(R+'below.bend','w').write(open(R0+'below_head.txt').read().rstrip('\n')+'\n\n# A side with other parts\n# -----------------------\n\n'+K+t)
