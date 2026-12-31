# mkflags.py: writes flags.bend out of flags_head.txt, grows.bend and flags_tail.txt
import os,re
R0=os.path.dirname(os.path.abspath(__file__))+'/'; R='WORKTREE/src/Targets/Pair/proofs/link/'
t=open(R+'grows.bend').read(); t=t[t.index('def edit.if('):]
def sub(a,b,n=1):
  global t
  assert t.count(a)>=1,a
  t=t.replace(a,b) if n==0 else t.replace(a,b,n)
def keep(name,args,expr):
  return f'''def keep.{name}(s: L.Side, {args}) -> {{has({expr}) == has(s) : Sf}}:
  match s:
    case L.Side{{_, _, _, _, _, _, _, _, _, _, _, _, _, _}}:
      {{==}}

'''
K=''.join([keep('near','-x: L.Marks()','L.Side.with_near(s, x)'),keep('open','-x: L.Dict(U32)','L.Side.with_open(s, x)'),keep('add_work','-c: U32','L.Side.add_work(s, c)'),keep('keys','-x: L.Dict(U32)','L.Side.with_keys(s, x)'),
 keep('rests','-x: L.Wait, -a: L.Marks(), -f: L.Us()','L.Side.rests(s, x, a, f)'),keep('user','-u: Maybe<&2, Ro.Say<L.Body>>','L.Side.with_user(s, u)'),keep('news','-n: L.News','L.Side.with_news(s, n)'),keep('first','-n: L.Us()','L.Side.with_first(s, n)'),keep('drops','-n: L.Us()','L.Side.with_drops(s, n)'),keep('wait','-n: L.Wait','L.Side.with_wait(s, n)')])
K+='''def keep.waits(s: L.Side, w: L.Waits) -> {has(L.Side.waits(s, w)) == has(s) : Sf}:
  match s w:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Waits{_, _, _}:
      {==}

def keep.push(s: L.Side, -b: Bool, -x: L.What, -c: U32) -> {has(L.Side.push(s, b, x, c)) == has(s) : Sf}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keep.del_work(b: Bool, s: L.Side, -c: U32) -> {has(L.Side.del_work.if(b, s, c)) == has(s) : Sf}:
  match b s:
    case True{} L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case False{} _:
      {==}

# The end of calls
# ----------------

'''
sub('+w: L.Who, -s: L.Side) -> On(l, L.Link.push.if(b, l, w, s))','+w: L.Who, -s: L.Side, e: {has(s) == has(L.Link.side(l, w)) : Sf}) -> On(l, L.Link.push.if(b, l, w, s))')
sub('      set(l, w, s)\n','      set(l, w, s, e)\n')
sub('L.Side.push(L.Link.side(l, w), b, x, c))\n\ndef far','L.Side.push(L.Link.side(l, w), b, x, c), keep.push(L.Link.side(l, w), b, x, c))\n\ndef far')
def setk(old,k):
  global t
  n=re.sub(r'(?<!L\.Link\.)\bset\('+re.escape(old)+r'\)',lambda m:'set('+old+', '+k+')',t)
  assert n!=t,old
  t=n
near='L.Side.with_near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c))'
setk('l, w, '+near,'keep.near(L.Link.side(l, w), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c))')
setk('l, w, L.Side.del_work(L.Link.side(l, w), c)','keep.del_work(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c), L.Link.side(l, w), c)')
op='L.Side.with_open(L.Link.side(m3, L.Call.from(x)), Tr.Tree.del(~U32, L.Side.open(L.Link.side(m3, L.Call.from(x))), L.Call.t(x)))'
setk('m3, L.Call.from(x), '+op,'keep.open(L.Link.side(m3, L.Call.from(x)), Tr.Tree.del(~U32, L.Side.open(L.Link.side(m3, L.Call.from(x))), L.Call.t(x)))')
setk('l, v, L.Side.with_near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c))','keep.near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c))')
setk('m, w, L.Side.add_work(L.Link.side(m, w), c)','keep.add_work(L.Link.side(m, w), c)')

setk('l, w, L.Side.with_open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c))','keep.open(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c))')
setk('l, w, L.Side.unkey(s, k)','keep.keys(s, Tr.Tree.del(~U32, L.Side.keys(s), k))')
for x in ('none','user','any'):
  setk('l, w, L.Side.rests(L.Link.side(l, w), L.Wait.%s{}, Tr.Tree.none{}, Nil{})'%x,'keep.rests(L.Link.side(l, w), L.Wait.%s{}, Tr.Tree.none{}, Nil{})'%x)
W='L.Waits.of(Con{t, ts}, l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}})'
setk('l, w, L.Side.waits(L.Link.side(l, w), '+W+')','keep.waits(L.Link.side(l, w), '+W+')')
setk('l, L.Who.one{}, L.Side.with_user(L.Link.side(l, L.Who.one{}), Some{s})','keep.user(L.Link.side(l, L.Who.one{}), Some{s})')
setk('a, w, L.Side.key(v, k, n)','key.same(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape{ns, size, 0n}), w, k, n)')
sub('def block(','''def shapes.side(l: L.Link, -t: L.Dict(L.Shape), w: L.Who) -> {L.Link.side(L.Link.with_shapes(l, t), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def key.same(+l: L.Link, +t: L.Dict(L.Shape), +w: L.Who, +k: U32, +n: U32) -> {has(L.Side.key(L.Link.side(l, w), k, n)) == has(L.Link.side(L.Link.with_shapes(l, t), w)) : Sf}:
  %Equal.sym(L.Side, L.Link.side(L.Link.with_shapes(l, t), w), L.Link.side(l, w), shapes.side(l, t, w)) : {has(L.Side.key(L.Link.side(l, w), k, n)) == has(_) : Sf}
  keep.keys(L.Link.side(l, w), Tr.Tree.add(~U32, L.Side.keys(L.Link.side(l, w)), k, n))

def block(''')

t=re.sub(r'Su\.since\.(self|take|give)\([^\n]*\)','{==}',t)
i=t.index('def taken('); t=t[:i].rstrip('\n')+'\n'
sub('def place(l: L.Link,','def place(l: L.Link,')
open(R+'flags.bend','w').write(open(R0+'flags_head.txt').read().rstrip('\n')+'\n\n# A side with other parts\n# -----------------------\n\n'+K+t+open(R0+'flags_tail.txt').read())
