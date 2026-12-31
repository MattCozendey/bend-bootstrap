# mkones.py: ones.tpl, what stays of side one, out of flags.bend, flags_more.tpl and grows_tail.txt
import re,os
R0=os.path.dirname(os.path.abspath(__file__))+'/'
import sys; sys.path.insert(0,R0)
from mkmore import args
f=open('WORKTREE/src/Targets/Pair/proofs/link/flags.bend').read()
def drop(t,name):
  i=t.index('def '+name+'('); j=t.find('\ndef ',i); j=len(t) if j<0 else j+1
  return t[:i]+t[j:]
base=f[f.index('# A side with other parts'):f.index('def send(')]
ws=f[f.index('def with_shapes('):]; ws=ws[:ws.index('\ndef ',5)+1]
base+=ws
for n in ['keep.user','keep.wait','keep.waits','keep.rests']: base=drop(base,n)
base=re.sub(r'(?<![\w.])has\(','Pl9.px(',base).replace(' : Sf}',' : Pl9.Px}').replace(' : Fg}',' : Ft}').replace('fg(','ft(')
m=open(R0+'flags_more.tpl').read()
ops=m[m.index('def drops('):].replace('Fg9.fg(','ft(').replace('Fg9.Fg','Ft').replace('Fg9.','')
k=open(R0+'pair_look.tpl').read()
a=ops.index('def wait.near(');b=ops.index('def near.if(')
ops=ops[:a]+'''def wait.near(x: L.Wait, +l: L.Link, +w: L.Who, +e: {L.Side.wait(L.Link.side(l, w)) == x : L.Wait}) -> On(l, Woken.link(L.Wait.near(x, l, w))):
  match x e:
    case L.Wait.named{+cs, +wake} +e:
      +s = {L.Link.side(l, w) : L.Side}
      +y = {L.Wait.named{cs, L.Calls.near(wake, l, w)} : L.Wait}
      set(l, w, L.Side.with_wait(s, y), Equal.trans(Pl9.Px, Pl9.px(L.Side.with_wait(s, y)), Pl9.with.asks(Pl9.px(s), L.Wait.named{cs, Nil{}}), Pl9.px(s), Pl9.px.wait(s, y), (%e : {Pl9.with.asks(Pl9.px(s), Pl9.bare(_)) == Pl9.px(s) : Pl9.Px}; Pl9.px.asks(s))))
    case L.Wait.any{} _:
      self(l)
    case L.Wait.none{} _:
      self(l)
    case L.Wait.user{} _:
      self(l)

'''+ops[b:]
ops=ops.replace('wait.near(L.Side.wait(L.Link.side(l, w)), l, w)','wait.near(L.Side.wait(L.Link.side(l, w)), l, w, {==})')
# the row of another side
t=open(R0+'grows_tail.txt').read()
t=t[t.index('# A row\n'):]
for n in set(re.findall(r'(?m)^def ([a-z][\w.]*)\(',t)): t=re.sub(r'(?<![\w.])'+re.escape(n)+r'\(','row.'+n+'(',t)
t=t.replace('Gr9.','')
defs=re.split(r'(?m)^(?=def )',t); names={}
out=[]
for d in defs:
  g=re.match(r'def ([\w.]+)\(',d)
  if g:
    e,ps=args(d.replace('<&2, ','<&2; '),d.index('('))
    ix=[i for i,p in enumerate(ps) if re.match(r'\+w: L\.Who$',p)]
    if ix: names[g.group(1)]=ix[0]
t=''.join(defs).replace('+w: L.Who','+w: L.Who, +nq: NotOne(w)')
def fix(t,name,pos):
  i=0; pat=re.compile(r'(?<![\w.])'+re.escape(name)+r'\(')
  while True:
    g=pat.search(t,i)
    if not g: return t
    if t[max(0,g.start()-4):g.start()]=='def ': i=g.end(); continue
    e,a=args(t,g.end()-1)
    w=a[pos]; a.insert(pos+1,'{==}' if w=='L.Who.out{}' else 'nq')
    t=t[:g.end()]+', '.join(a)+')'+t[e:]; i=g.end()
for n,p in names.items(): t=fix(t,n,p)
# a set of the row's own side
i=0
while True:
  g=re.compile(r'(?<![\w.])set\(').search(t,i)
  if not g: break
  if t[max(0,g.start()-4):g.start()]=='def ': i=g.end(); continue
  e,a=args(t,g.end()-1); t=t[:g.start()]+'other('+', '.join(a+['nq'])+')'+t[e:]; i=g.end()
head='''# What stays of side one while the others move
# ============================================
#
# Written by mkones.py. It holds for each link: whether side one runs or is dead, its word of the user, and what it waits for, but for the marks of a wait. No row of another side and no clean changes it.

IMPORTS
def So(b: Bool) -> Data:
  {b == True{} : Bool}

type Ft is Data:
  Ft{main: Bool, one: Pl9.Px}

def ft(l: L.Link) -> Ft:
  match l:
    case L.Link{main, _, _, _, _, _, one, _, _, _, _, _, _, _}:
      Ft{main, Pl9.px(one)}

def On(-l: L.Link, -m: L.Link) -> Data:
  {ft(m) == ft(l) : Ft}

def self(-l: L.Link) -> On(l, l):
  {==}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: On(l, m), b: On(m, n)) -> On(l, n):
  Equal.trans(Ft, ft(n), ft(m), ft(l), b, a)

def set(l: L.Link, w: L.Who, -s: L.Side, e: {Pl9.px(s) == Pl9.px(L.Link.side(l, w)) : Pl9.Px}) -> On(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{main, _, _, _, _, _, one, two, out, _, _, _, _, _} L.Who.one{}:
      Equal.cong(Pl9.Px, Ft, z => Ft{main, z}, Pl9.px(s), Pl9.px(one), e)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def put(l: L.Link, -c: U32, -y: L.Call) -> On(l, L.Link.put(l, c, y)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def NotOne(w: L.Who) -> Data:
  {L.Who.is_same(w, L.Who.one{}) == False{} : Bool}

def other(l: L.Link, w: L.Who, -s: L.Side, n: NotOne(w)) -> On(l, L.Link.set(l, w, s)):
  match l w n:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} _:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} _:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} n:
      K.ft(On(l, L.Link.set(l, L.Who.one{}, s)), n)

'''
tail='''
# LAW: side one is the same
def same(+l: L.Link, +m: L.Link, e: On(l, m)) -> Pl9.Same(l, m, L.Who.one{}):
  %one.is(m) : {_ == Pl9.px(L.Link.side(l, L.Who.one{})) : Pl9.Px}
  %one.is(l) : {Ft.one(ft(m)) == _ : Pl9.Px}
  Equal.cong(Ft, Pl9.Px, z => Ft.one(z), ft(m), ft(l), e)
'''
pre='''
def Ft.one(x: Ft) -> Pl9.Px:
  match x:
    case Ft{_, a}:
      a

def one.is(l: L.Link) -> {Ft.one(ft(l)) == Pl9.px(L.Link.side(l, L.Who.one{})) : Pl9.Px}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
'''
like='''def like(-l: L.Link, -m: L.Link, e: On(l, m)) -> On(l, m):
  e

'''
t=t.replace('{L.Link.names(L.Link.gone_too(l, ns)) == L.Link.names(l) : L.Supply}','On(l, L.Link.gone_too(l, ns))').replace('{L.Link.names(L.Link.ask_said(l)) == L.Link.names(l) : L.Supply}','On(l, L.Link.ask_said(l))')
open(R0+'ones.tpl','w').write(head+base.rstrip('\n')+'\n\n'+like+ops.rstrip('\n')+'\n\n'+t.rstrip('\n')+'\n'+pre+tail)
