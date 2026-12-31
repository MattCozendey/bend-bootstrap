# mkmute.py: writes mute.bend out of fresh.bend: no word changes the wait of a side, and a full supply stays full
import re,os
R0=os.path.dirname(os.path.abspath(__file__))+'/'
R='WORKTREE/src/Targets/Pair/proofs/link/'
t=open(R+'fresh.bend').read()
i=t.index('import Base'); t='''# What nothing that a side says changes
# =====================================
#
# Written by mkmute.py out of fresh.bend: how a side waits, and whether the numbers for calls are used up.

'''+t[i:]
j=t.index('# The commands of a row'); t=t[:j]
i=t.index('def Queue.old('); a='def Same(-l: L.Link, -m: L.Link, -v: L.Who) -> Data:\n'; j=t.index(a)
t=t[:i]+'''def old(s: L.Side) -> L.Wait:
  L.Side.wait(s)

# top: the next number that was never used
type Kp is Data:
  Kp{wait: L.Wait, top: U32}

def kp(+l: L.Link, +v: L.Who) -> Kp:
  Kp{L.Side.wait(L.Link.side(l, v)), L.Supply.top(L.Link.names(l))}

'''+t[j:]
i=t.index(a); j=t.index('\n\n',i); t=t[:i]+a+'  {kp(m, v) == kp(l, v) : Kp}'+t[j:]
i=t.index('def then('); j=t.index('\n\n',i); s=t[i:j]; k=s.index('\n'); t=t[:i]+s[:k+1]+'  Equal.trans(Kp, kp(n, v), kp(m, v), kp(l, v), b, a)'+t[j:]
t=t.replace(' : Old}',' : L.Wait}')
i=t.index('def set('); j=t.index('\n\n',i); s=t[i:j]
s=s.replace('_, _, _, _, _, _, _, _, _, _, _, _, _, _}','_, _, _, L.Supply{top, _}, _, _, one, two, out, _, _, _, _, _}').replace('-s: L.Side','-s: L.Side')
for w in ('one','two','out'):
  s=s.replace('L.Who.%s{} L.Who.%s{}:\n      e'%(w,w),'L.Who.%s{} L.Who.%s{}:\n      Equal.cong(L.Wait, Kp, z => Kp{z, top}, L.Side.wait(s), L.Side.wait(%s), e)'%(w,w,w))
t=t[:i]+s+t[j:]
def sup(name):
  global t
  i=t.index('def '+name+'('); j=t.index('\n\n',i); s=t[i:j]
  s=s.replace('L.Link{_, _, _, _,','L.Link{_, _, _, L.Supply{_, _},'); t=t[:i]+s+t[j:]
for n in ('tidied.same',): sup(n)
t=t.replace('import ../../role.bend as Ro','import ../../../../Shared/proofs/kit.bend as K\nimport ../../../../Shared/proofs/taut.bend as Tt\nimport ../../role.bend as Ro',1)
t=t.rstrip()+'\n\n'+open(R0+'mute_tail.txt').read()
open(R+'mute.bend','w').write(t)
