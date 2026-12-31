# mkmore.py: the steps of below_row.tpl that say nothing, for the flags (flags_more.bend) and for the full supply (grows_more.bend)
import re,os
R0=os.path.dirname(os.path.abspath(__file__))+'/'
if __name__=="__main__": pass
s=open(R0+'below_row.tpl').read()
def cut(a,b): i=s.index(a); return s[i:s.index(b,i)]
ops=cut('# Blocks that go\n','# The cells of a row that go')
look=cut('def Woken.link(','def ask_said.is(')
def args(t,i):
  # i: index of '(' ; gives the end and the args
  d=0; out=[]; k=i+1
  for j in range(i,len(t)):
    c=t[j]
    if c in '([{': d+=1
    elif c in ')]}':
      d-=1
      if d==0: out.append(t[k:j]); return j+1,out
    elif c==',' and d==1: out.append(t[k:j]); k=j+2
def calls(t,name,f):
  i=0
  while True:
    i=t.find(name+'(',i)
    if i<0: return t
    e,a=args(t,i+len(name)); r=f([x for x in a]); t=t[:i]+r+t[e:]; i+=1
head='''IMPORTS
def So(b: Bool) -> Data:
  {b == True{} : Bool}

'''
fl=(ops+look)
fl=calls(fl,'Be9.like',lambda a:a[2]).replace('Be9.bw.link(','Fg9.fg(').replace(' : Be9.Bw}',' : Fg9.Fg}').replace('Be9.keep.','Fg9.keep.').replace('Be9.','Fg9.')
open(R0+'flags_more.tpl','w').write('''# Who runs and who is dead stays: the look, the clean and a cell that is given up
# ===============================================================================
#
# Written by mkmore.py out of below_row.tpl.

'''+head+fl.rstrip('\n')+'\n')
gr=(ops+look)
gr=calls(gr,'Be9.set',lambda a:'Gr9.set('+', '.join(a[:3])+')')
gr=calls(gr,'Be9.like',lambda a:'like('+', '.join(a)+')').replace('Be9.bw.link(','L.Link.names(').replace(' : Be9.Bw}',' : L.Supply}').replace('Be9.','Gr9.')
like='''def like(+l: L.Link, -m: L.Link, e: {L.Link.names(m) == L.Link.names(l) : L.Supply}) -> Gr9.On(l, m):
  %Equal.sym(L.Supply, L.Link.names(m), L.Link.names(l), e) : Su9.Since(L.Link.names(l), _)
  Su9.since.self(L.Link.names(l))

'''
open(R0+'grows_more.tpl','w').write('''# A full supply stays full: the look, the clean, the end of a role, a start and a message
# ======================================================================================
#
# Written by mkmore.py out of below_row.tpl and grows_tail.txt.

'''+head+like+gr.rstrip('\n')+'\n'+open(R0+'grows_tail.txt').read())
