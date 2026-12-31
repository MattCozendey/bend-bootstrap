# cycle.py ROOT.bend, from the root of a checkout: each circle of imports that the root reaches
import re,os,sys
sys.setrecursionlimit(99999)
st={};stack=[];found=[]
def go(f):
  st[f]=1;stack.append(f)
  if os.path.exists(f):
    for a in re.findall(r'^import\s+(\.\S+)',open(f).read(),re.M):
      g=os.path.normpath(os.path.join(os.path.dirname(f),a))
      if g not in st: go(g)
      elif st[g]==1: found.append(stack[stack.index(g):]+[g])
  stack.pop();st[f]=2
go(sys.argv[1])
for c in found: print(' ->\n  '.join(c))
print(len(st),'files',len(found),'cycles')
