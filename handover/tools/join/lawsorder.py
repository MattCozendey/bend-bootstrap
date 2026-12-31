# lawsorder.py ROOT.bend : uses of a law in a file that the root reaches before the file that proves it
import re,os,sys
sys.setrecursionlimit(99999)
root=sys.argv[1]; src={}; order=[]; top={}; ims={}
def go(f,t):
  if f in src or not os.path.exists(f): return
  src[f]=open(f).read()
  ims[f]=[(os.path.normpath(os.path.join(os.path.dirname(f),a)),b) for a,b in re.findall(r'^import\s+(\.\S+)\s+as\s+(\w+)',src[f],re.M)]
  for g,_ in ims[f]: go(g,t or g)
  order.append(f); top[f]=t
go(root,None)
at={f:i for i,f in enumerate(order)}
laws={f:set(re.findall(r'^law ([\w.~]*[\w])',t,re.M)) for f,t in src.items()}
prov={}
for f in order:
  al={b:a for a,b in ims[f]}
  for a,n in re.findall(r'^def (\w+)\.([\w.]+)',src[f],re.M):
    g=al.get(a)
    if g and n in laws.get(g,()): prov.setdefault((g,n),f)
out=set()
for f in order:
  al={b:a for a,b in ims[f]}
  code=re.sub(r'^\s*#.*$','',src[f],flags=re.M)
  for a,n in set(re.findall(r'(?<![\w.])(\w+)\.([a-z_][\w.]*)',code)):
    g=al.get(a); p=prov.get((g,n))
    if p and p!=f and at[f]<at[p]: out.add((f,n,p,top[f],top[p]))
for x in sorted(out): print(*x,sep='\n   ')
print(len(order),'files,',len(out),'uses before the proof')
