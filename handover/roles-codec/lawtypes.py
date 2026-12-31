# lawtypes.py SPEC OUT: each law of SPEC as a def that gives its type, so that the quick checker looks at it
import re,sys
src,out=sys.argv[1:]
o=[]; L=open(src,encoding='utf8').read().split('\n'); i=0
while i<len(L):
    m=re.match(r'law ([\w.]+):$',L[i])
    if not m: o.append(L[i]); i+=1; continue
    i+=1; ps=[]
    while L[i].startswith('  for '): ps.append(L[i][6:]); i+=1
    b=[]
    while i<len(L) and L[i].startswith('  '): b.append(L[i]); i+=1
    o+=['def %s.T('%m[1]+', '.join(ps)+') -> Type:']+b
open(out,'w',newline='\n',encoding='utf8').write('\n'.join(o))
