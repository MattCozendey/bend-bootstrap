# files whose import closure reaches one of the given files
import re,os,sys
r='src/Targets/Spirv/'
fs=[os.path.join(d,f) for d,_,n in os.walk(r) for f in n if f.endswith('.bend')]
im={p:{os.path.normpath(os.path.join(os.path.dirname(p),m)) for m in re.findall(r'^import (\S+\.bend)',open(p).read(),re.M)} for p in fs}
T={r+'Build/proofs/'+x+'.bend' for x in sys.argv[1:]}
S=set(T);g=True
while g:
  n={p for p in fs if p not in S and im[p]&S}; g=bool(n); S|=n
print(len(S));print('\n'.join(sorted(s.replace('src/Targets/Spirv/','').replace('.bend','') for s in S)))
