import re,os,glob,collections
R='REPOS/bb-merge/pair-wasm/src/'
files=[f.replace('\\','/') for f in glob.glob(R+'**/*.bend',recursive=True)]
def close(s,i):
    d=0
    for j in range(i,len(s)):
        if s[j] in '([{': d+=1
        elif s[j] in ')]}':
            d-=1
            if d==0: return j
    return len(s)
def split(s):
    o=[];d=0;st=0
    for k,c in enumerate(s):
        if c in '([{': d+=1
        elif c in ')]}': d-=1
        elif c=='<' and k and (s[k-1].isalnum()) and s[k+1:k+2]!=' ': d+=1
        elif c=='>' and s[k-1] not in '=- ': d-=1
        elif c==',' and d==0: o.append(s[st:k].strip()); st=k+1
    if s[st:].strip(): o.append(s[st:].strip())
    return o
sig={};txt={}
for f in files:
    s=re.sub(r'(?m)^\s*#.*$','',open(f,encoding='utf-8').read()); txt[f]=s
    for m in re.finditer(r'(?m)^(?:def|law) ([\w.]+)\(',s):
        e=close(s,m.end()-1); sig[(f,m[1])]=(split(s[m.end():e]))
def imports(f):
    r={}
    for m in re.finditer(r'(?m)^import (\.\S+) as (\w+)',txt[f]): r[m[2]]=os.path.normpath(os.path.join(os.path.dirname(f),m[1])).replace('\\','/')
    return r
only=[f for f in files if re.search(r'Targets/(Pair|Wasm/Model|Spirv/Model)/',f) and '/tests/' not in f]
n=0;cnt=collections.Counter()
for f in only:
    s=txt[f]; im=imports(f)
    for m in re.finditer(r'(?<![\w.])([A-Za-z][\w.]*)\(',s):
        nm=m[1]; ls=s.rfind('\n',0,m.start())+1
        if s[ls:m.start()].strip() in('def','law'): continue
        a=nm.split('.')[0]
        key=(im[a],nm[len(a)+1:]) if a in im else (f,nm)
        if key not in sig: continue
        ps=sig[key]; qs=split(s[m.end():close(s,m.end()-1)]); n+=1
        if len(ps)!=len(qs): cnt['arity']+=1; continue
        for p,q in zip(ps,qs):
            if p.startswith('~')!=q.startswith('~'):
                line=s.count('\n',0,m.start())+1
                print(f[len(R):],nm,'param',p[:50],'| arg',q[:70])
print('calls',n,dict(cnt))
