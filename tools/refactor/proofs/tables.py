# match tables by the set of head constructors of one column, in my files
import re,sys,os,collections; sys.path.insert(0,'C:/Users/mathe/AppData/Local/Temp/claude/s/607709163098/scratchpad')
from golf2 import defs,matches
own=re.compile(r'^src/(Compiler/(.*/)?proofs/|Theory/proofs/|Solver/Core/proofs/|Targets/Wasm/Link/proofs/(ops|sim|asks)_[^/]*$|Targets/Wasm/shared/proofs/|Targets/Spirv/Machine/proofs/)')
G=collections.defaultdict(list)
for d,_,fs in os.walk('src'):
    for f in fs:
        p=os.path.join(d,f).replace('\\','/')
        if not p.endswith('.bend') or not own.match(p): continue
        s=open(p,encoding='utf8').read()
        for n,a,b in defs(s):
            ls=s[a:b].split('\n')
            if len(ls)<24: continue
            ms=list(matches(ls))
            for i,ind,vs,arms,end in ms:
                hd=collections.Counter()
                for c in range(len(vs)):
                    t={re.sub(r'^\+','',q[c]).split('{')[0] for q,_,_ in arms if len(q)>c}
                    t={x for x in t if re.match(r'(\w+\.)*\w*[A-Z][\w.]*$',x)}
                    ty=collections.Counter(x.rsplit('.',1)[0] for x in t).most_common(1)
                    if ty: hd[ty[0][0]]=max(hd[ty[0][0]],ty[0][1])
                if not hd: continue
                k=hd.most_common(1)[0][0]; bodies=[' '.join(l.strip() for l in ls[x:y]) for _,x,y in arms]
                triv=sum(1 for t in bodies if t=='{==}' or t.startswith('K.none.some(') or t.startswith('K.ff(') or t.startswith('K.ft(') or re.match(r'^[\w.]+$',t))
                G[re.sub(r'^\w+\.(?=\w+)','',k)].append((end-i,len(arms),triv,len(vs),p[4:],n))
tot=sorted(G.items(),key=lambda kv:-sum(x[0] for x in kv[1]))
for k,v in tot[:int(sys.argv[1]) if len(sys.argv)>1 else 40]:
    print(k,'tables',len(v),'lines',sum(x[0] for x in v),'trivial arms',sum(x[2] for x in v),'/',sum(x[1] for x in v))
    by=collections.Counter()
    for x in v: by[x[4]]+=x[0]
    print('    ',', '.join(f'{f} {c}' for f,c in by.most_common(6)))
