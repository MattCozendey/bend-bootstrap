# Templates and open laws that nothing concrete below main.bend uses. usage: BROOT=.. deadlist.py OUT
import bendlib as B,re,collections,sys
fs=B.load(); R=B.ROOT+'/'
s=set(); t=[R+'main.bend']
while t:
    p=t.pop()
    if p in s or p not in fs: continue
    s.add(p); t+=list(fs[p].imports.values())
tm=set(); laws=set(); use=collections.defaultdict(set)
for p in s:
    for n,(k,a,b) in fs[p].defs.items():
        x=fs[p].text[a:b]
        if k=='law': laws.add((p,n))
        elif k=='def' and re.match(r'def [\w.]+\(\s*~',x): tm.add((p,n))
        for m in B.TOK.finditer(x):
            q,r,z=B.resolve(fs,fs[p],m.group())
            if q in fs and r in fs[q].defs and (q,r)!=(p,n): use[(q,r)].add((p,n))
live={(p,n) for p in s for n in fs[p].defs if (p,n) not in tm}; ch=True
while ch:
    new={x for x in tm if x not in live and any(u in live for u in use[x])}; ch=bool(new); live|=new
dead=sorted((p[len(R):],n,fs[p].defs[n][2]-fs[p].defs[n][1]) for p,n in tm if (p,n) not in live)
open(sys.argv[1],'w',encoding='utf8').write(''.join(f'{p}\t{n}\t{b}\n' for p,n,b in dead)); print(len(tm),'templates',len(dead),'unused',sum(d[2] for d in dead),'bytes')
