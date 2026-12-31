# usage: settings.py REPO: each field of Tune.limits() and Tune.layout() for both targets, against the constants of main (44b0df73)
import re,subprocess,sys
R=sys.argv[1]; sh=lambda *a:subprocess.run(['git','-C',R,*a],capture_output=True).stdout.decode('utf8'); MAIN='44b0df73'
def tree(rev): return {f:sh('show',f'{rev}:{f}') for f in sh('ls-tree','-r','--name-only',rev,'src/Compiler','src/Targets').split('\n') if f.endswith('.bend') and '/proofs/' not in f and '/tests/' not in f and not f.endswith('proof.bend')}
O,N=tree(MAIN),tree('HEAD')
def defs(t):   # name -> (line, text) of each def of a file
    out={}; ls=t.split('\n'); cur=None
    for n,l in enumerate(ls,1):
        m=re.match(r'(?:def|type|law) ([\w.]+)',l)
        if m: cur=m[1]; out[cur]=(n,[l])
        elif cur and l and not l[0].isspace() and l[0] not in ')#': cur=None
        elif cur and not l.startswith('#'): out[cur][1].append(l)
    return out
OD={f:defs(t) for f,t in O.items()}; ND={f:defs(t) for f,t in N.items()}
sh_=N['src/Compiler/shared.bend']; T=dict(re.findall(r'^type (\w+) is Data:\n  \1\{(.*)\}',sh_,re.M))
fields={k:[x.split(':')[0].strip() for x in v.split(',')] for k,v in T.items()}; kinds=[x.split(':')[1].strip() for x in T['Limits'].split(',')]
def values(t): return [int(x) for x in re.findall(r'Count\.of\((\d+)\)',t[t.index('def limits'):t.index('def layout')])]
VW,VS=(values(N[f'src/Targets/{x}/tuning.bend']) for x in('Wasm','Spirv'))
paths=[]
for i,(f,k) in enumerate(zip(fields['Limits'],kinds)): paths+=[(i,j,f'{f}.{g}') for j,g in enumerate(fields[k])] if k in fields else [(i,None,f)]
assert len(paths)==len(VW)==len(VS),(len(paths),len(VW),len(VS))
acc={}
for f,ds in ND.items():
    for k,(n,ls) in ds.items():
        m=re.match(r'def [\w.]+\(\w+: Cfg\.Limits\) -> Cfg\.Count\(\):',ls[0])
        if not m: continue
        c=re.search(r'case Cfg\.Limits\{(.*)\}:',ls[2])[1]; d=0; ps=['']
        for ch in c:
            d+=(ch=='{')-(ch=='}')
            if ch==',' and d==0: ps.append('')
            else: ps[-1]+=ch
        i=next(i for i,p in enumerate(ps) if p.strip()!='_'); q=ps[i].strip(); j=[x.strip() for x in q[q.index('{')+1:-1].split(',')].index('n') if '{' in q else None
        assert ls[3].strip()=='n'; acc.setdefault((i,j),[]).append((f,k))
bad=0; rows=[]
for (i,j,name),w,s in zip(paths,VW,VS):
    hit=[]
    for f,k in acc.get((i,j),[]):
        short=f.split('/')[-2]
        if k in OD.get(f,{}) and re.match(r'def [\w.]+\(\) -> Nat:',OD[f][k][1][0]):   # a constant with the same name in main
            n,ls=OD[f][k]; v=re.fullmatch(r'\s*(?:(\d+)n|U32\.to_nat\((\d+)\))',ls[1]); hit.append((f,n+1,ls[1].strip(),bool(v) and int(v[1] or v[2])==w==s)); continue
        # else a number inside of the defs that now take the setting: main's def of the same name has it
        use=re.compile(r'(?:\b\w+\.)?'+re.escape(k)+r'\(limits\)'); got=[]
        for g,ds in ND.items():
            for u,(_,ls) in ds.items():
                if not any(use.search(l) for l in ls): continue
                b=re.sub(r'\.at$','',u)
                for z in dict.fromkeys((u,b)):
                    if z in OD.get(g,{}):
                        n0,l0=OD[g][z]
                        for x,l in enumerate(l0):
                            if re.search(rf'(?<![\w.]){w}n?(?!\w)',l.replace('Word(8n)','')): got.append((g,n0+x,l.strip(),w==s))
        hit+=list(dict.fromkeys(got))
    ok=bool(hit) and all(h[3] for h in hit); bad+=not ok
    rows.append((name,w,s,'same' if ok else 'NOT FOUND' if not hit else 'DIFFERENT',[f'{h[0]}:{h[1]}: {h[2]}' for h in hit],[k for _,k in acc.get((i,j),[])]))
print(f'{"field":18}{"WASM":>8}{"SPIR-V":>8}  main')
for n,w,s,v,h,a in rows: print(f'{n:18}{w:>8}{s:>8}  {v:10} read by {", ".join(a)}\n'+''.join(f'{"":36}{x[:170]}\n' for x in h[:3]),end='')
print(len(rows),'fields,',bad,'not the same number at a place of main')
