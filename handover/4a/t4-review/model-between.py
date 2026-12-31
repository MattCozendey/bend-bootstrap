# usage: model-between.py REPO: the defs between the 21 number defs with another text and the two runs: how many, which recurse, which take or pass a function
import re,sys,io,contextlib
from collections import Counter,defaultdict
g={'__name__':'x'}; sys.argv=['x',sys.argv[1],'HEAD']
with contextlib.redirect_stdout(io.StringIO()):
    try: exec(compile(open('model-compare.py',encoding='utf8').read(),'m','exec'),g)
    except SystemExit: pass
B,PROVEN=g['B'],g['PROVEN']; W,S=('src/Targets/Wasm/Model/impl.bend','Wasm.run_session'),('src/Targets/Spirv/Model/impl.bend','Spirv.run')
def head(i): return re.split(r':\n',B.raw(i),1)[0]
allb=set()
for run,root in (('WASM',W),('SPIR-V',S)):
    b=B.below(root); defs=[i for i in b if not B.raw(i).startswith('type')]
    calls={i:{B.owner(x) for l in B.lines(i) for x in l if isinstance(x,tuple)} for i in b}
    up=set(p for p in PROVEN if p in b); base=set(up)
    while True:
        n={i for i in defs if i not in up and calls[i]&up}
        if not n: break
        up|=n
    mid=up-base; allb|=mid
    text={i:B.raw(i) for i in mid}
    rec=set()
    for i in mid:
        body=text[i][len(head(i)):]; name=i[1]
        if any(x==i for l in B.lines(i)[head(i).count('\n')+1:] for x in l) : rec.add(i)
    takes={i for i in mid if '->' in head(i).rsplit(') ->',1)[0]}
    # an affected callee inside a lambda, or named without a call
    lam={i for i in mid if '=>' in text[i]}
    bare=set()
    for i in mid:
        for l in B.lines(i)[head(i).count('\n')+1:]:
            for k,x in enumerate(l):
                if isinstance(x,tuple) and B.owner(x) in up and (k+1>=len(l) or l[k+1]!='('): bare.add(i)
    print(run,'below',len(b),'| of the 21',len(base),'| between',len(mid),'| recurse',len(rec),'| take a function',len(takes),'| have a lambda or pass one',len(lam|bare),'| take or pass',len(takes|lam|bare),'| lines',sum(t.count('\n')+1 for t in text.values()))
    print('  by file',dict(Counter(i[0].split('/')[-1] for i in mid)))
    print('  recurse:',sorted(i[1] for i in rec)); print('  take a function:',sorted(i[1] for i in takes)); print('  biggest:',sorted(((t.count('\n')+1,i[1]) for i,t in text.items()),reverse=True)[:14])
    print('  shared only:',sorted(i[1] for i in mid if '/Model/' not in i[0]))
print('both together',len(allb))
print('--- lambdas that hold an affected def')
for run,root in (('WASM',W),('SPIR-V',S)):
    b=B.below(root); defs=[i for i in b if not B.raw(i).startswith('type')]
    calls={i:{B.owner(x) for l in B.lines(i) for x in l if isinstance(x,tuple)} for i in b}
    up=set(p for p in PROVEN if p in b); base=set(up)
    while True:
        n={i for i in defs if i not in up and calls[i]&up}
        if not n: break
        up|=n
    users=set(); takers=Counter()
    for i in up-base:
        toks=[x for l in B.lines(i) for x in l]
        st=[]; k=0   # stack of open brackets: (callee, does this argument hold a lambda)
        for k,x in enumerate(toks):
            if x in('(','{','['): st.append([toks[k-1] if k else None,False])
            elif x in(')','}',']') and st: st.pop()
            elif x==',' and st: st[-1][1]=False
            elif x=='=>' or (x=='>' and toks[k-1]=='='):
                if st: st[-1][1]=True
                if len(st)>1 and st[-1][0] in('~',None): st[-2][1]=True
            elif isinstance(x,tuple) and B.owner(x) in up:
                h=[s for s in st if s[1]]
                if h: users.add(i); takers[str(h[0][0][1] if isinstance(h[0][0],tuple) else h[0][0])]+=1
    print(run,'defs with an affected def inside a lambda',len(users),'| the callees that get the lambda',dict(takers)); print('  ',sorted(i[1] for i in users))
