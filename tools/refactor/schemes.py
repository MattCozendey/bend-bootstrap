import re,os,collections,time
t0=time.time(); src={}
for d,ds,fs in os.walk('src'):
    ds[:]=[x for x in ds if x not in('target','node_modules','tests','bench','solver_contract')]
    for f in fs:
        if f.endswith('.bend'): p=os.path.join(d,f).replace('\\','/'); src[p]=open(p,encoding='utf8').read()
isproof=lambda p: bool(re.search(r'/proofs/|proof\.bend|proofs\.bend|/Theory/|spec\.bend|laws\.bend|/Load/tab',p))
D=[]
for p,s in src.items():
    s=re.sub(r'(?m)^\s*#.*\n','',s)
    for ch in re.split(r'(?m)^(?=def |type |import |law )',s):
        m=re.match(r'def ([\w.]+)\(',ch)
        if not m: continue
        i=m.end(); d=1
        while d and i<len(ch): d+=(ch[i] in '(')-(ch[i] in ')'); i+=1
        # the type ends at the first ':' at depth 0 that ends a line
        j=i; d=0
        while j<len(ch):
            c=ch[j]
            if c in '({[': d+=1
            elif c in ')}]': d-=1
            elif c==':' and d==0 and ch[j+1:j+2]=='\n': break
            j+=1
        D.append((p,m.group(1),ch[m.end():i-1],re.sub(r'\s+',' ',ch[i:j]).replace('-> ','',1).strip(),ch[j+1:]))
# recursion over one list
kinds=collections.defaultdict(list); ident=r'(?<![\w.])'
for p,n,ps,rt,b in D:
    if isproof(p) or rt.startswith('{'): continue
    nil=re.search(r'case ([^\n]*Nil\{\}[^\n]*):\s*\n\s+([^\n]+)',b); con=re.search(r'case ([^\n]*Con\{([^{}]*(?:\{[^{}]*\})?[^{}]*)\}[^\n]*):\s*\n((?:\s{6,}[^\n]+\n?)+)',b)
    if not nil or not con: continue
    body=re.sub(r'\s+',' ',con.group(3)).strip(); self_=ident+re.escape(n)+r'\('
    if not re.search(self_,body): continue
    base=nil.group(2).strip(); calls=len(re.findall(self_,body))
    if calls>1: k='several calls'
    elif re.match(self_,body): k='tail: threads state' if base not in('Nil{}','0n','False{}','True{}') else 'tail: search'
    elif re.match(r'Con\{.*'+self_,body) and base=='Nil{}': k='map'
    elif re.match(r'Con\{.*'+self_,body): k='map before r (accumulator)'
    elif re.match(r'(Nat\.add|Nat\.max|U32\.add|Bool\.and|Bool\.or|List\.append|List\.concat|U32\.max|1n\+)',body): k='fold with a joinable step: '+re.match(r'[\w.+]+',body).group(0)
    elif re.search(r'(&&|\|\|)\s*'+self_,body) or re.match(r'(Bool\.(all|any|then|pick))',body): k='all / any'
    else: k='fold right, own step'
    kinds[k].append((p,n,body))
tot=sum(map(len,kinds.values())); print(f'runtime defs that walk one list: {tot}')
for k,v in sorted(kinds.items(),key=lambda x:-len(x[1])): print(f'  {len(v):4}  {k:48}', ', '.join(x[1] for x in v[:7])[:120])
# laws by the shape of what they say
L=[]
for p,n,ps,rt,b in D:
    if rt.startswith('{') and ' == ' in rt: L.append((p,n,ps,rt,b.count('\n')))
print('\nequations proven:',len(L),' lines',sum(x[4] for x in L))
def shape(rt):
    ids={}; t=re.findall(r'[A-Za-z_][\w.]*|\d+n?|==|[^\s\w]',rt)
    return ' '.join(x if not re.match(r'[A-Za-z_]',x) or x in('True','False') else 'v%d'%ids.setdefault(x,len(ids)) for x in t)
G=collections.defaultdict(list)
for x in L: G[shape(x[3])].append(x)
hom=[x for x in L if re.search(r'(List\.append|List\.concat|\bappend|\bcat)\(',x[3].split(' == ')[0]) and re.match(r'\{[\w.]+\(',x[3]) and not re.match(r'\{(\w+\.)*(append|concat|cat)\(',x[3])]
same=collections.defaultdict(list)
for x in L:
    a=re.sub(r'(?<![\w])[A-Z][a-z]?\w?\.(?=[A-Za-z])','',x[3]); same[a+' <= '+re.sub(r'(?<![\w])[A-Z][a-z]?\w?\.(?=[A-Za-z])','',re.sub(r'(?<!\w)[+\-](?=\w)','',re.sub(r'\s+',' ',x[2])))].append(x)
dup=sorted([v for v in same.values() if len(v)>1],key=lambda v:-sum(x[4] for x in v[1:]))
print(f'the same statement, word for word but for the import names: {len(dup)} laws, {sum(len(v)-1 for v in dup)} extra copies, {sum(sum(y[4] for y in v[1:]) for v in dup)} lines')
for v in dup[:24]: print(f'  {len(v)}x {v[0][1][:26]:26} {v[0][3][:96]:96}', ', '.join(sorted({re.sub("src/|/proofs","",os.path.dirname(x[0])) for x in v}))[:90])
print(f'\nF(a ++ b) laws (F splits and joins): {len(hom)}, {sum(x[4] for x in hom)} lines')
for x in hom[:16]: print('  ',x[1][:26].ljust(26),x[3][:120],' ',x[0].replace('src/','')[:50])
print('\nsame shape, other defs:')
for k,v in sorted([g for g in G.items() if len(g[1])>5 and len(g[0])>40],key=lambda g:-sum(x[4] for x in g[1]))[:22]: print(f'  {len(v):3} laws {sum(x[4] for x in v):5} lines  {v[0][3][:110]:110} e.g. {v[0][1]}, {v[-1][1]}')
print(f'{time.time()-t0:.0f}s')
