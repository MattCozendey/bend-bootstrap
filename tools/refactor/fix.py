# one pass of the search: types by skeleton (field types are holes, SELF stays), with what each costs. Prints what is new since the last pass
import re,os,sys,json,collections,time
t0=time.time(); S=os.path.dirname(os.path.abspath(__file__)); src={}
for d,ds,fs in os.walk('src'):
    ds[:]=[x for x in ds if x not in('target','node_modules','tests','bench','wast','solver_contract')]
    for f in fs:
        if f.endswith('.bend'): p=os.path.join(d,f).replace('\\','/'); src[p]=open(p,encoding='utf8').read()
isproof=lambda p: bool(re.search(r'/proofs/|proof\.bend|proofs\.bend|/Theory/|spec\.bend|laws\.bend|tab(_all)?\.bend',p))
def split(s):
    out=[];d=0;c=''
    for i,x in enumerate(s):
        if x in '<([{': d+=1
        if x in ')]}' or (x=='>' and s[i-1]!='-'): d-=1
        if x==',' and d==0: out.append(c.strip());c=''
        else: c+=x
    return out+([c.strip()] if c.strip() else [])
T=[]
for p,s in src.items():
    for m in re.finditer(r'^type ([\w.]+)(<[^\n]*>)?(\([^\n]*\))? is (\w+):\n((?:(?:  .*)?\n)+)',s+'\n',re.M):
        n=m.group(1); body=re.sub(r'#.*','',m.group(5)); cs=[]
        for c in re.finditer(r'^\s*([\w.]+)\{(.*?)\}\s*$',re.sub(r',\s*\n\s*',', ',body),re.M):
            fs=[re.sub(r'^[+\-~]?\w+\s*:\s*','',x) for x in split(c.group(2))]
            cs.append(tuple('S' if re.fullmatch(re.escape(n)+r'(<.*>)?',f) else ('['+('S' if re.search(r'(?<![\w.])'+re.escape(n)+r'\b(?!\.)',f) else '')+']' if f.startswith('List') else ('F' if '->' in f else '_')) for f in fs))
        if not cs: continue
        uses=len(re.findall(r'(?<![\w.])'+re.escape(n)+r'(?![\w])',s)); ops=len(re.findall(r'^def '+re.escape(n)+r'\.',s,re.M))
        T.append(dict(p=p,n=n,g=bool(m.group(2)),k=' | '.join(sorted('('+','.join(sorted(c))+')' for c in cs)),ops=ops,uses=uses,proof=isproof(p),rec=any('S' in ''.join(c) for c in cs),raw=body))
G=collections.defaultdict(list)
for t in T: G[t['k']].append(t)
score=lambda v: sum(3*x['ops']+x['uses'] for x in v)
rows=sorted([(k,v) for k,v in G.items() if len(v)>1 and k!='()'],key=lambda r:-(score(r[1])*(4 if r[1][0]['rec'] else 1)))
old=json.load(open(S+'/fix.json')) if os.path.exists(S+'/fix.json') else {}
json.dump({k:sorted(x['p']+':'+x['n'] for x in v) for k,v in rows},open(S+'/fix.json','w'))
print(f'{len(T)} types, {sum(not t["proof"] for t in T)} in runtime files; {len(rows)} skeletons shared by 2+; {time.time()-t0:.0f}s')
if old:
    ch=[k for k,v in rows if old.get(k)!=sorted(x['p']+':'+x['n'] for x in v)]+[k for k in old if k not in dict(rows)]
    print('changed since the last pass:',len(ch)); [print('  ',k) for k in ch[:20]]
for rec in (True,False):
    print('\n## '+('recursive' if rec else 'flat')+' skeletons')
    for k,v in [r for r in rows if r[1][0]['rec']==rec][:34 if rec else 26]:
        rt=[x for x in v if not x['proof']]
        print(f'{len(rt):2}+{len(v)-len(rt):<3} ops {sum(x["ops"] for x in v):4}  {k[:62]:62}', ', '.join(x['p'].replace('src/','').replace('/impl.bend','')+':'+x['n']+('<>' if x['g'] else '') for x in (rt+[x for x in v if x["proof"]])[:9]))
