# columns of a match that no arm needs. golf.py list | golf.py try FILE...
import re,os,sys,itertools,subprocess,json
def spl(s):
    out=[];d=0;c=''
    for x in s:
        d+=(x in '({[<')-(x in ')}]>')
        if x==' ' and d==0:
            if c: out.append(c)
            c=''
        else: c+=x
    return out+([c] if c else [])
def cands(src):
    for m in re.finditer(r'(?m)^def ([\w.]+)\(',src):
        e=re.search(r'\n(?=\S)',src[m.end():]); end=m.end()+e.start() if e else len(src.rstrip('\n'))
        ch=src[m.start():end].rstrip()
        b=re.search(r':\n  match ([^\n]+):\n(?=    case )',ch)
        if not b or re.search(r'\n  \S',ch[b.end()-1:]) : continue
        vs=spl(b.group(1)); arms=[]; ok=True
        for a in re.split(r'(?m)^(?=    case )',ch[b.end():]):
            if not a: continue
            n=a.index('\n') if '\n' in a else len(a); h=a[:n]
            if not h.endswith(':'): ok=False; break
            p=spl(h[9:-1]); 
            if len(p)!=len(vs): ok=False; break
            arms.append((p,a[n+1:].rstrip('\n')))
        if not ok or len(arms)<2: continue
        yield m.group(1),m.start(),m.start()+len(ch),ch,b,vs,arms
def drop(ch,b,vs,arms,cols):
    keep=[i for i in range(len(vs)) if i not in cols]; seen={}; 
    for p,body in arms:
        for c in cols:
            for v in re.findall(r'(?<![\w.])[a-z]\w*(?![\w.{(])',p[c]):
                if re.search(r'(?<![\w.])'+v+r'(?![\w.])',body): return None
        k=tuple(p[i] for i in keep)
        if k in seen and seen[k]!=body: return None
        seen[k]=body
    if not keep: return ch[:b.start()]+':\n'+'\n'.join(l[4:] for l in arms[0][1].split('\n'))
    return ch[:b.start()]+':\n  match '+' '.join(vs[i] for i in keep)+':\n'+'\n'.join('    case '+' '.join(k)+':\n'+v for k,v in seen.items())
def variants(c):
    n,s,e,ch,b,vs,arms=c; r=[]
    for k in range(len(vs),0,-1):
        for cols in itertools.combinations(range(len(vs)),k):
            d=drop(ch,b,vs,arms,cols)
            if d and d.count('\n')<ch.count('\n'): r.append(d)
    return sorted(dict.fromkeys(r),key=lambda d:d.count('\n'))[:8]
if __name__=='__main__' and sys.argv[1]=='list':
    T=[]
    for d,ds,fs in os.walk('src'):
        ds[:]=[x for x in ds if x not in('target','node_modules','tests','bench','solver_contract')]
        for f in fs:
            p=os.path.join(d,f).replace('\\','/')
            if not p.endswith('.bend') or not re.search(r'/proofs/|proofs?\.bend|/Theory/|/Load/(tab|memo)',p): continue
            s=open(p,encoding='utf8',newline='').read().replace('\r\n','\n'); g=0;n=0
            for c in cands(s):
                v=variants(c)
                if v: g+=c[3].count('\n')-v[0].count('\n'); n+=1
            if n: T.append((g,n,p))
    T.sort(reverse=True); json.dump(T,open(os.path.dirname(os.path.abspath(__file__))+'/golf.json','w'))
    print(len(T),'files',sum(t[1] for t in T),'defs; at most',sum(t[0] for t in T),'lines'); [print(*t) for t in T[:25]]
    print('files that hold 90%:',next(i for i in range(len(T)) if sum(t[0] for t in T[:i+1])>0.9*sum(t[0] for t in T))+1)
