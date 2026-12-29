# drops match columns that no arm needs, at any depth. golf2.py list | golf2.py try MINLINES FILE...
import re,os,sys,itertools,subprocess,json,time,concurrent.futures as cf
S=os.path.dirname(os.path.abspath(__file__)); DEF=re.compile(r'(?m)^def ([\w.]+)\('); TOP=re.compile(r'\n(?=\S)'); VAR=re.compile(r'(?<![\w.])[a-z_]\w*(?![\w.{(])'); WORD=re.compile(r'(?<![\w.])[a-z_]\w*')
OWN=[r'src/Compiler/.*/proofs/',r'src/Compiler/proofs/',r'src/Theory/proofs/',r'src/Solver/Core/proofs/',r'src/Targets/Wasm/Link/proofs/(ops|sim|asks)_[^/]*$',r'src/Targets/Wasm/shared/proofs/',r'src/Targets/Spirv/Machine/proofs/']
def files():
    for d,ds,fs in os.walk('src'):
        ds[:]=[x for x in ds if x not in('target','node_modules','tests','bench','solver_contract')]
        for f in fs:
            p=os.path.join(d,f).replace('\\','/')
            if p.endswith('.bend') and any(re.match(o,p) for o in OWN): yield p
def spl(s):
    out=[];d=0;c=''
    for x in s:
        d+=(x in '({[')-(x in ')}]')
        if x==' ' and d==0:
            if c: out.append(c)
            c=''
        else: c+=x
    return out+([c] if c else [])
def defs(src):
    for m in DEF.finditer(src):
        e=TOP.search(src,m.end()); end=e.start() if e else len(src)
        yield m.group(1),m.start(),m.start()+len(src[m.start():end].rstrip())
def matches(ls):
    # (line, indent, vars, arms) of each match block; an arm: (pattern, first line, last line)
    for i,l in enumerate(ls):
        m=re.match(r'( +)match (.+):$',l)
        if not m: continue
        ind=len(m.group(1)); vs=spl(m.group(2)); arms=[]; j=i+1; ok=True
        while j<len(ls):
            q=len(ls[j])-len(ls[j].lstrip())
            if not ls[j].strip(): ok=False; break
            if q<=ind: break
            if q==ind+2 and ls[j].lstrip().startswith('case ') and ls[j].endswith(':'):
                p=spl(ls[j].strip()[5:-1])
                if len(p)!=len(vs): ok=False; break
                k=j+1
                while k<len(ls) and ls[k].strip() and len(ls[k])-len(ls[k].lstrip())>ind+2: k+=1
                arms.append((p,j+1,k)); j=k
            else: ok=False; break
        if ok and arms: yield i,ind,vs,arms,j
def variants(ch):
    ls=ch.split('\n'); out={}
    for i,ind,vs,arms,end in matches(ls):
        n=len(vs)
        if len(arms)<2 and n<2: continue
        A=[]
        for p,a,b in arms:
            body='\n'.join(ls[a:b]); use=[]; reps=[]
            for c,x in enumerate(p):
                e=re.sub(r'(?<![\w}])\+(?=[a-z_])','',x) if '{' in x or '+' in x else x
                y=body.replace(e,vs[c].lstrip('+')) if '{' in e and '_' not in re.findall(r'(?<![\w.])_(?!\w)',e) else body
                if y!=body: reps.append((c,e))
                use.append(bool(set(WORD.findall(y))&set(VAR.findall(x))))
            A.append((p,body,use,dict(reps)))
        free=[c for c in range(n) if not any(x[2][c] for x in A)]
        for k in range(len(free),0,-1):
            for cols in itertools.combinations(free,k):
                keep=[c for c in range(n) if c not in cols]; seen={}; ok=True
                for p,body,_,reps in A:
                    for c in cols:
                        if c in reps: body=body.replace(reps[c],vs[c].lstrip('+'))
                    q=tuple(p[c] for c in keep)
                    if seen.setdefault(q,body)!=body: ok=False; break
                if not ok or (len(seen)==len(A) and keep): continue
                if keep: new=[' '*ind+'match '+' '.join(vs[c] for c in keep)+':']+[x for q,b in seen.items() for x in (' '*(ind+2)+'case '+' '.join(q)+':',b)]
                else: new=[x[4:] for x in seen[()].split('\n')]
                t='\n'.join(ls[:i]+new+ls[end:]); out.setdefault(t,t.count('\n'))
            if len(out)>12: break
    base=len(ls)-1
    return [t for t,c in sorted(out.items(),key=lambda x:x[1]) if c<base][:8]
def chk(p,names):
    rx='^('+'|'.join(re.escape(n) for n in names)+')$' if len(names)<150 else ''
    c=f"cd /mnt/c/Users/mathe/source/repos/bend-bootstrap && CHK_TIMEOUT=240 CHK_MAXRSS=4500000 tools/bend-synth/chk.sh {p} '{rx}'"
    r=subprocess.run(['wsl','-e','bash','-c',c],capture_output=True,text=True,encoding='utf8',errors='replace').stdout
    return ('DONE ok=' in r and 'LOADFAIL' not in r), set(re.findall(r'==== FAIL (\S+)',r))|set(re.findall(r'^SLOW (\S+)',r,re.M)), r
def golf(p,least):
    o=open(p,encoding='utf8',newline='').read(); crlf='\r\n' in o; src=o.replace('\r\n','\n'); t0=time.time()
    P={}
    for n,a,b in defs(src):
        v=[x for x in variants(src[a:b]) if src[a:b].count('\n')-x.count('\n')>=least]
        if v: P.setdefault(n,[src[a:b],v,0,None])
    if not P: return p,0,0
    wr=lambda s: open(p,'w',encoding='utf8',newline='').write(s.replace('\n','\r\n') if crlf else s)
    def text(sel):
        out=[];i=0
        for n,a,b in defs(src):
            if n in sel and src[a:b]==P[n][0]: out+=[src[i:a],sel[n]]; i=b
        return ''.join(out)+src[i:]
    done={}; todo=set(P); rnd=0; bad=''
    while todo and rnd<8:
        rnd+=1; sel=dict(done); sel.update({n:P[n][1][P[n][2]] for n in todo}); wr(text(sel)); ok,fail,r=chk(p,todo)
        if not ok:
            # no verdict: the def in work is the culprit
            last=re.findall(r'^CHECK (\S+)',r,re.M); c=last[-1] if last else None
            if c in todo: P[c][2]=len(P[c][1]); todo.discard(c); continue
            bad=r[-300:]; break
        for n in list(todo):
            if n in fail:
                P[n][2]+=1
                if P[n][2]>=len(P[n][1]): todo.discard(n)
            else: done[n]=P[n][1][P[n][2]]; todo.discard(n)
    new=text(done); wr(new)
    if done:
        ok,fail,r=chk(p,set(done))
        if not ok or fail&set(done): wr(src); return p,0,-1,(r[-300:])
    return p,src.count('\n')-new.count('\n'),len(done),f'{time.time()-t0:.0f}s of {len(P)} {bad}'
if __name__=='__main__':
    if sys.argv[1]=='list':
        T=[]
        for p in files():
            s=open(p,encoding='utf8').read(); g=n=0
            for _,a,b in defs(s):
                v=variants(s[a:b])
                if v: g+=s[a:b].count('\n')-v[0].count('\n'); n+=1
            if n: T.append((g,n,p))
        T.sort(reverse=True); json.dump(T,open(S+'/golf.json','w'))
        print(len(T),'files',sum(t[1] for t in T),'defs; at most',sum(t[0] for t in T),'lines'); [print(*t) for t in T[:20]]
        a=sum(t[0] for t in T); c=0
        for i,t in enumerate(T):
            c+=t[0]
            if c>0.9*a: print('90% in',i+1,'files'); break
    else:
        with cf.ThreadPoolExecutor(int(os.environ.get('J','4'))) as ex:
            for r in cf.as_completed([ex.submit(golf,p,int(sys.argv[2])) for p in sys.argv[3:]]): print(*r.result(),flush=True)
