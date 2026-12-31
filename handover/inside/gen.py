import sys
exec(open('handover/inside/clo.py').read().split("if __name__")[0])
OUT='src/Targets/Spirv/Build/proofs/inside/'; UP='../../../../../'
os.makedirs(OUT,exist_ok=True)
def rel(f): # path of f from OUT
    return os.path.relpath(f,OUT)
def binders(t):
    o=set(re.findall(r'[(,\[{]\s*[+\-~]?([a-z]\w*)\s*:',t))|set(re.findall(r'(?m)^\s*[+\-]?([a-z]\w*)\s*=\s',t))|set(re.findall(r'[+\-]?\b([a-z]\w*)\s*=>',t))|set(re.findall(r'@[+\-]?([a-z]\w*)\s*:',t))
    for m in re.findall(r'(?m)^\s*case (.*):$',t): o|=set(re.findall(r'(?<![\w.])([a-z]\w*)(?![\w.{(])',m))
    for m in re.findall(r'(?m)^\s*(\(.*\))\s*=\s',t): o|=set(re.findall(r'(?<![\w.])[a-z]\w*(?![\w.{(])',m))
    return o
warn=[]
pat=re.compile(r'(?<![\w.])([A-Za-z_]\w*(?:\.\w+)*)')
total=0
for f in sorted({k[0] for k in use}):
    imp,d=defs[f]; names=[n for n in d if (f,n) in use and (f,n) not in HAND]
    if not names: continue
    used={}; body=[]
    for n in names:
        t=re.sub(r'(?m)[ \t]*#.*$','',d[n]); t=re.sub(r'\n\s*\n+','\n',t).rstrip()+'\n'
        assert t.startswith('def '),(f,n)
        loc=binders(t); out=[]; i=0
        for m in pat.finditer(t):
            w=m[1]; out.append(t[i:m.start()]); i=m.end(); h=w.split('.')[0]; r=w
            if m.start()==4: pass
            elif w in d and w not in loc:
                if (f,w) in HAND: raise Exception((n,w))
                if (f,w) in use: pass
                elif (f,w) in bad: raise Exception((n,w,'bad'))
                else: r='Own9.'+w; used['Own9']=f
            elif h in imp and '.' in w:
                g=imp[h]; x=w.split('.',1)[1]
                if (g,x) in use: r=h+'9.'+x; used[h+'9']=OUT+os.path.basename(g)
                elif (g,x) in bad: raise Exception((n,w,'bad'))
                elif x in defs[g][1]: used[h]=g
                else: warn.append((os.path.basename(f),n,w)); used[h]=g
            elif w in d: warn.append((os.path.basename(f),n,w,'shadow'))
            out.append(r)
        out.append(t[i:]); body.append(''.join(out))
    b=os.path.basename(f)
    s=f'# {b} of Compiler/Select/proofs, with Flow in one block all the time: Ends of sim_spec.bend here. Made by a script\n\nimport Base\n'
    for a,g in used.items(): 
        p=os.path.relpath(g,OUT); s+=f'import {p if p.startswith(".") else "./"+p} as {a}\n'
    s+='\n'+'\n'.join(body); total+=s.count('\n')
    open(OUT+b,'w').write(s)
print(total,warn)
