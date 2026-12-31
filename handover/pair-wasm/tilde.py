import re,sys,glob
R='REPOS/bb-merge/pair-wasm/src/'
fs=[f.replace('\\','/') for d in ['Targets/Pair/**/*.bend','Targets/Pair/*.bend','Targets/Wasm/Model/**/*.bend','Targets/Spirv/Model/**/*.bend'] for f in glob.glob(R+d,recursive=True)]
for f in sorted(set(fs)):
    s=open(f,encoding='utf-8').read()
    for d in re.split(r'\n(?=def |type |law )',s):
        m=re.match(r'def ([\w.]+)\(',d)
        if not m: continue
        # params
        i=m.end()-1; dep=0
        for j in range(i,len(d)):
            if d[j] in '([{': dep+=1
            elif d[j] in ')]}':
                dep-=1
                if dep==0: break
        sig=d[i+1:j]; out=[];dep=0;st=0
        for k,c in enumerate(sig):
            if c in '([{': dep+=1
            elif c in ')]}': dep-=1
            elif c==',' and dep==0: out.append(sig[st:k]); st=k+1
        out.append(sig[st:])
        kind={}
        for p in out:
            q=re.match(r'\s*([~+-]?)([\w]+)\s*:',p)
            if q: kind[q[2]]=q[1] or '1'
        lam=set(re.findall(r'(?<![\w.])\+?(\w+) =>',d))|set(re.findall(r'\n\s+\+?(\w+)(?:: [^=\n]*)? = ',d))|set(v for c in re.findall(r'\n\s+case ([^\n]*):',d) for v in re.findall(r'(?<![\w.])([a-z]\w*)(?![\w.{])',c))|set(v for c in re.findall(r'\n\s+\(([^()\n]*(?:\([^()\n]*\))?[^()\n]*)\) = ',d) for v in re.findall(r'\w+',c))
        # each ~ argument up to its comma or close
        for q in re.finditer(r'~',d[j:]):
            a=j+q.end(); dep=0
            for k in range(a,len(d)):
                c=d[k]
                if c in '([{': dep+=1
                elif c in ')]}':
                    if dep==0: break
                    dep-=1
                elif c==',' and dep==0: break
            arg=d[a:k]
            own=set(re.findall(r'(\w+) =>',arg))
            bad=[v for v in set(re.findall(r'(?<![\w.{])([a-zA-Z]\w*)(?![\w.({])',arg)) if (v in kind and kind[v]!='~') and v not in own]
            bad+=[v for v in set(re.findall(r'(?<![\w.])([a-zA-Z]\w*)\(',arg)) if v in kind and kind[v]!='~' and v not in own]
            bad+=[v for v in set(re.findall(r'(?<![\w.])([a-zA-Z]\w*)(?![\w.])',arg)) if v in lam and v not in own and v not in kind]
            if bad: print(f[len(R):],m[1],'~'+arg[:80].replace('\n',' '),[(b,kind.get(b,'lam')) for b in sorted(set(bad))])

print('files',len(set(fs)),'tildes',sum(open(f,encoding='utf-8').read().count('~') for f in set(fs)))
