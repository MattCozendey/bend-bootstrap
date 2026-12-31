#!/usr/bin/env python3
# size-nums.py SRC MIN FILE..: in proofs, a number literal from MIN on becomes a call of its name in Shared/proofs/nums.bend.
# It leaves alone: laws and types, patterns, defs that the meaning of a law reaches (size-lawreach.txt), and other files. It can run again.
import sys,re,os
HERE=os.path.dirname(os.path.abspath(__file__))
src=sys.argv[1].rstrip("/\\"); MIN=int(sys.argv[2]); files=open(sys.argv[3][1:]).read().split() if sys.argv[3][0]=="@" else sys.argv[3:]; files=[f[4:] if f.startswith("src/") else f for f in files]
reach=set(open(os.path.join(HERE,'size-lawreach.txt')).read().split())
NUMS=src+'/Shared/proofs/nums.bend'
HEAD='''# shared: the names of the numbers in proofs
# =========================================
#
# The book that the kernel reads writes a number as that many nodes, and proofs repeat large ones.
# So each has a name, and the book has it once.

import Base
'''
LIT=re.compile(r"(?<![\w.'])(\d+)n(?![\w+'])")
TOP=re.compile(r'^(def|law|type|import|@|opaque)\b')
def split(l):
    # code, comment
    s=None
    i=0
    while i<len(l):
        c=l[i]
        if s:
            if c=='\\': i+=1
            elif c==s: s=None
        elif c=='"': s=c
        elif c=="'" and re.match(r"'(\\.[^']*|[^'\\])'",l[i:]): i+=len(re.match(r"'(\\.[^']*|[^'\\])'",l[i:])[0])-1
        elif c=='#': return l[:i],l[i:]
        i+=1
    return l,''
def pat_end(l):
    m=re.match(r'\s*case\b',l)
    if not m: return 0
    d=0
    for i in range(m.end(),len(l)):
        if l[i] in '{(<[': d+=1
        elif l[i] in '})>]': d-=1
        elif l[i]==':' and d==0: return i
    return len(l)
import importlib.util
s=importlib.util.spec_from_file_location('n',os.path.join(HERE,'size-names.py')); nn=importlib.util.module_from_spec(s); s.loader.exec_module(nn)
used=set()
for f in files:
    p=src+'/'+f
    if not nn.allowed('src/'+f): continue
    rel=os.path.relpath(p,src).replace(os.sep,'/')[:-5]
    enc=rel.replace('_','__').replace('/','_2f_')+'_3a_'
    t=open(p,encoding='utf8',newline='').read(); assert '\r' not in t
    ls=t.split('\n')
    al=dict((m[2],m[1]) for m in re.finditer(r'^import (\S+) as (\w+)',t,re.M))
    mine=next((a for a,q in al.items() if os.path.normpath(os.path.join(os.path.dirname(p),q))==os.path.normpath(NUMS)),None)
    name=mine or next(a for a in ('Nu','Nms','Lits','NumsK') if a not in al and not re.search(r'(?<![\w.])'+a+r'\.',t))
    n=0; skip=False; out=[]
    for l in ls:
        m=re.match(r'(?:opaque )?(def|law|type|import|fill)\b\s*([\w.]+)?',l)
        if m: skip=m[1]!='def' or enc+(m[2] or '').replace('_','__') in reach
        if skip or '"' in l and False: out.append(l); continue
        c,k=split(l); e=pat_end(c)
        def sub(r):
            global_v=int(r[1])
            if global_v<MIN: return r[0]
            used.add(global_v); sub.n+=1
            return f'{name}.n{global_v}()'
        sub.n=0
        # strings stay
        body=''.join(x if x.startswith('"') else LIT.sub(sub,x) for x in re.split(r'("(?:\\.|[^"\\])*")',c[e:]))
        n+=sub.n; out.append(c[:e]+body+k)
    if n and not mine:
        d=os.path.relpath(NUMS,os.path.dirname(p)).replace(os.sep,'/')
        if not d.startswith('.'): d='./'+d
        i=max(j for j,l in enumerate(out) if l.startswith('import '))
        out.insert(i+1,f'import {d} as {name}')
    if n: open(p,'w',encoding='utf8',newline='').write('\n'.join(out))
    print(n,rel,name)
have=set()
if os.path.exists(NUMS): have={int(x) for x in re.findall(r'^def n(\d+)\(',open(NUMS,encoding='utf8').read(),re.M)}
allv=sorted(have|used)
open(NUMS,'w',encoding='utf8',newline='').write(HEAD+''.join(f'\ndef n{v}() -> Nat:\n  {v}n\n' for v in allv))
print('names',len(allv))
