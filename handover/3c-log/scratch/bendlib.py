import re,os
import os as _os
ROOT=_os.environ.get('BROOT','WORKTREE/src')
TOK=re.compile(r'[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*')
IMP=re.compile(r'^import (\.\S+) as (\w+)\s*$')
HEAD=re.compile(r'^(def|type|law) ([A-Za-z_][\w.]*)')
def norm(p): return os.path.normpath(p).replace('\\','/')
class File:
    def __init__(s,path):
        s.path=norm(path); s.text=open(path,encoding='utf8',newline='').read(); s.parse()
    def parse(s):
        s.imports={}                      # alias -> abs path
        for l in s.text.split('\n'):
            m=IMP.match(l)
            if m: s.imports[m[2]]=norm(os.path.join(os.path.dirname(s.path),m[1]))
        s.defs={}                         # name -> (kind,start,end)
        cur=None; pos=0; lines=s.text.split('\n')
        for l in lines:
            m=HEAD.match(l)
            if m or (l and not l[0].isspace() and l[0]!=')'):
                if cur: s.defs[cur[0]]=(cur[1],cur[2],pos); cur=None
            if m: cur=(m[2],m[1],pos)
            pos+=len(l)+1
        if cur: s.defs[cur[0]]=(cur[1],cur[2],pos)
    def set(s,t): s.text=t; s.parse()
    def save(s): open(s.path,'w',encoding='utf8',newline='').write(s.text)
    def rel(s,target):
        r=os.path.relpath(target,os.path.dirname(s.path)).replace('\\','/')
        return r if r.startswith('.') else './'+r
    def need(s,target,prefer):
        target=norm(target)
        for a,p in s.imports.items():
            if p==target: return a
        used=set(s.imports)|set(TOK.findall(s.text))|{x.split('.')[0] for x in TOK.findall(s.text)}
        a=prefer; i=2
        while a in used: a=f'{prefer}{i}'; i+=1
        ls=s.text.split('\n'); k=max(i for i,l in enumerate(ls) if l.startswith('import '))
        ls.insert(k+1,f'import {s.rel(target)} as {a}'); s.set('\n'.join(ls)); return a
def load():
    r={}
    for d,_,fs in os.walk(ROOT):
        if 'solver_contract' in d: continue
        for f in fs:
            if f.endswith('.bend'):
                x=File(d+'/'+f); r[x.path]=x
    return r
def code_spans(text):
    """yield (start,end) of code outside comments, strings, imports"""
    pos=0
    for l in text.split('\n'):
        if not l.startswith('import '):
            h=None; q=False
            for i,c in enumerate(l):
                if c=='"': q=not q
                if c=='#' and not q: h=i; break
            yield pos,pos+(len(l) if h is None else h)
        pos+=len(l)+1
def tokens(f):
    for a,b in code_spans(f.text):
        for m in TOK.finditer(f.text,a,b): yield m
def resolve(files,f,t):
    """(path, name, isqual) of a token"""
    h,_,r=t.partition('.')
    if h in f.imports and r: return f.imports[h],r,True
    return f.path,t,False
def prune(f):
    """drop imports whose alias is not used"""
    used={m.group().split('.')[0] for m in tokens(f) if '.' in m.group()}
    ls=[l for l in f.text.split('\n') if not (IMP.match(l) and IMP.match(l)[2] not in used)]
    f.set('\n'.join(ls))
def close(text,i):
    """index after the bracket that closes the one at i"""
    o='([{<'; c=')]}>' ; st=[]; n=len(text); j=i
    while j<n:
        ch=text[j]
        if ch in '([{': st.append(ch)
        elif ch in ')]}':
            st.pop()
            if not st: return j+1
        j+=1
    raise Exception('unclosed')
def args(text,i):
    """arguments of the call whose ( is at i -> (list, end)"""
    e=close(text,i); body=text[i+1:e-1]; out=[]; d=0; k=0; a=0
    while k<len(body):
        ch=body[k]
        if ch in '([{': d+=1
        elif ch in ')]}': d-=1
        elif ch=='<' and k and (body[k-1].isalnum()): d+=1
        elif ch=='>' and body[k-1] not in '-=' : d-=1
        elif ch==',' and d==0: out.append(body[a:k].strip()); a=k+1
        k+=1
    last=body[a:].strip()
    if last: out.append(last)
    return out,e
