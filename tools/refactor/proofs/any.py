import re,sys
S='C:/Users/mathe/AppData/Local/Temp/claude/s/607709163098/scratchpad'; sys.path.insert(0,S)
ARG=sys.argv[1:]; sys.argv=['x']
exec(open(S+'/view.py').read().split('for p in sys.argv')[0])
C=[('ptr',4),('ctor',1),('odd',1),('lab',1),('rfl',0),('opq',0),('nil',0),('nat',1),('word',2),('u32',1),('fun',1),('exp',1),('none',0),('hdr',2),('fwd',1),('adr',1),('num',1),('slot',2),('raw',1),('flat',2),('arr',4)]
def wrap(items,ind='    ',w=180):
    out=[];c=''
    for it in items:
        if c and len(c)+len(it)+2>w or '\n' in it: out.append(c); c=''
        c+=(' ' if c else '')+it+','
    out.append(c); return ('\n'+ind).join(o for o in out if o).rstrip(',')
def conv2(n,ch):
    ls=ch.split('\n'); ms=list(matches(ls))
    if not ms or ms[0][1]!=2 or len(ms[0][2])!=1: return None
    i,ind,vs,arms,end=ms[0]; v=vs[0]; ps,rest=params(ch)
    ps=[(a.strip(),b.strip()) for a,b in ps]; ty=dict((a.lstrip('+-'),b) for a,b in ps)
    if ty.get(v)!='Nt.Wd': return None
    if len(ms)!=1: return ('inner',n)
    isv=r'(?<![\w.])'+v+r'(?![\w.])'
    g=rest.split('->',1)[1].split(':\n  match')[0].strip()
    es=[a for a in ty if re.match(r'\{.* == Some\{\w+\} : Maybe<&2, .*>\}$',ty[a]) and re.search(isv,ty[a].split(' == Some')[0])]
    pre=ls[1:i]
    if any(l.strip() for l in pre): return ('pre',n)
    if len(es)!=1: return ('e',n,es) if any('K.none.some(' in l for l in ls) else None
    e=es[0]; F,w,A=re.match(r'\{(.*) == Some\{(\w+)\} : Maybe<&2, (.*)>\}$',ty[e]).groups()
    cs={}
    for p,a,b in arms:
        m=re.match(r'Nt\.Wd\.(\w+)\{(.*)\}$',p[0] if isinstance(p,(list,tuple)) else p); body='\n'.join(ls[a:b]); cs.setdefault(m[1],[]).append((m[2],body))
    hy=[a.lstrip('+-') for a,b in ps if a.lstrip('+-') not in (v,e) and re.search(isv,b)]
    minus=[a for a,b in ps if a.startswith('-') and a[1:] in hy]
    if minus: return ('erased',n,minus)
    V=next(c for c in 'vuzqk' if c not in ty)
    sub=lambda t: re.sub(isv,V,t)
    P=V+' => '+''.join(f'@+{a}: {sub(ty[a])} -> ' for a in hy)+sub(g)
    out=[]
    for c,k in C:
        L=cs.get(c)
        if not L: return ('missing',n,c)
        if all(b.strip().startswith('K.none.some(') for _,b in L): out.append('_ => '*k+'Vw.Miss{{==}}'); continue
        if len(L)>1: return ('split',n,c)
        f,b=L[0]
        xs=[x.strip().lstrip('+') for x in f.split(',')] if f.strip() else []
        if any(not re.match(r'\w+$',x) for x in xs): return ('nested',n,c,f)
        b=b.strip()
        if '\n' in b: b='\n'.join((x[2:] if x.startswith('  ') else x) for x in b.split('\n')); 
        one='\n' not in b
        out.append(''.join(f'+{x} => ' if x!='_' else '_ => ' for x in xs)+'Vw.Hit{'+''.join(f'+{x} => ' for x in [e]+hy)+(b if one else '\n      '+b)+'}')
    head='\n'.join(ls[:i])
    return head+f"\n  Vw.any({A}, {v}, {V} => {sub(F)}, {w}, {P}, {e},\n    {wrap(out)})"+(f"({', '.join(hy)})" if hy else '')
if __name__=='__main__':
  for p in ARG:
    o=open(p,encoding='utf8',newline='').read(); out=[];i=0;c=0
    for n,a,b in defs(o):
        r=conv2(n,o[a:b])
        if isinstance(r,str): out+=[o[i:a],r]; i=b; c+=1
        elif r: print('  left:',*r)
    s=''.join(out)+o[i:]
    if c and 'ops_view.bend' not in s:
        j=[m.end() for m in re.finditer(r'(?m)^import .*$',s)][-1]; s=s[:j]+'\nimport ./ops_view.bend as Vw'+s[j:]
    open(p,'w',encoding='utf8',newline='').write(s); print(p,c,'defs',o.count('\n'),'->',s.count('\n'),len(o),'->',len(s))
