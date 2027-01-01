import re,sys
S='C:/Users/mathe/AppData/Local/Temp/claude/s/607709163098/scratchpad'; sys.path.insert(0,S)
ARG2=sys.argv[1:]; sys.argv=['x']
exec(open(S+'/any.py').read().split("if __name__=='__main__'")[0])
D=[('ptr.ctor',5)]+[('ptr.pair',4)]+[('ptr.'+c,3) for c in ('con','fun','exp','frame')]+[('ctor',1),('odd',1),('lab',1),('rfl',0),('opq',0),('nil',0),('nat.0',0),('nat.1',1),('word.0',0),('word.1',3),('u32',1),('fun',1),('exp',1),('none',0),('hdr',2),('fwd',1),('adr',1),('num',1),('slot',2),('raw',1),('flat',2),('arr',4)]
def key(p):
    p=p.replace('+',''); m=re.match(r'Nt\.Wd\.(\w+)\{(.*)\}$',p); c,f=m[1],m[2]
    if c=='ptr':
        q=re.match(r'Nt\.Cell\.(\w+)\{(.*)\}, (\w+), (\w+), (\w+)$',f)
        if not q: return None
        i=[x.strip() for x in q[2].split(',')] if q[2] else []
        return 'ptr.'+q[1],i+[q[3],q[4],q[5]]
    if c=='nat': 
        if f=='0n': return 'nat.0',[]
        if f.startswith('1n'): return 'nat.1',[f[2:]]
        return 'nat',[f]
    if c=='word':
        if f.startswith('0n'): return 'word.0',[]
        q=re.match(r'1n(\w+), WCon\{(\w+), (\w+)\}$',f)
        return ('word.1',list(q.groups())) if q else ('word',[x.strip() for x in f.split(',')])
    return c,[x.strip() for x in f.split(',')] if f else []
def conv3(n,ch):
    ls=ch.split('\n'); ms=list(matches(ls))
    if not ms or ms[0][1]!=2 or len(ms[0][2])!=1 or len(ls)<50: return None
    i,ind,vs,arms,end=ms[0]; v=vs[0]; ps,rest=params(ch)
    ps=[(a.strip(),b.strip()) for a,b in ps]; ty=dict((a.lstrip('+-'),b) for a,b in ps)
    if ty.get(v)!='Nt.Wd': return None
    if len(ms)!=1 or any(l.strip() for l in ls[1:i]): return ('inner',n)
    isv=r'(?<![\w.])'+v+r'(?![\w.])'; g=rest.split('->',1)[1].split(':\n  match')[0].strip()
    es=[a for a in ty if re.match(r'\{.* == Some\{\w+\} : Maybe<&2, .*>\}$',ty[a]) and re.search(isv,ty[a].split(' == Some')[0])]
    if len(es)!=1: return ('e',n,es)
    e=es[0]; F,w,A=re.match(r'\{(.*) == Some\{(\w+)\} : Maybe<&2, (.*)>\}$',ty[e]).groups()
    gm=re.match(r'\{(.*) == '+w+r' : Bool\}$',g)
    hy=[a.lstrip('+-') for a,b in ps if a.lstrip('+-') not in (v,e) and re.search(isv,b)]
    if gm and len(hy)!=1: return ('hyps',n,hy)
    V=next(c for c in 'vuzqk' if c not in ty); sub=lambda t: re.sub(isv,V,t)
    cs={}
    for p,a,b in arms:
        k=key(p[0]); 
        if not k: return ('pat',n,p[0])
        cs.setdefault(k[0],[]).append((k[1],'\n'.join(ls[a:b])))
    out=[]
    for c,k in D:
        L=cs.get(c)
        if not L: return ('missing',n,c)
        miss,then,same=('Mute','Then','Same') if gm else ('Miss','Hit',None)
        bs=[b.strip() for _,b in L]
        if all(re.match(r'K\.none\.some\(.*, '+w+', '+e+r'\)$',b) for b in bs): out.append('_ => '*k+f'Vw.{miss}{{{{==}}}}'); continue
        if same and all(re.match(r'K\.some\.inj\(Bool, .*, '+w+', '+e+r'\)$',b) for b in bs): out.append('_ => '*k+'Vw.Same{{==}}'); continue
        if len(L)>1: return ('split',n,c)
        xs,b=L[0]; b=b.strip()
        if '\n' in b: b='\n'.join((x[2:] if x.startswith('  ') else x) for x in b.split('\n'))
        used=lambda x: x if re.search(r'(?<![\w.])'+x+r'(?![\w.])',b) else '_'
        lam=''.join((f'+{x} => ' if used(x)!='_' else '_ => ') for x in xs)
        hs=hy+[e] if gm else [e]+hy
        # o is matched in some arms: it is there once, so it has no +
        il=''.join((x if gm and x!=e else '+'+x)+' => ' for x in hs)
        out.append(lam+f'Vw.{then}{{'+il+('\n      ' if '\n' in b else '')+b+'}')
    head='\n'.join(ls[:i])
    if gm: return head+f"\n  Vw.says({v}, {V} => {sub(F)}, {V} => {sub(gm[1])}, {w}, {V} => {sub(ty[hy[0]])}, {hy[0]}, {e},\n    {wrap(out)})"
    P=f'{V} => '+''.join(f'@+{a}: {sub(ty[a])} -> ' for a in hy)+sub(g)
    return head+f"\n  Vw.cells({A}, {v}, {V} => {sub(F)}, {w}, {P}, {e},\n    {wrap(out)})"+(f"({', '.join(hy)})" if hy else '')
if __name__=='__main__':
  for p in ARG2:
    o=open(p,encoding='utf8',newline='').read(); out=[];i=0;c=0
    for n,a,b in defs(o):
        r=conv3(n,o[a:b])
        if isinstance(r,str): out+=[o[i:a],r]; i=b; c+=1
        elif r: print('  left:',*r)
    s=''.join(out)+o[i:]
    if c and 'ops_view.bend' not in s:
        j=[m.end() for m in re.finditer(r'(?m)^import .*$',s)][-1]; s=s[:j]+'\nimport ./ops_view.bend as Vw'+s[j:]
    open(p,'w',encoding='utf8',newline='').write(s); print(p,c,'defs',o.count('\n'),'->',s.count('\n'),len(o),'->',len(s))
