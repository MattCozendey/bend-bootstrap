import re,sys; sys.path.insert(0,'C:/Users/mathe/AppData/Local/Temp/claude/s/607709163098/scratchpad')
from golf2 import defs,matches,spl
def params(ch):
    i=ch.index('(')+1; d=1; j=i; out=[]; c=''
    while d:
        x=ch[j]; prev=ch[j-1]
        if x in '({[<': d+=1
        if x in ')}]' or (x=='>' and prev not in '-='): d-=1
        if d==0: break
        if x==',' and d==1: out.append(c.strip()); c=''
        else: c+=x
        j+=1
    out.append(c.strip()); return [p.split(':',1) for p in out], ch[j+1:]
def conv(n,ch):
    ls=ch.split('\n'); ms=list(matches(ls))
    if len(ms)!=1 or ms[0][1]!=2 or len(ms[0][2])!=1: return None
    i,ind,vs,arms,end=ms[0]; v=vs[0]; ps,rest=params(ch)
    ps=[(a.strip(),b.strip()) for a,b in ps]; ty=dict((a.lstrip('+-'),b) for a,b in ps)
    if ty.get(v)!='Nt.Wd' or 'e' not in ty: return None
    m=re.match(r'\{Nt\.Op\.calc\(Nt\.Op\.prim\{(.*)\}, (.+?), (.+?)\) == Some\{w\}',ty['e'])
    if not m: return None
    pr,A,B=m.groups()
    hit=[(p[0],'\n'.join(l.strip() for l in ls[a:b])) for p,a,b in arms if 'K.none.some(' not in '\n'.join(ls[a:b])]
    if len(hit)!=1: return ('hits',n,[h[0] for h in hit])
    h=re.match(r'Nt\.Wd\.(nat|u32|word)\{([^{}]*)\}$',hit[0][0])
    if not h: return ('hit',n,hit[0][0])
    k=h.group(1); xs=[x.strip().lstrip('+') for x in h.group(2).split(',')]
    g=rest.split('->',1)[1].split(':\n  match')[0].strip()
    hy=[a.lstrip('+') for a,b in ps if re.search(r'(?<![\w.])'+v+r'(?![\w.])',b)]
    if hy[-1]!='e': return ('hyps',n,hy)
    sub=lambda t: re.sub(r'(?<![\w.])'+v+r'(?![\w.])','v',t)
    P='v => '+' -> '.join(f'@+{a}: {sub(ty[a])}' for a in hy)+' -> '+g
    if re.search(r'(?<![\w.])'+v+r'(?![\w.])',g): return ('goal',n)
    miss={'nat':'c => ','u32':'c => ','word':'c => d => '}
    ot=[j for j in ('nat','u32','word') if j!=k]
    lam=' '.join(f'+{x} =>' for x in xs+hy)
    if A==v: call=f"Vw.one.{k}({v}, {B}, w, {pr}, {P},\n    "+', '.join(miss[j]+'b => {==}' for j in ot)
    else:
        a=re.match(r'Nt\.Wd\.(nat|u32)\{(\w+)\}$',A)
        if not a: return ('first',n,A)
        num='Nt.Number.nat{%s}'%a[2] if a[1]=='nat' else 'Nt.Number.u32{U32{%s}}'%a[2]
        call=f"Vw.two.{k}({v}, {num}, w, {pr}, {P},\n    {{==}}, "+', '.join(miss[j]+'{==}' for j in ot)
    head='\n'.join(ls[:i])
    return head+f"\n  {call},\n    {lam} {hit[0][1]}, e)({', '.join(hy)})"
for p in sys.argv[1:]:
    o=open(p,encoding='utf8',newline='').read(); out=[];i=0;c=0
    for n,a,b in defs(o):
        r=conv(n,o[a:b])
        if isinstance(r,str): out+=[o[i:a],r]; i=b; c+=1
        elif r: print('  left:',*r)
    s=''.join(out)+o[i:]
    # helpers that nobody names any more
    while True:
        dead=[(a,b,n) for n,a,b in defs(s) if re.search(r'\.no_\w+$',n) and len(re.findall(r'(?<![\w.])'+re.escape(n)+r'\(',s))==1]
        if not dead: break
        a,b,n=dead[0]; s=s[:a]+s[b:].lstrip('\n')
    if c and 'ops_view.bend' not in s:
        j=[m.end() for m in re.finditer(r'(?m)^import .*$',s)][-1]; s=s[:j]+'\nimport ./ops_view.bend as Vw'+s[j:]
    open(p,'w',encoding='utf8',newline='').write(s); print(p,c,'defs',o.count('\n'),'->',s.count('\n'))
