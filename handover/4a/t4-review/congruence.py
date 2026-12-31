# usage: congruence.py REPO spirv|wasm OUT: writes a proof-only book: main's text of each def (44b0df73) that reaches one of the 21 number defs, with
# main's versions below it (main.<file>.<def>), and for each the lemma eq.<file>.<def>: it equals ours at all arguments. All other defs have the
# same text (model-compare.py), so ours stand for them. The number defs themselves: old-texts/num.bend
import re,sys
sys.argv_run,sys.argv_out=sys.argv[2],sys.argv[3]; sys.argv=sys.argv[:2]
from order import g,affected  # model-compare.py's reader of the two sides; it takes REPO from the command line
A,B,FILES,PROVEN,HOLD=g['A'],g['B'],g['FILES'],g['PROVEN'],set(g['HELPERS_OLD'])
run=sys.argv_run; OUT=sys.argv_out
NAMES=g['NAMES']['WASM' if run=='wasm' else 'SPIR-V']; ROOT=dict(g['RUNS'])['WASM' if run=='wasm' else 'SPIR-V']
AL={}
def alias(p):
    if p not in AL: AL[p]={'src/Shared/num/int.bend':'In','src/Shared/num/float.bend':'Fl','src/Shared/shared.bend':'Sd','src/Shared/f32.bend':'F32','src/Shared/bittree.bend':'Bt','src/Targets/shared/outcome.bend':'Oc'}.get(p) or 'M'+p.split('/')[-1][:-5].capitalize()
    return AL[p]
MODE=['eq']   # 'fn': the lemma of one def about its function parameters; then only these differ
def ours(i):
    if i[0]=='fn': return [i[1]]
    if MODE[0]=='fn' and i in SET: return ['main.'+key(i)]
    if i in HOLD: return ['Num.old.'+i[1]]
    r=NAMES.get(i) or (FILES[i[0]],i[1]); return [alias(r[0])+'.'+r[1],*r[2:]]
AFF=affected(A,ROOT,[p for p in PROVEN]); SET=set(AFF)
key=lambda i:alias(FILES[i[0]])+'.'+i[1]
isq=lambda x:isinstance(x,tuple)
callee=lambda x:isq(x) and (x[0]=='fn' or MODE[0]=='eq' and x in SET)
# --- trees of tokens
flat=lambda ls:[x for l in ls for x in l+[' ']]
OPEN,CLOSE='([{',')]}'
def close(t,k):
    d=0
    for j in range(k,len(t)):
        if t[j] in OPEN if isinstance(t[j],str) and len(t[j])==1 else False: d+=1
        elif isinstance(t[j],str) and len(t[j])==1 and t[j] in CLOSE:
            d-=1
            if d==0: return j
    raise Exception('open bracket '+str(t[k:k+20]))
def split(t,sep=','):
    out=[[]]; d=0; a=0
    for k,x in enumerate(t):
        c=x if isinstance(x,str) and len(x)==1 else ''
        if c and c in OPEN: d+=1
        elif c and c in CLOSE: d-=1
        elif c=='<' and k and t[k-1]!=' ': a+=1
        elif c=='>' and a and t[k-1] not in('=','-'): a-=1
        if (c==sep or sep==' ' and isinstance(x,str) and x.isspace()) and d==0 and a==0: out.append([])
        else: out[-1].append(x)
    return [strip(x) for x in out if strip(x)]
def strip(t):
    a,b=0,len(t)
    while a<b and isinstance(t[a],str) and t[a].isspace(): a+=1
    while b>a and isinstance(t[b-1],str) and t[b-1].isspace(): b-=1
    return t[a:b]
def show(t,own=None):   # own: how to write an affected callee
    o=''
    for x in t: o+=(own(x) if own and callee(x) else ''.join(ours(x))) if isq(x) else (' ' if x.isspace() else x)
    return re.sub(r' +',' ',o).strip()
main_=lambda x:x[1] if x[0]=='fn' else 'main.'+key(x)
N=[0]
def fresh(p='v'): N[0]+=1; return f'{p}{N[0]}'
ident=lambda x:isinstance(x,str) and re.fullmatch(r'[a-z_]\w*',x)
def subst(t,env):   # env: variable -> tokens; lambda binders get new names
    out=[]; k=0; t=list(t)
    while k<len(t):
        x=t[k]
        if ident(x) or isinstance(x,str) and x in env:
            j=k+1
            while j<len(t) and t[j]==' ': j+=1
            if t[j:j+2]==['=','>']:
                d=0; e=j+2
                while e<len(t):
                    c=t[e] if isinstance(t[e],str) and len(t[e])==1 else ''
                    if c and c in OPEN: d+=1
                    elif c and c in CLOSE:
                        if d==0: break
                        d-=1
                    elif c==',' and d==0: break
                    e+=1
                n=fresh('x'); 
                if out and out[-1]=='+': out.pop()
                out+=['+',n,' ','=','>']+subst(t[j+2:e],{**env,x:[n]}); k=e; continue
            if x in env and not(k+1<len(t) and t[k+1]==':' ): out+=env[x]; k+=1; continue
        out.append(x); k+=1
    return out
# --- defs
def parse(i):
    ls=A.lines(i); t=[]; n=0
    for n,l in enumerate(ls):
        t+=l+[' ']
        if l and l[-1]==':': break
    k=t.index('('); e=close(t,k); ps=[]
    for p in split(t[k+1:e]):
        q=p[0] if p[0] in('+','-','~') else ''; p=strip(p[1:]) if q else p
        ps.append((q,p[0],strip(p[p.index(':')+1:])))
    r=strip(t[e+1:]); assert r[:2]==['-','>'],r; r=strip(r[2:]); assert r[-1]==':'
    return ps,strip(r[:-1]),block(ls[n+1:]),ls,n
def ind(l): return len(l[0]) if isinstance(l[0],str) and l[0].isspace() else 0
def block(ls):
    l=strip(ls[0]); d=ind(ls[0])
    if l[0]=='match':
        rows=[]; k=1
        while k<len(ls):
            assert ind(ls[k])==d+2,show(ls[k]); c=strip(ls[k]); assert c[0]=='case'
            e=next(j for j in range(len(c)) if c[j]==':' and depth(c,j)==0); body=strip(c[e+1:]); j=k+1
            while j<len(ls) and ind(ls[j])>d+2: j+=1
            rows.append((split(c[1:e],' '),block([[' '*(d+4)]+body]) if body else block(ls[k+1:j]))); k=j
        return ('match',split(l[1:-1],' '),rows)
    if len(ls)>1 and l[0]=='(' and depth(l,len(l))==0 and strip(l[close(l,0)+1:])[:1]==['='] and strip(l[close(l,0)+1:])[1:2]!=['>']:
        z=close(l,0); return ('match',[strip(strip(l[z+1:])[1:])],[([l[:z+1]],block(ls[1:]))])
    q=l[1:] if l[0]=='+' else l
    if len(ls)>1 and ident(q[0]) and strip(q[1:])[:1]==[':'] and any(x=='=' and depth(q,k)==0 and q[k+1]!='>' for k,x in enumerate(q)):   # a type at the let
        k=next(k for k,x in enumerate(q) if x=='=' and depth(q,k)==0 and q[k+1]!='>'); return ('let',q[0],strip(q[k+1:]),block(ls[1:]))
    if len(ls)>1 and l[0]=='+' and strip(l[2:])[0]=='=':
        j=1
        while j<len(ls) and ind(ls[j])>d: j+=1
        return ('let',l[1],strip(strip(flat([l]+ls[1:j])[2:])[1:]),block(ls[j:]))
    return ('leaf',strip(flat(ls)))
def depth(t,k): return sum((x in OPEN)-(x in CLOSE) for x in t[:k] if isinstance(x,str) and len(x)==1)
# --- patterns: ('var',name) | ('con',head,[pats])
BASE={'Nil':[('Nil',0),('Con',2)],'Con':[('Nil',0),('Con',2)],'None':[('None',0),('Some',1)],'Some':[('None',0),('Some',1)],'True':[('True',0),('False',0)],'False':[('True',0),('False',0)],
 'Tuple':[('Tuple',2)],'WNil':[('WNil',0)],'WCon':[('WCon',2)],'0n':[('0n',0),('1n+',1)],'1n+':[('0n',0),('1n+',1)],'LT':[('LT',0),('EQ',0),('GT',0)],'EQ':[('LT',0),('EQ',0),('GT',0)],'GT':[('LT',0),('EQ',0),('GT',0)],'U32':[('U32',1)]}
def pat(t):
    t=strip(t)
    if t[0]=='+' : return pat(t[1:])
    if t[0]=='(': return ('con','Tuple',[pat(x) for x in split(t[1:-1])])
    if t[0]=='0n': return ('con','0n',[])
    if t[0]=='1n' and len(t)>1: return ('con','1n+',[pat([x for x in t[1:] if x!='+'])])
    if len(t)>1 and t[1]=='{': return ('con',t[0],[pat(x) for x in split(t[2:-1])])
    w=''.join(x for x in t if isinstance(x,str))
    if re.fullmatch(r'\d+n',w):
        p=('con','0n',[])
        for _ in range(int(w[:-1])): p=('con','1n+',[p])
        return p
    m=re.fullmatch(r'(\d+)n\+(\w+)',w)
    if m:
        p=('var',m[2])
        for _ in range(int(m[1])): p=('con','1n+',[p])
        return p
    if re.fullmatch(r'\d+',w):
        p=('con','WNil',[])
        for k in reversed(range(32)): p=('con','WCon',[('con','True' if int(w)>>k&1 else 'False',[]),p])
        return ('con','U32',[p])
    assert len(t)==1 and ident(t[0]),t; return ('var',t[0])
def cons(h):
    if not isq(h): return BASE[h]
    o=A.owner(h); t=strip(flat(A.lines(o)[1:])); out=[]   # a constructor can run over lines
    while t:
        e=close(t,1); out.append((t[0],len(split(t[2:e])))); t=strip(t[e+1:])
    return out
def con(h,vs): return ['0n'] if h=='0n' else ['1n','+']+vs[0] if h=='1n+' else [h,'{']+sum([v+[',',' '] for v in vs],[])[:-2 if vs else None]+['}']
# --- proofs. env: variable of the def -> tokens over the lemma's variables; shape: lemma variable -> (con, [variables]) once it is split
def val(v,shape):
    if v in shape: h,vs=shape[v]; return con(h,[val(x,shape) for x in vs])
    return [v]
def run_match(p,v,shape,env):   # True, False, or the variables to split, each with the pattern's head
    if p[0]=='var':
        if p[1]!='_': env[p[1]]=v
        return True
    if v not in shape: return {v:p[1]}
    h,vs=shape[v]
    if h!=p[1]: return False
    return both([run_match(q,x,shape,env) for q,x in zip(p[2],vs)])
def both(rs):
    if any(r is False for r in rs): return False
    out={}
    for r in rs:
        if r is not True: out.update(r)
    return out or True
POS={}   # the place of a binder: fields stand where their value stood
CASES=[0]
WIDE={('src/Spirv/shared/value.bend','Val.apply')}   # its match looks at the list in the row of CompositeConstruct also, which does not need it
def prove(node,env,shape,goal,d,own):
    pad='  '*d
    if node[0]=='let': return prove(node[3],{**env,node[1]:('tok',['(']+subst(node[2],toks(env,shape))+[')'] if len(node[2])>1 else subst(node[2],toks(env,shape)))},shape,goal,d,own)
    if node[0]=='match':
        vs=[]
        for s in node[1]:
            assert len(s)==1 and ident(s[0]) and s[0] in env,('scrutinee',show(s)); v=env[s[0]]
            if isinstance(v,tuple):
                assert len(v[1])==1,v; v=v[1][0]
            vs.append(v)
        need={}; first=None
        for ps,body in node[2]:
            e=dict(env); res=both([run_match(pat(x),v,shape,e) for x,v in zip(ps,vs)])
            if res is False: continue
            if res is True:
                if first is None: first=(body,e)
                if need or i not in WIDE: break
                continue
            for v,h in res.items(): need.setdefault(v,h)
        if need:
            # a binder is matched only before the later ones, so the first one goes first
            v=min(need,key=lambda x:POS[x]); o=f'{pad}match {v}:\n'
            for c,n in cons(need[v]):
                ws=[fresh() for _ in range(n)]
                for q,w in enumerate(ws): POS[w]=POS[v]+(q,)
                o+=f'{pad}  case {show(con(c,[["+",w] for w in ws]))}:\n'+prove(node,env,{**shape,v:(c,ws)},goal,d+2,own)
            return o
        if first: return prove(first[0],first[1],shape,goal,d,own)
        raise Exception('no row left')
    CASES[0]+=1
    e=subst(node[1],toks(env,shape)); r=subst(goal,toks(env,shape))
    return pad+term(e,show(r),own)+'\n'
def toks(env,shape): return {k:(v[1] if isinstance(v,tuple) else val(v,shape)) for k,v in env.items()}
def arrows(t):   # a function type: its arguments and its result
    out=[]; t=strip(t)
    while t and t[0]=='(' and close(t,0)==len(t)-1 and any(t[k:k+2]==['-','>'] for k in range(len(t))): t=strip(t[1:-1])
    while True:
        d=0; j=None
        for k,x in enumerate(t):
            c=x if isinstance(x,str) and len(x)==1 else ''
            if c and c in OPEN: d+=1
            elif c and c in CLOSE: d-=1
            elif d==0 and t[k:k+2]==['-','>']: j=k; break
        if j is None: return out,t
        a=strip(t[:j]); n=None
        if a[0]=='@': a=strip(a[1:]); a=a[1:] if a[0] in('+','-') else a; n=a[0]; a=strip(a[a.index(':')+1:])
        out.append((n,a)); t=strip(t[j+2:])
def lam(t):   # a function that is given: its binders and its body; a bare name has none
    t=strip(t); t=strip(t[1:]) if t[0] in('~','+') and t[1:2]!=[] and not ident(t[1]) else t; bs=[]
    while t[0]=='(' and close(t,0)==len(t)-1: t=strip(t[1:-1])
    while True:
        u=t[1:] if t[0]=='+' else t
        if ident(u[0]) and strip(u[1:])[:2]==['=','>']: bs.append(u[0]); t=strip(strip(u[1:])[2:])
        else: return bs,t
plain=lambda t:'->' not in show(t) and ' & ' not in show(t)
tk=lambda x:[y for y in re.split(r'([A-Za-z_][\w.]*|\W)',x) if y]
BASEFN={'Maybe.bind':[('','u',tk('U')),('-','A',tk('Data')),('-','B',tk('Data')),('','m',tk('Maybe<&2, A>')),('','f',tk('A -> Maybe<&2, B>'))],
 'Maybe.map':[('','u',tk('U')),('-','A',tk('Data')),('-','B',tk('Data')),('','f',tk('A -> B')),('','m',tk('Maybe<&2, A>'))]}
WANT={}   # the defs that get a function with a difference: each needs its lemma fn.*
def sig_of(x): return BASEFN.get(x) if isinstance(x,str) else (parse(x)[0] if A.raw(x).startswith('def') else None) if isq(x) and x[0]!='fn' else None
def spans(cur,k):
    z=close(cur,k); pos=[]; st=k+1; d=0; a=0
    for j in range(k+1,z+1):
        c=cur[j] if isinstance(cur[j],str) and len(cur[j])==1 else ''
        if j==z or c==',' and d==0 and a==0: pos.append((st,j)); st=j+1
        elif c and c in OPEN: d+=1
        elif c and c in CLOSE: d-=1
        elif c=='<' and cur[j-1]!=' ': a+=1
        elif c=='>' and a and cur[j-1] not in('=','-'): a-=1
    return pos,z
def term(e,r,own):
    old=show(e,main_); cur=list(e); o=''; k=0; n=0; mark=[False]*len(cur)   # True: already main's
    def text(a,b): return ''.join(((main_(x) if m else own(x)) if callee(x) else ''.join(ours(x))) if isq(x) else (' ' if x.isspace() else x) for x,m in zip(cur[a:b],mark[a:b]))
    while k<len(cur):
        x=cur[k]; call=k+1<len(cur) and cur[k+1]=='('
        if callee(x) and not mark[k] and call:
            z=close(cur,k+1); args=text(k+1,z+1); hole=text(0,k)+'_'+text(z+1,len(cur))
            o+=f'%{lemma(x,own)}{args} : {{{old} == {hole} : {r}}}; '; mark[k]=True; n+=1
        if call and (isinstance(x,str) and x in BASEFN or isq(x) and x[0]!='fn'):
            pos,z=spans(cur,k+1); un=[any(callee(y) and not m for y,m in zip(cur[a:b],mark[a:b])) for a,b in pos]
            ps=sig_of(x) if any(un) else None
            if ps and len(ps)==len(pos):
                fs=[q for q,(_,_,t) in enumerate(ps) if arrows(t)[0]]
                if any(un[q] for q in fs):
                    env={p[1]:strip([y for y in cur[a:b]]) for p,(a,b) in zip(ps,pos)}; env={v:(t[1:] if t and t[0] in('~','+') else t) for v,t in env.items()}
                    args=[]; hs=[]; name=('fn.'+('main.' if x in SET else '')+key(x)) if isq(x) else 'fn.'+x; WANT.setdefault(x)
                    for q,(p,(a,b)) in enumerate(zip(ps,pos)):
                        cs=text(a,b).strip()
                        if q not in fs:
                            if not(isinstance(x,str) and q==0): args.append(cs)
                            continue
                        args+=[show(cur[a:b],main_) if un[q] else cs,cs]; ins,res=arrows(subst(p[2],env)); bs,body=lam(cur[a:b]); ren={}
                        for j in range(len(bs),len(ins)):
                            w=fresh('x'); bs.append(w); body=body+(['(',w,')'] if body[-1]!=')' or j==0 else [])
                            if j and body[-3:]==['(',w,')'] : pass
                            elif j: body=body[:-1]+[',',' ',w,')']
                        for (nm,_),w in zip(ins,bs):
                            if nm: ren[nm]=[w]
                        pr=term(body,show(subst(res,ren),own),own) if un[q] else '{==}'
                        call_=[] if not body or not isq(body[0]) or body[0][0]!='fn' else [body[0],'(']+sum([[w,',',' '] for w in bs],[])[:-2]+[')']
                        if un[q] and body==call_:   # the parameter itself is given on: so is its premise
                            if p[0]=='~': args.append('~'+body[0][3])
                            else: hs.append(body[0][3])
                            continue
                        if p[0]=='~': pr=f'{{{pr} : {{{show(body,main_)} == {show(body,own)} : {show(subst(res,ren),own)}}}}}'
                        pr=' => '.join([('+' if plain(t) else '')+w for (_,t),w in zip(ins,bs)]+[pr])
                        # the premise about a ~ parameter is one too: it can be used more than once
                        if p[0]=='~': args.append(f'~({pr})')
                        else: hs.append(pr)
                    hole=text(0,k)+'_'+text(z+1,len(cur))
                    o+=f'%{name}({", ".join(args+hs)}) : {{{old} == {hole} : {r}}}; '; n+=1
                    for q in fs:
                        for j in range(*pos[q]): mark[j]=True
        k+=1
    left=[x for x,m in zip(cur,mark) if callee(x) and not m]; assert not left,('left',show(e)[:200],left)
    return f'({o}{{==}})' if n else '{==}'
def lemma(x,own): return x[3] if x[0]=='fn' else ('step.' if own(x).startswith('Num.') else 'eq.')+key(x)
# --- the book
old,prf=[],[]; stat=[]
bad=[]
def write(i):
    ps,r,body,ls,n=parse(i); C0=CASES[0]
    h=show(flat(ls[:n+1]),main_).replace('def '+''.join(ours(i))+'(','def '+main_(i)+'(',1).replace('def '+i[1]+'(','def '+main_(i)+'(',1)
    old.append(h+'\n'+'\n'.join((' '*ind(l))+show(l,main_) for l in ls[n+1:]))
    env={}; shape={}; sig=[]; args=[]; PAIRS=[]
    for q,name,t in ps:
        v=fresh('a'); ty=show(subst(t,toks(env,shape)),lambda x:''.join(ours(x))); pair=' & ' in ty and not arrows(t)[0]; sig.append(f'{q if q in("-","~") else "-" if arrows(t)[0] else "" if pair else "+"}{v}: {ty}'); PAIRS+=[v] if pair else []; args.append(('~' if q=='~' else '')+v); env[name]=v; POS[v]=(len(POS)+10**6,)
    num=i in PROVEN; own=(lambda x:'Num.old.'+x[1] if x==i else ''.join(ours(x))) if num else (lambda x:''.join(ours(x)))
    R=show(subst(r,toks(env,shape))); al=', '.join(args)
    def head(name,a,b): return f'def {name}({", ".join(sig)}) -> {{{a}({al}) == {b}({al}) : {R}}}:\n'
    if num:
        prf.append(head('step.'+key(i),main_(i),'Num.old.'+i[1])+prove(body,env,shape,r,1,own))
        o=''; d=1; al2=al
        for v in PAIRS:
            x,y=fresh(),fresh(); o+=f"{'  '*d}match {v}:\n{'  '*d}  case (+{x}, +{y}):\n"; d+=2; al2=re.sub(rf'\b{v}\b',f'({x}, {y})',al2)
        prf.append(head('eq.'+key(i),main_(i),''.join(ours(i)))+o+f'{"  "*d}Equal.trans({R}, {main_(i)}({al2}), Num.old.{i[1]}({al2}), {"".join(ours(i))}({al2}), step.{key(i)}({al2}), Num.{i[1]}({al2}))\n')
    else: prf.append(head('eq.'+key(i),main_(i),''.join(ours(i)))+prove(body,env,shape,r,1,own))
    stat.append((CASES[0]-C0,key(i)))
for i in AFF:
    try: write(i)
    except Exception as e: bad.append((key(i),type(e).__name__,str(e)[:300]))
def write_fn(i):
    ps,r,body,ls,n=parse(i); MODE[0]='fn'; env={}; shape={}; sig=[]; hs=[]; a1=[]; a2=[]; nm=('main.' if i in SET else '')+key(i); C=''.join(ours(i))
    for q,name,t in ps:
        v=fresh('a'); t=subst(t,toks(env,shape)); ty=show(t); ins,res=arrows(t); e='~' if q=='~' else ''
        if not ins: env[name]=v; POS[v]=(len(POS)+10**6,); sig.append(f'{q if q in("-","~") else "+" if plain(t) else ""}{v}: {ty}'); a1.append(e+v); a2.append(e+v); continue
        g_,h=fresh('g'),fresh('h'); env[name]=('tok',[('fn',v,g_,h)]); sig+=[f'{e or "-"}{v}: {ty}',f'{e or "-"}{g_}: {ty}']; a1.append(e+v); a2.append(e+g_); bs=[]; ren={}
        for nn,t2 in ins:
            w=fresh('x'); bs.append(f'@{"+" if plain(t2) else ""}{w}: {show(subst(t2,ren))} -> ')
            if nn: ren[nn]=[w]
        ws=', '.join(re.match(r'@\+?(\w+)',b)[1] for b in bs); (sig if e else hs).append(f'{e}{h}: {"".join(bs)}{{{v}({ws}) == {g_}({ws}) : {show(subst(res,ren))}}}')
    R=subst(r,toks(env,shape)); own=lambda x:x[2] if x[0]=='fn' else ''.join(ours(x))
    out=f'def fn.{nm}({", ".join(sig+hs)}) -> {{{C}({", ".join(a1)}) == {C}({", ".join(a2)}) : {show(R)}}}:\n'+prove(body,env,shape,r,1,own)
    MODE[0]='eq'; return out
FNS=[]; done=set()
while any(x not in done for x in WANT):
    x=next(x for x in WANT if x not in done); done.add(x)
    if isinstance(x,str): continue
    try: FNS.append((x,write_fn(x)))
    except Exception as e: MODE[0]='eq'; bad.append(('fn.'+key(x),type(e).__name__,str(e)[:300]))
KIT='''# equal functions in, equal result out: equal at each argument
def fn.Maybe.bind(-A: Data, -B: Data, m: Maybe<&2, A>, -f: A -> Maybe<&2, B>, -g: A -> Maybe<&2, B>, h: @+x: A -> {f(x) == g(x) : Maybe<&2, B>}) ->
  {Maybe.bind(&2, A, B, m, f) == Maybe.bind(&2, A, B, m, g) : Maybe<&2, B>}:
  match m:
    case None{}: {==}
    case Some{+x}: h(x)

def fn.Maybe.map(-A: Data, -B: Data, -f: A -> B, -g: A -> B, m: Maybe<&2, A>, h: @+x: A -> {f(x) == g(x) : B}) ->
  {Maybe.map(&2, A, B, f, m) == Maybe.map(&2, A, B, g, m) : Maybe<&2, B>}:
  match m:
    case None{}: {==}
    case Some{+x}: Equal.cong(B, Maybe<&2, B>, y => Some{y}, f(x), g(x), h(x))
'''
def order_fns():   # a lemma after those that it uses
    t={re.match(r'def (\S+?)\(',x)[1]:x for _,x in FNS}; out=[]; seen=set()
    def go(n):
        if n in seen: return
        seen.add(n); [go(m) for m in re.findall(r'%(fn\.[\w.]+)\(',t[n]) if m in t]; out.append(t[n])
    [go(n) for n in t]; return out
text='\n\n'.join(old)+'\n\n'+KIT+'\n'+'\n'.join(order_fns())+'\n'+'\n'.join(prf)
imp='import Base\nimport ./num.bend as Num\n'+''.join(f'import ../../../{p} as {a}\n' for p,a in AL.items() if a+'.' in text)
open(OUT,'w',encoding='utf8',newline='\n').write(imp+'\n# Written by t4-review/congruence.py. '+f'{len(AFF)} defs of main and a lemma for each\n\n'+text)
print(len(AFF),'defs,',CASES[0],'cases,',len(text),'bytes; most cases:',sorted(stat,reverse=True)[:6])
print(len(bad),'not written:'); [print('  ',*b) for b in bad]
