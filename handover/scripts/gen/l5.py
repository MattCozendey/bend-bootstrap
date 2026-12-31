from emit import *
S_=lambda *x:('s','')+x
FLD="+node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, {o}+parts: L.Marks(), +away: L.Marks()"
def call(o='is_open',r='runs',an_='ans',pt='parts',aw='away'): return f"L.Call{{node, w1, t0, under, root, {o}, {r}, {an_}, {pt}, {aw}}}"
def xt(cs='cs',zs='zs',rs='rs',ps='ps',os='os',bs='bs'): return f"I.X{{{cs}, {zs}, {rs}, {os}, {ps}, {bs}, ov, di}}"
CT={'u0':'I.is_at(under, {0})','r0':'I.is_at(root, {0})','ui0':'Maybe.is_some(&2, U32, under)','ri0':'Maybe.is_some(&2, U32, root)','o0':'is_open','an0':'L.Answer.is_none(ans)','av0':'I.Answer.at(ans, {0})',
'pt0':'L.Dict.has(~Unit, parts, {0})','aw0':'L.Dict.has(~Unit, away, {0})','cs0':'I.has(cs, {0})','zs0':'I.has(zs, {0})','ps0':'I.has(ps, {0})','rs0':'I.has(rs, {0})','os0':'I.has(os, {0})','bs0':'I.has(bs, {0})','np':'Bool.not(L.Us.are(ps))',
'nr0':'L.Who.is_same(w0, L.Who.out{{}})'}
C=lambda n,*x:a(n,*x)
def base(o,an_): 
    d={'O':lambda:o,'F':lambda v:W('w1',v),'T':lambda k:E('t0',k),'U':lambda k:C('u0',k),'Ui':lambda:C('ui0'),'R':lambda k:C('r0',k),'Ri':lambda:C('ri0'),'An':lambda:an_,'Pt':lambda k:C('pt0',k),'Aw':lambda k:C('aw0',k)}
    if an_==T: d['Av']=lambda n:F
    elif an_!=F: d['Av']=lambda n:C('av0',n)
    return d
def runs_(n): # none new at stop
    d={}
    for q,m in(('N','new'),('A','at'),('S','stop')): d[q]=(lambda v:W('w0',v)) if m==n else (lambda v:F)
    d['Z']=lambda:T if n=='none' else F; d['G']=lambda:T if n in('new','at') else F; d['Sp']=lambda:T if n=='stop' else F
    return d
def common(X,extra=''): return f"+l: L.Link, +d: I.Items(), +g: I.Ranks(), +e: U32, {extra}+cs: L.Us(), +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us(), +bs: L.Us(), +ov: Maybe<&2, L.Who>, +di: I.Due"
def P(op): return f"{op.params}"
def mk(name,params,xx,xt_,stages,at,pre,hyps,**k):
    old=f"+old: W.Spots(y => I.Local(l, d, g, {xt_[0]}, y))"
    ps=f"{params}, +h: {{I.call(l, e) == Some{{{xx}}} : Maybe<&2, L.Call>}}, {old}"+''.join(', '+h for h in hyps)
    return Oper(name,ps,hyps,stages,at,pre,xx=xx,xt=xt_,sparams=params.split(', +cs:')[0],sargs=', '.join(re.findall(r'\+(\w+):',params.split(', +cs:')[0])),ctx=dict(CT,**k.pop('ctx',{})),**k)
def hyp(f): return f
OPS={}
Eq=lambda f,op:None
# ---- the answer of a call
def far(w):
    def late(op):
        i=op.stages.index(st)+1
        def nr(A,v,j):
            sd=f"L.Link.side({op.T(i-1)}, {w})"
            return ite(W(w,v),ite(E(e,j),F,A('Nr',w,j)),A('Nr',v,j)),f"At.set.new2({op.T(i-1)}, {w}, {st.new(op.T(i-1))}, {uterm(v)}, {QS['Nr'].format(j)}, Tt.pick(U32.is_eq(e, {j}), False{{}}, I.s.near({op.T(i-1)}, {w}, {j})), At.far.near({sd}, e, {j}))"
        return {'Nr':nr}
    st=Set(w,lambda s:f"L.Side.with_near({s}, Tr.Tree.del(~Unit, L.Side.near({s}), e))",{})
    st.late=late; return st
def push(w,what,atom,first=None):
    lem={'Qa':'answer','Qs':'submit','Qc':'cancel'}[atom]
    fs=first or (lambda p:'False{}')
    def late(op):
        i=op.stages.index(st)+1
        def q(A,v,j):
            p=op.T(i-1); sd=f"L.Link.side({p}, {w})"
            u=ite(E(e,j),T,A(atom,w,j))
            return ite(no(A('D',w)),ite(W(w,v),u,A(atom,v,j)),A(atom,v,j)),f"At.push.new({st.ar(p)}, {uterm(v)}, {QS[atom].format(j)}, {btxt(op,u)}, At.push.{lem}({sd}, {fs(p)}, e, {j}))"
        def f(A,v,j):
            p=op.T(i-1); sd=f"L.Link.side({p}, {w})"
            u=ite(A('Aws',w,e),orr(E(e,j),A('Fs',w,j)),A('Fs',w,j))
            return ite(no(A('D',w)),ite(W(w,v),u,A('Fs',v,j)),A('Fs',v,j)),f"At.push.new({st.ar(p)}, {uterm(v)}, {QS['Fs'].format(j)}, {btxt(op,u)}, At.push.firsts({sd}, {fs(p)}, {what}, e, {j}))"
        r={atom:q}
        if first: r['Fs']=f
        return r
    st=Push(w,fs,what,e,{}); st.late=late; return st
def drop(w):
    def late(op):
        i=op.stages.index(st)+1
        def q(A,v,j):
            p=op.T(i-1); sd=f"L.Link.side({p}, {w})"; u=ite(E(e,j),F,A('Wk',w,j))
            return ite(W(w,v),u,A('Wk',v,j)),f"At.set.new2({p}, {w}, {st.new(p)}, {uterm(v)}, {QS['Wk'].format(j)}, {btxt(op,u)}, At.drop.work({sd}, e, {j}))"
        return {'Wk':q}
    st=Set(w,lambda s:f"L.Side.del_work({s}, e)",{},keep=lambda sd,q:f"At.drop.keep.if(L.Dict.has(~Unit, L.Side.work({sd}), e), {sd}, e, {q}, {LAM14[:-4]}d2 => g2 => {{==}})")
    st.late=late; return st
def put(X,Y,vals):
    st=Put(X,Y,'h',{})
    def late(op):
        i=op.stages.index(st)+1
        return {n:(lambda n,g:(lambda A,j,*r:putnew(op,i,n,lambda A,*q:g(*q))(A,j,*r)))(n,g) for n,g in vals.items()}
    st.late=late; return st
def add(op): OPS[op.name]=op
BB="Bool.or(L.Runs.is_none(runs), Bool.or(I.has(cs, e), I.Runs.stops(runs)))"
X=call('True{}','runs','L.Answer.none{}'); Y=call('True{}','runs','L.Answer.local{}')
add(mk('answer',common(X,FLD.format(o='+runs: L.Runs, ')+', '),X,(xt(),xt()),
 [put(X,Y,{'An':lambda:F}),far('w1'),push('w1','L.What.answer{}','Qa',lambda p:f"L.Dict.has(~Unit, L.Side.awaits(L.Link.side({p}, w1)), e)")],
 dict(base(T,T),Z=lambda:C('z0'),Sp=lambda:C('sp0')),
 [([],orr(C('z0'),C('cs0',e),C('sp0')),'hr')],[f"+hr: {{{BB} == True{{}} : Bool}}"],
 consts=['e','w1','t0'],ctx={'z0':'L.Runs.is_none(runs)','sp0':'I.Runs.stops(runs)'},xold={'Xs':lambda A,j:A('cs0',j),'Xt':lambda A,j:A('zs0',j),'Xp':lambda A,j:A('ps0',j)}))
OLDX={'Xs':lambda A,j:orr(E(e,j),A('cs0',j))}
RX={'Xs':(lambda A,j:(A('cs0',j),'{==}'))}
nop=([],no(an(C('o0'),C('an0'))),'ha'); hop="+ha: {Bool.not(is_open && L.Answer.is_none(ans)) == True{} : Bool}"
X=call(r='L.Runs.new{w0}'); Y=call(r='L.Runs.none{}')
add(mk('stop_new',common(X,FLD.format(o='+is_open: Bool, +w0: L.Who, +ans: L.Answer, ')+', '),X,(xt('Con{e, cs}'),xt()),
 [put(X,Y,{'N':lambda v:F,'G':lambda:F,'Nr0':lambda:F,'Z':lambda:T}),drop('w0')],dict(base(C('o0'),C('an0')),**runs_('new')),
 [nop],[hop],xold=OLDX,xch=RX))
X=call(r='L.Runs.at{w0}'); Y=call(r='L.Runs.stop{w0}')
NX='List.append(&2, U32, Tr.Tree.keys(~Unit, parts), cs)'
add(mk('stop_at',common(X,FLD.format(o='+is_open: Bool, +w0: L.Who, +ans: L.Answer, ')+', '),X,(xt('Con{e, cs}'),xt(NX)),
 [put(X,Y,{'A':lambda v:F,'S':lambda v:W('w0',v),'G':lambda:F,'Nr0':lambda:F,'Sp':lambda:T}),push('w0','L.What.cancel{}','Qc')],dict(base(C('o0'),C('an0')),**runs_('at')),
 [nop],[hop,'+hf: Ks.Fit(Unit, parts)'],xold=OLDX,xch={'Xs':lambda A,j:(orr(C2('pt0',j),A('cs0',j)),f"At.in.parts(parts, cs, {j}, hf)")}))
C2=lambda n,*x:('s','',n)+x
def has_no(n,xs): return (['j'],so(C(n),no(C(xs+'0','j'))),f"Ed.nil.no({xs}, {{j}})")
def L_(x): return 'L.Who.%s{}'%x
BASE_="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +e: U32, "
LISTS="+cs: L.Us(), +zs: L.Us(), +rs: L.Us(), +os: L.Us(), +ps: L.Us(), +bs: L.Us(), +ov: Maybe<&2, L.Who>, +di: I.Due"
def flat(name,old,new,pre,hyps,extra='',rec=False,**k):
    """the same link, other lists. rec: with the record of the call e"""
    k.setdefault('consts',['e'])
    par=BASE_+extra+LISTS
    ps=f"{par}, +old: W.Spots(y => I.Local(l, d, g, {old}, y))"+''.join(', '+h for h in hyps)
    add(Oper(name,ps,hyps,[],{},pre,xx='',xt=(old,new),sparams='',sargs='',ctx=dict(CT,**k.pop('ctx',{})),**k))
def con(l,x): return (lambda A,j:orr(E(e,j),A(l+'0',j)))
def plain(l): return (lambda A,j:(A(l+'0',j),'{==}'))
def more(l): return (lambda A,j:(orr(E(e,j),A(l+'0',j)),'{==}'))
def hb(n,txt): return f"+{n}: {{{txt} == True{{}} : Bool}}"
# nobody runs it, or it runs for nobody
flat('stop_no',xt('Con{e, cs}'),xt(),[([],no(a('G',e)),'hg'),([],no(an(a('O',e),a('An',e))),'ha')],
 [hb('hg','Bool.not(I.c.goes(l, e))'),hb('ha','Bool.not(I.c.open(l, e) && I.c.silent(l, e))')],xold={'Xs':con('cs','e')},xch={'Xs':plain('cs')})
# lists that may grow or shrink
flat('to_tidy',xt(),xt(zs='Con{e, zs}'),[],[],xold={'Xt':lambda A,j:A('zs0',j)},xch={'Xt':more('zs')})
flat('out_no',xt(os='Con{e, os}'),xt(),[([],orr(no(a('P',e)),a('Z',e)),'hz')],[hb('hz','Bool.not(I.c.has(l, e)) || I.c.idle(l, e)')],xold={'Xa':con('os','e')},xch={'Xa':plain('os')})
HW=f"{{Tt.so(I.c.from(l, e, v) && I.s.named(l, v, e), I.s.runs(l, v) || I.x.over({xt()}, v)) == True{{}} : Bool}}"
flat('to_part',xt(),xt(ps='Con{e, ps}'),[(['v'],so(an(a('F',e,'v'),a('Nm','v',e)),orr(a('Rn','v'),a('Xo','v'))),f"Ge.side(v => {HW}, hw, {{v}})")],
 [f"+hw: W.Sides(v => {HW})"],xold={'Xp':lambda A,j:A('ps0',j)},xch={'Xp':more('ps')})
flat('part_no',xt(ps='Con{e, ps}'),xt(),[([],no(a('O',e)),'ho')],[hb('ho','Bool.not(I.c.open(l, e))')],xold={'Xp':con('ps','e')},xch={'Xp':plain('ps')})
flat('to_bare',xt(),xt(bs='Con{e, bs}'),[(['j'],no(a('Pt',e,'j')),"Ev.out(j => {Bool.not(I.c.part(l, e, j)) == True{} : Bool}, hb, {j})")],['+hb: Ev.Every(j => {Bool.not(I.c.part(l, e, j)) == True{} : Bool})'],xold={'Xb':lambda A,j:A('bs0',j)},xch={'Xb':more('bs')})
flat('bare_no',xt(bs='Con{e, bs}'),xt(),[],[],xold={'Xb':con('bs','e')},xch={'Xb':plain('bs')})
flat('tidy_no',xt('Nil{}',zs='Con{e, zs}'),xt('Nil{}'),[([],orr(no(a('P',e)),a('O',e),no(a('Z',e))),'hp'),([],orr(no(an(a('O',e),a('An',e),no(a('G',e)))),a('Xr',e)),'hr')],
 [hb('hp','Bool.not(I.c.has(l, e)) || (I.c.open(l, e) || Bool.not(I.c.idle(l, e)))'),hb('hr',f"Bool.not(I.c.open(l, e) && (I.c.silent(l, e) && Bool.not(I.c.goes(l, e)))) || I.x.freed(l, {xt('Nil{}',zs='Con{e, zs}')}, e)")],
 xold={'Xt':con('zs','e'),'Xs':lambda A,j:F},xch={'Xt':plain('zs')})
# an open call that somebody stops for another reason
flat('to_stop',xt('Nil{}'),xt('[e]'),[([],a('O',e),'ho')],[hb('ho','I.c.open(l, e)')],xold={'Xs':lambda A,j:F},xch={'Xs':lambda A,j:(orr(E(e,j),F),'{==}')})
# the calls outside of e are freed next
N0=xt(rs='Nil{}',os='Nil{}'); N1=xt(rs='[e]',os='Tr.Tree.keys(~Unit, away)')
add(mk('to_close',common(None,FLD.format(o='+is_open: Bool, +runs: L.Runs, +ans: L.Answer, ')+', '),call(),(N0,N1),[],{'Aw':lambda k:C('aw0',k)},[],['+hf: Ks.Fit(Unit, away)'],consts=['e'],
 xold={'Xr':lambda A,j:(F,f"Ed.freed.none(l, {uterm(j)})"),'Xf':lambda A,j:F,'Xa':lambda A,j:F},xch={'Xr':lambda A,j:(A('R',j,e),f"Ed.freed.is(l, {uterm(j)}, e)"),'Xf':lambda A,j:(orr(E(e,j),F),'{==}'),'Xa':lambda A,j:(A('aw0',j),f"Ks.keys(~Unit, away, {uterm(j)}, hf)")}))
# the root e is over, and nobody waits for it
HZ="{Bool.not(I.c.open(l, j) && (I.c.silent(l, j) && (Bool.not(I.c.goes(l, j)) && I.c.root(l, j, e)))) == True{} : Bool}"
flat('closed',xt(rs='[e]',os='Nil{}'),xt(rs='Nil{}',os='Nil{}'),[(['j'],so(a('Xr','j'),a('R','j',e)),"Ed.freed.one(l, {j}, e)"),
 (['j'],no(an(a('O','j'),a('An','j'),no(a('G','j')),a('R','j',e))),f"Ev.out(j => {HZ}, hz, {{j}})")],[f"+hz: Ev.Every(j => {HZ})"],
 xold={'Xf':lambda A,j:orr(E(e,j),F),'Xa':lambda A,j:F},xch={'Xr':lambda A,j:(F,f"Ed.freed.none(l, {uterm(j)})"),'Xf':lambda A,j:(F,'{==}')})
# what hangs below a root that is over. GOALS: facts that are no clauses, each in the file of its op
flat('roots',xt('Nil{}',rs='[e]',os='Nil{}',ps='Nil{}'),xt('Nil{}',rs='[e]',os='Nil{}',ps='Nil{}'),[([],no(a('O',e)),'ho')],[hb('ho','Bool.not(I.c.open(l, e))')],xold={'Xs':lambda A,j:F,'Xp':lambda A,j:F})
flat('roots2',xt('Nil{}',rs='Nil{}',os='Nil{}',ps='Nil{}'),xt('Nil{}',rs='Nil{}',os='Nil{}',ps='Nil{}'),[],[],xold={'Xs':lambda A,j:F,'Xp':lambda A,j:F})
flat('facts',xt(),xt(),[],[],xold={})
flat('direct',xt(ps='Nil{}'),xt(ps='Nil{}'),[],[],xold={'Xp':lambda A,j:F})
GOALS={'facts':{'out_part':so(orr(a('A',e,'out'),a('S',e,'out')),no(a('Pt',e,'k'))),'no_parts':so(an(a('P',e),no(a('A',e,'one')),no(a('A',e,'two')),no(a('A',e,'out')),no(a('S',e,'one')),no(a('S',e,'two')),no(a('S',e,'out'))),no(a('Pt',e,'k'))),'gone':so(a('Wk','v',e),orr(a('N',e,'v'),a('A',e,'v'),a('S',e,'v'))),'role_part':so(a('Pt',e,'k'),no(a('F','k','out'))),'no_away':so(an(a('F',e,'v'),no(a('W','v','out'))),no(a('Aw',e,'k'))),'no_self':so(a('F',e,'out'),no(a('Aw',e,e))),'no_part':so(a('F',e,'out'),no(a('Ui',e)))},
 'direct':{'lists':so(an(a('O',e),a('U',e,'k')),a('Pt','k',e))},
 'roots2':{'part':so(an(a('O','c'),a('An','c'),a('R','c',e)),orr(a('F','c','out'),a('Ui','c'))),'none':so(an(a('F','c','out')),no(a('R','c',e))),
 'up':so(an(a('O','c'),a('An','c'),a('R','c',e),a('U','c','k')),orr(an(a('E','k',e),a('O',e),a('F',e,'out')),an(a('O','k'),a('An','k'),a('R','k',e),a('Lw','k','c'))))},
 'roots':{'part':so(an(a('O','c'),a('R','c',e)),a('Ui','c')),
 'up':so(an(a('O','c'),a('An','c'),a('R','c',e),a('U','c','k')),an(a('O','k'),a('An','k'),a('R','k',e),a('Lw','k','c')))}}
# nobody runs it any longer
def step_at(st,late): st.late=late; return st
def back():
    st=Step('back','w0, root, e',lambda p:f"L.Link.back({p}, w0, root, e)",{})
    def late(op):
        i=op.stages.index(st)+1
        return {'Aw':lambda A,k,j:(ite(an(W('w0','out'),C2('r0',k)),ite(E(e,j),F,A('Aw',k,j)),A('Aw',k,j)),f"Ed.back.away({op.T(i-1)}, w0, root, e, {uterm(k)}, {uterm(j)})")}
    return step_at(st,late)
RB="L.Runs.is_new(runs, w0) || L.Runs.is_at(runs, w0) || L.Runs.is_stop(runs, w0)"
# the call goes to the outside, and its root knows that
def sent():
    st=Step('sent','L.Who.out{}, root, e',lambda p:f"L.Link.away({p}, L.Who.out{{}}, root, e)",{})
    def late(op):
        i=op.stages.index(st)+1
        return {'Aw':lambda A,k,j:(ite(C2('r0',k),ite(E(e,j),A('P',k),A('Aw',k,j)),A('Aw',k,j)),f"Ed.sent.away({op.T(i-1)}, L.Who.out{{}}, root, e, {uterm(k)}, {uterm(j)})")}
    return step_at(st,late)
WO=lambda v:T if v=='out' else F if v in('one','two') else W('out',v)
X=call(r='L.Runs.new{L.Who.out{}}'); Y=call(r='L.Runs.at{L.Who.out{}}')
HR="{Tt.so(I.is_at(root, j), I.c.open(l, j) && I.c.from(l, j, L.Who.out{})) == True{} : Bool}"
add(mk('begins_out',common(X,FLD.format(o='+is_open: Bool, +ans: L.Answer, ')+', '),X,(xt(rs='Nil{}',os='Nil{}'),xt(rs='Nil{}',os='Nil{}')),
 [put(X,Y,{'N':lambda v:F,'A':lambda v:WO(v),'Nr0':lambda:F}),sent()],dict(base(C('o0'),C('an0')),N=lambda v:WO(v),A=lambda v:F,S=lambda v:F,G=lambda:T,Sp=lambda:F,Z=lambda:F,Nr0=lambda:F),
 [(['j'],so(C('r0','j'),an(a('O','j'),a('F','j','out'))),f"Ev.out(j => {HR}, hr, {{j}})")],[f"+hr: Ev.Every(j => {HR})"],rs='Nil{}',xold={'Xr':lambda A,j:(F,f"Ed.freed.none(l, {uterm(j)})"),'Xa':lambda A,j:F,'Xf':lambda A,j:F},consts=['e']))
def free(name,kind,outs):
    o1='Con{e, os}' if outs else 'os'
    X=call(r='L.Runs.%s{w0}'%kind); Y=call(r='L.Runs.none{}')
    add(mk(name,common(X,FLD.format(o='+is_open: Bool, +w0: L.Who, +ans: L.Answer, ')+', '),X,(xt(os=o1),xt(zs='Con{e, zs}')),
     [put(X,Y,dict({n:(lambda v:F) for n in 'NAS'},G=lambda:F,Sp=lambda:F,Nr0=lambda:F,Z=lambda:T)),drop('w0'),back()],dict(base(C('o0'),C('an0')),**runs_(kind)),
     [] if outs else [has_no('np','ps'),([],an(C('bs0',e),C('np')),'hp')],[] if outs else [hb('hp','I.has(bs, e) && Bool.not(L.Us.are(ps))')],
     xold={'Xt':lambda A,j:A('zs0',j),'Xa':con('os','e') if outs else (lambda A,j:A('os0',j)),'Xb':lambda A,j:A('bs0',j),'Xp':lambda A,j:A('ps0',j)},xch={'Xt':more('zs'),'Xa':plain('os')}))
for q in ('new','at','stop'): free('free_'+q,q,True); free('leave_'+q,q,False)
# closed: the field, the calls outside, near, the ticket, and the list of its parent
def unopen(w):
    def late(op):
        i=op.stages.index(st)+1
        def q(A,v,t,j):
            p=op.T(i-1); sd=f"L.Link.side({p}, {w})"; u=ite(E('t0',t),F,A('Tk',w,t,j))
            return ite(W(w,v),u,A('Tk',v,t,j)),f"At.set.new2({p}, {w}, {st.new(p)}, {uterm(v)}, {QS['Tk'].format(uterm(t),uterm(j))}, {btxt(op,u)}, At.unopen.open({sd}, t0, {uterm(t)}, {uterm(j)}))"
        return {'Tk':q}
    st=Set(w,lambda s:f"L.Side.with_open({s}, Tr.Tree.del(~U32, L.Side.open({s}), t0))",{}); st.late=late; return st
def unpart():
    st=Step('unpart','under, e',lambda p:f"L.Link.unpart({p}, under, e)",{})
    def late(op):
        i=op.stages.index(st)+1
        return {'Pt':lambda A,k,j:(ite(C2('u0',k),ite(E(e,j),F,A('Pt',k,j)),A('Pt',k,j)),f"Ed.unpart.parts({op.T(i-1)}, under, e, {uterm(k)}, {uterm(j)})")}
    return step_at(st,late)
X=call('True{}'); Y=call('False{}',aw='Tr.Tree.none{}')
add(mk('shut',common(X,FLD.format(o='+runs: L.Runs, +ans: L.Answer, ')+', '),X,(xt('Nil{}',rs='Con{e, rs}',os='Nil{}',ps='Con{e, ps}'),xt('[e]','Con{e, zs}',rs='Con{e, rs}',os='Nil{}')),
 [put(X,Y,{'O':lambda:F,'Aw':lambda j:F}),far('w1'),unopen('w1'),unpart()],base(T,C('an0')),[],[],consts=['e','w1','t0'],rs='Con{e, rs}',ctx={'z0':'L.Runs.is_none(runs)'},
 xold={'Xs':lambda A,j:F,'Xt':lambda A,j:A('zs0',j),'Xa':lambda A,j:F,'Xp':con('ps','e'),'Xf':con('rs','e')},xch={'Xs':lambda A,j:(orr(E(e,j),F),'{==}'),'Xt':more('zs'),'Xp':plain('ps')}))
# the same for an offer of a role: the outside has nothing of it
add(mk('shut_part',common(X,FLD.format(o='+runs: L.Runs, +ans: L.Answer, ')+', '),X,(xt('Nil{}',rs='Nil{}',os='Nil{}',ps='Con{e, ps}'),xt('[e]','Con{e, zs}',rs='Nil{}',os='Nil{}')),
 [put(X,Y,{'O':lambda:F,'Aw':lambda j:F}),far('w1'),unopen('w1'),unpart()],base(T,C('an0')),[([],no(W('w1','out')),'hw')],[hb('hw','Bool.not(L.Who.is_same(w1, L.Who.out{}))')],consts=['e','w1','t0'],rs='Nil{}',ctx={'z0':'L.Runs.is_none(runs)'},
 xold={'Xr':lambda A,j:(F,f"Ed.freed.none(l, {uterm(j)})"),'Xs':lambda A,j:F,'Xt':lambda A,j:A('zs0',j),'Xa':lambda A,j:F,'Xp':con('ps','e'),'Xf':lambda A,j:F},xch={'Xs':lambda A,j:(orr(E(e,j),F),'{==}'),'Xt':more('zs'),'Xp':plain('ps')}))
# taken out
def out():
    st=Step('out',None,None,{}); st.args='e, {0}'
    def late(op):
        i=op.stages.index(st)+1; st.args='e, '+op.xx; st.tx=lambda p:f"L.Link.tidy.if(True{{}}, {p}, e, {op.xx})"
        def ch(n):
            def f(A,j,*r):
                w=[uterm(z_) for z_ in r]
                t_=f"Ed.out.has({op.T(i-1)}, e, {op.xx}, {uterm(j)})" if n=='P' else f"Ed.out.of({op.T(i-1)}, e, {op.xx}, {uterm(j)}, {QC[n].format(*w) if n!='Xr' else QC[n].replace('rs',op.rs)})"
                return ite(E(e,j),F,A(n,j,*r)),t_
            return f
        return {n:ch(n) for n in QC}
    return step_at(st,late)
X=call('False{}','L.Runs.none{}')
add(mk('tidy',common(X,FLD.format(o='+ans: L.Answer, ')+', '),X,(xt(zs='Con{e, zs}'),xt()),[out()],dict(base(F,C('an0')),**runs_('none')),[],[],consts=['e'],
 xold={'Xt':con('zs','e')},xch={'Xt':plain('zs')}))
# the one who runs e is done with it: its parts are to be closed
def bare():
    st=Step('bare','e',lambda p:f"L.Link.edit({p}, e, y => L.Call.with_parts(y, Tr.Tree.none{{}}))",{})
    def late(op):
        i=op.stages.index(st)+1
        return {'Pt':lambda A,k,j:(ite(E(e,k),F,A('Pt',k,j)),f"Ed.bare.part({op.T(i-1)}, e, {uterm(k)}, {uterm(j)})")}
    return step_at(st,late)
def bare_op(name,kind,waits=True):
    X=call(r='L.Runs.%s{w0}'%kind)
    add(mk(name,common(X,FLD.format(o='+is_open: Bool, +w0: L.Who, +ans: L.Answer, ')+', '),X,(xt(ps='Nil{}'),xt(ps='Tr.Tree.keys(~Unit, parts)',bs='Con{e, bs}')),[bare()],dict(base(C('o0'),C('an0')),**runs_(kind)),
     [(['j'],so(C('nw'),no(a('Nm','w0','j'))),"Ed.nil.no(I.Wait.names(L.Side.wait(L.Link.side(l, w0))), {j})"),([],orr(a('Rn','w0'),a('Xo','w0'),C('nw')),'hn')] if waits else [],
     ['+hf: Ks.Fit(Unit, parts)']+([hb('hn',f"I.s.runs(l, w0) || (I.x.over({xt(ps='Nil{}')}, w0) || Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, w0))))))")] if waits else []),
     ctx={'nw':'Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, w0)))))'},
     xold={'Xp':lambda A,j:F,'Xb':lambda A,j:A('bs0',j)},xch={'Xp':lambda A,j:(A('pt0',j),f"Ks.keys(~Unit, parts, {uterm(j)}, hf)"),'Xb':more('bs')}))
bare_op('bare_at','at'); bare_op('bare_stop','stop'); bare_op('bare_new','new',False)
# nobody runs it, so it listed nothing before
X=call(r='L.Runs.none{}')
add(mk('bare_none',common(X,FLD.format(o='+is_open: Bool, +ans: L.Answer, ')+', '),X,(xt(ps='Nil{}'),xt(ps='Nil{}',bs='Con{e, bs}')),[bare()],dict(base(C('o0'),C('an0')),**runs_('none')),[],[],consts=['e'],
     xold={'Xp':lambda A,j:F,'Xb':lambda A,j:A('bs0',j)},xch={'Xb':more('bs')}))
# the answer is a value: its node has one user more
def use():
    st=Step('use','n1, sh',lambda p:f"Us.use.link({p}, n1, sh)",{})
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1)
        return {'Nd':lambda A,j:(A('Nd',j),f"Us.use.node({p}, n1, sh, {uterm(j)}, hs1)"),'Kd':lambda A,j,k:(A('Kd',j,k),f"Us.use.kid({p}, n1, sh, {uterm(j)}, {uterm(k)}, hs1)")}
    st.main=lambda op,i:f"Us.use.main({op.T(i-1)}, n1, sh)"
    st.call=lambda op,i,c,q:f"At.of.to({op.T(i-1)}, {op.T(i)}, {c}, {q}, Us.use.calls({op.T(i-1)}, n1, sh))"
    st.side=lambda op,i,n,v,q:f"At.side.eq(Bool, L.Link.side({op.T(i)}, {v}), L.Link.side({op.T(i-1)}, {v}), {q}, Us.use.side({op.T(i-1)}, n1, sh, {v}))"
    return step_at(st,late)
X=call('True{}','runs','L.Answer.none{}'); Y=call('True{}','runs','L.Answer.value{n1}')
S1V=f"L.Link.put(l, e, {Y})"
add(mk('answer_value',common(X,FLD.format(o='+runs: L.Runs, +n1: U32, +sh: L.Shape, ')+', '),X,(xt(),xt()),
 [put(X,Y,{'An':lambda:F,'Av':lambda n:E('n1',n),'Avok':lambda:('s','','Vl','n1')}),use(),far('w1'),push('w1','L.What.answer{}','Qa',lambda p:f"L.Dict.has(~Unit, L.Side.awaits(L.Link.side({p}, w1)), e)")],
 dict(base(T,T),Z=lambda:C('z0'),Sp=lambda:C('sp0')),
 [([],orr(C('z0'),C('cs0',e),C('sp0')),'hr'),([],a('Vl','n1'),'hv'),([],a('Nd','n1'),'hn')],
 [f"+hr: {{{BB} == True{{}} : Bool}}",hb('hv','I.d.value(d, n1)'),hb('hn','I.l.node(l, n1)'),f"+hs1: {{I.shape({S1V}, n1) == Some{{sh}} : Maybe<&2, L.Shape>}}"],
 consts=['e','w1','t0','n1'],ctx={'z0':'L.Runs.is_none(runs)','sp0':'I.Runs.stops(runs)'},xold={'Xs':lambda A,j:A('cs0',j),'Xt':lambda A,j:A('zs0',j),'Xp':lambda A,j:A('ps0',j)}))
def KA(q):
    m=re.search(r'L\.Side\.open\(s\), (\w+)\), (\w+)\)',q)
    if m: return f', {m.group(1)}, {m.group(2)}'
    m=re.search(r'L\.Side\.work\(s\), (\w+)\)',q); return f', {m.group(1)}'
def ending():
    st=Step('end','w0',lambda p:f"L.Link.set({p}, w0, L.Side.end(L.Link.side({p}, w0)))",{})
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1); s_=f"L.Side.end(L.Link.side({p}, w0))"
        def ch(n,val):
            def f(A,v,*x):
                w=[uterm(z_) for z_ in x]
                return ite(W('w0',v),val,A(n,v,*x)),f"At.set.new2({p}, w0, {s_}, {uterm(v)}, {QS[n].format(*w)}, {'True{}' if val==T else 'False{}'}, Dy.{'dead' if val==T else 'none.'+n}(L.Link.side({p}, w0){''.join(', '+z_ for z_ in w)}))"
            return f
        d={n:ch(n,F) for n in ('Ce','Ha','Ky','Aws','Nr','Fs','Qa','Qs','Qc','Nm','Wak','Wu','Wd','Rn')}; d['D']=ch('D',T); return d
    st.main=lambda op,i:f"At.set.main({op.T(i-1)}, w0, L.Side.end(L.Link.side({op.T(i-1)}, w0)))"
    st.shapes=lambda op,i:f"At.set.shapes({op.T(i-1)}, w0, L.Side.end(L.Link.side({op.T(i-1)}, w0)))"
    st.call=lambda op,i,c,q:f"At.of.to({op.T(i-1)}, {op.T(i)}, {c}, {q}, At.set.calls({op.T(i-1)}, w0, L.Side.end(L.Link.side({op.T(i-1)}, w0))))"
    st.side=lambda op,i,n,v,q:f"At.set.keep({op.T(i-1)}, w0, L.Side.end(L.Link.side({op.T(i-1)}, w0)), {v}, {q}, Dy.keep.{n}(L.Link.side({op.T(i-1)}, w0){KA(q)}))"
    return step_at(st,late)
par="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, "+LISTS
dx=lambda di:f"I.X{{Nil{{}}, zs, rs, os, ps, bs, ov, {di}}}"
add(Oper('dies',par.replace(', +di: I.Due','')+f", +old: W.Spots(y => I.Local(l, d, g, {dx('I.Due{None{}, None{}}')}, y)), +hw: {{Bool.not(L.Who.is_same(w0, L.Who.out{{}})) == True{{}} : Bool}}",[],[ending()],{},[([],no(W('w0','out')),'hw')],
 xx='',xt=(dx('I.Due{None{}, None{}}'),dx('I.Due{Some{w0}, None{}}')),sparams="+l: L.Link, +w0: L.Who",sargs="l, w0",ctx=CT,consts=['w0'],xold={'Xs':lambda A,j:F,'Xd':lambda A,v:F,**{n:(lambda A,v,j:F) for n in ('Ra','Rs','Rc','Rf')}},xch={'Xd':lambda A,v:(W('w0',v),'{==}')}))
def bury():
    st=Step('bury','n1, sh',lambda p:f"Un.buried({p}, n1, sh)",{})
    def late(op):
        p=op.T(op.stages.index(st))
        return {'Nd':lambda A,j:(ite(E('n1',j),F,A('Nd',j)),f"Un.bury.node({p}, n1, sh, {uterm(j)})"),'Kd':lambda A,j,k:(ite(E('n1',j),F,A('Kd',j,k)),f"Un.bury.kid({p}, n1, sh, {uterm(j)}, {uterm(k)})")}
    st.main=lambda op,i:f"Un.bury.main({op.T(i-1)}, n1, sh)"
    st.call=lambda op,i,c,q:f"At.of.to({op.T(i-1)}, {op.T(i)}, {c}, {q}, Un.bury.calls({op.T(i-1)}, n1, sh))"
    st.side=lambda op,i,n,v,q:f"At.side.eq(Bool, L.Link.side({op.T(i)}, {v}), L.Link.side({op.T(i-1)}, {v}), {q}, Un.bury.side({op.T(i-1)}, n1, sh, {v}))"
    return step_at(st,late)
par="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +n1: U32, +sh: L.Shape, "+LISTS
add(Oper('bury',par+f", +old: W.Spots(y => I.Local(l, d, g, {xt()}, y)), +hu: Un.Free(l, n1), +ha: Un.Alone(l, n1)",[],[bury()],{},
 [(['v','c'],an(no(a('Ky','v','c','n1')),no(a('K','c','n1')),no(a('Av','c','n1')),no(a('Kd','c','n1'))),"Ge.spot(y => Un.Free.at(l, n1, y), hu, {v}, {c}, 0, 0)"),
  (['v','c'],no(a('Ha','v','n1','c')),"Un.cell.no(l, {v}, n1, {c}, Ge.side(w => Un.So(Bool.not(Un.held(l, w, n1))), ha, {v}))")],
 xx='',xt=(xt(),xt()),sparams="+l: L.Link, +n1: U32, +sh: L.Shape",sargs="l, n1, sh",ctx=CT,consts=['n1'],xold={}))
# a side gives up the cell k1 of the node n1
def view():
    st=Set('w0',lambda s:f"L.Side.with_view({s}, v1)",{})
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1)
        def ch(n,key,lem):
            def f(A,v,a_,b_):
                w=[uterm(a_),uterm(b_)]; u=ite(E(key,a_),F,A(n,'w0',a_,b_))
                return ite(W('w0',v),u,A(n,v,a_,b_)),f"At.set.new2({p}, w0, {st.new(p)}, {uterm(v)}, {QS[n].format(*w)}, {btxt(op,u)}, Vw.{lem}(l, w0, v1, n1, k1, {'hc' if n=='Ce' else 'hh'}, {w[0]}, {w[1]}))"
            return f
        return {'Ce':ch('Ce','k1','cells.at'),'Ha':ch('Ha','n1','haves.at')}
    return step_at(st,late)
par="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, +v1: L.View, +n1: U32, +k1: U32, "+LISTS
add(Oper('unview',par+f", +old: W.Spots(y => I.Local(l, d, g, {xt()}, y)), +hc: Vw.Cells(l, w0, v1, n1, k1), +hh: Vw.Haves(l, w0, v1, n1, k1), "+hb('ha','I.s.has(l, w0, n1, k1)')+", "+hb('hk','I.s.cell(l, w0, k1, n1)'),[],[view()],{},
 [([],a('Ha','w0','n1','k1'),'ha'),(['j'],so(a('Ha','w0','n1','j'),a('E','k1','j')),"Vw.one.at(Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Link.side(l, w0))), n1), k1, {j}, ha)"),
  (['j'],so(a('Ce','w0','k1','j'),a('E','n1','j')),"Vw.one.at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w0))), k1), n1, {j}, hk)")],
 xx='',xt=(xt(),xt()),sparams="+l: L.Link, +w0: L.Who, +v1: L.View",sargs="l, w0, v1",ctx=CT,consts=['w0','n1','k1'],xold={}))
# a side takes the node n1 into the cell k1
def take():
    st=Set('w0',lambda s:f"L.Side.with_view({s}, v1)",{})
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1)
        def ch(n,key,val,lem):
            def f(A,v,a_,b_):
                w=[uterm(a_),uterm(b_)]; u=ite(E(key,a_),E(val,b_),A(n,'w0',a_,b_))
                return ite(W('w0',v),u,A(n,v,a_,b_)),f"At.set.new2({p}, w0, {st.new(p)}, {uterm(v)}, {QS[n].format(*w)}, {btxt(op,u)}, Vw.{lem}(l, w0, v1, n1, k1, {'hc' if n=='Ce' else 'hh'}, {w[0]}, {w[1]}))"
            return f
        return {'Ce':ch('Ce','k1','n1','cells.in'),'Ha':ch('Ha','n1','k1','haves.in')}
    return step_at(st,late)
par="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, +v1: L.View, +n1: U32, +k1: U32, "+LISTS
add(Oper('take',par+f", +old: W.Spots(y => I.Local(l, d, g, {xt()}, y)), +hc: Vw.Celled(l, w0, v1, n1, k1), +hh: Vw.Haved(l, w0, v1, n1, k1), +hz: Ev.Every(j => Vw.None.at(l, w0, n1, k1, j)), "+hb('hn','I.l.node(l, n1)')+", "+hb('hk','Tt.so(L.Who.is_same(w0, L.Who.out{}), U32.is_eq(k1, n1))')+", "+hb('hd','Bool.not(I.s.dead(l, w0))'),[],[take()],{},
 [([],a('Nd','n1'),'hn'),([],no(a('D','w0')),'hd'),([],so(a('W','w0','out'),a('E','k1','n1')),'hk'),
  (['j'],an(no(a('Ha','w0','n1','j')),no(a('Ce','w0','k1','j'))),"Ev.out(j => Vw.None.at(l, w0, n1, k1, j), hz, {j})")],
 xx='',xt=(xt(),xt()),sparams="+l: L.Link, +w0: L.Who, +v1: L.View",sargs="l, w0, v1",ctx=CT,consts=['w0','n1','k1'],xold={}))
# a side that has nothing more is dead
par="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, "+LISTS
add(Oper('gone',par.replace(', +di: I.Due','')+f", +old: W.Spots(y => I.Local(l, d, g, {dx('I.Due{Some{w0}, None{}}')}, y)), +he: Em.Bare(l, w0)",[],[],{},
 [(['c','k'],an(no(a('Ce','w0','c','k')),no(a('Ky','w0','c','k')),no(an(a('O','c'),a('F','c','w0'))),no(a('Wk','w0','c')),no(a('Rn','w0'))),"Ge.spot(y => Em.Bare.at(l, w0, y), he, L.Who.one{}, {c}, {k}, 0)")],
 xx='',xt=(dx('I.Due{Some{w0}, None{}}'),dx('I.Due{None{}, None{}}')),sparams="+l: L.Link, +w0: L.Who",sargs="l, w0",ctx=CT,consts=['w0'],xold={'Xs':lambda A,j:F,'Xd':lambda A,v:W('w0',v),**{n:(lambda A,v,j:F) for n in ('Ra','Rs','Rc','Rf')}},xch={'Xd':lambda A,v:(F,'{==}')}))
# ---- the row that the side w0 gets
RP="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, +e: U32, +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), +qf: L.Us(), "+LISTS.replace(', +di: I.Due','')
CR={'qa0':'I.has(qa, {0})','qs0':'I.has(qs, {0})','qc0':'I.has(qc, {0})','qf0':'I.has(qf, {0})'}
def xr(qa='qa',qs='qs',qc='qc',qf='qf',ov='ov',row=True): 
    r=f"Some{{I.Row{{w0, {qa}, {qs}, {qc}, {qf}}}}}" if row else 'None{}'
    return f"I.X{{cs, zs, rs, os, ps, bs, {ov}, I.Due{{None{{}}, {r}}}}}"
def rows(more=None,off=False):
    d={'Xd':lambda A,v:F}
    for n,q in (('Ra','qa'),('Rs','qs'),('Rc','qc'),('Rf','qf')):
        d[n]=(lambda n,q:(lambda A,v,j:F if off else an(W('w0',v),orr(E(e,j),C2(q+'0',j)) if q==more else C2(q+'0',j))))(n,q)
    return d
pfy=lambda d:{k:(lambda f:(lambda A,*x:(f(A,*x),'{==}')))(f) for k,f in d.items()}
def rowop(name,q,cond,hyp_):
    old,newx=xr(**{q:'Con{e, %s}'%q}),xr()
    add(Oper(name,RP+f", +old: W.Spots(y => I.Local(l, d, g, {old}, y)), "+hyp_,[],[],{},[([],cond,'ha')],xx='',xt=(old,newx),sparams='+l: L.Link',sargs='l',ctx=dict(CT,**CR),consts=['e','w0'],xold=rows(q),xch=pfy(rows())))
rowop('row_a','qa',no(an(a('O',e),a('F',e,'w0'),no(a('An',e)))),hb('ha','Bool.not(I.c.open(l, e) && (I.c.from(l, e, w0) && Bool.not(I.c.silent(l, e))))'))
rowop('row_s','qs',no(a('N',e,'w0')),hb('ha','Bool.not(I.c.new(l, e, w0))'))
rowop('row_c','qc',no(a('S',e,'w0')),hb('ha','Bool.not(I.c.stop(l, e, w0))'))
XF_=xr(qf='Con{e, qf}')
rowop('row_f','qf',orr(a('Xo','w0'),no(an(a('O',e),a('F',e,'w0'),no(a('An',e)),a('Aws','w0',e)))),hb('ha',f'I.x.over({XF_}, w0) || Bool.not(I.c.open(l, e) && (I.c.from(l, e, w0) && (Bool.not(I.c.silent(l, e)) && I.s.awaits(l, w0, e))))'))
def xo(ov): return f"I.X{{cs, zs, rs, os, ps, bs, {ov}, di}}"
add(Oper('to_over',"+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, "+LISTS.replace('+ov: Maybe<&2, L.Who>, ','')+f", +old: W.Spots(y => I.Local(l, d, g, {xo('None{}')}, y))",[],[],{},[],
 xx='',xt=(xo('None{}'),xo('Some{w0}')),sparams='+l: L.Link',sargs='l',ctx=CT,consts=['w0'],xold={'Xo':lambda A,v:F},xch={'Xo':lambda A,v:(W('w0',v),'{==}')}))
# the message to the outside is over: it never waited
add(Oper('out_over',"+l: L.Link, +d: I.Items(), +g: I.Ranks(), "+LISTS.replace('+ov: Maybe<&2, L.Who>, ','')+f", +old: W.Spots(y => I.Local(l, d, g, {xo('Some{L.Who.out{}}')}, y))",[],[],{},[],
 xx='',xt=(xo('Some{L.Who.out{}}'),xo('None{}')),sparams='+l: L.Link',sargs='l',ctx=CT,consts=['out'],xold={'Xo':lambda A,v:W('out',v)},xch={'Xo':lambda A,v:(F,'{==}')}))
def side_op(name,txt,vals,params,hyps,pre,xt_,xold,xch,ctx,kp=None):
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1)
        def ch(n,val,lem):
            def f(A,v,*x):
                w=[uterm(z_) for z_ in x]; u=val(A,*x)
                return ite(W('w0',v),u,A(n,v,*x)),f"At.set.new2({p}, w0, {st.new(p)}, {uterm(v)}, {QS[n].format(*w)}, {btxt(op,u)}, {lem(f'L.Link.side({p}, w0)',*w)})"
            return f
        return {n:ch(n,v_,le_) for n,(v_,le_) in vals.items()}
    st=Set('w0',txt,{}); step_at(st,late)
    add(Oper(name,params+f", +old: W.Spots(y => I.Local(l, d, g, {xt_[0]}, y))"+''.join(', '+h for h in hyps),[],[st],{},pre,xx='',xt=xt_,sparams=params.split(', +d:')[0]+', +w0: L.Who'+(', +n1: L.News' if '+n1' in params else ', +cs0: L.Us(), +more: L.Us()' if '+cs0' in params else ''),sargs='l, w0'+(', n1' if '+n1' in params else ', cs0, more' if '+cs0' in params else ''),ctx=ctx,consts=['w0'],xold=xold,xch=xch))
EV=lambda n,f:f"+{n}: Ev.Every(j => {{{f} == True{{}} : Bool}})"
UH=[('hqa','Tt.so(I.s.answers(l, w0, j), I.has(qa, j))',so(a('Qa','w0','j'),C('qa0','j'))),('hqs','Tt.so(I.s.submits(l, w0, j), I.has(qs, j))',so(a('Qs','w0','j'),C('qs0','j'))),
 ('hqc','Tt.so(I.s.cancels(l, w0, j), I.has(qc, j))',so(a('Qc','w0','j'),C('qc0','j'))),('hqf','Tt.same(I.s.first(l, w0, j), I.has(qf, j))',same(a('Fs','w0','j'),C('qf0','j')))]
RN=RP.replace(', +e: U32','')
side_op('unheard',lambda s:f"L.Side.unheard({s})",dict({n:((lambda A,*x:F),(lambda n:(lambda s,*w:f"Qu.none.{n}({', '.join((s,)+w)})"))(n)) for n in ('Qa','Qs','Qc','Fs','Wd')}),RN,[EV(n,t) for n,t,_ in UH],
 [(['j'],f,f"Ev.out(j => {{{t} == True{{}} : Bool}}, {n}, {{j}})") for n,t,f in UH],(xr(row=False),xr()),rows(off=True),pfy(rows()),dict(CT,**CR))
KH=[('hqa','Tt.so(I.s.answers(l, w0, j) || I.has(qa, j), I.in_queue(I.answers(n1), j))',so(orr(a('Qa','w0','j'),C('qa0','j')),C('na0','j'))),('hqs','Tt.so(I.s.submits(l, w0, j) || I.has(qs, j), I.in_queue(I.submits(n1), j))',so(orr(a('Qs','w0','j'),C('qs0','j')),C('ns0','j'))),
 ('hqc','Tt.so(I.s.cancels(l, w0, j) || I.has(qc, j), I.in_queue(I.cancels(n1), j))',so(orr(a('Qc','w0','j'),C('qc0','j')),C('nc0','j'))),('hqf',f"Tt.so(I.has(qf, j), I.x.over({xr()}, w0))",so(C('qf0','j'),a('Xo','w0')))]
side_op('keep',lambda s:f"L.Side.with_news({s}, n1)",{n:((lambda q:(lambda A,j:C2(q,j)))(q),(lambda n:(lambda s,*w:f"Qu.news.{n}({s}, n1, {w[0]})"))(n)) for n,q in (('Qa','na0'),('Qs','ns0'),('Qc','nc0'))},RN.replace('+w0: L.Who, ','+w0: L.Who, +n1: L.News, '),[EV(n,t) for n,t,_ in KH],
 [(['j'],f,f"Ev.out(j => {{{t} == True{{}} : Bool}}, {n}, {{j}})") for n,t,f in KH],(xr(),xr(row=False)),rows(),pfy(rows(off=True)),dict(CT,**CR,na0='I.in_queue(I.answers(n1), {0})',ns0='I.in_queue(I.submits(n1), {0})',nc0='I.in_queue(I.cancels(n1), {0})'))
side_op('to_run',lambda s:f"L.Side.with_runs({s}, True{{}})",{'Rn':((lambda A:T),(lambda s:f"Qu.runs({s})"))},"+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, "+LISTS.replace('+ov: Maybe<&2, L.Who>, ',''),[hb('hd','Bool.not(I.s.dead(l, w0))')],[([],no(a('D','w0')),'hd')],(xo('Some{w0}'),xo('None{}')),{'Xo':lambda A,v:W('w0',v)},{'Xo':lambda A,v:(F,'{==}')},CT)
# w0 looks again which calls the other role has
side_op('to_look',lambda s:f"L.Side.with_wait({s}, L.Wait.named{{cs0, more}})",{'Nm':((lambda A,j:C2('nm0',j)),(lambda s,*w:f"Qu.look.names({s}, cs0, more, {w[0]})")),'Wak':((lambda A,j:C2('mo0',j)),(lambda s,*w:f"Qu.look.wakes({s}, cs0, more, {w[0]})")),'Wu':((lambda A:F),(lambda s:f"Qu.look.user({s}, cs0, more)"))},
 "+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, +cs0: L.Us(), +wake: L.Us(), +more: L.Us(), "+LISTS,["+hx: {L.Side.wait(L.Link.side(l, w0)) == L.Wait.named{cs0, wake} : L.Wait}",EV('hm','Tt.so(I.c.open(l, j) && (I.c.from(l, j, w0) && (I.c.silent(l, j) && (I.c.near(l, j) && I.s.wakes(l, w0, j)))), I.has(more, j))')],
 [(['j'],same(a('Nm','w0','j'),C('nm0','j')),"Qu.look.same(l, w0, cs0, wake, {j}, hx)"),([],no(a('Wu','w0')),"Qu.look.none(l, w0, cs0, wake, hx)"),(['j'],so(an(a('O','j'),a('F','j','w0'),a('An','j'),a('Nr0','j'),a('Wak','w0','j')),C('mo0','j')),"Ev.out(j => {Tt.so(I.c.open(l, j) && (I.c.from(l, j, w0) && (I.c.silent(l, j) && (I.c.near(l, j) && I.s.wakes(l, w0, j)))), I.has(more, j)) == True{} : Bool}, hm, {j})")],
 (xt(),xt()),{},{},dict(CT,nm0='I.has(cs0, {0})',mo0='I.has(more, {0})'))
# w0 hears of the new call e
X=call(r='L.Runs.new{w0}'); Y=call(r='L.Runs.at{w0}')
add(mk('begins',common(X,FLD.format(o='+is_open: Bool, +w0: L.Who, +ans: L.Answer, ')+', '),X,(xt(),xt()),
 [put(X,Y,{'N':lambda v:F,'A':lambda v:W('w0',v),'Nr0':lambda:C2('nrb')})],dict(base(C('o0'),C('an0')),**dict(runs_('new'),Nr0=lambda:C('nra'))),[([],no(W('w0','out')),'hw'),([],C('nra'),'Qu.near.new(w0, hw)'),([],C('nrb'),'Qu.near.at(w0, hw)')],[hb('hw','Bool.not(L.Who.is_same(w0, L.Who.out{}))')],
 xold={},ctx={'nra':'L.Runs.is_near(L.Runs.new{{w0}})','nrb':'L.Runs.is_near(L.Runs.at{{w0}})'}))
def alike():
    st=Step('alike','',lambda p:"m",{})
    def late(op):
        return {'Nd':lambda A,j:(A('Nd',j),f"Lo.node.of(l, m, hl, {uterm(j)})"),'Kd':lambda A,j,k:(A('Kd',j,k),f"Lo.kid.of(l, m, hl, {uterm(j)}, {uterm(k)})")}
    st.main=lambda op,i:"Lo.main.of(l, m, hl)"
    st.call=lambda op,i,c,q:f"At.of.to(l, m, {c}, {q}, Lo.calls.of(l, m, hl))"
    B=lambda x,v,q:f"Equal.sym(Bool, ({q})(Lo.bare(L.Link.side({x}, {v}))), ({q})(L.Link.side({x}, {v})), At.any.side(Bool, L.Link.side({x}, {v}), s => Lo.bare(s), {q}, {LAM14}))"
    st.side=lambda op,i,n,v,q:f"Lo.side.of(l, m, hl, {v}, {q}, Lo.see.{n}(L.Link.side(m, {v}){KB(n,q)}), Lo.see.{n}(L.Link.side(l, {v}){KB(n,q)}))"
    return step_at(st,late)
def KB(n,q):
    # the arguments of the question n, read back from its text
    pt=re.escape(QS[n]); 
    for d in ('0','1'): pt=pt.replace(re.escape('{'+d+'}'),'(?P<a%s>.+?)'%d,1)
    m=re.fullmatch(pt,q); return ''.join(', '+m.group(g) for g in sorted(m.groupdict()))
add(Oper('alike',"+l: L.Link, +d: I.Items(), +g: I.Ranks(), +m: L.Link, "+LISTS+f", +old: W.Spots(y => I.Local(l, d, g, {xt()}, y)), +hl: Lo.Alike(l, m)",[],[alike()],{},[],
 xx='',xt=(xt(),xt()),sparams="+l: L.Link, +m: L.Link",sargs="l, m",ctx=CT,consts=[],xold={}))
# ---- what a role or the outside gives: a node, a key, a call
def bare_stage(name,args,text,shapes_=None):
    st=Step(name,args,text,{})
    st.main=lambda op,i:f"Nb.{name}.main({op.T(i-1)}, {st.args})"
    st.shapes=lambda op,i:f"Nb.{name}.shapes({op.T(i-1)}, {st.args})"
    st.call=lambda op,i,c,q:f"At.of.to({op.T(i-1)}, {op.T(i)}, {c}, {q}, Nb.{name}.calls({op.T(i-1)}, {st.args}))"
    st.side=lambda op,i,n,v,q:f"At.side.eq(Bool, L.Link.side({op.T(i)}, {v}), L.Link.side({op.T(i-1)}, {v}), {q}, Nb.{name}.side({op.T(i-1)}, {st.args}, {v}))"
    return st
def noded():
    st=bare_stage('noded','n1, sh',lambda p:f"Nb.noded({p}, n1, sh)")
    def late(op):
        p=op.T(op.stages.index(st))
        return {'Nd':lambda A,j:(ite(E('n1',j),T,A('Nd',j)),f"Nb.noded.node({p}, n1, sh, {uterm(j)})"),'Kd':lambda A,j,k:(ite(E('n1',j),C2('ks0',k),A('Kd',j,k)),f"Nb.noded.kid({p}, n1, sh, {uterm(j)}, {uterm(k)})")}
    return step_at(st,late)
HK='Tt.so(I.has(L.Shape.kids(sh), j), I.l.node(l, j) && I.d.value(d, j))'
par="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +n1: U32, +sh: L.Shape, "+LISTS
add(Oper('add_node',par+f", +old: W.Spots(y => I.Local(l, d, g, {xt()}, y)), "+EV('hk',HK)+", "+hb('hi','I.d.item(d, n1)'),[],[noded()],{},
 [(['j'],so(C('ks0','j'),an(a('Nd','j'),a('Vl','j'))),f"Ev.out(j => {{{HK} == True{{}} : Bool}}, hk, {{j}})"),([],a('It','n1'),'hi')],
 xx='',xt=(xt(),xt()),sparams="+l: L.Link, +n1: U32, +sh: L.Shape",sargs="l, n1, sh",ctx=dict(CT,ks0='I.has(L.Shape.kids(sh), {0})'),consts=['n1'],xold={}))
def keyed(name,txt,val,lem):
    st=Set('w0',txt,{})
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1)
        def f(A,v,a_,b_):
            w=[uterm(a_),uterm(b_)]; u=ite(E('k1',a_),val(b_),A('Ky','w0',a_,b_))
            return ite(W('w0',v),u,A('Ky',v,a_,b_)),f"At.set.new2({p}, w0, {st.new(p)}, {uterm(v)}, {QS['Ky'].format(*w)}, {btxt(op,u)}, {lem}{w[0]}, {w[1]}))"
        return {'Ky':f}
    return step_at(st,late)
par="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, +k1: U32, +n1: U32, "+LISTS
add(Oper('add_key',par+f", +old: W.Spots(y => I.Local(l, d, g, {xt()}, y)), "+hb('hd','Bool.not(I.s.dead(l, w0))')+", "+hb('hn','I.l.node(l, n1)'),[],
 [keyed('add_key',lambda s:f"L.Side.with_keys({s}, Tr.Tree.add(~U32, L.Side.keys({s}), k1, n1))",lambda b_:E('n1',b_),"Nb.key.in(L.Link.side(l, w0), k1, n1, ")],{},
 [([],no(a('D','w0')),'hd'),([],a('Nd','n1'),'hn')],xx='',xt=(xt(),xt()),sparams="+l: L.Link, +w0: L.Who, +k1: U32, +n1: U32",sargs="l, w0, k1, n1",ctx=CT,consts=['w0','k1','n1'],xold={}))
par="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, +k1: U32, "+LISTS
add(Oper('del_key',par+f", +old: W.Spots(y => I.Local(l, d, g, {xt()}, y))",[],
 [keyed('del_key',lambda s:f"L.Side.with_keys({s}, Tr.Tree.del(~U32, L.Side.keys({s}), k1))",lambda b_:F,"Nb.key.out(L.Link.side(l, w0), k1, ")],{},
 [],xx='',xt=(xt(),xt()),sparams="+l: L.Link, +w0: L.Who, +k1: U32",sargs="l, w0, k1",ctx=CT,consts=['w0','k1'],xold={}))
# a new call e of w1, with the ticket t0. Nobody has it yet
NEWC="L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}"
def born():
    st=bare_stage('born','s0, e, '+NEWC,lambda p:f"Nb.born({p}, s0, e, {NEWC})")
    vals=dict(P=lambda:T,O=lambda:T,F=lambda v:W('w1',v),T=lambda k:E('t0',k),U=lambda k:C2('u0',k),Ui=lambda:C2('ui0'),R=lambda k:C2('r0',k),Ri=lambda:C2('ri0'),Z=lambda:T,G=lambda:F,Sp=lambda:F,Nr0=lambda:F,An=lambda:T,
      K=lambda k:E('node',k),Of=lambda:C2('of0'),Avok=lambda:T,**{n:(lambda x:F) for n in ('N','A','S','Av','Pt','Aw')})
    def late(op):
        p=op.T(op.stages.index(st))
        def ch(n):
            def f(A,j,*r):
                w=[uterm(z_) for z_ in r]
                t_=f"Nb.born.has({p}, s0, e, {NEWC}, {uterm(j)})" if n=='P' else f"Nb.born.of({p}, s0, e, {NEWC}, {uterm(j)}, {QC[n].format(*w)})"
                return ite(E(e,j),vals[n](*r),A(n,j,*r)),t_
            return f
        return {n:ch(n) for n in vals}
    return step_at(st,late)
def opened():
    st=Set('w1',lambda s:f"L.Side.with_open({s}, Tr.Tree.add(~U32, L.Side.open({s}), t0, e))",{})
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1)
        def f(A,v,t,j):
            u=ite(E('t0',t),E(e,j),A('Tk','w1',t,j))
            return ite(W('w1',v),u,A('Tk',v,t,j)),f"At.set.new2({p}, w1, {st.new(p)}, {uterm(v)}, {QS['Tk'].format(uterm(t),uterm(j))}, {btxt(op,u)}, Nb.open.in(L.Link.side({p}, w1), t0, e, {uterm(t)}, {uterm(j)}))"
        return {'Tk':f}
    return step_at(st,late)
def hung():
    st=Step('part','under, e',lambda p:f"L.Link.part({p}, under, e)",{})
    st.main=lambda op,i:f"Nb.part.main({op.T(i-1)}, under, e)"
    st.shapes=lambda op,i:f"Nb.part.shapes({op.T(i-1)}, under, e)"
    st.call=lambda op,i,c,q:f"Nb.part.keep({op.T(i-1)}, under, e, {c}, {q}, {LAM10})"
    st.side=lambda op,i,n,v,q:f"At.side.eq(Bool, L.Link.side({op.T(i)}, {v}), L.Link.side({op.T(i-1)}, {v}), {q}, Nb.part.side({op.T(i-1)}, under, e, {v}))"
    def late(op):
        i=op.stages.index(st)+1
        return {'Pt':lambda A,k,j:(ite(C2('u0',k),ite(E(e,j),A('P',k),A('Pt',k,j)),A('Pt',k,j)),f"Nb.part.parts({op.T(i-1)}, under, e, {uterm(k)}, {uterm(j)})")}
    return step_at(st,late)
X0="I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, di}"; X1="I.X{[e], [e], Nil{}, Nil{}, Nil{}, Nil{}, ov, di}"
SP="+l: L.Link, +e: U32, +s0: L.Supply, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>"
HF=[('hn','Bool.not(I.c.has(l, e))',[],no(a('P',e)),None),
 ('ht','Bool.not(I.s.open(l, w1, t0, j))',['j'],no(a('Tk','w1','t0','j')),1),
 ('hl','Bool.not(I.s.dead(l, w1))',[],no(a('D','w1')),None),
 ('ho','Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(d, node)))',[],C('of0'),None),
 ('hd','I.l.node(l, node)',[],a('Nd','node'),None),
 ('hu','Tt.so(I.is_at(under, j), I.c.at(l, j, w1) || I.c.stop(l, j, w1))',['j'],so(C('u0','j'),orr(a('A','j','w1'),a('S','j','w1'))),1),
 ('hg','Tt.so(I.is_at(under, j), I.g.less(g, j, e))',['j'],so(C('u0','j'),a('Lw','j',e)),1),
 ('hw','Bool.pick(Bool, L.Who.is_same(w1, L.Who.out{}), Bool.not(L.Link.main(l)) && (Bool.not(Maybe.is_some(&2, U32, under)) && Bool.not(Maybe.is_some(&2, U32, root))), Tt.same(Maybe.is_some(&2, U32, root), Bool.not(L.Link.main(l))) && Tt.same(Maybe.is_some(&2, U32, under), Bool.not(L.Link.main(l) && L.Who.is_same(w1, L.Who.one{}))))',[],
   ite(a('W','w1','out'),an(no(a('M')),an(no(C('ui0')),no(C('ri0')))),an(same(C('ri0'),no(a('M'))),same(C('ui0'),no(an(a('M'),a('W','w1','one')))))),None)]
HF=[(n,t.replace('Bool.pick(Bool, ','Tt.pick('),vs,f,q) for n,t,vs,f,q in HF]
HR2='{Tt.so(I.is_at(under, k), Tt.same(I.is_at(root, r), Tt.pick(I.c.from(l, k, L.Who.out{}), U32.is_eq(k, r), I.c.root(l, k, r)))) == True{} : Bool}'
class_pre=[(vs,f,n if not q else f"Ev.out(j => {{{t} == True{{}} : Bool}}, {n}, {{j}})") for n,t,vs,f,q in HF]+[(['k','r'],so(C('u0','k'),same(C('r0','r'),ite(a('F','k','out'),a('E','k','r'),a('R','k','r')))),f"Ev.out(r => {HR2}, Ev.out(k => Ev.Every(r => {HR2}), hr, {{k}}), {{r}})")]
op_=Oper('add_call',SP.replace("+l: L.Link, ","+l: L.Link, +d: I.Items(), +g: I.Ranks(), ")+", "+LISTS+f", +old: W.Spots(y => I.Local(l, d, g, {X0}, y)), "+", ".join(EV(n,t) if q else hb(n,t) for n,t,_,_,q in HF)+f", +hr: Ev.Every(k => Ev.Every(r => {HR2}))",[],[born(),opened(),hung()],{},class_pre,
 xx='',xt=(X0,X1),sparams=SP,sargs="l, e, s0, node, w1, t0, under, root",ctx=dict(CT,of0='Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(d, node)))'),consts=['e','w1','t0','node'],rs='Nil{}',
 xold={'Xr':lambda A,j:(F,f"Ed.freed.none(l, {uterm(j)})"),**{n:(lambda A,j:F) for n in ('Xs','Xt','Xp','Xa','Xb','Xf')}},
 xch={'Xs':lambda A,j:(orr(E(e,j),F),'{==}'),'Xt':lambda A,j:(orr(E(e,j),F),'{==}'),'Xr':lambda A,j:(F,f"Ed.freed.none({op_.T(3)}, {uterm(j)})"),**{n:(lambda A,j:(F,'{==}')) for n in ('Xp','Xa','Xb','Xf')}})
add(op_)
# the role that offered e hears when the other role gives it on
def nearer():
    st=Set('w0',lambda s:f"L.Side.with_near({s}, L.Marks.add(L.Side.near({s}), e))",{})
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1)
        def f(A,v,j):
            u=ite(E(e,j),T,A('Nr','w0',j))
            return ite(W('w0',v),u,A('Nr',v,j)),f"At.set.new2({p}, w0, {st.new(p)}, {uterm(v)}, {QS['Nr'].format(uterm(j))}, {btxt(op,u)}, Nb.near.in(L.Link.side({p}, w0), e, {uterm(j)}))"
        return {'Nr':f}
    return step_at(st,late)
add(Oper('add_near',"+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, +e: U32, "+LISTS+f", +old: W.Spots(y => I.Local(l, d, g, {xt()}, y))",[],[nearer()],{},[],xx='',xt=(xt(),xt()),sparams="+l: L.Link, +w0: L.Who, +e: U32",sargs="l, w0, e",ctx=CT,consts=['w0','e'],xold={}))
# e goes to w0
def worked(w):
    st=Set(w,lambda s:f"L.Side.add_work({s}, e)",{})
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1)
        def f(A,v,j):
            u=ite(E(e,j),T,A('Wk',w,j))
            return ite(W(w,v),u,A('Wk',v,j)),f"At.set.new2({p}, {w}, {st.new(p)}, {uterm(v)}, {QS['Wk'].format(uterm(j))}, {btxt(op,u)}, Nb.work.in(L.Link.side({p}, {w}), e, {uterm(j)}))"
        return {'Wk':f}
    return step_at(st,late)
X=call('True{}','L.Runs.none{}','L.Answer.none{}'); Y=call('True{}','L.Runs.new{w0}','L.Answer.none{}')
add(mk('send_new',common(X,FLD.format(o='+w0: L.Who, ')+', '),X,(X1,X0),
 [put(X,Y,{'N':lambda v:W('w0',v),'G':lambda:T,'Nr0':lambda:C2('nra'),'Z':lambda:F}),worked('w0'),push('w0','L.What.submit{}','Qs')],dict(base(T,T),**runs_('none')),
 [([],no(W('w1','w0')),'hw'),([],no(a('D','w0')),'hd'),([],so(W('w0','one'),no(a('M'))),'hm'),([],orr(W('w0','out'),W('w1','out'),a('Nr','w1',e)),'hr'),([],same(C('nra'),no(W('w0','out'))),'Qu.near.is(w0)'),(['j'],so(C('u0','j'),no(a('Sp','j'))),"Ev.out(j => {Tt.so(I.is_at(under, j), Bool.not(I.c.stops(l, j))) == True{} : Bool}, hu, {j})"),([],no(a('Nm','w1',e)),'hn')],
 [hb('hw','Bool.not(L.Who.is_same(w1, w0))'),hb('hd','Bool.not(I.s.dead(l, w0))'),hb('hm','Tt.so(L.Who.is_same(w0, L.Who.one{}), Bool.not(L.Link.main(l)))'),hb('hr','L.Who.is_same(w0, L.Who.out{}) || (L.Who.is_same(w1, L.Who.out{}) || I.s.near(l, w1, e))'),EV('hu','Tt.so(I.is_at(under, j), Bool.not(I.c.stops(l, j)))'),hb('hn','Bool.not(I.s.named(l, w1, e))')],
 consts=['e','w0','w1','t0'],rs='Nil{}',ctx={'nra':'L.Runs.is_near(L.Runs.new{{w0}})'},
 xold={'Xr':lambda A,j:(F,f"Ed.freed.none(l, {uterm(j)})"),'Xs':lambda A,j:orr(E(e,j),F),'Xt':lambda A,j:orr(E(e,j),F),**{n:(lambda A,j:F) for n in ('Xp','Xa','Xb','Xf')}},
 xch={'Xr':lambda A,j:(F,f"Ed.freed.none({OPS['send_new'].T(3)}, {uterm(j)})"),**{n:(lambda A,j:(F,'{==}')) for n in ('Xs','Xt','Xp','Xa','Xb','Xf')}}))
USES={**{n:'import ./build.bend as Nb\n' for n in ('add_node','add_key','del_key','add_call','add_near')},'send_new':'import ./build.bend as Nb\nimport ./queues.bend as Qu\n','to_look':'import ./queues.bend as Qu\n','begins':'import ./queues.bend as Qu\n','unheard':'import ./queues.bend as Qu\n','keep':'import ./queues.bend as Qu\n','to_run':'import ./queues.bend as Qu\n','take':'import ./view.bend as Vw\n','unview':'import ./view.bend as Vw\n','gone':'import ./empty.bend as Em\n','alike':'import ./look.bend as Lo\n','answer_value':'import ./rest_use.bend as Us\n','dies':'import ./end_side.bend as Dy\n','bury':'import ./unused.bend as Un\n'}
def tops(s):
    # splits 'a, b' where no bracket is open
    o=[];d=0;c=''
    for i,ch in enumerate(s):
        if ch in '([{<': d+=1
        if ch in ')]}' or (ch=='>' and s[i-1]!='-' and s[i-1]!='='): d-=1
        if ch==',' and d==0: o.append(c.strip()); c=''
        else: c+=ch
    return o+[c.strip()]
def tup(xs,end): 
    for x in reversed(xs): end=f"Tuple{{{x}, {end}}}"
    return end
def whole(op):
    ps=[p[1:].split(': ',1) for p in tops(op.params)]; nn=[n for n,_ in ps]; k=nn.index('di' if 'di' in nn else 'ov' if 'ov' in nn else 'bs')+1
    data,hy=ps[:k],ps[k:]; n=op.name; N=n.replace('_','.'); fs=', '.join('+'+a_ for a_,_ in data); vs=', '.join(a_ for a_,_ in data)
    lam=f"I.Local({op.T(op.n)}, d, g, {op.xt[1]}, y)"
    ty='Unit'
    for _,t_ in reversed(hy): ty=f"K.P2({t_}, {ty})"
    o=f"\n# All of them\n# -----------\n\ntype {n}.All is Data:\n  {n}.All{{{', '.join(f'{a_}: {b}' for a_,b in data)}}}\n"
    o+=f"\ndef {n}.know(q: {n}.All) -> Data:\n  match q:\n    case {n}.All{{{fs}}}:\n      {ty}\n"
    o+=f"\ndef {n}.goal(q: {n}.All, y: I.Spots) -> Data:\n  match q:\n    case {n}.All{{{fs}}}:\n      {lam}\n"
    a_=vs+', '+', '.join(h for h,_ in hy)+', v, c, k, r'
    o+=f"\ndef {n}.each(+q: {n}.All, +hs: {n}.know(q), +y: I.Spots) -> {n}.goal(q, y):\n  match q hs y:\n    case {n}.All{{{fs}}} {tup(['+'+h for h,_ in hy],'_')} I.Spots{{+v, +c, +k, +r}}:\n      {tup([f'{n}.{c}({a_})' for c in CLS],'Unit{}')}\n"
    o+=f"\n# the step keeps all clauses\ndef {n}({op.params}) -> W.Spots(y => {lam}):\n  Ge.in(~{n}.All, ~{n}.know, ~{n}.goal, ~{n}.each, {n}.All{{{vs}}}, {tup([h for h,_ in hy],'Unit{}')})\n"
    return o
if __name__=='__main__':
    used=json.load(open('used.json')) if os.path.exists('used.json') else {}
    HEAD='''# Generated by tools of the proof, never by hand: the clauses of the invariant after one small change
# ==================================================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./atoms.bend as At
import ./laws.bend as La
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./edits.bend as Ed
import ./every.bend as Ev
__USE__'''
    for nm in sys.argv[1:]:
        op=OPS[nm]; out=[HEAD.replace('__USE__',USES[nm] if nm in USES else ''),op.defs()]; bad=0; stats=[]; GL=GOALS.get(nm)
        for cl in (GL or CLS):
            g,c=run(op,cl,goalf=GL and GL[cl])
            if g is None: print(nm,cl,'FAILS',c[:int(os.environ.get('SHOW','12'))]); bad+=1; continue
            t,nb,nf=proof(op,cl,g,c,used,GL and btxt(op,g)); out.append('\n'+t); stats.append((nb,nf,cl))
        args='l, d, g, e'
        if not GL: out.append(whole(op))
        open(BASE+nm+'.bend','w').write(''.join(out))
        json.dump(used,open('used.json','w'))
        print(nm,'fails',bad,'most bools',sorted(stats)[-4:],len(''.join(out)))
