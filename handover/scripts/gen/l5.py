from emit import *
S_=lambda *x:('s','')+x
FLD="+node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, {o}+parts: L.Marks(), +away: L.Marks()"
def call(o='is_open',r='runs',an_='ans',pt='parts',aw='away'): return f"L.Call{{node, w1, t0, under, root, {o}, {r}, {an_}, {pt}, {aw}}}"
XT="I.X{{{0}, {1}, {2}, {3}, ov, di}}"
def xt(cs='cs',zs='zs',rs='rs',ps='ps'): return XT.format(cs,zs,rs,ps)
CT={'u0':'I.is_at(under, {0})','r0':'I.is_at(root, {0})','ui0':'Maybe.is_some(&2, U32, under)','ri0':'Maybe.is_some(&2, U32, root)','o0':'is_open','an0':'L.Answer.is_none(ans)','av0':'I.Answer.at(ans, {0})',
'pt0':'L.Dict.has(~Unit, parts, {0})','aw0':'L.Dict.has(~Unit, away, {0})','cs0':'I.has(cs, {0})','zs0':'I.has(zs, {0})','ps0':'I.has(ps, {0})',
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
def common(X,extra=''): return f"+l: L.Link, +d: I.Items(), +g: I.Ranks(), +e: U32, {extra}+cs: L.Us(), +zs: L.Us(), +rs: L.Us(), +ps: L.Us(), +ov: Maybe<&2, L.Who>, +di: Maybe<&2, L.Who>"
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
 [nop,([],orr(C('o0'),C('zs0',e)),'ho')],[hop,'+ho: {(is_open || I.has(zs, e)) == True{} : Bool}'],xold=dict(OLDX,Xt=lambda A,j:A('zs0',j)),xch=dict(RX,Xt=lambda A,j:(A('zs0',j),'{==}'))))
X=call(r='L.Runs.at{w0}'); Y=call(r='L.Runs.stop{w0}')
NX='List.append(&2, U32, Tr.Tree.keys(~Unit, parts), cs)'
add(mk('stop_at',common(X,FLD.format(o='+is_open: Bool, +w0: L.Who, +ans: L.Answer, ')+', '),X,(xt('Con{e, cs}'),xt(NX)),
 [put(X,Y,{'A':lambda v:F,'S':lambda v:W('w0',v),'G':lambda:F,'Nr0':lambda:F,'Sp':lambda:T}),push('w0','L.What.cancel{}','Qc')],dict(base(C('o0'),C('an0')),**runs_('at')),
 [nop],[hop,'+hf: Ks.Fit(Unit, parts)'],xold=OLDX,xch={'Xs':lambda A,j:(orr(C2('pt0',j),A('cs0',j)),f"At.in.parts(parts, cs, {j}, hf)")}))
C2=lambda n,*x:('s','',n)+x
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
'''
    for nm in sys.argv[1:]:
        op=OPS[nm]; out=[HEAD,op.defs()]; bad=0; stats=[]
        for cl in CLS:
            g,c=run(op,cl)
            if g is None: print(nm,cl,'FAILS',c[:70]); bad+=1; continue
            t,nb,nf=proof(op,cl,g,c,used); out.append('\n'+t); stats.append((nb,nf,cl))
        args='l, d, g, e'
        open(BASE+nm+'.bend','w').write(''.join(out))
        json.dump(used,open('used.json','w'))
        print(nm,'fails',bad,'most bools',sorted(stats)[-4:],len(''.join(out)))
