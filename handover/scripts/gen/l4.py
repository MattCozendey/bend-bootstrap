# the steps of what a side says: python3 l4.py OP.. writes them as l5.py does
import l5, emit, prove, re
from l5 import *
# a state can have other items (D) and other depths (G)
def atxt2(op,f):
    st,n,args=f[1],f[2],[WHO.get(x,x) for x in f[3:]]
    if n in op.ctx: return op.ctx[n].format(*args)
    kind,t=ATOMS[n]; i=0 if st=='' else int(st)
    d,g=getattr(op,'dg',{}).get(i,('d','g')) if st!='' else ('d','g')
    m={'l':op.T(i),'d':d,'g':g,'x':op.X(i)}
    return t.format(*[m[q] for q in kind]+args)
emit.atxt=atxt2; l5.atxt=atxt2
CTn=lambda *x:('s','')+x
# ---- the block n1 comes with the shape sh and says it
IT='Ar.items(d, n1, it)'
def enter():
    st=Step('enter','n1, sh',lambda p:f"Ar.entered({p}, n1, sh)",{})
    def late(op):
        return {'Nd':lambda A,j:(ite(E('n1',j),T,A('Nd',j)),f"Ar.enter.node(l, n1, sh, {uterm(j)})"),
         'Kd':lambda A,j,k:(ite(E('n1',j),C2('hk0',k),A('Kd',j,k)),f"Ar.enter.kid(l, n1, sh, {uterm(j)}, {uterm(k)})"),
         'It':lambda A,j:(ite(E('n1',j),T,A('It',j)),f"Ar.items.item(d, n1, it, {uterm(j)})"),
         'Vl':lambda A,j:(ite(E('n1',j),C2('iv'),A('Vl',j)),f"Ar.items.value(d, n1, it, {uterm(j)})"),
         'Of':lambda A,j:(ite(A('K',j,'n1'),C2('ic'),A('Of',j)),f"Ar.enter.offer(l, d, n1, sh, it, {uterm(j)})"),
         'Avok':lambda A,j:(ite(A('Av',j,'n1'),C2('iv'),A('Avok',j)),f"Ar.enter.answer(l, d, n1, sh, it, {uterm(j)})")}
    st.main=lambda op,i:"Ar.enter.main(l, n1, sh)"
    st.call=lambda op,i,c,q:f"At.of.to(l, {op.T(1)}, {c}, {q}, Ar.enter.calls(l, n1, sh))"
    st.side=lambda op,i,n,v,q:f"At.side.eq(Bool, L.Link.side({op.T(1)}, {v}), L.Link.side(l, {v}), {q}, Ar.enter.side(l, n1, sh, {v}))"
    return step_at(st,late)
par="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +n1: U32, +sh: L.Shape, +it: Bo.Item, "+LISTS
HK="{Tt.so(I.has(L.Shape.kids(sh), j), I.l.node(l, j) && I.d.value(d, j)) == True{} : Bool}"
add(Oper('enter',par+f", +old: W.Spots(y => I.Local(l, d, g, {xt()}, y)), "+hb('hn','Bool.not(I.l.node(l, n1))')+f", +hk: Ev.Every(j => {HK})",[],[enter()],{},
 [([],no(a('Nd','n1')),'hn'),(['j'],so(a('hk0','j'),an(a('Nd','j'),a('Vl','j'))),f"Ev.out(j => {HK}, hk, {{j}})")],
 xx='',xt=(xt(),xt()),sparams="+l: L.Link, +n1: U32, +sh: L.Shape",sargs="l, n1, sh",ctx=dict(CT,hk0='I.has(L.Shape.kids(sh), {0})',iv='Ar.is.val(it)',ic='Ar.is.call(it)'),consts=['n1'],xold={},dg={1:(IT,'g')},states=('It','Vl')))
# ---- a key of w0
def key(name,val,txt,lem):
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1)
        def f(A,v,a_,b_):
            w=[uterm(a_),uterm(b_)]; u=ite(E('k1',a_),val(b_),A('Ky','w0',a_,b_))
            return ite(W('w0',v),u,A('Ky',v,a_,b_)),f"At.set.new2({p}, w0, {st.new(p)}, {uterm(v)}, {QS['Ky'].format(*w)}, {btxt(op,u)}, {lem}, {w[0]}, {w[1]}))"
        return {'Ky':f}
    st=Set('w0',txt,{}); return step_at(st,late)
sd='L.Link.side(l, w0)'
par="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, +k1: U32, "
add(Oper('key',par+"+n1: U32, "+LISTS+f", +old: W.Spots(y => I.Local(l, d, g, {xt()}, y)), "+hb('hn','I.l.node(l, n1)')+", "+hb('hd','Bool.not(I.s.dead(l, w0))'),[],
 [key('key',lambda b:E('n1',b),lambda s:f"L.Side.with_keys({s}, Tr.Tree.add(~U32, L.Side.keys({s}), k1, n1))",f"Ar.key.at({sd}, k1, n1")],{},[([],a('Nd','n1'),'hn'),([],no(a('D','w0')),'hd')],
 xx='',xt=(xt(),xt()),sparams="+l: L.Link, +w0: L.Who, +k1: U32, +n1: U32",sargs="l, w0, k1, n1",ctx=CT,consts=['w0','k1','n1'],xold={}))
add(Oper('unkey',par+LISTS+f", +old: W.Spots(y => I.Local(l, d, g, {xt()}, y))",[],
 [key('unkey',lambda b:F,lambda s:f"L.Side.with_keys({s}, Tr.Tree.del(~U32, L.Side.keys({s}), k1))",f"Ar.unkey.at({sd}, k1")],{},[],
 xx='',xt=(xt(),xt()),sparams="+l: L.Link, +w0: L.Who, +k1: U32",sargs="l, w0, k1",ctx=CT,consts=['w0','k1'],xold={}))
# ---- the call e is new, with the ticket t0 of w1. It is a part of nothing
def opened():
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1)
        def f(A,v,a_,b_):
            w=[uterm(a_),uterm(b_)]; u=ite(E('t0',a_),E(e,b_),A('Tk','w1',a_,b_))
            return ite(W('w1',v),u,A('Tk',v,a_,b_)),f"At.set.new2({p}, w1, {st.new(p)}, {uterm(v)}, {QS['Tk'].format(*w)}, {btxt(op,u)}, Ar.open.at(L.Link.side({p}, w1), t0, e, {w[0]}, {w[1]}))"
        return {'Tk':f}
    st=Set('w1',lambda s:f"L.Side.with_open({s}, Tr.Tree.add(~U32, L.Side.open({s}), t0, e))",{}); return step_at(st,late)
class PutNew(Put):
    def side(s,op,i,n,v,q): return Put.side(s,op,i,n,v,q)
def came(vals):
    st=PutNew(None,NEW,'h',{})
    def late(op):
        i=op.stages.index(st)+1
        d_={n:(lambda n,g:(lambda A,j,*r:putnew(op,i,n,lambda A,*q:g(*q))(A,j,*r)))(n,g) for n,g in vals.items() if n!='P'}
        d_['P']=lambda A,j:(ite(E(e,j),T,A('P',j)),f"Ar.has.put(l, e, {NEW}, {uterm(j)})")
        return d_
    return step_at(st,late)
NEW="L.Call{node, w1, t0, None{}, None{}, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}"
f0=lambda *x:F
vals=dict({n:f0 for n in ('U','Ui','R','Ri','N','A','S','G','Sp','Nr0','Av','Pt','Aw','Xr')},O=lambda:T,F=lambda v:W('w1',v),T=lambda k:E('t0',k),Z=lambda:T,An=lambda:T,K=lambda n:E('node',n),Of=lambda:C2('ofn'),Avok=lambda:T,P=lambda:T)
FREE="{Bool.not(I.s.open(l, w1, t0, j)) == True{} : Bool}"
add(Oper('comes',"+l: L.Link, +d: I.Items(), +g: I.Ranks(), +e: U32, +node: U32, +w1: L.Who, +t0: U32, "+LISTS+f", +old: W.Spots(y => I.Local(l, d, g, {xt(rs='Nil{}',os='Nil{}')}, y)), "+hb('hp','Bool.not(I.c.has(l, e))')+f", +ht: Ev.Every(j => {FREE}), "+hb('hd','Bool.not(I.s.dead(l, w1))')+", "+hb('hn','I.l.node(l, node)')+", "+hb('ho','Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(d, node)))')+", "+hb('hm','(L.Link.main(l) && L.Who.is_same(w1, L.Who.one{})) || (Bool.not(L.Link.main(l)) && L.Who.is_same(w1, L.Who.out{}))'),[],
 [came(vals),opened()],{},[([],no(a('P',e)),'hp'),(['j'],no(a('Tk','w1','t0','j')),f"Ev.out(j => {FREE}, ht, {{j}})"),([],no(a('D','w1')),'hd'),([],a('Nd','node'),'hn'),([],C2('ofn'),'ho'),([],orr(an(a('M'),W('w1','one')),an(no(a('M')),W('w1','out'))),'hm')],
 xx='',xt=(xt(rs='Nil{}',os='Nil{}'),xt(zs='Con{e, zs}',rs='Nil{}',os='Nil{}')),rs='Nil{}',sparams="+l: L.Link, +e: U32, +node: U32, +w1: L.Who, +t0: U32",sargs="l, e, node, w1, t0",ctx=dict(CT,ofn='Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(d, node)))'),consts=['e','w1','t0','node'],
 xold={'Xt':lambda A,j:A('zs0',j),'Xr':lambda A,j:(F,f"Ed.freed.none(l, {uterm(j)})"),'Xa':lambda A,j:F,'Xf':lambda A,j:F},xch={'Xt':more('zs')}))
# ---- the call e goes to w0
def works():
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1)
        def f(A,v,j):
            u=ite(E(e,j),T,A('Wk','w0',j))
            return ite(W('w0',v),u,A('Wk',v,j)),f"At.set.new2({p}, w0, {st.new(p)}, {uterm(v)}, {QS['Wk'].format(uterm(j))}, {btxt(op,u)}, Ar.work.at(L.Link.side({p}, w0), e, {uterm(j)}))"
        return {'Wk':f}
    st=Set('w0',lambda s:f"L.Side.add_work({s}, e)",{}); return step_at(st,late)
X=call('True{}','L.Runs.none{}','L.Answer.none{}'); Y=call('True{}','L.Runs.new{w0}','L.Answer.none{}')
XS=(xt(zs='Con{e, zs}',rs='Nil{}',os='Nil{}'),xt(rs='Nil{}',os='Nil{}'))
HNN=f"I.s.runs(l, w1) || (I.x.over({XS[0]}, w1) || Bool.not(I.s.named(l, w1, e)))"
add(mk('sends',common(X,FLD.format(o='+w0: L.Who, ')+', '),X,XS,[put(X,Y,{'N':lambda v:W('w0',v),'G':lambda:T,'Nr0':lambda:C2('nra'),'Z':lambda:F}),works(),push('w0','L.What.submit{}','Qs')],
 dict(base(T,T),**runs_('none')),
 [([],no(a('D','w0')),'hd'),([],no(W('w1','w0')),'hw'),([],so(a('M'),no(W('w0','one'))),'hm'),([],so(C2('nra'),orr(W('w1','out'),a('Nr','w1',e))),'hr'),([],orr(a('Rn','w1'),a('Xo','w1'),no(a('Nm','w1',e))),'hs')],
 [hb('hd','Bool.not(I.s.dead(l, w0))'),hb('hw','Bool.not(L.Who.is_same(w1, w0))'),hb('hm','Tt.so(L.Link.main(l), Bool.not(L.Who.is_same(w0, L.Who.one{})))'),hb('hr','Tt.so(L.Runs.is_near(L.Runs.new{w0}), L.Who.is_same(w1, L.Who.out{}) || I.s.near(l, w1, e))'),hb('hs',HNN)],
 rs='Nil{}',ctx={'nra':'L.Runs.is_near(L.Runs.new{{w0}})'},consts=['e','w0','w1'],
 xold={'Xt':con('zs','e'),'Xr':lambda A,j:(F,f"Ed.freed.none(l, {uterm(j)})"),'Xa':lambda A,j:F,'Xf':lambda A,j:F},xch={'Xt':plain('zs')}))
# ---- the user says the word s1
def word():
    def late(op):
        i=op.stages.index(st)+1; p=op.T(i-1)
        return {'Wd':lambda A,v:(ite(W('one',v),T,A('Wd',v)),f"At.set.new2({p}, L.Who.one{{}}, {st.new(p)}, {uterm(v)}, {QS['Wd'].format()}, True{{}}, Ar.user.at(L.Link.side({p}, L.Who.one{{}}), s1))")}
    st=Set('L.Who.one{}',lambda s:f"L.Side.with_user({s}, Some{{s1}})",{}); return step_at(st,late)
add(Oper('word',"+l: L.Link, +d: I.Items(), +g: I.Ranks(), +s1: Ro.Say<L.Body>, "+LISTS+f", +old: W.Spots(y => I.Local(l, d, g, {xt()}, y)), "+hb('hm','L.Link.main(l)')+", "+hb('hu','I.s.waits_user(l, L.Who.one{})'),[],[word()],{},[([],a('M'),'hm'),([],a('Wu','one'),'hu')],
 xx='',xt=(xt(),xt()),sparams="+l: L.Link, +s1: Ro.Say<L.Body>",sargs="l, s1",ctx=CT,consts=[],xold={}))
NEWS=['enter','key','unkey','comes','sends','word']
for n in NEWS: USES[n]='import ./arrive.bend as Ar\nimport ../../body.bend as Bo\n' if n=='enter' else 'import ./arrive.bend as Ar\n'
def sort2(t): return 'W' if t in WHO or t in('v','w','w2','w0','w1','v2') else 'U'
def go(nm,write=True):
    op=OPS[nm]; back=set(STATIC); STATIC.difference_update(getattr(op,'states',()))
    out=[HEAD.replace('__USE__',USES.get(nm,'')),op.defs()]; bad=0; stats=[]; used={}
    for cl in CLS:
        g,c=run(op,cl)
        if g is None: print(nm,cl,'FAILS',c[:int(os.environ.get('SHOW','30'))]); bad+=1; continue
        t,nb,nf=proof(op,cl,g,c,used); out.append('\n'+t); stats.append((nb,nf,cl))
    out.append(whole(op)); txt=''.join(out)
    if hasattr(op,'dg'):   # the goal speaks of the new items
        d2=op.dg[1][0]
        txt=re.sub(r'(\{I\.is\.\w+\()('+re.escape(op.T(op.n))+r'), d, g',lambda m:m.group(1)+m.group(2)+', '+d2+', g',txt)
        txt=txt.replace(f"I.Local({op.T(op.n)}, d, g",f"I.Local({op.T(op.n)}, {d2}, g")
    if write and not bad: open(BASE+nm+'.bend','w').write(txt)
    STATIC.clear(); STATIC.update(back); print(nm,'fails',bad,'most bools',sorted(stats)[-3:],len(txt),flush=True)
src=open('l5.py').read(); i=src.index("    HEAD='''"); HEAD=src[i+len("    HEAD='''"):src.index("'''",i+15)]
if __name__=='__main__':
    for nm in sys.argv[1:]: go(nm)
