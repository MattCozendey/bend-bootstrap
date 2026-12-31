# the steps of what a role says: python3 l3.py OP.. writes them as l5.py does
import l4
from l4 import *
RU='import ./rests.bend as Rq\n'
LNO=LISTS.replace('+ov: Maybe<&2, L.Who>, ','')
PW="+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w0: L.Who, "
# the step of w0 is taken in
side_op('to_taken',lambda s:f"L.Side.with_runs({s}, False{{}})",{'Rn':((lambda A:F),(lambda s:f"Rq.runs({s})"))},PW+LNO,
 [hb('hu','Tt.so(I.s.waits_user(l, w0), L.Link.main(l) && L.Who.is_same(w0, L.Who.one{}))')],[([],so(a('Wu','w0'),an(a('M'),W('w0','one'))),'hu')],
 (xo('None{}'),xo('Some{w0}')),{'Xo':lambda A,v:F},{'Xo':lambda A,v:(W('w0',v),'{==}')},CT)
# the step of w0 is taken in, and its wait is gone. Before it, it named no call
QU='L.Side.with_wait(L.Side.with_runs({0}, False{{}}), L.Wait.none{{}})'
side_op('to_quit',lambda s:QU.format(s),{'Rn':((lambda A:F),(lambda s:f"Rq.quit.runs({s})")),'Nm':((lambda A,j:F),(lambda s,j:f"Rq.quit.names({s}, {j})")),'Wak':((lambda A,j:F),(lambda s,j:f"Rq.quit.wakes({s}, {j})")),'Wu':((lambda A:F),(lambda s:f"Rq.quit.user({s})"))},PW+LNO,
 [EV('hn','Bool.not(I.s.named(l, w0, j))'),hb('hu','Bool.not(I.s.word(l, w0))')],[(['j'],no(a('Nm','w0','j')),"Ev.out(j => {Bool.not(I.s.named(l, w0, j)) == True{} : Bool}, hn, {j})"),([],no(a('Wd','w0')),'hu')],
 (xo('None{}'),xo('None{}')),{'Xo':lambda A,v:F},{'Xo':lambda A,v:(F,'{==}')},CT)
USES['to_quit']=RU
# a row of w0 with nothing in it
LND=LISTS.replace(', +di: I.Due','')
def xd(row): return "I.X{cs, zs, rs, os, ps, bs, ov, I.Due{None{}, "+("Some{I.Row{w0, Nil{}, Nil{}, Nil{}, Nil{}}}" if row else "None{}")+"}}"
R4=('Ra','Rs','Rc','Rf')
yes={**{n:(lambda A,v,j:(F,f"Rq.and.no(L.Who.is_same(w0, {uterm(v)}))")) for n in R4},'Xd':lambda A,v:(F,'{==}')}
noo={**{n:(lambda A,v,j:(F,'{==}')) for n in R4},'Xd':lambda A,v:(F,'{==}')}
for nm,x0,x1 in(('to_due',False,True),('due_no',True,False)):
    add(Oper(nm,PW+LND+f", +old: W.Spots(y => I.Local(l, d, g, {xd(x0)}, y))",[],[],{},[],xx='',xt=(xd(x0),xd(x1)),sparams='+l: L.Link',sargs='l',ctx=CT,consts=['w0'],xold=yes if x0 else noo,xch=yes if x1 else noo))
# the last word of w0: what it waits for now
RC=dict(CT,nm0='I.has(I.Wait.names(wt), {0})',wk0='I.has(I.Wait.wakes(wt), {0})',wu0='I.is_user(wt)',mw0='L.Dict.has(~Unit, aw, {0})',fi0='I.has(fi, {0})')
RH=[('hn','Tt.so(I.has(I.Wait.names(wt), j), L.Dict.has(~Unit, aw, j) && (I.c.open(l, j) && (I.c.from(l, j, w0) && Tt.so(I.c.silent(l, j) && I.c.near(l, j), I.has(I.Wait.wakes(wt), j)))))',
      so(C('nm0','j'),an(C('mw0','j'),a('O','j'),a('F','j','w0'),so(an(a('An','j'),a('Nr0','j')),C('wk0','j'))))),
    ('ha','Tt.so(L.Dict.has(~Unit, aw, j), I.has(I.Wait.names(wt), j))',so(C('mw0','j'),C('nm0','j'))),
    ('hf','Tt.so(I.has(fi, j), L.Dict.has(~Unit, aw, j))',so(C('fi0','j'),C('mw0','j'))),
    ('hh','Tt.so(L.Dict.has(~Unit, aw, j) && Bool.not(I.c.silent(l, j)), I.has(fi, j))',so(an(C('mw0','j'),no(a('An','j'))),C('fi0','j')))]
R3=lambda k:(lambda s,*w:f"Rq.{k}({', '.join((s,'wt','aw','fi')+w)})")
def xe(ov): return f"I.X{{cs, zs, rs, os, Nil{{}}, bs, {ov}, I.Due{{None{{}}, None{{}}}}}}"
def rested():
    par=PW+"+wt: L.Wait, +aw: L.Marks(), +fi: L.Us(), "+LND.replace(", +ov: Maybe<&2, L.Who>","").replace("+ps: L.Us(), ","")
    side_op('rested',lambda s:f"L.Side.rests({s}, wt, aw, fi)",{'Nm':((lambda A,j:C2('nm0',j)),R3('names')),'Wak':((lambda A,j:C2('wk0',j)),R3('wakes')),'Wu':((lambda A:C2('wu0')),R3('user')),'Aws':((lambda A,j:C2('mw0',j)),R3('awaits')),'Fs':((lambda A,j:C2('fi0',j)),R3('first'))},
     par,[EV(n,t) for n,t,_ in RH]+[hb('hu','Tt.so(I.is_user(wt), L.Link.main(l) && L.Who.is_same(w0, L.Who.one{}))'),hb('hw','Bool.not(L.Who.is_same(w0, L.Who.out{}))'),hb('hd','Bool.not(I.s.word(l, w0))')],
     [(['j'],f,f"Ev.out(j => {{{t} == True{{}} : Bool}}, {n}, {{j}})") for n,t,f in RH]+[([],so(C('wu0'),an(a('M'),W('w0','one'))),'hu'),([],no(W('w0','out')),'hw'),([],no(a('Wd','w0')),'hd')],
     (xe('Some{w0}'),xe('None{}')),{**noo,'Xp':lambda A,j:(F,'{==}'),'Xo':lambda A,v:W('w0',v)},{**noo,'Xp':lambda A,j:(F,'{==}'),'Xo':lambda A,v:(F,'{==}')},RC)
    op=OPS['rested']; op.sparams+=', +wt: L.Wait, +aw: L.Marks(), +fi: L.Us()'; op.sargs+=', wt, aw, fi'
rested()
for n in('to_taken','to_due','due_no','rested'): USES[n]=RU

# ---- a new call e of w1, a part of under. Nobody has it, and it is to be closed for the time being
NEWC="L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}"
def bare_stage(name,args,text):
    st=Step(name,args,text,{})
    st.main=lambda op,i:f"Nb.{name}.main({op.T(i-1)}, {st.args})"
    st.shapes=lambda op,i:f"Nb.{name}.shapes({op.T(i-1)}, {st.args})"
    st.call=lambda op,i,c,q:f"At.of.to({op.T(i-1)}, {op.T(i)}, {c}, {q}, Nb.{name}.calls({op.T(i-1)}, {st.args}))"
    st.side=lambda op,i,n,v,q:f"At.side.eq(Bool, L.Link.side({op.T(i)}, {v}), L.Link.side({op.T(i-1)}, {v}), {q}, Nb.{name}.side({op.T(i-1)}, {st.args}, {v}))"
    return st
def born():
    st=bare_stage('born','s0, e, '+NEWC,lambda p:f"Nb.born({p}, s0, e, {NEWC})")
    vals=dict(P=lambda:T,O=lambda:T,F=lambda v:W('w1',v),T=lambda k:E('t0',k),U=lambda k:C2('u0',k),Ui=lambda:C2('ui0'),R=lambda k:C2('r0',k),Ri=lambda:C2('ri0'),Z=lambda:T,G=lambda:F,Sp=lambda:F,Nr0=lambda:F,An=lambda:T,
      K=lambda k:E('node',k),Of=lambda:C2('of0'),Avok=lambda:T,**{n:(lambda *x:F) for n in ('N','A','S','Av','Pt','Aw')})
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
def opened2():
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
X0="I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, di}"; X1="I.X{Nil{}, [e], Nil{}, Nil{}, [e], Nil{}, ov, di}"
SP="+l: L.Link, +e: U32, +s0: L.Supply, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>"
HF=[('hn','Bool.not(I.c.has(l, e))',[],no(a('P',e)),None),
 ('ht','Bool.not(I.s.open(l, w1, t0, j))',['j'],no(a('Tk','w1','t0','j')),1),
 ('hl','Bool.not(I.s.dead(l, w1))',[],no(a('D','w1')),None),
 ('ho','Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(d, node)))',[],C('of0'),None),
 ('hd','I.l.node(l, node)',[],a('Nd','node'),None),
 ('hv',f"I.s.runs(l, w1) || I.x.over({X0}, w1)",[],orr(a('Rn','w1'),a('Xo','w1')),None),
 ('hu','Tt.so(I.is_at(under, j), I.c.at(l, j, w1) || I.c.stop(l, j, w1))',['j'],so(C('u0','j'),orr(a('A','j','w1'),a('S','j','w1'))),1),
 ('hg','Tt.so(I.is_at(under, j), I.g.less(g, j, e))',['j'],so(C('u0','j'),a('Lw','j',e)),1),
 ('hw','Bool.not(L.Who.is_same(w1, L.Who.out{})) && (Tt.same(Maybe.is_some(&2, U32, root), Bool.not(L.Link.main(l))) && Tt.same(Maybe.is_some(&2, U32, under), Bool.not(L.Link.main(l) && L.Who.is_same(w1, L.Who.one{}))))',[],
   an(no(a('W','w1','out')),same(C('ri0'),no(a('M'))),same(C('ui0'),no(an(a('M'),a('W','w1','one'))))),None)]
HR2='{Tt.so(I.is_at(under, k), Tt.same(I.is_at(root, r), Tt.pick(I.c.from(l, k, L.Who.out{}), U32.is_eq(k, r), I.c.root(l, k, r)))) == True{} : Bool}'
pre=[(vs,f,n if not q else f"Ev.out(j => {{{t} == True{{}} : Bool}}, {n}, {{j}})") for n,t,vs,f,q in HF]+[(['k','r'],so(C('u0','k'),same(C('r0','r'),ite(a('F','k','out'),a('E','k','r'),a('R','k','r')))),f"Ev.out(r => {HR2}, Ev.out(k => Ev.Every(r => {HR2}), hr, {{k}}), {{r}})")]
op_=Oper('told_came',SP.replace("+l: L.Link, ","+l: L.Link, +d: I.Items(), +g: I.Ranks(), ")+", +ov: Maybe<&2, L.Who>, +di: I.Due"+f", +old: W.Spots(y => I.Local(l, d, g, {X0}, y)), "+", ".join(EV(n,t) if q else hb(n,t) for n,t,_,_,q in HF)+f", +hr: Ev.Every(k => Ev.Every(r => {HR2}))",[],[born(),opened2()],{},pre,
 xx='',xt=(X0,X1),sparams=SP,sargs="l, e, s0, node, w1, t0, under, root",ctx=dict(CT,of0='Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(d, node)))'),consts=['e','w1','t0','node'],rs='Nil{}',
 xold={'Xr':lambda A,j:(F,f"Ed.freed.none(l, {uterm(j)})"),**{n:(lambda A,j:F) for n in ('Xs','Xt','Xp','Xa','Xb','Xf')}},
 xch={'Xp':lambda A,j:(orr(E(e,j),F),'{==}'),'Xt':lambda A,j:(orr(E(e,j),F),'{==}'),'Xr':lambda A,j:(F,f"Ed.freed.none({op_.T(2)}, {uterm(j)})"),**{n:(lambda A,j:(F,'{==}')) for n in ('Xs','Xa','Xb','Xf')}})
add(op_)
# its parent lists it
XH="I.X{Nil{}, zs, Nil{}, Nil{}, ps, Nil{}, ov, di}"
oh=Oper('told_hang',"+l: L.Link, +d: I.Items(), +g: I.Ranks(), +e: U32, +under: Maybe<&2, U32>, +zs: L.Us(), +ps: L.Us(), +ov: Maybe<&2, L.Who>, +di: I.Due"+f", +old: W.Spots(y => I.Local(l, d, g, {XH}, y)), "+hb('ho','I.c.open(l, e)')+", "+EV('hu','Tt.so(I.is_at(under, j), I.c.under(l, e, j))'),[],[hung()],{},
 [([],a('O',e),'ho'),(['j'],so(C('u0','j'),a('U',e,'j')),"Ev.out(j => {Tt.so(I.is_at(under, j), I.c.under(l, e, j)) == True{} : Bool}, hu, {j})")],
 xx='',xt=(XH,XH),sparams="+l: L.Link, +e: U32, +under: Maybe<&2, U32>",sargs="l, e, under",ctx=CT,consts=['e'],rs='Nil{}',
 xold={'Xr':lambda A,j:(F,f"Ed.freed.none(l, {uterm(j)})"),**{n:(lambda A,j:F) for n in ('Xs','Xa','Xb','Xf')}},
 xch={'Xr':lambda A,j:(F,f"Ed.freed.none({oh.T(1)}, {uterm(j)})"),**{n:(lambda A,j:(F,'{==}')) for n in ('Xs','Xa','Xb','Xf')}})
add(oh); USES['told_hang']='import ./build.bend as Nb\n'
# e stays: its parent lists it, and nobody waits in vain
flat('told_part',xt(ps='Con{e, ps}'),xt(),[(['k'],so(an(a('O',e),a('U',e,'k')),a('Pt','k',e)),"Ev.out(j => {Tt.so(I.c.open(l, e) && I.c.under(l, e, j), I.c.part(l, j, e)) == True{} : Bool}, hl, {k})"),
  (['k'],so(an(a('O',e),a('U',e,'k'),a('Sp','k')),no(a('An',e))),"Ev.out(j => {Tt.so(I.c.open(l, e) && (I.c.under(l, e, j) && I.c.stops(l, j)), Bool.not(I.c.silent(l, e))) == True{} : Bool}, hs, {k})")],
 [EV('hl','Tt.so(I.c.open(l, e) && I.c.under(l, e, j), I.c.part(l, j, e))'),EV('hs','Tt.so(I.c.open(l, e) && (I.c.under(l, e, j) && I.c.stops(l, j)), Bool.not(I.c.silent(l, e)))')],xold={'Xp':con('ps','e')},xch={'Xp':plain('ps')})
USES['told_came']='import ./build.bend as Nb\n'
src=open('l5.py').read(); i=src.index("    HEAD='''"); l4.HEAD=src[i+len("    HEAD='''"):src.index("'''",i+15)]
if __name__=='__main__':
    for nm in sys.argv[1:]: go(nm)
