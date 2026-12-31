# L5 in stages. A stage: ('put'|'set'|'push', state text, who, {atom: (formula fn over (x) giving formula in atoms of the stage before, proof fn)})
from prove import *
import prove
e='e'; F=no(T)
E=lambda x,y:('s','','E',x,y); W=lambda x,y:('s','','W',x,y)
CALL=['P']+OF+['Of','Avok']   # what only the calls say
SIDE=['Tk','Wk','Nr','Aws','Fs','Qa','Qs','Qc','D','Rn','Nm','Wak','Wu','Wd','Ce','Ha','Ky']
XA=['Xs','Xt','Xp','Xo','Xd']
# questions
QC={'O':'x => L.Call.is_open(x)','F':'x => L.Who.is_same(L.Call.from(x), {0})','T':'x => U32.is_eq(L.Call.t(x), {0})','U':'x => I.is_at(L.Call.under(x), {0})','Ui':'x => Maybe.is_some(&2, U32, L.Call.under(x))',
'R':'x => I.is_at(L.Call.root(x), {0})','Ri':'x => Maybe.is_some(&2, U32, L.Call.root(x))','N':'x => L.Runs.is_new(L.Call.runs(x), {0})','A':'x => L.Runs.is_at(L.Call.runs(x), {0})','S':'x => L.Runs.is_stop(L.Call.runs(x), {0})',
'Z':'x => L.Runs.is_none(L.Call.runs(x))','G':'x => I.Runs.goes(L.Call.runs(x))','Sp':'x => I.Runs.stops(L.Call.runs(x))','Nr0':'x => L.Runs.is_near(L.Call.runs(x))','An':'x => L.Answer.is_none(L.Call.answer(x))',
'Av':'x => I.Answer.at(L.Call.answer(x), {0})','K':'x => U32.is_eq(L.Call.node(x), {0})','Pt':'x => L.Dict.has(~Unit, L.Call.parts(x), {0})','Aw':'x => L.Dict.has(~Unit, L.Call.away(x), {0})',
'Of':'x => Maybe.is_some(&2, Pa.Offer, I.offer(d, x))','Avok':'x => I.Answer.says(L.Call.answer(x), d)','P':'x => True{{}}','Xr':'x => I.there(U32, L.Call.root(x), (+r) => I.has(rs, r))'}
QS={'Tk':'s => I.is_at(Tr.Tree.get(~U32, L.Side.open(s), {0}), {1})','Wk':'s => L.Dict.has(~Unit, L.Side.work(s), {0})','Nr':'s => L.Dict.has(~Unit, L.Side.near(s), {0})','Aws':'s => L.Dict.has(~Unit, L.Side.awaits(s), {0})',
'Fs':'s => I.has(L.Side.first(s), {0})','Qa':'s => I.in_queue(I.answers(L.Side.news(s)), {0})','Qs':'s => I.in_queue(I.submits(L.Side.news(s)), {0})','Qc':'s => I.in_queue(I.cancels(L.Side.news(s)), {0})',
'D':'s => L.Side.is_dead(s)','Rn':'s => L.Side.runs(s)','Nm':'s => I.has(I.Wait.names(L.Side.wait(s)), {0})','Wak':'s => I.has(I.Wait.wakes(L.Side.wait(s)), {0})','Wu':'s => I.is_user(L.Side.wait(s))',
'Wd':'s => Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(s))','Ce':'s => I.is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(s)), {0}), {1})','Ha':'s => I.is_at(Tr.Tree.get(~U32, L.View.has(L.Side.view(s)), {0}), {1})','Ky':'s => I.is_at(Tr.Tree.get(~U32, L.Side.keys(s), {0}), {1})'}
ALL=E  # noqa
class S: 
    def __init__(s,kind,text,ch,**k): s.kind=kind;s.text=text;s.ch=ch;s.__dict__.update(k)
class O:
    def __init__(s,name,stages,pre,xs,xold,xnew,params,consts): s.__dict__.update(locals())
