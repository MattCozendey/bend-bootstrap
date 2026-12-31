# Makes Machine/proofs/host/may_walk.bend from walk.bend: the same way, where each turn says too which words of control it may touch. Run it again when walk.bend changes.
import re
D='src/Targets/Spirv/Machine/proofs/host/'
s=open(D+'walk.bend').read()
defs=re.split(r'(?m)^(?=def )',s)
by={}
for d in defs[1:]:
    n=re.match(r'def ([\w.]+)',d)[1]
    d=re.sub(r'(?m)^#.*\n','',d).rstrip()+'\n'
    by[n]=d
SAME=['Vs','MS','Host','Gap','Turned','Has','Le','size','is_on','reqs','vars','mems','ended','off','Start','succ.no','more']
KEEP=['Walk','Link','Good','on.good','gap','next.if','next.good','ask.good','pages.good','halt.good','said.good','serve.good','over.good','turn.good','step.on','step','walk.link','walk.at','walk.next','walk.to','walk']
def one(x,a,b,n=1):
    assert x.count(a)==n,(a,x.count(a)); return x.replace(a,b)
R='Md.Rest{ts, gs, Nil{}, q}'
for n in ('Walk','Link'): by[n]=one(by[n],'Turned(vs, v, us, u)','K.P2(Turned(vs, v, us, u), May(vs, v))')
t=by['turn.good']; t=one(t,'+q: Md.Bytes())','+q: Md.Bytes(), +o: May(vs, v))'); t=one(t,'(True{}, e)','(True{}, (e, o))'); by['turn.good']=t
t=by['step.on']; t=one(t,'+q: Md.Bytes())','+q: Md.Bytes(), +o: {Hm.Run.may(run, vs, v, %s) == True{} : Bool})'%R)
t=t.replace('match run:','match run o:').replace('case Some{0}:','case Some{0} _:').replace('case None{}:','case None{} _:')
t=re.sub(r'(case Some\{U32\{.*\}\}):',r'\1 +o0:',t)
t=re.sub(r'turn\.good\((.*)\)',r'turn.good(\1, may.of(vs, v, %s, o0))'%R,t); by['step.on']=t
t=by['step']; t=one(t,'+q: Md.Bytes())','+q: Md.Bytes(), +o: {Hm.Cfg.may(Md.Cfg.on{vs, v, b, %s}) == True{} : Bool})'%R); t=one(t,'vs, v, most, q)\n','vs, v, most, q, o)\n'); by['step']=t
t=by['walk.next']
t=one(t,'  ih: @+us','  +o: {Hm.Steps.may(p, d, most) == True{} : Bool}, ih: @+us')
t=one(t,'{reqs(c) == q1 : Md.Bytes()} -> Walk(p, us, u, most, ws, w)) -> Walk(1n+p','{reqs(c) == q1 : Md.Bytes()} -> {Hm.Steps.may(p, Start(us, u, b, ts, gs, q1), most) == True{} : Bool} -> Walk(p, us, u, most, ws, w)) -> Walk(1n+p')
i=re.search(r'\n(\s+)walk\.at\(b1',t); ind=i[1]
t=t.replace('\n'+ind+'walk.at(b1','\n'+ind+'+o1 = {(%e : {Hm.Steps.may(p, Md.Cfg.on{us, u, b, Md.Rest{ts, gs, _, q1}}, most) == True{} : Bool}; o) : {Hm.Steps.may(p, Start(us, u, b, ts, gs, q1), most) == True{} : Bool}}\n'+ind+'walk.at(b1')
t=one(t,'ih(us)(u)(b)(ts)(gs)(q1)(i))','l => ih(us)(u)(b)(ts)(gs)(q1)(i)(l)(o1))'); by['walk.next']=t
t=by['walk.to']
t=one(t,'+eq: {reqs(c) == q : Md.Bytes()})','+eq: {reqs(c) == q : Md.Bytes()}, +o: {Hm.Steps.may(k, Start(vs, v, b, ts, gs, q), most) == True{} : Bool})')
A='Hm.Cfg.may(Start(vs, v, b, ts, gs, q)), Hm.Steps.may(p, Md.Step(Start(vs, v, b, ts, gs, q), most), most), o'
t=one(t,'step(b, ts, gs, vs, v, most, q), h, ','step(b, ts, gs, vs, v, most, q, K.and.l(%s)), h, K.and.r(%s), '%(A,A))
t=one(t,'+i => +e => walk.to(p, most, c, y, ws, w, ew, em, us, u, b1, ts1, gs1, q1, i, e)','+i => +e => +o1 => walk.to(p, most, c, y, ws, w, ew, em, us, u, b1, ts1, gs1, q1, i, e, o1)'); by['walk.to']=t
t=by['walk']; t=one(t,' : Md.Cfg}) -> Walk',' : Md.Cfg}, +o: {Hm.Steps.may(k, Start(vs, v, b, ts, gs, q), most) == True{} : Bool}) -> Walk'); t=one(t,'q, h, {==})','q, h, {==}, o)'); by['walk']=t
head=s[:s.index('\n\n#') if '\n\n#' in s else 0]
imp='\n'.join(l for l in s.split('\n') if l.startswith('import '))+'\nimport ../may_early.bend as Ea\nimport ../may.bend as My\nimport ./sure.bend as Su\nimport ./may.bend as Hm\nimport ./walk.bend as Hw\n'
out=imp+'''
# The turns of a walk, with the words of control that they may touch
# ==================================================================
#
# MADE from ./walk.bend by handover/inside/may_walk.py. Walk is the one there, and each turn of it says too that it touches only what a turn may touch (../may_early.bend). LEMMA walk: the steps of the host between two states are such
# turns and ends of dispatches, when each step may touch what it does (Steps.may of ./may.bend).

def May(+vs: Vs(), +v: Mm.Buffers) -> Data:
  {Ea.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, v)) == True{} : Bool}

def may.of(+vs: Vs(), +v: Mm.Buffers, +r: Md.Rest, o: {Su.Turn.may(vs, v, r) == True{} : Bool}) -> May(vs, v):
  K.and.l(Ea.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, v)), My.Touches.may(Su.Turn.two(vs), Su.Turn.touches(vs, v)) || Su.Early(vs, r), o)

'''+'\n'.join(by[n] for n in KEEP)
for n in SAME: out=re.sub(r'(?<![\w.])%s\((?=[^\n]*)'%re.escape(n),'Hw.%s('%n,out)
open(D+'may_walk.bend','w').write(out)
