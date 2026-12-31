# makes src/Targets/Spirv/Build/proofs/lane_open.bend from src/Compiler/Select/proofs/run_open.bend: from the code of Rt.turn to the first call of the turn, for a lane (Own) and a program gs, where the run stops at the first jump
# (Leg.run). Run it from the root of the repo: python3 handover/inside/lane_open.py
import re
S='src/Compiler/Select/proofs/'; s=open(S+'run_open.bend').read()
def part(n): return re.search(r'^def '+re.escape(n)+r'\([^\n]*\n(?:(?!def |# ).*\n?)*',s,re.M)[0].rstrip()+'\n'
b='\n'.join(part(n) for n in ('reg.next','Opens','opens.same','first','called','later.word','later.code','later.at','later','none','opens'))
b=b.replace('Mk.Makes(','MkQ.Makes(o, gs, h, ').replace('Mk.jump(','MkQ.jump(o, gs, ').replace('Mk.app(','MkQ.app(o, gs, ').replace('Mk.Applied(','MkQ.Applied(o, gs, h, ')
b=re.sub(r'\bSs\.Here\.(state|holds|tight|all)\(',r'SsQ.Here.\1(o, ',b).replace('Ss.Fix.fine(','SsQ.Fix.fine(o, ')
for h,ns in {'Se':'exp.loc exp.imm','Sc':'exps.con exps.one','So':'all.two','Tk':'word','Sv':'leaf.word tree.word'}.items():
    for n in ns.split(): b=b.replace(f'{h}.{n}(',f'{h}Q.{n}(o, ')
b=b.replace('St.run.one(','LtQ.run.one(o, ').replace('Nt.Ins.run(','Leg.run(').replace('Ss.Fix.fs(x)','gs')
b=re.sub(r'Nt\.Res\.ret\{Nt\.Status\.none\(\), s\}','Leg.done(Nt.Status.none(), s)',b)
b=re.sub(r'(?<![\w.])Next\.','Op.Next.',b).replace('bytes.good(','Op.bytes.good(').replace('Here.next(h)','Op.Here.next(h)')
own={'reg.next':'+o: Ow.Own','opens.same':'+o: Ow.Own, +gs: Cl.Funs(), +h: Ss.Here'}
for n in ('Opens','opens.same','first','called','later.word','later.code','later.at','later','none','opens','reg.next'):
    if n in ('called','Opens','opens.same'): p,c='+o: Ow.Own, +gs: Cl.Funs(), +h: Ss.Here','o, gs, h'
    elif n=='reg.next': p,c='+o: Ow.Own','o'
    else: p,c='+o: Ow.Own, +gs: Cl.Funs()','o, gs'
    b=b.replace(f'def {n}(',f'def @@{n}({p}, '); b=re.sub(r'(?<![\w.@])'+re.escape(n)+r'\(',lambda m:f'{n}({c}, ',b); b=b.replace('@@','')
b=re.sub(r'h: Opens\(o, gs, h, x, f, i, n, q\)','a: Opens(o, gs, h, x, f, i, n, q)',b)
b=b.replace(': Opens(o, gs, h, x, f, i, n, _)\n  h',': Opens(o, gs, h, x, f, i, n, _)\n  a')
# a lane also asks that no frame of a call is one that waited: Least
b=b.replace('+o: Ow.Own, ','+o: Ow.Own, +ls: Ss.T(SgQ.Least(o, 1n)), ')
for n in ('opens.same','first','called','later.word','later.code','later.at','later','none','opens'): b=re.sub(r'(?<![\w.])'+re.escape(n)+r'\(o, gs',f'{n}(o, ls, gs',b)
b=b.replace('def Opens(+o: Ow.Own, +ls: Ss.T(SgQ.Least(o, 1n)), ','def Opens(+o: Ow.Own, ').replace('def reg.next(+o: Ow.Own, +ls: Ss.T(SgQ.Least(o, 1n)), ','def reg.next(+o: Ow.Own, ')
i=b.index('def first('); j=b.index('+good = ',i); k=b.index('\n',j); g=b[j:k]
b=b[:k]+'\n  '+g.replace('+good = ','+gq = ').replace('True{}, ','SgQ.Least(o, 1n), ',1).replace('{==}), {==}) : Ss.T(Ss.Call.is_good(','{==}), ls) : Ss.T(SgQ.Call.good(o, ')+b[k:].replace('holds, hk), good)','holds, hk), gq)',1)
b=b.replace('Op.bytes.good(i), {==}, Ts.Turn.frame()','Op.bytes.good(i), ls, Ts.Turn.frame()')
P='../../../../Compiler/'; Q=P+'Select/proofs/'
im=[('../../../../Shared/proofs/kit.bend','K'),(P+'Native/impl.bend','Nt'),(P+'Native/proofs/leg.bend','Leg'),(P+'Flow/impl.bend','Fl'),(P+'Flow/spec.bend','Fs'),(P+'Select/impl.bend','Sl'),(P+'Runtime/impl.bend','Rt'),(P+'Runtime/proofs/gc_spec.bend','Gc'),
 (P+'Runtime/proofs/gc_heap.bend','Hp'),(P+'Runtime/proofs/own_heap.bend','Ow'),(Q+'rel.bend','Re'),(Q+'sim_spec.bend','Ss'),(Q+'sim_val.bend','Sv'),(Q+'sim_pt.bend','Sp'),(Q+'sim_round.bend','Rd'),(Q+'sim_words.bend','Wo'),(Q+'turn_spec.bend','Ts'),(Q+'run_open.bend','Op'),
 (Q+'own/sim_spec.bend','SsQ'),(Q+'own/frames_good.bend','SgQ'),(Q+'own/sim_env.bend','SeQ'),(Q+'own/sim_call.bend','ScQ'),(Q+'own/sim_op.bend','SoQ'),(Q+'own/sim_take.bend','TkQ'),(Q+'own/sim_val.bend','SvQ'),('../../../shared/roles/proofs/closed.bend','Cl'),('./lane/sim_makes.bend','MkQ'),('./lane/leg_test.bend','LtQ')]
head='''# The first call of a turn, for a lane
# ====================================
#
# From the code of Rt.turn the run is at the first call of the turn, or both the run and Flow are stuck (FACT opens). This is run_open.bend of ../../../../Compiler/Select/proofs, for the heap of a lane and any program gs.
# Made by handover/inside/lane_open.py

import Base
'''
open('src/Targets/Spirv/Build/proofs/lane_open.bend','w').write(head+''.join(f'import {p} as {a}\n' for p,a in im if re.search(r'(?<![\w.])'+a+r'\.',b))+'\n'+b)
