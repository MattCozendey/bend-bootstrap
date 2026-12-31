# what kept_law.py cannot make by itself
N9='n9, '
def hand9(f,n,t,lane):
    if f!='lane_law': return t
    if lane or n in('open.law',):
        t=re.sub(r'(?<![\w.])He\.(Own|into|back)\(',r'Hk.\1(n9, ',t); t=t.replace('[Gc.Spot{w, 960n}]','Hk.Ts(n9, w, Lg.Most(g2))')
    if n=='mid.of': t=t.replace('  (kept, (side, (stays,',f'  (kept, (Hk.side.from(n9, y, max, q, us, ks, w, x, far, m2, r2, g2, new2, old2, Lc.take(i, zs), max, w, side), (stays,')
    if n=='ready.live': t=re.sub(r', side\)\n*$',f', Hk.side.from(n9, y, max, q, us, ks, w, x, far, m2, r2, g2, new2, old2, Lc.take(i, zs), max, w, side))\n',t)
    if n=='start':
        a='y, max, q, us, ks, w, x, far, m, r, g, new, old, zs'
        t=re.sub(r'f, n0, c0, ws, side, ((?:Me0\.)?given\.of\()',lambda v:f'f, n0, c0, ws, Hk.side.to(n9, {a}, side), '+v[1],t)
        t=arg(t,'En0.enter',f'Hk.side.rule(n9, {a}, side)')
    if n=='Goal': t=t.replace('own9: Gv9.Wide','own9: Gv9.Wide')
    if n=='none.law': pass
    if n=='open.law':
        t=re.sub(r'(?<![\w.])Goal\(n9, ',"Goal(GG, ",t); i=t.index(':\n  match'); t=t[:i].replace('GG','Of(n9, x, p)')+t[i:].replace('GG','Hk.Wd(w, ks, max, n9)')
    A='y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps'
    H2='p, m2, r2, g2, new2, old2, ws2'
    if n=='block.body':
        for b,c0 in(('Bl9Q.plain.body','Sn.Gen.code(E.Way.gen(w0, Fl.Val.length(vs), c1))'),('Bl9Q.fast.body','Be.Fast(vs, c1)')):
            t=t.replace(b+'(',f'Up9.ends(n9, {A}, Ss.Call.block{{f, w0, vs, fs}}, Fl.Step.next{{Fl.State{{c1, vs, fs}}}}, {c0}, {H2}, side, live, '+b.replace('9Q','9S')+'(')
        t=t.replace(', live, room, all)\n',', live, room, all))\n').replace('fs), ws2); all))\n','fs), ws2); all)))\n')
    for k,b,c,c0 in(('eval.law','Re','Ss.Call.eval{v, fs}','Dp.Eval.code()'),('apply.law','Ra','Ss.Call.apply{%s, v, u, fs}','Dp.Apply.code(%s)'),('call.law','Rc','Ss.Call.call{%s, lb, v, u, fs}','Dp.Call.code(%s)')):
        if n==k:
            bs=['True{}','False{}'] if '%s' in c else ['']; ps=t.split(b+'9Q.body('); o=ps[0]
            for x,q in zip(bs,ps[1:]): o+=f'Up9.round(n9, {A}, {c.replace("%s",x)}, {c0.replace("%s",x)}, {H2}, side, live, {b}9S.body('+q.replace(', live, room, ws2, all))',', live, room, ws2, all)))',1)
            t=o
    if n=='Goal': t+='''
# the rule for the lane p in the program x
def Of(+n9: Nat, x: Ss.Fix, p: Bl.Where) -> Gv9.Wide:
  match x p:
    case Ss.Fix{_, _, +max, _, _} Bl.Where{_, _, +ks, +w, _, _}:
      Hk.Wd(w, ks, max, n9)
'''
    return t
PSA='+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>'
OWN9='Hk.Own(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)))'
FIX9='Ss.Fix{y, Gc.Lim.none{}, max, st, ps}'; HE9='Ss.Here{m2, r2, Fa.Eng(far, g2), new2, old2}'; FU9='Lf.Funs(y, st, ps)'
def up9(n,T,S,pr,ar):
    a=f'{OWN9}, {FU9}, {HE9}, {FIX9}, Sn.Code.steps({FIX9}), 1n, p, {ar}'; k=f'{OWN9}, {FU9}, {HE9}, {FIX9}, Sn.Code.steps({FIX9}), 1n, p, {ar}'
    leg=lambda x:f'{x[0]}.Leg.run({x[1]}, p, c0, ws2, SsQ.Here.state({OWN9}, {HE9}), {FU9})'
    r1=leg(('Os',OWN9)); r2=leg(('Gv9',WD))
    return f'''# FACT
def {n}(+n9: Nat, {PSA}, +c: Ss.Call, {pr}+c0: Nt.Ins, +p: Nat, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +ws2: Words(), +side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +live: SsQ.Here.live({OWN9}, {FIX9}, {HE9}),
  h: {S}({a}, {r1})) -> Ke.{T}(Gv9.rule({WD}), {k}, {r2}):
  +mo = {{more.of(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, m2, r2, g2, new2, old2, ws2, side, live) : Cm.More(Os.rule({OWN9}), Gv9.rule({WD}))}}
  Ke.{n}.up(Os.rule({OWN9}), Gv9.rule({WD}), mo, {k}, {r1}, {r2}, Cm.leg(Os.rule({OWN9}), Gv9.rule({WD}), mo, p, c0, ws2, SsQ.Here.state({OWN9}, {HE9}), {FU9}), h)

'''
UP9=f'''# From the code of a block to the rule of the lane
# ================================================
#
# The lemmas of ../seen/ say how the code of a call ends when it keeps the rule of its heap. FACTS ends, round: so it does with the rule Wd of ../kept_here.bend, which allows more. Made by handover/inside/kept_law.py

import Base
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/checked_more.bend as Cm
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Os
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lanes_block.bend as Bl
import ../lanes_now.bend as N
import ../lane_far.bend as Fa
import ../lane_funs.bend as Lf
import ../lane_here.bend as He
import ../kept_here.bend as Hk
import ../kept_ends.bend as Ke
import ../seen/sim_spec.bend as Se
import ../seen/sim_round.bend as Sr

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def most.of(+n9: Nat, {PSA}, +c: Ss.Call, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +ws2: Words(), live: SsQ.Here.live({OWN9}, {FIX9}, {HE9})) -> {{Lg.Most(g2) == Nat.mul(max, Nt.Page.words()) : Nat}}:
  ((_, ((_, (_, (_, (_, +em)))), _)), _) = live
  Equal.cong(Nat, Nat, k => Nat.mul(k, Nt.Page.words()), Hp.Eng.max(g2), max, Equal.trans(Nat, Hp.Eng.max(g2), Hp.Eng.max(Fa.Eng(far, g2)), max, Equal.sym(Nat, Hp.Eng.max(Fa.Eng(far, g2)), Hp.Eng.max(g2), He.eng.max(far, g2)), em))

def more.of(+n9: Nat, {PSA}, +c: Ss.Call, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +ws2: Words(), side: He.Side(y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +live: SsQ.Here.live({OWN9}, {FIX9}, {HE9})) ->
  Cm.More(Os.rule({OWN9}), Gv9.rule({WD})):
  ((_, (_, ((+four, (+base, _)), _))), _) = side
  Hk.more(n9, q, us, ks, w, m2, r2, Lg.Most(g2), He.Pages(far, g2), Bl.Len(Bl.Call.below(c)), Bl.Call.under(c, m2, N.Call.word(c, ws2)), max, four, base, most.of(n9, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, c, m2, r2, g2, new2, old2, ws2, live))

'''+up9('ends','Ends','Se.Ends','+t: Fl.Step, ','t')+up9('round','Round','Sr.Round','','c')
