# Writes src/Targets/Spirv/Link/proofs/ins_hop.bend from ins.bend beside it: python3 handover/tools/ins_hop/gen.py, from the root. Run it again when ins.bend changes. hand.py has the parts that are not in ins.bend
import re,sys
D='src/Targets/Spirv/Link/proofs/'
s=open(D+'ins.bend').read()
imports=s[:s.index('# L8 Full')]
imports=''.join(l+'\n' for l in imports.split('\n') if l.startswith('import'))
parts=re.split(r'(?m)^(?=def |type )',s)[1:]
ch={}
order=[]
for p in parts:
    p=re.split(r'(?m)^# ',p)[0].rstrip()+'\n'
    n=re.match(r'(?:def|type) ([\w.]+)',p).group(1)
    if n in ch: n+='!'
    ch[n]=p; order.append(n)
DROP={'exec.fn','exec.sub','out.back','out.weaken','si.like','env_ok.like','Dat','dat.same3','env_ok.dat','env_ok.hvc','with.ret5','out.ret','ExecRet','GoTail','InsRun'}
HAND={}
def seed(p): return re.search(r'(?<![\w.])(cl|Cal|InsRun|ExecOut)\b|Nt\.Ins\.run\(|Nt\.Res\.need',p) is not None
loc={n for n in order if seed(ch[n]) and not n.startswith('Cal') and n!='Cal!'}
ch2=True
while ch2:
    ch2=False
    for n in order:
        if n in loc or n.startswith('Cal'): continue
        for m in loc:
            if re.search(r'(?<![\w.])'+re.escape(m)+r'(?![\w.])',ch[n]) : loc.add(n); ch2=True; break
loc|={n for n in order if n.startswith('Cal')}
loc-=DROP

glob=[n for n in order if n not in loc and n not in DROP]
glob+=['InsRun']
glob=sorted(set(x.rstrip('!') for x in glob),key=len,reverse=True)
R=re.compile(r'(?<![\w.])('+'|'.join(re.escape(x) for x in glob)+r')(?=[({]|(?![\w.]))')
def qual(p): return R.sub(r'I.\1',p)
H={}
exec(open('handover/tools/ins_hop/hand.py').read())
def tr(n,p):
    if n in H: return H[n]
    if n.startswith('ins.run.'): p=p.replace('Nt.Ins.run(','Ho.run(')
    if n=='ins.run.ret': p=p.replace('Nt.Res.ret{w, s}','Ho.done(w, s)')
    p=re.sub(r'Nt\.Ins\.run\(1n\+p, d(_ins)?,',r'Ho.run(1n+p, d\1,',p)
    p=p.replace('Nt.Ins.run(nf, ','Ho.run(nf, ').replace('Nt.Res.need','Ho.need')
    if n=='goto.run.eq':
        p=p.replace('{InsRun(1n+p','{HopRun(1n+p').replace('b => InsRun(p, b, ws_args, st, ev, oks)','_ => Ho.tail(p, @N, ws_args, I.St.nt(st, ev, oks))').replace('b => InsRun(p, b, xs0, st, ev, oks)','_ => Ho.tail(p, @N, xs0, I.St.nt(st, ev, oks))')
        out=[]
        for l in p.split('\n'):
            if 'Nt.Wd.fn(x0)' in l: l=l.replace('@N','Ho.Name(Nt.Wd.fn(x0))')
            elif 'Env.fs(ev), z)' in l: l=l.replace('@N','Ho.Name(z)')
            elif 'Nt.Wd.fn(wg))' in l: l=l.replace('@N','Ho.Name(Nt.Wd.fn(wg))')
            else: l=l.replace('@N','g')
            out.append(l.replace('Nt.Res.word(ExpRun(e, vs, st), x0 =>','Nt.Res.word(ExpRun(e, vs, st), +x0 =>').replace('Nt.Res.word(z, x0 =>','Nt.Res.word(z, +x0 =>'))
        p='\n'.join(out).replace('=> z => ','=> z => ').replace(', z => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), z)',', +z => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), z)')
    if n.startswith('exec.jump') or (n.startswith('exec.goto')):
        F='f' if 'jump' in n else 'g'
        p=re.sub(r'b => InsRun\(p, b, (\w+), st, ev, ([\w{}]+)\)',lambda m:f'_ => Ho.tail(p, {F}, {m.group(1)}, I.St.nt(st, ev, {m.group(2)}))',p)
        p=re.sub(r'go_callee: GoTail\(p, ev, cl, bank, st, mc\)\)',')',p).replace(', go_callee)',')')
        p=re.sub(r',\s*\)',')',p)
        p=p.replace('Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), _ => Ho.tail(p, g,','Nt.Wd.fn(x0)), Nv.Wds.length(ws_args), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x0)),').replace('Nt.Wd.fn(x0)), Nv.Wds.length(xs0), _ => Ho.tail(p, g,','Nt.Wd.fn(x0)), Nv.Wds.length(xs0), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x0)),')
        p=p.replace(', x0 => Nt.Res.goto',', +x0 => Nt.Res.goto')
    if n=='exec.goto.fn':
        p=p.replace('Nt.Wd.fn(wg)), Nv.Wds.length(ws_args), _ => Ho.tail(p, g,','Nt.Wd.fn(wg)), Nv.Wds.length(ws_args), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(wg)),').replace('z => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), z), Nv.Wds.length(ws_args), _ => Ho.tail(p, g,','+z => Nt.Res.goto(Nt.Fun.named(Env.fs(ev), z), Nv.Wds.length(ws_args), _ => Ho.tail(p, Ho.Name(z),')
    if n in ('exec.jump.arity','exec.goto.arity'): p=jump_true(n,p)
    if n=='exec.ins': p=ins_fix(p)
    # the steps of Native are the same before and after each part but a jump
    if n in ('out.lift_ex','out.lift'): p=p.replace('  +hmore: L.Le(nf, Nat.add(k1, nf2)),','  +hmore: L.Le(nf, Nat.add(k1, nf2)), +enf: {nf == nf2 : Nat},').replace('hmore, Gw.','hmore, enf, Gw.')
    if n in ('out.lift_grow','step5.to_out','exec.fix.true','exec.fix.false.arity'): p=re.sub(r'(Unit\{\}, \{==\}\),)(\s+(?:hgr1, ho1, erun|erun,|\+oks => Equal\.trans\(Nt\.Res, InsRun\(nf, Nt\.Ins\.fix|_ => \{==\}, sub_rem))',r'\1 {==},\2',p)
    if n=='out.lift_ex': p=lift4(p)
    if n=='out.chain_fix.ret_check': p=ret_check(p)
    if n in ('out.chain_fix','exec.fix.false.arity'): p=nodat(p)
    p=p.replace('out.weaken(','I.out.weaken(')
    p=re.sub(r'\b(SI|AtF|EnvOk|Dat)\((ev, )?Cal\.push',r'I.\1(\2Cal.push',p)
    p=re.sub(r'(?<!\.)\bExecOut\((b_cal|InsBound\(p, body_f, Env\.fs\(ev\)\)), p, ev, Cal\.push',r'I.ExecOut(\1, p, ev, Cal.push',p)
    p=re.sub(r'(?<![\w.])InsRun\((?!p, )','HopRun(',p)
    p=re.sub(r'(?<![\w.])InsRun\(p, ',r'I.InsRun(p, ',p)
    return qual(p)
out=[]
for n in order:
    if n in DROP: 
        if n in H: out.append(H[n])
        continue
    if n in loc: out.append(tr(n,ch[n]))
body=re.sub(r'\n{3,}','\n\n','\n'.join(out))
open(D+'ins_hop.bend','w').write(HEAD+imports+'import ./exp_wits.bend as Ew\nimport ./ins.bend as I\nimport ../../../../Compiler/Native/proofs/hop.bend as Ho\n\n'+body)
print(len(body.split('\n')),'lines;', 'global:',len(glob))
