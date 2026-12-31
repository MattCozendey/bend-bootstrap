ROOTS=[('ins_step',k) for k in ['step.let','step.trap','step.test','step.fix.none_check','step.set','step.store','step.put','step.flat_get','step.flat_set','step.grow','step.flat_grow','call.put5','goto.put.ok5','goto.put.wrong5','jump.put5','ret.code5','step.cell']]
HAND={}
PRE={}
POST={}
def deps_of(x): return []
def args(s,i):
    'the arguments of the call whose bracket is at i'
    d=0; out=[]; b=i+1
    for j in range(i,len(s)):
        if s[j] in '([{': d+=1
        elif s[j] in ')]}':
            d-=1
            if d==0: out.append(s[b:j].strip()); return out,j
        elif s[j]==',' and d==1: out.append(s[b:j].strip()); b=j+1
def at(i,n,pf,fp='U32.from_nat(fp)'):
    'the proof that the instruction ins, of the number n, makes no cell. i: m, pc, e, d, x1, x2, y1, y2'
    m,pc,rest=i.split(', ',2)
    return f'Qu.other({m}, {pc}, {fp}, {n}, {rest}, ins, {pf})'
A=lambda n,pf,rest: at('m2, pc, '+rest,n,pf)
TURN={ # the turns that are not said by one of does.bend
 ('ins_step','arg_dest.step1.put'):A('Own.ArgDest.code1(d)','Qo.dest.one(d)','ee, U32.from_nat(i), xl, xh, yl, yh'),
 ('ins_step','arg_dest.step2.put2'):A('Own.ArgDest.code2(d)','Qo.dest.two(d)','ee, U32.from_nat(i), xl, xh, yl, yh'),
 ('ins_step','jump.step5.exec'):A('Ma.Op.number(Re.Op.here(n, Ma.Op.jump{}, f))','Qo.jump(n, f)','0, place, xl, xh, yl, yh'),
 ('ins_step','jump_one.step5.put'):A('Ma.Op.number(Re.Op.here(n, Ma.Op.jump_one{}, f))','Qo.jump_one(n, f)','U32.from_nat(i), place, xl, xh, yl, yh'),
 ('ins_step','jump_two.step5.put2'):A('Ma.Op.number(Re.Op.here(n, Ma.Op.jump_two{}, f))','Qo.jump_two(n, f)','U32.from_nat(i), place, xl, xh, yl, yh'),
 ('exp','give.step.put'):A('Ma.Op.number(op)','oo','ee, U32.from_nat(d), x1, x2, y1, y2'),
 ('exp','test.step.dec'):A('Ma.Op.number(Own.TestOp.op(to))','Qo.test(to)','ee, dv, x1, x2, y1, y2'),
}
GIVE=['give.step.put','give.step.woke','give.step.exact','give.step']
def change(m,k,p):
    p=re.sub(r'(?<![\w.])D\.(none|one|both)\(',r'Qr.\1(ru, ',p) if k!='new.body.put' else p
    p=re.sub(r'(?<![\w.])Ts\.turn\(1, ',r'Qo.less(ru, ',p)
    i=0
    while True:
        x=re.compile(r'(?<![\w.])Qr\.(none|one|both)\(').search(p,i)
        if not x: break
        a,j=args(p,x.end()-1); pf='oo' if a[1]=='op' else '{==}'
        p=p[:j]+', '+pf+p[j:]; i=x.end()
    if (m,k) in TURN:
        x=re.search(r'(?<![\w.])Aw\.going\(',p); a,j=args(p,x.end()-1); t=a[-1]
        h=p[:j].rindex(t); p=p[:h]+'(Qr.fine.other(ru, '+', '.join(a[2:9])+', '+TURN[(m,k)]+'),\n      '+t+')'+p[h+len(t):]
        p=re.sub(r'(?m)(?<!\+)\bins(\)+ = (?:hins|d5))',r'+ins\1',p); p=re.sub(r'(?m)^  ins: S\.Ins',r'  +ins: S.Ins',p)
    if m=='step' and k=='Advance': p=p.replace('S.Turns(','Qr.Turns(ru, ')
    if m=='grow':
        p=p.replace('def step.val.scratch.put(+op: U32, ','def step.val.scratch.put(+op: U32, +oo: Qu.Is(op), ')
        p=re.sub(r'(?<!def )(?<![\w.])step\.val\.scratch\.put\((\d+), ',r'step.val.scratch.put(\1, {==}, ',p)
    if m=='exp':
        if k in GIVE: p=p.replace('+op: Ma.Op,','+op: Ma.Op, +oo: Qo.Plain(op),')
        def arg(n):
            n=n.strip()
            return {'op':'oo','p':'co2'}.get(n,'co1' if n=='o' and k=='calc.put' else '{==}')
        q=p; i=0
        while True:
            x=re.compile(r'(?<![\w.])(give\.step(?:\.put|\.woke|\.exact)?)\((?!\+)').search(p,i)
            if not x: break
            a,j=args(p,x.end()-1); e=x.end()+len(a[0])
            p=p[:e]+', '+arg(a[0] if not (k=='calc.put' and a[0]=='o') else 'o')+p[e:]; i=e
        if k=='calc.put':
            p=p.replace('def calc.put(c: Cd.Calc, ','def calc.put(c: Cd.Calc, co: Qo.Calc.ok(c), ')
            p=p.replace('match c cr hb:','match c co cr hb:').replace('Cd.Calc{+o, +x, +y} cr0','Cd.Calc{+o, +x, +y} +co1 cr0').replace('Cd.Calc.two{+o, +x, +y, +p, +z} cr0','Cd.Calc.two{+o, +x, +y, +p, +z} Tuple{+co1, +co2} cr0')
        p=p.replace('calc.put(Cd.Special.field(s0, i, xr), ','calc.put(Cd.Special.field(s0, i, xr), Qo.field(s0, i, xr), ')
        p=p.replace('calc.put(calc, ','calc.put(calc, Qo.op(op, xr, yr), ')
    return p
