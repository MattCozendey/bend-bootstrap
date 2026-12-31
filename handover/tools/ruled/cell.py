# The steps of a cell: the last turn makes it. hq: the rule allows it. This changes the texts of cells.bend and ins_step.bend before they are copied
def defs(m): return R[m][1]
C=defs('cells'); I=defs('ins_step')
CELL={('cells',k):'t' for k in ('new.body.put','new.body.w16','new.body.cnt','new.body','new.step','cell.general.step.of','cell.general.step')}
CELL.update({('ins_step',k):'ct' for k in ('step.cell','step.cell.gen','step.cell.gen.of','step.cell.gen.fin','step.cell.two','step.cell.two.step1','step.cell.two.step2','step.cell.two.dispatch')})
def head_end(p):
    'the place of the bracket that closes the parameters'
    return args(p,p.index('('))[1]
for (m,k),t in CELL.items():
    p=defs(m)[k]; j=head_end(p); p=p[:j]+', +hq: {Qo.Cell.ok(ru, '+t+', h) == True{} : Bool}'+p[j:]
    defs(m)[k]=p
for m in ('cells','ins_step'):
    for k in list(defs(m)):
        p=defs(m)[k]; i=head_end(p) if p.startswith('def ') else 0
        while True:
            x=re.compile(r'(?<![\w.])(Ce\.)?('+'|'.join(re.escape(n) for _,n in sorted(CELL,key=lambda y:-len(y[1])))+r')\(').search(p,i)
            if not x: break
            i=x.end(); n=x[2]
            if (('cells' if x[1] or m=='cells' else 'ins_step'),n) not in CELL: continue
            j=args(p,x.end()-1)[1]; p=p[:j]+', '+('hq' if (m,k) in CELL else '{==}')+p[j:]
        defs(m)[k]=p
p=C['new.body.put']; p=re.sub(r'(?m)^  ins: S\.Ins','  +ins: S.Ins',p).replace('  rhp: F.At','  +rhp: F.At').replace('  rptr: Re.Is','  +rptr: Re.Is')
x=re.search(r'D\.one\(49, ',p); a,j=args(p,x.end()-5)
p=p[:x.start()]+'(Qr.fine.made(ru, '+', '.join(a[1:7])+', '+a[13]+', Cd.Low8(h), rh, HGOOD, Qc.gives('+', '.join(a[1:14])+', Cd.Low8(h), m2, ins, rhp, hw16_ch)), '+p[x.start():j+1]+')'+p[j+1:]
C['new.body.put']=p.replace('HGOOD','Qo.good(n, t, is_d, h, ru, Cd.Low8(h), rh, Qo.held(n, t, is_d, h, Cd.Low8(h), rh, rptr), hq, {==}, Re.whole.hi(n, Nt.Wd.ptr{t, is_d, h, True{}}, Cd.Low8(h), rh, rptr))')
