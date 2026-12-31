# The steps of a cell: only the last turn makes it, and then the variables have the pointer to it. This changes the texts of cells.bend and ins_step.bend before they are copied
def defs(m): return R[m][1]
def after(m,old,new,text):
    defs(m)[new]=text; o=R[m][2]; o.insert(o.index(old)+1,new)
def sub1(p,a,b,n=1):
    if p.count(a)<n: sys.exit(f'not there: {a[:80]} in {p[:60]}')
    return p.replace(a,b)
C=defs('cells')
after('cells','StepTo','StepNew','''# as StepTo, but the last turn made a cell: its pointer is the last word of vs2
def StepNew(+max_k: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  -c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, -io: Sp.Streams, -most: U32) -> Data:
  +sp = Fr.Depth(cs)
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(1n+j, max_k),
      K.P2(Bl.Same3(m, m3),
        K.P2(SameMem(m, m3),
          K.P2(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m3),
            K.P2(Made(n, vs2, Qu.Once(1n+j, c, most)),
              Sp.InFrame(Qu.Once(1n+j, c, most), m3, pc2, sp, top, bank, two, acc2, io))))))>>
'''.split('\n',1)[1])
after('cells','StepTo','Made','''def Made(+n: Re.Nums, +vs2: List<&2, Nt.Wd>, -c: Md.Cfg) -> Data:
  Sigma<&2, &2, U32, rl => Sigma<&2, &2, U32, rh => K.P2(Re.Is(n, Last(vs2), rl, rh), Qc.Points(c, rl, rh))>>
''')
after('cells','StepTo','NewTurn','''def NewTurn(+n: Re.Nums, +vs2: List<&2, Nt.Wd>, +two: U32, +pc: U32, +sp: Nat, +top: Nat, +bank: Bool, +acc: U32, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +depth = U32.from_nat(sp)
  Sigma<&2, &1, U32, rl => Sigma<&2, &1, U32, rh => P2T(Re.Is(n, Last(vs2), rl, rh), Qc.Turns(two, pc, fp, alt, depth, acc, m, False{}, pc2, fp, alt, depth, acc2, m2, rl, rh))>>
''')
after('cells','StepTo','last.snoc','''def last.snoc(vs: List<&2, Nt.Wd>, +w: Nt.Wd) -> {Last(Nt.Wds.snoc(vs, w)) == w : Nt.Wd}:
  match vs:
    case Nil{}:
      {==}
    case Con{v, Nil{}}:
      {==}
    case Con{v, Con{+u, +rest}}:
      last.snoc(Con{u, rest}, w)
''')
after('cells','StepTo','Last','''def Last(vs: List<&2, Nt.Wd>) -> Nt.Wd:
  match vs:
    case Nil{}:
      Nt.Wd.none{}
    case Con{v, Nil{}}:
      v
    case Con{_, Con{u, rest}}:
      Last(Con{u, rest})
''')
SELF=lambda p,ns: re.sub(r'(?<![\w.])('+'|'.join(re.escape(x) for x in sorted(ns,key=len,reverse=True))+r')\(',lambda x:'new.'+x[1]+'(',p)
W=['wake.turn.fin','wake.turn.go','wake.turn','step.trans.of','step.trans']
p=C['wake.turn.fin']
p=sub1(p,'Sp.Advance(','NewTurn(n, vs2, '); p=sub1(p,'  StepTo(2n','  StepNew(2n')
i=p.index('  (+m2, (+s3_2'); a=p.index('  +at2 = '); b=p.index('  (1n+k, (m2,')
g=p[a:b].rstrip().replace(', turn)',', tn)').replace('Aw.going(','Aw0.going('); 
if ', hup, tn)' not in g: sys.exit('wake.turn.fin: '+g[-60:])
p=p[:i]+'''  (+l0, h0) = hup
  (+m2, (+s3_2, (sm_2, (hi2, (+rl, (+rh, (ri, (gv, tn)))))))) = res
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
'''+g.replace(', hup, tn)',', (l0, h0), tn)')+'''
  (k, (m2,
    (hk,
     (Bf.trans(3, m2, m1, m, s3_2, s3_1),
      (same.mem.trans(m, m1, m2, sm_1, sm_2),
       (hi2,
        ((rl, (rh, (ri, Qc.points(Sure.Steps(k, c, most), left, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, m1, b, Sp.Rest(ts, io), most, rl, rh, l0, gv)))),
         at2)))))))
'''
NEW={'wake.turn.fin':p}
for k in ('wake.turn.go','wake.turn'):
    p=C[k]; p=sub1(p,'Sp.Advance(','NewTurn(n, vs2, '); NEW[k]=sub1(p,'  StepTo(2n','  StepNew(2n')
p=C['step.trans']; p=sub1(p,'    StepTo(k2,','    StepNew(k2,'); NEW['step.trans']=sub1(p,'  StepTo(Nat.add(k1, k2)','  StepNew(Nat.add(k1, k2)')
p=C['step.trans.of']; p=sub1(p,'st2: StepTo(','st2: StepNew('); p=sub1(p,'  StepTo(Nat.add(k1, k2)','  StepNew(Nat.add(k1, k2)')
i=p.index('  (+j2, (+m2'); NEW['step.trans.of']=p[:i]+'''  (+j2, (+m2, (+hj2, (+s3_2, (sm_2, (hi2, (mk, hat2))))))) = st2
  +sp = Fr.Depth(cs)
  +hj = Li.le([j1, k1, j2, k2], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{3n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hj1, (hj2, Unit{})), {==})
  (Nat.add(j1, j2), (m2,
    (hj,
     (Bf.trans(3, m2, m1, m, s3_2, s3_1),
      (same.mem.trans(m, m1, m2, sm_1, sm_2),
       (hi2,
        %Equal.sym(Md.Cfg, Sure.Steps(Nat.add(j1, j2), c, most), Sure.Steps(j2, Sure.Steps(j1, c, most), most), Hs.steps.add(j1, j2, c, most)) :
          K.P2(Made(n, vs2, Sl0.Step(_, most)), Sp.InFrame(Sl0.Step(_, most), m2, pc2, sp, top, bank, two, acc2, io));
        (mk, hat2)))))))
'''
for k in W: after('cells',k,'new.'+k,SELF(NEW[k],W).replace('def new.new.','def new.'))
PTR='Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}})'
for k in ('new.body.put','new.body.w16','new.body.cnt','new.body'): C[k]=sub1(C[k],'Sp.Advance(','NewTurn(n, '+PTR+', ')
p=C['new.body.put']; p=re.sub(r'(?m)^  ins: S\.Ins','  +ins: S.Ins',p)
x=re.search(r'D\.one\(49, ',p); a,j=args(p,x.end()-5)
g=', '.join(a[1:6]); h=', '.join(a[6:14])
a[0]=a[0]
p=p[:x.start()]+'(Cd.Low8(h), (rh, ((%Equal.sym(Nt.Wd, Last('+PTR+'), Nt.Wd.ptr{t, is_d, h, True{}}, last.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}})) : Re.Is(n, _, Cd.Low8(h), rh); rptr), (Qc.gives('+', '.join(a[1:14])+', Cd.Low8(h), m2, ins, rhp, hw16_ch), '+p[x.start():j+1]+'))))'+p[j+1:]
C['new.body.put']=sub1(sub1(p,'  rhp: F.At','  +rhp: F.At'),'  rptr: Re.Is','  +rptr: Re.Is')
C['new.step']=re.sub(r'(?<![\w.])wake\.turn\(','new.wake.turn(',sub1(C['new.step'],'  StepTo(2n','  StepNew(2n'))
p=C['cell.q0.step.of']; p=sub1(p,'\n  StepTo(6n','\n  StepNew(6n'); p=sub1(p,'%epc12 : StepTo(','%epc12 : StepNew('); C['cell.q0.step.of']=re.sub(r'(?<![\w.])step\.trans(\.of)?\(',r'new.step.trans\1(',p)
C['cell.q0.step']=sub1(C['cell.q0.step'],'\n  StepTo(6n','\n  StepNew(6n')
p=C['cell.general.step.of']; p=sub1(p,'\n  StepTo(Nat.add(','\n  StepNew(Nat.add('); C['cell.general.step.of']=re.sub(r'(?<![\w.])step\.trans(\.of)?\(',r'new.step.trans\1(',p)
C['cell.general.step']=re.sub(r'\n  StepTo\(',r'\n  StepNew(',C['cell.general.step'])
I=defs('ins_step')
p=I['Step5']; i=p.index('  +sp = ')
after('ins_step','Step5','StepNew5',p[:i].replace('def Step5(','def StepNew5(')+'''  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, pc2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(1n+j, bound),
      K.P2(Bl.Same3(m, m2),
        K.P2(Bl.Block(Ex.Out.xs(r), n, m2, pc2, kc2),
          K.P2(Ic.StateInv(n, top, two, ws2, gs_r2, pg2, U32.to_nat(most), vs2, cs, bank, m2, most),
            K.P2(Ce.Made(n, vs2, Qu.Once(1n+j, c, most)),
              Sp.InFrame(Qu.Once(1n+j, c, most), m2, pc2, sp, top, bank, two, acc, io))))))>>>>
''')
p=I['step5.of_cells']; p=sub1(p,'Ce.StepTo(','Ce.StepNew('); p=sub1(p,'\n  Step5(','\n  StepNew5('); i=p.index('  (+k2, (+m2')
after('ins_step','step5.of_cells','new.step5.of_cells',p[:i].replace('def step5','def new.step5')+'''  (+k2, (+m2, (+hk2, (+s3_2, (sm2, (hi5_2, (mk, at2))))))) = st2
  +sp = Fr.Depth(cs)
  +two = U32.from_nat(Nat.double(top))
  (Nat.add(k1, k2), (m2, (pc2, (kc2,
    (K.le.trans(1n+Nat.add(k1, k2), Nat.add(b1, b2), bt,
       Li.le([k1, b1, k2, b2], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hk1, (hk2, Unit{})), {==}), hle),
     (s3.tr(m, m1, m2, s3_1, s3_2),
      (Bl.block.same3(Ex.Out.xs(r), n, m1, m2, pc2, kc2, s3_2, hbr1),
       (state_inv.of_cells(n, top, two, ws, ws2, gs_r, gs_r2, pg, U32.to_nat(most), vs, vs2, cs, bank, m1, m2, most, eflat, hgs2, sm2, hi5_2, hsi1),
        %Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k1, k2), c, most), Sure.Steps(k2, Sure.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
          K.P2(Ce.Made(n, vs2, Sl0.Step(_, most)), Sp.InFrame(Sl0.Step(_, most), m2, pc2, sp, top, bank, two, acc, io));
        (mk, at2)))))))))
''')
for k in list(I):
    if k.startswith('step.cell') or k.startswith('step5.cell'):
        I[k]=re.sub(r'(?<![\w.])Step5\(','StepNew5(',re.sub(r'(?<![\w.])step5\.of_cells\(','new.step5.of_cells(',I[k]))
