# The words of the memory that a turn touches: the instruction of each copied step (S.Ins) becomes Mt.Ins, whose operands are at words that the rule allows; so do what holds of the operands (RefMatch, RefVal).
# gen.py runs it after cell.py. It changes the texts of the lemmas before they are copied
ZO='Qr.Rule.zo(ru)'
KEEP={('exp','GiveTurn'),('exp','give.turn.plain'),('ops_base','OpTurn'),('ops_base','plain.turn'),('exp','base.test.turn'),('exp','test.op.turn'),('ins_step','arg_dest.d_one'),('ins_step','arg_dest.d_both')} # these stay as they are: what they say has the instruction without the rule
STEP='src/Targets/Spirv/Machine/proofs/step.bend'; OPERAND='src/Targets/Spirv/Machine/proofs/operand.bend'
ANSWERS={'src/Targets/Spirv/Machine/proofs/answers.bend':'answer','src/Targets/Spirv/Machine/proofs/pages.bend':'pages','src/Targets/Spirv/Machine/proofs/arrays.bend':'arrays'}
HOLD={('exp','RefMatch'),('control','RefVal')}
CKF=('Nt.Exp.run','Nt.Exp.runs','Nt.Exp.load.run','Nt.Exp.field.if','Nt.Exp.field.run','Nt.Exp.byte.run','Nt.Mem.load','Nt.Mem.byte')
NOCK={'mem.load.decode','mem.byte.decode.place','asked.some','asked.some.by'} # these keep the run of Native without the rule, and those that say that a word is well counted
def touches(m,k):
    'whether the def m, k speaks of an instruction, of an operand or of a run of Native'
    if (m,k) in KEEP or m in INS: return False
    if (m,k) in HOLD: return True
    for w in set(TOK.findall(R[m][1][k])):
        a,_,r=w.partition('.'); q=AL[m].get(a)
        if (q==STEP and r=='Ins') or (q==OPERAND and r=='Arg') or (q in ANSWERS and r=='step_Ins'): return True
        if w in CKF and m in('exp','exp_wits','ins_step') and (m,k) in CK: return True
    return False
TW=r'((?:[\w.]+(?:\(ev\))?|U32\.from_nat\(Nat\.double\((?:[\w.]+(?:\(ev\))?)\)\)|ArgDest\.two\(d, top\))), ' # the bound of the frames, which comes before the rule
def touch_text(m,k,p):
    'the names in the def m, k'
    if (m,k) in KEEP or m in INS: return p
    for a,q in AL[m].items():
        if q==STEP: p=re.sub(r'(?<![\w.])'+a+r'\.Ins\('+TW,r'Mt.Ins(\1, '+ZO+', ',p)
        if q in ANSWERS: p=re.sub(r'(?<![\w.])'+a+r'\.step_Ins\('+TW,r'Mt.Ins.'+ANSWERS[q]+r'(\1, '+ZO+', ',p); p=re.sub(r'(?<![\w.])'+a+r'\.operand_Arg\((\w+), ([a-z]\w*), ',r'Qo.Arg.'+ANSWERS[q]+r'(\1, \2, '+ZO+', ',p)
        if q==OPERAND: p=re.sub(r'(?<![\w.])'+a+r'\.Arg\(('+(r'O\.Mode\.\w+\{\}|' if m in('control','decode') else '')+r'[a-z]\w*), (\w+), ',r'Qo.Arg(\2, \1, '+ZO+', ',p)
    if (m,k) in CK:
        for w in CKF: p=re.sub(r'(?<![\w.])'+re.escape(w)+r'\(',w.replace('Nt.','Ck.')+'('+ZO+', ',p)
    return p
CK={(m,k) for m in('exp','exp_wits','ins_step') for k in R[m][2] if k not in NOCK and not k.endswith('count_ok') and any(re.search(r'(?<![\w.])'+re.escape(w)+r'\(',R[m][1][k]) for w in CKF)}
def nest(p,i,d,e):
    'the d-th last part of the tuple whose bracket is at i, with e beside it'
    for _ in range(d): a,j=args(p,i); i=p.index(a[-1],j-len(a[-1])-12)
    j=args(p,i)[1] if p[i]=='(' else None
    return p[:i]+'('+p[i:j+1]+', '+e+')'+p[j+1:]
def modes(m,k,d,ev={}):
    'the operands that the def m, k makes: beside each what the rule says of it'
    p=R[m][1][k]; i=0
    while True:
        x=re.compile(r'\((O\.Mode\.\w+\{\w*\}), \(').search(p,i)
        if not x: break
        t=x[1].split('.')[2].split('{')[0]; p=nest(p,x.start(),d,ev.get(t,'Unit{}')); i=x.end()
    R[m][1][k]=p
def plain_modes(m):
    'an operand that the def makes at a mode that touches no memory'
    for k in R[m][2]:
        p=R[m][1][k]; i=0
        while True:
            x=re.compile(r'(?<![\w.])(?:De\.instr|De[cpa]\.decode_instr)\(').search(p,i)
            if not x: break
            a,j=args(p,x.end()-1)
            for q,h in((-12,-2),(-11,-1)):
                if a[q].startswith('O.Mode.'): a[h]='('+a[h]+', Unit{})'
            p=p[:x.end()]+', '.join(a)+p[j:]; i=x.end()
        R[m][1][k]=p
def put(m,k,*xs):
    p=R[m][1][k]
    for x in xs:
        a,b,n=(x+(1,))[:3]
        if p.count(a)!=n: sys.exit(f'{m} {k}: {p.count(a)} times: {a}')
        p=p.replace(a,b)
    R[m][1][k]=p
PAIR='Mz.Yes(Mo.Pair.ok('+ZO+', %s))'
# control.bend
A3='U32.add(O.Right(p, 2n), O.Left(U32.from_nat(k), 1n))'
put('control','RefVal',('                W.Holds(m, 1, '+A3+', lo, hi)))))>','                K.P2(W.Holds(m, 1, '+A3+', lo, hi), '+PAIR%A3+')))))>'))
put('control','ref.val.low',('St.holds.low(ws, m, m2, 1, ','(St.holds.low(ws, m, m2, 1, '),('Tuple{hp, hh}}}}}:','Tuple{hp, Tuple{hh, pz}}}}}}:'),('l, {==}, {==}, hh))))))','l, {==}, {==}, hh), pz))))))'))
AEE='U32.add(O.Right(p, 2n), O.Left(_, 1n))'
put('control','ref.val.arg',('Tuple{hp, hh}}}}} _:','Tuple{hp, Tuple{hh, pz}}}}}} _:'),
 ('O.Two(m, 0, _, lo, hi); hh))))\n    case Cd.Ref.const','O.Two(m, 0, _, lo, hi); hh)), Unit{})))\n    case Cd.Ref.const'),
 ('(O.Mode.local{}, ({==}, (','(O.Mode.local{}, ({==}, (('),('(O.Mode.cell{p}, ({==}, (','(O.Mode.cell{p}, ({==}, (('),('(O.Mode.reg{}, ({==}, (','(O.Mode.reg{}, ({==}, (('),
 ('O.Two(m, 1, '+AEE+', lo, hi); hh)))))','O.Two(m, 1, '+AEE+', lo, hi); hh))), (%Equal.sym(U32, ee, U32.from_nat(k), ee_k) : '+PAIR%AEE+'; pz))))'),
 ('O.Two(m, 0, O.Left(_, 1n), lo, hi); hh))))\n    case Cd.Ref.any','O.Two(m, 0, O.Left(_, 1n), lo, hi); hh)), Unit{})))\n    case Cd.Ref.any'))
put('control','ref.const.arg.of',('Bl.const.arg(two, wl, Re.Hi.word(n, wl, wh), Nil{}, n, m, at, ee, pc, U32.from_nat(fp), kc, eq, hk2)','(Bl.const.arg(two, wl, Re.Hi.word(n, wl, wh), Nil{}, n, m, at, ee, pc, U32.from_nat(fp), kc, eq, hk2), Unit{})'))
put('control','any.arg.of',('(w0, (av,\n        (','(w0, (av,\n        (('),('F.At(m, 3, _, av); h1))))','F.At(m, 3, _, av); h1)), Unit{})))'))
put('control','block.ins.xy.e0.go',('Tuple{hp0, hh0}}}}} hc0','Tuple{hp0, Tuple{hh0, pz}}}}}} hc0'),('(hp0, hh0))))), hk0)','(hp0, (hh0, pz)))))), hk0)'))
# exp.bend
A4='U32.add(O.Right(p, 2n), O.Left(U32.from_nat(i), 1n))'
put('exp','RefMatch',('            O.Two(m, 1, '+A4+', lo, hi)))>','            K.P2(O.Two(m, 1, '+A4+', lo, hi), '+PAIR%A4+')))>'))
put('exp','ref.match.keep_below',('Tuple{hp, Tuple{hl, hh}}}}:','Tuple{hp, Tuple{Tuple{hl, hh}, pz}}}}:'),('(Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, addr)','((Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, addr)'),('same1.read(m, m2, U32.add(addr, 1), s1), hh)))))','same1.read(m, m2, U32.add(addr, 1), s1), hh)), pz))))'))
modes('exp','ref.to.arg',5,{'cell':'(%Equal.sym(U32, e, U32.from_nat(i), he0) : '+PAIR%AEE+'; pz)'})
put('exp','ref.to.arg',('Tuple{hp, htwo}}} ok0:','Tuple{hp, Tuple{htwo, pz}}}} ok0:'))
put('exp','ref.to.arg.any',('(Unit{}, ({==}, ha))','(Unit{}, ({==}, (ha, Unit{})))'))
T1='O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh)'
T2='K.P2('+T1+', '+PAIR%'U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n))'+')'
put('exp','load.place.pack',(T1,T2),)
put('exp','load.place.has',('mem.load.decode(','Tz.load.decode('+ZO+', '),('  (rx, h3) = h2','  (+rx, h3) = h2'),('  his: ','  +his: '))
put('exp','load.place.match',('  (his, hi3) = hi2','  (+his, hi3) = hi2'))
put('exp','load.put.of',(T1,T2),('  (rw, htwo) = d2\n','  (rw, d3) = d2\n  (+htwo, +pz) = d3\n'))
put('exp','load.put',('mem.load.decode(','Tz.load.decode('+ZO+', '),('  rx: ','  +rx: '),('  (his, _) = hi2','  (+his, _) = hi2'))
p=R['exp'][1]['byte.put.run']; i=p.index('  dec: Sigma<'); j=p.index('>>>) ->\n',i)
R['exp'][1]['byte.put.run']=p[:i]+'  decz: Tz.Byted('+ZO+', n, m, w, xl, yl)) ->\n'+p[j+8:]
put('exp','byte.put.run',('  (+rl, d1) = dec\n','  (+pz, dec) = decz\n  (+rl, d1) = dec\n'))
put('exp','byte.put.of',('mem.byte.decode.place(','Tz.byte.decode('+ZO+', '),('  (_, (_, (his, _))) = hi','  (_, (_, (+his, _))) = hi'))
plain_modes('grow')
put('exp_wits','ref.match.det',('Tuple{ap1, ot1}','Tuple{ap1, Tuple{ot1, _}}'),('Tuple{ap2, ot2}','Tuple{ap2, Tuple{ot2, _}}'))
put('lead','ins',('(ax, ay)','((ax, Unit{}), (ay, Unit{}))'))

# The words of the memory that a turn stores: each lemma from the turn up to the step of the instruction has hz, that the rule allows it
OK='{Ck.Put.ok('+ZO+', %s) == True{} : Bool}'; BY='{Ck.Byte.ok('+ZO+', b) == True{} : Bool}'; ALL='{Ck.Puts.ok('+ZO+', h, %s) == True{} : Bool}'
STORES={}
for t,l in {OK%'b':'store.body.put store.body.cnt store.body ins.store.of ins.store',BY:'put.byte.body.fin put.byte.body.of put.byte.body.cnt put.byte.body ins.put.byte.of ins.put.byte',
 OK%'Nat.add(i, h)':'cell.body.of cell.body.cnt cell.body cell.step',
 '{(Ck.Put.ok('+ZO+', Nat.add(i, h)) && Ck.Put.ok('+ZO+', 1n+Nat.add(i, h))) == True{} : Bool}':'cell_two.body.of2 cell_two.body.of1 cell_two.body.cnt cell_two.body cell_two.step',
 ALL%'Nat.add(Nv.Wds.length(vals), i)':'fields.put.step',ALL%'Nv.Wds.length(vals)':'cell.general.step',ALL%'2n':'cell.q0.step cell.q0.step.of'}.items():
    for k in l.split(): STORES[('cells',k)]=t
for t,l in {OK%'b':'step.store',BY:'step.put',ALL%'2n':'step.cell.two.step2 step.cell.two.step1 step.cell.two step.cell.two.dispatch step.cell.q0.step2 step.cell.q0.step1 step.cell.q0',
 ALL%'Nv.Wds.length(vals)':'step.cell.gen.fin step.cell.gen.of step.cell.gen step.cell'}.items():
    for k in l.split(): STORES[('ins_step',k)]=t
TWO='Tz.puts.two('+ZO+', h, 0n, 0n, hz)'; P0='Ck.Put.ok('+ZO+', h)'; P1='Ck.Put.ok('+ZO+', 1n+h)'
GIVES={('fields.put.step','cell.step'):'K.and.l(Ck.Put.ok('+ZO+', Nat.add(i, h)), Ck.Puts.ok('+ZO+', h, i), hz1)',
 ('fields.put.step','cell_two.step'):'Tz.puts.two('+ZO+', h, Nv.Wds.length(rest), i, hz2)',
 ('fields.put.step','fields.put.step'):'Tz.puts.move('+ZO+', h, Nv.Wds.length(rest), i, hz2)',
 ('cell.general.step','fields.put.step'):'Tz.puts.all('+ZO+', h, Nv.Wds.length(vals), hz)',
 ('cell.q0.step','cell.step'):f'K.and.r({P0}, {P1}, {TWO})',('cell.q0.step.of','ins.store'):f'K.and.l({P0}, {P1}, {TWO})',
 ('step.cell.two.step2','cell_two.step'):TWO}
for (m,k),t in STORES.items():
    p=R[m][1][k]; j=head_end(p); R[m][1][k]=p[:j]+', +hz: '+t+p[j:]
for m in ('cells','ins_step'):
    for k in R[m][2]:
        p=R[m][1][k]; i=head_end(p) if p.startswith('def ') else 0
        while True:
            x=re.compile(r'(?<![\w.])(Ce\.)?('+'|'.join(re.escape(n) for _,n in sorted(STORES,key=lambda y:-len(y[1])))+r')\(').search(p,i)
            if not x: break
            i=x.end(); n=x[2]
            if (('cells' if x[1] or m=='cells' else 'ins_step'),n) not in STORES: continue
            if (m,k) not in STORES: sys.exit(f'{m} {k} calls {n}')
            j=args(p,x.end()-1)[1]; p=p[:j]+', '+GIVES.get((k,n),'hz')+p[j:]
        R[m][1][k]=p
put('cells','fields.put.step',('match vals hlen hfl fi:','match vals hlen hfl fi hz:'),('case Nil{} _ _ _:','case Nil{} _ _ _ _:'),('Tuple{+hr, f}}}}}}:','Tuple{+hr, f}}}}}} +hz1:'),('Tuple{f, more}}}}}}}}:','Tuple{f, more}}}}}}}} +hz2:'))
p=R['ins_step'][1]['step.cell']; h=re.search(r'(?m)^  match (.*):$',p); q=p[h.end():]
R['ins_step'][1]['step.cell']=p[:h.start()]+'  match '+h[1]+' hz:'+re.sub(r'(?m)^(    case .*):$',r'\1 +hz0:',q).replace(', hz)',', hz0)')
def stores(k,mem):
    p=R['cells'][1][k]; x=re.search(r'(?<![\w.])D\.none\(',p); j=args(p,x.end()-1)[1]
    p=p[:x.start()]+'Qr.none.of(ru, '+p[x.end():j]+', {==}, '+mem+p[j:]
    R['cells'][1][k]=re.sub(r'(?<![\w+])hi1: Sp\.Inv\(','+hi1: Sp.Inv(',p)
def has(b,hb,gs='gs'): return f'Tz.fits.has(Re.Nums.has_host(n), m1, {b}, pg, {hb}, inv.mem.counts(n, top, two, ws, {gs}, pg, cap, ok, vs, cs, bank, m1, hi1))'
FR=ZO+', two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, '
AD='Con{Nt.Wd.adr{h}, gs_rest}'; HP=f'Cd.Low8(h), b, hp.read(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi1), eaddr'
stores('store.body.put','Tz.store.mem('+FR+'i, xl, xh, yl, yh, m1, b, eaddr, '+has('b','hb')+', hz)')
stores('put.byte.body.fin','Tz.put.mem('+FR+'x1, xh, y1, yh, m1, b, is_lo, eidx, '+has('b','hb')+', hz)')
stores('cell.body.of','Tz.cell.mem('+FR+'i, lo, hi, yl, yh, m1, '+HP+', '+has('b','hb',AD)+', hz)')
stores('cell_two.body.of2','Tz.cell_two.mem('+FR+'i, l1, h1, l2, h2w, m1, '+HP+', eaddr2, '+has('b','hb1',AD)+', '+has('1n+b','hb2',AD)+', hz)')
# the turn that makes a cell
p=R['cells'][1]['new.body.put']; x=p.index('(Qr.fine.made('); a,j=args(p,x+len('(Qr.fine.made')); y=p.index('D.one(49, '); b,z=args(p,y+5)
pl='Qr.ins.plain(two, '+ZO+', '+', '.join([b[13],b[2],b[3],'49']+b[7:13])+', ins)'; made=re.sub(r'(?<![\w.])ins(?![\w.])',pl,p[x+1:j+1]); one=re.sub(r'(?<![\w.])ins(?![\w.])',pl,p[y:z+1])
R['cells'][1]['new.body.put']=p[:x]+'(Tz.new.fine(ru, '+', '.join(b[1:14])+', ins, '+made+'), '+one+p[z+1:]
for k in ('refval.local.of','refval.reg.of','refval.const.of','refval.same_at'): modes('ins_step',k,3)
plain_modes('ins_step')
put('ins_step','scrub.exp.run.load',('mem.load.count_ok(ws, pg, xw, i, w, hws, hl)','mem.load.count_ok(ws, pg, xw, i, w, hws, Tz.load.plain('+ZO+', ws, pg, xw, i, w, hl))'))
L_='Nt.Label.is(Nt.Wd.label(xw), k) && Nat.is_lt(i, Nt.Wd.count(xw)), ws, pg, xw, i, w'
put('ins_step','scrub.exp.run.field',('exp.field.if.count_ok('+L_+', hws, hf)','exp.field.if.count_ok('+L_+', hws, Tz.field.plain('+ZO+', '+L_+', hf))'))
put('ins_step','scrub.exp.run.byte.go',('exp.byte.run.count_ok(ws, pg, xw, yw, w, hb)','exp.byte.run.count_ok(ws, pg, xw, yw, w, Tz.byte.plain('+ZO+', ws, pg, Some{xw}, Some{yw}, w, hb))'))
p=R['ins_step'][1]['step.grow.of']; x=p.index('asked.some('); a,j=args(p,x+10); a[-1]='Tz.plain('+', '.join([ZO,a[1]]+a[3:7]+['Nt.Wd.num{'+a[2]+'}',a[-1]])+')'
R['ins_step'][1]['step.grow.of']=p[:x+11]+', '.join(a)+p[j:]
