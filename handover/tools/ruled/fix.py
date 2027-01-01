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
A=lambda n,pf,rest: (n,pf,rest) # the number of the instruction ins, that it is calm, and e, d, x1, x2, y1, y2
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
        a,j=args(p,x.end()-1); pf='oo' if a[1]=='op' else '({==}, {==})'
        p=p[:j]+', '+pf+p[j:]; i=x.end()
    if (m,k) in TURN:
        x=re.search(r'(?<![\w.])Aw\.going\(',p); a,j=args(p,x.end()-1); t=a[-1]
        n,pf,rest=TURN[(m,k)]; two,pc,fp,alt,sp,acc,mm=a[2:9]; w=f'Qr.ins.plain({two}, Qr.Rule.zo(ru), {mm}, {pc}, {fp}, {n}, {rest}, ins)'
        fine=f'Qr.fine.calm(ru, {n}, {two}, {pc}, {fp}, {alt}, {sp}, {acc}, {rest}, {mm}, ins, {pf})'
        if pf=='oo': fine=f'Qo.fine(ru, {n}, {two}, {pc}, {fp}, {alt}, {sp}, {acc}, {rest}, {mm}, ins, oo(x1)(x2)(y1)(y2)(vx)(vy))'
        h=p[:j].rindex(t); p=p[:h]+'('+fine+',\n      '+re.sub(r'(?<![\w.])ins(?![\w.])',w,t)+')'+p[h+len(t):]
        p=p.replace('  (vx, d5) = d4\n  (vy, ins0) = d5\n','  (+vx, d5) = d4\n  (+vy, ins0) = d5\n')
        p=re.sub(r'(?m)(?<!\+)\bins(\)+ = (?:hins|d5))',r'+ins\1',p); p=re.sub(r'(?m)^  ins: S\.Ins',r'  +ins: S.Ins',p)
    if m=='step' and k=='Advance': p=p.replace('S.Turns(','Qr.Turns(ru, ')
    # the first turn of a dispatch may read the answer of the host
    i=0
    while True:
        x=re.compile(r'(?<![\w.])Aw\.going\.first\(').search(p,i)
        if not x: break
        a,j=args(p,x.end()-1); t=a[-1]; y=args(t,t.index('('))[0]; assert t.startswith('An.does_none(')
        h=p[:j].rindex(t); w=', '.join([y[13],y[2],y[3],y[0]]+y[7:13]); w=f'Qr.answer.plain(two, Qr.Rule.zo(ru), {w}, {y[25]})'; at_=t.rindex(y[25]) if 0 else re.search(r'(?<![\w.])'+y[25]+r'(?![\w.])',t).start()
        q='(Qr.fine.answer(ru, '+', '.join(y[:14])+f', {y[25]}, ({{==}}, {{==}})), '+t[:at_]+w+t[at_+len(y[25]):]+')'
        p=p[:h]+q+p[h+len(t):]; i=x.end()
        p=re.sub(r'(?m)^  ins: An\.step_Ins',r'  +ins: An.step_Ins',p)
    if m=='grow':
        # a turn that reads how many pages there are
        if k in('TurnQ','ask.turn','ask.turn.dry'): p=p.replace('Pa.step_Turns(','Qr.Turns.pages(ru, ').replace('Aa.step_Turns(','Qr.Turns.arrays(ru, ').replace('S.Turns(','Qr.Turns(ru, ')
        p=p.replace('Pa.tests_turn(1, ','Qo.less.pages(ru, ').replace('Aa.tests_turn(1, ','Qo.less.arrays(ru, ')
        i=0
        while True:
            x=re.compile(r'(?<![\w.])(Pa|Aa)\.does_(none|one)\(').search(p,i)
            if not x: break
            a,j=args(p,x.end()-1); ins=a[25 if x[2]=='none' else 26]; other='pages' if x[1]=='Pa' else 'arrays'; call=p[x.start():j+1]
            w=', '.join([a[13],a[2],a[3],a[0]]+a[7:13]); ats=[y.start() for y in re.finditer(r'(?<![\w.])'+re.escape(ins)+r'(?![\w.])',call)][0]
            q='(Qr.fine.'+other+'(ru, '+', '.join(a[:14])+f', {ins}, ({{==}}, {{==}})), '+call[:ats]+f'Qr.{other}.plain(two, Qr.Rule.zo(ru), {w}, {ins})'+call[ats+len(ins):]+')'
            p=p[:x.start()]+q+p[j+1:]; i=x.start()+len(q)
        p=p.replace('def step.val.scratch.put(+op: U32, ','def step.val.scratch.put(+op: U32, +oo: Qr.Calm(op), ')
        p=re.sub(r'(?<!def )(?<![\w.])step\.val\.scratch\.put\((\d+), ',r'step.val.scratch.put(\1, ({==}, {==}), ',p)
    if m=='exp':
        if k in GIVE:
            if '+yh: U32, ' not in p: sys.exit('no yh: '+k)
            p=p.replace('+yh: U32, ','+yh: U32, oo: Qo.Seen(ru, op, x, y, xl, xh, yl, yh), ',1)
        i=0
        while True: # what the operation of the turn does (Seen of ruled_ops.bend)
            x=re.compile(r'(?<![\w.])(give\.step(?:\.put|\.woke|\.exact)?)\((?!\+)').search(p,i)
            if not x: break
            a,j=args(p,x.end()-1); q=R['exp'][1][x[1]]; ns=[z[1] for y in args(q,q.index('('))[0] if (z:=re.match(r'[+-]?([\w.]+): ',y))]; h=dict(zip(ns,a))
            on=', '.join(h[y] for y in('x','y','xl','xh','yl','yh'))
            o={'op':'oo','Ma.Op.load{}':f"Tz.load.seen(ru, x, i, {h['xl']}, {h['xh']}, nax, pz)",'Ma.Op.byte{}':f'Tz.byte.seen(ru, {on}, nax, nay, pz)'}.get(a[0])
            if o is None: o=f"Qo.seen(ru, {a[0]}, {on}, "+({'o':'co1','p':'co2'}[a[0]] if k=='calc.put' else '({==}, {==})')+')'
            c=ns.index('yh')+1; a=a[:c]+[o]+a[c:]
            p=p[:x.end()]+', '.join(a)+p[j:]; i=x.end()
        if k=='calc.put':
            p=p.replace('def calc.put(c: Cd.Calc, ','def calc.put(c: Cd.Calc, co: Qo.Calc.ok(c), ')
            p=p.replace('match c cr hb:','match c co cr hb:').replace('Cd.Calc{+o, +x, +y} cr0','Cd.Calc{+o, +x, +y} +co1 cr0').replace('Cd.Calc.two{+o, +x, +y, +p, +z} cr0','Cd.Calc.two{+o, +x, +y, +p, +z} Tuple{+co1, +co2} cr0')
        p=p.replace('calc.put(Cd.Special.field(s0, i, xr), ','calc.put(Cd.Special.field(s0, i, xr), Qo.field(s0, i, xr), ')
        p=p.replace('calc.put(calc, ','calc.put(calc, Qo.op(op, xr, yr), ')
    return p

# ins.bend: the run of Native keeps the rule nr
ROOTS+=[('ins',k) for k in ('exec.ins','exec.sub')]
INS_HEAD='''# the rule for the machine: the addresses of the forks as low halves of pointers
def Lows(as: List<&2, Nat>) -> List<&2, U32>:
  match as:
    case Nil{}:
      Nil{}
    case Con{+a, rest}:
      Con{Cd.Low8(a), Lows(rest)}

def Forks(nr: Ck.Rule) -> Maybe<&2, List<&2, U32>>:
  match nr:
    case Ck.Rule{_, _, _, _, Some{as}, _}:
      Some{Lows(as)}
    case Ck.Rule{_, _, _, _, None{}, _}:
      None{}

def Host(+nr: Ck.Rule) -> Qr.Rule:
  Qr.Rule{Forks(nr), nr}

def among.if(b: Bool, +o: Bool, +c: Bool, +a: Nat, +h: Nat, +eb: {Nat.is_eq(a, h) == b : Bool}, +e: {(b || o) == True{} : Bool}, r: {o == True{} : Bool} -> {c == True{} : Bool}) -> {Bool.or(U32.is_eq(Cd.Low8(a), Cd.Low8(h)), c) == True{} : Bool}:
  match b:
    case True{}:
      %K.eq.nat(a, h, eb) : {Bool.or(U32.is_eq(Cd.Low8(a), Cd.Low8(_)), c) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(Cd.Low8(a), Cd.Low8(a)), True{}, Q.eq.same(Cd.Low8(a))) : {Bool.or(_, c) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, c, True{}, r(e)) : {Bool.or(U32.is_eq(Cd.Low8(a), Cd.Low8(h)), _) == True{} : Bool}
      K.or.t(U32.is_eq(Cd.Low8(a), Cd.Low8(h)))

def among(as: List<&2, Nat>, +h: Nat, e: {Ck.Among(as, h) == True{} : Bool}) -> {My.Among(Lows(as), Cd.Low8(h)) == True{} : Bool}:
  match as e:
    case Nil{} o:
      o
    case Con{+a, +rest} +o:
      among.if(Nat.is_eq(a, h), Ck.Among(rest, h), My.Among(Lows(rest), Cd.Low8(h)), a, h, {==}, o, r => among(rest, h, r))

# a cell that the rule of the run allows is one that the rule for the machine allows
def cell.host(+nr: Ck.Rule, +t: Nt.Cell, +h: Nat, e: {Ck.Fork.ok(nr, t, h) == True{} : Bool}) -> {Qo.Cell.ok(Host(nr), t, h) == True{} : Bool}:
  match nr t e:
    case Ck.Rule{_, _, _, _, Some{+as}, _} Nt.Cell.frame{} o:
      among(as, h, o)
    case Ck.Rule{_, _, _, _, None{}, _} Nt.Cell.frame{} _:
      {==}
    case Ck.Rule{_, _, _, _, _, _} Nt.Cell.ctor{_, _} _:
      {==}
    case Ck.Rule{_, _, _, _, _, _} Nt.Cell.pair{_} _:
      {==}
    case Ck.Rule{_, _, _, _, _, _} Nt.Cell.con{} _:
      {==}
    case Ck.Rule{_, _, _, _, _, _} Nt.Cell.fun{} _:
      {==}
    case Ck.Rule{_, _, _, _, _, _} Nt.Cell.exp{} _:
      {==}

# an expression that has a value under the rule has it without the rule
def plain(+nr: Ck.Rule, +e: Nt.Exp, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd, +h: {Ck.Exp.run(nr, e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>}:
  Cp.use(Nt.Wd, Ck.Exp.run(nr, e, vs, ws, gs, pg), Nt.Exp.run(e, vs, ws, gs, pg), w, Cp.exp(e, nr, vs, ws, gs, pg), h)

def plains(+nr: Ck.Rule, +es: List<&2, Nt.Exp>, +vs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +w: List<&2, Nt.Wd>, +h: {Ck.Exp.runs(nr, es, vs, ws, gs, pg) == Some{w} : Maybe<&2, List<&2, Nt.Wd>>}) -> {Nt.Exp.runs(es, vs, ws, gs, pg) == Some{w} : Maybe<&2, List<&2, Nt.Wd>>}:
  Cp.use(List<&2, Nt.Wd>, Ck.Exp.runs(nr, es, vs, ws, gs, pg), Nt.Exp.runs(es, vs, ws, gs, pg), w, Cp.exps(es, nr, vs, ws, gs, pg), h)

def Has(+b: Nat, +pg: Nat) -> Bool:
  Nt.Mem.has(b, pg) && Bool.not(Nat.is_eq(b, 1n))

def Room(+ct: Nt.Cell, +vals: List<&2, Nt.Wd>, +h: Nat, +pg: Nat) -> Bool:
  Nat.is_lt(1n, h) && Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) && Nt.Cell.fits(ct, Nv.Wds.length(vals), vals)

# the test of the rule and the one of Native, as one
def stored.and(q: Bool, +k: Bool, +b: Nat, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>) ->
  {Bool.pick(Maybe<&2, Nt.State>, q, Nt.State.store.if(k, b, w, ws, gs, pg, max, oks), None{}) == Nt.State.store.if(q && k, b, w, ws, gs, pg, max, oks) : Maybe<&2, Nt.State>}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def stored(+nr: Ck.Rule, +ok: Bool, +b: Nat, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, -f: Nt.State -> Nt.Res, +e: {Ck.Put.ok(nr, b) && Has(b, pg) == ok : Bool}) ->
  {Nt.Res.state(Ck.State.store(nr, Nt.State{ws, gs, pg, max, oks}, b, w), f) == Nt.Res.state(Nt.State.store.if(ok, b, w, ws, gs, pg, max, oks), f) : Nt.Res}:
  %e : {Nt.Res.state(Ck.State.store(nr, Nt.State{ws, gs, pg, max, oks}, b, w), f) == Nt.Res.state(Nt.State.store.if(_, b, w, ws, gs, pg, max, oks), f) : Nt.Res}
  Equal.cong(Maybe<&2, Nt.State>, Nt.Res, z => Nt.Res.state(z, f), Ck.State.store(nr, Nt.State{ws, gs, pg, max, oks}, b, w), Nt.State.store.if(Ck.Put.ok(nr, b) && Has(b, pg), b, w, ws, gs, pg, max, oks),
    stored.and(Ck.Put.ok(nr, b), Has(b, pg), b, w, ws, gs, pg, max, oks))

def stored.byte(+nr: Ck.Rule, +ok: Bool, +b: Nat, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, -f: Nt.State -> Nt.Res, +e: {Ck.Byte.ok(nr, b) && Has(b, pg) == ok : Bool}) ->
  {Nt.Res.state(Ck.State.byte(nr, Nt.State{ws, gs, pg, max, oks}, b, w), f) == Nt.Res.state(Nt.State.store.if(ok, b, w, ws, gs, pg, max, oks), f) : Nt.Res}:
  %e : {Nt.Res.state(Ck.State.byte(nr, Nt.State{ws, gs, pg, max, oks}, b, w), f) == Nt.Res.state(Nt.State.store.if(_, b, w, ws, gs, pg, max, oks), f) : Nt.Res}
  Equal.cong(Maybe<&2, Nt.State>, Nt.Res, z => Nt.Res.state(z, f), Ck.State.byte(nr, Nt.State{ws, gs, pg, max, oks}, b, w), Nt.State.store.if(Ck.Byte.ok(nr, b) && Has(b, pg), b, w, ws, gs, pg, max, oks),
    stored.and(Ck.Byte.ok(nr, b), Has(b, pg), b, w, ws, gs, pg, max, oks))

def made.and(q: Bool, +k: Bool, +ct: Nt.Cell, +vals: List<&2, Nt.Wd>, +h: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>) ->
  {Bool.pick(Nt.Made, q, Nt.State.cell.if(k, ct, vals, h, ws, gs, pg, max, oks), Nt.Made.wrong{}) == Nt.State.cell.if(q && k, ct, vals, h, ws, gs, pg, max, oks) : Nt.Made}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def made(+nr: Ck.Rule, +ok: Bool, +ct: Nt.Cell, +vals: List<&2, Nt.Wd>, +h: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +max: Nat, +oks: List<&2, Bool>, -f: Nt.Wd -> Nt.State -> Nt.Res, +e: {Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)) && Room(ct, vals, h, pg) == ok : Bool}) ->
  {Nt.Res.made(Ck.State.cell(nr, Nt.State{ws, Con{Nt.Wd.adr{h}, gs}, pg, max, oks}, ct, vals), f) == Nt.Res.made(Nt.State.cell.if(ok, ct, vals, h, ws, gs, pg, max, oks), f) : Nt.Res}:
  %e : {Nt.Res.made(Ck.State.cell(nr, Nt.State{ws, Con{Nt.Wd.adr{h}, gs}, pg, max, oks}, ct, vals), f) == Nt.Res.made(Nt.State.cell.if(_, ct, vals, h, ws, gs, pg, max, oks), f) : Nt.Res}
  Equal.cong(Nt.Made, Nt.Res, z => Nt.Res.made(z, f), Ck.State.cell(nr, Nt.State{ws, Con{Nt.Wd.adr{h}, gs}, pg, max, oks}, ct, vals), Nt.State.cell.if(Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)) && Room(ct, vals, h, pg), ct, vals, h, ws, gs, pg, max, oks),
    made.and(Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)), Room(ct, vals, h, pg), ct, vals, h, ws, gs, pg, max, oks))

def picked(b: Bool, +a: Nt.Made, +e: {a == Nt.Made.wrong{} : Nt.Made}) -> {Bool.pick(Nt.Made, b, a, Nt.Made.wrong{}) == Nt.Made.wrong{} : Nt.Made}:
  match b:
    case True{}:
      e
    case False{}:
      {==}

'''
# the ends of a call, of a run that keeps the rule nr
SES=open(D+'session.bend').read(); CTR=open(D+'contracts.bend').read()
def text(s,k): return re.search(r'(?m)^def '+re.escape(k)+r'\([\s\S]*?(?=^(?:def|type|#)|\Z)',s)[0].rstrip()+'\n\n'
for t in (text(SES,'CallWrong'),text(CTR,'CallMore'),text(SES,'CallTrap')):
    t=t.replace('Nt.Ins.run(','Ck.Ins.run(nr, ').replace('Hs.Stop(','Hsq.Stop(Host(nr), ').replace('Sure.Steps(','Sure.Steps(Host(nr), ')
    t=re.sub(r'(?<![\w.])OpenAllTrue\(','Ic.OpenAllTrue(',t)
    INS_HEAD+=re.sub(r'^def (\w+)\(',r'def \1(+nr: Ck.Rule, ',t)
# evidence of a value under the rule: its name in a def -> the expression and the value
one=lambda n,e,w,s='ws(st) gs_r(st) pg(st)':(n,'plain(nr, %s, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), %s, %s)'%(e,w,n))
all_=lambda w='ws_args':('evws','plains(nr, es, vs, Own.St.ws(st), Own.St.gs_r(st), Own.St.pg(st), %s, evws)'%w)
EV={'exec.let.of':[one('esome','e','w')],'exec.set.of':[one('esome','e','w')],
 'exec.if.test':[one('evx','x','xw'),one('evy','y','yw')],'exec.fix.test':[one('evx','x','xw'),one('evy','y','yw')],
 'exec.store.ok':[one('eva','a','aw'),one('eve','e','ew')],
 'exec.put.ok':[one('eva','a','Nt.Wd.adr{a0}'),one('evx','x','Nt.Wd.num{off}'),one('eve','e','Nt.Wd.word{8n, byte}')],
 'exec.grow.step':[one('eve','e','Nt.Wd.num{xv}')],'exec.flat_get.ok':[one('eve','e','Nt.Wd.adr{a0}')],
 'exec.flat_set.ok':[one('eve','e','ew'),one('eva','a','Nt.Wd.adr{a0}')],
 'exec.ret.of':[one('eve','e','we')],'exec.fix.true':[one('eva','a','wa')],
 'exec.cell.ok':[('evws','plains(nr, es, vs, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, vals, evws)')],
 'exec.call.arity':[all_()],'exec.fix.false.arity':[all_()],'exec.jump.arity':[all_()],'exec.goto.arity':[all_(),one('eve','e','wg')]}
HAS=re.compile(r'Nt\.Mem\.has\(b, ((?:I\.)?St\.pg\(st\))\) && Bool\.not\(Nat\.is_eq\(b, 1n\)\)')
ROOM=re.compile(r'Nat\.is_lt\(1n, h\) && Nat\.is_le\(Nat\.add\(Nv\.Wds\.length\(vals\), h\), Nat\.mul\((pg|(?:I\.)?St\.pg\(st\)), Nt\.Page\.words\(\)\)\) && Nt\.Cell\.fits\(ct, Nv\.Wds\.length\(vals\), vals\)')
def calls(p,rx,f):
    'each call that rx finds, changed by f'
    i=0
    while True:
        x=re.compile(rx).search(p,i)
        if not x: return p
        j=args(p,x.end()-1)[1]; t=f(p[x.start():j+1]); p=p[:x.start()]+t+p[j+1:]; i=x.start()+len(x[0])
ROOTS+=[(m,k) for m in ('ins_hop','ins_walk','ins_turns') for k in R[m][2]]
def ins_text(m,k,p):
    IQ='' if m=='ins' else 'Iq.'; OW='Own.' if m=='ins' else 'I.'
    if k in EV:
        def wrap(t):
            if ('ins_step',re.match(r'Is\.([\w.]+)\(',t)[1]) in CK: return t # it takes the run that keeps the rule
            for n,w in EV[k]: t=re.sub(r'(?<![\w.])'+n+r'(?![\w.])',IQ+w.replace('Own.',OW),t)
            return t
        p=calls(p,r'(?<![\w.])Is\.(?:step\.[\w.]+|exps\.runs\.eval|ret\.code5|exp\.need\.of_code|goto\.put\.\w+|jump\.put5|call\.put5)\(',wrap)
    q=p
    # store and put: the last step of the chain of runs is stored(...)
    def last(t):
        if 'store.if(k,' in t:
            a=args(t,t.index('('))[0]; b=args(a[2],a[2].index('Nt.State.store.if(')+len('Nt.State.store.if'))[0]; f=a[2][a[2].index(', s2 => ')+2:-1]
            return IQ+'stored(nr, '+', '.join([a[4],b[1],b[2],b[3],b[4],b[5],b[6],b[7],f,a[5]])+')'
        if 'cell.if(b,' in t:
            a=args(t,t.index('('))[0]; b=args(a[2],a[2].index('Nt.State.cell.if(')+len('Nt.State.cell.if'))[0]; f=a[2][a[2].index(', w => s2 => ')+2:-1]
            return IQ+'made(nr, '+', '.join([a[4],b[1],b[2],b[3],b[4],b[5],b[6],b[7],b[8],f,a[5]])+')'
        return t
    p=calls(p,r'(?<![\w.])Equal\.cong\(Bool,',lambda t:t) if 0 else p
    i=0
    while True:
        i=p.find('Equal.cong(Bool,',i)
        if i<0: break
        j=args(p,i+len('Equal.cong'))[1]; t=last(p[i:j+1]); p=p[:i]+t+p[j+1:]; i+=8
    p=HAS.sub(r'Ck.Put.ok(nr, b) && '+IQ+r'Has(b, \1)',p); p=ROOM.sub(r'Ck.Cell.ok(nr, ct, h, List.length(&2, Nt.Wd, vals)) && '+IQ+r'Room(ct, vals, h, \1)',p)
    if k in('exec.store.ok','exec.put.ok'):
        h,b=p.split('case True{} +et:\n',1)
        b=re.sub(r'(K\.and\.[lr]\([^\n]*?, )et\)',r'\1ek)',b)
        p=h+'case True{} +et:\n      +ek = K.and.r(Ck.Put.ok(nr, b), '+IQ+'Has(b, '+OW.replace('Own.','')+'St.pg(st)), et)\n'+b
        PG=OW.replace('Own.','')+'St.pg(st)'
        p=calls(p,r'(?<![\w.])Is\.step\.(?:store|put)\(',lambda t:t[:-1]+', K.and.l(Ck.Put.ok(nr, b), '+IQ+'Has(b, '+PG+'), et))')
    if k=='exec.cell.ok':
        h,b=p.split('case True{} +et:\n',1)
        b=re.sub(r'(K\.and\.[lr]\([^\n]*?, )et\)',r'\1ek)',b)
        n='List.length(&2, Nt.Wd, vals)'; c=f'Ck.Cell.ok(nr, ct, h, {n})'
        p=h+f'case True{{}} +et:\n      +ek = K.and.r({c}, {IQ}Room(ct, vals, h, pg), et)\n      +hq = {IQ}cell.host(nr, ct, h, K.and.l(Ck.Fork.ok(nr, ct, h), Ck.Puts.ok(nr, h, {n}), K.and.l({c}, {IQ}Room(ct, vals, h, pg), et)))\n'+b
        p=calls(p,r'(?<![\w.])Is\.step\.cell\(',lambda t:t[:-1]+f', hq, K.and.r(Ck.Fork.ok(nr, ct, h), Ck.Puts.ok(nr, h, {n}), K.and.l({c}, {IQ}Room(ct, vals, h, pg), et)))')
    if k=='state.cell.gs.split':
        h,b=p.split('  match gs_r:'); q='Ck.Cell.ok(nr, ct, Ck.State.next(Nt.State{ws, %s, pg, max, oks}), List.length(&2, Nt.Wd, vals))'; a='CELL(Nt.State{ws, %s, pg, max, oks}, ct, vals)'; w='Con{w, gs_rest}'
        b=b.replace('Nt.State.cell(','CELL(').replace('case Nil{}: Inr{{==}}','case Nil{}: Inr{picked('+q%'Nil{}'+', '+a%'Nil{}'+', {==})}').replace('er => Inr{er}','er => Inr{picked('+q%w+', '+a%w+', er)}')
        i=b.index('Either<'); i=b.index('== Nt.Made.wrong{}',i); j=b.rindex('CELL(',0,i); b=b[:j]+'Nt.State.cell('+b[j+5:]
        p=h+'  match gs_r:'+b
    p=re.sub(r'(?<![\w.])Ss\.(Call(?:Wrong|More|Trap))\(',IQ+r'\1(nr, ',p)
    p=re.sub(r'(?<![\w.])Nt\.Ins\.run\(','Ck.Ins.run(nr, ',p)
    p=re.sub(r'(?<![\w.])Nt\.State\.(exps?|test|store|put|put\.of|cell)\(',r'Ck.State.\1(nr, ',p)
    if k.startswith('exec.put.'): # a byte: the word is read first
        p=p.replace('Ck.Put.ok(nr','Ck.Byte.ok(nr').replace('Ck.State.store(nr','Ck.State.byte(nr').replace('stored(nr','stored.byte(nr')
    p=re.sub(r'(?<![\w.])Nt\.Exp\.(runs?)\(',r'Ck.Exp.\1(nr, ',p)
    return p.replace('CELL(','Nt.State.cell(')

# ins_turns: the turns of a way keep the rule (../../Machine/proofs/host/kept.bend)
KEPT='{Kt.Steps.kept(Iq.Host(nr), %s, Hw.Start(vs, v, b, ts, gs, %s), %s) == True{} : Bool}'
def swap(*xs):
    def f(p):
        for a,b in xs:
            if p.count(a)!=1: sys.exit(f'{p.count(a)} times: {a}')
            p=p.replace(a,b)
        return p
    return f
ST='Hw.Start(vs, v, b, ts, gs, I.Env.qs(ev))'
POST[('ins_turns','Way')]=swap(('{May.Steps.may(k, '+ST+', I.Env.most(ev)) == True{} : Bool})','K.P2({May.Steps.may(k, '+ST+', I.Env.most(ev)) == True{} : Bool}, '+KEPT%('k','I.Env.qs(ev)','I.Env.most(ev)')+'))'))
D_='Hw.Start(ws, w, b2, ts2, gs2, I.Env.qs(ev))'
ON='Md.Cfg.on{ws, w, b2, Md.Rest{ts2, gs2, I.Env.xs(ev), I.Env.qs(ev)}}'
HO='Iq.Host(nr)'; MO='I.Env.most(ev)'; MAY='{May.Steps.may(k, '+ST+', '+MO+') == True{} : Bool}'
def sound(steps,d,e): return '(%Equal.sym(Md.Cfg, '+steps+', '+d+', '+e+') : May.Sound(_); {==})'
def same(k,c,m,d,e): return f'Kt.sure({HO}, {k}, {c}, {m}, {d}, {{==}}, {e})'
POST[('ins_turns','steps')]=swap((MAY+')','K.P2('+MAY+', '+KEPT%('k','I.Env.qs(ev)',MO)+'))'),
 ('pl, '+D_+', {==}, e)','pl, '+D_+', {==}, '+same('k',ST,MO,D_,'e')+')'),
 ('      May.sure.may(k,','      (May.sure.may(k,'),
 (sound('Sure.Steps('+HO+', k, '+ST+', '+MO+')',D_,'e')+')))',sound('Sl0.Steps(k, '+ST+', '+MO+')',D_,same('k',ST,MO,D_,'e'))+'),\n        Kt.kept('+HO+', k, '+ST+', '+MO+', '+sound('Sure.Steps('+HO+', k, '+ST+', '+MO+')',D_,'e')+'))))'))
END='{Md.Step(%s, most) == stop : Md.Cfg}'
def kept_end(c,k,b): return 'K.P2('+END%c+', '+(KEPT%(k,'I.Env.qs(ev)','most')).replace('Hw.Start(vs, v, b,','Hw.Start(vs, v, '+b+',')+')'
POST[('ins_turns','Lost')]=swap((END%'Md.Cfg.on{ws, m, b, r}',kept_end('Md.Cfg.on{ws, m, b, r}','k','b0')))
POST[('ins_turns','trap.walk')]=swap(('pl, c, {==}, on)','pl, c, {==}, '+same('j',ST,MO,'c','on')+')'))
CO='Md.Cfg.on{ws, w, b2, r}'
POST[('ins_turns','ends.trap')]=swap((END%CO,kept_end(CO,'j','b')),
 ('May.free(1n, '+CO+', most, pl, stop, {==}, last)','(May.free(1n, '+CO+', most, pl, stop, {==}, '+same('1n',CO,'most','stop','last')+'), Kt.kept('+HO+', j, c0, most, '+sound('Sure.Steps('+HO+', j, c0, most)',CO,'on')+'))'))

# The end of a dispatch asks as it should (Asks.fine of host/rule.bend): nz says it with no question open. A question to the host has it as the premise gap
GAP=[('host_step',k) for k in ('host.serve.over','host.serve.woke','host.serve')]
for m,k in GAP:
    p=R[m][1][k]; j=args(p,p.index('('))[1]; p=p[:j]+', +gap: {Qr.Asks.of(Some{st}, Some{fp}, Some{x1}, Some{0}) == True{} : Bool}'+p[j:]
    for _,c in GAP:
        i=p.find('  '+c+'('); 
        if i>0: j=args(p,i+2+len(c))[1]; p=p[:j]+', gap'+p[j:]
    R[m][1][k]=p
for k,p in R['grow'][1].items():
    i=0
    while True:
        i=p.find('Hs.host.serve(',i)
        if i<0: break
        a,j=args(p,i+len('Hs.host.serve')); p=p[:j]+f', Qr.asked.pages({a[3]}, {a[9]}, nz, Qo.buf.asks(fl))'+p[j:]; i+=9
    # a question for pages of the memory
    i=p.find('Hs.host.serve.over(')
    if i>=0: a,j=args(p,i+len('Hs.host.serve.over')); p=p[:j]+f', Qr.asked.pages({a[6]}, {a[12]}, nz, {{==}})'+p[j:]
    R['grow'][1][k]=p
def overs(p):
    'the last argument of each Qr.over'
    i=0
    while True:
        i=p.find('Qr.over(',i)
        if i<0: return p
        a,j=args(p,i+7); _,c,m,left,pc,fp,alt,sp,two,acc,b,r,most,st,x,n,g,l,s0,i0,j0=a
        e='nz' if st=='0' else '{==}' if st=='6' else f'Qr.asked.five({m}, {fp}, {st}, {x}, r5_4, gap)'
        p=p[:j]+f', Qr.asked({m}, {fp}, {st}, {x}, {s0}, {i0}, {e})'+p[j:]
        for v in (s0,i0,'nz' if st=='0' else 'r5_4'):
            p=re.sub(r'(?<![\w.+])'+re.escape(v)+r': ','+'+v+': ',p); p=re.sub(r'\((\+\w+), '+re.escape(v)+r'\) = ',r'(\1, +'+v+') = ',p)
        i=p.index('Qr.over(',i)+8
