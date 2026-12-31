# what seen_col.py cannot make by itself
def drop(x): return False
R9='src/Compiler/Runtime/proofs/'
force={(R9+a+'.bend',b) for a,b in [('gc_inv','Zone.fine'),('lane_collect','Place'),('lane_collected','Lane'),('lane_gather','Before'),('lane_majored','There'),('lane_majored','Young.there'),('lane_whole','Here'),('lane_rooted','Nums'),('lane_major','Moving'),('gc_inv','order'),('gc_look','Places')]}
LOW='Gv9.Lo(own9)'
FLAT='arr_gap arr_room arr_row arr_walk arr_look arr_take arr_copy arr_fill arr_get gc_lows arr_sweep'.split()
def low(f,n,t):
    # 2 and 4, where nothing of the lane is before: the place of the rule
    if f[6:] in FLAT: return t
    while (m:=re.search(r'K\.le\.trans\(2n, 4n, ',t)):
        a,e=split(t,m.start()+len('K.le.trans')); t=t[:m.start()]+a[4]+t[e:]
    return re.sub(r'((?:\w+\.)?Le|K\.le\.trans|L\.tr)\([24]n, ',lambda m:m[1]+'('+LOW+', ',t)
def Le9(x): return 'Sp.Le('+LOW+', '+x+')'
def end9(t,i): return split(t,i)[1]
def param(t,x):
    i=t.index('('); j=end9(t,i)-1
    return t[:j]+', '+x+t[j:]
def arg(t,f,x):
    # one more argument of each call of f, but not of the def itself; x may be a function of the other arguments
    i=5
    while (i:=t.find(f+'(',i))>=0:
        if t[i-1].isalnum() or t[i-1] in '._': i+=1; continue
        a,j=split(t,i+len(f)); y=x(a) if callable(x) else x; t=t[:j-1]+', '+y+t[j-1:]; i+=1
    return t
def newbody(t,x):
    # the def with another body
    i=t.index('('); j=end9(t,i); k=re.compile(r':[ ]*\n').search(t,j); return t[:k.end()]+'  '+x+'\n'
# (file, def): the parameters that it gets
P9='plain_'
T9=lambda a,b,h,l: f'K.le.trans({LOW}, {a}, {b}, {h}, {l})'
UP=lambda n,a,h='low9': T9(a,f'Nat.add({n}, {a})',h,f'L.le.up({n}, {a})')
LW=lambda x:'+low9: '+Le9(x)
PARAM={(P9+f,n):LW(x) for f,n,x in [
 ('gc_copy','words.run','a'),('gc_copy','copy.run','a'),('gc_move','rest.run','a'),('gc_move','rest.call','a'),('gc_move','move.old','a'),
 ('gc_look','run.old','a'),('gc_look','goes.old','a'),
 ('gc_pass','ptr.any','Me0.At.at(u)'),('gc_pass','pass.out','Me0.At.at(u)'),('gc_pass','follow.out','a'),('gc_pass','follow.plain','a'),('gc_pass','plain.first','a'),('gc_pass','plain.second','1n+a'),
 ('gc_scan','run.plain','Ps.At.at(u)'),('gc_scan','run.out','Ps.At.at(u)'),('gc_scan','follow.plain','a'),('gc_scan','follow.out','a'),
 ('lane_slide','slide.plain','i'),('lane_slide','slide.ptr','i'),('lane_slide','slide.high','i'),('lane_slide','slide.low','i'),('lane_slide','slide.past','i'),
 ('lane_code','load.exp','w'),('lane_code','keep.exp','w'),('lane_code','loads','a'),('lane_code','ends.end','b'),('lane_code','ends.back','b'),
 ('arr_heap','load','x'),('arr_heal','heal.full','x'),('arr_heal','heal.newest','x'),('arr_heal','heal.skip','x'),('arr_marks','scan.skip','x')]}
# (file, def): for each call the argument that it gets
TWO='two.of(own9, z, h, m, top, ns, %s, j, q, es, zs, %s, fine, inv, %s)'
AT=TWO%('Ps.At.at(u)','Ps.At.at(u)','K.le.refl(Ps.At.at(u))')
IJ=T9('j','i','two','ji')
ARG={(P9+f,n):x for f,n,x in [
 ('gc_copy','words.run',[('words.run','low9'),('O0.load',T9('a','a1','low9','L.le.up(i, a)'))]),
 ('gc_copy','copy.run',[('words.run','low9'),('copy.run',T9('a','4n+a','low9','L.le.up(4n, a)'))]),
 ('gc_back','words.run',[('O0.load',T9('b','a1','two','K.le.trans(b, b1, a1, L.le.up(i, b), K.le.trans(b1, Nat.add(1n+p0, b1), a1, L.le.up(1n+p0, b1), le))'))]),
 ('gc_move','rest.run',[('rest.run','low9'),('rest.call','low9'),('O0.load.ptr',T9('a','a1','low9','L.le.up(i, a)'))]),
 ('gc_move','rest.call',[('Cp0.copy.run',T9('a','4n+a','low9','L.le.up(4n, a)'))]),
 ('gc_move','move.new',[('rest.run','two'),('O0.load.ptr','two')]),
 ('gc_move','move.old',[('O0.load.ptr','low9')]),
 ('gc_look','run.old',[('Mv0.move.old','low9')]),('gc_look','goes.old',[('run.old','low9')]),('gc_look','look.moved',[('goes.old','above.of(own9, z, top, a, k, pl)')]),
 ('gc_pass','ptr.any',[('O0.load','low9')]),('gc_pass','pass.new',[('ptr.any','two')]),('gc_pass','pass.old',[('ptr.any','two')]),('gc_pass','pass.out',[('ptr.any','low9')]),
 ('gc_pass','follow.new',[('O0.load','two')]),('gc_pass','follow.old',[('O0.load','two')]),('gc_pass','follow.out',[('O0.load','low9')]),('gc_pass','follow.plain',[('O0.load','low9')]),
 ('gc_pass','plain.first',[('O0.load','low9')]),('gc_pass','plain.second',[('O0.load','low9')]),
 ('gc_scan','run.plain',[('Ps0.plain.first','low9'),('Ps0.plain.second','low9')]),('gc_scan','run.out',[('Ps0.pass.out','low9')]),('gc_scan','follow.plain',[('Ps0.follow.plain','low9')]),('gc_scan','follow.out',[('Ps0.follow.out','low9')]),
 ('gc_scan','follow.case',[(c,TWO%('i','b','ib')) for c in('follow.plain','follow.out')]),('gc_scan','step',[(c,AT) for c in('run.plain','run.out')]),
 ('lane_slide','slide.plain',[('O0.load','low9')]),('lane_slide','slide.ptr',[('O0.load','low9')]),
 ('lane_slide','slide.high',[('slide.ptr','low9')]),('lane_slide','slide.low',[('slide.ptr','low9')]),('lane_slide','slide.past',[('slide.ptr','low9')]),
 ('lane_slide','slide.step',[(c,IJ) for c in('slide.plain','slide.high','slide.low','slide.past')]),
 ('lane_code','load.exp',[('O0.load','low9')]),('lane_code','keep.exp',[('load.exp',lambda a:'low9' if a[6]=='w' else UP('959n','w'))]),('lane_code','ends.all',[('keep.exp','two')]),
 ('lane_code','loads',[('loads','low9'),('O0.load',T9('a','b','low9','L.le.up(i, a)'))]),('lane_code','ends.end',[('loads','low9')]),('lane_code','ends.back',[('ends.end','low9')]),
 ('lane_collected','back.of',[('Lc0.ends.back',T9('w','b','four','K.le.trans(w, Nat.add(Rl.Watch.back(), w), b, L.le.up(Rl.Watch.back(), w), K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Old(q2), b, bo2, sb))'))]),
 ('lane_collected','saved.of',[('Cp0.copy.run',T9('w','1n+w','four','L.le.up(1n, w)'))]),
 ('arr_heap','load',[('O0.load','low9')]),('arr_heal','step.old',[('heal.full','low9')]),('arr_heal','heal.full',[('Ah0.load','low9')]),('arr_heal','heal.newest',[('Ah0.load','low9')]),('arr_heal','heal.skip',[('Ah0.load','low9')]),('arr_heal','heal.copied',[('Ah0.load','two')]),('arr_marks','scan.skip',[('Ah0.load','low9')])]}
LOOP=[('arr_heal','step.old','q','heal.full'),('arr_heal','step.new','q','heal.newest step.old'),('arr_heal','step.arr','q','step.new'),('arr_heal','step.word','q','heal.skip step.arr'),('arr_heal','heal.run','q','step.word'),
 ('arr_marks','scan.mark','q','Ah0.load'),('arr_marks','scan.arr','q','scan.mark'),('arr_marks','scan.word','q','scan.skip scan.arr'),('arr_marks','scan.run','q','scan.word'),
 ('arr_sweep','heal.at','o','He0.heal.run'),('arr_sweep','scan.at','o','Mk0.scan.run'),('arr_sweep','marked.clear','o','scan.at'),('arr_sweep','sweep.marks','o','marked.clear'),('arr_sweep','sweep.high','o','sweep.marks'),
 ('arr_sweep','sweep.healed','o','sweep.high'),('arr_sweep','sweep.run','o','sweep.healed heal.at'),('lane_sweep','sweep.lane','o','Sw0.sweep.run')]
for f,n,q,cs in LOOP: PARAM[(P9+f,n)]=LW('2n+'+q); ARG[(P9+f,n)]=[(c,'low9') for c in cs.split()]
ARG[(P9+'arr_heal','heal.run')]+=[('heal.run','K.le.succ('+LOW+', 2n+q, low9)')]; ARG[(P9+'arr_marks','scan.run')]+=[('scan.run','K.le.succ('+LOW+', 2n+q, low9)')]
ARG[(P9+'lane_tidied','swept.run')]=[('Sw0.sweep.lane','(%Equal.sym(Nat, 2n+o, old, eo) : '+Le9('_')+'; four)')]
# from the roots on
for n,cs in[('major.at','J0.major.young'),('majors','major.at')]: PARAM[(P9+'lane_gathered',n)]='+fo9: '+Le9('o')+', +lr9: '+Le9('r')
ARG[(P9+'lane_gathered','major.at')]=[('J0.major.young','lr9')]; ARG[(P9+'lane_gathered','majors')]=[('major.at','fo9, lr9')]
for n,c in[('major.there','Cp0.copy.run'),('major.two','major.there'),('major.run','major.two'),('major.young','major.run')]: PARAM[(P9+'lane_majored',n)]='+lr9: '+Le9('r'); ARG[(P9+'lane_majored',n)]=[(c,'lr9')]
# the same up to the jump
for n in('ends.end','ends.back'): PARAM[(P9+'lane_leg',n)]=LW('b')
ARG[(P9+'lane_leg','ends.end')]=[('Lc0.loads','low9')]; ARG[(P9+'lane_leg','ends.back')]=[('ends.end','low9')]
for n in('ends.all','zero'): ARG[(P9+'lane_leg',n)]=[('Lc0.keep.exp','two')]
ARG[(P9+'lane_start','back.of')]=[('Ll0.ends.back',ARG[(P9+'lane_collected','back.of')][0][1])]; ARG[(P9+'lane_start','saved.of')]=ARG[(P9+'lane_collected','saved.of')]
def hand(f,n,t):
    k=(f,n)
    if k==('plain_gc_ops','load'): return newbody(param(t,'+lw: '+Le9('Nat.add(i, a)')),'Gv9.load.of(own9, m, pages, Nt.Wd.adr{a}, i, Some{Nt.Mem.get(m, Nat.add(i, a))}, lw, Me0.load(m, pages, end, a, i, e, h))')
    if k==('plain_gc_ops','load.ptr'): return newbody(param(t,'+lw: '+Le9('Nat.add(i, a)')),'Gv9.load.of(own9, m, pages, Nt.Wd.ptr{t, d, a, o}, i, Some{Nt.Mem.get(m, Nat.add(i, a))}, lw, Me0.load.ptr(m, pages, end, t, d, a, o, i, e, h))')
    if k==('plain_gc_ops','store'): return newbody(t.replace(', two:',', +two:'),'Gv9.store.of(own9, Hp.State.of(m, r, g), a, w, Some{Hp.State.of(Nt.Wds.set(m, a, w), r, g)}, two, Me0.store(m, r, g, end, a, w, e, h, Gv9.two(own9, a, two)))')
    if k==('plain_arr_heap','store'): return newbody(t.replace(', two:',', +two:').replace(' s: Nt.State',' +s: Nt.State'),'Gv9.store.of(own9, s, x, w, Some{Me0.Write(s, x, w)}, two, Me0.store(s, x, w, in, Gv9.two(own9, x, two)))')
    if k==('plain_lane_code','store'): return newbody(t.replace(', two:',', +two:'),'Gv9.store.of(own9, Lm.St(m, r, g, us), a, w, Some{Lm.St(Nt.Wds.set(m, a, w), r, g, us)}, two, Me0.store(m, r, g, us, end, a, w, e, h, Gv9.two(own9, a, two)))')
    if f=='plain_lane_here' and n in('apart','apart.watch'): t=t.replace('  ((st, (bo','  ((Gv9.four(own9, Lm.Start(q), st), (bo').replace('(four, Unit{}))','(Gv9.four(own9, w, four), Unit{}))')
    if k==('plain_lane_enter','ask.fits'): t=t.replace('Gc.Le('+LOW+', top)','Gc.Le(4n, top)')
    if k==('plain_lane_room_test','ask.exps'): return t.replace('Gv9.locs.run(o, ','Gv9.locs.run(own9, o, ')
    if k==('plain_lane_pages','load'): return newbody(t,'pick.mono(own9, Nt.Wd, Ck.Ok(Gv9.rule(own9), Ck.Adr(w, i)), Nt.Mem.load(m, q, w, i), Nt.Mem.load(m, p, w, i), Me0.load(m, w, i, p, q, le))').replace(' w: Nt.Wd',' +w: Nt.Wd')
    if k==('plain_lane_pages','store.next'): return newbody(t,'pick.next(own9, Ck.Put.ok(Gv9.rule(own9), a), Nt.State.store(Me0.State.paged(s, q), a, w), Nt.State.store(s, a, w), q, p, Me0.store.next(s, a, w, p, q, le, f))').replace(' s: Nt.State',' +s: Nt.State')
    if k==('plain_lane_pages','cell.next'): return newbody(t,"""%Equal.sym(Nat, Gv9.State.next(Me0.State.paged(s, q)), Gv9.State.next(s), next.paged(own9, s, q)) : Me0.Next.made(Bool.pick(Nt.Made, Ck.Cell.ok(Gv9.rule(own9), t, _, List.length(&2, Nt.Wd, ws)), Nt.State.cell(Me0.State.paged(s, q), t, ws), Nt.Made.wrong{}), Gv9.State.cell(own9, s, t, ws), q, p)
  pick.made(own9, Ck.Cell.ok(Gv9.rule(own9), t, Gv9.State.next(s), List.length(&2, Nt.Wd, ws)), Nt.State.cell(Me0.State.paged(s, q), t, ws), Nt.State.cell(s, t, ws), q, p, Me0.cell.next(s, t, ws, p, q, le, f))""").replace(' s: Nt.State',' +s: Nt.State')
    if k==('plain_lane_regs','store.next'): return newbody(t,'pick.next(own9, Ck.Put.ok(Gv9.rule(own9), a), Nt.State.store(Me0.State.wide(s, xs), a, w), Nt.State.store(s, a, w), xs, Me0.store.next(s, a, w, xs, len))')
    if k==('plain_lane_regs','cell.next'): return newbody(t,"""%Equal.sym(Nat, Gv9.State.next(Me0.State.wide(s, xs)), Gv9.State.next(s), next.wide(own9, s, xs, len)) : Me0.Next.made(Bool.pick(Nt.Made, Ck.Cell.ok(Gv9.rule(own9), t, _, List.length(&2, Nt.Wd, ws)), Nt.State.cell(Me0.State.wide(s, xs), t, ws), Nt.Made.wrong{}), Gv9.State.cell(own9, s, t, ws), xs)
  pick.made(own9, Ck.Cell.ok(Gv9.rule(own9), t, Gv9.State.next(s), List.length(&2, Nt.Wd, ws)), Nt.State.cell(Me0.State.wide(s, xs), t, ws), Nt.State.cell(s, t, ws), xs, Me0.cell.next(s, t, ws, xs, len))""").replace('len: Me0.Eight(s)','+len: Me0.Eight(s)').replace('++','+').replace(', s: Nt.State',', +s: Nt.State')
    if k==('plain_gc_look','stays.frame'):
        t=t.replace('(own9, lo, four)','(own9, lo, four)'); l=t.index('_}}}:\n')+6
        t=t[:l]+'      +fr9 = Gv9.four(own9, lo, four)\n'+t[l:].replace(', {==}, four)',', {==}, fr9)').replace('K.le.trans('+LOW+', lo, top, four, ','K.le.trans(2n, 4n, top, {==}, K.le.trans(4n, lo, top, fr9, ').replace('ai, it))))})','ai, it)))))})')
    if k==('plain_arr_heal','step.old') or k==('plain_arr_marks','scan.mark'): t=t.replace('K.le.of_zero(q)','low9')
    if k in(('plain_lane_whole','one.scan'),('plain_lane_scan','scan.go')):
        x='K.le.trans('+LOW+', o, b, fo, ob)' if k[1]=='one.scan' else 'four'; t=t.replace('('+x+', '+x+')','('+x+', Gv9.two(own9, '+('b' if k[1]=='one.scan' else 'lo')+', '+x+'))')
    if k==('plain_lane_tidied','swept.run'): t=t.replace('K.le.sub(2n, old, tw)','K.le.sub(2n, old, Gv9.two(own9, old, four))')
    if k==('plain_lane_collected','known.of'): t=t.replace('(ck, (four, (K.le.trans('+LOW+', w, Nat.add(959n, w), four, L.le.up(959n, w)), hk)','(ck, (Gv9.four(own9, w, four), (Gv9.four(own9, Nat.add(959n, w), K.le.trans('+LOW+', w, Nat.add(959n, w), four, L.le.up(959n, w))), hk)')
    if k==('plain_lane_collected','from.of'): t=t.replace('  ((four, (bo2','  ((Gv9.four(own9, w, four), (bo2')
    if k==('plain_lane_gathered','major.at'): t=re.sub(r'\n  \+fo = [^\n]*','\n  +fo = fo9',t)
    if k==('plain_lane_tidied','tidy.go'):
        t=t.replace('(_, (_, (_, (_, (_, (_, (+wf, _))))))) = before','(_, ((+lo9, (+fn9, (_, +ho9))), (_, (_, (_, (_, (+wf, _))))))) = before'); t=re.sub(r'\n  \+four = [^\n]*','\n  +four = K.le.trans('+LOW+', start, o, lo9, K.le.trans(start, hp, o, Wr.fit.le(new, start, hp, fn9), ho9))',t)
    if k==('plain_lane_gathered','gather.lane'):
        t=t.replace('      G0.gather.lane(','      (_, ((+lo9, (+fn9, (+ag9, +ho9))), _)) = bf\n      +fo9 = K.le.trans('+LOW+', start, o, lo9, K.le.trans(start, hp, o, Wr.fit.le(new, start, hp, fn9), ho9))\n      +ab9 = Wr.aged.from(old, o, r, b, ag9)\n      G0.gather.lane(',1)
        t=arg(t,'majors','fo9, K.le.trans('+LOW+', o, r, fo9, K.le.trans(o, b, r, L.fst(Sp.Le(o, b), Sp.Le(b, r), ab9), L.snd(Sp.Le(o, b), Sp.Le(b, r), ab9)))')
    if k==('plain_gc_done','scan.end'): t=t.replace('+sim = {(four, ','+sim = {(Gv9.four(own9, lo, four), ')
    if k==('plain_lane_slide','slide.run'): t=t.replace('K.le.succ(2n, j, two)','K.le.succ('+LOW+', j, two)')
    if k==('plain_arr_row','at.moves'): return newbody(t.replace(' s: Nt.State',' +s: Nt.State').replace(' t: Nt.State',' +t: Nt.State'),'at.with(own9, s, t, a, lo, h)')
    if k in PARAM: t=param(t,PARAM[k])
    for g,x in ARG.get(k,[]): t=arg(t,g,x)
    return t
WORDS='ptr{_, _, _, _} ctor{_} odd{_} lab{_} rfl{} opq{} nil{} nat{_} word{_, _} u32{_} fun{_} exp{_} none{} hdr{_, _} fwd{_} num{_} arr{_, _, _, _} flat{_, _} slot{_, _} raw{_}'
def extra(f):
    if f=='plain_lane_pages': return """def pick.mono(+own9: Nat, -A: Data, b: Bool, -x: Maybe<&2, A>, -y: Maybe<&2, A>, h: Me0.Mono(A, x, y)) -> Me0.Mono(A, Bool.pick(Maybe<&2, A>, b, x, None{}), Bool.pick(Maybe<&2, A>, b, y, None{})):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def pick.next(+own9: Nat, b: Bool, -x: Maybe<&2, Nt.State>, -y: Maybe<&2, Nt.State>, -q: Nat, -p: Nat, h: Me0.Next.maybe(x, y, q, p)) -> Me0.Next.maybe(Bool.pick(Maybe<&2, Nt.State>, b, x, None{}), Bool.pick(Maybe<&2, Nt.State>, b, y, None{}), q, p):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def pick.made(+own9: Nat, b: Bool, -x: Nt.Made, -y: Nt.Made, -q: Nat, -p: Nat, h: Me0.Next.made(x, y, q, p)) -> Me0.Next.made(Bool.pick(Nt.Made, b, x, Nt.Made.wrong{}), Bool.pick(Nt.Made, b, y, Nt.Made.wrong{}), q, p):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def next.paged(+own9: Nat, s: Nt.State, +q: Nat) -> {Gv9.State.next(Me0.State.paged(s, q)) == Gv9.State.next(s) : Nat}:
  match s:
    case Nt.State{_, Nil{}, _, _, _}:
      {==}
"""+''.join('    case Nt.State{_, Con{Nt.Wd.'+w+', _}, _, _, _}:\n      {==}\n' for w in ['adr{_}']+re.findall(r'\w+\{[^}]*\}',WORDS))
    if f=='plain_lane_regs': return """def pick.next(+own9: Nat, b: Bool, -x: Maybe<&2, Nt.State>, -y: Maybe<&2, Nt.State>, -xs: List<&2, Nt.Wd>, h: Me0.Next.maybe(x, y, xs)) -> Me0.Next.maybe(Bool.pick(Maybe<&2, Nt.State>, b, x, None{}), Bool.pick(Maybe<&2, Nt.State>, b, y, None{}), xs):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def pick.made(+own9: Nat, b: Bool, -x: Nt.Made, -y: Nt.Made, -xs: List<&2, Nt.Wd>, h: Me0.Next.made(x, y, xs)) -> Me0.Next.made(Bool.pick(Nt.Made, b, x, Nt.Made.wrong{}), Bool.pick(Nt.Made, b, y, Nt.Made.wrong{}), xs):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def next.wide(+own9: Nat, s: Nt.State, +xs: List<&2, Nt.Wd>, len: Me0.Eight(s)) -> {Gv9.State.next(Me0.State.wide(s, xs)) == Gv9.State.next(s) : Nat}:
  match s:
    case Nt.State{+m, Nil{}, +pages, +max, +oks}:
      Me0.len.no({Gv9.State.next(Me0.State.wide(Nt.State{m, Nil{}, pages, max, oks}, xs)) == 0n : Nat}, len)
    case Nt.State{_, Con{Nt.Wd.adr{_}, _}, _, _, _}:
      {==}
"""+''.join('    case Nt.State{_, Con{Nt.Wd.'+re.sub(r'([a-z]+)(\{.*)',r'\1\2',w)+', _}, _, _, _}:\n      {==}\n' for w in re.findall(r'\w+\{[^}]*\}',WORDS))
    if f=='plain_arr_row': return """def at.with(+own9: Nat, s: Nt.State, t: Nt.State, +a: Nat, +lo: Sp.Le(2n, a), h: As.Moves(s, t)) -> {Gv9.State.at(own9, t, a) == Gv9.State.at(own9, s, a) : Maybe<&2, Nt.Wd>}:
  match s t h:
    case Nt.State{+m, _, +pages, _, _} Nt.State{+n, _, +pages2, _, _} Tuple{o, Tuple{_, Tuple{e, _}}}:
      %Equal.sym(Nat, pages2, pages, e) : {Gv9.Mem.load(own9, n, _, Nt.Wd.adr{a}, 0n) == Gv9.Mem.load(own9, m, pages, Nt.Wd.adr{a}, 0n) : Maybe<&2, Nt.Wd>}
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, z => Bool.pick(Maybe<&2, Nt.Wd>, Ck.Ok(Gv9.rule(own9), a), z, None{}), Nt.Mem.load.if(Nt.Mem.has(a, pages), n, a), Nt.Mem.load.if(Nt.Mem.has(a, pages), m, a), Me0.only.at(m, n, pages, a, lo, o))
"""
    return ''
M0=lambda x:{'Me0':R9+x+'.bend'}
WR={'Wr':R9+'gc_write.bend','L':R9+'gc_lin.bend'}
extra_imports={'plain_lane_tidied':WR,'plain_lane_gathered':WR,'plain_gc_ops':M0('gc_ops'),'plain_arr_heap':M0('arr_heap'),'plain_lane_code':M0('lane_code'),'plain_arr_row':{**M0('arr_row'),'Ck':'src/Compiler/Native/proofs/checked.bend'},'plain_lane_pages':{**M0('lane_pages'),'Ck':'src/Compiler/Native/proofs/checked.bend'},'plain_lane_regs':{**M0('lane_regs'),'Ck':'src/Compiler/Native/proofs/checked.bend'}}
