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
    if k==('plain_gc_ops','store'): return newbody(t.replace(', two:',', +two:'),'Gv9.store.of(own9, Hp.State.of(m, r, g), a, w, Some{Hp.State.of(Nt.Wds.set(m, a, w), r, g)}, two, fr9, Me0.store(m, r, g, end, a, w, e, h, Gv9.two(own9, a, two)))')
    if k==('plain_arr_heap','store'): return newbody(t.replace(', two:',', +two:').replace(' s: Nt.State',' +s: Nt.State'),'Gv9.store.of(own9, s, x, w, Some{Me0.Write(s, x, w)}, two, fr9, Me0.store(s, x, w, in, Gv9.two(own9, x, two)))')
    if k==('plain_lane_code','store'): return newbody(t.replace(', two:',', +two:'),'Gv9.store.of(own9, Lm.St(m, r, g, us), a, w, Some{Lm.St(Nt.Wds.set(m, a, w), r, g, us)}, two, fr9, Me0.store(m, r, g, us, end, a, w, e, h, Gv9.two(own9, a, two)))')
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
    if f in('plain_lane_collected','plain_lane_start') and n=='saved.of': t=t.replace('((+sa, _), _) = or','((+sa, _), +od9) = or'); t=re.sub(r'\(\+ak, (_|\+far)\)','(+ak, +far9)',t)
    if k in PARAM: t=param(t,PARAM[k])
    for g,x in ARG.get(k,[]): t=arg(t,g,x)
    return t
WORDS='ptr{_, _, _, _} ctor{_} odd{_} lab{_} rfl{} opq{} nil{} nat{_} word{_, _} u32{_} fun{_} exp{_} none{} hdr{_, _} fwd{_} num{_} arr{_, _, _, _} flat{_, _} slot{_, _} raw{_}'
def extra(f):
    if f=='plain_lane_enter': return '''def place.apart(+own9: Gv9.Low, +y: Rt.Layout, +q: R.Places, +ks: Me0.Spots(), +us: Me0.Words(), +w: Nat, +most: Nat, place: Lc0.Place(own9, y, q, Gc.Lim.none{}, ks, us, w, most)) -> Hp.Spots.apart(ks, w, Rl.Watch.back()):
  (_, (_, (_, (_, (ak, _))))) = place
  ak
'''
    if f=='plain_lane_pages': return """def pick.mono(+own9: Gv9.Low, -A: Data, b: Bool, -x: Maybe<&2, A>, -y: Maybe<&2, A>, h: Me0.Mono(A, x, y)) -> Me0.Mono(A, Bool.pick(Maybe<&2, A>, b, x, None{}), Bool.pick(Maybe<&2, A>, b, y, None{})):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def pick.next(+own9: Gv9.Low, b: Bool, -x: Maybe<&2, Nt.State>, -y: Maybe<&2, Nt.State>, -q: Nat, -p: Nat, h: Me0.Next.maybe(x, y, q, p)) -> Me0.Next.maybe(Bool.pick(Maybe<&2, Nt.State>, b, x, None{}), Bool.pick(Maybe<&2, Nt.State>, b, y, None{}), q, p):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def pick.made(+own9: Gv9.Low, b: Bool, -x: Nt.Made, -y: Nt.Made, -q: Nat, -p: Nat, h: Me0.Next.made(x, y, q, p)) -> Me0.Next.made(Bool.pick(Nt.Made, b, x, Nt.Made.wrong{}), Bool.pick(Nt.Made, b, y, Nt.Made.wrong{}), q, p):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def next.paged(+own9: Gv9.Low, s: Nt.State, +q: Nat) -> {Gv9.State.next(Me0.State.paged(s, q)) == Gv9.State.next(s) : Nat}:
  match s:
    case Nt.State{_, Nil{}, _, _, _}:
      {==}
"""+''.join('    case Nt.State{_, Con{Nt.Wd.'+w+', _}, _, _, _}:\n      {==}\n' for w in ['adr{_}']+re.findall(r'\w+\{[^}]*\}',WORDS))
    if f=='plain_lane_regs': return """def pick.next(+own9: Gv9.Low, b: Bool, -x: Maybe<&2, Nt.State>, -y: Maybe<&2, Nt.State>, -xs: List<&2, Nt.Wd>, h: Me0.Next.maybe(x, y, xs)) -> Me0.Next.maybe(Bool.pick(Maybe<&2, Nt.State>, b, x, None{}), Bool.pick(Maybe<&2, Nt.State>, b, y, None{}), xs):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def pick.made(+own9: Gv9.Low, b: Bool, -x: Nt.Made, -y: Nt.Made, -xs: List<&2, Nt.Wd>, h: Me0.Next.made(x, y, xs)) -> Me0.Next.made(Bool.pick(Nt.Made, b, x, Nt.Made.wrong{}), Bool.pick(Nt.Made, b, y, Nt.Made.wrong{}), xs):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def next.wide(+own9: Gv9.Low, s: Nt.State, +xs: List<&2, Nt.Wd>, len: Me0.Eight(s)) -> {Gv9.State.next(Me0.State.wide(s, xs)) == Gv9.State.next(s) : Nat}:
  match s:
    case Nt.State{+m, Nil{}, +pages, +max, +oks}:
      Me0.len.no({Gv9.State.next(Me0.State.wide(Nt.State{m, Nil{}, pages, max, oks}, xs)) == 0n : Nat}, len)
    case Nt.State{_, Con{Nt.Wd.adr{_}, _}, _, _, _}:
      {==}
"""+''.join('    case Nt.State{_, Con{Nt.Wd.'+re.sub(r'([a-z]+)(\{.*)',r'\1\2',w)+', _}, _, _, _}:\n      {==}\n' for w in re.findall(r'\w+\{[^}]*\}',WORDS))
    if f=='plain_arr_row': return """def at.with(+own9: Gv9.Low, s: Nt.State, t: Nt.State, +a: Nat, +lo: Sp.Le(2n, a), h: As.Moves(s, t)) -> {Gv9.State.at(own9, t, a) == Gv9.State.at(own9, s, a) : Maybe<&2, Nt.Wd>}:
  match s t h:
    case Nt.State{+m, _, +pages, _, _} Nt.State{+n, _, +pages2, _, _} Tuple{o, Tuple{_, Tuple{e, _}}}:
      %Equal.sym(Nat, pages2, pages, e) : {Gv9.Mem.load(own9, n, _, Nt.Wd.adr{a}, 0n) == Gv9.Mem.load(own9, m, pages, Nt.Wd.adr{a}, 0n) : Maybe<&2, Nt.Wd>}
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, z => Bool.pick(Maybe<&2, Nt.Wd>, Ck.Ok(Gv9.rule(own9), a), z, None{}), Nt.Mem.load.if(Nt.Mem.has(a, pages), n, a), Nt.Mem.load.if(Nt.Mem.has(a, pages), m, a), Me0.only.at(m, n, pages, a, lo, o))
"""
    return ''
M0=lambda x:{'Me0':R9+x+'.bend'}
WR={'Wr':R9+'gc_write.bend','L':R9+'gc_lin.bend'}
extra_imports={'plain_lane_tidied':WR,'plain_lane_gathered':WR,'plain_gc_ops':M0('gc_ops'),'plain_arr_heap':M0('arr_heap'),'plain_lane_code':M0('lane_code'),'plain_arr_row':{**M0('arr_row'),'Ck':'src/Compiler/Native/proofs/checked.bend'},'plain_lane_pages':{**M0('lane_pages'),'Ck':'src/Compiler/Native/proofs/checked.bend'},'plain_lane_regs':{**M0('lane_regs'),'Ck':'src/Compiler/Native/proofs/checked.bend'}}

# no store in a shut place: the words that a def stores are free (Free), and a scan has a zone apart from them (Far)
FR9=lambda a,n,x='fr9': f'+{x}: Gv9.Free(own9, {a}, {n})'
def CUT(b,n,i,p,le,h='fr9'): return f'Gv9.cut(own9, {b}, {n}, {i}, {p}, {le}, {h})'
IB='Nat.add(i, b)'
ONE=CUT(IB,'1n+p0','0n','1n','K.le.of_zero(p0)'); REST=CUT(IB,'1n+p0','1n','p0','K.le.refl(1n+p0)')
FOUR=CUT('b','n','4n','p','(%sum : Sp.Le(4n+p, _); K.le.refl(4n+p))')
FREE={(P9+f,n):(ps,cs) for f,n,ps,cs in [
 ('gc_ops','store',[FR9('a','1n')],[]),('arr_heap','store',[FR9('x','1n')],[]),('lane_code','store',[FR9('a','1n')],[]),
 ('gc_copy','words.run',[FR9(IB,'p')],[('words.run',REST),('O0.store',ONE)]),('gc_copy','copy.run',[FR9('b','n')],[('words.run','fr9'),('copy.run',FOUR)]),
 ('gc_back','words.run',[FR9(IB,'p')],[('words.run',REST),('O0.store',ONE)]),('gc_back','back.run',[FR9('b','n')],[('words.run','fr9'),('back.run',FOUR)]),
 ('gc_move','rest.run',[FR9(IB,'p')],[('rest.run',REST),('O0.store',ONE),('rest.call','(%four : Gv9.Free(own9, Nat.add(_, b), p0); fr9)')]),
 ('gc_move','rest.call',[FR9('4n+b','p')],[('Cp0.copy.run','fr9')]),
 ('gc_move','move.new',[FR9('top','1n+p'),FR9('a','1n','fa9')],[('rest.run',CUT('top','1n+p','1n','p','K.le.refl(1n+p)')),('O0.store',lambda a:'fa9' if a[5]=='a' else CUT('top','1n+p','0n','1n','K.le.of_zero(p)'))]),
 ('gc_move','move.cell',[FR9('top','k'),FR9('a','1n','fa9')],[('move.new','fr9, fa9')]),
 ('gc_look','run.new',[FR9('top','k'),FR9('a','1n','fa9')],[('Mv0.move.cell','fr9, fa9')]),
 ('gc_look','goes.new',[],[('run.new','Gv9.zone.slot(own9, z, h1, m1, Nat.add(k, top), ns1, i, j, q1, e1, z1, top, k, zf9, inv1, K.le.trans(i, 1n+b, top, L.le.up(1n+c, i), ub), K.le.refl(Nat.add(k, top))), Gv9.zone.cell(own9, z, a, zf9, r)')]),
 ('gc_pass','move.first',[FR9('a','1n')],[('O0.store','fr9')]),('gc_pass','move.second',[FR9('1n+a','1n')],[('O0.store','fr9')]),
 ('gc_pass','pass.old',[FR9('Me0.At.at(u)','1n')],[('move.first','fr9'),('move.second','fr9')]),('gc_pass','pass.new',[FR9('Me0.At.at(u)','1n')],[('move.first','fr9'),('move.second','fr9')]),
 ('gc_pass','follow.old',[FR9('a','1n')],[('move.first','fr9')]),('gc_pass','follow.new',[FR9('a','1n')],[('move.first','fr9')]),
 ('gc_scan','run.old',[FR9('Ps.At.at(u)','1n')],[('Ps0.pass.old','fr9')]),('gc_scan','run.new',[FR9('Ps.At.at(u)','1n')],[('Ps0.pass.new','fr9')]),
 ('gc_scan','follow.old',[FR9('a','1n')],[('Ps0.follow.old','fr9')]),('gc_scan','follow.new',[FR9('a','1n')],[('Ps0.follow.new','fr9')]),
 ('gc_scan','step',[],[('run.old','Gv9.zone.slot(own9, z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Ps.At.at(u), 1n, zf9, inv, K.le.refl(Ps.At.at(u)), lt)')]),
 ('gc_scan','step.new',[],[('run.new','Gv9.zone.slot(own9, z, h, m, top, ns, Ps.At.at(u), j, q, es, zs, Ps.At.at(u), 1n, zf9, inv, K.le.refl(Ps.At.at(u)), lt)')]),
 ('gc_scan','follow.case',[],[(c,'Gv9.zone.slot(own9, z, h, m, top, ns, i, j, q, es, zs, b, 1n, zf9, inv, ib, lt)') for c in('follow.old','follow.new')]),
]}
TL9=lambda a,y:f'+fr9: Gv9.Till(own9, {a}, {y})'
FREE[(P9+'arr_heal','heal.copied')]=([TL9('x','y')],[('Ah0.store','Gv9.till.free(own9, x, y, 1n, lt, fr9)')])
FREE[(P9+'arr_marks','scan.mark')]=([TL9('2n+q','y')],[('Ah0.store','Gv9.till.free(own9, 2n+q, y, 1n, lt, fr9)')])
for f,n,a,y,cs in[('arr_heal','step.old','q','y','heal.copied'),('arr_heal','step.new','q','y','step.old'),('arr_heal','step.arr','q','y','step.new'),('arr_heal','step.word','q','y','step.arr'),('arr_heal','heal.run','q','y','step.word'),
 ('arr_marks','scan.arr','q','y','scan.mark'),('arr_marks','scan.word','q','y','scan.arr'),('arr_marks','scan.run','q','y','scan.word'),
 ('arr_sweep','heal.at','o','y','He0.heal.run'),('arr_sweep','scan.at','o','y','Mk0.scan.run'),('arr_sweep','marked.clear','o','tp','scan.at'),('arr_sweep','sweep.marks','o','tp','marked.clear'),('arr_sweep','sweep.high','o','tp','sweep.marks'),
 ('arr_sweep','sweep.healed','o','tp','sweep.high'),('arr_sweep','sweep.run','o','tp','sweep.healed heal.at'),('lane_sweep','sweep.lane','o','tp','Sw0.sweep.run')]: FREE[(P9+f,n)]=([TL9('2n+'+a,y)],[(c,'fr9') for c in cs.split()])
FREE[(P9+'arr_heal','heal.run')][1].append(('heal.run','Gv9.till.up(own9, 2n+q, y, 1n, fr9)')); FREE[(P9+'arr_marks','scan.run')][1].append(('scan.run','Gv9.till.up(own9, 2n+q, y, 1n, fr9)'))
IA='Nat.add(i, a)'
for f,st in[('lane_code','store'),('lane_leg','Lc0.store')]:
    FREE[(P9+f,'saves')]=([FR9(IA,'Nv.Wds.length(vs)')],[(st,CUT(IA,'1n+n','0n','1n','K.le.of_zero(n)')),('saves',CUT(IA,'1n+n','1n','n','K.le.refl(1n+n)'))])
    FREE[(P9+f,'save.all')]=([FR9('at','n')],[('saves','(%Equal.sym(Nat, Nv.Wds.length(ws), n, len) : Gv9.Free(own9, at, _); fr9)')])
    FREE[(P9+f,'ends.saved')]=([FR9('at','n')],[('save.all','fr9')])
    FREE[(P9+f,'ends.store')]=([FR9('w','1n')],[(st,'fr9')]); FREE[(P9+f,'ends.all')]=([FR9('w','1n')],[('ends.store','fr9')])
FREE[(P9+'lane_leg','zero.store')]=([FR9('w','1n')],[('Lc0.store','fr9')]); FREE[(P9+'lane_leg','zero')]=([FR9('w','1n')],[('zero.store','fr9')])
def slides(): 
    for n in('slide.plain','slide.low','slide.past','slide.high'): FREE[(P9+'lane_slide',n)]=([FR9('j','1n')],[('Sl0.store.next','fr9')])
slides()
FREE[(P9+'gc_slide','store.next')]=([FR9('j','1n')],[('O0.store','fr9')])
FREE[(P9+'lane_slide','slide.step')]=([FR9('j','1n')],[(c,'fr9') for c in('slide.plain','slide.low','slide.past','slide.high')])
FREE[(P9+'lane_slide','slide.run')]=([FR9('j','n')],[('slide.step',CUT('j','1n+p','0n','1n','K.le.of_zero(p)')),('slide.run',CUT('j','1n+p','1n','p','K.le.refl(1n+p)'))])
FREE[(P9+'lane_slide','slide.lane')]=([FR9('j','n')],[('slide.run','fr9')])
# at the lane: the shut places are some of those that the lane never writes
SKROOT=[('lane_whole','slid'),('lane_scan','scan.go'),('lane_tidied','swept.run'),('lane_majored','major.there'),('lane_collected','saved.of'),('lane_collected','run.of'),('lane_collected','back.of'),
 ('lane_start','saved.of'),('lane_start','run.of'),('lane_start','back.of')]
SHUT9='Gv9.Low.shut(own9)'
def F9(f,n,ps,*cs): FREE[(P9+f,n)]=(ps,list(cs))
F9('lane_whole','one.scan',[f'+of9: Me0.Outside({SHUT9}, o, hi)'],('Al0.scan.all',f'Me0.outside.far({SHUT9}, o, hi, b, t, t, ens, of9, ob, K.le.trans(o, b, t, ob, bt), K.le.trans(t, end, hi, te, eh), K.le.trans(ens, end, hi, he, eh))'))
F9('lane_whole','go.roots',[],('one.scan',f'Me0.outside.sub({SHUT9}, ks, o, hi, out, sk9)'))
F9('lane_whole','slid',[],('Ls0.slide.lane','Gv9.lane.out(own9, ks, o, hi, d, cz, out, sk9, od, K.le.trans(Nat.add(cz, d), top, hi, (%sum : Sp.Le(Nat.add(cz, d), _); K.le.mono(cz, d, t, dt)), K.le.trans(top, end, hi, te, eh)))'))
F9('lane_scan','scan.go',[],('Al0.scan.all',f'Me0.far.sub({SHUT9}, ks, lo, hi, at, ens, fk, sk9)'))
F9('lane_tidied','swept.run',[],('Sw0.sweep.lane','(%Equal.sym(Nat, 2n+o, old, eo) : Gv9.Till(own9, _, Rm.Top(rg)); Gv9.lane.till(own9, ks, old, Rm.Top(rg), Me0.outside.less(ks, old, G.Most(g), Rm.Top(rg), tm, be), sk9))'))
MOST9='Gv9.lane.most(g, h, end1, gr, ok1, pg1)'
F9('lane_majored','major.there',[],('Cp0.copy.run',f'Gv9.lane.out(own9, ks, o, Me0.Most(g), t, n, out, sk9, K.le.trans(o, b, t, ob, bt), K.le.trans(Nat.add(n, t), end1, Me0.Most(g), nt, {MOST9}))'))
WAT9='Gv9.lane.count(own9, ks, w, ak, sk9)'
for f,q in(('lane_collected','Lc0'),('lane_start','Ll0')):
    mo='Nat.mul(Hp.Eng.max(g), Nt.Page.words())'
    def hi9(a,n,oa,le): return f'Gv9.lane.high(own9, ks, Lm.Start(q), Lm.Old(q), {mo}, {a}, {n}, far9, sk9, {oa}, K.le.trans(Nat.add({n}, {a}), end1, {mo}, {le}, {MOST9}))'
    F9(f,'back.of',[],('Bk0.back.run',f"Gv9.lane.back(own9, ks, w, j, Lm.Start(q), {'Me0' if q=='Lc0' else 'Lcd'}.small.keep(x, xs, zs, hn, hx), base, ak, sk9)"))
    F9(f,'run.of',[],(q+'.ends.all',WAT9))
    F9(f,'saved.of',[],(q+'.ends.saved',hi9('top','n','od9','nt')),('Cp0.copy.run',hi9('Nat.add(n, top)','j','K.le.trans(Lm.Old(q), top, Nat.add(n, top), od9, L.le.up(n, top))','all')))
F9('lane_enter','ask.one',[],('Ll0.zero','Gv9.lane.count(own9, ks, w, place.apart(own9, y, q, ks, us, w, Lg.Most(g), place), sk9)'))
SKN={}
def ksof(x):
    ps=[n for n,ty in sig(*x) if re.search(r'Spots\(\)$|List<&2, (Sp|Gc)\.Spot>$',ty.strip())]
    return ('ps' if x[1]=='one.scan' else 'ks' if 'ks' in ps else None)
def setup10():
    todo=[]
    for a,b in SKROOT+[('lane_enter','ask.one')]:
        for d in(R9,'src/Targets/Spirv/Build/proofs/'):
            if (d+a+'.bend',b) in T: SKN[(d+a+'.bend',b)]=ksof((d+a+'.bend',b)); todo.append((d+a+'.bend',b))
    no=set()
    while todo:
        for c in back[todo.pop()]:
            if c in T and c not in SKN:
                k=ksof(c)
                if k: SKN[c]=k; todo.append(c)
                else: no.add(c)
    print('no ks:',sorted((os.path.basename(a),b) for a,b in no))
def subs(f,n,t):
    me=next((x for x in SKN if (name(x[0]),x[1])==(f,n)),None)
    if me: t=param(t,f'+sk9: Sh.Sub(Gv9.Low.shut(own9), {SKN[me]})')
    for (p,b),kn in SKN.items():
        idx=[x for x,_ in sig(p,b)].index(kn)+1
        qs=[b] if name(p)==f else [q+'.'+b for q in {m[1] for m in re.finditer(r'(?<![\w.])([A-Z]\w*0)\.'+re.escape(b)+r'\(',t)} if alias9(f,q)==name(p)]
        for q in qs:
            def g(a,q=q):
                e=a[idx]
                if FAR and (p,b) not in S: return 'Gv9.side.low(own9, ks, g, sk9)'
                if me and e==SKN[me]: return 'sk9'
                print('sub:',f,n,q,e[:80]); return SUBS.get(e,'sk9')
            t=arg(t,q,g)
    return t
SUBS={'C.Marked(ks, w)':'Sh.sub.right(Gv9.Low.shut(own9), [Sp.Spot{w, 1n}, Sp.Spot{Nat.add(959n, w), 1n}], ks, sk9)'}
ZROOT={('src/Compiler/Runtime/proofs/'+a+'.bend',b) for a,b in[('gc_look','goes.new'),('gc_scan','step'),('gc_scan','step.new'),('gc_scan','follow.case')]}
def zone_of(x):
    # the zone that a def knows to be fine
    t=D(x[0])[0][x[1]]; m=re.search(r':\s*(?:In\.)?Zone\.fine\((\w+)\)',t[:end9(t,t.index('('))] if '(' in t else ''); return m and m[1]
ZF=set(); ZN={}
def setup9():
    ZF.update(ZROOT); zt=list(ZROOT); ZNO=set()
    while zt:
        for c in back[zt.pop()]:
            if c in T and c not in ZF:
                if zone_of(c): ZF.add(c); zt.append(c)
                else: ZNO.add(c)
    print('far from here on:',sorted((os.path.basename(a),b) for a,b in ZNO))
    ZN.update({(name(a),b):zone_of((a,b)) for a,b in ZF})
def free(f,n,t):
    k=(f,n); ps,cs=FREE.get(k,([],[]))
    for x in ps: t=param(t,x)
    if k in ZN: t=param(t,f'+zf9: Gv9.Far(own9, {ZN[k]})')
    for g,x in cs: t=arg(t,g,x)
    if k in ZN or k in ZHAND:
        z=ZHAND.get(k,'zf9')
        for a,b in ZN:
            if a==f: t=arg(t,b,z)
            else:
                h={m[1] for m in re.finditer(r'(?<![\w.])([A-Z]\w*0)\.'+re.escape(b)+r'\(',t)}
                for q in h:
                    if alias9(f,q)==a: t=arg(t,q+'.'+b,z)
    t=subs(f,n,t)
    if k==(P9+'lane_collected','collect.lane'): t=t.replace('a, f, ds, m, r,','a, f, ds, sk9, m, r,').replace('Cl.steps.of(g), sk9)','Cl.steps.of(g))')
    if k in((P9+'gc_copy','copy.run'),(P9+'gc_back','back.run')): t=t.replace('=> sum =>','=> +sum =>')
    return t
def alias9(f,q):
    # the made file behind the alias q of the made file f
    p=next(a for a,_ in T if name(a)==f); g=D(p)[1].get(q[:-1]); return g and name(g)
ZHAND={}

# the entry of a function in the whole memory (seen_col.py far)
HI9='Gv9.Hi(own9)'; BW='Nat.add(Rl.Watch.back(), w)'
def later9(h,gr): return f'Gv9.side.later(own9, ks, g, {h}, {gr}, sk9)'
WP={(P9+'lane_code','load.exp'):f'+hi9: Sp.Le(1n+w, {HI9})',(P9+'lane_code','loads'):f'+hi9: Sp.Le(Nat.add(n, Nat.add(i, a)), {HI9})',(P9+'lane_code','keep.exp'):f'+hb9: Sp.Le({BW}, {HI9})',
 (P9+'gc_ops','load'):f'+hi9: Sp.Le(1n+Nat.add(i, a), {HI9})',
 **{(P9+'lane_leg',n):f'+hi9: Sp.Le(Nat.add(n, b), {HI9})' for n in('ends.end','ends.back')},**{(P9+'lane_leg',n):f'+hb9: Sp.Le({BW}, {HI9})' for n in('ends.all','zero')}}
WA={(P9+'lane_code','load.exp'):[('O0.load','hi9')],(P9+'lane_code','loads'):[('loads',f'L.le.slide(1n, p, b, {HI9}, hi9)'),('O0.load',f'L.le.skip(1n, p, b, {HI9}, hi9)')],
 (P9+'lane_code','keep.exp'):[('load.exp',lambda a:f'K.le.trans(1n+w, {BW}, {HI9}, L.le.right(1n, Rl.Watch.back(), w, {{==}}), hb9)' if a[6]=='w' else 'hb9')],
 (P9+'lane_leg','ends.end'):[('Lc0.loads','hi9')],(P9+'lane_leg','ends.back'):[('ends.end','hi9')],(P9+'lane_leg','ends.all'):[('Lc0.keep.exp','hb9')],(P9+'lane_leg','zero'):[('Lc0.keep.exp','hb9')]}
if FAR:
    low9f=lambda x:x.replace('Gv9.','Lw9.').replace('(own9, ','(Gv9.low(own9), ').replace('sk9','Gv9.side.low(own9, ks, g, sk9)')
    LS=P9+'lane_start'; G2=dict((c,x) for c,x in FREE[(LS,'saved.of')][1])
    hb=f'K.le.trans({BW}, end, {HI9}, be, Gv9.side.end(own9, ks, g, end, ok, pg, sk9))'
    F9('lane_start','run.of',[],('Ll0.ends.all',f'Gv9.lane.count(own9, ks, w, g, ak, sk9, {hb}), {hb}'),('Fa0.call','ks, ok, sk9'))
    F9('lane_start','saved.of',[],('Ll0.ends.saved',f"({low9f(G2['Ll0.ends.saved'])}, K.le.trans(Nat.add(n, top), end1, {HI9}, nt, Gv9.side.end(own9, ks, h, end1, ok1, pg1, {later9('h','gr')})))"),
       ('Cp0.copy.run',low9f(G2['Cp0.copy.run'])),('Fa0.call',f"ks, ok1, {later9('h','gr')}"))
    F9('lane_start','back.of',[],('Bk0.back.run',low9f(FREE[(LS,'back.of')][1][0][1])),('Ll0.ends.back',f"K.le.trans(Nat.add(n, b), end, {HI9}, nb, Gv9.side.end(own9, ks, h2, end, ok2, pg2, {later9('h2','gr2')}))"))
    hb=f'K.le.trans({BW}, Gc.Regs.end(r), {HI9}, base.end(own9, y, q, r, new, old, ks, us, w, Lg.Most(g), place, fit), Gv9.side.end(own9, ks, g, Gc.Regs.end(r), eng, end, sk9))'
    F9('lane_enter','ask.one',[],('Ll0.zero',f'Gv9.lane.count(own9, ks, w, g, place.apart(own9, y, q, ks, us, w, Lg.Most(g), place), sk9, {hb}), {hb}'))
def call9(t,f,g):
    # each call of f, by its arguments
    i=5; o=t[:5]
    while True:
        j=t.find(f+'(',i)
        if j<0: return o+t[i:]
        if t[j-1].isalnum() or t[j-1] in '._': o+=t[i:j+1]; i=j+1; continue
        a,k=split(t,j+len(f)); o+=t[i:j]+g(a); i=k
def wide(f,n,t,used):
    k=(f,n)
    if k in WP: t=param(t,WP[k])
    for g,x in WA.get(k,[]): t=arg(t,g,x)
    if k==(P9+'gc_ops','load'): t=t.replace('lw, Me0.load(','lw, hi9, Me0.load(')
    if f==P9+'lane_start':
        eng=lambda a,i,s: (split(a[i],a[i].index('('))[0][2] if s else a[i])
        t=call9(t,'Rv0.Reserve',lambda a:('Rv0.Reserve(' if eng(a,5,0).startswith('Fa.Eng(') else 'Rv1.Reserve(Gv9.low(')+(a[0]+', ' if eng(a,5,0).startswith('Fa.Eng(') else a[0]+'), ')+', '.join(a[1:])+')')
        t=call9(t,'Sp0.Fn.run',lambda a:('Sp0.Fn.run('+a[0]+', ' if eng(a,4,1).startswith('Fa.Eng(') else 'Sp1.Fn.run(Gv9.low('+a[0]+'), ')+', '.join(a[1:])+')') if 'copy.far' not in t else t
        t=t.replace('Rv0.Reserved(own9','Rv1.Reserved(Gv9.low(own9)').replace('Fa0.call(','Fa0.call.up(')
        if n in('saved.of','back.of'):
            h,e,pg,cp,ok,fo,sd,run=('h','end1','pg1','cap','ok1','fo1',later9('h','gr'),'Cp0.copy.run') if n=='saved.of' else ('h2','end','pg2','cap','ok2','fo2',later9('h2','gr2'),'Bk0.back.run')
            def rn(a):
                assert a[5]==f'Fa.Eng(far, {h})' and a[10:13]==['e2','{==}','cap2'],a
                b=split('x'+a[13],1)[0]; assert b[1].startswith('K.le.trans('); b[1]='all'
                return run+'('+', '.join(a[:5]+[h]+a[6:10]+[e,pg,cp]+['('+', '.join(b)+')']+a[14:])+')'
            def cl(a):
                assert a[12]==f'Fa.Eng(far, {h})',a
                return 'copy.far('+', '.join(['own9','far']+a[1:8]+['has']+a[8:12]+[h,'ks',fo,ok,sd]+a[13:])+')'
            t=call9(call9(t,run,rn),'Lcd0.copy.lane',cl)
        if n=='': t=COPYFAR+t; used.update({'W1':COL+'plain_lane_whole.bend','Fa0':OUT+'plain_lane_far.bend','St0':OUT+'plain_gc_steps.bend','Sp0':OUT+'plain_gc_spec.bend','Sw':'src/Compiler/Runtime/proofs/'+'lane_sweep.bend','W':'src/Compiler/Runtime/proofs/lane_whole.bend','Gv9':GS})
        if 'Rv1.' in t: used['Rv1']=COL+'plain_lane_reserve.bend'
        if 'Sp1.' in t: used['Sp1']=COL+'plain_gc_spec.bend'
        if 'Lw9.' in t: used['Lw9']=LOWS
    if f==P9+'lane_enter' and n=='': t=t.replace('Lc0.Place(own9','Lc0.Place(Gv9.low(own9)')
    return t.replace('+sk9: Sh.Sub(Gv9.Low.shut(own9), ks)','+sk9: Gv9.Side(own9, ks, g)').replace('Gv9.Low','Gv9.Wide')
CPA='[Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}]'
COPYFAR=f"""def copy.far(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +p: Nat, +k: Nat, +y: Rt.Layout, +q: R.Places, +us: Lcd.Words(), +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +has: Fa.Has(y, fs), +lnew: Sp.Funs.in(W.Funs(y), fs), +n: Nat, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +ks: Lcd.Spots(), +fo: Fa.Ok(far, g), +ok: En.Engine(g), +sk9: Gv9.Side(own9, ks, g), +a: Nat, +b: Nat,
  run: {{Sp1.Fn.run(Gv9.low(own9), k, Nt.Fn.rt{{Rt.Rt.copy()}}, {CPA}, Hp.State.of(m, r, g), Rt.Runtime.funs.of(y)) == Cp.Done(n, m, r, g, a, b) : Nt.Res}}) ->
  St.Later(p, k, Sp0.Fn.run(own9, p, Nt.Fn.rt{{Rt.Rt.copy()}}, {CPA}, Lm.St(m, r, Fa.Eng(far, g), us), fs), Nt.Res.ret{{Nt.Wd.num{{0n}}, Lm.St(Cp.Copied(n, m, a, b), r, Fa.Eng(far, g), us)}}):
  +ws = {{{CPA} : Lcd.Words()}}
  St0.later(own9, p, k, Nt.Fn.rt{{Rt.Rt.copy()}}, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs, Nt.Wd.num{{0n}}, Lm.St(Cp.Copied(n, m, a, b), r, Fa.Eng(far, g), us),
    Fa0.call.up(own9, far, y, fs, has, k, Rt.Rt.copy(), {{==}}, ws, m, r, g, us, fo, Nt.Wd.num{{0n}}, Cp.Copied(n, m, a, b), r, g, us, W1.lane.ret(Gv9.low(own9), 9n, k, ws, m, r, g, us, q, placed, y, Rt.Runtime.funs.of(y), fs, (Sw.funs.self(y), lnew), {{==}}, Cp.Done(n, m, r, g, a, b), run), ks, ok, sk9))

"""
def farcall(used):
    used.update({'Sp1':COL+'plain_gc_spec.bend','Hp':'src/Compiler/Runtime/proofs/gc_heap.bend','En':'src/Compiler/Runtime/proofs/gc_ensure.bend','Lm':'src/Compiler/Runtime/proofs/lane_room.bend'})
    ps='+own9: Gv9.Wide, far: Maybe<&2, Nat>, +y: Rt.Layout, +fs: Cl.Funs(), +has: Me0.Has(y, fs), +k: Nat, +u: Nat, +in: Cl.T(Cl.has(Me0.Cs(), u)), +ws: Me0.Words(), +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Me0.Words(), +o: Me0.Ok(far, g), +w: Nt.Wd, +m2: Me0.Words(), +r2: Gc.Regs, +h: Hp.Eng, +vs2: Me0.Words()'
    return f"""# the same for a run that keeps the rule in the piece
def call.up({ps.replace('own9: Gv9.Wide, far','own9: Gv9.Wide, +far')}, +run: {{Sp1.Fn.run(Gv9.low(own9), k, Nt.Fn.rt{{u}}, ws, Lm.St(m, r, g, us), fs) == Nt.Res.ret{{w, Lm.St(m2, r2, h, vs2)}} : Nt.Res}}, +ks: List<&2, Gc.Spot>, +ok: En.Engine(g), +sk9: Gv9.Side(own9, ks, g)) ->
  {{Gc0.Fn.run(own9, k, Nt.Fn.rt{{u}}, ws, Lm.St(m, r, Me0.Eng(far, g), us), fs) == Nt.Res.ret{{w, Lm.St(m2, r2, Me0.Eng(far, h), vs2)}} : Nt.Res}}:
  call(own9, far, y, fs, has, k, u, in, ws, m, r, g, us, o, w, m2, r2, h, vs2, Gv9.lift(own9, k, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{{u}}), List.length(&2, Nt.Wd, ws)), ws, Lm.St(m, r, g, us), fs, w, Lm.St(m2, r2, h, vs2), Gv9.fit(own9, ks, m, r, g, us, ok, sk9), run))
"""
