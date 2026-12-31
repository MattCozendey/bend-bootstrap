# for own_done.py: the files to start from, and the lemmas that need more than the parameter
FILES=['byte','ctor_open','strict','strict_fields','done_byte','done_later','done_slot','done_put','done_read','done_bytes','done_parts','done_grow','done_loop','done_ask','done_cases','done_goal','done_ends','turn_input','turn_begin']
LAST=[('done_later','Here.free'),'done_later','done_slot','done_put','done_grow','done_loop','done_goal','done_ends',('done_spec','Ended'),('done_spec','ends')]
# they look at a place of the lane
MORE=[('done_later','Here.free')]
LIVE={('gc_heap','Live'):'Live',('sim_spec','Here.live'):'Here.live',('sim_spec','Here.tight'):'Here.tight',('sim_heap','live.in'):'live.in',('sim_heap','live.out'):'live.out',('sim_heap','live.flats'):'live.flats',('sim_heap','flats.in'):'flats.in',
 ('gc_heap','store'):'store'}
# the lemmas of a block that take a live heap: last_read.bend
LIFT=['open.run','open.field','goes']
def lift(t):
    for n in LIFT:
        for m in reversed(list(re.finditer(r'(?<![\w.])\w+N\.'+re.escape(n)+r'\(Ls\.deep\(own9\), ',t))):
            t=t[:m.start()]+'Lr.'+{'goes':'byte.goes'}.get(n,n)+'(own9, '+t[m.end():]
    return t
NEW={('arr_hold','Input.is'):'Dp9.Input.is',('gc_ensure','Ensure'):'Ls.Ensure',('arr_hold','load.at'):'Dp9.load.at'}
HL='y, layout, q, max, r, g, new, old, live0'
def cut(t,a,b):
    # without the text from a on, up to b
    i=t.index(a); j=t.index(b,i); return t[:i]+t[j:]
LOW='Dp9.low(own9, y, layout, q, max, r, g, new, old, %s)'
R8=', y, q, max, r, g, new, old, live'
def bare(t):
    # what each lemma of a lane says of the free words, of the bounds and of the end for want of memory
    t=re.sub(r'(?<![\w.])Hp\.Regs\.free\(y, (\w+|Hp\.Regs\.ended\(r, \w+\))\)',r'Ls.Free(own9, \1, y)',t)
    t=re.sub(r'(?<![\w.])\w+\.ended\.free\(y, r, (\w+)\)',r'Ls.ended.free(own9, r, y, \1)',t)
    t=re.sub(r'(?<![\w.])Fr\.(near\.live|end\.cap|cap)\(y',r'Ls.\1(own9, y',t)
    t=re.sub(r'(?<![\w.])Gr\.live\.pages\(y',r'Ls.end.eq(own9, y',t)
    t=t.replace('Ah.Flats(','Ow.Flats(Ls.own(own9), ')
    t=re.sub(r'(?<![\w.])(Ds\.)?Ends\.full\(x, ','Ls.Full(',t)
    if 'Do.' in t or 'Me9.' in t:
        t=re.sub(r'(?<![\w.])Rt\.Exp\.free\(','Le.Exp.free(own9, ',t)
        t=re.sub(r'(?<![\w.])Me9\.(Out|Ask|Open|Done)\.code\(Me9\.Layout',r'Le.\1.code(own9, Me9.Layout',t).replace('Me9.Free.at(','Le.Free.at(own9, ').replace('Me9.ask.turn(','Le.turn(').replace('Da.ask.read(','Lk.ask.read(')
    while True:
        m=re.search(r'(?<![\w.])\w+\.need\.\w+\(',t)
        if not m: break
        t=t[:m.start()]+'Unit{}'+t[close(t,m.end()-1):]
    t=t.replace('Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(1n+P.To(By.len(bs), a), end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(q) == True{} : Bool}))','Lg.Reached(ok, 1n+P.To(By.len(bs), a), end)')
    while True:
        m=re.search(r'(?<![\w.])(\w+\.)?Need\(',t)
        if not m: break
        t=t[:m.start()]+'Unit'+t[close(t,m.end()-1):]
    return t
def call(t,a):
    # the call that starts with a
    i=t.index(a); return t[i:close(t,t.index('(',i))]
def line(t,a,x=''):
    # the line that starts with a, by x
    i=t.index(a); j=t.index('\n',i)+1; return t[:i]+x+t[j:]
FREE='(%free : Gc.Le(4n, _); Ls.low(own9'+R8+'))'
OVER={
 ('strict_fields','end.low'): lambda t: cut(t,'  +fit = ','  +end = ').replace('hp.low(own9, y, layout, r, new, old, fit)',LOW%'live').replace('Ce.end.of(y, layout, r, new, old, fit)','Ow.top.of(Dp9.own(own9), y, layout, q, max, r, g, new, old, live)'),
 ('strict_fields','at.end'): text("""def at.end(+own9: Dp9.Deep(), +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +e: Nat, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old), +spare: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r))) -> Gc.Le(Nu.n24(), Ow.Top(g)):
  end.low(own9, y, layout, q, max, r, g, new, old, live0, spare)
"""),
 ('strict_fields','fill.at'): lambda t: cut(cut(cut(t,'  +fit = ','  +low = '),'  +ap = ','  +own = '),'  +own = ','  +hp1 = ').replace('  +hp1 = ','  +own = Dp9.put(own9, y, layout, q, max, r, g, new, old, live0, m, v, b, Me9.place.four(l), low)\n  +hp1 = ').replace('hp.low(own9, y, layout, r, new, old, fit)',LOW%'live0').replace('live0, spare, live)','live0, spare)')
    .replace('Ah.flats.put([v], m, b, max, Me9.place.four(l), flats)','Ow.flats.next(Dp9.own(own9), m, new, old, n, new, old, max, own, flats, Ah.flats.put([v], m, b, max, Me9.place.four(l), Ow.flats.arr(Dp9.own(own9), m, max, flats)))'),
 ('strict_fields','gone.pair'): lambda t: cut(t,'      +fit = ','      +own = ').replace('hp.low(own9, y, layout, r, new, old, fit)',LOW%'live0').replace('Ce.end.of(y, layout, r, new, old, fit)','Ow.top.of(Dp9.own(own9), y, layout, q, max, r, g, new, old, live0)'),
 ('strict','top.low'): lambda t: re.sub(r'SfN\.hp\.low\(own9, y, layout, r, new, old, Wr\.live\.fit\(y, q, max, r, g, new, old, (.*)\)\)\n',lambda m: LOW%m[1]+'\n',t),
 ('ctor_open','end.low'): lambda t: t.replace('      %Ow.pages(g) : Gc.Le(Nu.n24(), _)\n',''),
 ('sim_heap','flats.top'): lambda t: t.replace('  match x live:\n    case Ss.Fix{_, _, max, _, _} Tuple{Tuple{_, Tuple{_, e}}, flats}:','  match x live:\n    case Ss.Fix{y, q, max, _, _} Tuple{hl, flats}:').replace('Equal.sym(Nat, Hp.Eng.max(g), max, e)','Equal.sym(Nat, Hp.Eng.max(g), max, Ow.max.eq(Dp9.own(own9), y, q, max, r, g, new, old, hl))'),
 ('sim_heap','flats.in'): lambda t: t[:t.index('  match x live')]+'''  match x live:
    case Ss.Fix{y, q, max, _, _} Tuple{+hl, _}:
      (hl, (%Ow.max.eq(Dp9.own(own9), y, q, max, r, g, new, old, hl) : Ow.Flats(Dp9.own(own9), n, _); f))
''',
 ('done_put','put.done'): lambda t: line(line(line(line(line(t,'      +fit = '),'      +low = ','      +low = {'+FREE+' : Gc.Le(4n, a)}\n'),'      +ap = '),'      +c4 = ','      +c4 = {K.le.trans(4n, a, c, low, Db.place.low(n, a)) : Gc.Le(4n, c)}\n'),'      +ab = ','      +kp = Ls.put(own9'+R8+', m, v, c, from, lt)\n')
    .replace('Ah.flats.put([v], m, c, max, c4, flats)','Ow.flats.next(Ls.own(own9), m, new, old, n2, new, old, max, kp, flats, Ah.flats.put([v], m, c, max, c4, Ow.flats.arr(Ls.own(own9), m, max, flats)))').replace(call(t,'Ah.put(m, new, old, [v], c,'),'kp'),
 ('done_slot','zero.keeps'): text(''),
 ('done_slot','nil.goes'): lambda t: line(line(line(t,'  +fit = '),'  +low = ','  +low = {'+FREE+' : Gc.Le(4n, a)}\n'),'  +ee = ','  +ee = Ls.end.low(own9, y, fine, q, max, r, g, new, old, live)\n')
    .replace(call(t,'zero.keeps(own9,'),'kp').replace('  +k = {','  +kp = Ls.zero(own9'+R8+', m, sw, Me9.two.same(m, sw))\n  +k = {').replace('Ah.flats.move(m, m2, max, Me9.two.same(m, sw), flats)','Ow.flats.next(Ls.own(own9), m, new, old, m2, new, old, max, kp, flats, Ah.flats.move(m, m2, max, Me9.two.same(m, sw), Ow.flats.arr(Ls.own(own9), m, max, flats)))'),
 ('done_grow','ensure.code'): text(''), ('done_grow','ensure.any'): text(''), ('done_grow','Grows'): text(''), ('done_grow','ensure.grows'): text(''), ('done_grow','need.room'): text(''),
 ('done_grow','grown.any'): lambda t: t.replace('Gc.Alt(Gc.And({ok == True{} : Bool}, Gc.Le(1n+c, end)), Gc.And({ok == False{} : Bool}, {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}))','Lg.Reached(ok, 1n+c, end)').replace('Inr{Tuple{e, _}}','Inr{e}').replace('Inr{Tuple{_, none}}','Inr{_}')
    .replace('Inr{Inl{((','Inr{Inl{(').replace(', none)}}','}}'),
 ('done_grow','grow.split'): lambda t: t.replace('s: Grows(','s: Lg.Grows(').replace(call(t,'ensure.any('),'runs(p)'),
 ('done_grow','grow.goes'): lambda t: t.replace('ensure.grows(','Lg.grows(').replace(', '+call(t,'need.room('),''),
 ('done_grow','put.goes'): lambda t: t.replace(call(t,'free.two(') if 'PN.free.two(' not in t else call(t,'PN.free.two('),'Ls.two(own9'+R8+')'),
 ('done_ends','frame'): lambda t: t.replace(call(t,'past.free('),'Le.past(own9, y, layout, q, max, r, g, new, old, Ls.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), room)').replace('Tuple{+live, +room}','Tuple{+live, +room}'),
 ('done_ends','keep.state'): lambda t: t.replace('Hp.set.next(m, r, g, w)','Le.keep.state(own9, m, r, g, w)'),
 ('done_ends','keep.live'): lambda t: t.replace('Hp.next(y, q, max, r, g, new, old, ','Le.keep.live(own9, y, q, max, r, g, new, old, '),
 ('done_ends','free.exp'): lambda t: t.replace('Hp.free(y, layout, q, max, m, r, g, new, old, ','Le.exp(own9, y, layout, q, max, m, r, g, new, old, '),
 ('turn_input','byte.made'): lambda t: t.replace('(Inl{({==}, {==})}, (hw','(Ow.leaf.holds(Dp9.own(own9), Nt.Wd.word{8n, x}, m, new, old, {==}), (hw').replace('(hw, Unit{})), ({==}','(hw, Unit{})), Unit{}, ({==}'),
 ('turn_begin','start.ready'): lambda t: line(line(t,'  +ls = '),'  +stay = ','  +stay = Fm.apart(own9, y, fine, q, max, r, g, new, old, live, m)\n').replace(call(t,'FrN.stays(own9,'),'Fm.stays(Dp9.own(own9), z, new, old, m, m2, stay, Me9.bottom.flat(m), free, Gc.Regs.next(r), hz)')
    .replace('bottom.holds(own9, m, new, old)','Fm.bottom(own9, m, new, old)').replace('(Inl{({==}, {==})}, ({==}','(Ow.leaf.holds(Dp9.own(own9), Nt.Wd.ctor{Pg.Program.name.nil()}, m2, new, old, {==}), ({==}'),
}
drop|={('turn_free','stays'),('turn_begin','past.of'),('turn_begin','bottom.holds')}
drop|={('done_spec','ends')}|{('done_ends',n) for n in ('past.free','call.goal','Ds.ends')}
drop|={('strict_fields','hp.low'),('strict_fields','cells.low'),('done_put','free.two'),('done_slot','zero.keeps')}|{('done_grow',n) for n in ('ensure.code','ensure.any','Grows','ensure.grows','ensure.named','need.room')}
