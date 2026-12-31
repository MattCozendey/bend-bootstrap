# the changes of single lemmas for alive.py: (file, lemma): what to replace, and with what
more={('walk_row','Found'),('walk_row','Open')}
drop={('walk_row','old.two'),('walk_row','aged.two'),('sim_flat','old.two'),('sim_array','heap.most'),('sim_row','heap.pages')}
END='Gc.Regs.end(r)'; TOP='Al.Top(g)'
def sub(*ps):
    def f(t):
        for a,b in ps:
            assert a in t,(a,t[:80]); t=t.replace(a,b)
        return t
    return f
def text(s): return lambda t: s
FIT=('Al.end.of','')
over={
 ('sim_flat','low'): text('''def low(+y: Rt.Layout, +top: Nat, +fine: Al.Fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, fit: Al.Fit(y, top, r, new, old)) -> Me9.Low(new, old):
  Al.below(y, top, r, new, old, fit, 1n, 1n, start.two(y, fine))
'''),
 ('sim_flat','goes.of'): sub(('low(y, fine, r','low(y, Al.Top(Hp.Eng{p, a, oks}), fine, r')),
 ('walk_row','new.two'): text('''def new.two(+y: Rt.Layout, +top: Nat, +fine: Al.Fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Al.Fit(y, top, r, new, old), +a: Nat, +k: Nat, +has: Gc.Spots.has(new, a, k)) -> Gc.Le(2n, a):
  start.two(y, fine, a, L.fst(Gc.Le(Rt.Layout.start(y), a), Gc.Le(Nat.add(k, a), top), Al.new.in(y, top, fine, r, new, old, fit, a, k, has)))
'''),
 ('walk_row','old.start'): text('''def old.start(+y: Rt.Layout, +top: Nat, +fine: Al.Fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Al.Fit(y, top, r, new, old), +a: Nat, +k: Nat, +some: Gc.Le(1n, k), +has: Gc.Spots.has(old, a, k)) -> Gc.Le(2n, a):
  start.two(y, fine, a, L.fst(Gc.Le(Rt.Layout.start(y), a), Gc.Le(Nat.add(k, a), top), Al.old.in(y, top, fine, r, new, old, fit, a, k, some, has)))
'''),
 ('walk_row','end.cap'): text('''def end.cap(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Al.Alive(y, q, max, r, g, new, old)) -> Ft.Cap(Gc.Pages.most(), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())):
  (_, ((le, h), _)) = live
  Ft.cap.of(Gc.Pages.most(), Hp.Eng.pages(g), L.tr(Hp.Eng.pages(g), Hp.Eng.max(g), U32.to_nat(Gc.Pages.most()), le, Ft.upto.le(Hp.Eng.max(g), Gc.Pages.most(), h)))
'''),
 ('sim_flat','live.after'): sub(('(h, ((g, b), e)) = live','(h, (c, ((g, b), e))) = live'),('  (h, ((Me9.grants(y, q, a, oks, ans, d, g), b), e))','  (h, (c, ((Me9.grants(y, q, a, oks, ans, d, g), b), e)))')),
 ('sim_array','live.most'): text('''def live.most(-y: Rt.Layout, -q: Gc.Lim, +max: Nat, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Al.Alive(y, q, max, r, g, new, old)) -> Gc.Le(max, U32.to_nat(Gc.Pages.most())):
  (_, ((_, m), (_, e))) = live
  %e : Gc.Le(_, U32.to_nat(Gc.Pages.most()))
  Ft.upto.le(Hp.Eng.max(g), Gc.Pages.most(), m)
'''),
 ('sim_row','live.pages'): text('''def live.pages(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Al.Alive(y, q, max, r, g, new, old)) -> Gc.Le(Hp.Eng.pages(g), U32.to_nat(Gc.Pages.most())):
  (_, ((a, b), _)) = live
  L.tr(Hp.Eng.pages(g), Hp.Eng.max(g), U32.to_nat(Gc.Pages.most()), a, Ft.upto.le(Hp.Eng.max(g), Gc.Pages.most(), b))
'''),
 ('sim_row','roomy.of'): sub(('Me9.hi.of(y, r, room, Al.top.of(y, fine, r, new, old, fit))','K.le.trans(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), Al.Top(g), Me9.room.most(y, r, room), L.snd(Gc.Le(4n, Al.Top(g)), Gc.Le(Hp.Regs.most(y, r), Al.Top(g)), Al.top.of(y, fine, r, new, old, fit)))')),
 ('sim_node','flats.of'): sub(('(_, (_, e)) = live','(_, (_, (_, e))) = live')),
 ('rt_links','link.new'): sub(('Inl{K.le.trans(2n+a, Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), two, room)}','K.le.trans(2n+a, Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), two, room)')),
 ('rt_fields','spare.of'): text('''def spare.of(+y: Rt.Layout, layout: Al.Fine(y)) -> Gc.Le(Nu.n32(), Rt.Layout.spare(y)):
  Al.spare.low(y, layout)
'''),
}
walk={'Found','Open','found.of','open.of','open.cell','open','inside.of','row.of','inside.cell','row.cell'}
hands={k for k in over}|{('walk_row',n) for n in walk}; done=set()
def hand(f,n,t):
    if (f,n) in over: done.add((f,n)); t=over[(f,n)](t)
    if f=='walk_row' and n in walk:
        done.add((f,n))
        if n in('Found','Open'): t=t.replace('+r: Gc.Regs','+top: Nat').replace(END,'top').replace('Found(y, m, r,','Found(y, m, top,')
        elif n in('inside.of','row.of'): t=t.replace('Open(y, m, r,','Open(y, m, Al.Top(g),')
        elif n in('inside.cell','row.cell'): t=t.replace('open(y, fine, m, r,','open(y, fine, m, r, Al.Top(g),')
        else:
            t=t.replace('+r: Gc.Regs, +new','+r: Gc.Regs, +top: Nat, +new').replace('Al.Fit(y, r,','Al.Fit(y, top, r,').replace('Found(y, m, r,','Found(y, m, top,').replace('Open(y, m, r,','Open(y, m, top,')
            t=t.replace('(y, fine, m, r, new','(y, fine, m, r, top, new').replace('Al.new.end(y, fine','Al.new.end(y, top, fine').replace('Al.old.end(y, r','Al.old.end(y, top, fine, r').replace('new.two(y, fine','new.two(y, top, fine').replace('old.start(y, fine','old.start(y, top, fine')
    t=t.replace('Al.top.of(y, yf','Al.top.of(y, Al.Top(g), yf')
    t=t.replace(END,TOP).replace('Al.top.of(y, layout, r1','Al.top.of(y, Al.Top(g), layout, r1').replace('Al.top.of(y, layout, r,','Al.top.of(y, Al.Top(g), layout, r,').replace('Al.top.of(y, fine, r,','Al.top.of(y, Al.Top(g), fine, r,').replace('Al.low.of(y, fine','Al.low.of(y, Al.Top(g), fine').replace('Gc.Regs.end(r1)',TOP)
    t=t.replace('Al.Fit(y, r, new','Al.Fit(y, Al.Top(g), r, new') if f!='walk_row' else t
    t=t.replace('Al.apart.hp(y, layout','Al.apart.hp(y, Al.Top(g), layout').replace('Inl{most})\n','most)\n')
    return t
