# for own_done.py: the files to start from, and the lemmas that need more than the parameter
FILES=['byte','ctor_open','strict','strict_fields','done_byte']
NEW={('arr_hold','load.at'):'Dp.load.at'}
HL='y, layout, q, max, r, g, new, old, live0'
def cut(t,a,b):
    # without the text from a on, up to b
    i=t.index(a); j=t.index(b,i); return t[:i]+t[j:]
LOW='Dp.low(own9, y, layout, q, max, r, g, new, old, %s)'
OVER={
 ('strict_fields','end.low'): lambda t: cut(t,'  +fit = ','  +end = ').replace('hp.low(own9, y, layout, r, new, old, fit)',LOW%'live').replace('Ce.end.of(y, layout, r, new, old, fit)','Ow.top.of(Dp.own(own9), y, layout, q, max, r, g, new, old, live)'),
 ('strict_fields','at.end'): text("""def at.end(+own9: Dp.Deep(), +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +e: Nat, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(Dp.own(own9), y, q, max, r, g, new, old), +spare: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r))) -> Gc.Le(Nu.n24(), Ow.Top(g)):
  end.low(own9, y, layout, q, max, r, g, new, old, live0, spare)
"""),
 ('strict_fields','fill.at'): lambda t: cut(cut(cut(t,'  +fit = ','  +low = '),'  +ap = ','  +own = '),'  +own = ','  +hp1 = ').replace('  +hp1 = ','  +own = Dp.put(own9, y, layout, q, max, r, g, new, old, live0, m, v, b, Me9.place.four(l), low)\n  +hp1 = ').replace('hp.low(own9, y, layout, r, new, old, fit)',LOW%'live0').replace('live0, spare, live)','live0, spare)')
    .replace('Ah.flats.put([v], m, b, max, Me9.place.four(l), flats)','Ow.flats.next(Dp.own(own9), m, new, old, n, new, old, max, own, flats, Ah.flats.put([v], m, b, max, Me9.place.four(l), Ow.flats.arr(Dp.own(own9), m, max, flats)))'),
 ('strict_fields','gone.pair'): lambda t: cut(t,'      +fit = ','      +own = ').replace('hp.low(own9, y, layout, r, new, old, fit)',LOW%'live0').replace('Ce.end.of(y, layout, r, new, old, fit)','Ow.top.of(Dp.own(own9), y, layout, q, max, r, g, new, old, live0)'),
 ('strict','top.low'): lambda t: re.sub(r'SfN\.hp\.low\(own9, y, layout, r, new, old, Wr\.live\.fit\(y, q, max, r, g, new, old, (.*)\)\)\n',lambda m: LOW%m[1]+'\n',t),
 ('ctor_open','end.low'): lambda t: t.replace('      %Ow.pages(g) : Gc.Le(Nu.n24(), _)\n',''),
 ('sim_heap','flats.top'): lambda t: t.replace('  match x live:\n    case Ss.Fix{_, _, max, _, _} Tuple{Tuple{_, Tuple{_, e}}, flats}:','  match x live:\n    case Ss.Fix{y, q, max, _, _} Tuple{hl, flats}:').replace('Equal.sym(Nat, Hp.Eng.max(g), max, e)','Equal.sym(Nat, Hp.Eng.max(g), max, Ow.max.eq(Dp.own(own9), y, q, max, r, g, new, old, hl))'),
 ('sim_heap','flats.in'): lambda t: t[:t.index('  match x live')]+'''  match x live:
    case Ss.Fix{y, q, max, _, _} Tuple{+hl, _}:
      (hl, (%Ow.max.eq(Dp.own(own9), y, q, max, r, g, new, old, hl) : Ow.Flats(Dp.own(own9), n, _); f))
''',
}
drop|={('strict_fields','hp.low'),('strict_fields','cells.low')}
