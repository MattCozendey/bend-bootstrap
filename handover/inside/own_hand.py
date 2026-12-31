# the changes of single lemmas for own.py: (file, lemma): what to replace, and with what
more={('walk_row',n) for n in ('Found','Open','says','says.list','open.of','found.of')}|{('sim_heap','Here.made'),('sim_heap','made.state')}
drop={('walk_row',n) for n in ('new.two','old.start','old.two','aged.two','start.two','found.of')}|{('sim_flat','low'),('sim_array','heap.most'),('sim_row','heap.pages')}
END='Gc.Regs.end(r)'; TOP='Ow.Top(g)'
def sub(*ps):
    def f(t):
        for a,b in ps:
            assert a in t,(a,t[:1500]); t=t.replace(a,b)
        return t
    return f
def text(s): return lambda t: s
def close(t,i):
    # the end of the brackets that open at i
    d=0
    for j in range(i,len(t)):
        if t[j] in '([{': d+=1
        elif t[j] in ')]}':
            d-=1
            if d==0: return j+1
def ctx(n):
    # the context of a recursion on a value is the heap
    return lambda t: t.replace('+own9: Ow.Own, ctx: Unit','own9: Ow.Own').replace('+own9: Ow.Own, +ctx: Unit','+own9: Ow.Own').replace('@+c1: Unit','@+c1: Ow.Own').replace('.Goal(own9, c1','.Goal(c1').replace('.Goal(own9, ctx','.Goal(own9').replace('ih(Unit{}','ih(own9').replace('~Unit','~Ow.Own').replace('vs, Unit{}, good','vs, own9, good')
def eta(n):
    return lambda t: t.replace(f'{n}.Goal, {n}.cons,\n    {n}.base,',f'c => u => i0 => {n}.Goal(own9, c, u, i0), +c => +v0 => +rest => +i0 => hd => r => ih => {n}.cons(own9, c, v0, rest, i0, hd, r, ih),\n    +c => +i0 => +r => {n}.base(own9, c, i0, r),')
ARGS='+t: Nt.Cell, +d: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool, +ds: List<&2, A.Blk>, +xs: Gc.Tree, +ys: Gc.Tree, +rep: A.Rep(ds, xs, ys)'
HEAP='+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old)'
def nots(xs):
    # the cases of says.list where the trees and the words do not fit
    return ''
def free(t,m,vs,lv,past,room,k):
    # a write of the words vs from a on, in the free words of the heap lv
    i=t.index('  +ap = '); j=t.index('\n',t.index('  +own = '))+1; n='n' if m=='m' else 'm2'
    x=f'  +pt = Ow.put(own9, y, layout, q, max, r, g, new, old, {lv}, {m}, {vs}, a, {past}, {room})\n  +low4 = L.fst(Gc.Le(4n, a), Ow.Keeps(own9, {m}, new, old, {n}, new, old), pt)\n  +own = L.snd(Gc.Le(4n, a), Ow.Keeps(own9, {m}, new, old, {n}, new, old), pt)\n'
    t=t[:i]+x+t[j:]
    return re.sub(r'L\.fst\(Gc\.Le\(4n, a\), Gc\.And\(Hp\.Spots\.apart\(new, a, '+k+r'\), Hp\.Spots\.apart\(old, a, '+k+r'\)\), ap\)','low4',t)
def rel(n):
    def f(t):
        t=t.replace('+own9: Ow.Own, c: Me9.RelCtx','c: OwnCtx').replace('+own9: Ow.Own, +c: Me9.RelCtx','+c: OwnCtx').replace('.Goal(own9, c','.Goal(c')
        return re.sub(r'RelCtx\.(env|ls|h)\(c\)',r'RelCtx.\1(OwnCtx.rel(c))',t).replace('own9','OwnCtx.own(c)')
    return f
def relrec(t):
    t=t.replace('env.rel.rec(own9, Me9.RelCtx, ','env.rel.rec(OwnCtx, ').replace('Me9.RelCtx{env, ls, h}','OwnCtx{own9, Me9.RelCtx{env, ls, h}}')
    i=t.index('env.rel.rec(OwnCtx'); j=t.index('OwnCtx{own9')
    return t[:i]+re.sub(r'RelCtx\.(env|ls|h)\(c\)',r'RelCtx.\1(OwnCtx.rel(c))',t[i:j])+t[j:]
OWNCTX="""type OwnCtx is Data:
  OwnCtx{own: Ow.Own, rel: Me9.RelCtx}

def OwnCtx.own(c: OwnCtx) -> Ow.Own:
  match c:
    case OwnCtx{o, _}:
      o

def OwnCtx.rel(c: OwnCtx) -> Me9.RelCtx:
  match c:
    case OwnCtx{_, r}:
      r

"""
over={
 # the lemmas ask only for the layout of a program: not for its names, which are those of its places in the ordinary compiler only
 ('sim_spec','Fix.fine'): text("""def Fix.fine(own9: Ow.Own, x: Me9.Fix) -> Data:
  match x:
    case Me9.Fix{+y, _, _, _, _}:
      Gc.And(Gc.Layout.fine(y), Unit)
"""),
 **{('sim_entry',a+b):ctx(a) for a in('rel.with','loads.each','locs.each') for b in('','.Goal','.nil','.con','.cons')},
 **{('sim_env',a+b):rel(a) for a in('rel.next','rel.more') for b in('.Goal','.cons','.base')}, ('sim_env','rel.next'):relrec, ('sim_env','rel.more'):relrec, ('sim_env','rel.size'):relrec,
 ('rt_list','nil.holds'): sub(('case Ss.Here{_, _, _, _, _}:\n      Inl{({==}, {==})}','case Ss.Here{+m, _, _, +new, +old}:\n      Inl{Ow.leaf.sees(own9, Nt.Wd.nil{}, m, new, old, Nt.Wd.nil{}, ({==}, {==}))}')),
 ('memory','end'): sub(('      +fit = Wr.live.fit(y, q, max, r, g, new, old, lv)\n',''),('Ce.end.of(y, yf, r, new, old, fit)','Ow.top.of(own9, y, yf, q, max, r, g, new, old, lv)')),
 ('sim_heap','leaf.holds'): sub(('  Inl{({==}, plain)}','  Inl{Ow.leaf.sees(own9, v, m, new, old, v, ({==}, plain))}')),
 ('sim_heap','cell'): sub(('Ah.flats.put(ws, m, Gc.Regs.hp(r), max, ',''),(', live)), live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live)), Ow.cell(',', live)), live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live), Ow.cell(')),
 ('sim_heap','cell.of'): sub(('flats: Ah.Flats(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), max)','+low: Gc.Le(4n, Gc.Regs.hp(r)), +flats: Ah.Flats(m, max)'),('(e, (live, (keeps, holds))) = made','(e, (live, (+keeps, holds))) = made'),
   ('ws, live, flats)','ws, live, Ow.flats.next(own9, m, new, old, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Hp.New.add(Ow.small(own9, y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, new), Hp.Old.add(Ow.small(own9, y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, old), max, keeps, flats, Ah.flats.put(ws, m, Gc.Regs.hp(r), max, low, Ow.flats.arr(own9, m, max, flats))))')),
 ('sim_env','env.rel.rec'): lambda t: OWNCTX+t.replace('+own9: Ow.Own, ','').replace('env.rel.rec(own9, ','env.rel.rec(').replace('C -> Me9.RelCtx','C -> OwnCtx').replace('own9','OwnCtx.own(RC(c))').replace('(RC(c))','(OwnCtx.rel(RC(c)))').replace('OwnCtx.own(OwnCtx.rel(RC(c)))','OwnCtx.own(RC(c))'),
 ('sim_flat','live.after'): text("""def live.after(own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +p: Nat, +a: Nat, +oks: List<&2, Bool>, +ans: List<&2, Bool>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Ow.Live(own9, y, q, max, r, Hp.Eng{p, a, oks}, new, old), d: As.Drops(oks, ans)) ->
  Ow.Live(own9, y, q, max, r, Hp.Eng{p, a, ans}, new, old):
  match own9 live:
    case Ow.Own.all{} live0:
      Me9.live.after(y, q, max, r, p, a, oks, ans, new, old, live0, d)
    case Ow.Own.lane{_, _, _, _, _, _, _, _, _, _} live0:
      live0
"""),
 ('sim_flat','goes.of'): sub(('  +live: Ow.Live(','  +fl: Ah.Flats(m, max), +live: Ow.Live('),('only: As.Only(m, n)','+only: As.Only(m, n)'),('more: A.Dir.after(ds, xs)','+more: A.Dir.after(ds, xs)'),
   ('  (Ss.Here{n, r, g, new, old}, (','  +kp = {Ow.flat.keeps(own9, y, fine, q, max, r, Hp.Eng{p, a, oks}, new, old, live, m, n, Me9.keeps(m, n, new, old, Ow.one(own9, y, fine, q, max, r, Hp.Eng{p, a, oks}, new, old, live), only), only, Inr{(ds, (xs, (Ah.dir.in(m, ds, max, most, from), (Ah.dir.in(n, xs, max, most, to), more))))}) : Ow.Keeps(own9, m, new, old, n, new, old)}\n  (Ss.Here{n, r, g, new, old}, ('),
   ('(xs, to)),\n','Ow.flats.next(own9, m, new, old, n, new, old, max, kp, fl, (xs, to))),\n'),
   ('((Me9.keeps(m, n, new, old, low(own9, y, fine, r, new, old, Wr.live.fit(y, q, max, r, Hp.Eng{p, a, oks}, new, old, live)), only), Inr{(ds, (xs, (Ah.dir.in(m, ds, max, most, from), (Ah.dir.in(n, xs, max, most, to), more))))})','(kp')),
 ('sim_flat','goes.at'): sub(('  +live: Ow.Live(','  +fl: Ah.Flats(m, max), +live: Ow.Live('),('new, old, live, n, hs','new, old, fl, live, n, hs')),
 ('sim_flat','goes'): sub(('live: SsQ.Here.live','+live: SsQ.Here.live'),('new, old, ShQ.live.out(','new, old, ShQ.live.flats(own9, y, q, max, st, ps, m, r, Hp.Eng{p, a, oks}, new, old, live), ShQ.live.out(')),
 ('rt_fields','fill'): lambda t: re.sub(r'Wr\.live\.fit\(y, q, max, r, g, new, old, (Sh.*?live0\))\)',r'\1',t),
 ('rt_fields','fill.at'): lambda t: free(t,'m','[v]','live1','L.le.up(l, hp)','most','1n').replace('+fit: Gc.Regs.fit(y, r, new, old)','+live1: Ow.Live(own9, y, q, max, r, g, new, old)').replace('Ah.flats.put([v], m, a, max, low4, flats)','Ow.flats.next(own9, m, new, old, n, new, old, max, own, flats, Ah.flats.put([v], m, a, max, low4, Ow.flats.arr(own9, m, max, flats)))'),
 ('rt_links','link.new'): lambda t: free(t,'mc','ws','live0','low','K.le.trans(2n+a, Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), two, room)','2n').replace('Ah.flats.put(ws, mc, a, max, low4, fl)','Ow.flats.next(own9, mc, nc, oc, m2, n2, o2, max, keeps2, fl, Ah.flats.put(ws, mc, a, max, low4, Ow.flats.arr(own9, mc, max, fl)))').replace('(keeps2, holds2)','(+keeps2, holds2)').replace('  +fit = Wr.live.fit(y, q, max, r, g, new, old, live0)\n',''),
 **{k:sub(('Ss.Here{_, _, _, _, _}:\n      Inl{({==}, plain)}','Ss.Here{+m9, _, _, +new9, +old9}:\n      Ow.leaf.holds(own9, '+v+', m9, new9, old9, plain)')) for k,v in ((('sim_pt','leaf.here'),'w'),(('sim_row','leaf.holds'),'v'))},
 ('rt_split','lab.old'): sub(('    case Ss.Here{_, _, _, _, _} Ss.Here{_, _, _, _, _}:\n      Inl{({==}, {==})}','    case Ss.Here{_, _, _, +new9, +old9} Ss.Here{+m9, _, _, _, _}:\n      Ow.leaf.holds(own9, Nt.Wd.lab{k}, m9, new9, old9, {==})')),
 ('rt_links','link.none'): sub(('Inl{({==}, {==})}','Ow.leaf.holds(own9, Nt.Wd.lab{Pg.Program.name.unit()}, m, new, old, {==})')),
 ('rt_links','keeps.narrow'): lambda t: t[:t.index(':\n')]+':\n  Ow.narrow(own9, m, new, old, n, new2, old2, h)\n',
 ('rt_links','keeps.wide'): lambda t: t[:t.index(':\n')]+':\n  Ow.wide(own9, m, new, old, n, new2, old2, h)\n',
 ('rt_fields','add.keeps'): lambda t: t[:t.index(':\n')].replace('small: Bool','+small: Bool')+':\n  Ow.keeps.more(own9, m, new, old, Hp.New.add(small, p, new), Hp.Old.add(small, p, old), Gce9.keeps.add(small, p, m, new, old))\n',
 ('sim_node','flats'): lambda t: re.sub(r'(ShQ\.live\.flats\(.*live\))(?=\))',r'Ow.flats.arr(own9, m, max, \1)',t),
 ('sim_array','half.arr'): sub(('x, hm, flats, dir, g','x, hm, Ow.flats.arr(own9, m, max, flats), dir, g')),
 ('sim_node','flats.of'): sub(('f: Ah.Flats(m, max)','f: Ah.Flat0s(m, max)'),('  (_, (_, e)) = live\n',''),('most), e, isf)','most), Ow.max.eq(own9, y, q, max, r, g, new, old, live), isf)')),
 ('rt_fields','list.snoc'): lambda t: t.replace('~Unit','~Ow.Own').replace('~(_ => z => @+u1','~(+own9 => z => @+u1').replace('~(+_ => +c => +b','~(+own9 => +c => +b').replace('vs, Unit{}, good','vs, own9, good'),
 ('rt_fields','list.snoc.con'): lambda t: t.replace('@+z: Unit ->','@+own9: Ow.Own ->').replace('ih(Unit{}','ih(own9'),
 ('sim_heap','live.out'): sub(('  ((a, b), _) = live\n  (a, b)\n','  (a, _) = live\n  a\n')),
 ('sim_heap','live.flats'): sub(('  (_, (+ds, f)) = live\n  (ds, f)\n','  (_, a) = live\n  a\n')),
 ('sim_heap','live.in'): sub(('  (a, b) = live\n  (+ds, f) = flats\n  ((a, b), (ds, f))\n','  (live, flats)\n')),
 ('sim_heap','made.live'): sub(('  (a, b) = live\n  (+ds, f) = flats\n  ((a, b), (ds, f))\n','  (live, flats)\n')),
 ('walk_row','says'): lambda t: """def says(+own9: Ow.Own, +ds: List<&2, A.Blk>, +x: Gc.Tree, y: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, r: A.Rep(ds, x, y), h: Ow.Sees(own9, y, m, new, old, w)) -> Me9.Says(ds, x, w):
  match y r h:
    case Gc.Tree.leaf{+v} r0 h0:
      Me9.says.leaf(ds, x, v, w, r0, Ow.sees.leaf(own9, v, m, new, old, w, h0))
    case Gc.Tree.cell{+t, +d, +xs} _ h0:
      Me9.says.cell(ds, x, w, t, d, Ow.ptr.of(own9, t, d, xs, m, new, old, w, h0))
    case Gc.Tree.nil{} _ h0:
      Ow.list.not(own9, Me9.Says(ds, x, w), Gc.Tree.nil{}, m, new, old, w, {==}, h0)
    case Gc.Tree.con{+a, +b} _ h0:
      Ow.list.not(own9, Me9.Says(ds, x, w), Gc.Tree.con{a, b}, m, new, old, w, {==}, h0)
""",
 ('walk_row','says.list'): lambda t: """def says.list(+own9: Ow.Own, +ds: List<&2, A.Blk>, xs: Gc.Tree, ys: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, r: A.Rep(ds, xs, ys), h: Ow.Sees.list(own9, ys, m, new, old, a)) -> Me9.Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)):
  match xs ys r h:
    case Gc.Tree.nil{} Gc.Tree.nil{} _ _: Unit{}
    case Gc.Tree.con{+x, +xs1} Gc.Tree.con{+y, +ys1} Tuple{r1, r2} +h0:
      +p = {Ow.list.con(own9, y, ys1, m, new, old, a, h0) : Gc.And(Ow.Sees(own9, y, m, new, old, Nt.Mem.get(m, a)), Ow.Sees.list(own9, ys1, m, new, old, 1n+a))}
      (says(own9, ds, x, y, m, new, old, Nt.Mem.get(m, a), r1, L.fst(Ow.Sees(own9, y, m, new, old, Nt.Mem.get(m, a)), Ow.Sees.list(own9, ys1, m, new, old, 1n+a), p)),
        says.list(own9, ds, xs1, ys1, m, new, old, 1n+a, r2, L.snd(Ow.Sees(own9, y, m, new, old, Nt.Mem.get(m, a)), Ow.Sees.list(own9, ys1, m, new, old, 1n+a), p)))
    case +xs0 Gc.Tree.leaf{+u2} _ h0: Ow.word.not(own9, Me9.Says.all(ds, xs0, Hp.Mem.words(Gc.Tree.count(Gc.Tree.leaf{u2}), m, a)), Gc.Tree.leaf{u2}, m, new, old, a, {==}, h0)
    case +xs0 Gc.Tree.cell{+u2, +v2, +z2} _ h0: Ow.word.not(own9, Me9.Says.all(ds, xs0, Hp.Mem.words(Gc.Tree.count(Gc.Tree.cell{u2, v2, z2}), m, a)), Gc.Tree.cell{u2, v2, z2}, m, new, old, a, {==}, h0)
"""+t[t.index("    case Gc.Tree.nil{} Gc.Tree.con{+u2, +v2} r0"):],
 ('walk_row','Found'): lambda t: t.replace('+own9: Ow.Own, ','').replace('+r: Gc.Regs','+top: Nat').replace('Gc.Regs.end(r)','top'),
 ('walk_row','Open'): lambda t: t.replace('+own9: Ow.Own, ','').replace('+r: Gc.Regs','+top: Nat').replace('Found(own9, y, m, r,','Found(y, m, top,'),
 ('walk_row','open.of'): lambda t: """def open.row(+own9: Ow.Own, +y: Rt.Layout, +m: List<&2, Nt.Wd>, +top: Nat, """+ARGS+""",
  h: Gc.And({t == Nt.Cell.ctor{k, n} : Nt.Cell}, Gc.And({d == e : Bool}, Ow.Row(own9, m, top, Nt.Cell.ctor{k, n}, ys, a)))) -> Open(y, m, top, t, d, xs, k, n, e, a):
  (e1, (e2, (sz, (+some, (+pl, (+n1, (+o1, l))))))) = h
  +en = Me9.num.inj(n, Gc.Tree.count(ys), (%Gs.size.ctor(k, n, Nt.Mem.get(m, a)) : {_ == Some{Nt.Wd.num{Gc.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}; sz))
  (e1, (e2, (ds, (%Equal.sym(Nat, n, Gc.Tree.count(ys), en) : Found(y, m, top, k, _, ds, xs, a);
    (Gl.len.words(Gc.Tree.count(ys), m, a), (some, (pl, says.list(own9, ds, xs, ys, m, n1, o1, a, rep, l))))))))

def open.of("""+HEAP+""", """+ARGS+""",
  h: Ow.Sees(own9, Gc.Tree.cell{t, d, ys}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou})) -> Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a):
  open.row(own9, y, m, Ow.Top(g), t, d, k, n, e, a, ou, ds, xs, ys, rep, Ow.row(own9, y, fine, q, max, r, g, new, old, live, m, t, d, k, n, e, ys, a, ou, h))
""",
 ('walk_row','inside.of'): lambda t: t.replace('Open(own9, y, m, r,','Open(y, m, Ow.Top(g),').replace('%pg','%Ow.pages(g)').replace('  +pg = Gr.live.pages(y, q, max, r, g, new, old, live)\n',''),
 ('walk_row','row.of'): lambda t: t.replace('Open(own9, y, m, r,','Open(y, m, Ow.Top(g),').replace('%pg','%Ow.pages(g)').replace('  +pg = Gr.live.pages(y, q, max, r, g, new, old, live)\n',''),
 ('walk_row','inside.cell'): lambda t: t.replace('open(own9, y, fine, m, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live), ','open(own9, y, fine, q, max, m, r, g, new, old, live, '),
 ('walk_row','row.cell'): lambda t: t.replace('open(own9, y, fine, m, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live), ','open(own9, y, fine, q, max, m, r, g, new, old, live, '),
 ('walk_row','end.cap'): text("""def end.cap(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Ow.Live(own9, y, q, max, r, g, new, old)) -> Ft.Cap(Gc.Pages.most(), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())):
  Ow.cap(g, Ow.engine(own9, y, q, max, r, g, new, old, live))
"""),
 ('sim_array','live.most'): text("""def live.most(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old)) -> Gc.Le(max, U32.to_nat(Gc.Pages.most())):
  %Ow.max.eq(own9, y, q, max, r, g, new, old, live) : Gc.Le(_, U32.to_nat(Gc.Pages.most()))
  Ow.max.most(g, Ow.engine(own9, y, q, max, r, g, new, old, live))
"""),
 ('sim_row','live.pages'): text("""def live.pages(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Ow.Live(own9, y, q, max, r, g, new, old)) -> Gc.Le(Hp.Eng.pages(g), U32.to_nat(Gc.Pages.most())):
  Ow.pages.most(g, Ow.engine(own9, y, q, max, r, g, new, old, live))
"""),
 ('sim_row','roomy.of'): lambda t: t.replace('  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)\n','').replace('Ce.low.of(y, fine, r, new, old, fit)','Ow.low.of(own9, y, fine, q, max, r, g, new, old, live)').replace('Ce.ended(y, q, max, r, g, new, old, live)','Ow.pages(g)')
   .replace('Me9.hi.of(y, r, room, Ce.end.of(y, fine, r, new, old, fit))','K.le.trans(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), Ow.Top(g), Me9.room.most(y, r, room), L.snd(Gc.Le(4n, Ow.Top(g)), Gc.Le(Hp.Regs.most(y, r), Ow.Top(g)), Ow.top.of(own9, y, fine, q, max, r, g, new, old, live)))'),
}
done=set()
def hand(f,n,t):
    if f=='walk_row' and n in('open','open.cell'):
        t=t.replace('+m: List<&2, Nt.Wd>, +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old)','+q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old)').replace('Open(own9, y, m, r,','Open(y, m, Ow.Top(g),').replace('(own9, y, fine, m, r, new, old, fit, ','(own9, y, fine, q, max, m, r, g, new, old, live, ').replace('k, n, e, a, Nil{}','k, n, e, a, ou, Nil{}').replace('k, n, e, a, ds, xs','k, n, e, a, ou, ds, xs')
    if (f,n) in over: done.add((f,n)); t=over[(f,n)](t)
    # the context of a recursion on a value is Own
    if 'val.list.rec(~' in t:
        t=re.sub(r'~\(\+?_ =>(?=[^\n]*own9)','~(+own9 =>',t).replace('val.list.rec(~Unit','val.list.rec(~Ow.Own').replace('vs, Unit{}, good','vs, own9, good')
    # the bounds: Ce.end.of(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, lv))
    while True:
        m=re.search(r'\w+\.(end|low)\.of\(y, (\w+), (\w+), new, old, \w+\.live\.fit\(y, q, max, \w+, g, new, old, ',t)
        if not m: break
        j=close(t,t.index('(',m.start()))
        t=t[:m.start()]+'Ow.'+('top' if m[1]=='end' else 'low')+f'.of(own9, y, {m[2]}, q, max, {m[3]}, g, new, old, '+t[m.end():j-1]+t[j:]
    while True:
        m=re.search(r'\w+\.live\.pages\(y, q, max',t)
        if not m or f=='sim_row': break
        j=close(t,t.index('(',m.start())); t=t[:m.start()]+'Ow.pages(g)'+t[j:]
    t=t.replace(END,TOP).replace('Gc.Regs.end(r1)',TOP).replace('Ah.Flats(','Ow.Flats(own9, ').replace('Ah.Flat0s','Ah.Flats')
    t=t.replace('Hp.Regs.is_small(y','Ow.small(own9, y')
    t=t.replace('En.cap.of(','Ow.cap.of(')
    r8='[Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next]'
    t=t.replace(r8,'List.append(&2, Nt.Wd, '+r8+', Ow.us(own9))')
    return t
