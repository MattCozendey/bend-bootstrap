# what seen.py cannot make by itself
# after its jump an end with no memory stores the word 0, which is no word of the lane: that part stays a plain run
L9='src/Targets/Spirv/Build/proofs/lane/'; R9='src/Compiler/Runtime/proofs/'; W9='src/Compiler/Select/proofs/own/'
def drop(x): return x[0] in(L9+'memory.bend',L9+'sim_memory.bend') or x[0]=='src/Compiler/Native/proofs/leg.bend' and x[1].split('.')[0] in('Last','last')
# a premise of these says too that the new words are words of the lane
force={(R9+'arr_cell.bend','Roomy'),(R9+'arr_fast.bend','Room.of'),(R9+'arr_join.bend','Space'),(W9+'rt_fields.bend','Gone'),(W9+'rt_fields.bend','Linked.gone')}
def end9(t,i):
    # the place behind the bracket that closes the one at i
    d=0
    while 1:
        d+=(t[i] in '([{')-(t[i] in ')]}'); i+=1
        if d==0: return i
def param(t,x):
    # one more parameter, at the end
    i=t.index('('); j=end9(t,i)-1
    return t[:j]+', '+x+t[j:]
def arg(t,f,x,k=0):
    # one more argument of each call of f behind the place k
    i=k
    while (i:=t.find(f+'(',i))>=0:
        j=end9(t,i+len(f))-1
        if i>5: t=t[:j]+', '+x+t[j:]
        i+=1
    return t
def around(t,f,a):
    i=t.index(f+'('); j=end9(t,i+len(f)); return t[:i]+a+t[i:j]+')'+t[j:]
def is9(f,a,n): return '{Gv9.'+f+'(own9, '+a+(', '+n if n else '')+') == True{} : Bool}'
W='List<&2, Nt.Wd>'
def hand(f,n,t):
    k=(f,n)
    if f=='plain_arr_cell':
        if n=='Roomy': return re.sub(r'Sp\.Le\(Nat\.add\(Sl\.Row\.most\(\), h\), Me0\.Words\(pages\)\)',lambda m:'Sp.And('+m[0]+', '+is9('Puts.ok','h','Sl.Row.most()')+')',t)
        if n=='cell.goes': return around(param(t,'+ok: '+is9('Put.ok','Nat.add(i, h)','')),'Me0.store.to','Gv9.store.of(own9, s, y, v, Some{Me0.St(Nt.Wds.set(m, y, v), h, gs, pages, max, oks)}, ok, ')
        if n=='cell.run':
            t=param(t,'+ok: '+is9('Puts.ok','h','r')); k=t.index('  match k w in:')
            return arg(arg(t,'cell.run','ok',k),'cell.goes','Gv9.puts.at(own9, h, r, i, ir, ok)',k)
        if n=='cell.made':
            t=param(t,'+ok: '+is9('Puts.ok','h','r'))
            return around(t,'Me0.made.if','Gv9.cell.of(own9, Me0.St(m, h, gs, pages, max, oks), Nt.Cell.ctor{u, r}, w, Nt.Made{Nt.Wd.ptr{Nt.Cell.ctor{u, r}, True{}, h, True{}}, Me0.St(Nt.Mem.put(w, m, h), Nat.add(r, h), gs, pages, max, oks)}, (%back : {Gv9.Puts.ok(own9, h, _) == True{} : Bool}; ok), ')
        if n=='read.row':
            t=t.replace('Tuple{+lo, +ro}','Tuple{+lo, Tuple{+ro, +ok}}'); l='Gv9.puts.less(own9, h, r, Sl.Row.most(), most, ok)'
            return arg(arg(t,'cell.run',l),'cell.made',l)
    if f=='plain_arr_fast':
        if n=='Room.of': return re.sub(r'Sp\.Le\(Nat\.add\(Sl\.Row\.most\(\), h\), Ace\.Words\(pages\)\)',lambda m:'Sp.And('+m[0]+', '+is9('Puts.ok','h','Sl.Row.most()')+')',t)
        if n=='room.of': return t.replace('Tuple{+lo, +ro}','Tuple{+lo, Tuple{+ro, +ok}}').replace('(lo, ro)','(lo, (ro, ok))')
        if n=='copy.does':
            t=param(t,'+ok: '+is9('Puts.ok','h','r')); k=t.index('  match w in:')
            return around(arg(t,'copy.does','ok',k),'Ace.store.to','Gv9.store.of(own9, s0, y, v, Some{Ace.St(m2, h, gs, pages, max, oks)}, Gv9.puts.at(own9, h, r, j, L.le.skip(1n, n, j, r, le), ok), ')
        if n=='copy.read1':
            l='Gv9.puts.less(own9, h, r, Sl.Row.most(), most, ok)'
            return arg(arg(param(t,'+ok: '+is9('Puts.ok','h','Sl.Row.most()')),'copy.does',l),'Ace0.cell.made',l)
        if n=='copy.read2': return arg(t.replace('(+lo, +ro)','(+lo, (+ro, +ok))'),'copy.read1','ok')
    if f=='plain_arr_join':
        if n=='Space': return re.sub(r'\{Nat\.is_lt\(.*?: Bool\}',lambda m:'Sp.And('+m[0]+', '+is9('Puts.ok','h','n')+')',t,flags=re.S)
        if n=='cell.made': return around(t.replace('Tuple{+e, ok}','Tuple{+e, Tuple{ok, +ko}}'),'Me0.cell.go','cell.ex(own9, Nt.State{m, Con{Nt.Wd.adr{a}, rest}, pages, max, oks}, t, ws, ko, ')
    if f=='own_sim_row':
        if n=='roomy.regs': return param(t,'ok: '+is9('Puts.ok','Gc.Regs.hp(r)','Sl.Row.most()')).replace('(lo, hi)','(lo, (hi, ok))')
        if n=='roomy.of': return arg(t,'roomy.regs','Gv9.room(own9, y, q, max, r, g, new, old, live, Sl.Row.most(), Me9.room.most(y, r, room))')
    if f=='own_sim_node':
        if n=='space.regs': return param(t,'ok: '+is9('Puts.ok','Gc.Regs.hp(r)','Nv.Wds.length(ws)')).replace('({==}, h)','({==}, (h, ok))')
        if n=='space.each': return arg(t,'space.regs','Gv9.room(own9, y, q, max, r, g, new, old, live, Nv.Wds.length(ws), room)')
        if n=='cell.mem': return t.replace('w, u, e)','w, u, Gv9.cell.plain(own9, Ow.state(own9, m, Gc.Regs{hp, lim, from, to, top, full, end, next}, Hp.Eng{pages, max, oks}), t, ws, w, u, e))')
    if k==('sim_spec','memory.of'):
        t=param(t.replace('Gv9.Ins.run(own9, n, c, ls, s, gs)','Nt.Ins.run(n, c, ls, s, gs)'),'+ek: {Gv9.Leg.run(own9, n, c, ls, s, gs) == Leg.run(n, c, ls, s, gs) : Nt.Res}')
        return t[:t.index('  match ex:')]+"""  Me0.memory.of(gs, x, t, r, n, c, ls, s, Equal.trans(Nt.Res, r, Gv9.Leg.run(own9, n, c, ls, s, gs), Leg.run(n, c, ls, s, gs), e, ek), ex, why)
"""
    if k==('sim_prim','prim.large'): return arg(t,'Ss9Q0.memory.of','memory.same(own9, gs, q, Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.none{}), SpQ.Pt.state(own9, pt))')
    if f=='own_rt_split' and n=='field.word':
        return t.replace('Nat.add(i, j), v, e))))','Nat.add(i, j), v, Gv9.plain(own9, mc, Hp.Eng.pages(g), Nt.Wd.ptr{t, d, j, uj}, i, v, e)))))')
    if k==('plain_arr_row','at.moves'):
        i=t.index('  match s t h:')
        return t[:i]+"""  match s t h:
    case Nt.State{+m, _, +pages, _, _} Nt.State{+n, _, +pages2, _, _} Tuple{o, Tuple{_, Tuple{e, _}}}:
      %Equal.sym(Nat, pages2, pages, e) : {Gv9.Mem.load(own9, n, _, Nt.Wd.adr{a}, 0n) == Gv9.Mem.load(own9, m, pages, Nt.Wd.adr{a}, 0n) : Maybe<&2, Nt.Wd>}
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, z => Bool.pick(Maybe<&2, Nt.Wd>, Gv9.Ok(own9, a), z, None{}), Nt.Mem.load.if(Nt.Mem.has(a, pages), n, a), Nt.Mem.load.if(Nt.Mem.has(a, pages), m, a), Me0.only.at(m, n, pages, a, lo, o))
"""
    if f=='own_rt_fields':
        # the list that Rt.fields reads lies in free words, up to the end of the room and not only of the memory
        t=t.replace('Gc.Le(e2, Me9.End(h))','Gc.Le(e2, Most(x, h))').replace('+up: Gc.Le(hi, Me9.End(h))','+up: Gc.Le(hi, Most(x, h))')
        if n in('pair.first','pair.second'):
            i='0n' if n=='pair.first' else '1n'; b='j' if i=='0n' else '1n+j'
            t=t.replace('+own9: Ow.Own, h: Ss.Here,','+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, live0: SsQ.Here.live(own9, x, h),').replace('+up: Gc.Le(2n+j, Me9.End(h))','+low: Gc.Le(Me9.Here.hp(h), j), +up: Gc.Le(2n+j, Most(x, h))')
            w='wa' if i=='0n' else 'wb'; sel='first' if i=='0n' else 'second'
            j=t.index('  match h:')
            lt='K.le.trans(1n+j, 2n+j, Hp.Regs.most(y, r), K.le.succ(1n+j, 1n+j, K.le.refl(1n+j)), up)' if i=='0n' else 'up'
            past='low' if i=='0n' else 'K.le.succ(Gc.Regs.hp(r), j, low)'
            return t[:j]+f"""  match x fine h live0:
    case Ss.Fix{{+y, +q, +max, +st, +ps}} Tuple{{+layout, _}} Ss.Here{{+m0, +r, +g, +new, +old}} +lv0:
      +lv = {{ShQ.live.out(own9, y, q, max, st, ps, m0, r, g, new, old, lv0) : Ow.Live(own9, y, q, max, r, g, new, old)}}
      free.load(own9, y, layout, q, max, r, g, new, old, lv, m, {b}, {w}, {past}, {lt}, Equal.cong(List<&2, Nt.Wd>, Nt.Wd, l => Me9.Wds.{sel}(l), Hp.Mem.words(2n, m, j), [wa, wb], w))
"""
        if n=='made.fill':
            t=t.replace('K.le.trans(2n+j, hi, Me9.End(h), ','K.le.trans(2n+j, hi, Most(x, h), ')
            t=re.sub(r'pair\.(first|second)\(own9, h, ',r'pair.\1(own9, x, fine, h, live0, ',t)
            t=t.replace('], w, top)','], w, past, top)').replace('], w2, top)','], w2, past, top)')
            t=t.replace('  +top = ','  +past = K.le.trans(Me9.Here.hp(h), lo, j, K.le.trans(Me9.Here.hp(h), Nat.add(Nu.n16(), Me9.Here.hp(h)), lo, L.le.up(Nu.n16(), Me9.Here.hp(h)), low), L.fst(Gc.Le(lo, j), Gc.Le(2n+j, hi), range))\n  +top = ',1)
        if n=='fill.at': t=t.replace('Rk.not.flat(a, low4))','Rk.not.flat(a, low4), Gv9.word(own9, y, layout, q, max, r, g, new, old, live1, a, L.le.up(l, hp), most))')
        if n=='gone.linked':
            t=t.replace('(%Ow.pages(g) : Gc.Le(hc, _); K.le.trans(hc, Hp.Regs.most(y, r), Ow.Top(g), most, end))','most')
        return t
    if f=='own_walk_row':
        if n=='cells.in':
            t=t.replace('+le: Gc.Le(Nat.add(n, a), end)','+le: Gc.Le(Nat.add(n, a), end), ks: Seen.all(own9, n, a)')
            t=t.replace('  match n:','  match n ks:').replace('case 0n:','case 0n _:').replace('case 1n+(+p):','case 1n+(+p) Tuple{+k0, kr}:')
            t=t.replace('{Nt.Mem.load.if(_, m, a) == Some{Nt.Mem.get(m, a)} : Maybe<&2, Nt.Wd>}; {==})','{Bool.pick(Maybe<&2, Nt.Wd>, Gv9.Ok(own9, a), Nt.Mem.load.if(_, m, a), None{}) == Some{Nt.Mem.get(m, a)} : Maybe<&2, Nt.Wd>}; %Equal.sym(Bool, Gv9.Ok(own9, a), True{}, k0) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Some{Nt.Mem.get(m, a)}, None{}) == Some{Nt.Mem.get(m, a)} : Maybe<&2, Nt.Wd>}; {==})')
            return t.replace(' : Gc.Le(_, end); le)))',' : Gc.Le(_, end); le), kr))')
        t=t.replace('cells.in(own9, n, m, r, g, end, {==}, cap, a, le1)','cells.in(own9, n, m, r, g, end, {==}, cap, a, le1, ks)')
        if n in('inside.cell','row.cell') or 'inside.of(' in t and not t.startswith('def inside.of') or 'row.of(' in t and not t.startswith('def row.of'):
            m=re.search(r'(Me0\.open\(own9, .*?, (\w+|True\{\}), a, ou, h0\))\)\n',t)
            op=m[1]; e=m[2]
            t=t.replace(op+')\n',op+', seen.cell(own9, y, q, max, m, r, g, new, old, live, t, d, xs, k, n, '+e+', a, ou, '+op+', h0))\n')
            t=re.sub(r'(case Gc\.Tree\.cell\{\+t, \+d, \+xs\}[^\n]*) h0:',r'\1 +h0:',t,count=1)
        if n in('inside.of','row.of'): t=re.sub(r'\) -> (Ash0\.Inside|\{Gc\.Tree\.cell)',r', ks: Seen.all(own9, n, a)) -> \1',t,count=1)
        return t
    return t
def extra(f):
    # defs before the others of the file f
    if f=='sim_prim': return """# the jump of an end with no memory loads nothing
def memory.same(+own9: Ow.Own, +gs: Cl.Funs(), +q: Nat, +ls: List<&2, Nt.Wd>, s: Nt.State) -> {Gv9.Leg.run(own9, 1n+q, Sl.Ins.memory(), ls, s, gs) == Leg.run(1n+q, Sl.Ins.memory(), ls, s, gs) : Nt.Res}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}
"""
    if f=='plain_arr_join': return """def cell.ex(+own9: Ow.Own, +s: Nt.State, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, k: {Gv9.Puts.ok(own9, Gv9.State.next(s), Nv.Wds.length(ws)) == True{} : Bool}, h: Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Nt.State.cell(s, t, ws) == Nt.Made{w, u} : Nt.Made}))) -> Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => {Gv9.State.cell(own9, s, t, ws) == Nt.Made{w, u} : Nt.Made})):
  (+w, (+u, e)) = h
  (w, (u, Gv9.cell.of(own9, s, t, ws, Nt.Made{w, u}, k, e)))
"""
    if f=='own_rt_fields': return """def Most(x: Ss.Fix, h: Ss.Here) -> Nat:
  match x h:
    case Ss.Fix{+y, _, _, _, _} Ss.Here{_, +r, _, _, _}:
      Hp.Regs.most(y, r)

def free.load(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +lv: Ow.Live(own9, y, q, max, r, g, new, old), +m: List<&2, Nt.Wd>, +b: Nat, +v: Nt.Wd,
  +past: Gc.Le(Gc.Regs.hp(r), b), +up: Gc.Le(1n+b, Hp.Regs.most(y, r)), +e: {Nt.Mem.get(m, b) == v : Nt.Wd}) -> {Bool.pick(Maybe<&2, Nt.Wd>, Gv9.Ok(own9, b), Nt.Mem.load.if(Nt.Mem.has(b, Hp.Eng.pages(g)), m, b), None{}) == Some{v} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Gv9.Ok(own9, b), True{}, Gv9.put.load(own9, b, Gv9.word(own9, y, layout, q, max, r, g, new, old, lv, b, past, up))) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load.if(Nt.Mem.has(b, Hp.Eng.pages(g)), m, b), None{}) == Some{v} : Maybe<&2, Nt.Wd>}
  +end = L.snd(Gc.Le(4n, Ow.Top(g)), Gc.Le(Hp.Regs.most(y, r), Ow.Top(g)), Ow.top.of(own9, y, layout, q, max, r, g, new, old, lv))
  Me9.load.yes(m, Hp.Eng.pages(g), b, v, (%Equal.sym(Nat, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Ow.Top(g), Ow.pages(g)) : Gc.Le(1n+b, _); K.le.trans(1n+b, Hp.Regs.most(y, r), Ow.Top(g), up, end)), e)
"""
    if f=='own_walk_row': return """# the lane may load each of the n words from a on
def Seen.all(+own9: Ow.Own, n: Nat, +a: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And({Gv9.Ok(own9, a) == True{} : Bool}, Seen.all(own9, p, 1n+a))

def says.count(+ds: List<&2, A.Blk>, xs: Gc.Tree, ws: List<&2, Nt.Wd>, h: Me9.Says.all(ds, xs, ws)) -> {Gc.Tree.count(xs) == Nv.Wds.length(ws) : Nat}:
  match xs ws h:
    case Gc.Tree.nil{} Nil{} _:
      {==}
    case Gc.Tree.con{_, +rest} Con{_, +more} Tuple{_, t}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(rest), Nv.Wds.length(more), says.count(ds, rest, more, t))
    case Gc.Tree.nil{} Con{+w, +more} h0:
      Empty.absurd({Gc.Tree.count(Gc.Tree.nil{}) == Nv.Wds.length(Con{w, more}) : Nat}, h0)
    case Gc.Tree.con{+x, +rest} Nil{} h0:
      Empty.absurd({Gc.Tree.count(Gc.Tree.con{x, rest}) == Nv.Wds.length(Nil{}) : Nat}, h0)
    case Gc.Tree.leaf{+v} +ws0 h0:
      Empty.absurd({Gc.Tree.count(Gc.Tree.leaf{v}) == Nv.Wds.length(ws0) : Nat}, h0)
    case Gc.Tree.cell{+t, +d, +zs} +ws0 h0:
      Empty.absurd({Gc.Tree.count(Gc.Tree.cell{t, d, zs}) == Nv.Wds.length(ws0) : Nat}, h0)

def seen.from(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +a: Nat, +ou: Bool,
  +c: Ow.Cell(own9, t, d, xs, m, new, old, Nt.Wd.ptr{t, d, a, ou}), n: Nat, +j: Nat, +e: {Nat.add(j, n) == Gc.Tree.count(xs) : Nat}) -> Seen.all(own9, n, Nat.add(j, a)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +e2 = {Equal.trans(Nat, 1n+Nat.add(j, p), Nat.add(j, 1n+p), Gc.Tree.count(xs), Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), K.add.succ(j, p)), e) : {1n+Nat.add(j, p) == Gc.Tree.count(xs) : Nat}}
      (Gv9.ok(own9, y, q, max, m, r, g, new, old, live, t, d, xs, Nt.Wd.ptr{t, d, a, ou}, c, j, (%e2 : Gc.Le(1n+j, _); K.le.add(1n+j, p))), seen.from(own9, y, q, max, m, r, g, new, old, live, t, d, xs, a, ou, c, p, 1n+j, e2))

def seen.count(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +top: Nat, +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, h: Me0.Open(y, m, top, t, d, xs, k, n, e, a)) -> {n == Gc.Tree.count(xs) : Nat}:
  (_, (_, (+ds, (len, (_, (_, says)))))) = h
  Equal.sym(Nat, Gc.Tree.count(xs), n, Equal.trans(Nat, Gc.Tree.count(xs), Nv.Wds.length(Hp.Mem.words(n, m, a)), n, says.count(ds, xs, Hp.Mem.words(n, m, a), says), len))

def seen.cell(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool,
  +o: Me0.Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a), +h: Ow.Holds(own9, Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou})) -> Seen.all(own9, n, a):
  (+et, (+ed, _)) = o
  +h2 = {(%Equal.sym(Bool, d, e, ed) : Ow.Holds(own9, Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{t, _, a, ou}); %Equal.sym(Nt.Cell, t, Nt.Cell.ctor{k, n}, et) : Ow.Holds(own9, Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{_, e, a, ou}); h) : Ow.Holds(own9, Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{t, d, a, ou})}
  seen.from(own9, y, q, max, m, r, g, new, old, live, t, d, xs, a, ou, Rkit9.ptr.cell(own9, t, d, xs, m, new, old, a, ou, h2), n, 0n, seen.count(y, m, Ow.Top(g), t, d, xs, k, n, e, a, o))
"""
    return ''

extra_imports={'plain_arr_join':{'Nv':'src/Compiler/Native/proofs/view.bend'},'sim_spec':{'Leg':'src/Compiler/Native/proofs/leg.bend'},'sim_prim':{'Leg':'src/Compiler/Native/proofs/leg.bend'},'own_walk_row':{'Rkit9':'src/Compiler/Select/proofs/own/rt_kit.bend','Nv':'src/Compiler/Native/proofs/view.bend','K':'src/Shared/proofs/kit.bend','A':'src/Compiler/Runtime/proofs/arr_spec.bend'},'own_rt_fields':{'L':'src/Compiler/Runtime/proofs/gc_lin.bend'}}
