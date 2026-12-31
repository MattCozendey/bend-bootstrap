# what seen.py cannot make by itself: a load needs the registers, as they say where the next cell goes
drop=set()
RAW=r'(?<![\w.])(Gs\.(?:Exp\.load\.run|Exp\.field\.if|Exp\.field\.run|Mem\.load))\(own9, '
R='Ow.regs(own9, r)'
W='List<&2, Nt.Wd>'
def hand(f,n,t):
    k=(f,n)
    if f=='plain_arr_fill' and n=='field.row' or f=='plain_arr_row' and n in('field.cell','field.one') or f=='plain_arr_shape' and n=='load':
        t=t.replace('case Nt.State{+m, _, +pages, _, _}','case Nt.State{+m, +gs, +pages, _, _}'); return re.sub(RAW,r'\1(own9, gs, ',t)
    if f=='plain_sim_array':
        if n=='Half.run': return """def Here.gs(+own9: Ow.Own, h: Ss.Here) -> List<&2, Nt.Wd>:
  match h:
    case Ss.Here{_, +r, _, _, _}:
      Ow.regs(own9, r)

"""+re.sub(RAW,r'\1(own9, gs, ',t.replace('+own9: Ow.Own, +first','+own9: Ow.Own, +gs: '+W+', +first'))
        return re.sub(RAW,r'\1(own9, Here.gs(own9, h), ',t).replace('Half.run(own9, ','Half.run(own9, Here.gs(own9, h), ')
    if f=='own_sim_array':
        t=re.sub(RAW,r'\1(own9, '+R+', ',t)
        if n in('half.exp',): t=t.replace('=> Me90.Half.run(own9, ','=> Me90.Half.run(own9, '+R+', ').replace('== Me90.Half.run(own9, ','== Me90.Half.run(own9, Me90.Here.gs(own9, h), ')
        elif n in('Is.half','half.arr','half.flat'):
            t=t.replace('+own9: Ow.Own, ','+own9: Ow.Own, +gs: '+W+', ',1); t=re.sub(r'(?<!def )(?<![\w.])(Me90\.Half\.run|Is\.half|half\.arr|half\.flat)\(own9, ',r'\1(own9, gs, ',t)
        elif n=='half.live': t=re.sub(r'(?<![\w.])(Is\.half|half\.flat)\(own9, ',r'\1(own9, '+R+', ',t)
        else: t=t.replace('Me90.Half.run(own9, ','Me90.Half.run(own9, Me90.Here.gs(own9, h), ')
        return t
    if f in('own_sim_arm','own_sim_heap') or k==('own_rt_split','exp.sum'): return re.sub(RAW,r'\1(own9, '+R+', ',t)
    if f=='plain_sim_arm':
        if n=='Field.of': return re.sub(RAW,r'\1(own9, '+R+', ',t.replace('Ss.Here{ms, _, +g0','Ss.Here{ms, +r, +g0'))
        if n=='part.of': return re.sub(RAW,r'\1(own9, gs, ',t.replace('+own9: Ow.Own, ','+own9: Ow.Own, +gs: '+W+', ',1))
        m=re.search(r'case Ss\.Here\{\+ms, (\S+), ',t)
        if m: t=t.replace(m[0],'case Ss.Here{+ms, +r, ')
        return t.replace('part.of(own9, ','part.of(own9, '+R+', ')
    if k==('own_rt_split','field.word'):
        t=t.replace('+eg: {gc == g : Hp.Eng}, ','+eg: {gc == g : Hp.Eng}, +er: {rc == Hp.Regs.at(r, a) : Gc.Regs}, ')
        t=t.replace('(+v, (+e, a1)) = o\n','(+v, (+e0, a1)) = o\n  +e = {(%Equal.sym(Gc.Regs, rc, Hp.Regs.at(r, a), er) : {Gs.Mem.load(own9, Ow.regs(own9, _), mc, Hp.Eng.pages(g), Nt.Wd.ptr{t, d, j, uj}, i) == Some{v} : Maybe<&2, Nt.Wd>}; e0) : {Gs.Mem.load(own9, Ow.regs(own9, rc), mc, Hp.Eng.pages(g), Nt.Wd.ptr{t, d, j, uj}, i) == Some{v} : Maybe<&2, Nt.Wd>}}\n')
        t=t.replace('Nat.add(i, j), v, e))))','Nat.add(i, j), v, Gs.plain(own9, Ow.regs(own9, Hp.Regs.at(r, a)), mc, Hp.Eng.pages(g), Nt.Wd.ptr{t, d, j, uj}, i, v, e0)))))')
        i=t.index('o: Hp.Ex('); j=t.index(' ->\n',i)
        return t[:i]+re.sub(RAW,r'\1(own9, Ow.regs(own9, Hp.Regs.at(r, a)), ',t[i:j])+re.sub(RAW+r'(?!Ow)',r'\1(own9, Ow.regs(own9, rc), ',t[j:])
    if k==('own_rt_split','field.load'):
        t=t.replace('Tuple{Tuple{+keeps, Tuple{eg, _}}','Tuple{Tuple{+keeps, Tuple{eg, Tuple{+b0, Tuple{eb, _}}}}')
        return t.replace('a, live, eg, t, d','a, live, eg, regs.at(rc, r, b0, eb), t, d')
    return t
def extra(f):
    # defs before the others of the file f
    if f=='own_rt_split': return """def regs.at.of(-rc: Gc.Regs, r: Gc.Regs, +b: Nat) -> {Hp.Regs.at(r, b) == Hp.Regs.at(r, Gc.Regs.hp(Hp.Regs.at(r, b))) : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def regs.at(+rc: Gc.Regs, +r: Gc.Regs, +b: Nat, e: {rc == Hp.Regs.at(r, b) : Gc.Regs}) -> {rc == Hp.Regs.at(r, Gc.Regs.hp(rc)) : Gc.Regs}:
  %Equal.sym(Gc.Regs, rc, Hp.Regs.at(r, b), e) : {_ == Hp.Regs.at(r, Gc.Regs.hp(_)) : Gc.Regs}
  regs.at.of(rc, r, b)
"""
    return ''
