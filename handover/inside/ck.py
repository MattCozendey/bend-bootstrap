# what the runs of checked.bend do at the functions with a mark, in the text of a run that is made from impl.bend
import re
def called(o,ws='ws',s='s',ck='Ck.',run='Ins.run(',b='b',f='Nt.Fn.rt{f}',p='p'):
    return f'{ck}Call.run({o}, {f}, {ws}, {s}, Nt.Ins.run({p}, {b}, {ws}, {s}, fs), +ws2 => +s0 => {ck}{run}{o}, {p}, {b}, ws2, s0, fs))'
def plain(z,ck='Ck.'): return z.replace('Nt.Fun.find(gs, ',ck+'Plain.find(gs, ').replace('Nt.Fun.find(fs, ',ck+'Plain.find(fs, ').replace('Nt.Fun.named(fs, ',ck+'Plain.named(fs, ')
# t: a def with a case for each instruction. An Ins.call may come to a mark; every other way to a function finds one without a mark
def arms(t,o='own9',ck='Ck.'):
    out=[]
    for a in re.split(r'(?m)^(?=    case )',t):
        run=f'{ck}Ins.run({o}, p, b, ws, s, fs)'
        if re.match(r'    case (?:1n\+\(\+p\)|\+n0|0n) Nt\.Ins\.call\{',a):
            if run in a:
                a=a.replace('Nt.Ins.call{f,','Nt.Ins.call{+f,').replace(run,called(o,ck=ck))
                a=re.sub(r'(?<![\w+])b =>','+b =>',a)
        else: a=plain(a,ck)
        out.append(a)
    return ''.join(out)
# The files of seen.py and seen_col.py: a def that is made from one of a plain run, for a run with the rule of own9. f: the file, n: the def
GO='Nt.Fn.rt{u}'
def isgo(a,fn=GO):
    # the arm of a call
    a=re.sub(r'Gv9\.Ins\.run\(own9, (\w+|Nat\.add\(\w+, \w+\)), b, ws, s, (\w+)\)',lambda m:f'Gv9.Go(own9, {m[1]}, {fn}, b, ws, s, {m[2]})',a)
    return re.sub(r'(?<![\w+])b =>','+b =>',a)
def fnat(a): return re.sub(r'(?<![\w])((?:\w+\.)?)Fn\.run\(own9',r'\1Fn.at(own9',a)
CLOSED='''def EnterC(+own9: OWN, +u: Nat, d: Maybe<&2, Nt.Fun>, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: Me0.Funs(), k: Nt.Res -> Nt.Res) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), +b => k(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs)))

def enterc(+own9: OWN, +u: Nat, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +us: Me0.Us(), +fs: Me0.Funs(), +gs: Me0.Funs(), o: Me0.One(u, us, fs, gs), -k: Nt.Res -> Nt.Res, -l: Nt.Res -> Nt.Res,
  go: @+b: Nt.Ins -> @+hb: Me0.T(Me0.within(b, us)) -> Me0.Eq(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs), Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, gs)), same: @+r: Nt.Res -> Me0.Eq(k(r), l(r))) ->
  Me0.Eq(EnterC(own9, u, Nt.Fun.find(fs, Nt.Fn.rt{u}), p, ws, s, fs, r => k(r)), EnterC(own9, u, Nt.Fun.find(gs, Nt.Fn.rt{u}), p, ws, s, gs, r => l(r))):
  (+e, +w) = o
  +d = Nt.Fun.find(fs, Nt.Fn.rt{u})
  %e : Me0.Eq(EnterC(own9, u, d, p, ws, s, fs, r => k(r)), EnterC(own9, u, _, p, ws, s, gs, r => l(r)))
  Me0.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), +b => k(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs)), +b => l(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, gs)), +b => q =>
    (%go(b)(Me0.code.in(d, List.length(&2, Nt.Wd, ws), b, us, q, w)) : Me0.Eq(k(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs)), l(_)); same(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs))))

def enterp.if(b: Bool, +own9: OWN, +u: Nat, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +us: Me0.Us(), +fs: Me0.Funs(), +gs: Me0.Funs(), o: Me0.One(u, us, fs, gs), -k: Nt.Res -> Nt.Res, -l: Nt.Res -> Nt.Res,
  go: @+b: Nt.Ins -> @+hb: Me0.T(Me0.within(b, us)) -> Me0.Eq(Gv9.Ins.run(own9, p, b, ws, s, fs), Gv9.Ins.run(own9, p, b, ws, s, gs)), same: @+r: Nt.Res -> Me0.Eq(k(r), l(r))) ->
  Me0.Eq(Enter(own9, Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, Nt.Fun.find(fs, Nt.Fn.rt{u})), p, ws, s, fs, r => k(r)), Enter(own9, Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, Nt.Fun.find(gs, Nt.Fn.rt{u})), p, ws, s, gs, r => l(r))):
  match b:
    case True{}:
      {==}
    case False{}:
      enter(own9, u, p, ws, s, us, fs, gs, o, k, l, go, same)

def enterp(+own9: OWN, +u: Nat, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +us: Me0.Us(), +fs: Me0.Funs(), +gs: Me0.Funs(), o: Me0.One(u, us, fs, gs), -k: Nt.Res -> Nt.Res, -l: Nt.Res -> Nt.Res,
  go: @+b: Nt.Ins -> @+hb: Me0.T(Me0.within(b, us)) -> Me0.Eq(Gv9.Ins.run(own9, p, b, ws, s, fs), Gv9.Ins.run(own9, p, b, ws, s, gs)), same: @+r: Nt.Res -> Me0.Eq(k(r), l(r))) ->
  Me0.Eq(Enter(own9, Ck.Plain.find(fs, Nt.Fn.rt{u}), p, ws, s, fs, r => k(r)), Enter(own9, Ck.Plain.find(gs, Nt.Fn.rt{u}), p, ws, s, gs, r => l(r))):
  enterp.if(Ck.Is.bulk(Nt.Fn.rt{u}), own9, u, p, ws, s, us, fs, gs, o, k, l, go, same)

'''
def funrun(t):
    # a concrete function has no mark: {==}
    o='';i=0
    for m in re.finditer(r'(?<!Me0\.)(?<![\w.])((?:\w+\.)?fun\.run\()own9, ',t):
        d=1; j=m.end(1)
        while d: d+={'(':1,')':-1}.get(t[j],0); j+=1
        if m.start()>=i: o+=t[i:m.start()]+m[1]+funrun(t[m.end(1):j-1])+', {==})'; i=j
    return o+t[i:]
BCEQ='Bc.eq.call(Gv9.rule(own9), Nt.Fn.rt{u}, ws, s, Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Gv9.Ins.run(own9, p, b, ws2, s0, fs), +ws2 => +s0 => Gv9.Ins.run(own9, p, b, ws2, s0, gs), Me0.goes(p, b, us, fs, gs, a, ws, s, hb), +ws2 => +s0 => goes(own9, p, b, us, fs, gs, a, ws2, s0, hb))'
def marks(f,n,t):
    t=funrun(t)
    if f=='plain_gc_does' and n=='fun.run': return t.replace(', r)) ->',', r), no: {Ck.Is.bulk(Me0.Fun.name(d)) == False{} : Bool}) ->',1).replace('    case Nt.Fun{+f, +n, +c}:\n','''    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Bool, Ck.Is.bulk(f), False{}, no) : {Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), Nv.Wds.length(ws)), +c => Ck.Call.if(_, Gv9.rule(own9), f, ws, s, Nt.Ins.run(1n+q, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Gv9.rule(own9), 1n+q, c, ws2, s0, fs))) == r : Nt.Res}
''')
    if f=='plain_gc_steps':
        t2=re.sub(r'Gv9\.Ins\.run\(own9, (\w+|Nat\.add\(\w+, \w+\)), ',r'Gv9.Go(own9, \1, f, ',t).replace('+c: Nt.Ins','+f: Nt.Fn, +c: Nt.Ins').replace('m: Maybe<&2, Nt.Ins>','+f: Nt.Fn, m: Maybe<&2, Nt.Ins>')
        if n in('run.up','run.down'): return t+'\n'+t2.replace('def run.','def go.')
        if n=='ins.later': return re.sub(r'Hp0\.more\(own9, (\w), j, c, ls, s, fs\)',r'''Bc.same.call(Gv9.rule(own9), f, ls, s, Nt.Ins.run(\1, c, ls, s, fs), Nt.Ins.run(Nat.add(j, \1), c, ls, s, fs), +ws2 => +s0 => Gv9.Ins.run(own9, \1, c, ws2, s0, fs), +ws2 => +s0 => Gv9.Ins.run(own9, Nat.add(j, \1), c, ws2, s0, fs), Hp9.more(\1, j, c, ls, s, fs), +ws2 => +s0 => Hp0.more(own9, \1, j, c, ws2, s0, fs))''',t2).replace('run.up(own9, p, k, c','go.up(own9, p, k, f, c').replace('run.down(own9, p, k, c','go.down(own9, p, k, f, c').replace('def ins.later','def go.later')
        if n=='code.later': return t2.replace('c => Gv9.Go','+c => Gv9.Go').replace('ins.later(own9, p, k, ','go.later(own9, p, k, f, ')
        if n=='later': return t.replace('code.later(own9, ','code.later(own9, f, ')
    if f=='plain_closed' and n=='helper': return t.replace('  enter(own9, ','  enterc(own9, ').replace('goes(own9, n, b, us, fs, gs, a, ws, s, hb)',BCEQ.replace('own9, p','own9, n').replace('(p, b','(n, b'))
    if n.endswith('Fn.run') and 'Nt.Fun.find(fs, f)' in t:
        at=plain(t).replace('def Fn.run(','def Fn.at(')
        return isgo(t,'f').replace(' f: Nt.Fn',' +f: Nt.Fn').replace('c => Gv9.Ins.run(own9, p, c, ws, s, fs)','+c => Gv9.Go(own9, p, f, c, ws, s, fs)')+'\n# the same where no mark may be\n'+at
    if n.endswith('Wd.run') or n in('run.jump','run.goto') or n.startswith('run.fix'): return fnat(plain(t))
    if n=='run.call': return isgo(t)
    if not('Nt.Ins.call{' in t and re.search(r'(?m)^    case .*Nt\.Ins\.jump\{',t)): return t
    out=[]
    for a in re.split(r'(?m)^(?=    case )',t):
        if re.match(r'    case .*Nt\.Ins\.call\{',a):
            if f=='plain_closed' and n=='goes': a=a.replace('=> Enter(own9, ','=> EnterC(own9, u, ').replace('enter(own9, ','enterc(own9, ').replace('goes(own9, p, b, us, fs, gs, a, ws, s, hb)',BCEQ)
            elif 'Nt.Ins.call{' in a:
                a=isgo(a)
                if n=='more.go': a=a.replace('more.go(own9, p, b, k0, ws, s, fs)','Bc.same.call(Gv9.rule(own9), Nt.Fn.rt{u}, ws, s, Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(Nat.add(p, k0), b, ws, s, fs), +ws2 => +s0 => Gv9.Ins.run(own9, p, b, ws2, s0, fs), +ws2 => +s0 => Gv9.Ins.run(own9, Nat.add(p, k0), b, ws2, s0, fs), Me0.more.go(p, b, k0, ws, s, fs), +ws2 => +s0 => more.go(own9, p, b, k0, ws2, s0, fs))')
        else:
            a=fnat(plain(a))
            if f=='plain_closed' and n=='goes': a=a.replace('enter(own9, ','enterp(own9, ')
        out.append(a)
    t=''.join(out)
    return CLOSED.replace('OWN',re.search(r'\+own9: ([\w.]+)',t)[1])+t if f=='plain_closed' and n=='goes' else t
MARKS={'Hp9':'src/Compiler/Runtime/proofs/gc_heap.bend','Ck':'src/Compiler/Native/proofs/checked.bend','Bc':'src/Compiler/Runtime/proofs/bulk_call.bend'}
