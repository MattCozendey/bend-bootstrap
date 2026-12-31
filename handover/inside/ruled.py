# makes src/Targets/Spirv/Build/proofs/lane_ruled.bend: a noted run (logged.bend) that ends with a jump and left no mark is the run that keeps the rule for the frames that it noted (checked_hop.bend). From the root: python3 handover/inside/ruled.py
import re
LEG=open('src/Compiler/Native/proofs/leg.bend').read(); CL=open('src/Targets/shared/roles/proofs/closed.bend').read()
R='La.Frames.only(as)'
MW='Maybe<&2, Nt.Wd>'; WS='List<&2, Nt.Wd>'
# a value that a step reads: its plain text, its text under the rule, its type and why both are the same
def exp(e): return (f'Nt.State.exp(s, {e}, ls)',f'Ck.State.exp({R}, s, {e}, ls)',MW,f'state.exp(as, s, {e}, ls)')
def exps(e): return (f'Nt.State.exps(s, {e}, ls)',f'Ck.State.exps({R}, s, {e}, ls)',f'Maybe<&2, {WS}>',f'state.exps(as, s, {e}, ls)')
TEST=('Nt.State.test(s, o, x, y, ls)',f'Ck.State.test({R}, s, o, x, y, ls)','Maybe<&2, Bool>','state.test(as, s, o, x, y, ls)')
def con(v,T,f): return (f(v[0]),f(v[1]),T,f'Equal.cong({v[2]}, {T}, z => {f("z")}, {v[1]}, {v[0]}, {v[3]})')
def refl(x,T): return (x,x,T,'{==}')
MS='Maybe<&2, Nt.State>'
STORE=('Nt.State.store(s, b, w)',f'Ck.State.store({R}, s, b, w)',MS,'state.store(as, s, b, w)')
PUT=('Nt.State.put(s, q, b)',f'Ck.State.put({R}, s, q, b)',MS,'state.put(as, s, q, b)')
PLACE=(f'Nt.Wd.place({exp("a")[0]}, {exp("x")[0]})',f'Nt.Wd.place({exp("a")[1]}, {exp("x")[1]})','Maybe<&2, Nt.Place>',f'place.same({exp("a")[1]}, {exp("a")[0]}, {exp("x")[1]}, {exp("x")[0]}, {exp("a")[3]}, {exp("x")[3]})')
CELL=('Nt.State.cell(s, t, ws)',f'Ck.State.cell({R}, s, t, ws)','Nt.Made','')
SN='Nt.Wds.snoc(ls, w)'
CASES=[('let{+e, +d}',[('word',exp('e'),'w')],('d',SN,'s')),
 ('cell{+t, +es, +d}',[('words',exps('es'),'ws'),('cell',CELL,'w s2')],('d',SN,'s2')),
 ('store{+a, +i, +e, +d}',[('adr',con(exp('a'),'Maybe<&2, Nat>',lambda z:f'Nt.Wd.plus({z}, i)'),'b'),('word',exp('e'),'w'),('state',STORE,'s2')],('d','ls','s2')),
 ('set{+i, +e, +d}',[('word',exp('e'),'w')],('d','ls','Nt.State.set(s, i, w)')),
 ('put{+a, +x, +e, +d}',[('place',PLACE,'q'),('byte',exp('e'),'b'),('state',PUT,'s2')],('d','ls','s2')),
 ('grow{+e, +d}',[('num',exp('e'),'k'),('made',refl('Nt.State.grow(s, k)','Nt.Made'),'w s2')],('d',SN,'s2')),
 ('flat_get{+e, +d}',[('word',con(exp('e'),MW,lambda z:f'Nt.Flat.get(Nt.State.flat(s), {z})'),'w')],('d',SN,'s')),
 ('flat_set{+a, +e, +d}',[('word',exp('e'),'w'),('state',con(exp('a'),MS,lambda z:f'Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), {z}, w), s)'),'s2')],('d','ls','s2')),
 ('flat_grow{+e, +d}',[('num',exp('e'),'k'),('made',refl('Nt.State.flat.grow(s, k)','Nt.Made'),'w s2')],('d',SN,'s2'))]
RES={'cell':'made'}
def lam(v,plus): return ' => '.join(('+' if plus else '')+x for x in v.split())+' => '
def body(steps,k,run):
    # the steps as a run: k is 0 for the plain one, 1 for the one with the rule
    if not steps: return run
    (f,v,x),rest=steps[0],steps[1:]; b=body(rest,k,run)
    if f=='cell' and k==2: b=f'Lg.Log(t, w, {b})'
    return f'Nt.Res.{RES.get(f,f)}({v[1] if k==1 else v[0]}, {lam(x,f=="cell" and k==2).replace("+s2","s2")}{b})'
def quiet(steps,last,go):
    if not steps: return go
    (f,v,x),rest=steps[0],steps[1:]; q=quiet(rest,last,go)
    F=lam(x,0)+body(rest,1,last[1]); G=lam(x,0)+body(rest,0,last[0])
    if f=='cell': return f'q.made({v[1]}, {v[0]}, cell.still(as, s, t, ws, no), {F}, {G}, {lam(x,1)}{q})'
    return f'q.{f}({v[1]}, {v[0]}, {v[3]}, {F}, {G}, {lam(x,1)}{q})'
def ruled(steps,last,go,h='h'):
    if not steps: return go(h)
    (f,v,x),rest=steps[0],steps[1:]; h2=h+'0'; q=ruled(rest,last,go,h2)
    F=lam(x,0)+body(rest,1,last[1]); G=lam(x,0)+body(rest,2,last[2])
    if f=='cell': return f'r.cell(as, fs, s, t, ws, {F}, {G}, {h}, {lam(x,1)}{h2} => {q})'
    return f'r.{f}(as, fs, {v[1]}, {v[0]}, {v[3]}, {F}, {G}, {h}, {lam(x,1)}{h2} => {q})'
CODE='Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws))'
def run3(n,c,ls,s): return (f'Nt.Ins.run({n}, {c}, {ls}, {s}, fs)',f'Ck.Ins.run({R}, {n}, {c}, {ls}, {s}, fs)')
def hop3(n,c,ls,s): return ('',f'Hc.run({R}, {n}, {c}, {ls}, {s}, fs)',f'Lg.run({n}, {c}, {ls}, {s}, fs)')
def calls(kind,mode):
    # the words of a call, its code and what it gives. kind: then or need
    last=(run3 if mode=='q' else hop3)('1n+p','d',SN,'s2'); N={'then':'Nt.Res.then','need':'Nt.Res.need'}[kind]
    NF={'q':N,'r':'Ho.need' if kind=='need' else N}[mode]; NG={'q':N,'r':'Leg.need' if kind=='need' else N}[mode]
    A,B=run3('p','b','ws','s'); f1=f'w => s2 => {last[1]}'; g1=f'w => s2 => {last[0] if mode=="q" else last[2]}'
    fc=f'b => {NF}({B}, {f1})'; gc=f'b => {NG}({A}, {g1})'; e=exps('es'); fw=f'+ws => Nt.Res.code({CODE}, {fc})'; gw=f'+ws => Nt.Res.code({CODE}, {gc})'
    qu='quiet(p, b, as, fs, all, ws, s, helper.code(fs, u, List.length(&2, Nt.Wd, ws), b, all, hu, eb))'
    if mode=='q': return f'q.words({e[1]}, {e[0]}, {e[3]}, {fw}, {gw}, +ws => q.code({CODE}, {fc}, {gc}, +b => eb => q.{kind}({B}, {A}, {qu}, {f1}, {g1}, +w => +s2 => quiet(1n+p, d, as, fs, all, {SN}, s2, hd))))',f'Nt.Res.words({e[1]}, {fw})',f'Nt.Res.words({e[0]}, {gw})'
    return f'r.words(as, fs, {e[1]}, {e[0]}, {e[3]}, {fw}, {gw}, h1, +ws => h2 => r.code(as, fs, {CODE}, {fc}, {gc}, h2, +b => +eb => h3 => r.{kind}(as, fs, {B}, {A}, {qu}, {f1}, {g1}, h3, +w => +s2 => h4 => ruled(1n+p, d, as, fs, all, {SN}, s2, h4))))',f'Nt.Res.words({e[1]}, {fw})',f'Nt.Res.words({e[0]}, {gw})'
def quiets():
    o='def quiet(n: Nat, c: Nt.Ins, +as: Adrs(), +fs: Funs(), +all: Stills(Lg.Helpers(), fs), +ls: Words(), +s: Nt.State, +h: Yes(still(c, Lg.Helpers()))) -> Eq(Ck.Ins.run('+R+', n, c, ls, s, fs), Nt.Ins.run(n, c, ls, s, fs)):\n  match n c:\n'
    L=run3
    for c,st,(d,l,s) in CASES:
        o+=f'    case +n0 Nt.Ins.{c}:\n'
        if c.startswith('put'): o+=f'      K.ff(Eq(Ck.Ins.run({R}, n0, Nt.Ins.put{{a, x, e, d}}, ls, s, fs), Nt.Ins.run(n0, Nt.Ins.put{{a, x, e, d}}, ls, s, fs)), h)\n'; continue
        hh='h'
        if c.startswith('cell'): o+='      +no = K.and.l(Bool.not(Mk.is_frame(t)), still(d, Lg.Helpers()), h)\n'; hh='K.and.r(Bool.not(Mk.is_frame(t)), still(d, Lg.Helpers()), h)'
        o+='      '+quiet(st,L('n0',d,l,s),f'quiet(n0, {d}, as, fs, all, {l}, {s}, {hh})')+'\n'
    A=lambda i:L('n0',i,'ls','s')
    o+=f'    case +n0 Nt.Ins.if{{+o, +x, +y, +a, +b}}:\n      q.test({TEST[1]}, {TEST[0]}, {TEST[3]}, {A("a")[1]}, {A("b")[1]}, {A("a")[0]}, {A("b")[0]}, quiet(n0, a, as, fs, all, ls, s, K.and.l(still(a, Lg.Helpers()), still(b, Lg.Helpers()), h)), quiet(n0, b, as, fs, all, ls, s, K.and.r(still(a, Lg.Helpers()), still(b, Lg.Helpers()), h)))\n'
    H='      +hu = K.and.l(Ck.Among(Lg.Helpers(), u), still(d, Lg.Helpers()), h)\n      +hd = K.and.r(Ck.Among(Lg.Helpers(), u), still(d, Lg.Helpers()), h)\n'
    o+='    case 0n Nt.Ins.call{_, _, _}:\n      {==}\n    case 1n+(+p) Nt.Ins.call{+u, +es, +d}:\n'+H+'      '+calls('then','q')[0]+'\n'
    for n,Z in (('0n','0n'),('1n+(+p)','1n+p')):
        a=exp('a'); r=L(Z,'d',SN,'s')
        t,F,G=calls('need','q') if n!='0n' else ('{==}','Nt.Res.more{}','Nt.Res.more{}')
        o+=f'    case {n} Nt.Ins.fix{{+o, +x, +y, +a, +u, +es, +d}}:\n'+H+f'      q.fix({TEST[1]}, {TEST[0]}, {TEST[3]}, {a[1]}, {a[0]}, {a[3]}, w => {r[1]}, w => {r[0]}, {F}, {G}, +w => quiet({Z}, d, as, fs, all, {SN}, s, hd), {t})\n'
    A,B=run3('p','b','ws','s'); e=exps('es')
    o+=f'''    case 0n Nt.Ins.jump{{_, _}}:
      {{==}}
    case 1n+(+p) Nt.Ins.jump{{Nt.Fn.rt{{+u}}, +es}}:
      q.words({e[1]}, {e[0]}, {e[3]}, +ws => Nt.Res.code({CODE}, b => {B}), +ws => Nt.Res.code({CODE}, b => {A}), +ws => q.code({CODE}, b => {B}, b => {A}, +b => eb => quiet(p, b, as, fs, all, ws, s, helper.code(fs, u, List.length(&2, Nt.Wd, ws), b, all, h, eb))))
    case 1n+(+p) Nt.Ins.jump{{Nt.Fn.def{{+t, +k, +i}}, +es}}:
      K.ff(Eq(Ck.Ins.run({R}, 1n+p, Nt.Ins.jump{{Nt.Fn.def{{t, k, i}}, es}}, ls, s, fs), Nt.Ins.run(1n+p, Nt.Ins.jump{{Nt.Fn.def{{t, k, i}}, es}}, ls, s, fs)), h)
    case 0n Nt.Ins.goto{{_, _}}:
      {{==}}
    case 1n+(+p) Nt.Ins.goto{{+i, +es}}:
      K.ff(Eq(Ck.Ins.run({R}, 1n+p, Nt.Ins.goto{{i, es}}, ls, s, fs), Nt.Ins.run(1n+p, Nt.Ins.goto{{i, es}}, ls, s, fs)), h)
    case 0n Nt.Ins.ret{{+e}}:
      q.word({exp("e")[1]}, {exp("e")[0]}, {exp("e")[3]}, w => Nt.Res.ret{{w, s}}, w => Nt.Res.ret{{w, s}}, +w => {{==}})
    case 1n+_ Nt.Ins.ret{{+e}}:
      q.word({exp("e")[1]}, {exp("e")[0]}, {exp("e")[3]}, w => Nt.Res.ret{{w, s}}, w => Nt.Res.ret{{w, s}}, +w => {{==}})
    case _ Nt.Ins.trap{{}}:
      {{==}}
'''
    return o
def ruleds():
    o='def ruled(n: Nat, c: Nt.Ins, +as: Adrs(), +fs: Funs(), +all: Stills(Lg.Helpers(), fs), +ls: Words(), +s: Nt.State, h: Lands(Lg.run(n, c, ls, s, fs), as)) -> Eq(Hc.run('+R+', n, c, ls, s, fs), Hopd(Lg.run(n, c, ls, s, fs), fs)):\n  match n c:\n'
    L=hop3
    for c,st,(d,l,s) in CASES:
        o+=f'    case +n0 Nt.Ins.{c}:\n      '+ruled(st,L('n0',d,l,s),lambda h:f'ruled(n0, {d}, as, fs, all, {l}, {s}, {h})')+'\n'
    A=lambda i:L('n0',i,'ls','s'); no=lambda c:f'Empty.absurd(Eq(Hc.run({R}, {c}, ls, s, fs), Hopd(Lg.run({c}, ls, s, fs), fs)), h)'
    o+=f'    case +n0 Nt.Ins.if{{+o, +x, +y, +a, +b}}:\n      r.test(as, fs, {TEST[1]}, {TEST[0]}, {TEST[3]}, u => {A("a")[1]}, u => {A("b")[1]}, u => {A("a")[2]}, u => {A("b")[2]}, h, h1 => ruled(n0, a, as, fs, all, ls, s, h1), h1 => ruled(n0, b, as, fs, all, ls, s, h1))\n'
    t,F,G=calls('then','r')
    o+='    case 0n Nt.Ins.call{+u, +es, +d}:\n      '+no('0n, Nt.Ins.call{u, es, d}')+f'\n    case 1n+(+p) Nt.Ins.call{{+u, +es, +d}}:\n      r.guard(as, fs, u, {F}, {G}, h, +hu => h1 => {t})\n'
    t,F,G=calls('need','r'); a=exp('a')
    r=L('0n','d',SN,'s')
    o+=f'    case 0n Nt.Ins.fix{{+o, +x, +y, +a, +u, +es, +d}}:\n      r.fix(as, fs, {TEST[1]}, {TEST[0]}, {TEST[3]}, {a[1]}, {a[0]}, {a[3]}, w => {r[1]}, w => {r[2]}, v => Nt.Res.more{{}}, v => Nt.Res.more{{}}, h, +w => h1 => ruled(0n, d, as, fs, all, {SN}, s, h1), h1 => {{==}})\n'
    r=L('1n+p','d',SN,'s')
    o+=f'    case 1n+(+p) Nt.Ins.fix{{+o, +x, +y, +a, +u, +es, +d}}:\n      r.fix(as, fs, {TEST[1]}, {TEST[0]}, {TEST[3]}, {a[1]}, {a[0]}, {a[3]}, w => {r[1]}, w => {r[2]}, v => {F}, v => Lg.Guard(u, {G}), h, +w => h1 => ruled(1n+p, d, as, fs, all, {SN}, s, h1), h0 => r.guard(as, fs, u, {F}, {G}, h0, +hu => h1 => {t}))\n'
    e=exps('es'); J='Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Ho.tail(p, f, ws, s))'
    T='x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))'; i=exp('i')
    o+=f'''    case 0n Nt.Ins.jump{{+f, +es}}:
      {no('0n, Nt.Ins.jump{f, es}')}
    case 1n+(+p) Nt.Ins.jump{{+f, +es}}:
      r.words(as, fs, {e[1]}, {e[0]}, {e[3]}, +ws => {J}, +ws => Leg.jump(p, f, ws, s), h, +ws => h1 => {{==}})
    case 0n Nt.Ins.goto{{+i, +es}}:
      {no('0n, Nt.Ins.goto{i, es}')}
    case 1n+(+p) Nt.Ins.goto{{+i, +es}}:
      r.words(as, fs, {e[1]}, {e[0]}, {e[3]}, +ws => Nt.Res.word({i[1]}, +{T}), +ws => Nt.Res.word({i[0]}, x => Leg.goto(p, x, ws, s)), h, +ws => h1 => r.word(as, fs, {i[1]}, {i[0]}, {i[3]}, +{T}, x => Leg.goto(p, x, ws, s), h1, +x => h2 => {{==}}))
    case 0n Nt.Ins.ret{{+e}}:
      r.word(as, fs, {exp("e")[1]}, {exp("e")[0]}, {exp("e")[3]}, w => Ho.done(w, s), w => Leg.done(w, s), h, +w => h1 => {{==}})
    case 1n+_ Nt.Ins.ret{{+e}}:
      r.word(as, fs, {exp("e")[1]}, {exp("e")[0]}, {exp("e")[3]}, w => Ho.done(w, s), w => Leg.done(w, s), h, +w => h1 => {{==}})
    case 0n Nt.Ins.trap{{}}:
      {{==}}
    case 1n+_ Nt.Ins.trap{{}}:
      {{==}}
'''
    return o
# the steps, for two runs
A1={'word':('Nt.Wd',MW),'words':(WS,f'Maybe<&2, {WS}>'),'state':('Nt.State',MS),'place':('Nt.Place','Maybe<&2, Nt.Place>'),'adr':('Nat','Maybe<&2, Nat>'),'num':('Nat',MW)}
def qs():
    o=''
    for f,(a,T) in A1.items():
        o+=f'def q.{f}(-w: {T}, +v: {T}, e: {{w == v : {T}}}, -f: {a} -> Nt.Res, -g: {a} -> Nt.Res, next: @+x: {a} -> Eq(f(x), g(x))) -> Eq(Nt.Res.{f}(w, f), Nt.Res.{f}(v, g)):\n  %Equal.sym({T}, w, v, e) : Eq(Nt.Res.{f}(_, f), Nt.Res.{f}(v, g))\n  Cl.{f}(v, f, g, next)\n\n'
    for f,T in (('made','Nt.Made'),('then','Nt.Res'),('need','Nt.Res')):
        o+=f'def q.{f}(-w: {T}, +v: {T}, e: {{w == v : {T}}}, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, next: @+x: Nt.Wd -> @+s: Nt.State -> Eq(f(x)(s), g(x)(s))) -> Eq(Nt.Res.{f}(w, f), Nt.Res.{f}(v, g)):\n  %Equal.sym({T}, w, v, e) : Eq(Nt.Res.{f}(_, f), Nt.Res.{f}(v, g))\n  Cl.{f}(v, f, g, next)\n\n'
    o+='''def q.code(+m: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, next: @+b: Nt.Ins -> @e: {m == Some{b} : Maybe<&2, Nt.Ins>} -> Eq(f(b), g(b))) -> Eq(Nt.Res.code(m, f), Nt.Res.code(m, g)):
  Cl.code(m, f, g, next)

def q.test(-w: Maybe<&2, Bool>, +v: Maybe<&2, Bool>, e: {w == v : Maybe<&2, Bool>}, -f: Nt.Res, -g: Nt.Res, -f2: Nt.Res, -g2: Nt.Res, h: Eq(f, f2), k: Eq(g, g2)) -> Eq(Nt.Res.if(w, u => f, u => g), Nt.Res.if(v, u => f2, u => g2)):
  %Equal.sym(Maybe<&2, Bool>, w, v, e) : Eq(Nt.Res.if(_, u => f, u => g), Nt.Res.if(v, u => f2, u => g2))
  Cl.test(v, f, g, f2, g2, h, k)

def q.fix(-b: Maybe<&2, Bool>, +c: Maybe<&2, Bool>, e: {b == c : Maybe<&2, Bool>}, -w: Maybe<&2, Nt.Wd>, +v: Maybe<&2, Nt.Wd>, e2: {w == v : Maybe<&2, Nt.Wd>}, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, -k: Nt.Res, -l: Nt.Res, h: @+x: Nt.Wd -> Eq(f(x), g(x)), m: Eq(k, l)) ->
  Eq(Nt.Res.fix(b, w, f, u => k), Nt.Res.fix(c, v, g, u => l)):
  %Equal.sym(Maybe<&2, Bool>, b, c, e) : Eq(Nt.Res.fix(_, w, f, u => k), Nt.Res.fix(c, v, g, u => l))
  %Equal.sym(Maybe<&2, Nt.Wd>, w, v, e2) : Eq(Nt.Res.fix(c, _, f, u => k), Nt.Res.fix(c, v, g, u => l))
  Cl.fix(c, v, f, g, k, l, h, m)

'''
    return o
def rs():
    o=''
    P='+as: Adrs(), +fs: Funs(), '
    # what the parts of a run say, from leg.bend: Hits there is Lands here
    for f in 'word words state place adr code made then need.if need if fix num byte.n byte'.split():
        i=LEG.index('def one.'+f+'('); j=LEG.index('\n\n',i); t=LEG[i:j]
        t=re.sub(r'Hits\(((?:[^()]|\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\))*), fs, g\)',r'Lands(\1, as)',t).replace('+fs: P.Fs(), +g: P.Stop','+as: Adrs()').replace(', fs, g, ',', as, ')
        t=re.sub(r'(?<![\w.])need(\.if)?\(',lambda m:'Leg.need'+(m[1] or '')+'(',t); o+=t+'\n\n'
    for f,(a,T) in A1.items():
        ret=f'Eq(Nt.Res.{f}(%s, f), Hopd(Nt.Res.{f}(%s, g), fs))'
        o+=f'def r.{f}({P}-w: {T}, +v: {T}, e: {{w == v : {T}}}, -f: {a} -> Nt.Res, -g: {a} -> Nt.Res, h: Lands(Nt.Res.{f}(v, g), as), next: @+x: {a} -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> {ret%("w","v")}:\n  %Equal.sym({T}, w, v, e) : {ret%("_","v")}\n  r.{f}.of(as, fs, v, f, g, one.{f}(v, g, x => Lands(g(x), as), as, h, +x => k => k), next)\n\n'
        if f=='num': u=f'  (+n, (+e, k)) = h\n  %Equal.sym({T}, w, Some{{Nt.Wd.num{{n}}}}, e) : {ret%("_","_")}\n  next(n)(k)\n'
        else: u=f'  match w:\n    case Some{{+x}}:\n      next(x)(h)\n    case None{{}}:\n      {{==}}\n'
        d=f'def r.{f}.of({P}+w: {T}, -f: {a} -> Nt.Res, -g: {a} -> Nt.Res, h: P.In.{f}(w, x => Lands(g(x), as)), next: @+x: {a} -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> {ret%("w","w")}:\n'+u+'\n'
        k=o.rindex(f'def r.{f}('); o=o[:k]+(d if f=='num' else d.replace('+w: '+T,'w: '+T,1))+o[k:]
    T=MW; ret='Eq(Nt.Res.byte(%s, f), Hopd(Nt.Res.byte(%s, g), fs))'
    o+=f'''def r.byte.of({P}+w: {T}, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, h: P.In.byte(w, x => Lands(g(x), as)), next: @+x: Word(8n) -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> {ret%("w","w")}:
  (+b, (+e, k)) = h
  %Equal.sym({T}, w, Some{{Nt.Wd.word{{8n, b}}}}, e) : {ret%("_","_")}
  next(b)(k)

def r.byte({P}-w: {T}, +v: {T}, e: {{w == v : {T}}}, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, h: Lands(Nt.Res.byte(v, g), as), next: @+x: Word(8n) -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs))) -> {ret%("w","v")}:
  %Equal.sym({T}, w, v, e) : {ret%("_","v")}
  r.byte.of(as, fs, v, f, g, one.byte(v, g, x => Lands(g(x), as), as, h, +x => k => k), next)

'''
    B='-f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res'; NX='next: @+w: Nt.Wd -> @+s: Nt.State -> Lands(g(w)(s), as) -> Eq(f(w)(s), Hopd(g(w)(s), fs))'
    for f,T,cs in (('made','Nt.Made',['Nt.Made.wrong{}']),('then','Nt.Res',['Nt.Res.trap{}','Nt.Res.wrong{}','Nt.Res.more{}'])):
        yes='Nt.Made{+w, +s}' if f=='made' else 'Nt.Res.ret{+w, +s}'
        ret=f'Eq(Nt.Res.{f}(%s, f), Hopd(Nt.Res.{f}(%s, g), fs))'
        o+=f'def r.{f}.one({P}r: {T}, {B}, h: Lands(Nt.Res.{f}(r, g), as), {NX}) -> {ret%("r","r")}:\n  match r:\n    case {yes}:\n      next(w)(s)(h)\n'+''.join(f'    case {c}:\n      {{==}}\n' for c in cs)+'\n'
        o+=f'def r.{f}({P}-q: {T}, +r: {T}, e: {{q == r : {T}}}, {B}, h: Lands(Nt.Res.{f}(r, g), as), {NX}) -> {ret%("q","r")}:\n  %Equal.sym({T}, q, r, e) : {ret%("_","r")}\n  r.{f}.one(as, fs, r, f, g, h, next)\n\n'
    o+=f'''def r.need.if({P}b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, {B}, h: Lands(Leg.need.if(b, w, s, g), as), next: Lands(g(w)(s), as) -> Eq(f(w)(s), Hopd(g(w)(s), fs))) -> Eq(Ho.need.if(b, w, s, f), Hopd(Leg.need.if(b, w, s, g), fs)):
  match b:
    case Some{{True{{}}}}:
      Empty.absurd(Eq(Ho.done(Nt.Status.none(), s), Hopd(Leg.done(Nt.Status.none(), s), fs)), h)
    case Some{{False{{}}}}:
      next(h)
    case None{{}}:
      {{==}}

def r.need.one({P}r: Nt.Res, {B}, h: Lands(Leg.need(r, g), as), {NX}) -> Eq(Ho.need(r, f), Hopd(Leg.need(r, g), fs)):
  match r:
    case Nt.Res.ret{{+w, +s}}:
      r.need.if(as, fs, Nt.Test.run(Nt.Test.none{{}}, w, w), w, s, f, g, h, next(w)(s))
    case Nt.Res.trap{{}}:
      {{==}}
    case Nt.Res.wrong{{}}:
      {{==}}
    case Nt.Res.more{{}}:
      {{==}}

def r.need({P}-q: Nt.Res, +r: Nt.Res, e: {{q == r : Nt.Res}}, {B}, h: Lands(Leg.need(r, g), as), {NX}) -> Eq(Ho.need(q, f), Hopd(Leg.need(r, g), fs)):
  %Equal.sym(Nt.Res, q, r, e) : Eq(Ho.need(_, f), Hopd(Leg.need(r, g), fs))
  r.need.one(as, fs, r, f, g, h, next)

def r.code({P}m: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, h: Lands(Nt.Res.code(m, g), as), next: @+b: Nt.Ins -> @+e: {{m == Some{{b}} : Maybe<&2, Nt.Ins>}} -> Lands(g(b), as) -> Eq(f(b), Hopd(g(b), fs))) -> Eq(Nt.Res.code(m, f), Hopd(Nt.Res.code(m, g), fs)):
  match m:
    case Some{{+b}}:
      next(b)({{==}})(h)
    case None{{}}:
      {{==}}

def r.test.one({P}b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g: Unit -> Nt.Res, -g2: Unit -> Nt.Res, h: Lands(Nt.Res.if(b, g, g2), as), yes: Lands(g(Unit{{}}), as) -> Eq(f(Unit{{}}), Hopd(g(Unit{{}}), fs)), no: Lands(g2(Unit{{}}), as) -> Eq(f2(Unit{{}}), Hopd(g2(Unit{{}}), fs))) ->
  Eq(Nt.Res.if(b, f, f2), Hopd(Nt.Res.if(b, g, g2), fs)):
  match b:
    case Some{{True{{}}}}:
      yes(h)
    case Some{{False{{}}}}:
      no(h)
    case None{{}}:
      {{==}}

def r.test({P}-w: Maybe<&2, Bool>, +v: Maybe<&2, Bool>, e: {{w == v : Maybe<&2, Bool>}}, -f: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g: Unit -> Nt.Res, -g2: Unit -> Nt.Res, h: Lands(Nt.Res.if(v, g, g2), as), yes: Lands(g(Unit{{}}), as) -> Eq(f(Unit{{}}), Hopd(g(Unit{{}}), fs)), no: Lands(g2(Unit{{}}), as) -> Eq(f2(Unit{{}}), Hopd(g2(Unit{{}}), fs))) ->
  Eq(Nt.Res.if(w, f, f2), Hopd(Nt.Res.if(v, g, g2), fs)):
  %Equal.sym(Maybe<&2, Bool>, w, v, e) : Eq(Nt.Res.if(_, f, f2), Hopd(Nt.Res.if(v, g, g2), fs))
  r.test.one(as, fs, v, f, f2, g, g2, h, yes, no)

def r.fix.one({P}b: Maybe<&2, Bool>, w: {MW}, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, -k: Unit -> Nt.Res, -l: Unit -> Nt.Res, h: Lands(Nt.Res.fix(b, w, g, l), as), yes: @+x: Nt.Wd -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs)), no: Lands(l(Unit{{}}), as) -> Eq(k(Unit{{}}), Hopd(l(Unit{{}}), fs))) ->
  Eq(Nt.Res.fix(b, w, f, k), Hopd(Nt.Res.fix(b, w, g, l), fs)):
  match b w:
    case Some{{True{{}}}} Some{{+x}}:
      yes(x)(h)
    case Some{{True{{}}}} None{{}}:
      {{==}}
    case Some{{False{{}}}} _:
      no(h)
    case None{{}} _:
      {{==}}

def r.fix({P}-b: Maybe<&2, Bool>, +c: Maybe<&2, Bool>, e: {{b == c : Maybe<&2, Bool>}}, -w: {MW}, +v: {MW}, e2: {{w == v : {MW}}}, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, -k: Unit -> Nt.Res, -l: Unit -> Nt.Res, h: Lands(Nt.Res.fix(c, v, g, l), as), yes: @+x: Nt.Wd -> Lands(g(x), as) -> Eq(f(x), Hopd(g(x), fs)), no: Lands(l(Unit{{}}), as) -> Eq(k(Unit{{}}), Hopd(l(Unit{{}}), fs))) ->
  Eq(Nt.Res.fix(b, w, f, k), Hopd(Nt.Res.fix(c, v, g, l), fs)):
  %Equal.sym(Maybe<&2, Bool>, b, c, e) : Eq(Nt.Res.fix(_, w, f, k), Hopd(Nt.Res.fix(c, v, g, l), fs))
  %Equal.sym({MW}, w, v, e2) : Eq(Nt.Res.fix(c, _, f, k), Hopd(Nt.Res.fix(c, v, g, l), fs))
  r.fix.one(as, fs, c, v, f, g, k, l, h, yes, no)

def r.guard.if({P}b: Bool, +u: Nat, +e: {{Ck.Among(Lg.Helpers(), u) == b : Bool}}, -a: Nt.Res, +r: Nt.Res, h: Lands(Bool.pick(Nt.Res, b, r, Lg.Mark(r)), as), next: @+hu: Yes(Ck.Among(Lg.Helpers(), u)) -> Lands(r, as) -> Eq(a, Hopd(r, fs))) -> Eq(a, Hopd(Bool.pick(Nt.Res, b, r, Lg.Mark(r)), fs)):
  match b:
    case True{{}}:
      next(e)(h)
    case False{{}}:
      mark.no(Eq(a, Hopd(Lg.Mark(r), fs)), r, as, h)

def r.guard({P}+u: Nat, -a: Nt.Res, +r: Nt.Res, h: Lands(Lg.Guard(u, r), as), next: @+hu: Yes(Ck.Among(Lg.Helpers(), u)) -> Lands(r, as) -> Eq(a, Hopd(r, fs))) -> Eq(a, Hopd(Lg.Guard(u, r), fs)):
  r.guard.if(as, fs, Ck.Among(Lg.Helpers(), u), u, {{==}}, a, r, h, next)

def r.cell.log({P}t: Nt.Cell, +w: Nt.Wd, -a: Nt.Res, +r: Nt.Res, h: Lands(Lg.Log(t, w, r), as), next: Lands(r, as) -> Eq(a, Hopd(r, fs))) -> Eq(a, Hopd(Lg.Log(t, w, r), fs)):
  match t:
    case Nt.Cell.frame{{}}:
      %Equal.sym(Nt.Res, Hopd(Lg.Note(r, Ck.Adr(w, 0n)), fs), Hopd(r, fs), Equal.cong(Nt.Res, Nt.Res, z => Hop(z, fs), Lg.Strip(Lg.Note(r, Ck.Adr(w, 0n))), Lg.Strip(r), Lg.strip.note(r, Ck.Adr(w, 0n)))) : Eq(a, _)
      next(note.rest(r, Ck.Adr(w, 0n), as, h))
    case Nt.Cell.ctor{{_, _}}:
      next(h)
    case Nt.Cell.pair{{_}}:
      next(h)
    case Nt.Cell.con{{}}:
      next(h)
    case Nt.Cell.fun{{}}:
      next(h)
    case Nt.Cell.exp{{}}:
      next(h)

def r.cell.go({P}+s: Nt.State, +t: Nt.Cell, +ws: Words(), -f: Nt.Wd -> Nt.State -> Nt.Res, +w: Nt.Wd, +s2: Nt.State, +r: Nt.Res, +e: {{Nt.State.cell(s, t, ws) == Nt.Made{{w, s2}} : Nt.Made}}, +h: Lands(Lg.Log(t, w, r), as), next: Lands(r, as) -> Eq(f(w)(s2), Hopd(r, fs))) -> Eq(Nt.Res.made(Ck.State.cell({R}, s, t, ws), f), Hopd(Lg.Log(t, w, r), fs)):
  %Equal.sym(Nt.Made, Ck.State.cell({R}, s, t, ws), Nt.Made{{w, s2}}, cell.rule(as, s, t, ws, w, s2, e, fork.yes(as, t, w, r, h))) : Eq(Nt.Res.made(_, f), Hopd(Lg.Log(t, w, r), fs))
  r.cell.log(as, fs, t, w, f(w)(s2), r, h, next)

def r.cell.made({P}m: Nt.Made, +s: Nt.State, +t: Nt.Cell, +ws: Words(), -f: Nt.Wd -> Nt.State -> Nt.Res, g: Nt.Wd -> Nt.State -> Nt.Res, +e: {{Nt.State.cell(s, t, ws) == m : Nt.Made}}, +h: Lands(Nt.Res.made(m, +w => s2 => Lg.Log(t, w, g(w)(s2))), as), {NX}) ->
  Eq(Nt.Res.made(Ck.State.cell({R}, s, t, ws), f), Hopd(Nt.Res.made(m, +w => s2 => Lg.Log(t, w, g(w)(s2))), fs)):
  match m:
    case Nt.Made{{+w, +s2}}:
      r.cell.go(as, fs, s, t, ws, f, w, s2, g(w)(s2), e, h, next(w)(s2))
    case Nt.Made.wrong{{}}:
      %Equal.sym(Nt.Made, Ck.State.cell({R}, s, t, ws), Nt.Made.wrong{{}}, cell.wrong(as, s, t, ws, e)) : Eq(Nt.Res.made(_, f), Nt.Res.wrong{{}})
      {{==}}

def r.cell({P}+s: Nt.State, +t: Nt.Cell, +ws: Words(), -f: Nt.Wd -> Nt.State -> Nt.Res, g: Nt.Wd -> Nt.State -> Nt.Res, h: Lands(Nt.Res.made(Nt.State.cell(s, t, ws), +w => s2 => Lg.Log(t, w, g(w)(s2))), as), {NX}) -> Eq(Nt.Res.made(Ck.State.cell({R}, s, t, ws), f), Hopd(Nt.Res.made(Nt.State.cell(s, t, ws), +w => s2 => Lg.Log(t, w, g(w)(s2))), fs)):
  r.cell.made(as, fs, Nt.State.cell(s, t, ws), s, t, ws, f, g, {{==}}, h, next)

'''
    return o
still=CL[CL.index('def within('):CL.index('def Code.within(')].replace('within(','still(').replace('+us: Us()','+us: Adrs()').replace('has(us, u)','Ck.Among(us, u)').replace('case Nt.Ins.cell{_, _, d}:\n      still','case Nt.Ins.cell{t, _, d}:\n      Bool.not(Mk.is_frame(t)) && still').replace('Fn.in(','Fn.still(')
HEAD=open('handover/inside/ruled_head.txt').read()
EX=re.findall(r'^  Exp\.\w+\{.*?\}$',open('src/Compiler/Native/impl.bend').read(),re.M)
open('src/Targets/Spirv/Build/proofs/lane_ruled.bend','w').write(HEAD.replace('STILL\n',still.rstrip()+'\n')+'\n# The steps, for a run without a frame\n# ------------------------------------\n\n'+qs()+quiets()+'\n# The steps, for a noted run\n# --------------------------\n\n'+rs()+'# FACT\n'+ruleds()+open('handover/inside/ruled_tail.txt').read())
