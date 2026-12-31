# makes src/Targets/Spirv/Build/proofs/lane_mute.bend from the parts of ruled.py: what a run does up to its first jump, for a code that makes no frame (mute.passes), and for any code without a rule (hopped). From the root: python3 handover/inside/mute.py
exec(open('handover/inside/ruled.py').read())
LOG=open('src/Compiler/Native/proofs/logged.bend').read()
RP=lambda s:s
def body3(steps,last):
    if not steps: return last
    (f,v,x),rest=steps[0],steps[1:]; return f'P.In.{RES.get(f,f)}({v[1]}, {lam(x,0)}{body3(rest,last)})'
def muted(steps,last,go,h='h'):
    if not steps: return go(h)
    (f,v,x),rest=steps[0],steps[1:]; h2=h+'0'; q=muted(rest,last,go,h2)
    F=lam(x,0)+body(rest,0,last[0]); G=lam(x,0)+body3(rest,last[1]); e='cell.still(as, s, t, ws, no)' if f=='cell' else v[3]
    return f't.{RES.get(f,f)}({v[1]}, {v[0]}, {e}, {F}, {G}, fs, g, {h}, {lam(x,1)}{h2} => {q})'
def two3(n,c,ls,s): return (f'Leg.run({n}, {c}, {ls}, {s}, fs)',f'Pc.Passes({R}, {n}, {c}, {ls}, {s}, fs, g)')
def mcalls(kind):
    last=two3('1n+p','d',SN,'s2'); A,B=run3('p','b','ws','s'); f=f'w => s2 => {last[0]}'; G=f'w => s2 => {last[1]}'; e=exps('es')
    N='Leg.need' if kind=='need' else 'Nt.Res.then'
    fc=f'b => {N}({A}, {f})'; Gc=f'b => P.In.{kind}({B}, {G})'; fw=f'+ws => Nt.Res.code({CODE}, {fc})'; Gw=f'+ws => P.In.code({CODE}, {Gc})'
    qu='quiet(p, b, as, fs, hs, all, ws, s, helper.code(fs, u, List.length(&2, Nt.Wd, ws), b, hs, all, hu, eb))'.replace('quiet(','Ru.quiet(').replace('helper.code','Ru.helper.code')
    return f't.words({e[1]}, {e[0]}, {e[3]}, {fw}, {Gw}, fs, g, h1, +ws => h2 => t.code({CODE}, {fc}, {Gc}, fs, g, h2, +b => +eb => h3 => t.{kind}({B}, {A}, {qu}, {f}, {G}, fs, g, h3, +w => +s2 => h4 => passes(1n+p, d, as, fs, g, hs, all, {SN}, s2, hd, h4))))',f'P.In.words({e[1]}, {Gw})',f'Nt.Res.words({e[0]}, {fw})'
def mutes():
    o='def passes(n: Nat, c: Nt.Ins, +as: Adrs(), +fs: Funs(), +g: P.Stop, +hs: Adrs(), +all: Stills(hs, fs), +ls: Words(), +s: Nt.State, +hc: Yes(mute(c, hs)), h: Now(Leg.run(n, c, ls, s, fs), fs, g)) -> Pc.Passes('+R+', n, c, ls, s, fs, g):\n  match n c:\n'
    L=two3
    for c,st,(d,l,s) in CASES:
        o+=f'    case +n0 Nt.Ins.{c}:\n'; hh='hc'
        if c.startswith('put'): o+=f'      K.ff(Pc.Passes({R}, n0, Nt.Ins.put{{a, x, e, d}}, ls, s, fs, g), hc)\n'; continue
        if c.startswith('cell'): o+='      +no = K.and.l(Bool.not(Mk.is_frame(t)), mute(d, hs), hc)\n'; hh='K.and.r(Bool.not(Mk.is_frame(t)), mute(d, hs), hc)'
        o+='      '+muted(st,L('n0',d,l,s),lambda h:f'passes(n0, {d}, as, fs, g, hs, all, {l}, {s}, {hh}, {h})')+'\n'
    A=lambda i:L('n0',i,'ls','s')
    o+=f'    case +n0 Nt.Ins.if{{+o, +x, +y, +a, +b}}:\n      t.if({TEST[1]}, {TEST[0]}, {TEST[3]}, u => {A("a")[0]}, u => {A("b")[0]}, u => {A("a")[1]}, u => {A("b")[1]}, fs, g, h, h1 => passes(n0, a, as, fs, g, hs, all, ls, s, K.and.l(mute(a, hs), mute(b, hs), hc), h1), h1 => passes(n0, b, as, fs, g, hs, all, ls, s, K.and.r(mute(a, hs), mute(b, hs), hc), h1))\n'
    H='      +hu = K.and.l(Ck.Among(hs, u), mute(d, hs), hc)\n      +hd = K.and.r(Ck.Among(hs, u), mute(d, hs), hc)\n'
    o+='    case 0n Nt.Ins.call{_, _, _}:\n      h\n    case 1n+(+p) Nt.Ins.call{+u, +es, +d}:\n'+H+'      '+mcalls('then')[0].replace('h1,','h,',1)+'\n'
    a=exp('a')
    for n,Z in (('0n','0n'),('1n+(+p)','1n+p')):
        r=L(Z,'d',SN,'s'); t,G,F=mcalls('need') if n!='0n' else ('h1','Empty','Nt.Res.more{}')
        o+=f'    case {n} Nt.Ins.fix{{+o, +x, +y, +a, +u, +es, +d}}:\n'+H+f'      t.fix({TEST[1]}, {TEST[0]}, {TEST[3]}, {a[1]}, {a[0]}, {a[3]}, w => {r[0]}, u9 => {F}, w => {r[1]}, u9 => {G}, fs, g, h, +w => h1 => passes({Z}, d, as, fs, g, hs, all, {SN}, s, hd, h1), h1 => {t})\n'
    e=exps('es'); i=exp('i'); E='P.Enter(p, f, ws, s, fs, g, b => Pc.Passes('+R+', p, b, ws, s, fs, g))'; E1='Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, '+E+')>'
    o+=f'''    case 0n Nt.Ins.jump{{_, _}}:
      h
    case 1n+(+p) Nt.Ins.jump{{+f, +es}}:
      t.words({e[1]}, {e[0]}, {e[3]}, ws => Leg.jump(p, f, ws, s), +ws => {E}, fs, g, h, +ws => h1 => enter.of(p, f, ws, s, fs, g, b => Pc.Passes({R}, p, b, ws, s, fs, g), h1))
    case 0n Nt.Ins.goto{{_, _}}:
      h
    case 1n+(+p) Nt.Ins.goto{{+i, +es}}:
      t.words({e[1]}, {e[0]}, {e[3]}, ws => Nt.Res.word({i[0]}, x => Leg.goto(p, x, ws, s)), +ws => P.In.word({i[1]}, x => {E1}), fs, g, h, +ws => h1 => t.word({i[1]}, {i[0]}, {i[3]}, x => Leg.goto(p, x, ws, s), x => {E1}, fs, g, h1, +x => h2 => goto.of(p, x, ws, s, fs, g, b => Pc.Passes({R}, p, b, ws, s, fs, g), h2)))
    case 0n Nt.Ins.ret{{+e}}:
      end({exp("e")[0]}, s, fs, g, h)
    case 1n+_ Nt.Ins.ret{{+e}}:
      end({exp("e")[0]}, s, fs, g, h)
    case 0n Nt.Ins.trap{{}}:
      h
    case 1n+_ Nt.Ins.trap{{}}:
      h
'''
    return o
def ones():
    o=''
    for f in 'word words state place adr code made then need.if need if fix num byte.n byte'.split():
        i=LEG.index('def one.'+f+'('); j=LEG.index('\n\n',i); t=LEG[i:j]; t=re.sub(r'(?<![\w.])Hits\(','Now(',t); t=re.sub(r'(?<![\w.])need(\.if)?\(',lambda m:'Leg.need'+(m[1] or '')+'(',t); o+=t+'\n\n'
    i=LEG.index('def end('); j=LEG.index('\n\n',i); t=LEG[i:j]; o+=re.sub(r'(?<![\w.])done\(','Leg.done(',re.sub(r'(?<![\w.])Hits\(','Now(',t))+'\n\n'
    A2=dict(A1); A2['byte']=('Word(8n)',MW)
    for f,(a,T) in A2.items():
        o+=f'def t.{f}(-w: {T}, +v: {T}, e: {{w == v : {T}}}, -f: {a} -> Nt.Res, -G: {a} -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.{f}(v, f), fs, g), next: @+x: {a} -> Now(f(x), fs, g) -> G(x)) -> P.In.{f}(w, G):\n  %Equal.sym({T}, w, v, e) : P.In.{f}(_, G)\n  one.{f}(v, f, G, fs, g, h, next)\n\n'
    for f,T,N in (('made','Nt.Made','Nt.Res.made'),('then','Nt.Res','Nt.Res.then'),('need','Nt.Res','Leg.need')):
        o+=f'def t.{f}(-w: {T}, +v: {T}, e: {{w == v : {T}}}, -f: Nt.Wd -> Nt.State -> Nt.Res, -G: Nt.Wd -> Nt.State -> Data, +fs: Funs(), +g: P.Stop, h: Now({N}(v, f), fs, g), next: @+x: Nt.Wd -> @+s: Nt.State -> Now(f(x)(s), fs, g) -> G(x)(s)) -> P.In.{f}(w, G):\n  %Equal.sym({T}, w, v, e) : P.In.{f}(_, G)\n  one.{f}(v, f, G, fs, g, h, next)\n\n'
    B='Maybe<&2, Bool>'
    o+=f'''def t.code(m: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -G: Nt.Ins -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.code(m, f), fs, g), next: @+b: Nt.Ins -> @+e: {{m == Some{{b}} : Maybe<&2, Nt.Ins>}} -> Now(f(b), fs, g) -> G(b)) -> P.In.code(m, G):
  match m:
    case Some{{+b}}:
      next(b)({{==}})(h)
    case None{{}}:
      h

def t.if(-w: {B}, +v: {B}, e: {{w == v : {B}}}, -f: Unit -> Nt.Res, -k: Unit -> Nt.Res, -F: Unit -> Data, -G: Unit -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.if(v, f, k), fs, g), yes: Now(f(Unit{{}}), fs, g) -> F(Unit{{}}), no: Now(k(Unit{{}}), fs, g) -> G(Unit{{}})) -> P.In.if(w, F, G):
  %Equal.sym({B}, w, v, e) : P.In.if(_, F, G)
  one.if(v, f, k, F, G, fs, g, h, yes, no)

def t.fix(-b: {B}, +c: {B}, e: {{b == c : {B}}}, -w: {MW}, +v: {MW}, e2: {{w == v : {MW}}}, -f: Nt.Wd -> Nt.Res, -k: Unit -> Nt.Res, -F: Nt.Wd -> Data, -G: Unit -> Data, +fs: Funs(), +g: P.Stop, h: Now(Nt.Res.fix(c, v, f, k), fs, g), yes: @+x: Nt.Wd -> Now(f(x), fs, g) -> F(x), no: Now(k(Unit{{}}), fs, g) -> G(Unit{{}})) -> P.In.fix(b, w, F, G):
  %Equal.sym({B}, b, c, e) : P.In.fix(_, w, F, G)
  %Equal.sym({MW}, w, v, e2) : P.In.fix(c, _, F, G)
  one.fix(c, v, f, k, F, G, fs, g, h, yes, no)

'''
    return o
# the run without a rule
def hopb(steps,last):
    if not steps: return last
    (f,v,x),rest=steps[0],steps[1:]; return f'Nt.Res.{RES.get(f,f)}({v[0]}, {lam(x,0)}{hopb(rest,last)})'
def hop2(steps,last,go):
    if not steps: return go
    (f,v,x),rest=steps[0],steps[1:]
    return f'two.{RES.get(f,f)}({v[0]}, {lam(x,0)}{hopb(rest,last[0])}, {lam(x,0)}{hopb(rest,last[1])}, fs, {lam(x,1)}{hop2(rest,last,go)})'
def hoppeds():
    L=lambda n,c,ls,s:(f'Ho.run({n}, {c}, {ls}, {s}, fs)',f'Leg.run({n}, {c}, {ls}, {s}, fs)')
    o='def hopped(n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: Funs()) -> Ends(fs, Ho.run(n, c, ls, s, fs), Leg.run(n, c, ls, s, fs)):\n  match n c:\n'
    for c,st,(d,l,s) in CASES: o+=f'    case +n0 Nt.Ins.{c}:\n      '+hop2(st,L('n0',d,l,s),f'hopped(n0, {d}, {l}, {s}, fs)')+'\n'
    A=lambda i:L('n0',i,'ls','s')
    o+=f'    case +n0 Nt.Ins.if{{+o, +x, +y, +a, +b}}:\n      two.if({TEST[0]}, u => {A("a")[0]}, u => {A("b")[0]}, u => {A("a")[1]}, u => {A("b")[1]}, fs, hopped(n0, a, ls, s, fs), hopped(n0, b, ls, s, fs))\n'
    def call(kind):
        r=L('1n+p','d',SN,'s2'); X=run3('p','b','ws','s')[0]; N={'then':('Nt.Res.then','Nt.Res.then'),'need':('Ho.need','Leg.need')}[kind]; e=exps('es')[0]
        fc=[f'b => {N[k]}({X}, w => s2 => {r[k]})' for k in (0,1)]; fw=[f'+ws => Nt.Res.code({CODE}, {fc[k]})' for k in (0,1)]
        return f'two.words({e}, {fw[0]}, {fw[1]}, fs, +ws => two.code({CODE}, {fc[0]}, {fc[1]}, fs, +b => two.{kind}({X}, w => s2 => {r[0]}, w => s2 => {r[1]}, fs, +w => +s2 => hopped(1n+p, d, {SN}, s2, fs))))',f'Nt.Res.words({e}, {fw[0]})',f'Nt.Res.words({e}, {fw[1]})'
    o+='    case 0n Nt.Ins.call{_, _, _}:\n      {==}\n    case 1n+(+p) Nt.Ins.call{+u, +es, +d}:\n      '+call('then')[0]+'\n'
    for n,Z in (('0n','0n'),('1n+(+p)','1n+p')):
        r=L(Z,'d',SN,'s'); t,F,G=call('need') if n!='0n' else ('{==}','Nt.Res.more{}','Nt.Res.more{}')
        o+=f'    case {n} Nt.Ins.fix{{+o, +x, +y, +a, +u, +es, +d}}:\n      two.fix({TEST[0]}, {exp("a")[0]}, w => {r[0]}, u9 => {F}, w => {r[1]}, u9 => {G}, fs, +w => hopped({Z}, d, {SN}, s, fs), {t})\n'
    e=exps('es')[0]; J='Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => Ho.tail(p, f, ws, s))'
    T='x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => Ho.tail(p, Ho.Name(Nt.Wd.fn(x)), ws, s))'; i=exp('i')[0]; w=exp('e')[0]
    o+=f'''    case 0n Nt.Ins.jump{{_, _}}:
      {{==}}
    case 1n+(+p) Nt.Ins.jump{{+f, +es}}:
      two.words({e}, +ws => {J}, ws => Leg.jump(p, f, ws, s), fs, +ws => {{==}})
    case 0n Nt.Ins.goto{{_, _}}:
      {{==}}
    case 1n+(+p) Nt.Ins.goto{{+i, +es}}:
      two.words({e}, +ws => Nt.Res.word({i}, +{T}), ws => Nt.Res.word({i}, x => Leg.goto(p, x, ws, s)), fs, +ws => two.word({i}, +{T}, x => Leg.goto(p, x, ws, s), fs, +x => {{==}}))
    case 0n Nt.Ins.ret{{+e}}:
      two.word({w}, w => Ho.done(w, s), w => Leg.done(w, s), fs, +w => {{==}})
    case 1n+_ Nt.Ins.ret{{+e}}:
      two.word({w}, w => Ho.done(w, s), w => Leg.done(w, s), fs, +w => {{==}})
    case 0n Nt.Ins.trap{{}}:
      {{==}}
    case 1n+_ Nt.Ins.trap{{}}:
      {{==}}
'''
    return o
i=LOG.index('def two.word('); j=LOG.index('# FACT: without the addresses'); TW=LOG[i:j].replace('P.Fs()','Funs()')
TW=re.sub(r'Leg\.need(\.if)?\((\w), (w, s, )?f\)',lambda m:f'Ho.need{m[1] or ""}({m[2]}, {m[3] or ""}f)',TW)
MUTE=still.replace('still(','mute(').replace('Fn.mute(f, us)','True{}').replace('Nt.Ins.jump{f, _}','Nt.Ins.jump{_, _}').replace('case Nt.Ins.goto{_, _}:\n      False{}','case Nt.Ins.goto{_, _}:\n      True{}')
NOW=re.sub(r'(?<![\w.])Hits\b','Now',LEG[LEG.index('def Hits.goto('):LEG.index('\n\n',LEG.index('def Hits('))]).replace('Found(','Now.found(').replace('P.Wds()','Words()').replace('P.Fs()','Funs()')
HEAD='''# The way to the first jump, for a code that makes no frame
# ========================================================
#
# FACT passes: when a run comes to its first jump at the stop g, and the code makes no frame and calls only functions that make none (mute), it comes there under the rule that allows only the frames as. FACT hopped: the run of
# ../../../../Compiler/Native/proofs/hop.bend, without a rule, is Leg.run with the function that comes. Made by handover/inside/mute.py

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Runtime/proofs/lane_marked.bend as Mk
import ./lanes_last.bend as La
import ./lane_ruled.bend as Ru

def Adrs() -> Data:
  List<&2, Nat>

def Funs() -> Data:
  List<&2, Nt.Fun>

def Words() -> Data:
  List<&2, Nt.Wd>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Stills(+us: Adrs(), +fs: Funs()) -> Data:
  Ru.Stills(us, fs)

'''
OF='''
# the run stops at the function f
def Now.found(+p: Nat, +f: Nt.Fn, +ws: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop) -> Data:
  Sigma<&2, &2, Nt.Ins, c => P.And({Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}, {P.Stop{p, f, ws, s} == g : P.Stop})>

'''
OF2='''
def enter.of(+p: Nat, +f: Nt.Fn, +ws: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop, -P0: Nt.Ins -> Data, h: Now.found(p, f, ws, s, fs, g)) -> P.Enter(p, f, ws, s, fs, g, P0):
  (+c, (a, e)) = h
  (c, (a, (True{}, e)))

def goto.of(+p: Nat, x: Nt.Wd, +ws: Words(), +s: Nt.State, +fs: Funs(), +g: P.Stop, -P0: Nt.Ins -> Data, h: Now(Leg.goto(p, x, ws, s), fs, g)) -> Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, P.Enter(p, f, ws, s, fs, g, P0))>:
  (+f, (a, b)) = h
  (f, (a, enter.of(p, f, ws, s, fs, g, P0, b)))

'''
t=mutes()
for n in ('state.exp','state.exps','state.test','state.store','state.put','place.same','cell.still'): t=re.sub(r'(?<![\w.])'+re.escape(n)+r'\(','Ru.'+n+'(',t)
open('src/Targets/Spirv/Build/proofs/lane_mute.bend','w').write(HEAD+'# the code c makes no frame before its last jump\n'+MUTE.rstrip()+'\n'+OF+NOW+'\n'+OF2+'# The steps\n# ---------\n\n'+ones()+'# FACT\n'+t+'''
# Without a rule
# --------------

def Ends(+fs: Funs(), +a: Nt.Res, +r: Nt.Res) -> Data:
  {a == Ru.Hop(r, fs) : Nt.Res}

'''+TW.rstrip()+'\n\n# FACT\n'+hoppeds())
