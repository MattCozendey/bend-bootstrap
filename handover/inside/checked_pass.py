# makes src/Compiler/Native/proofs/checked_pass.bend. Run it from the root of the repo: python3 handover/inside/checked_pass.py
import sys
sys.dont_write_bytecode=True
from ck import called
o=['''# A passage that keeps a rule is a plain one
# ==========================================
#
# FACT plain: when a run that keeps the rule q (./checked_passes.bend) goes on with the function of g, so does the run of ../impl.bend. Made by handover/inside/checked_pass.py

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./passes.bend as P
import ./checked.bend as Ck
import ./checked_same.bend as Cs
import ./checked_passes.bend as Pc

def is_ret(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      True{}
    case _:
      False{}
''']
for n,A in [('word','Nt.Wd'),('words','List<&2, Nt.Wd>'),('state','Nt.State'),('place','Nt.Place'),('adr','Nat'),('code','Nt.Ins')]:
    o.append(f'''def {n}.same(x: Maybe<&2, {A}>, -f: {A} -> Data, -g: {A} -> Data, h: P.In.{n}(x, f), next: @+a: {A} -> f(a) -> g(a)) -> P.In.{n}(x, g):
  match x:
    case Some{{+a}}:
      next(a)(h)
    case None{{}}:
      h

def {n}(+x: Maybe<&2, {A}>, -y: Maybe<&2, {A}>, u: Cs.Un({A}, x, y), -f: {A} -> Data, -g: {A} -> Data, h: P.In.{n}(x, f), next: @+a: {A} -> f(a) -> g(a)) -> P.In.{n}(y, g):
  match u:
    case Inl{{e}}:
      Empty.absurd(P.In.{n}(y, g), (%e : P.In.{n}(_, f); h))
    case Inr{{e}}:
      %e : P.In.{n}(_, g)
      {n}.same(x, f, g, h, next)
''')
for n,C,A in [('byte','Nt.Wd.word{8n, b}','Word(8n)'),('num','Nt.Wd.num{b}','Nat')]:
    o.append(f'''def {n}(+x: Maybe<&2, Nt.Wd>, -y: Maybe<&2, Nt.Wd>, u: Cs.Un(Nt.Wd, x, y), -f: {A} -> Data, -g: {A} -> Data, h: P.In.{n}(x, f), next: @+a: {A} -> f(a) -> g(a)) -> P.In.{n}(y, g):
  match u h:
    case Inl{{e}} Tuple{{+b, Tuple{{+a, i}}}}:
      K.none.some(Nt.Wd, P.In.{n}(y, g), {C}, Equal.trans(Maybe<&2, Nt.Wd>, None{{}}, x, Some{{{C}}}, Equal.sym(Maybe<&2, Nt.Wd>, x, None{{}}, e), a))
    case Inr{{e}} Tuple{{+b, Tuple{{+a, i}}}}:
      (b, ((%e : {{_ == Some{{{C}}} : Maybe<&2, Nt.Wd>}}; a), next(b)(i)))
''')
FG='-f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data'; NX='next: @+a: Nt.Wd -> @+b: Nt.State -> f(a)(b) -> g(a)(b)'
o.append(f'''def made.same(r: Nt.Made, {FG}, h: P.In.made(r, f), {NX}) -> P.In.made(r, g):
  match r:
    case Nt.Made{{+a, +b}}:
      next(a)(b)(h)
    case Nt.Made.wrong{{}}:
      h

def made(+r: Nt.Made, -p: Nt.Made, u: Cs.Mub(r, p), {FG}, h: P.In.made(r, f), {NX}) -> P.In.made(p, g):
  match u:
    case Inl{{e}}:
      Empty.absurd(P.In.made(p, g), (%e : P.In.made(_, f); h))
    case Inr{{e}}:
      %e : P.In.made(_, g)
      made.same(r, f, g, h, next)

def then.same(r: Nt.Res, {FG}, h: P.In.then(r, f), {NX}) -> P.In.then(r, g):
  match r:
    case Nt.Res.ret{{+a, +b}}:
      next(a)(b)(h)
    case Nt.Res.trap{{}}:
      h
    case Nt.Res.wrong{{}}:
      h
    case Nt.Res.more{{}}:
      h

def then.bad(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Data, e: {{Cs.Bad(r) == True{{}} : Bool}}, h: P.In.then(r, f)) -> Empty:
  match r:
    case Nt.Res.ret{{+w, +s}}:
      K.ff(Empty, e)
    case Nt.Res.trap{{}}:
      h
    case Nt.Res.wrong{{}}:
      h
    case Nt.Res.more{{}}:
      h

def then(+r: Nt.Res, -p: Nt.Res, u: Cs.Sub(r, p), {FG}, h: P.In.then(r, f), {NX}) -> P.In.then(p, g):
  match u:
    case Inl{{e}}:
      Empty.absurd(P.In.then(p, g), then.bad(r, f, e, h))
    case Inr{{e}}:
      %e : P.In.then(_, g)
      then.same(r, f, g, h, next)

def need(+r: Nt.Res, -p: Nt.Res, u: Cs.Sub(r, p), {FG}, h: P.In.need(r, f), {NX}) -> P.In.need(p, g):
  match u h:
    case Inl{{e}} Tuple{{+w, Tuple{{+s, Tuple{{+a, Tuple{{+b, i}}}}}}}}:
      K.ff(P.In.need(p, g), (%a : {{Cs.Bad(_) == True{{}} : Bool}}; e))
    case Inr{{e}} Tuple{{+w, Tuple{{+s, Tuple{{+a, Tuple{{+b, i}}}}}}}}:
      (w, (s, ((%e : {{_ == Nt.Res.ret{{w, s}} : Nt.Res}}; a), (b, next(w)(s)(i)))))

def if.same(x: Maybe<&2, Bool>, -f: Unit -> Data, -g: Unit -> Data, -f2: Unit -> Data, -g2: Unit -> Data, h: P.In.if(x, f, g), yes: f(Unit{{}}) -> f2(Unit{{}}), no: g(Unit{{}}) -> g2(Unit{{}})) -> P.In.if(x, f2, g2):
  match x:
    case Some{{True{{}}}}:
      yes(h)
    case Some{{False{{}}}}:
      no(h)
    case None{{}}:
      h

def if(+x: Maybe<&2, Bool>, -y: Maybe<&2, Bool>, u: Cs.Un(Bool, x, y), -f: Unit -> Data, -g: Unit -> Data, -f2: Unit -> Data, -g2: Unit -> Data, h: P.In.if(x, f, g), yes: f(Unit{{}}) -> f2(Unit{{}}), no: g(Unit{{}}) -> g2(Unit{{}})) -> P.In.if(y, f2, g2):
  match u:
    case Inl{{e}}:
      Empty.absurd(P.In.if(y, f2, g2), (%e : P.In.if(_, f, g); h))
    case Inr{{e}}:
      %e : P.In.if(_, f2, g2)
      if.same(x, f, g, f2, g2, h, yes, no)

def fix.same(x: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -v: Maybe<&2, Nt.Wd>, u: Cs.Un(Nt.Wd, w, v), -f: Nt.Wd -> Data, -g: Unit -> Data, -f2: Nt.Wd -> Data, -g2: Unit -> Data, h: P.In.fix(x, w, f, g), yes: @+a: Nt.Wd -> f(a) -> f2(a), no: g(Unit{{}}) -> g2(Unit{{}})) -> P.In.fix(x, v, f2, g2):
  match x:
    case Some{{True{{}}}}:
      word(w, v, u, f, f2, h, yes)
    case Some{{False{{}}}}:
      no(h)
    case None{{}}:
      h

def fix(+x: Maybe<&2, Bool>, -y: Maybe<&2, Bool>, t: Cs.Un(Bool, x, y), +w: Maybe<&2, Nt.Wd>, -v: Maybe<&2, Nt.Wd>, u: Cs.Un(Nt.Wd, w, v), -f: Nt.Wd -> Data, -g: Unit -> Data, -f2: Nt.Wd -> Data, -g2: Unit -> Data, h: P.In.fix(x, w, f, g), yes: @+a: Nt.Wd -> f(a) -> f2(a), no: g(Unit{{}}) -> g2(Unit{{}})) -> P.In.fix(y, v, f2, g2):
  match t:
    case Inl{{e}}:
      Empty.absurd(P.In.fix(y, v, f2, g2), (%e : P.In.fix(_, w, f, g); h))
    case Inr{{e}}:
      %e : P.In.fix(_, v, f2, g2)
      fix.same(x, w, v, u, f, g, f2, g2, h, yes, no)

# a function that is found by a run that keeps a rule
def code.up(+x: Maybe<&2, Nt.Ins>, -y: Maybe<&2, Nt.Ins>, u: Cs.Un(Nt.Ins, x, y), +c: Nt.Ins, h: {{x == Some{{c}} : Maybe<&2, Nt.Ins>}}) -> {{y == Some{{c}} : Maybe<&2, Nt.Ins>}}:
  match u:
    case Inl{{e}}:
      K.none.some(Nt.Ins, {{y == Some{{c}} : Maybe<&2, Nt.Ins>}}, c, Equal.trans(Maybe<&2, Nt.Ins>, None{{}}, x, Some{{c}}, Equal.sym(Maybe<&2, Nt.Ins>, x, None{{}}, e), h))
    case Inr{{e}}:
      %e : {{_ == Some{{c}} : Maybe<&2, Nt.Ins>}}
      h

def enter(+q: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, -A: Nt.Ins -> Data, -B: Nt.Ins -> Data, h: Pc.Enter(q, p, f, ws, s, fs, g, A), next: @+c: Nt.Ins -> A(c) -> B(c)) -> P.Enter(p, f, ws, s, fs, g, B):
  match h:
    case Tuple{{+c, Tuple{{e, Tuple{{True{{}}, i}}}}}}:
      (c, (code.up(Nt.Fun.code(Ck.Plain.find(fs, f), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Cs.s.code(fs, f, List.length(&2, Nt.Wd, ws)), c, e), (True{{}}, i)))
    case Tuple{{+c, Tuple{{e, Tuple{{False{{}}, i}}}}}}:
      (c, (code.up(Nt.Fun.code(Ck.Plain.find(fs, f), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Cs.s.code(fs, f, List.length(&2, Nt.Wd, ws)), c, e), (False{{}}, next(c)(i))))

def named(+q: Ck.Rule, x: Maybe<&2, Nt.Fn>, +p: Nat, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, -A: Nt.Ins -> Data, -B: Nt.Ins -> Data, h: Sigma<&2, &2, Nt.Fn, f => P.And({{x == Some{{f}} : Maybe<&2, Nt.Fn>}}, Pc.Enter(q, p, f, ws, s, fs, g, A))>, next: @+c: Nt.Ins -> A(c) -> B(c)) -> Sigma<&2, &2, Nt.Fn, f => P.And({{x == Some{{f}} : Maybe<&2, Nt.Fn>}}, P.Enter(p, f, ws, s, fs, g, B))>:
  (+f, (e, i)) = h
  (f, (e, enter(q, p, f, ws, s, fs, g, A, B, i, next)))
''')
SE=lambda e:f'Ck.State.exp(q, s, {e}, ls), Nt.State.exp(s, {e}, ls), Cs.s.exp(q, s, {e}, ls)'
SS='Ck.State.exps(q, s, es, ls), Nt.State.exps(s, es, ls), Cs.s.exps(q, s, es, ls)'
ST='Ck.State.test(q, s, t, x, y, ls), Nt.State.test(s, t, x, y, ls), Cs.s.test(q, s, t, x, y, ls)'
N='Nt.Wds.snoc(ls, w)'
def R(n,c,ls,s): return (f'Pc.Passes(q, {n}, {c}, {ls}, {s}, fs, g)',f'P.Passes({n}, {c}, {ls}, {s}, fs, g)',f'plain(q, {n}, {c}, {ls}, {s}, fs, g, h)')
def step(f,args,v,r,h='h'):
    # one step: the types on both sides, and the proof
    hd={'word':'word','words':'words'}.get(f,f); vs=v.split()
    lam=' => '.join(vs); p=' => '.join('+'+x for x in vs)
    a=args.split(', ') if isinstance(args,str) else args
    return f'{lam} => {r[0]}', f'{lam} => {r[1]}', f'{p} => h => {r[2]}'
def mk(f,x,y,u,v,r):
    a,b,c=step(f,None,v,r)
    return (f'P.In.{f}({x}, {a})',f'P.In.{f}({y}, {b})',f'{f}({x}, {y}, {u}, {a}, {b}, h, {c})')
def E(e): return f'Ck.State.exp(q, s, {e}, ls)',f'Nt.State.exp(s, {e}, ls)',f'Cs.s.exp(q, s, {e}, ls)'
XS=('Ck.State.exps(q, s, es, ls)','Nt.State.exps(s, es, ls)','Cs.s.exps(q, s, es, ls)')
def arms(n,p):
    L=[]; r=lambda ls,s:R(n,'d',ls,s)
    L.append(('let{+e, +d}',mk('word',*E('e'),'w',r(N,'s'))[2]))
    a,b=R(n,'h1','ls','s'),R(n,'h2','ls','s')
    L.append(('if{+t, +x, +y, +h1, +h2}',f'if({ST}, z => {a[0]}, z => {b[0]}, z => {a[1]}, z => {b[1]}, h, h => {a[2]}, h => {b[2]})'))
    L.append(('cell{+t, +es, +d}',mk('words',*XS,'ws',mk('made','Ck.State.cell(q, s, t, ws)','Nt.State.cell(s, t, ws)','Cs.s.cell(q, s, t, ws)','w s2',r(N,'s2')))[2]))
    st=lambda x,y,u:mk('state',x,y,u,'s2',r('ls','s2'))
    L.append(('store{+a, +i, +e, +d}',mk('adr','Nt.Wd.plus(Ck.State.exp(q, s, a, ls), i)','Nt.Wd.plus(Nt.State.exp(s, a, ls), i)','Cs.s.adr(q, s, a, ls, i)','b',mk('word',*E('e'),'w',st('Ck.State.store(q, s, b, w)','Nt.State.store(s, b, w)','Cs.s.store(q, s, b, w)')))[2]))
    L.append(('set{+i, +e, +d}',mk('word',*E('e'),'w',r('ls','Nt.State.set(s, i, w)'))[2]))
    pl='Cs.place.un(Ck.State.exp(q, s, a, ls), Nt.State.exp(s, a, ls), Ck.State.exp(q, s, x, ls), Nt.State.exp(s, x, ls), Cs.s.exp(q, s, a, ls), Cs.s.exp(q, s, x, ls))'
    L.append(('put{+a, +x, +e, +d}',mk('place','Nt.Wd.place(Ck.State.exp(q, s, a, ls), Ck.State.exp(q, s, x, ls))','Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls))',pl,'p9',mk('byte',*E('e'),'b',st('Ck.State.put(q, s, p9, b)','Nt.State.put(s, p9, b)','Cs.s.put(q, s, p9, b)')))[2]))
    same=lambda f,x,v,r:(f'P.In.{f}({x}, {" => ".join(v.split())} => {r[0]})',f'P.In.{f}({x}, {" => ".join(v.split())} => {r[1]})',f'{f}.same({x}, {" => ".join(v.split())} => {r[0]}, {" => ".join(v.split())} => {r[1]}, h, {" => ".join("+"+z for z in v.split())} => h => {r[2]})')
    L.append(('grow{+e, +d}',mk('num',*E('e'),'k',same('made','Nt.State.grow(s, k)','w s2',r(N,'s2')))[2]))
    L.append(('flat_get{+e, +d}',mk('word','Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(q, s, e, ls))','Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls))','Cs.s.flat(q, s, e, ls)','w',r(N,'s'))[2]))
    L.append(('flat_set{+a, +e, +d}',mk('word',*E('e'),'w',st('Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(q, s, a, ls), w), s)','Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s)','Cs.s.set(q, s, a, ls, w)'))[2]))
    L.append(('flat_grow{+e, +d}',mk('num',*E('e'),'k',same('made','Nt.State.flat.grow(s, k)','w s2',r(N,'s2')))[2]))
    code='Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws))'
    FIX=lambda no:f'fix({ST}, {SE("a")}, w => {r(N,"s")[0]}, u => {no[0]}, w => {r(N,"s")[1]}, u => {no[1]}, h, +w => h => {r(N,"s")[2]}, h => {no[2]})'
    if not p:
        for c in('call{+f, +es, +d}','jump{+f, +es}','goto{+i, +es}','ret{+e}','trap{}'): L.append((c,'h'))
        L.append(('fix{+t, +x, +y, +a, +f, +es, +d}',FIX(('Empty','Empty','h'))))
    else:
        cl=called('q'); run=lambda k:mk(k,cl,'Nt.Ins.run(p, b, ws, s, fs)','Cs.call('+cl[len('Ck.Call.run('):-1]+', Cs.ins(q, p, b, ws, s, fs))','w s2',r(N,'s2')) if k=='then' else mk(k,'Ck.Ins.run(q, p, b, ws, s, fs)','Nt.Ins.run(p, b, ws, s, fs)','Cs.ins(q, p, b, ws, s, fs)','w s2',r(N,'s2'))
        XC=(code.replace('Nt.Fun.find','Ck.Plain.find'),code,'Cs.s.code(fs, Nt.Fn.rt{f}, List.length(&2, Nt.Wd, ws))')
        L.append(('call{+f, +es, +d}',mk('words',*XS,'ws',same('code',code,'b',run('then')))[2]))
        L.append(('fix{+t, +x, +y, +a, +f, +es, +d}',FIX(mk('words',*XS,'ws',mk('code',*XC,'b',run('need'))))))
        en=lambda f:(f'Pc.Enter(q, p, {f}, ws, s, fs, g, b => Pc.Passes(q, p, b, ws, s, fs, g))',f'P.Enter(p, {f}, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g))',f'enter(q, p, {f}, ws, s, fs, g, b => Pc.Passes(q, p, b, ws, s, fs, g), b => P.Passes(p, b, ws, s, fs, g), h, +b => h => plain(q, p, b, ws, s, fs, g, h))')
        L.append(('jump{+f, +es}',mk('words',*XS,'ws',en('f'))[2]))
        nmd=tuple(f'Sigma<&2, &2, Nt.Fn, f => P.And({{Nt.Wd.fn(x) == Some{{f}} : Maybe<&2, Nt.Fn>}}, {en("f")[j]})>' for j in(0,1))+('named(q, Nt.Wd.fn(x), p, ws, s, fs, g, b => Pc.Passes(q, p, b, ws, s, fs, g), b => P.Passes(p, b, ws, s, fs, g), h, +b => h => plain(q, p, b, ws, s, fs, g, h))',)
        L.append(('goto{+i, +es}',mk('words',*XS,'ws',mk('word',*E('i'),'x',nmd))[2]))
        L+= [('ret{+e}','h'),('trap{}','h')]
    return ''.join(f'    case {"1n+(+p)" if p else "0n"} Nt.Ins.{c}:\n      {t}\n' for c,t in L)
o.append('# FACT\ndef plain(+q: Ck.Rule, n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Pc.Passes(q, n, c, ls, s, fs, g)) -> P.Passes(n, c, ls, s, fs, g):\n  match n c:\n'+arms('0n',0)+arms('1n+p',1))
open('src/Compiler/Native/proofs/checked_pass.bend','w').write('\n'.join(o))
