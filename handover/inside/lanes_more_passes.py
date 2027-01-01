# Makes lanes_more_passes.bend: the way to the next function that keeps a rule (Passes), with more functions
P = 'src/Targets/Spirv/Build/proofs/'
WD, WS, ST, IN = 'Nt.Wd', 'Ws()', 'Nt.State', 'Nt.Ins'
o = ['''# The way to the next call, with more functions
# ==============================================
#
# Passes of ../../../../Compiler/Native/proofs/checked_passes.bend says that a run which keeps a rule comes to a function. With more functions (More of ./alone_more.bend) it comes there too: LEMMA passes. Made by handover/inside/lanes_more_passes.py

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as Ow
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ./alone_more.bend as Mr
import ./lanes_more_run.bend as Rn

def Ws() -> Data:
  List<&2, Nt.Wd>

def MI() -> Data:
  Maybe<&2, Nt.Ins>

def MF() -> Data:
  Maybe<&2, Nt.Fun>

# The parts of a way
# ------------------
''']
def some(name, mt, t, v='w'):
    o.append(f'''def {name}(w: {mt}, -f: {t} -> Data, -g: {t} -> Data, h: Ow.In.{name}(w, f), next: @+x: {t} -> f(x) -> g(x)) -> Ow.In.{name}(w, g):
  match w h:
    case Some{{+x}} h:
      next(x)(h)
    case None{{}} h:
      Empty.absurd(Empty, h)
''')
some('word', 'Maybe<&2, Nt.Wd>', WD)
some('words', 'Maybe<&2, List<&2, Nt.Wd>>', 'List<&2, Nt.Wd>')
some('state', 'Maybe<&2, Nt.State>', ST)
some('place', 'Maybe<&2, Nt.Place>', 'Nt.Place')
some('adr', 'Maybe<&2, Nat>', 'Nat')
o.append('''def made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, h: Ow.In.made(r, f), next: @+x: Nt.Wd -> @+s: Nt.State -> f(x)(s) -> g(x)(s)) -> Ow.In.made(r, g):
  match r h:
    case Nt.Made{+w, +s} h:
      next(w)(s)(h)
    case Nt.Made.wrong{} h:
      Empty.absurd(Empty, h)

def byte(+w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Data, -g: Word(8n) -> Data, h: Ow.In.byte(w, f), next: @+x: Word(8n) -> f(x) -> g(x)) -> Ow.In.byte(w, g):
  (+b, (a, i)) = h
  (b, (a, next(b)(i)))

def num(+w: Maybe<&2, Nt.Wd>, -f: Nat -> Data, -g: Nat -> Data, h: Ow.In.num(w, f), next: @+x: Nat -> f(x) -> g(x)) -> Ow.In.num(w, g):
  (+b, (a, i)) = h
  (b, (a, next(b)(i)))

def test(b: Maybe<&2, Bool>, -f: Unit -> Data, -g: Unit -> Data, -f2: Unit -> Data, -g2: Unit -> Data, h: Ow.In.if(b, f, g), k: f(Unit{}) -> f2(Unit{}), l: g(Unit{}) -> g2(Unit{})) -> Ow.In.if(b, f2, g2):
  match b h:
    case Some{True{}} h:
      k(h)
    case Some{False{}} h:
      l(h)
    case None{} h:
      Empty.absurd(Empty, h)

def fix(b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Data, -g: Unit -> Data, -f2: Nt.Wd -> Data, -g2: Unit -> Data, h: Ow.In.fix(b, w, f, g), k: @+x: Nt.Wd -> f(x) -> f2(x), l: g(Unit{}) -> g2(Unit{})) -> Ow.In.fix(b, w, f2, g2):
  match b h:
    case Some{True{}} h:
      word(w, f, f2, h, k)
    case Some{False{}} h:
      l(h)
    case None{} h:
      Empty.absurd(Empty, h)

# two runs where the first does not go wrong
def then(r: Nt.Res, +q: Nt.Res, -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, e: Mr.Rel(r, q), h: Ow.In.then(r, f), next: @+x: Nt.Wd -> @+s: Nt.State -> f(x)(s) -> g(x)(s)) -> Ow.In.then(q, g):
  match r e h:
    case Nt.Res.ret{+w, +s} e h:
      %e : Ow.In.then(_, g)
      next(w)(s)(h)
    case Nt.Res.trap{} _ h:
      Empty.absurd(Ow.In.then(q, g), h)
    case Nt.Res.wrong{} _ h:
      Empty.absurd(Ow.In.then(q, g), h)
    case Nt.Res.more{} _ h:
      Empty.absurd(Ow.In.then(q, g), h)

def need(+r: Nt.Res, +q: Nt.Res, -f: Nt.Wd -> Nt.State -> Data, -g: Nt.Wd -> Nt.State -> Data, e: Mr.Rel(r, q), h: Ow.In.need(r, f), next: @+x: Nt.Wd -> @+s: Nt.State -> f(x)(s) -> g(x)(s)) -> Ow.In.need(q, g):
  (+w, (+s, (+a, (b, i)))) = h
  (w, (s, (Equal.sym(Nt.Res, Nt.Res.ret{w, s}, q, (%a : Mr.Rel(_, q); e)), (b, next(w)(s)(i)))))

# the code that fs finds is that of gs
def code.at(d: MF(), +n: Nat, +c: Nt.Ins, +e: {Nt.Fun.code(d, n) == Some{c} : MI()}, +z: MF(), a: Mr.Finds(d, z)) -> {Nt.Fun.code(z, n) == Some{c} : MI()}:
  match a:
    case Inl{+x}:
      K.none.some(Nt.Ins, {Nt.Fun.code(z, n) == Some{c} : MI()}, c, (%x : {Nt.Fun.code(_, n) == Some{c} : MI()}; e))
    case Inr{+x}:
      %x : {Nt.Fun.code(_, n) == Some{c} : MI()}
      e

def code.of(w: MI(), +v: MI(), -f: Nt.Ins -> Data, -g: Nt.Ins -> Data, h: Ow.In.code(w, f), same: @+c: Nt.Ins -> {w == Some{c} : MI()} -> {v == Some{c} : MI()}, next: @+x: Nt.Ins -> f(x) -> g(x)) -> Ow.In.code(v, g):
  match w h same:
    case Some{+c} h same:
      %Equal.sym(MI(), v, Some{c}, same(c)({==})) : Ow.In.code(_, g)
      next(c)(h)
    case None{} h _:
      Empty.absurd(Ow.In.code(v, g), h)

def code(+d: MF(), +z: MF(), +n: Nat, -f: Nt.Ins -> Data, -g: Nt.Ins -> Data, +a: Mr.Finds(d, z), h: Ow.In.code(Nt.Fun.code(d, n), f), next: @+x: Nt.Ins -> f(x) -> g(x)) -> Ow.In.code(Nt.Fun.code(z, n), g):
  code.of(Nt.Fun.code(d, n), Nt.Fun.code(z, n), f, g, h, +c => e => code.at(d, n, c, e, z, a), next)

def enter.pick(b: Bool, -A: Data, -B: Data, -C: Data, h: Ow.Pick(b, A, B), next: B -> C) -> Ow.Pick(b, A, C):
  match b:
    case True{}:
      h
    case False{}:
      next(h)

def enter(+nr: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +g: Ow.Stop, -A: Nt.Ins -> Data, -B: Nt.Ins -> Data, h: Pc.Enter(nr, p, f, ws, s, fs, g, A), next: @+c: Nt.Ins -> A(c) -> B(c)) -> Pc.Enter(nr, p, f, ws, s, gs, g, B):
  (+c, (e, (+b, i))) = h
  (c, (code.at(Ck.Plain.find(nr, fs, f), List.length(&2, Nt.Wd, ws), c, e, Ck.Plain.find(nr, gs, f), Rn.finds(nr, fs, gs, m, f)), (b, enter.pick(b, {Ow.Stop{p, f, ws, s} == g : Ow.Stop}, A(c), B(c), i, next(c)))))

# The way
# -------

# LEMMA
def passes(+nr: Ck.Rule, n: Nat, c: Nt.Ins, +ls: Ws(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +g: Ow.Stop, h: Pc.Passes(nr, n, c, ls, s, fs, g)) -> Pc.Passes(nr, n, c, ls, s, gs, g):
  match n c:''')
ex = lambda e: f'Ck.State.exp(nr, s, {e}, ls)'
def PS(F, n='n0', d='d', ls='Nt.Wds.snoc(ls, w)', s='s'): return f'Pc.Passes(nr, {n}, {d}, {ls}, {s}, {F}, g)'
def GO(h, n='n0', d='d', ls='Nt.Wds.snoc(ls, w)', s='s'): return f'passes(nr, {n}, {d}, {ls}, {s}, fs, gs, m, g, {h})'
def one(k, x, v, T, rest, h):           # T(F): what is behind it, rest(h2): its proof
    l = '' if k != 'made' and k != 'then' and k != 'need' else ' => s2'
    return f'{k}({x}, {v}{l} => {T("fs")}, {v}{l} => {T("gs")}, {h}, +{v}{" => +s2" if l else ""} => {h}x => {rest(h + "x")})'
def case(c, b): o.append(f'    case {c}:\n      {b}')
def two(x, mk, a): # made in the scope of a
    T = lambda F: f'Ow.In.made({mk}, w => s2 => {PS(F, s="s2")})'
    return T, lambda h: one('made', mk, 'w', lambda F: PS(F, s='s2'), lambda k: GO(k, s='s2'), h)
def st(x, ls='ls'):
    T = lambda F: f'Ow.In.state({x}, s2 => {PS(F, ls="ls", s="s2")})'
    return T, lambda h: one('state', x, 's2', lambda F: PS(F, ls='ls', s='s2'), lambda k: GO(k, ls='ls', s='s2'), h)
case('+n0 Nt.Ins.let{+e, +d}', one('word', ex('e'), 'w', lambda F: PS(F), lambda k: GO(k), 'h'))
I = lambda F, v: f'u => {PS(F, d=v, ls="ls")}'
case('+n0 Nt.Ins.if{+o, +x, +y, +a, +b}', f'test(Ck.State.test(nr, s, o, x, y, ls), {I("fs","a")}, {I("fs","b")}, {I("gs","a")}, {I("gs","b")}, h, k => {GO("k", d="a", ls="ls")}, k => {GO("k", d="b", ls="ls")})')
T, R = two('', 'Ck.State.cell(nr, s, t, ws)', '')
case('+n0 Nt.Ins.cell{+t, +es, +d}', one('words', 'Ck.State.exps(nr, s, es, ls)', 'ws', T, R, 'h'))
T, R = st('Ck.State.store(nr, s, b, w)')
T2 = lambda F: f'Ow.In.word({ex("e")}, w => {T(F)})'
case('+n0 Nt.Ins.store{+a, +i, +e, +d}', one('adr', f'Nt.Wd.plus({ex("a")}, i)', 'b', T2, lambda h: one('word', ex('e'), 'w', T, R, h), 'h'))
case('+n0 Nt.Ins.set{+i, +e, +d}', one('word', ex('e'), 'w', lambda F: PS(F, ls='ls', s='Nt.State.set(s, i, w)'), lambda k: GO(k, ls='ls', s='Nt.State.set(s, i, w)'), 'h'))
T3, R3 = st('Ck.State.put(nr, s, q, b)')
T4 = lambda F: f'Ow.In.byte({ex("e")}, b => {T3(F)})'
case('+n0 Nt.Ins.put{+a, +x, +e, +d}', one('place', f'Nt.Wd.place({ex("a")}, {ex("x")})', 'q', T4, lambda h: one('byte', ex('e'), 'b', T3, R3, h), 'h'))
for nm in ('grow', 'flat.grow'):
    T5, R5 = two('', f'Nt.State.{nm}(s, k0)', '')
    case('+n0 Nt.Ins.%s{+e, +d}' % nm.replace('.', '_'), one('num', ex('e'), 'k0', T5, R5, 'h'))
case('+n0 Nt.Ins.flat_get{+e, +d}', one('word', f'Nt.Flat.get(Nt.State.flat(s), {ex("e")})', 'w', lambda F: PS(F), lambda k: GO(k), 'h'))
T6, R6 = st(f'Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), {ex("a")}, w), s)')
case('+n0 Nt.Ins.flat_set{+a, +e, +d}', one('word', ex('e'), 'w', T6, R6, 'h'))
case('0n Nt.Ins.call{_, _, _}', 'h')
L = 'List.length(&2, Nt.Wd, ws)'
B = lambda F, X, D='d': f'w => s2 => {PS(F, n="1n+p", s="s2")}'
Tc = lambda F: f'+b => Ow.In.then(Rn.Called(nr, f, p, b, ws, s, {F}), {B(F,0)})'
Tw = lambda F: f'Ow.In.code(Nt.Fun.code(Nt.Fun.find({F}, Nt.Fn.rt{{f}}), {L}), {Tc(F)})'
Rc = lambda h: (f'code(Nt.Fun.find(fs, Nt.Fn.rt{{f}}), Nt.Fun.find(gs, Nt.Fn.rt{{f}}), {L}, {Tc("fs")}, {Tc("gs")}, Mr.finds(fs, gs, m, Nt.Fn.rt{{f}}), {h}, +b => l => '
  f'then(Rn.Called(nr, f, p, b, ws, s, fs), Rn.Called(nr, f, p, b, ws, s, gs), {B("fs",0)}, {B("gs",0)}, Rn.called(nr, f, p, b, ws, s, fs, gs, m, +ws2 => +s0 => Rn.ins(nr, p, b, ws2, s0, fs, gs, m)), l, +w => +s2 => k => {GO("k", n="1n+p", s="s2")}))')
case('1n+(+p) Nt.Ins.call{+f, +es, +d}', one('words', 'Ck.State.exps(nr, s, es, ls)', 'ws', Tw, Rc, 'h').replace(', ws => Ow', ', +ws => Ow'))
TE = 'Ck.State.test(nr, s, o, x, y, ls), ' + ex('a')
case('0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}', f'fix({TE}, w => {PS("fs", n="0n")}, u => Empty, w => {PS("gs", n="0n")}, u => Empty, h, +w => k => {GO("k", n="0n")}, k => k)')
Tn = lambda F: f'b => Ow.In.need(Ck.Ins.run(nr, p, b, ws, s, {F}), {B(F,0)})'
Tm = lambda F: f'Ow.In.code(Nt.Fun.code(Ck.Plain.find(nr, {F}, Nt.Fn.rt{{f}}), {L}), {Tn(F)})'
Rm = lambda h: (f'code(Ck.Plain.find(nr, fs, Nt.Fn.rt{{f}}), Ck.Plain.find(nr, gs, Nt.Fn.rt{{f}}), {L}, {Tn("fs")}, {Tn("gs")}, Rn.finds(nr, fs, gs, m, Nt.Fn.rt{{f}}), {h}, +b => l => '
  f'need(Ck.Ins.run(nr, p, b, ws, s, fs), Ck.Ins.run(nr, p, b, ws, s, gs), {B("fs",0)}, {B("gs",0)}, Rn.ins(nr, p, b, ws, s, fs, gs, m), l, +w => +s2 => k => {GO("k", n="1n+p", s="s2")}))')
W = lambda F: f'u => Ow.In.words(Ck.State.exps(nr, s, es, ls), +ws => {Tm(F)})'
case('1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}', f'fix({TE}, w => {PS("fs", n="1n+p")}, {W("fs")}, w => {PS("gs", n="1n+p")}, {W("gs")}, h, +w => k => {GO("k", n="1n+p")}, j => ' + one('words', 'Ck.State.exps(nr, s, es, ls)', 'ws', Tm, Rm, 'j').replace(', ws => Ow', ', +ws => Ow') + ')')
case('0n Nt.Ins.jump{_, _}', 'h')
A = lambda F: f'b => {PS(F, n="p", d="b", ls="ws")}'
E = lambda F: f'Pc.Enter(nr, p, f, ws, s, {F}, g, {A(F)})'
RE = lambda h: f'enter(nr, p, f, ws, s, fs, gs, m, g, {A("fs")}, {A("gs")}, {h}, +b => k => {GO("k", n="p", d="b", ls="ws")})'
case('1n+(+p) Nt.Ins.jump{+f, +es}', one('words', 'Ck.State.exps(nr, s, es, ls)', 'ws', E, RE, 'h'))
case('0n Nt.Ins.goto{_, _}', 'h')
S = lambda F: f'Sigma<&2, &2, Nt.Fn, f => Ow.And({{Nt.Wd.fn(x) == Some{{f}} : Maybe<&2, Nt.Fn>}}, {E(F)})>'
G = lambda F: f'Ow.In.word({ex("i")}, x => {S(F)})'
case('1n+(+p) Nt.Ins.goto{+i, +es}', one('words', 'Ck.State.exps(nr, s, es, ls)', 'ws', G, lambda h: one('word', ex('i'), 'x', S, lambda k: f'named(nr, p, x, ws, s, fs, gs, m, g, {A("fs")}, {A("gs")}, {k}, +b => k => {GO("k", n="p", d="b", ls="ws")})', h), 'h').replace(', ws => Ow', ', +ws => Ow'))
for n in ('0n', '1n+_'):
    case(n + ' Nt.Ins.ret{_}', 'h')
    case(n + ' Nt.Ins.trap{}', 'h')
t = '\n'.join(o) + '\n'
nm = '''def named(+nr: Ck.Rule, +p: Nat, +x: Nt.Wd, +ws: Ws(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +g: Ow.Stop, -A: Nt.Ins -> Data, -B: Nt.Ins -> Data, h: Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, fs, g, A))>, next: @+c: Nt.Ins -> A(c) -> B(c)) -> Sigma<&2, &2, Nt.Fn, f => Ow.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Pc.Enter(nr, p, f, ws, s, gs, g, B))>:
  (+f, (e, i)) = h
  (f, (e, enter(nr, p, f, ws, s, fs, gs, m, g, A, B, i, next)))

'''
t = t.replace('# The way\n# -------\n', nm + '# The way\n# -------\n', 1)
open(P + 'lanes_more_passes.bend', 'w').write(t)
