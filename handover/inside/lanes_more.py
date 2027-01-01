# Makes lanes_more_run.bend and lanes_more_passes.bend from alone_more.bend: with more functions a run that keeps a rule is the same, when it does not go wrong
import re
P = 'src/Targets/Spirv/Build/proofs/'
t = open(P + 'alone_more.bend').read()
a = t.index('def ins(n: Nat')
b = t.index('# The turns\n')
ins = t[a:b].rstrip() + '\n'
for w in ['exps', 'exp', 'test', 'cell', 'store', 'put']:
    ins = ins.replace(f'Nt.State.{w}(s,', f'Ck.State.{w}(o9, s,')
ins = ins.replace('Nt.Ins.run(', 'Ck.Ins.run(o9, ')
ins = re.sub(r'(?<![\w.])ins\(', 'ins(o9, ', ins).replace('def ins(o9, n: Nat', 'def ins(+o9: Ck.Rule, n: Nat')
ins = re.sub(r'Nt\.Fun\.named\((fs|gs),', r'Ck.Plain.named(o9, \1,', ins)
ins = ins.replace('named(Nt.Wd.fn(x), fs, gs, m)', 'named(o9, Nt.Wd.fn(x), fs, gs, m)')
ins = ins.replace(': Fns()', ': Mr.Fns()').replace(': More(', ': Mr.More(').replace('-> Rel(', '-> Mr.Rel(')
out = []
call = False
for l in ins.split('\n'):
    if l.startswith('    case '):
        call = 'Nt.Ins.call{' in l
    if call and 'words(' in l:
        l = l.replace('Ck.Ins.run(o9, p, b, ws, s, fs)', 'Called(o9, f, p, b, ws, s, fs)').replace('Ck.Ins.run(o9, p, b, ws, s, gs)', 'Called(o9, f, p, b, ws, s, gs)')
        l = l.replace('ins(o9, p, b, ws, s, fs, gs, m)', 'called(o9, f, p, b, ws, s, fs, gs, m, +ws2 => +s0 => ins(o9, p, b, ws2, s0, fs, gs, m))')
        l = l.replace('ws => Nt.Res.code', '+ws => Nt.Res.code').replace(', b => Nt.Res.then', ', +b => Nt.Res.then')
    elif not call:
        l = re.sub(r'Nt\.Fun\.find\((fs|gs),', r'Ck.Plain.find(o9, \1,', l).replace('finds(fs, gs, m,', 'finds(o9, fs, gs, m,')
    out.append(l)
ins = '\n'.join(out)
for w in ['words', 'word', 'state', 'adr', 'place', 'byte', 'num', 'test', 'made', 'fix', 'then', 'need', 'code', 'goto']:
    ins = re.sub(r'(?<![\w.])' + w + r'\(', f'Mr.{w}(', ins)
ins = re.sub(r'finds\(fs, gs, m, Nt', 'Mr.finds(fs, gs, m, Nt', ins)
head = '''# A run that keeps a rule, with more functions
# ============================================
#
# As ./alone_more.bend, for the run of ../../../../Compiler/Native/proofs/checked.bend: where it does not go wrong with the functions fs, it is the same with more of them. Made by handover/inside/lanes_more.py

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./alone_more.bend as Mr

def Ws() -> Data:
  List<&2, Nt.Wd>

def MF() -> Data:
  Maybe<&2, Nt.Fun>

# A rule finds fewer functions
# ----------------------------

def picked(b: Bool, +x: MF(), +y: MF(), h: Mr.Finds(x, y)) -> Mr.Finds(Bool.pick(MF(), b, None{}, x), Bool.pick(MF(), b, None{}, y)):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      h

def finds(+o9: Ck.Rule, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), +f: Nt.Fn) -> Mr.Finds(Ck.Plain.find(o9, fs, f), Ck.Plain.find(o9, gs, f)):
  picked(Ck.Marked(o9, f), Nt.Fun.find(fs, f), Nt.Fun.find(gs, f), Mr.finds(fs, gs, m, f))

def named(+o9: Ck.Rule, f: Maybe<&2, Nt.Fn>, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs)) -> Mr.Finds(Ck.Plain.named(o9, fs, f), Ck.Plain.named(o9, gs, f)):
  match f:
    case Some{+g}:
      finds(o9, fs, gs, m, g)
    case None{}:
      Inl{{==}}

# A call of a marked function
# ---------------------------

def wrong.meets(r: Nt.Res, +r2: Nt.Res, +a2: Nt.Res, h: Mr.Rel(r, r2)) -> Mr.Rel(Ck.Meet(Nt.Res.wrong{}, r), Ck.Meet(a2, r2)):
  match r h:
    case Nt.Res.ret{_, Nt.State{_, _, _, _, _}} _:
      Unit{}
    case Nt.Res.trap{} _:
      Unit{}
    case Nt.Res.wrong{} _:
      Unit{}
    case Nt.Res.more{} e:
      %e : {Nt.Res.more{} == Ck.Meet(a2, _) : Nt.Res}
      meet.more(a2)

def meet.more(a: Nt.Res) -> {Nt.Res.more{} == Ck.Meet(a, Nt.Res.more{}) : Nt.Res}:
  match a:
    case Nt.Res.ret{_, _}:
      {==}
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def same.yes(r: Nt.Res) -> Mr.Rel(r, r):
  match r:
    case Nt.Res.ret{_, _}:
      {==}
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      {==}

def meets.wrong(a: Nt.Res, -r2: Nt.Res) -> Mr.Rel(Ck.Meet(a, Nt.Res.wrong{}), Ck.Meet(a, r2)):
  match a:
    case Nt.Res.ret{_, Nt.State{_, _, _, _, _}}:
      Unit{}
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      {==}

def meet.same(+a: Nt.Res, +r: Nt.Res, +r2: Nt.Res, h: Mr.Rel(r, r2)) -> Mr.Rel(Ck.Meet(a, r), Ck.Meet(a, r2)):
  Mr.both(r, r2, h, x => y => Mr.Rel(Ck.Meet(a, x), Ck.Meet(a, y)), y => meets.wrong(a, y), x => same.yes(Ck.Meet(a, x)))

def meet(a: Nt.Res, +a2: Nt.Res, +r: Nt.Res, +r2: Nt.Res, e: Mr.Rel(a, a2), h: Mr.Rel(r, r2)) -> Mr.Rel(Ck.Meet(a, r), Ck.Meet(a2, r2)):
  match a e:
    case Nt.Res.ret{+w, +s} e:
      %e : Mr.Rel(Ck.Meet(Nt.Res.ret{w, s}, r), Ck.Meet(_, r2))
      meet.same(Nt.Res.ret{w, s}, r, r2, h)
    case Nt.Res.trap{} e:
      %e : Mr.Rel(Ck.Meet(Nt.Res.trap{}, r), Ck.Meet(_, r2))
      meet.same(Nt.Res.trap{}, r, r2, h)
    case Nt.Res.wrong{} _:
      wrong.meets(r, r2, a2, h)
    case Nt.Res.more{} e:
      %e : Mr.Rel(Ck.Meet(Nt.Res.more{}, r), Ck.Meet(_, r2))
      meet.same(Nt.Res.more{}, r, r2, h)

def Called(+o9: Ck.Rule, +f: Nat, +p: Nat, +b: Nt.Ins, +ws: Ws(), +s: Nt.State, +fs: Mr.Fns()) -> Nt.Res:
  Ck.Call.run(o9, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o9, p, b, ws2, s0, fs))

MARK
def call.if(k: Bool, +o9: Ck.Rule, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +a: Nt.Res, +a2: Nt.Res, g: @+w: Ws() -> @+s: Nt.State -> Nt.Res, g2: @+w: Ws() -> @+s: Nt.State -> Nt.Res, e: Mr.Rel(a, a2), h: @+w: Ws() -> @+s: Nt.State -> Mr.Rel(g(w)(s), g2(w)(s))) -> Mr.Rel(Ck.Call.if(k, o9, f, ws, s, a, g), Ck.Call.if(k, o9, f, ws, s, a2, g2)):
  match k:
    case True{}:
      mark.run(Bm.Fn.entry(f, ws, s), Ck.Spots.ok(o9, Bm.Fn.writes(f, ws, s)), a, a2, g, g2, e, h)
    case False{}:
      h(ws)(s)

def called(+o9: Ck.Rule, +f: Nat, +p: Nat, +b: Nt.Ins, +ws: Ws(), +s: Nt.State, +fs: Mr.Fns(), +gs: Mr.Fns(), +m: Mr.More(fs, gs), h: @+w: Ws() -> @+s0: Nt.State -> Mr.Rel(Ck.Ins.run(o9, p, b, w, s0, fs), Ck.Ins.run(o9, p, b, w, s0, gs))) -> Mr.Rel(Called(o9, f, p, b, ws, s, fs), Called(o9, f, p, b, ws, s, gs)):
  call.if(Ck.Marked(o9, Nt.Fn.rt{f}), o9, Nt.Fn.rt{f}, ws, s, Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), +w => +s0 => Ck.Ins.run(o9, p, b, w, s0, fs), +w => +s0 => Ck.Ins.run(o9, p, b, w, s0, gs), Mr.ins(p, b, ws, s, fs, gs, m), h)

# The code
# --------

# LEMMA ins
'''
mark = '''def mark.ok(k: Bool, +a: Nt.Res, +a2: Nt.Res, +r: Nt.Res, +r2: Nt.Res, e: Mr.Rel(a, a2), h: Mr.Rel(r, r2)) -> Mr.Rel(Bool.pick(Nt.Res, k, Ck.Meet(a, r), Nt.Res.wrong{}), Bool.pick(Nt.Res, k, Ck.Meet(a2, r2), Nt.Res.wrong{})):
  match k:
    case True{}:
      meet(a, a2, r, r2, e, h)
    case False{}:
      Unit{}

def mark.run(w: Maybe<&2, Bm.Entry>, k: Bool, +a: Nt.Res, +a2: Nt.Res, +g: @+w: Ws() -> @+s: Nt.State -> Nt.Res, -g2: @+w: Ws() -> @+s: Nt.State -> Nt.Res, e: Mr.Rel(a, a2), h: @+w: Ws() -> @+s: Nt.State -> Mr.Rel(g(w)(s), g2(w)(s))) -> Mr.Rel(Ck.Mark.run(w, k, a, g), Ck.Mark.run(w, k, a2, g2)):
  match w:
    case Some{Bm.Entry{+ws, +s}}:
      mark.ok(k, a, a2, g(ws)(s), g2(ws)(s), e, h(ws)(s))
    case None{}:
      Unit{}
'''.replace('+g: @+w', 'g: @+w').replace('-g2: @+w', 'g2: @+w')
head = head.replace('MARK\n', mark + '\n')
bm = re.search(r'import (\S+) as Bm\n', open('src/Compiler/Native/proofs/checked.bend').read()).group(1)
bm = bm.replace('../../', '../../../../Compiler/', 1)
head = head.replace('import ../../../../Compiler/Runtime', f'import {bm} as Bm\nimport ../../../../Compiler/Runtime', 1)
# a def stands in front of those that use it
i, j, k = head.index('def wrong.meets'), head.index('def meet.more'), head.index('def same.yes')
head = head[:i] + head[j:k] + head[i:j] + head[k:]
open(P + 'lanes_more_run.bend', 'w').write(head + ins)
