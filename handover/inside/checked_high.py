# makes src/Compiler/Runtime/proofs/checked_high.bend. Run it from the root of the repo: python3 handover/inside/checked_high.py
import re,sys
sys.dont_write_bytecode=True
from ck import called
IM=open('src/Compiler/Native/impl.bend').read()
wd=[(m[1],m[2].count(':')) for m in re.finditer(r'(?m)^  (Wd\.\w+)\{(.*)\}$',IM[IM.index('type Wd is'):IM.index('def Wd.is_data')])]
def pats(k): return '{'+', '.join(['_']*k)+'}'
MW='Maybe<&2, Nt.Wd>'
VS='+lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +forks: Maybe<&2, List<&2, Nat>>, +p: Nat, +n9: Nat'
V='lo, seen, off, shut, forks, p, n9'
O='Ck.Rule{lo, seen, off, shut, forks}'; H=f'High({V})'
o=[f'''# A checked run in a memory of p pages touches no word behind them
# ===============================================================
#
# When a memory has at most p pages, and may get no more, a run of ../../Native/proofs/checked.bend is the same with a rule that forbids the n9 words from the end of the p pages on (High). FACT ins. Made by handover/inside/checked_high.py

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ./gc_spec.bend as Sp
import ./gc_lin.bend as L
import ../../Native/proofs/same_res.bend as Sm
import ./bulk_mark.bend as Bm
import ./bulk_kept.bend as Bk

def End(+p: Nat) -> Nat:
  Nat.mul(p, Nt.Page.words())

def High({VS}) -> Ck.Rule:
  Ck.Rule{{lo, seen, Con{{Ck.Span{{End(p), n9}}, off}}, shut, forks}}

# the memory has at most p pages, now and later
def Fit(+p: Nat, s: Nt.State) -> Data:
  match s:
    case Nt.State{{_, _, +pages, +max, _}}:
      Sp.And(Sp.Le(pages, p), Sp.Le(max, p))

def Fitted(+p: Nat, r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{{_, +u}}:
      Fit(p, u)
    case _:
      Unit

def Fitted.state(+p: Nat, r: Maybe<&2, Nt.State>) -> Data:
  match r:
    case Some{{+u}}:
      Fit(p, u)
    case None{{}}:
      Unit

def Fitted.made(+p: Nat, r: Nt.Made) -> Data:
  match r:
    case Nt.Made{{_, +u}}:
      Fit(p, u)
    case Nt.Made.wrong{{}}:
      Unit

def Both(+p: Nat, +r: Nt.Res, +q: Nt.Res) -> Data:
  Sp.And({{r == q : Nt.Res}}, Fitted(p, r))

# A word before the end
# ---------------------

def and.fst(a: Bool, +b: Bool, h: {{(a && b) == True{{}} : Bool}}) -> {{a == True{{}} : Bool}}:
  match a:
    case True{{}}:
      {{==}}
    case False{{}}:
      h

def and.snd(a: Bool, +b: Bool, h: {{(a && b) == True{{}} : Bool}}) -> {{b == True{{}} : Bool}}:
  match a:
    case True{{}}:
      h
    case False{{}}:
      K.ff({{b == True{{}} : Bool}}, h)

def mul.le(a: Nat, b: Nat, +k: Nat, h: Sp.Le(a, b)) -> Sp.Le(Nat.mul(a, k), Nat.mul(b, k)):
  L.le.mul(a, b, k, h)

def le.no(x: Nat, b: Nat, h: Sp.Le(1n+x, b)) -> {{Nat.is_le(b, x) == False{{}} : Bool}}:
  match x b h:
    case _ 0n h0:
      K.ff({{Nat.is_le(0n, 0n) == False{{}} : Bool}}, h0)
    case 0n 1n+_ _:
      {{==}}
    case 1n+q 1n+c h0:
      le.no(q, c, h0)

# the new place does not have x
def out({VS}, +x: Nat, +h: Sp.Le(1n+x, End(p))) -> {{Ck.In(off, x) == Ck.In(Con{{Ck.Span{{End(p), n9}}, off}}, x) : Bool}}:
  %Equal.sym(Bool, Nat.is_le(End(p), x), False{{}}, le.no(x, End(p), h)) : {{Ck.In(off, x) == ((_ && Nat.is_lt(x, Nat.add(n9, End(p)))) || Ck.In(off, x)) : Bool}}
  {{==}}

def may({VS}, +x: Nat, +h: Sp.Le(1n+x, End(p))) -> {{Ck.Ok({O}, x) == Ck.Ok({H}, x) : Bool}}:
  %out({V}, x, h) : {{Ck.Ok({O}, x) == ((Nat.is_le(lo, x) && Bool.not(_)) || Ck.In(seen, x)) : Bool}}
  {{==}}

def put({VS}, +x: Nat, +h: Sp.Le(1n+x, End(p))) -> {{Ck.Put.ok({O}, x) == Ck.Put.ok({H}, x) : Bool}}:
  %out({V}, x, h) : {{Ck.Put.ok({O}, x) == (Nat.is_le(lo, x) && (Bool.not(_) && Bool.not(Ck.In(shut, x)))) : Bool}}
  {{==}}

def puts({VS}, +a: Nat, n: Nat, +h: Sp.Le(Nat.add(n, a), End(p))) -> {{Ck.Puts.ok({O}, a, n) == Ck.Puts.ok({H}, a, n) : Bool}}:
  match n:
    case 0n:
      {{==}}
    case 1n++q:
      %put({V}, Nat.add(q, a), h) : {{Ck.Puts.ok({O}, a, 1n+q) == (_ && Ck.Puts.ok({H}, a, q)) : Bool}}
      %puts({V}, a, q, K.le.trans(Nat.add(q, a), 1n+Nat.add(q, a), End(p), K.le.succ(Nat.add(q, a), Nat.add(q, a), K.le.refl(Nat.add(q, a))), h)) : {{Ck.Puts.ok({O}, a, 1n+q) == (Ck.Put.ok({O}, Nat.add(q, a)) && _) : Bool}}
      {{==}}

# Expressions
# -----------

def none(b: Bool, c: Bool, -A: Data) -> {{Bool.pick(Maybe<&2, A>, b, None{{}}, None{{}}) == Bool.pick(Maybe<&2, A>, c, None{{}}, None{{}}) : Maybe<&2, A>}}:
  match b c:
    case True{{}} True{{}}:
      {{==}}
    case True{{}} False{{}}:
      {{==}}
    case False{{}} True{{}}:
      {{==}}
    case False{{}} False{{}}:
      {{==}}

def load.if(b: Bool, {VS}, +m: Ck.Words(), +pages: Nat, +x: Nat, +fit: Sp.Le(pages, p), +e: {{Nt.Mem.has(x, pages) == b : Bool}}) ->
  {{Bool.pick({MW}, Ck.Ok({O}, x), Nt.Mem.load.if(b, m, x), None{{}}) == Bool.pick({MW}, Ck.Ok({H}, x), Nt.Mem.load.if(b, m, x), None{{}}) : {MW}}}:
  match b:
    case True{{}}:
      %may({V}, x, K.le.trans(1n+x, Nat.mul(pages, Nt.Page.words()), End(p), K.lt.le(x, Nat.mul(pages, Nt.Page.words()), e), mul.le(pages, p, Nt.Page.words(), fit))) : {{Bool.pick({MW}, Ck.Ok({O}, x), Nt.Mem.load.if(True{{}}, m, x), None{{}}) == Bool.pick({MW}, _, Nt.Mem.load.if(True{{}}, m, x), None{{}}) : {MW}}}
      {{==}}
    case False{{}}:
      none(Ck.Ok({O}, x), Ck.Ok({H}, x), Nt.Wd)

def load({VS}, +m: Ck.Words(), +pages: Nat, w: Nt.Wd, +i: Nat, +fit: Sp.Le(pages, p)) -> {{Ck.Mem.load({O}, m, pages, w, i) == Ck.Mem.load({H}, m, pages, w, i) : {MW}}}:
  match w:
    case Nt.Wd.ptr{{+t, +d, +a, +u}}:
      load.if(Nt.Mem.has(Nat.add(i, a), pages), {V}, m, pages, Nat.add(i, a), fit, {{==}})
    case Nt.Wd.adr{{+a}}:
      load.if(Nt.Mem.has(Nat.add(i, a), pages), {V}, m, pages, Nat.add(i, a), fit, {{==}})
''' + ''.join(f'    case Nt.{c}{pats(k)}:\n      none(Ck.Ok({O}, 0n), Ck.Ok({H}, 0n), Nt.Wd)\n' for c,k in wd if c not in('Wd.ptr','Wd.adr'))+f'''
def byte({VS}, +m: Ck.Words(), +pages: Nat, q: Nt.Place, +fit: Sp.Le(pages, p)) -> {{Ck.Mem.byte({O}, m, pages, q) == Ck.Mem.byte({H}, m, pages, q) : {MW}}}:
  match q:
    case Nt.Place{{+a, +i}}:
      Equal.cong({MW}, {MW}, w => Nt.Raw.get(w, i), Ck.Mem.load({O}, m, pages, Nt.Wd.adr{{a}}, 0n), Ck.Mem.load({H}, m, pages, Nt.Wd.adr{{a}}, 0n), load({V}, m, pages, Nt.Wd.adr{{a}}, 0n, fit))

def load.of({VS}, +m: Ck.Words(), +pages: Nat, w: {MW}, +i: Nat, +fit: Sp.Le(pages, p)) -> {{Ck.Exp.load.run({O}, m, pages, w, i) == Ck.Exp.load.run({H}, m, pages, w, i) : {MW}}}:
  match w:
    case Some{{+x}}:
      load({V}, m, pages, x, i, fit)
    case None{{}}:
      {{==}}

def field.if({VS}, ok: Bool, +m: Ck.Words(), +pages: Nat, w: Nt.Wd, +i: Nat, +fit: Sp.Le(pages, p)) -> {{Ck.Exp.field.if({O}, ok, m, pages, w, i) == Ck.Exp.field.if({H}, ok, m, pages, w, i) : {MW}}}:
  match ok w:
    case False{{}} _:
      {{==}}
    case True{{}} Nt.Wd.ptr{{+t, +d, +a, +u}}:
      load({V}, m, pages, Nt.Wd.ptr{{t, d, a, u}}, i, fit)
'''+''.join(f'    case True{{}} Nt.{c}{pats(k)}:\n      {{==}}\n' for c,k in wd if c!='Wd.ptr')+f'''
def field.of({VS}, +m: Ck.Words(), +pages: Nat, +k: List<&2, Word(8n)>, w: {MW}, +i: Nat, +fit: Sp.Le(pages, p)) -> {{Ck.Exp.field.run({O}, m, pages, k, w, i) == Ck.Exp.field.run({H}, m, pages, k, w, i) : {MW}}}:
  match w:
    case Some{{+x}}:
      field.if({V}, Nt.Label.is(Nt.Wd.label(x), k) && Nat.is_lt(i, Nt.Wd.count(x)), m, pages, x, i, fit)
    case None{{}}:
      {{==}}

def byte.at({VS}, +m: Ck.Words(), +pages: Nat, +b: Nat, y: Nt.Wd, +fit: Sp.Le(pages, p)) -> {{Ck.Exp.byte.run({O}, m, pages, Some{{Nt.Wd.adr{{b}}}}, Some{{y}}) == Ck.Exp.byte.run({H}, m, pages, Some{{Nt.Wd.adr{{b}}}}, Some{{y}}) : {MW}}}:
  match y:
    case Nt.Wd.num{{+n}}:
      byte({V}, m, pages, Nt.Place.of(n, b), fit)
'''+''.join(f'    case Nt.{c}{pats(k)}:\n      {{==}}\n' for c,k in wd if c!='Wd.num')+f'''
def byte.in({VS}, +m: Ck.Words(), +pages: Nat, x: Nt.Wd, +y: Nt.Wd, +fit: Sp.Le(pages, p)) -> {{Ck.Exp.byte.run({O}, m, pages, Some{{x}}, Some{{y}}) == Ck.Exp.byte.run({H}, m, pages, Some{{x}}, Some{{y}}) : {MW}}}:
  match x:
    case Nt.Wd.adr{{+b}}:
      byte.at({V}, m, pages, b, y, fit)
'''+''.join(f'    case Nt.{c}{pats(k)}:\n      {{==}}\n' for c,k in wd if c!='Wd.adr')+f'''
def byte.none({VS}, +m: Ck.Words(), +pages: Nat, x: Nt.Wd) -> {{Ck.Exp.byte.run({O}, m, pages, Some{{x}}, None{{}}) == Ck.Exp.byte.run({H}, m, pages, Some{{x}}, None{{}}) : {MW}}}:
  match x:
'''+''.join(f'    case Nt.{c}{pats(k)}:\n      {{==}}\n' for c,k in wd)+f'''
def byte.of({VS}, +m: Ck.Words(), +pages: Nat, x: {MW}, y: {MW}, +fit: Sp.Le(pages, p)) -> {{Ck.Exp.byte.run({O}, m, pages, x, y) == Ck.Exp.byte.run({H}, m, pages, x, y) : {MW}}}:
  match x y:
    case Some{{+a}} Some{{+b}}:
      byte.in({V}, m, pages, a, b, fit)
    case Some{{+a}} None{{}}:
      byte.none({V}, m, pages, a)
    case None{{}} Some{{_}}:
      {{==}}
    case None{{}} None{{}}:
      {{==}}
''']
X=lambda e,r:f'Ck.Exp.run({r}, {e}, ls, m, gs, pages)'
def rw(goal,es):
    # the goal has the terms of H; each is turned to that of O. goal: a function of the list of terms
    out=''; hs=[X(e,H) for e in es]
    for k,e in enumerate(es):
        cur=[X(d,O) for d in es[:k]]+['_']+hs[k+1:]
        out+=f'      %exp({V}, {e}, ls, m, gs, pages, fit) : {goal(cur)}\n'
    return out
def case(pat,es,fO,fH,last='{==}'):
    # {fO(terms of O) == fH(terms)}
    l=fO([X(e,O) for e in es])
    return f'    case Nt.Exp.{pat}:\n'+rw(lambda ts:f'{{{l} == {fH(ts)} : {MW}}}',es)+f'      {last}\n'
s=f'# FACT\ndef exp({VS}, e: Nt.Exp, +ls: Ck.Words(), +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +fit: Sp.Le(pages, p)) -> {{Ck.Exp.run({O}, e, ls, m, gs, pages) == Ck.Exp.run({H}, e, ls, m, gs, pages) : {MW}}}:\n  match e:\n'
for c in('loc','imm','reg'): s+=f'    case Nt.Exp.{c}{{_}}:\n      {{==}}\n'
s+=case('load{+x, +i}',['x'],lambda t:f'Ck.Exp.load.run({O}, m, pages, {t[0]}, i)',lambda t:f'Ck.Exp.load.run({H}, m, pages, {t[0]}, i)',f'load.of({V}, m, pages, {X("x",O)}, i, fit)')
s+=case('field{+k, +x, +i}',['x'],lambda t:f'Ck.Exp.field.run({O}, m, pages, k, {t[0]}, i)',lambda t:f'Ck.Exp.field.run({H}, m, pages, k, {t[0]}, i)',f'field.of({V}, m, pages, k, {X("x",O)}, i, fit)')
s+=case('byte{+x, +y}',['x','y'],lambda t:f'Ck.Exp.byte.run({O}, m, pages, {t[0]}, {t[1]})',lambda t:f'Ck.Exp.byte.run({H}, m, pages, {t[0]}, {t[1]})',f'byte.of({V}, m, pages, {X("x",O)}, {X("y",O)}, fit)')
g=lambda t:f'Nt.Exp.op.run(q, {t[0]}, {t[1]})'; s+=case('op{+q, +x, +y}',['x','y'],g,g)
g=lambda t:f'Nt.Exp.if.run(Nt.Exp.test.run(q, {t[0]}, {t[1]}), {t[2]}, {t[3]})'; s+=case('if{+q, +x, +y, +a, +b}',['x','y','a','b'],g,g)
o.append(s)
XS=lambda r:f'Ck.Exp.runs({r}, rest, ls, m, gs, pages)'
WS='Maybe<&2, List<&2, Nt.Wd>>'
o.append(f'''def exps({VS}, es: List<&2, Nt.Exp>, +ls: Ck.Words(), +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +fit: Sp.Le(pages, p)) -> {{Ck.Exp.runs({O}, es, ls, m, gs, pages) == Ck.Exp.runs({H}, es, ls, m, gs, pages) : {WS}}}:
  match es:
    case Nil{{}}:
      {{==}}
    case Con{{+e, +rest}}:
      %exp({V}, e, ls, m, gs, pages, fit) : {{Nt.Wds.cons({X("e",O)}, {XS(O)}) == Nt.Wds.cons(_, {XS(H)}) : {WS}}}
      %exps({V}, rest, ls, m, gs, pages, fit) : {{Nt.Wds.cons({X("e",O)}, {XS(O)}) == Nt.Wds.cons({X("e",O)}, _) : {WS}}}
      {{==}}

def s.exp({VS}, s: Nt.State, +e: Nt.Exp, +ls: Ck.Words(), fit: Fit(p, s)) -> {{Ck.State.exp({O}, s, e, ls) == Ck.State.exp({H}, s, e, ls) : {MW}}}:
  match s fit:
    case Nt.State{{+m, +gs, +pages, _, _}} Tuple{{f, _}}:
      exp({V}, e, ls, m, gs, pages, f)

def s.exps({VS}, s: Nt.State, +es: List<&2, Nt.Exp>, +ls: Ck.Words(), fit: Fit(p, s)) -> {{Ck.State.exps({O}, s, es, ls) == Ck.State.exps({H}, s, es, ls) : {WS}}}:
  match s fit:
    case Nt.State{{+m, +gs, +pages, _, _}} Tuple{{f, _}}:
      exps({V}, es, ls, m, gs, pages, f)

def s.test({VS}, +s: Nt.State, +t: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ls: Ck.Words(), +fit: Fit(p, s)) -> {{Ck.State.test({O}, s, t, x, y, ls) == Ck.State.test({H}, s, t, x, y, ls) : Maybe<&2, Bool>}}:
  %s.exp({V}, s, x, ls, fit) : {{Ck.State.test({O}, s, t, x, y, ls) == Nt.Exp.test.run(t, _, Ck.State.exp({H}, s, y, ls)) : Maybe<&2, Bool>}}
  %s.exp({V}, s, y, ls, fit) : {{Ck.State.test({O}, s, t, x, y, ls) == Nt.Exp.test.run(t, Ck.State.exp({O}, s, x, ls), _) : Maybe<&2, Bool>}}
  {{==}}

# Stores and cells
# ----------------

def BothS(+p: Nat, +r: Maybe<&2, Nt.State>, +q: Maybe<&2, Nt.State>) -> Data:
  Sp.And({{r == q : Maybe<&2, Nt.State>}}, Fitted.state(p, r))

def BothM(+p: Nat, +r: Nt.Made, +q: Nt.Made) -> Data:
  Sp.And({{r == q : Nt.Made}}, Fitted.made(p, r))

def pick.state(b: Bool, +p: Nat, +r: Maybe<&2, Nt.State>, f: Fitted.state(p, r)) -> Fitted.state(p, Bool.pick(Maybe<&2, Nt.State>, b, r, None{{}})):
  match b:
    case True{{}}:
      f
    case False{{}}:
      Unit{{}}

def pick.made(b: Bool, +p: Nat, +r: Nt.Made, f: Fitted.made(p, r)) -> Fitted.made(p, Bool.pick(Nt.Made, b, r, Nt.Made.wrong{{}})):
  match b:
    case True{{}}:
      f
    case False{{}}:
      Unit{{}}

def store.if(ok: Bool, {VS}, +a: Nat, +w: Nt.Wd, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Sp.Le(pages, p), +g: Sp.Le(max, p), +e: {{(Nt.Mem.has(a, pages) && Bool.not(Nat.is_eq(a, Nt.Flat.at()))) == ok : Bool}}) ->
  BothS(p, Bool.pick(Maybe<&2, Nt.State>, Ck.Put.ok({O}, a), Nt.State.store.if(ok, a, w, m, gs, pages, max, oks), None{{}}), Bool.pick(Maybe<&2, Nt.State>, Ck.Put.ok({H}, a), Nt.State.store.if(ok, a, w, m, gs, pages, max, oks), None{{}})):
  match ok:
    case True{{}}:
      +lt = K.le.trans(1n+a, Nat.mul(pages, Nt.Page.words()), End(p), K.lt.le(a, Nat.mul(pages, Nt.Page.words()), and.fst(Nt.Mem.has(a, pages), Bool.not(Nat.is_eq(a, Nt.Flat.at())), e)), mul.le(pages, p, Nt.Page.words(), f))
      +s2 = {{Some{{Nt.State{{Nt.Wds.set(m, a, w), gs, pages, max, oks}}}} : Maybe<&2, Nt.State>}}
      ((%put({V}, a, lt) : {{Bool.pick(Maybe<&2, Nt.State>, Ck.Put.ok({O}, a), s2, None{{}}) == Bool.pick(Maybe<&2, Nt.State>, _, s2, None{{}}) : Maybe<&2, Nt.State>}}; {{==}}), pick.state(Ck.Put.ok({O}, a), p, s2, (f, g)))
    case False{{}}:
      (none(Ck.Put.ok({O}, a), Ck.Put.ok({H}, a), Nt.State), pick.state(Ck.Put.ok({O}, a), p, None{{}}, Unit{{}}))

def store({VS}, s: Nt.State, +a: Nat, +w: Nt.Wd, fit: Fit(p, s)) -> BothS(p, Ck.State.store({O}, s, a, w), Ck.State.store({H}, s, a, w)):
  match s fit:
    case Nt.State{{+m, +gs, +pages, +max, +oks}} Tuple{{+f, +g}}:
      store.if(Nt.Mem.has(a, pages) && Bool.not(Nat.is_eq(a, Nt.Flat.at())), {V}, a, w, m, gs, pages, max, oks, f, g, {{==}})

def put.of({VS}, w: {MW}, +s: Nt.State, +a: Nat, +fit: Fit(p, s)) -> BothS(p, Ck.State.put.of({O}, w, s, a), Ck.State.put.of({H}, w, s, a)):
  match w:
    case Some{{+x}}:
      store({V}, s, a, x, fit)
    case None{{}}:
      ({{==}}, Unit{{}})

def s.put({VS}, +s: Nt.State, q: Nt.Place, +b: Word(8n), +fit: Fit(p, s)) -> BothS(p, Ck.State.put({O}, s, q, b), Ck.State.put({H}, s, q, b)):
  match q:
    case Nt.Place{{+a, +i}}:
      put.of({V}, Nt.Raw.put(i, Nt.State.get(s, a), b), s, a, fit)

def fork(forks: Maybe<&2, List<&2, Nat>>, +lo: Nat, +seen: Ck.Spans(), +off: Ck.Spans(), +shut: Ck.Spans(), +p: Nat, +n9: Nat, t: Nt.Cell, +a: Nat) -> {{Ck.Fork.ok({O}, t, a) == Ck.Fork.ok({H}, t, a) : Bool}}:
  match forks t:
    case None{{}} _:
      {{==}}
    case Some{{_}} Nt.Cell.frame{{}}:
      {{==}}
    case Some{{_}} Nt.Cell.ctor{{_, _}}:
      {{==}}
FORKCASES
def wrong(b: Bool, c: Bool) -> {{Bool.pick(Nt.Made, b, Nt.Made.wrong{{}}, Nt.Made.wrong{{}}) == Bool.pick(Nt.Made, c, Nt.Made.wrong{{}}, Nt.Made.wrong{{}}) : Nt.Made}}:
  match b c:
    case True{{}} True{{}}:
      {{==}}
    case True{{}} False{{}}:
      {{==}}
    case False{{}} True{{}}:
      {{==}}
    case False{{}} False{{}}:
      {{==}}

def wrong.fit(b: Bool, +p: Nat) -> Fitted.made(p, Bool.pick(Nt.Made, b, Nt.Made.wrong{{}}, Nt.Made.wrong{{}})):
  match b:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      Unit{{}}

def cell.if(ok: Bool, {VS}, +t: Nt.Cell, +ws: Ck.Words(), +h: Nat, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Sp.Le(pages, p), +g: Sp.Le(max, p),
  +e: {{((Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(List.length(&2, Nt.Wd, ws), h), Nat.mul(pages, Nt.Page.words()))) && Nt.Cell.fits(t, List.length(&2, Nt.Wd, ws), ws)) == ok : Bool}}) ->
  BothM(p, Bool.pick(Nt.Made, Ck.Cell.ok({O}, t, h, List.length(&2, Nt.Wd, ws)), Nt.State.cell.if(ok, t, ws, h, m, gs, pages, max, oks), Nt.Made.wrong{{}}), Bool.pick(Nt.Made, Ck.Cell.ok({H}, t, h, List.length(&2, Nt.Wd, ws)), Nt.State.cell.if(ok, t, ws, h, m, gs, pages, max, oks), Nt.Made.wrong{{}})):
  match ok:
    case True{{}}:
      +n = List.length(&2, Nt.Wd, ws)
      +A = Nat.is_lt(Nt.Flat.at(), h)
      +B = Nat.is_le(Nat.add(n, h), Nat.mul(pages, Nt.Page.words()))
      +le = K.le.trans(Nat.add(n, h), Nat.mul(pages, Nt.Page.words()), End(p), and.snd(A, B, and.fst(A && B, Nt.Cell.fits(t, n, ws), e)), mul.le(pages, p, Nt.Page.words(), f))
      +u = Nt.State.cell.if(True{{}}, t, ws, h, m, gs, pages, max, oks)
      ((%fork(forks, lo, seen, off, shut, p, n9, t, h) : {{Bool.pick(Nt.Made, Ck.Cell.ok({O}, t, h, n), u, Nt.Made.wrong{{}}) == Bool.pick(Nt.Made, _ && Ck.Puts.ok({H}, h, n), u, Nt.Made.wrong{{}}) : Nt.Made}};
        %puts({V}, h, n, le) : {{Bool.pick(Nt.Made, Ck.Cell.ok({O}, t, h, n), u, Nt.Made.wrong{{}}) == Bool.pick(Nt.Made, Ck.Fork.ok({O}, t, h) && _, u, Nt.Made.wrong{{}}) : Nt.Made}}; {{==}}), pick.made(Ck.Cell.ok({O}, t, h, n), p, u, (f, g)))
    case False{{}}:
      (wrong(Ck.Cell.ok({O}, t, h, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok({H}, t, h, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok({O}, t, h, List.length(&2, Nt.Wd, ws)), p))

def cell({VS}, s: Nt.State, +t: Nt.Cell, +ws: Ck.Words(), fit: Fit(p, s)) -> BothM(p, Ck.State.cell({O}, s, t, ws), Ck.State.cell({H}, s, t, ws)):
  match s fit:
    case Nt.State{{+m, Con{{Nt.Wd.adr{{+h}}, +gs}}, +pages, +max, +oks}} Tuple{{+f, +g}}:
      +n = List.length(&2, Nt.Wd, ws)
      cell.if(Nat.is_lt(Nt.Flat.at(), h) && Nat.is_le(Nat.add(n, h), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, n, ws), {V}, t, ws, h, m, gs, pages, max, oks, f, g, {{==}})
    case Nt.State{{_, Nil{{}}, _, _, _}} _:
      (wrong(Ck.Cell.ok({O}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok({H}, t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok({O}, t, 0n, List.length(&2, Nt.Wd, ws)), p))
'''+''.join(f'    case Nt.State{{_, Con{{Nt.{c}{pats(k)}, _}}, _, _, _}} _:\n      (wrong(Ck.Cell.ok({O}, t, 0n, List.length(&2, Nt.Wd, ws)), Ck.Cell.ok({H}, t, 0n, List.length(&2, Nt.Wd, ws))), wrong.fit(Ck.Cell.ok({O}, t, 0n, List.length(&2, Nt.Wd, ws)), p))\n' for c,k in wd if c!='Wd.adr')+f'''
def set(s: Nt.State, +p: Nat, +i: Nat, +w: Nt.Wd, fit: Fit(p, s)) -> Fit(p, Nt.State.set(s, i, w)):
  match s:
    case Nt.State{{_, _, _, _, _}}:
      fit

def grow.ok(ok: Bool, +p: Nat, +n: Nat, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +f: Sp.Le(pages, p), +g: Sp.Le(max, p), +le: Sp.Le(Nat.add(n, pages), max)) -> Fitted.made(p, Nt.State.grow.ok(ok, n, m, gs, pages, max, oks)):
  match ok:
    case True{{}}:
      (K.le.trans(Nat.add(n, pages), max, p, le, g), g)
    case False{{}}:
      (f, g)

def grow.if(in: Bool, +p: Nat, +n: Nat, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, oks: List<&2, Bool>, +f: Sp.Le(pages, p), +g: Sp.Le(max, p), +e: {{Nat.is_le(Nat.add(n, pages), max) == in : Bool}}) -> Fitted.made(p, Nt.State.grow.if(in, n, m, gs, pages, max, oks)):
  match in oks:
    case True{{}} Con{{ok, +rest}}:
      grow.ok(ok, p, n, m, gs, pages, max, rest, f, g, e)
    case True{{}} Nil{{}}:
      grow.ok(True{{}}, p, n, m, gs, pages, max, Nil{{}}, f, g, e)
    case False{{}} _:
      (f, g)

def grow(s: Nt.State, +p: Nat, +n: Nat, fit: Fit(p, s)) -> Fitted.made(p, Nt.State.grow(s, n)):
  match s fit:
    case Nt.State{{+m, +gs, +pages, +max, +oks}} Tuple{{f, g}}:
      grow.if(Nat.is_le(Nat.add(n, pages), max), p, n, m, gs, pages, max, oks, f, g, {{==}})

def flat.of(w: {MW}, s: Nt.State, +p: Nat, fit: Fit(p, s)) -> Fitted.state(p, Nt.State.flat.of(w, s)):
  match w s:
    case Some{{_}} Nt.State{{_, _, _, _, _}}:
      fit
    case None{{}} Nt.State{{_, _, _, _, _}}:
      Unit{{}}

def flat.grow.ok(ok: Bool, +p: Nat, +n: Nat, +f0: Nt.Wd, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, +oks: List<&2, Bool>, fit: Sp.And(Sp.Le(pages, p), Sp.Le(max, p))) -> Fitted.made(p, Nt.State.flat.grow.ok(ok, n, f0, m, gs, pages, max, oks)):
  match ok:
    case True{{}}:
      fit
    case False{{}}:
      fit

def flat.grow.if(in: Bool, +p: Nat, +n: Nat, +f0: Nt.Wd, +m: Ck.Words(), +gs: Ck.Words(), +pages: Nat, +max: Nat, oks: List<&2, Bool>, fit: Sp.And(Sp.Le(pages, p), Sp.Le(max, p))) -> Fitted.made(p, Nt.State.flat.grow.if(in, n, f0, m, gs, pages, max, oks)):
  match in oks:
    case True{{}} Con{{ok, +rest}}:
      flat.grow.ok(ok, p, n, f0, m, gs, pages, max, rest, fit)
    case True{{}} Nil{{}}:
      flat.grow.ok(True{{}}, p, n, f0, m, gs, pages, max, Nil{{}}, fit)
    case False{{}} _:
      fit

def flat.grow(s: Nt.State, +p: Nat, +n: Nat, fit: Fit(p, s)) -> Fitted.made(p, Nt.State.flat.grow(s, n)):
  match s:
    case Nt.State{{+m, +gs, +pages, +max, +oks}}:
      +f0 = Nt.Mem.get(m, Nt.Flat.at())
      flat.grow.if(Nat.is_le(Nat.add(n, Nt.Flat.pages(f0)), max), p, n, f0, m, gs, pages, max, oks, fit)

# Results
# -------
''')
cells=[(m[1],m[2].count(':')) for m in re.finditer(r'(?m)^  (Cell\.\w+)\{(.*)\}$',re.search(r'(?ms)^type Cell is.*?(?=^def|^type )',IM)[0])]
o[-1]=o[-1].replace("    case Some{_} Nt.Cell.ctor{_, _}:\n      {==}\nFORKCASES\n",''.join(f'    case Some{{_}} Nt.{c}{pats(k)}:\n      {{==}}\n' for c,k in cells if c!='Cell.frame')+'\n')
# the combinators: two functions that agree
for n,A in [('word','Nt.Wd'),('words','List<&2, Nt.Wd>'),('code','Nt.Ins'),('place','Nt.Place'),('adr','Nat')]:
    o.append(f'''def r.{n}(a: Maybe<&2, {A}>, +p: Nat, -f: {A} -> Nt.Res, -g: {A} -> Nt.Res, k: @+b: {A} -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.{n}(a, f), Nt.Res.{n}(a, g)):
  match a:
    case Some{{+b}}:
      k(b)
    case None{{}}:
      ({{==}}, Unit{{}})
''')
U='({==}, Unit{})'
o.append('def r.num.at(a: Nt.Wd, +p: Nat, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, k: @+b: Nat -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.num(Some{a}, f), Nt.Res.num(Some{a}, g)):\n  match a:\n    case Nt.Wd.num{+b}:\n      k(b)\n'+''.join(f'    case Nt.{d}{pats(j)}:\n      {U}\n' for d,j in wd if d!='Wd.num'))
o.append('def r.byte.word(n: Nat, w: Word(n), +p: Nat, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+b: Word(8n) -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.byte(Some{Nt.Wd.word{n, w}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, w}}, g)):\n  match n w:\n'+''.join(f'    case {i}n _:\n      {U}\n' for i in range(8))+f'    case 8n +b:\n      k(b)\n    case 9n+_ _:\n      {U}\n')
o.append('def r.byte.at(a: Nt.Wd, +p: Nat, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, k: @+b: Word(8n) -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.byte(Some{a}, f), Nt.Res.byte(Some{a}, g)):\n  match a:\n    case Nt.Wd.word{+n, +w}:\n      r.byte.word(n, w, p, f, g, k)\n'+''.join(f'    case Nt.{d}{pats(j)}:\n      {U}\n' for d,j in wd if d!='Wd.word'))
for n,A in [('num','Nat'),('byte','Word(8n)')]:
    o.append(f'''def r.{n}(a: {MW}, +p: Nat, -f: {A} -> Nt.Res, -g: {A} -> Nt.Res, k: @+b: {A} -> Both(p, f(b), g(b))) -> Both(p, Nt.Res.{n}(a, f), Nt.Res.{n}(a, g)):
  match a:
    case Some{{+b}}:
      r.{n}.at(b, p, f, g, k)
    case None{{}}:
      {U}
''')
F2='-f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, k: @+w: Nt.Wd -> @+u: Nt.State -> Fit(p, u) -> Both(p, f(w, u), g(w, u))'
def after(N,L_,b): return f'''def {L_}.same(r: Nt.Res, +p: Nat, h: Fitted(p, r), {F2}) -> Both(p, {N}(r, f), {N}(r, g)):
  match r h:
    case Nt.Res.ret{{+w, +u}} h0:
      {b}
    case Nt.Res.trap{{}} _:
      {U}
    case Nt.Res.wrong{{}} _:
      {U}
    case Nt.Res.more{{}} _:
      {U}

def {L_}(+r: Nt.Res, -q: Nt.Res, +p: Nat, h: Both(p, r, q), {F2}) -> Both(p, {N}(r, f), {N}(q, g)):
  match h:
    case Tuple{{e, h0}}:
      %e : Both(p, {N}(r, f), {N}(_, g))
      {L_}.same(r, p, h0, f, g, k)
'''
o.append(after('Nt.Res.then','r.then','k(w)(u)(h0)'))
o.append(f'''def r.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +u: Nt.State, +p: Nat, h: Fit(p, u), {F2}) -> Both(p, Nt.Res.need.if(b, w, u, f), Nt.Res.need.if(b, w, u, g)):
  match b:
    case Some{{True{{}}}}:
      ({{==}}, h)
    case Some{{False{{}}}}:
      k(w)(u)(h)
    case None{{}}:
      {U}

'''+after('Nt.Res.need','r.need','r.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, u, p, h0, f, g, k)'))
for n,A,B in[('state','Maybe<&2, Nt.State>','BothS'),('made','Nt.Made','BothM')]:
    st=n=='state'; ty='-f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, k: @+u: Nt.State -> Fit(p, u) -> Both(p, f(u), g(u))' if st else F2
    o.append(f'''def r.{n}.same(r: {A}, +p: Nat, h: Fitted.{n}(p, r), {ty}) -> Both(p, Nt.Res.{n}(r, f), Nt.Res.{n}(r, g)):
  match r h:
    case {'Some{+u}' if st else 'Nt.Made{+w, +u}'} h0:
      {'k(u)(h0)' if st else 'k(w)(u)(h0)'}
    case {'None{}' if st else 'Nt.Made.wrong{}'} _:
      {U}

def r.{n}(+r: {A}, -q: {A}, +p: Nat, h: {B}(p, r, q), {ty}) -> Both(p, Nt.Res.{n}(r, f), Nt.Res.{n}(q, g)):
  match h:
    case Tuple{{e, h0}}:
      %e : Both(p, Nt.Res.{n}(r, f), Nt.Res.{n}(_, g))
      r.{n}.same(r, p, h0, f, g, k)
''')
o.append(f'''def r.if(b: Maybe<&2, Bool>, +p: Nat, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -f2: Unit -> Nt.Res, -g2: Unit -> Nt.Res, k: Both(p, f(Unit{{}}), f2(Unit{{}})), j: Both(p, g(Unit{{}}), g2(Unit{{}}))) -> Both(p, Nt.Res.if(b, f, g), Nt.Res.if(b, f2, g2)):
  match b:
    case Some{{True{{}}}}:
      k
    case Some{{False{{}}}}:
      j
    case None{{}}:
      {U}

def r.fix(b: Maybe<&2, Bool>, +w: {MW}, +p: Nat, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -f2: Nt.Wd -> Nt.Res, -g2: Unit -> Nt.Res, k: @+a: Nt.Wd -> Both(p, f(a), f2(a)), j: Both(p, g(Unit{{}}), g2(Unit{{}}))) -> Both(p, Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w, f2, g2)):
  match b:
    case Some{{True{{}}}}:
      r.word(w, p, f, f2, k)
    case Some{{False{{}}}}:
      j
    case None{{}}:
      {U}

def r.goto.if(b: Bool, +c: Nt.Ins, +p: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Both(p, f(a), g(a))) -> Both(p, Nt.Res.goto.if(b, c, f), Nt.Res.goto.if(b, c, g)):
  match b:
    case True{{}}:
      k(c)
    case False{{}}:
      {U}

def r.goto(d: Maybe<&2, Nt.Fun>, +n: Nat, +p: Nat, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, k: @+a: Nt.Ins -> Both(p, f(a), g(a))) -> Both(p, Nt.Res.goto(d, n, f), Nt.Res.goto(d, n, g)):
  match d:
    case Some{{Nt.Fun{{_, +m, +c}}}}:
      r.goto.if(Nat.is_eq(m, n), c, p, f, g, k)
    case None{{}}:
      {U}

# The runs
# --------
''')
G='@+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> Nt.Res'
GG=f'go: {G}, go2: {G}, h: @+ws: List<&2, Nt.Wd> -> @+s: Nt.State -> @+fit: Fit(p, s) -> Both(p, go(ws)(s), go2(ws)(s))'
o.append(f'''# the places of a mark are all in the memory
def spots({VS}, ps: List<&2, Sp.Spot>, +end: Nat, +l: Sp.Le(end, End(p)), i: Bk.Inside(ps, end)) -> {{Ck.Spots.ok({O}, ps) == Ck.Spots.ok({H}, ps) : Bool}}:
  match ps i:
    case Nil{{}} _:
      {{==}}
    case Con{{Sp.Spot{{+a, +n}}, +r}} Tuple{{+a1, +i1}}:
      %puts({V}, a, n, K.le.trans(Nat.add(n, a), end, End(p), a1, l)) : {{(Ck.Puts.ok({O}, a, n) && Ck.Spots.ok({O}, r)) == (_ && Ck.Spots.ok({H}, r)) : Bool}}
      %spots({V}, r, end, l, i1) : {{(Ck.Puts.ok({O}, a, n) && Ck.Spots.ok({O}, r)) == (Ck.Puts.ok({O}, a, n) && _) : Bool}}
      {{==}}

def fit.sizes(+p: Nat, pg: Nat, max: Nat, u: Nt.State, z: {{Bk.Sizes(u) == (pg, (max, Oks(u))) : Nat & (Nat & List<&2, Bool>)}}, f: Sp.Le(pg, p), g: Sp.Le(max, p)) -> Fit(p, u):
  match u:
    case Nt.State{{+m, +gs, +pg2, +max2, +oks}}:
      ((%Equal.sym(Nat, pg2, pg, Equal.cong(Nat & (Nat & List<&2, Bool>), Nat, t => Pages(t), (pg2, (max2, oks)), (pg, (max, oks)), z)) : Sp.Le(_, p); f), (%Equal.sym(Nat, max2, max, Equal.cong(Nat & (Nat & List<&2, Bool>), Nat, t => Most(t), (pg2, (max2, oks)), (pg, (max, oks)), z)) : Sp.Le(_, p); g))

def m.pick(b: Bool, +p: Nat, +r: Nt.Res, h: Fitted(p, r)) -> Both(p, Bool.pick(Nt.Res, b, r, Nt.Res.wrong{{}}), Bool.pick(Nt.Res, b, r, Nt.Res.wrong{{}})):
  match b:
    case True{{}}:
      ({{==}}, h)
    case False{{}}:
      {U}

def m.meet(b: Bool, +p: Nat, +all: Nt.Res, +r: Nt.Res, h: Fitted(p, r)) -> Fitted(p, Bool.pick(Nt.Res, b, Nt.Res.more{{}}, Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{{}}))):
  match b:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      K.p2.snd({{Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{{}}) == Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{{}}) : Nt.Res}}, Fitted(p, Bool.pick(Nt.Res, Sm.Same(all, r), r, Nt.Res.wrong{{}})), m.pick(Sm.Same(all, r), p, r, h))

def m.ok(b: Bool, +p: Nat, +all: Nt.Res, +r: Nt.Res, h: Fitted(p, r)) -> Both(p, Bool.pick(Nt.Res, b, Ck.Meet(all, r), Nt.Res.wrong{{}}), Bool.pick(Nt.Res, b, Ck.Meet(all, r), Nt.Res.wrong{{}})):
  match b:
    case True{{}}:
      ({{==}}, m.meet(Ck.Is.more(all) || Ck.Is.more(r), p, all, r, h))
    case False{{}}:
      ({{==}}, Unit{{}})

def m.res(+b: Bool, +p: Nat, +all: Nt.Res, +r: Nt.Res, -q: Nt.Res, h: Both(p, r, q)) -> Both(p, Bool.pick(Nt.Res, b, Ck.Meet(all, r), Nt.Res.wrong{{}}), Bool.pick(Nt.Res, b, Ck.Meet(all, q), Nt.Res.wrong{{}})):
  (+e, f) = h
  %e : Both(p, Bool.pick(Nt.Res, b, Ck.Meet(all, r), Nt.Res.wrong{{}}), Bool.pick(Nt.Res, b, Ck.Meet(all, _), Nt.Res.wrong{{}}))
  m.ok(b, p, all, r, f)

def m.run({VS}, e: Maybe<&2, Bm.Entry>, s: Nt.State, +ps: List<&2, Sp.Spot>, +all: Nt.Res, k: Bk.Sized(e, s, ps), f: Fit(p, s), {GG}) -> Both(p, Ck.Mark.run(e, Ck.Spots.ok({O}, ps), all, go), Ck.Mark.run(e, Ck.Spots.ok({H}, ps), all, go2)):
  match e s k f:
    case Some{{Bm.Entry{{+ws, +u}}}} Nt.State{{+m, +gs, +pg, +max, +oks}} Tuple{{+z, +i}} Tuple{{+f1, +f2}}:
      %spots({V}, ps, Nat.mul(pg, Nt.Page.words()), mul.le(pg, p, Nt.Page.words(), f1), i) : Both(p, Ck.Mark.run(Some{{Bm.Entry{{ws, u}}}}, Ck.Spots.ok({O}, ps), all, go), Ck.Mark.run(Some{{Bm.Entry{{ws, u}}}}, _, all, go2))
      m.res(Ck.Spots.ok({O}, ps), p, all, go(ws)(u), go2(ws)(u), h(ws)(u)(fit.sizes(p, pg, max, oks, u, z, f1, f2)))
    case None{{}} _ _ _:
      {U}

def call.if(b: Bool, {VS}, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, +e: {{Ck.Is.bulk(f) == b : Bool}}, +fit: Fit(p, s), {GG}) -> Both(p, Ck.Call.if(b, {O}, f, ws, s, all, go), Ck.Call.if(b, {H}, f, ws, s, all, go2)):
  match b:
    case True{{}}:
      m.run({V}, Bm.Fn.entry(f, ws, s), s, Bm.Fn.writes(f, ws, s), all, Bk.sized(f, ws, s, e), fit, go, go2, h)
    case False{{}}:
      h(ws)(s)(fit)

# a call, also one that comes to a mark
def call({VS}, +f: Nt.Fn, +ws: List<&2, Nt.Wd>, +s: Nt.State, +all: Nt.Res, +fit: Fit(p, s), {GG}) -> Both(p, Ck.Call.run({O}, f, ws, s, all, go), Ck.Call.run({H}, f, ws, s, all, go2)):
  call.if(Ck.Is.bulk(f), {V}, f, ws, s, all, {{==}}, fit, go, go2, h)
''')
P2='Nat & (Nat & List<&2, Bool>)'
o[-1]=o[-1].replace(f'def fit.sizes(+p: Nat, pg: Nat, max: Nat, u: Nt.State, z: {{Bk.Sizes(u) == (pg, (max, Oks(u))) : {P2}}},',f'''def Pages(t: {P2}) -> Nat:
  (a, _) = t
  a

def Most(t: {P2}) -> Nat:
  (_, b) = t
  (c, _) = b
  c

def fit.sizes(+p: Nat, +pg: Nat, +max: Nat, +oks0: List<&2, Bool>, u: Nt.State, +z: {{Bk.Sizes(u) == (pg, (max, oks0)) : {P2}}},''').replace('(pg2, (max2, oks)), (pg, (max, oks)), z)','(pg2, (max2, oks)), (pg, (max, oks0)), z)')
N='Nt.Wds.snoc(ls, w)'
E=lambda r,e:f'Ck.State.exp({r}, s, {e}, ls)'
SS=lambda r:f'Ck.State.exps({r}, s, es, ls)'; ST=lambda r:f'Ck.State.test({r}, s, t, x, y, ls)'
TE='Nt.Res'
# a step is (term for O, term for H, proof of Both)
def R(n,c,ls='ls',s='s',fit='fit'): return (f'Ck.Ins.run({O}, {n}, {c}, {ls}, {s}, fs)',f'Ck.Ins.run({H}, {n}, {c}, {ls}, {s}, fs)',f'ins({V}, {n}, {c}, {ls}, {s}, fs, {fit})')
def lam(v,q,more=''): return f'{v} => {q[0]}, {v} => {q[1]}, '+''.join('+'+a+' => ' for a in v.split(' => '))+more+q[2]
def T(r,a,e,v,q):
    # r: word, words, .. of the value a(rule), equal by e
    l=f'Nt.Res.{r}({a(O)}, {v} => {q[0]})'; h=lambda z:f'Nt.Res.{r}({z}, {v} => {q[1]})'
    pr=f'r.{r}({a(O)}, p, {lam(v,q)})'
    return (l,h(a(H)),f'(%{e} : Both(p, {l}, {h("_")}); {pr})' if e else pr)
def Tb(r,a,b,e,v,q): return (f'Nt.Res.{r}({a}, {v} => {q[0]})',f'Nt.Res.{r}({b}, {v} => {q[1]})',f'r.{r}({a}, {b}, p, {e}, {lam(v,q,"+fit2 => ")})')
ee=lambda e:f's.exp({V}, s, {e}, ls, fit)'
word=lambda e,v,q:T('word',lambda r:E(r,e),ee(e),v,q)
words=lambda q:T('words',SS,f's.exps({V}, s, es, ls, fit)','ws',q)
def cong(r,wrap,es,v,q):
    # the value is wrap(exp ..): one rewrite for each expression
    l=f'Nt.Res.{r}({wrap(*[E(O,e) for e in es])}, {v} => {q[0]})'; h=lambda *z:f'Nt.Res.{r}({wrap(*z)}, {v} => {q[1]})'
    pr=f'r.{r}({wrap(*[E(O,e) for e in es])}, p, {lam(v,q)})'
    for k in reversed(range(len(es))): pr=f'(%{ee(es[k])} : Both(p, {l}, {h(*[E(O,d) for d in es[:k]],"_",*[E(H,d) for d in es[k+1:]])}); {pr})'
    return (l,h(*[E(H,e) for e in es]),pr)
def arms(n):
    d=R(n,'d',N); du=R(n,'d',N,'u','fit2'); d2=R(n,'d','ls','u','fit2')
    A=[('let{+e, +d}',word('e','w',d)[2])]
    h,m=R(n,'h'),R(n,'m')
    ti=lambda z:f'Nt.Res.if({z}, z => {h[1]}, z => {m[1]})'; tl=f'Nt.Res.if({ST(O)}, z => {h[0]}, z => {m[0]})'
    A.append(('if{+t, +x, +y, +h, +m}',f'(%s.test({V}, s, t, x, y, ls, fit) : Both(p, {tl}, {ti("_")}); r.if({ST(O)}, p, z => {h[0]}, z => {m[0]}, z => {h[1]}, z => {m[1]}, {h[2]}, {m[2]}))'))
    A.append(('cell{+t, +es, +d}',words(Tb('made',f'Ck.State.cell({O}, s, t, ws)',f'Ck.State.cell({H}, s, t, ws)',f'cell({V}, s, t, ws, fit)','w => u',du))[2]))
    A.append(('store{+a, +i, +e, +d}',cong('adr',lambda x:f'Nt.Wd.plus({x}, i)',['a'],'b',word('e','w',Tb('state',f'Ck.State.store({O}, s, b, w)',f'Ck.State.store({H}, s, b, w)',f'store({V}, s, b, w, fit)','u',d2)))[2]))
    q=R(n,'d','ls','Nt.State.set(s, i, w)','set(s, p, i, w, fit)'); A.append(('set{+i, +e, +d}',word('e','w',q)[2]))
    A.append(('put{+a, +x, +e, +d}',cong('place',lambda x,y:f'Nt.Wd.place({x}, {y})',['a','x'],'p9',T('byte',lambda r:E(r,'e'),ee('e'),'b',Tb('state',f'Ck.State.put({O}, s, p9, b)',f'Ck.State.put({H}, s, p9, b)',f's.put({V}, s, p9, b, fit)','u',d2)))[2]))
    for c,g,f in(('grow','Nt.State.grow(s, k)','grow(s, p, k, fit)'),('flat_grow','Nt.State.flat.grow(s, k)','flat.grow(s, p, k, fit)')):
        A.append((c+'{+e, +d}',T('num',lambda r:E(r,'e'),ee('e'),'k',Tb('made',g,g,'({==}, '+f+')','w => u',du))[2]))
    A.append(('flat_get{+e, +d}',cong('word',lambda x:f'Nt.Flat.get(Nt.State.flat(s), {x})',['e'],'w',d)[2]))
    fl=lambda x:f'Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), {x}, w), s)'
    q=Tb('state',fl(E(O,'a')),fl(E(H,'a')),f'(Equal.cong({MW}, Maybe<&2, Nt.State>, z => {fl("z")}, {E(O,"a")}, {E(H,"a")}, {ee("a")}), flat.of(Nt.Flat.set(Nt.State.flat(s), {E(O,"a")}, w), s, p, fit))','u',d2)
    A.append(('flat_set{+a, +e, +d}',word('e','w',q)[2]))
    def code(F,q,own=0): return T('code',lambda r:f'Nt.Fun.code({"Nt.Fun" if own else "Ck.Plain"}.find(fs, {F}), List.length(&2, Nt.Wd, ws))',None,'b',q)
    ir=(f'Ck.Ins.run({O}, q, b, ws, s, fs)',f'Ck.Ins.run({H}, q, b, ws, s, fs)',f'ins({V}, q, b, ws, s, fs, fit)')
    go=lambda r:f'+ws2 => +s0 => Ck.Ins.run({r}, q, b, ws2, s0, fs)'; cal=lambda r:f'Ck.Call.run({r}, Nt.Fn.rt{{f}}, ws, s, Nt.Ins.run(q, b, ws, s, fs), {go(r)})'
    ic=(cal(O),cal(H),f'call({V}, Nt.Fn.rt{{f}}, ws, s, Nt.Ins.run(q, b, ws, s, fs), fit, {go(O)}, {go(H)}, +ws2 => +s0 => +fit0 => ins({V}, q, b, ws2, s0, fs, fit0))')
    def fix(z):
        l=lambda t,a:f'Nt.Res.fix({t}, {a}, w => {d[0]}, z => {z[0]})'; r=lambda t,a:f'Nt.Res.fix({t}, {a}, w => {d[1]}, z => {z[1]})'
        L0=l(ST(O),E(O,'a'))
        return f'(%s.test({V}, s, t, x, y, ls, fit) : Both(p, {L0}, {r("_",E(H,"a"))}); (%{ee("a")} : Both(p, {L0}, {r(ST(O),"_")}); r.fix({ST(O)}, {E(O,"a")}, p, w => {d[0]}, z => {z[0]}, w => {d[1]}, z => {z[1]}, +w => {d[2]}, {z[2]})))'
    if n=='0n':
        A+=[('call{_, _, _}',U),('fix{+t, +x, +y, +a, _, _, +d}',fix(('Nt.Res.more{}','Nt.Res.more{}',U))),('jump{_, _}',U),('goto{_, _}',U)]
    else:
        A.append(('call{+f, +es, +d}',words(code('Nt.Fn.rt{f}',Tb('then',ic[0],ic[1],ic[2],'w => u',du),1))[2]))
        A.append(('fix{+t, +x, +y, +a, +f, +es, +d}',fix(words(code('Nt.Fn.rt{f}',Tb('need',ir[0],ir[1],ir[2],'w => u',du))))))
        A.append(('jump{+f, +es}',words(code('f',ir))[2]))
        g='Ck.Plain.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws)'
        go=(f'Nt.Res.goto({g}, b => {ir[0]})',f'Nt.Res.goto({g}, b => {ir[1]})',f'r.goto({g}, p, {lam("b",ir)})')
        A.append(('goto{+i, +es}',words(word('i','x',go))[2]))
    A.append(('ret{+e}',word('e','w',('Nt.Res.ret{w, s}','Nt.Res.ret{w, s}','({==}, fit)'))[2])); A.append(('trap{}',U))
    return A
s=f'# FACT\ndef ins({VS}, n: Nat, c: Nt.Ins, +ls: Ck.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +fit: Fit(p, s)) -> Both(p, Ck.Ins.run({O}, n, c, ls, s, fs), Ck.Ins.run({H}, n, c, ls, s, fs)):\n  match n c:\n'
for a,b in zip(arms('0n'),arms('1n+q')): s+=f'    case 0n Nt.Ins.{a[0]}:\n      {a[1]}\n    case 1n+(+q) Nt.Ins.{b[0]}:\n      {b[1]}\n'
o.append(s)
open('src/Compiler/Runtime/proofs/checked_high.bend','w').write('\n'.join(o))
