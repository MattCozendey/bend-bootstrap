# mkrowline.py: writes row_line.bend: the whole row of a role
from talkhead import *
exec(open('mkshut.py').read().split("t=f'''")[0])
LV='L.Line{l, rev, room, over}'
LP='L.Line{+l, +rev, +room, +over}'
ROW=dict(first=lambda z:f'I.Row{{{W_}, qa, qs, qc, {z}}}',submit=lambda z:f'I.Row{{{W_}, qa, {z}, qc, qf}}',answer=lambda z:f'I.Row{{{W_}, {z}, qs, qc, qf}}',cancel=lambda z:f'I.Row{{{W_}, qa, qs, {z}, qf}}')
QP=dict(first='+qa: L.Us(), +qs: L.Us(), +qc: L.Us()',submit='+qa: L.Us(), +qc: L.Us(), +qf: L.Us()',answer='+qs: L.Us(), +qc: L.Us(), +qf: L.Us()',cancel='+qa: L.Us(), +qs: L.Us(), +qf: L.Us()')
QV={k:', '.join(x.split(':')[0].strip('+ ') for x in v.split(',')) for k,v in QP.items()}
SIX='Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, '+W_+')'
D7=dict(first=('row_f','Rf'),submit=('row_s','Rs'),answer=('row_a','Ra0'),cancel=('row_c','Rc0'))
XR=lambda r:f'I.X{{{SIX}, I.Due{{None{{}}, Some{{{r}}}}}}}'
SIDE='L.Link.side(l, '+W_+')'
APP=lambda a,b:f'List.append(&2, U32, {a}, {b})'
DONE=dict(first=lambda l:f'Rh.Told({l}, c, {W_})',submit=lambda l:f'Su.Known({l}, c, {W_})',answer=lambda l:f'Rh.Told({l}, c, {W_})',cancel=lambda l:f'Ca.Kept({l}, c, {W_})')
WHAT=dict(first='answer',submit='submit',answer='answer',cancel='cancel')
NEXT=dict(first='Ra.Next',submit='Su.Next',answer='Ra.Next',cancel='Ca.Next')
GATE=dict(first='Unit',submit='Unit',answer=f'So(Ra.can(x, {W_}))',cancel='{L.Line.is_over(x) == True{} : Bool}')
t=f'''# The whole row of a role
# =======================
#
# Written by mkrowline.py. The answers that the role waits for come first, then the new calls, then the other answers, then the calls that nobody needs. What has no
# room stays in its queue.

{imp}import ../../nest.bend as Ne
import ./tables.bend as Tb
import ./sees.bend as Se
import ./fresh.bend as Fh
import ./row_a.bend as Pa0
import ./row_s.bend as Ps0
import ./row_c.bend as Pc0
import ./row_f.bend as Pf0
import ./keep.bend as Kp
import ./row_start.bend as Rw
import ./row_shut.bend as Rh
import ./row_answer.bend as Ra
import ./row_cancel.bend as Ca
import ./row_submit.bend as Su

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

# One call is looked at
# ---------------------

def ok.row(+f: R.Fix, +x: L.Line, +row: I.Row, +row2: I.Row, x1: Ln.Ok(f, x, row), g: ROWS) -> Ln.Ok(f, x, row2):
  match x x1:
    case {LP} Tuple{{+u, Tuple{{+cs, Tuple{{e, Tuple{{hold, Tuple{{tok, Tuple{{+k, r}}}}}}}}}}}}:
      Tuple{{u, Tuple{{cs, Tuple{{e, Tuple{{hold, Tuple{{tok, Tuple{{R.keeps.row(f, l, over, row, over, row2, k, g(Fr.fine.spots(l, R.mid(f, over, row), Nil{{}}, 0n, 0n, R.keeps.fine(f, l, over, row, k)))), r}}}}}}}}}}}}

def not.more(a: Bool, b: Bool, c: Bool, -d: Bool, h: So(Bool.not(a && (b && c)))) -> So(Bool.not(a && (b && (c && d)))):
  match a b c:
    case False{{}} _ _:
      {{==}}
    case True{{}} False{{}} _:
      {{==}}
    case True{{}} True{{}} False{{}}:
      {{==}}
    case True{{}} True{{}} True{{}}:
      K.ff(So(Bool.not(d)), h)

'''.replace('ROWS',"St.Spots(L.Line.link(x), R.mid(f, L.Line.is_over(x), row), Nil{}) -> St.Spots(L.Line.link(x), R.mid(f, L.Line.is_over(x), row2), Nil{})")
AL=dict(first='Pf0',submit='Ps0',answer='Pa0',cancel='Pc0')
for k in ('first','submit','answer','cancel'):
    nm=D7[k][0]; R1=ROW[k]
    q4=dict(first='qa, qs, qc, r',submit='qa, r, qc, qf',answer='r, qs, qc, qf',cancel='qa, qs, r, qf')[k]
    ha='h' if k!='first' else f"or.r2(I.x.over({XR(R1('Con{c, r}'))}, {W_}), Bool.not(I.c.open(l, c) && (I.c.from(l, c, {W_}) && (Bool.not(I.c.silent(l, c)) && I.s.awaits(l, {W_}, c)))), not.more(I.c.open(l, c), I.c.from(l, c, {W_}), Bool.not(I.c.silent(l, c)), I.s.awaits(l, {W_}, c), h))"
    t+=f'''def pop.{k}(+f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), {QP[k]}, h: {DONE[k]('L.Line.link(x)')}, x1: Ln.Ok(f, x, {R1('Con{c, r}')})) -> Ln.Ok(f, x, {R1('r')}):
  match x:
    case {LP}:
      ok.row(f, {LV}, {R1('Con{c, r}')}, {R1('r')}, x1, +old => {AL[k]}.{nm}(l, {D}, {G}, {W_}, c, {q4}, {SIX}, old, {ha}))

'''
t=t.replace('def pop.first(','''def or.r2(a: Bool, -b: Bool, h: So(b)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def pop.first(''',1)
t+=f'''# All of a queue
# --------------

# what is left has no room after what is there
def Full(-y: L.Line, r: L.Us()) -> Data:
  match r:
    case Nil{{}}:
      Unit
    case Con{{_, _}}:
      {{L.Line.is_empty(y) == False{{}} : Bool}}

def grows.then(+x: L.Line, +y: L.Line, +z: L.Line, +w: L.Who, a: Ra.Grows(x, y, w), b: Ra.Grows(y, z, w)) -> Ra.Grows(x, z, w):
  match a b:
    case Tuple{{a1, a2}} Tuple{{b1, b2}}:
      Tuple{{so.then(L.Line.is_over(x), L.Line.is_over(y), L.Line.is_over(z), a1, b1), so.then(Ra.can(x, w), Ra.can(y, w), Ra.can(z, w), a2, b2)}}

# the queues of w stay, but for what comes late
def Young(-x: L.Line, -y: L.Line, -w: L.Who) -> Data:
  Fh.Same(L.Line.link(x), L.Line.link(y), w)

def ends.any(s: L.Side, -c: U32, h: So(L.Wait.is_any(L.Side.wait(s)))) -> So(L.Side.ends(s, c)):
  match s h:
''' + ''.join(f"    case L.Side{{_, _, _, _, _, L.Wait.{x}, _, _, _, _, _, _, _, _}} e:\n      {y}\n" for x,y in (('any{}','{==}'),('none{}','K.ff(So(L.Side.ends(S0, c)), e)'),('user{}',''),('named{_, _}',''))) + f'''
'''
# ends.any and ends.awaits by hand
i=t.index('def ends.any(')
SP=['v0','k0','o0','w0','n0','W','a0','r0','d0','u0','f0','q0','b0','x0']
def sp(w,plus=True): return 'L.Side{'+', '.join((w if x=='W' else ('+' if plus else '')+x) for x in SP)+'}'
t=t[:i]+f'''def ends.any(s: L.Side, +c: U32, h: So(L.Wait.is_any(L.Side.wait(s)))) -> So(L.Side.ends(s, c)):
  match s h:
    case {sp('L.Wait.any{}')} _:
      {{==}}
    case {sp('L.Wait.none{}')} e:
      K.ff(So(L.Dict.has(~Unit, a0, c)), e)
    case {sp('L.Wait.user{}')} e:
      K.ff(So(L.Dict.has(~Unit, a0, c)), e)
    case {sp('L.Wait.named{_, _}')} e:
      K.ff(So(L.Dict.has(~Unit, a0, c)), e)

def ends.awaits(s: L.Side, +c: U32, h: So(L.Dict.has(~Unit, L.Side.awaits(s), c))) -> So(L.Side.ends(s, c)):
  match s h:
    case {sp('L.Wait.any{}').replace('+','')} _:
      {{==}}
    case {sp('L.Wait.none{}').replace('+','')} e:
      e
    case {sp('L.Wait.user{}').replace('+','')} e:
      e
    case {sp('L.Wait.named{_, _}').replace('+','')} e:
      e

def or.map2(a: Bool, -b: Bool, -c: Bool, h: So(a || b), g: So(b) -> So(c)) -> So(a || c):
  match a:
    case True{{}}:
      {{==}}
    case False{{}}:
      g(h)

def so.always(a: Bool, -b: Bool, h: So(b)) -> So(Tt.so(a, b)):
  match a:
    case True{{}}:
      h
    case False{{}}:
      {{==}}

def so.then(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a, b)), g: So(Tt.so(b, c))) -> So(Tt.so(a, c)):
  match a b:
    case False{{}} _:
      {{==}}
    case True{{}} True{{}}:
      g
    case True{{}} False{{}}:
      K.ff(So(c), h)

def left.is(a: Bool, -b: Bool, h: So(a)) -> So(a || b):
  match a:
    case True{{}}:
      {{==}}
    case False{{}}:
      K.ff(So(b), h)

'''
j=t.index('def grows.then('); 
# so.then before grows.then
b=t[t.index('def so.then('):]; b=b[:b.index('\n\n')+2]; t=t.replace(b,''); t=t[:j]+b+t[j:]
for k in ('first','submit','answer','cancel'):
    R1=lambda z: ROW[k](z)
    AP=lambda z: ROW[k](APP(z,'tl'))
    HP='+hw: '+NW+', +hm: Ca.Mains(f)'
    gate='' if GATE[k]=='Unit' else f', +ga: {GATE[k]}'
    WG=f'Went.{k}'
    t+=f'''# g: after a look at a queue. x: before it
def {WG}(+f: R.Fix, g: L.Went, +x: L.Line, +tl: L.Us(), {QP[k]}) -> Type:
  match g:
    case L.Went{{+y, +r}}:
      Ln.Ok(f, y, {AP('r')}) & K.P2(Full(y, r), K.P2(Ra.Grows(x, y, {W_}), Young(x, y, {W_})))

def then.{k}(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, +tl: L.Us(), {QP[k]}, h: Ra.Grows(x, z, {W_}), y: Young(x, z, {W_}), s: {WG}(f, g, z, tl, {QV[k]})) -> {WG}(f, g, x, tl, {QV[k]}):
  match g s:
    case L.Went{{+v, +r}} Tuple{{a, Tuple{{b, Tuple{{c, d}}}}}}:
      Tuple{{a, Tuple{{b, Tuple{{grows.then(x, z, v, {W_}, h, c), Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), {W_}, y, d)}}}}}}

'''
    R0=ROW[k](APP('Con{c, r}','tl'))
    if k in('first','answer'):
        if k=='first':
            hs=f'''Wt.or.r(over, L.Side.ends({SIDE}, c), ends.awaits({SIDE}, c, Tt.so.get(I.s.first(l, {W_}, c) || I.x.row_f({XR(R0)}, {W_}, c), I.s.awaits(l, {W_}, c), FIRST, Ge.firsts(l, {D}, {G}, {XR(R0)}, old, {W_}, c, 0, 0))))'''.replace('FIRST',f"Wt.or.r(I.s.first(l, {W_}, c), I.x.row_f({XR(R0)}, {W_}, c), row.first(f, over, qa, qs, qc, c, {APP('r','tl')}))")
        else:
            hs=f"or.map2(over, L.Wait.is_any(L.Side.wait({SIDE})), L.Side.ends({SIDE}, c), ga, e => ends.any({SIDE}, c, e))"
        call=lambda y: f"Ra.answer(I.call(l, c), f, l, rev, room, over, {R0}, c, {{==}}, hw, so.always(I.c.open(l, c) && (I.c.from(l, c, {W_}) && Bool.not(I.c.silent(l, c))), over || L.Side.ends({SIDE}, c), {hs}), {y})"
    elif k=='submit': call=lambda y: f"Su.submit(I.call(l, c), f, l, rev, room, over, {R0}, c, hm, {{==}}, hw, {y})"
    else: call=lambda y: f"Ca.cancel(I.call(l, c), f, l, rev, room, {R0}, c, hm, {{==}}, {y})"
    one=f"L.Line.one(L.What.{WHAT[k]}{{}}, {W_}, {LV}, c)"
    if k=='first':
        t+=f'''def row.first(+f: R.Fix, +over: Bool, +qa: L.Us(), +qs: L.Us(), +qc: L.Us(), +c: U32, +r: L.Us()) -> So(I.x.row_f({XR(ROW['first']('Con{c, r}'))}, {W_}, c)):
  %Equal.sym(Bool, L.Who.is_same({W_}, {W_}), True{{}}, At.who.refl({W_})) : So(_ && I.has(Con{{c, r}}, c))
  %Equal.sym(Bool, U32.is_eq(c, c), True{{}}, At.eq.refl(c)) : So(_ || I.has(r, c))
  {{==}}

'''
    # one call
    body=call('x1')
    if k=='first':
        body=f'''Su.with.keeps(f, l, rev, room, over, {R0}, x1, Ra.Did(z => {NEXT[k]}({LV}, z, c, {W_}), f, {one}, {LV}, {R0}), +k => x2 => one.first.at(f, l, rev, room, over, c, r, tl, {QV[k]}, hw, Fr.fine.spots(l, R.mid(f, over, {R0}), Nil{{}}, 0n, 0n, R.keeps.fine(f, l, over, {R0}, k)), x2))'''
        t+=f'''def one.first.at(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +c: U32, +r: L.Us(), +tl: L.Us(), {QP[k]}, +hw: {NW}, +old: St.Spots(l, R.mid(f, over, {R0}), Nil{{}}), x1: Ln.Ok(f, {LV}, {R0})) -> Ra.Did(z => {NEXT[k]}({LV}, z, c, {W_}), f, {one}, {LV}, {R0}):
  {call('x1')}

'''
    if k=='cancel':
        one2=lambda o:f"L.Line.one(L.What.cancel{{}}, {W_}, L.Line{{l, rev, room, {o}}}, c)"
        t+=f'''def one.{k}(+f: R.Fix, x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), {QP[k]}, {HP}, ga: {GATE[k]}, x1: Ln.Ok(f, x, {R0})) -> Ra.Did(z => {NEXT[k]}(x, z, c, {W_}), f, L.Line.one(L.What.cancel{{}}, {W_}, x, c), x, {R0}):
  match x ga:
    case L.Line{{+l, +rev, +room, True{{}}}} _:
      {call('x1')}
    case L.Line{{+l, +rev, +room, False{{}}}} e:
      K.ff(Ra.Did(z => {NEXT[k]}(L.Line{{l, rev, room, False{{}}}}, z, c, {W_}), f, {one2('False{}')}, L.Line{{l, rev, room, False{{}}}}, {R0}), e)

'''
    else:
        t+=f'''def one.{k}(+f: R.Fix, x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), {QP[k]}, {HP}{gate}, x1: Ln.Ok(f, x, {R0})) -> Ra.Did(z => {NEXT[k]}(x, z, c, {W_}), f, L.Line.one(L.What.{WHAT[k]}{{}}, {W_}, x, c), x, {R0}):
  match x{' ga' if gate else ''}:
    case {LP}{' +ga' if gate else ''}:
      {body}

'''
    g2=''
    if k=='answer': g2=f", gate.{k}(f, x, z, h2, ga)"
    if k=='cancel': g2=f", gate.{k}(f, x, z, h2, ga)"
    if gate:
        t+=f'''def gate.{k}(+f: R.Fix, +x: L.Line, +z: L.Line, g: Ra.Grows(x, z, {W_}), +ga: {GATE[k]}) -> {GATE[k].replace('(x','(z')}:
  match g:
    case Tuple{{a, b}}:
      {f"Tt.so.get(Ra.can(x, {W_}), Ra.can(z, {W_}), ga, b)" if k=='answer' else "Tt.so.get(L.Line.is_over(x), L.Line.is_over(z), ga, a)"}

'''
    t+=f'''def next.{k}(m: Maybe<&2, L.Line>, +f: R.Fix, +x: L.Line, +c: U32, +r: L.Us(), +tl: L.Us(), {QP[k]}, h: Ra.Did(z => {NEXT[k]}(x, z, c, {W_}), f, m, x, {R0}), y: Fh.Step(x, m, {W_}), ih: @+z: L.Line -> Ra.Grows(x, z, {W_}) -> Ln.Ok(f, z, {AP('r')}) -> {WG}(f, L.Line.go(r, L.What.{WHAT[k]}{{}}, {W_}, z), z, tl, {QV[k]})) ->
  {WG}(f, L.Went.next(m, x, Con{{c, r}}, z => L.Line.go(r, L.What.{WHAT[k]}{{}}, {W_}, z)), x, tl, {QV[k]}):
  match m h y:
    case None{{}} Tuple{{a, b}} _:
      Tuple{{a, Tuple{{b, Tuple{{Ra.grows.same(x, {W_}), {{==}}}}}}}}
    case Some{{+z}} Tuple{{a, Tuple{{b, +g}}}} +y1:
      then.{k}(f, L.Line.go(r, L.What.{WHAT[k]}{{}}, {W_}, z), x, z, tl, {QV[k]}, g, y1, ih(z)(g)(pop.{k}(f, z, c, {APP('r','tl')}, {QV[k]}, b, a)))

def go.{k}(cs: L.Us(), +f: R.Fix, +x: L.Line, +tl: L.Us(), {QP[k]}, {HP}{gate}, x1: Ln.Ok(f, x, {AP('cs')})) -> {WG}(f, L.Line.go(cs, L.What.{WHAT[k]}{{}}, {W_}, x), x, tl, {QV[k]}):
  match cs:
    case Nil{{}}:
      Tuple{{x1, Tuple{{Unit{{}}, Tuple{{Ra.grows.same(x, {W_}), {{==}}}}}}}}
    case Con{{+c, +r}}:
      next.{k}(L.Line.one(L.What.{WHAT[k]}{{}}, {W_}, x, c), f, x, c, r, tl, {QV[k]}, one.{k}(f, x, c, r, tl, {QV[k]}, hw, hm{', ga' if gate else ''}, x1), Fh.one(L.What.{WHAT[k]}{{}}, {W_}, x, c, {W_}),
        +z => h2 => y => go.{k}(r, f, z, tl, {QV[k]}, hw, hm{g2}, y))

'''
    # the queue
    if k!='first':
        TK=f'Taken.{k}'; OQ=lambda q: ROW[k](f'Rw.order({q})')
        dq=f'L.What.{WHAT[k]}{{}}, {W_}'
        t+=f'''def {TK}(+f: R.Fix, t: L.Taken, +x: L.Line, {QP[k]}) -> Type:
  match t:
    case L.Taken{{+y, +q}}:
      Ln.Ok(f, y, {OQ('q')}) & K.P2(Ra.Grows(x, y, {W_}), Young(x, y, {W_}))

def done.{k}(+f: R.Fix, g: L.Went, +x: L.Line, +z: L.Line, {QP[k]}, h: Ra.Grows(x, z, {W_}), y: Young(x, z, {W_}), s: {WG}(f, g, z, Nil{{}}, {QV[k]})) -> {TK}(f, L.Went.done(g), x, {QV[k]}):
  match g s:
    case L.Went{{+v, +r}} Tuple{{a, Tuple{{_, Tuple{{c, d}}}}}}:
      Tuple{{a, Tuple{{grows.then(x, z, v, {W_}, h, c), Fh.then(L.Line.link(x), L.Line.link(z), L.Line.link(v), {W_}, y, d)}}}}

def late.{k}(+f: R.Fix, g: L.Went, +late: L.Us(), +x: L.Line, {QP[k]}, {HP}{gate}, s: {WG}(f, g, x, List.reverse(&2, U32, late), {QV[k]})) -> {TK}(f, L.Went.late(g, late, {dq}), x, {QV[k]}):
  match g s:
    case L.Went{{+v, Nil{{}}}} Tuple{{a, Tuple{{_, Tuple{{+c, d}}}}}}:
      done.{k}(f, L.Line.go(List.reverse(&2, U32, late), {dq}, v), x, v, {QV[k]}, c, d, go.{k}(List.reverse(&2, U32, late), f, v, Nil{{}}, {QV[k]}, hw, hm{(', gate.'+k+'(f, x, v, c, ga)') if gate else ''}, (%Equal.sym(L.Us(), {APP('List.reverse(&2, U32, late)','Nil{}')}, List.reverse(&2, U32, late), K.app.nil(U32, List.reverse(&2, U32, late))) : Ln.Ok(f, v, {ROW[k]('_')}); a)))
    case L.Went{{+v, Con{{+c0, +r}}}} Tuple{{a, Tuple{{_, Tuple{{c, d}}}}}}:
      Tuple{{a, Tuple{{c, d}}}}

def queue.{k}(+q: L.Queue, +f: R.Fix, +x: L.Line, {QP[k]}, {HP}{gate}, x1: Ln.Ok(f, x, {OQ('q')})) -> {TK}(f, L.Line.queue(q, x, {dq}), x, {QV[k]}):
  match q:
    case L.Queue{{+todo, +late}}:
      late.{k}(f, L.Line.go(todo, {dq}, x), late, x, {QV[k]}, hw, hm{', ga' if gate else ''}, go.{k}(todo, f, x, List.reverse(&2, U32, late), {QV[k]}, hw, hm{', ga' if gate else ''}, x1))

'''
        if gate:
            cond=f"Ra.can(x, {W_})" if k=='answer' else 'L.Line.is_over(x)'
            t+=f'''def queue.if.{k}(b: Bool, +q: L.Queue, +f: R.Fix, +x: L.Line, {QP[k]}, {HP}, +e: {{{cond} == b : Bool}}, x1: Ln.Ok(f, x, {OQ('q')})) -> {TK}(f, L.Line.queue.if(b, q, x, {dq}), x, {QV[k]}):
  match b:
    case True{{}}:
      queue.{k}(q, f, x, {QV[k]}, hw, hm, e, x1)
    case False{{}}:
      Tuple{{x1, Tuple{{Ra.grows.same(x, {W_}), {{==}}}}}}

'''

t=t.replace('import ./rows.bend as R\n','import ./rows.bend as R\nimport ./line.bend as Ln\n').replace('import ./rest.bend as Re\nimport ./rest_steps.bend as Rs\n','')
open(B0+'row_line.bend','w').write(t)
