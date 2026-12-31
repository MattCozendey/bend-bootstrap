import re
P='src/Targets/Pair/proofs/link/'
def sub(s,a,b,n=1):
    assert s.count(a)>=1,(a,s.count(a))
    if n: assert s.count(a)==n,(a,s.count(a))
    return s.replace(a,b)
t=open(P+'turns.bend').read()
i=t.index('import Base')
t='''# What can still be said of the calls that the outside has
# ========================================================
#
# As turns.bend, but only an offer of the outside and a call that is with the outside count. So a message for the outside, or an answer of it, makes the number less, and no offer to a role makes it more.

'''+t[i:]
t=sub(t,'''def opens(x: Opt()) -> Nat:''','''def Runs.out(r: L.Runs) -> Nat:
  match r:
    case L.Runs.new{L.Who.out{}}:
      3n
    case L.Runs.at{L.Who.out{}}:
      2n
    case L.Runs.stop{L.Who.out{}}:
      1n
    case _:
      0n

def Call.asks(x: L.Call) -> Bool:
  match x:
    case L.Call{_, w, _, _, _, o, _, _, _, _}:
      o && L.Who.is_same(w, L.Who.out{})

def Call.out(n: U32, +x: L.Call) -> Nat:
  Nat.add(I.one_if(Call.asks(x)), Runs.out(L.Call.runs(x)))

def opens(x: Opt()) -> Nat:''')
t=sub(t,'I.one_if(L.Call.is_open(y))','I.one_if(Call.asks(y))')
t=sub(t,'Sz.Runs.turns(','Runs.out(',0).replace('~Sz.Call.turns','~Call.out')
t=t.replace('import ./sizes.bend as Sz\n','')
assert 'Sz.' not in t
open(P+'outs.bend','w').write(t)

l=open(P+'lessens.bend').read()
i=l.index('import Base'); 
l='''# No step of a row for the outside lets it have more
# ==================================================
#
# As lessens.bend, with the number of outs.bend.

'''+l[i:]
l=l.replace('import ./sizes.bend as Sz\n','').replace('./turns.bend','./outs.bend').replace('Sz.Runs.turns','Tu.Runs.out').replace('Sz.turns(','Tu.of(')
# opened part
l=sub(l,'K.le.refl(I.one_if(o))','K.le.refl(I.one_if(o && L.Who.is_same(w0, L.Who.out{})))',0)
l=sub(l,'K.le.of_zero(I.one_if(o))','K.le.of_zero(I.one_if(o && L.Who.is_same(w0, L.Who.out{})))',0)
l=l.replace('case L.Call{_, _, _, _, _, +o, +r, _, _, _}:','case L.Call{_, +w0, _, _, _, +o, +r, _, _, _}:').replace('case L.Call{_, _, _, _, _, +o, _, _, _, _}:','case L.Call{_, +w0, _, _, _, +o, _, _, _, _}:')
l=sub(l,'''(%Equal.sym(L.Runs, L.Call.runs(x), L.Runs.new{w}, h) : Tu.Le(0n, Tu.Runs.out(_)); {==})''','K.le.of_zero(Tu.Runs.out(L.Call.runs(x)))')
l=sub(l,'''Tu.Le(1n, Tu.Runs.out(_)); {==})''','''Tu.Le(Tu.Runs.out(L.Runs.stop{w}), Tu.Runs.out(_)); stop.at(w))''')
l=sub(l,'''def answer.less(''','''def stop.at(w: L.Who) -> Tu.Le(Tu.Runs.out(L.Runs.stop{w}), Tu.Runs.out(L.Runs.at{w})):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      {==}

def answer.less(''')
# closed
l=sub(l,'h: {L.Call.is_open(x) == True{} : Bool}','h: {Tu.Call.asks(x) == True{} : Bool}',0)
l=l.replace('''      %Equal.sym(Bool, o, True{}, h) : Tu.Le(1n+Tu.Runs.out(r), Nat.add(I.one_if(_), Tu.Runs.out(r)))''','''      %Equal.sym(Bool, o && L.Who.is_same(w0, L.Who.out{}), True{}, h) : Tu.Le(1n+Tu.Runs.out(r), Nat.add(I.one_if(_), Tu.Runs.out(r)))''')
l=l.replace('Nat.add(I.one_if(L.Call.is_open(x)), Tu.Runs.out(L.Call.runs(x)))','Nat.add(I.one_if(Tu.Call.asks(x)), Tu.Runs.out(L.Call.runs(x)))')
l=sub(l,'''def close.spent(+l: L.Link, +c: U32, +h: {L.Call.is_open(L.Link.call(l, c)) == True{} : Bool})''','''def asks.open(x: L.Call, h: {Tu.Call.asks(x) == True{} : Bool}) -> {L.Call.is_open(x) == True{} : Bool}:
  match x:
    case L.Call{_, _, _, _, _, True{}, _, _, _, _}:
      {==}
    case L.Call{_, _, _, _, _, False{}, _, _, _, _}:
      h

def close.spent(+l: L.Link, +c: U32, +h: {Tu.Call.asks(L.Link.call(l, c)) == True{} : Bool})''')
l=sub(l,'%Equal.sym(Bool, L.Call.is_open(x), True{}, h) : Spent(l, L.Link.close.if(_, l, c, x))','%Equal.sym(Bool, L.Call.is_open(x), True{}, asks.open(x, h)) : Spent(l, L.Link.close.if(_, l, c, x))')
# new calls: only to the outside
a=l.index('# LAW: a new call goes out'); b=l.index('# something can be said of the call')
l=l[:a]+'''# LAW: a new call goes out
def is.new(x: L.Call) -> Data:
  {L.Runs.is_new(L.Call.runs(x), L.Who.out{}) == True{} : Bool}

def new.runs(r: L.Runs, h: {L.Runs.is_new(r, L.Who.out{}) == True{} : Bool}) -> {r == L.Runs.new{L.Who.out{}} : L.Runs}:
  match r:
    case L.Runs.new{L.Who.out{}}:
      {==}
    case L.Runs.new{L.Who.one{}}:
      K.ff({L.Runs.new{L.Who.one{}} == L.Runs.new{L.Who.out{}} : L.Runs}, h)
    case L.Runs.new{L.Who.two{}}:
      K.ff({L.Runs.new{L.Who.two{}} == L.Runs.new{L.Who.out{}} : L.Runs}, h)
    case L.Runs.none{}:
      K.ff({L.Runs.none{} == L.Runs.new{L.Who.out{}} : L.Runs}, h)
    case L.Runs.at{+v}:
      K.ff({L.Runs.at{v} == L.Runs.new{L.Who.out{}} : L.Runs}, h)
    case L.Runs.stop{+v}:
      K.ff({L.Runs.stop{v} == L.Runs.new{L.Who.out{}} : L.Runs}, h)

def new.had(x: L.Call, h: is.new(x)) -> Tu.Le(1n+Tu.had(Some{L.Call.with_runs(x, L.Runs.at{L.Who.out{}})}), Tu.had(Some{x})):
  match x:
    case L.Call{+n0, +w0, +t0, +u0, +r0, +o, +r, +a0, +p0, +y0}:
      +i = {I.one_if(o && L.Who.is_same(w0, L.Who.out{})) : Nat}
      %Equal.sym(L.Runs, r, L.Runs.new{L.Who.out{}}, new.runs(r, h)) : Tu.Le(1n+Tu.had(Some{L.Call{n0, w0, t0, u0, r0, o, L.Runs.at{L.Who.out{}}, a0, p0, y0}}), Tu.had(Some{L.Call{n0, w0, t0, u0, r0, o, _, a0, p0, y0}}))
      %K.add.succ(i, 2n) : Tu.Le(_, Nat.add(i, 3n))
      K.le.refl(Nat.add(i, 3n))

def new.less(x: L.Call, h: is.new(x)) -> Tu.Le(2n, Tu.Runs.out(L.Call.runs(x))):
  %Equal.sym(L.Runs, L.Call.runs(x), L.Runs.new{L.Who.out{}}, new.runs(L.Call.runs(x), h)) : Tu.Le(2n, Tu.Runs.out(_))
  {==}

'''+l[b:]
a=l.index('def sent('); b=l.index('# LAW: a call that is over.')
s=l[a:b].replace('+w: L.Who, ','').replace('L.Link.call(l, c)), w)','L.Link.call(l, c)), L.Who.out{})').replace('L.Runs.at{w}','L.Runs.at{L.Who.out{}}').replace('c), w, h)','c), L.Who.out{}, h)').replace('new.less(x, w, h)','new.less(x, h)').replace('new.had(x, w, h)','new.had(x, h)')
l=l[:a]+s+l[b:]
# over: h says that the outside has the call
a=l.index('def goes.some('); b=l.index('def goes.none(')
l=l[:a]+'''def goes.one(m: Tu.Opt(), h: Has(Maybe.default(&2, L.Call, m, L.Call.none()))) -> Tu.Le(1n, Tu.goes(m)):
  match m:
    case Some{_}:
      h
    case None{}:
      h

'''+l[b:]
l=sub(l,'# LAW: a call that is over.','''# the outside has it
def Has(-x: L.Call) -> Data:
  Tu.Le(1n, Tu.Runs.out(L.Call.runs(x)))

# LAW: a call that is over.''')
l=l.replace('{L.Runs.is_none(L.Call.runs(Maybe.default(&2, L.Call, y, L.Call.none()))) == False{} : Bool}','Has(Maybe.default(&2, L.Call, y, L.Call.none()))').replace('{L.Runs.is_none(L.Call.runs(L.Link.call(l, c))) == False{} : Bool}','Has(L.Link.call(l, c))')
open(P+'outs_less.bend','w').write(l)
o=open(P+'outs.bend').read()
o+='''
# what the outside has of a link
def of(l: L.Link) -> Nat:
  total(L.Link.calls(l))
'''
open(P+'outs.bend','w').write(o)
