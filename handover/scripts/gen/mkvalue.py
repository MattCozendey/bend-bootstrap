# sees_value.bend: what the talks see of a step after which a call that is over can have a value
import re,sys
D=sys.argv[1]
s=open(D+'/sees.bend').read()
parts=re.split(r'(?m)^(?=def |type )',s)
names=[re.match(r'(?:def|type) ([\w.]+)',p).group(1) for p in parts[1:]]
body=dict(zip(names,parts[1:]))
want=['tick.at','ticks','less.by','role.open.turn','out.work.turn','role.work.turn','see.keep','out.pick','out.open.turn']
imports=s[s.index('import Base'):s.index('def So(')]
def fix(p):
    p=re.split(r'(?m)^# ',p)[0].rstrip()+'\n\n'
    def r(m):
        n=m.group(1)
        return m.group(0) if n in want or n in('Turns','turn.opn','turn.has') or n not in names else 'Se.'+n+'('
    head,rest=p.split('(',1)
    return head+'('+re.sub(r'(?<![\w.])([A-Za-z][\w.]*)\(',r,re.sub(r'(?<![\w.])Opn\.t(?=\))','Se.Opn.t',rest))
out='''# What the talks see when a call gets a value
# ===========================================
#
# Written by mkvalue.py from sees.bend. The same steps, but a call that is done can have a new value: no table of a talk shows it.

'''+imports.rstrip()+'''
import ./sees.bend as Se

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Turns(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us()) -> Data:
  Ev.Every(k => Tc.Turn.on(True{}, l, m, cut, done, k))

def on.opn(-b: Bool, -l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), -k: U32, h: Tc.Turn.on(b, l, m, cut, done, k)) -> {Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}:
  match h:
    case Tuple{a, _}:
      a

def on.has(-b: Bool, -l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), -k: U32, h: Tc.Turn.on(b, l, m, cut, done, k)) -> {Tc.has(m, k) == Tb.pick(Tc.Has, I.has(done, k), None{}, Tc.has(l, k)) : Maybe<&2, Tc.Has>}:
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def turn.opn(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Turns(l, m, cut, done), k: U32) -> {Tc.opn(m, k) == Tb.pick(Tc.Opn, I.has(cut, k), None{}, Tc.opn(l, k)) : Maybe<&2, Tc.Opn>}:
  on.opn(True{}, l, m, cut, done, k, Ev.out(j => Tc.Turn.on(True{}, l, m, cut, done, j), t, k))

def turn.has(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Turns(l, m, cut, done), k: U32) -> {Tc.has(m, k) == Tb.pick(Tc.Has, I.has(done, k), None{}, Tc.has(l, k)) : Maybe<&2, Tc.Has>}:
  on.has(True{}, l, m, cut, done, k, Ev.out(j => Tc.Turn.on(True{}, l, m, cut, done, j), t, k))

'''+''.join(fix(body[n]) for n in names if n in want)
open(D+'/sees_value.bend','w').write(out.rstrip()+'\n')
# talk_value.bend
s=open(D+'/talk_over.bend').read()
parts=re.split(r'(?m)^(?=def |type )',s)
names=[re.match(r'(?:def|type) ([\w.]+)',p).group(1) for p in parts[1:]]
body=dict(zip(names,parts[1:]))
want=['Over','over.know','over.goal','over.role','over.out','over.each','over.if','others.over','own.over']
imports=s[s.index('import Base'):s.index('def So(')]
def fix2(p):
    p=fix(p)
    p=p.replace('Tc.Turn(l, m, cut, [c])','Turned(l, m, cut, [c])')
    p=re.sub(r'Se\.((role|out)\.(open|work)\.turn)\(',r'Sv.\1(',p)
    p=p.replace('En.side.turn(','side.turn(').replace('Ov.turn.every(','turned(').replace('Se.Turns(','Sv.Turns(')
    p=p.replace('Se.role.open.over(','role.open.over(')
    return p
def fix(p):
    p=re.split(r'(?m)^# ',p)[0].rstrip()+'\n\n'
    def r(m):
        n=m.group(1)
        return m.group(0) if n in want or n not in names else 'To.'+n+'('
    head,rest=p.split('(',1) if p.startswith('def') else (p,None)
    if rest is None: return p
    return head+'('+re.sub(r'(?<![\w.])([A-Za-z][\w.]*)\(',r,rest)
out='''# A call is over, and can have a value
# ====================================
#
# Written by mkvalue.py from talk_over.bend, for a step after which the call that is over can have a value.

'''+imports.rstrip()+'''
import ./sees_value.bend as Sv
import ./talk_over.bend as To

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# a call that is done can have a value now
def Turned(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us()) -> Data:
  Tc.Turns(True{}, l, m, cut, done)

def side.turn(+l: L.Link, +m: L.Link, -cut: L.Us(), -done: L.Us(), +w: L.Who, t: Turned(l, m, cut, done)) -> {Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}:
  match t:
    case Tuple{e, _}:
      %En.side.calm(m, w) : {_ == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}
      %En.side.calm(l, w) : {En.calm.at(Tc.calm(m), w) == _ : Tc.CalmSide}
      Equal.cong(Tc.Calm, Tc.CalmSide, z => En.calm.at(z, w), Tc.calm(m), Tc.calm(l), e)

def turned(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Turned(l, m, cut, done)) -> Sv.Turns(l, m, cut, done):
  match t:
    case Tuple{_, e}:
      e

'''
ro=re.split(r'(?m)^# ',re.search(r'(?ms)^def role\.open\.over\(.*?(?=^def |\Z)',open(D+'/sees.bend').read()).group(0))[0]
sn=[re.match(r'(?:def|type) ([\w.]+)',p).group(1) for p in re.split(r'(?m)^(?=def |type )',open(D+'/sees.bend').read())[1:]]
head,rest=ro.split('(',1)
def r3(m):
    n=m.group(1)
    if n in('Turns','role.open.turn'): return 'Sv.'+n+'('
    return 'Se.'+n+'(' if n in sn else m.group(0)
out+=head+'('+re.sub(r'(?<![\w.])([A-Za-z][\w.]*)\(',r3,rest).rstrip()+'\n\n'
out+=''.join(fix2(body[n]) for n in names if n in want)
open(D+'/talk_value.bend','w').write(out.rstrip()+'\n')
