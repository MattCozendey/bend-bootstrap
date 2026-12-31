# writes src/Compiler/Select/proofs/lanes_flag.bend: the defs with one case for each instruction are made here
one={'open':('{+a, +d}',2),'split':('{+z, +a, +d}',2),'unpair':('{+a, +d}',3),'pair':('{+z, +a, +d}',2),'data':('{+a, +d}',0),'rfl':('{+a, +d}',0),'norm':('{+a, +d}',1)}
at={'open':'a','split':'a','unpair':'a','pair':'a','data':'a','rfl':'a','norm':'a','mat':'a','more':'a','num':'a','test':'a b','len':'a','at':'a k i','put':'a k i x','arm':'a'}
two={'mat':('{+a, +z, +h, +m}',0),'more':('{+a, +h, +m}',0),'num':('{+z, +a, +h, +m}',0),'test':('{+z, +a, +b, +h, +m}',0),'len':('{+a, +h, +m}',1),'at':('{+a, +k, +i, +h, +m}',1),'put':('{+a, +k, +i, +x, +h, +m}',1)}
armp='{+a, +z, +r, +h, +o, +m}'
leaf={'ret':'{_}','eval':'{_}','app':'{_, _, _}','apply':'{_, _, _}','jump':'{_, _}','min':'{_, _}','stuck':'{}'}
there=lambda k:' && '.join(f'Nc.Atom.is_there({v}, hs)' for v in at[k].split())
nn=lambda k:'n' if k==0 else f'{k}n+n'
val=lambda p:p.replace('+','')
S=lambda c,n,ws:f'Nc.Code.scan({c}, {n}, hs, {ws})'
o=[];w=o.append
w('''# which pushed frame is the one of the call beside
# ================================================
#
# The machine sees only the names of the frames above the one that waited (Select/forks.bend: Block.sure). A frame with
# such a name is the one of the call beside that Frame.beside finds, for the helper and for the owner.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/calls.bend as Nc
import ../../Native/proofs/alike.bend as A
import ../../Native/proofs/acts.bend as Ac
import ../../Native/proofs/exits.bend as Ex
import ../../Native/proofs/scan.bend as Sc
import ../../Native/proofs/one.bend as On
import ../../Native/proofs/walk.bend as Wa
import ../../Native/proofs/reach.bend as Re
import ../../Native/proofs/waits.bend as Wt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/vals.bend as Vs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../forks.bend as Fo
import ./lanes_calls.bend as C

def P(c: Fl.Code, +g: Nt.Fn) -> Nat:
  Fo.Code.pushes(c, g)

def N(ws: Sc.Ws(), +g: Nt.Fn) -> Nat:
  Fo.Rejoins.count(ws, g)

def One(f: Nt.Fn, g: Nt.Fn) -> Nat:
  Bool.pick(Nat, Nt.Fn.is_eq(f, g), 1n, 0n)

# Numbers
# -------

def le.cancel(a: Nat, -b: Nat, -c: Nat, h: Gc.Le(Nat.add(a, b), Nat.add(a, c))) -> Gc.Le(b, c):
  match a:
    case 0n:
      h
    case 1n+p:
      le.cancel(p, b, c, h)

# a + (b + c) in place of (a + b) + c, on the left and on the right
def le.left(+a: Nat, +b: Nat, +c: Nat, -d: Nat, h: Gc.Le(Nat.add(Nat.add(a, b), c), d)) -> Gc.Le(Nat.add(a, Nat.add(b, c)), d):
  %K.add.assoc(a, b, c) : Gc.Le(_, d)
  h

def le.right(+a: Nat, +b: Nat, +c: Nat, -d: Nat, h: Gc.Le(d, Nat.add(a, Nat.add(b, c)))) -> Gc.Le(d, Nat.add(Nat.add(a, b), c)):
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), K.add.assoc(a, b, c)) : Gc.Le(d, _)
  h

def none.of(+p: Nat, +w: Nat, h: Gc.Le(Nat.add(p, w), w)) -> {p == 0n : Nat}:
  K.le.zero(p, le.cancel(w, p, 0n, (%K.add.comm(p, w) : Gc.Le(_, Nat.add(w, 0n)); %Equal.sym(Nat, Nat.add(w, 0n), w, K.add.zero(w)) : Gc.Le(Nat.add(p, w), _); h)))

def add.none(a: Nat, b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> K.P2({a == 0n : Nat}, {b == 0n : Nat}):
  match a:
    case 0n:
      ({==}, h)
    case 1n+(+p):
      K.zero.succ(K.P2({1n+p == 0n : Nat}, {b == 0n : Nat}), Nat.add(p, b), Equal.sym(Nat, 1n+Nat.add(p, b), 0n, h))

# What a scan lists
# -----------------

def Few(-s: Nc.Reads, +p: Nat, +ws: Sc.Ws(), +g: Nt.Fn) -> Data:
  Gc.Le(N(Sc.W(s), g), Nat.add(p, N(ws, g)))

def use.count(b: Bool, -s: Nc.Reads, +ws: Sc.Ws(), +p: Nat, +g: Nt.Fn, h: Few(s, p, ws, g)) -> Few(Nc.Reads.use(b, s, ws), p, ws, g):
  match b:
    case True{}:
      h
    case False{}:
      K.le.right(p, N(ws, g))

def op.count(+b: Bool, m: Maybe<&2, Nc.Holes()>, more: Nc.Holes() -> Nc.Reads, +ws: Sc.Ws(), +p: Nat, +g: Nt.Fn, h: @+k: Nc.Holes() -> Few(more(k), p, ws, g)) -> Few(Nc.Reads.op(b, m, more, ws), p, ws, g):
  match m:
    case Some{+k}:
      %Equal.sym(Sc.Ws(), Sc.W(Nc.Reads.hide(b, more(k))), Sc.W(more(k)), Wt.hide.waits(b, more(k))) : Gc.Le(N(_, g), Nat.add(p, N(ws, g)))
      h(k)
    case None{}:
      K.le.right(p, N(ws, g))

def push.more(+o: Nat, +p: Nat, +w: Nat, -n: Nat, h: Gc.Le(n, Nat.add(p, w))) -> Gc.Le(n, Nat.add(Nat.add(o, p), w)):
  le.right(o, p, w, n, K.le.trans(n, Nat.add(p, w), Nat.add(o, Nat.add(p, w)), h, K.le.right(o, Nat.add(p, w))))

def push.count(s: Nc.Reads, +f: Nt.Fn, -as: List<&2, Fl.Atom>, -hs: Nc.Holes(), +ws: Sc.Ws(), +p: Nat, +g: Nt.Fn, h: Few(s, p, ws, g)) -> Few(Nc.Reads.push(f, as, hs, s, ws), Nat.add(One(f, g), p), ws, g):
  match s:
    case Nc.Reads{True{}, True{}, _}:
      le.right(One(f, g), p, N(ws, g), Nat.add(One(f, g), N(ws, g)), K.le.mono(One(f, g), N(ws, g), Nat.add(p, N(ws, g)), K.le.right(p, N(ws, g))))
    case Nc.Reads{True{}, False{}, +rs}:
      push.more(One(f, g), p, N(ws, g), N(rs, g), h)
    case Nc.Reads{False{}, True{}, +rs}:
      push.more(One(f, g), p, N(ws, g), N(rs, g), h)
    case Nc.Reads{False{}, False{}, +rs}:
      push.more(One(f, g), p, N(ws, g), N(rs, g), h)

def two.count(h: Sc.Ws() -> Nc.Reads, m: Nc.Reads, +ws: Sc.Ws(), +ph: Nat, +pm: Nat, +g: Nt.Fn, ch: @+us: Sc.Ws() -> Few(h(us), ph, us, g), cm: Few(m, pm, ws, g)) -> Few(Nc.Reads.both(h, m), Nat.add(ph, pm), ws, g):
  %Equal.sym(Sc.Ws(), Sc.W(Nc.Reads.both(h, m)), Sc.W(h(Sc.W(m))), Wt.both.waits(h, m)) : Gc.Le(N(_, g), Nat.add(Nat.add(ph, pm), N(ws, g)))
  le.right(ph, pm, N(ws, g), N(Sc.W(h(Sc.W(m))), g), K.le.trans(N(Sc.W(h(Sc.W(m))), g), Nat.add(ph, N(Sc.W(m), g)), Nat.add(ph, Nat.add(pm, N(ws, g))), ch(Sc.W(m)), K.le.mono(ph, N(Sc.W(m), g), Nat.add(pm, N(ws, g)), cm)))

def Rest(o: Fl.Code, m: Fl.Code, +n: Nat, +hs: Nc.Holes(), +ws: Sc.Ws()) -> Nc.Reads:
  Nc.Reads.both(u => Nc.Code.scan(o, n, hs, u), Nc.Code.scan(m, n, hs, ws))

# a name is listed at most as often as it is pushed
def scan.count(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +ws: Sc.Ws(), +g: Nt.Fn) -> Few(Nc.Code.scan(c, n, hs, ws), P(c, g), ws, g):
  match c:
    case Fl.Code.push{+f, +as, +d}:
      push.count(Nc.Code.scan(d, n, hs, ws), f, as, hs, ws, P(d, g), g, scan.count(d, n, hs, ws, g))
    case Fl.Code.op{+o, +d}:
      op.count(Nc.Op.is_there(o, hs), Nc.Op.holes(o, n, hs), h => Nc.Code.scan(d, 1n+n, h, ws), ws, P(d, g), g, +h => scan.count(d, 1n+n, h, ws, g))''')
for k,(p,v) in one.items():
    w(f'''    case Fl.Code.{k}{p}:
      use.count({there(k)}, {S('d',nn(v),'ws')}, ws, P(d, g), g, scan.count(d, {nn(v)}, hs, ws, g))''')
for k,(p,v) in two.items():
    w(f'''    case Fl.Code.{k}{p}:
      use.count({there(k)}, Nc.Reads.both(u => {S('h',nn(v),'u')}, {S('m','n','ws')}), ws, Nat.add(P(h, g), P(m, g)), g,
        two.count(u => {S('h',nn(v),'u')}, {S('m','n','ws')}, ws, P(h, g), P(m, g), g, +us => scan.count(h, {nn(v)}, hs, us, g), scan.count(m, n, hs, ws, g)))''')
H='Nat.add(r, n)'
w(f'''    case Fl.Code.arm{armp}:
      use.count(Nc.Atom.is_there(a, hs), Nc.Reads.both(u => {S('h',H,'u')}, Rest(o, m, n, hs, ws)), ws, Nat.add(P(h, g), Nat.add(P(o, g), P(m, g))), g,
        two.count(u => {S('h',H,'u')}, Rest(o, m, n, hs, ws), ws, P(h, g), Nat.add(P(o, g), P(m, g)), g, +us => scan.count(h, {H}, hs, us, g),
          two.count(u => {S('o','n','u')}, {S('m','n','ws')}, ws, P(o, g), P(m, g), g, +us => scan.count(o, n, hs, us, g), scan.count(m, n, hs, ws, g))))''')
for k,p in leaf.items():
    w(f'''    case Fl.Code.{k}{p}:
      K.le.refl(N(ws, g))''')
w('''
# Codes that list each push of a name
# -----------------------------------

# s lists the name g as often as p, besides those of ws
def Full.of(-s: Sc.Ws() -> Nc.Reads, +p: Nat, +g: Nt.Fn) -> Data:
  Hp.Ex(Sc.Ws(), ws => Gc.Le(Nat.add(p, N(ws, g)), N(Sc.W(s(ws)), g)))

def Full(+c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +g: Nt.Fn) -> Data:
  Full.of(ws => Nc.Code.scan(c, n, hs, ws), P(c, g), g)

def Zero(+c: Fl.Code, +g: Nt.Fn) -> Data:
  {P(c, g) == 0n : Nat}

def used(b: Bool, -s: Sc.Ws() -> Nc.Reads, -p: Nat, -g: Nt.Fn, t: A.T(b), h: Full.of(ws => Nc.Reads.use(b, s(ws), ws), p, g)) -> Full.of(s, p, g):
  match b:
    case True{}:
      h
    case False{}:
      K.ff(Full.of(s, p, g), t)

def unused(b: Bool, -s: Sc.Ws() -> Nc.Reads, +p: Nat, +g: Nt.Fn, t: A.F(b), h: Full.of(ws => Nc.Reads.use(b, s(ws), ws), p, g)) -> {p == 0n : Nat}:
  match b:
    case True{}:
      K.ft({p == 0n : Nat}, t)
    case False{}:
      (+ws, le) = h
      none.of(p, N(ws, g), le)

def left.full(h: Sc.Ws() -> Nc.Reads, m: Sc.Ws() -> Nc.Reads, +ph: Nat, +pm: Nat, +g: Nt.Fn, cm: @+us: Sc.Ws() -> Few(m(us), pm, us, g), f: Full.of(ws => Nc.Reads.both(h, m(ws)), Nat.add(ph, pm), g)) -> Full.of(h, ph, g):
  (+ws, le) = f
  (Sc.W(m(ws)), K.le.trans(Nat.add(ph, N(Sc.W(m(ws)), g)), Nat.add(ph, Nat.add(pm, N(ws, g))), N(Sc.W(h(Sc.W(m(ws)))), g), K.le.mono(ph, N(Sc.W(m(ws)), g), Nat.add(pm, N(ws, g)), cm(ws)),
    le.left(ph, pm, N(ws, g), N(Sc.W(h(Sc.W(m(ws)))), g), (%Wt.both.waits(h, m(ws)) : Gc.Le(Nat.add(Nat.add(ph, pm), N(ws, g)), N(_, g)); le))))

def right.full(h: Sc.Ws() -> Nc.Reads, m: Sc.Ws() -> Nc.Reads, +ph: Nat, +pm: Nat, +g: Nt.Fn, ch: @+us: Sc.Ws() -> Few(h(us), ph, us, g), f: Full.of(ws => Nc.Reads.both(h, m(ws)), Nat.add(ph, pm), g)) -> Full.of(m, pm, g):
  (+ws, le) = f
  (ws, le.cancel(ph, Nat.add(pm, N(ws, g)), N(Sc.W(m(ws)), g), K.le.trans(Nat.add(ph, Nat.add(pm, N(ws, g))), N(Sc.W(h(Sc.W(m(ws)))), g), Nat.add(ph, N(Sc.W(m(ws)), g)),
    le.left(ph, pm, N(ws, g), N(Sc.W(h(Sc.W(m(ws)))), g), (%Wt.both.waits(h, m(ws)) : Gc.Le(Nat.add(Nat.add(ph, pm), N(ws, g)), N(_, g)); le)), ch(Sc.W(m(ws))))))

def Full.kid(y: Ac.Kid, +n: Nat, +hs: Nc.Holes(), +g: Nt.Fn) -> Data:
  match y:
    case Ac.Kid{+c, +k}:
      Full(c, Nat.add(k, n), hs, g)

def full.move(+x: Ac.Kid, +y: Ac.Kid, +n: Nat, +hs: Nc.Holes(), +g: Nt.Fn, e: {Some{x} == Some{y} : Maybe<&2, Ac.Kid>}, h: Full.kid(x, n, hs, g)) -> Full.kid(y, n, hs, g):
  %K.some.inj(Ac.Kid, x, y, e) : Full.kid(_, n, hs, g)
  h

# a cell, with a hole or without: k are the holes after it
def op.full(+o: Fl.Op, +d: Fl.Code, +n: Nat, +hs: Nc.Holes(), +k: Nc.Holes(), +g: Nt.Fn, e: {Nc.Op.holes(o, n, hs) == Some{k} : Maybe<&2, Nc.Holes()>}, h: Full(Fl.Code.op{o, d}, n, hs, g)) -> Full(d, 1n+n, k, g):
  (+ws, le) = h
  (ws, (%Wt.hide.waits(Nc.Op.is_there(o, hs), Nc.Code.scan(d, 1n+n, k, ws)) : Gc.Le(Nat.add(P(d, g), N(ws, g)), N(_, g));
    %e : Gc.Le(Nat.add(P(d, g), N(ws, g)), N(Sc.W(Nc.Reads.op(Nc.Op.is_there(o, hs), _, h0 => Nc.Code.scan(d, 1n+n, h0, ws), ws)), g)); le))

def there.holes(+o: Fl.Op, +n: Nat, +hs: Nc.Holes(), t: A.T(Nc.Op.is_there(o, hs))) -> {Nc.Op.holes(o, n, hs) == Some{hs} : Maybe<&2, Nc.Holes()>}:
  %Equal.sym(Bool, Nc.Op.is_there(o, hs), True{}, t) : {Nc.Op.holes.if(_, Nc.Op.is_cell(o), n, hs) == Some{hs} : Maybe<&2, Nc.Holes()>}
  {==}

def cell.holes(+o: Fl.Op, +n: Nat, +hs: Nc.Holes(), t: A.F(Nc.Op.is_there(o, hs)), c: A.T(Nc.Op.is_cell(o))) -> {Nc.Op.holes(o, n, hs) == Some{Con{n, hs}} : Maybe<&2, Nc.Holes()>}:
  %Equal.sym(Bool, Nc.Op.is_there(o, hs), False{}, t) : {Nc.Op.holes.if(_, Nc.Op.is_cell(o), n, hs) == Some{Con{n, hs}} : Maybe<&2, Nc.Holes()>}
  %Equal.sym(Bool, Nc.Op.is_cell(o), True{}, c) : {Nc.Op.holes.if(False{}, _, n, hs) == Some{Con{n, hs}} : Maybe<&2, Nc.Holes()>}
  {==}

def no.holes(+o: Fl.Op, +n: Nat, +hs: Nc.Holes(), t: A.F(Nc.Op.is_there(o, hs)), c: A.F(Nc.Op.is_cell(o))) -> {Nc.Op.holes(o, n, hs) == None{} : Maybe<&2, Nc.Holes()>}:
  %Equal.sym(Bool, Nc.Op.is_there(o, hs), False{}, t) : {Nc.Op.holes.if(_, Nc.Op.is_cell(o), n, hs) == None{} : Maybe<&2, Nc.Holes()>}
  %Equal.sym(Bool, Nc.Op.is_cell(o), False{}, c) : {Nc.Op.holes.if(False{}, _, n, hs) == None{} : Maybe<&2, Nc.Holes()>}
  {==}

def op.none(+o: Fl.Op, +d: Fl.Code, +n: Nat, +hs: Nc.Holes(), +g: Nt.Fn, e: {Nc.Op.holes(o, n, hs) == None{} : Maybe<&2, Nc.Holes()>}, h: Full(Fl.Code.op{o, d}, n, hs, g)) -> Zero(d, g):
  (+ws, le) = h
  none.of(P(d, g), N(ws, g), (%e : Gc.Le(Nat.add(P(d, g), N(ws, g)), N(Sc.W(Nc.Reads.op(Nc.Op.is_there(o, hs), _, h0 => Nc.Code.scan(d, 1n+n, h0, ws), ws)), g)); le))

# c goes on with y and used no hole
def kid.full(c: Fl.Code, i: Nat, +y: Ac.Kid, +n: Nat, +hs: Nc.Holes(), +g: Nt.Fn, +t: A.T(Ac.Head(c, hs)), e: {Ac.Kid.at(c, i) == Some{y} : Maybe<&2, Ac.Kid>}, h: Full(c, n, hs, g)) -> Full.kid(y, n, hs, g):
  match c i:''')
def none(k,p,i,R): w(f'''    case Fl.Code.{k}{p} {i}:
      K.none.some(Ac.Kid, {R}, y, e)''')
def cases(R,mk,extra=''):
    w(f'''    case Fl.Code.op{{+o, +d}} 0n:
      {mk('op',0)}'''); none('op','{_, _}','1n+_',R)
    none('push','{_, _, _}','_',R)
    for k,(p,v) in one.items():
        w(f'''    case Fl.Code.{k}{p} 0n:
      {mk(k,0)}'''); none(k,'{'+', '.join('_' for _ in p.split(','))+'}','1n+_',R)
    for k,(p,v) in two.items():
        for i in (0,1):
            w(f'''    case Fl.Code.{k}{p} {i}n:
      {mk(k,i)}''')
        none(k,'{'+', '.join('_' for _ in p.split(','))+'}','2n+_',R)
    for i in (0,1,2):
        w(f'''    case Fl.Code.arm{armp} {i}n:
      {mk('arm',i)}''')
    none('arm','{_, _, _, _, _, _}','3n+_',R)
    for k,p in leaf.items(): none(k,p,'_',R)
def mv(c,v,b): return f'full.move(Ac.Kid{{{c}, {v}}}, y, n, hs, g, e, {b})'
def full(k,i):
    if k=='op': return mv('d','1n','op.full(o, d, n, hs, hs, g, there.holes(o, n, hs, t), h)')
    if k in one:
        v=one[k][1]; return mv('d',f'{v}n',f"used({there(k)}, ws => {S('d',nn(v),'ws')}, P(d, g), g, t, h)")
    if k in two:
        v=two[k][1]; fh=f"u => {S('h',nn(v),'u')}"; fm=f"u => {S('m','n','u')}"
        u=f"used({there(k)}, ws => Nc.Reads.both({fh}, {S('m','n','ws')}), Nat.add(P(h, g), P(m, g)), g, t, h0)"
        if i==0: return mv('h',f'{v}n',f"left.full({fh}, {fm}, P(h, g), P(m, g), g, +us => scan.count(m, n, hs, us, g), {u})")
        return mv('m','0n',f"right.full({fh}, {fm}, P(h, g), P(m, g), g, +us => scan.count(h, {nn(v)}, hs, us, g), {u})")
    fh=f"u => {S('h',H,'u')}"; fr="u => Rest(o, m, n, hs, u)"; pr='Nat.add(P(o, g), P(m, g))'
    u=f"used(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both({fh}, Rest(o, m, n, hs, ws)), Nat.add(P(h, g), {pr}), g, t, h0)"
    fo=f"u => {S('o','n','u')}"; fm=f"u => {S('m','n','u')}"
    if i==0: return mv('h','r',f"left.full({fh}, {fr}, P(h, g), {pr}, g, +us => two.count({fo}, {S('m','n','us')}, us, P(o, g), P(m, g), g, +vs => scan.count(o, n, hs, vs, g), scan.count(m, n, hs, us, g)), {u})")
    r=f"right.full({fh}, {fr}, P(h, g), {pr}, g, +us => scan.count(h, {H}, hs, us, g), {u})"
    if i==1: return mv('o','0n',f"left.full({fo}, {fm}, P(o, g), P(m, g), g, +us => scan.count(m, n, hs, us, g), {r})")
    return mv('m','0n',f"right.full({fo}, {fm}, P(o, g), P(m, g), g, +us => scan.count(o, n, hs, us, g), {r})")
n0=len(o); cases('Full.kid(y, n, hs, g)',full)
for j in range(n0,len(o)):  # the code h hides the proof h: the proof is h0 there
    pass
o[n0-1]=o[n0-1].replace('h: Full(c, n, hs, g))','h0: Full(c, n, hs, g))')
for j in range(n0,len(o)):
    if 'Fl.Code.op{' in o[j] or any(f'Fl.Code.{k}{{' in o[j] for k in one): o[j]=o[j].replace(', t, h)',', t, h0)').replace('t), h)','t), h0)')
w('''
# a code that pushes no g goes on with codes that push none
def kid.zero(c: Fl.Code, i: Nat, +y: Ac.Kid, +g: Nt.Fn, e: {Ac.Kid.at(c, i) == Some{y} : Maybe<&2, Ac.Kid>}, +z: Zero(c, g)) -> Zero.kid(y, g):
  match c i:''')
def zm(c,v,b): return f'zero.move(Ac.Kid{{{c}, {v}}}, y, g, e, {b})'
def zero(k,i):
    if k=='op': return zm('d','1n','z')
    if k in one: return zm('d',f'{one[k][1]}n','z')
    ab="{P(h, g) == 0n : Nat}, {P(m, g) == 0n : Nat}, add.none(P(h, g), P(m, g), z0)"
    if k in two: return zm('h',f'{two[k][1]}n',f'K.p2.fst({ab})') if i==0 else zm('m','0n',f'K.p2.snd({ab})')
    pr='Nat.add(P(o, g), P(m, g))'; ab=f"{{P(h, g) == 0n : Nat}}, {{{pr} == 0n : Nat}}, add.none(P(h, g), {pr}, z0)"
    if i==0: return zm('h','r',f'K.p2.fst({ab})')
    cd=f"{{P(o, g) == 0n : Nat}}, {{P(m, g) == 0n : Nat}}, add.none(P(o, g), P(m, g), K.p2.snd({ab}))"
    return zm('o','0n',f'K.p2.fst({cd})') if i==1 else zm('m','0n',f'K.p2.snd({cd})')
n1=len(o); cases('Zero.kid(y, g)',zero)
o[n1-1]=o[n1-1].replace('+z: Zero(c, g)','+z0: Zero(c, g)').replace('''
# a code that pushes no g''','''
def Zero.kid(y: Ac.Kid, +g: Nt.Fn) -> Data:
  match y:
    case Ac.Kid{+c, _}:
      Zero(c, g)

def zero.move(+x: Ac.Kid, +y: Ac.Kid, +g: Nt.Fn, e: {Some{x} == Some{y} : Maybe<&2, Ac.Kid>}, h: Zero.kid(x, g)) -> Zero.kid(y, g):
  %K.some.inj(Ac.Kid, x, y, e) : Zero.kid(_, g)
  h

# a code that pushes no g''',1)
for j in range(n1,len(o)): o[j]=o[j].replace(', e, z)',', e, z0)')
w('''
# the code c uses a hole: nothing is listed behind it, so it pushes no g
def head.zero(c: Fl.Code, +n: Nat, +hs: Nc.Holes(), +g: Nt.Fn, t: A.F(Ac.Head(c, hs)), s: A.T(Re.Stops(c)), h0: Full(c, n, hs, g)) -> Zero(c, g):
  match c:
    case Fl.Code.op{+o, +d}:
      op.none(o, d, n, hs, g, no.holes(o, n, hs, t, K.not.t(Nc.Op.is_cell(o), s)), h0)
    case Fl.Code.push{+f, +as, +d}:
      K.ff(Zero(Fl.Code.push{f, as, d}, g), s)''')
for k,(p,v) in one.items():
    w(f'''    case Fl.Code.{k}{p}:
      unused({there(k)}, ws => {S('d',nn(v),'ws')}, P(d, g), g, t, h0)''')
for k,(p,v) in two.items():
    w(f'''    case Fl.Code.{k}{p}:
      unused({there(k)}, ws => Nc.Reads.both(u => {S('h',nn(v),'u')}, {S('m','n','ws')}), Nat.add(P(h, g), P(m, g)), g, t, h0)''')
w(f'''    case Fl.Code.arm{armp}:
      unused(Nc.Atom.is_there(a, hs), ws => Nc.Reads.both(u => {S('h',H,'u')}, Rest(o, m, n, hs, ws)), Nat.add(P(h, g), Nat.add(P(o, g), P(m, g))), g, t, h0)''')
for k,p in leaf.items():
    w(f'''    case Fl.Code.{k}{p}:
      {{==}}''')
w('''
# What a code can do
# --------------

def Push(+c: Fl.Code) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(List<&2, Fl.Atom>, as => Hp.Ex(Fl.Code, d => {c == Fl.Code.push{f, as, d} : Fl.Code})))

# c stays in its block, leaves it, or pushes a frame
def Way(+c: Fl.Code) -> Data:
  Gc.Alt(K.P2(A.T(Ac.Head(c, Nil{})), K.P2(A.F(Ex.Leaver(c)), A.T(Bool.or(Re.Stops(c), Is.op(c))))), Gc.Alt(A.T(Ex.Leaver(c)), Push(c)))

def way(c: Fl.Code) -> Way(c):
  match c:
    case Fl.Code.op{+o, _}:
      Inl{(On.op.nil(o), ({==}, K.or.t(Bool.not(Nc.Op.is_cell(o)))))}
    case Fl.Code.push{+f, +as, +d}:
      Inr{Inr{(f, (as, (d, {==})))}}''')
def alln(k):
    vs=at[k].split(); t=f'On.atom.nil({vs[0]})'; e=f'Nc.Atom.is_there({vs[0]}, Nil{{}})'
    for v in vs[1:]:
        t=f'K.and.i({e}, Nc.Atom.is_there({v}, Nil{{}}), {t}, On.atom.nil({v}))'; e+=f' && Nc.Atom.is_there({v}, Nil{{}})'
    return t
for k,(p,v) in list(one.items())+list(two.items())+[('arm',(armp,0))]:
    w(f'''    case Fl.Code.{k}{p}:
      Inl{{({alln(k)}, ({{==}}, {{==}}))}}''')
for k,p in leaf.items():
    w(f'''    case Fl.Code.{k}{p}:
      Inr{{Inl{{{{==}}}}}}''')
t='\n'.join(o)+'\n'
t=t.replace('def Way(+c','def Is.op(c: Fl.Code) -> Bool:\n  match c:\n    case Fl.Code.op{_, _}:\n      True{}\n    case _:\n      False{}\n\n# c stays in its block, leaves it, or pushes a frame\ndef Way(+c').replace('''# c stays in its block, leaves it, or pushes a frame
def Is.op''','def Is.op')
import os
tail=os.path.join(os.path.dirname(__file__),'lanes-native-flagtail.bend')
if os.path.exists(tail): t+=open(tail,encoding='utf8').read()
open('src/Compiler/Select/proofs/lanes_flag.bend','w',encoding='utf8',newline='\n').write(t)
