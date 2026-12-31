# writes stops.bend: the loop Link.stops
B='WORKTREE/src/Targets/Pair/proofs/link/'
MID=['d','g','h','zs','rs','os','ps','bs','ov','di']
TY={'d':'I.Items()','g':'I.Ranks()','h':'Re.Held','ov':'Maybe<&2, L.Who>','di':'Maybe<&2, L.Who>'}
m=lambda n:f'Mid.{n}(q)'
LISTS=lambda cs:', '.join([cs]+[m(n) for n in ('zs','rs','os','ps','bs','ov','di')])
PRE='l, Mid.d(q), Mid.g(q), c'
REC='node, w1, t0, under, root'
o='''# The calls that nobody needs are stopped, and all that they offered
# ===================================================================
#
# Written by mkstops.py. Link.stops keeps the invariant, and stops all of its list. The number of the calls that are still to be stopped, and of the parts of all calls that somebody runs, gets
# less with each step. So the fuel is enough.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./keys.bend as Ks
import ./atoms.bend as At
import ./totals.bend as To
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./traces.bend as Tc
import ./answer.bend as An
import ./stop_new.bend as Sn
import ./stop_at.bend as Sa
import ./stop_no.bend as So

# What stays in a loop
# --------------------

type Mid is Data:
  Mid{'''+', '.join(f"{n}: {TY.get(n,'L.Us()')}" for n in MID)+'''}
'''
for i,n in enumerate(MID):
    o+=f"\ndef Mid.{n}(q: Mid) -> {TY.get(n,'L.Us()')}:\n  match q:\n    case Mid{{{', '.join(n if j==i else '_' for j in range(len(MID)))}}}:\n      {n}\n"
o+=f'''
def Mid.x(+q: Mid, cs: L.Us()) -> I.X:
  I.X{{{LISTS('cs')}}}

def Spots(-l: L.Link, +q: Mid, +cs: L.Us()) -> Data:
  W.Spots(y => I.Local(l, Mid.d(q), Mid.g(q), I.X{{{LISTS('cs')}}}, y))

# the link in the middle of a step. cs: the calls that are still to be stopped
def Fine(+l: L.Link, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat) -> Data:
  K.P2(Spots(l, q, cs), Rs.Rest(l, Mid.h(q), p, o))

# How much is left to do
# ----------------------

def Runs.is_at(r: L.Runs) -> Bool:
  match r:
    case L.Runs.at{{_}}:
      True{{}}
    case L.Runs.new{{_}}:
      False{{}}
    case L.Runs.stop{{_}}:
      False{{}}
    case L.Runs.none{{}}:
      False{{}}

def due(u: U32, +x: L.Call) -> Nat:
  Bool.pick(Nat, Runs.is_at(L.Call.runs(x)), W.call.parts(0, x), 0n)

def left(t: L.Dict(L.Call)) -> Nat:
  I.sum(~L.Call, ~due, t, 0)

def length(cs: L.Us()) -> Nat:
  List.length(&2, U32, cs)

def length.go(t: L.Marks(), +at: U32, +by: U32, +acc: L.Us()) -> {{length(Tr.Tree.keys.go(~Unit, t, at, by, acc)) == Nat.add(W.count(~Unit, t), length(acc)) : Nat}}:
  match t:
    case Tr.Tree.none{{}}:
      {{==}}
    case Tr.Tree.node{{None{{}}, +lo, +hi}}:
      +b2 = U32.add(by, by)
      length.two(0n, W.count(~Unit, lo), W.count(~Unit, hi), length(acc), length(Tr.Tree.keys.go(~Unit, hi, U32.add(at, b2), b2, acc)),
        length(Tr.Tree.keys.go(~Unit, lo, U32.add(at, by), b2, Tr.Tree.keys.go(~Unit, hi, U32.add(at, b2), b2, acc))),
        length.go(hi, U32.add(at, b2), b2, acc), length.go(lo, U32.add(at, by), b2, Tr.Tree.keys.go(~Unit, hi, U32.add(at, b2), b2, acc)))
    case Tr.Tree.node{{Some{{_}}, +lo, +hi}}:
      +b2 = U32.add(by, by)
      length.two(1n, W.count(~Unit, lo), W.count(~Unit, hi), length(acc), length(Tr.Tree.keys.go(~Unit, hi, U32.add(at, b2), b2, acc)),
        length(Tr.Tree.keys.go(~Unit, lo, U32.add(at, by), b2, Tr.Tree.keys.go(~Unit, hi, U32.add(at, b2), b2, acc))),
        length.go(hi, U32.add(at, b2), b2, acc), length.go(lo, U32.add(at, by), b2, Tr.Tree.keys.go(~Unit, hi, U32.add(at, b2), b2, acc)))

# a list has as many entries as its tree
def length.keys(+t: L.Marks()) -> {{length(Tr.Tree.keys(~Unit, t)) == W.count(~Unit, t) : Nat}}:
  Equal.trans(Nat, length(Tr.Tree.keys(~Unit, t)), Nat.add(W.count(~Unit, t), 0n), W.count(~Unit, t), length.go(t, 0, 1, Nil{{}}), K.add.zero(W.count(~Unit, t)))

def length.append(xs: L.Us(), +ys: L.Us()) -> {{length(List.append(&2, U32, xs, ys)) == Nat.add(length(xs), length(ys)) : Nat}}:
  match xs:
    case Nil{{}}:
      {{==}}
    case Con{{+x, +rest}}:
      Equal.cong(Nat, Nat, n => 1n+n, length(List.append(&2, U32, rest, ys)), Nat.add(length(rest), length(ys)), length.append(rest, ys))

def length.more(+t: L.Marks(), +ys: L.Us()) -> {{length(List.append(&2, U32, Tr.Tree.keys(~Unit, t), ys)) == Nat.add(W.count(~Unit, t), length(ys)) : Nat}}:
  %length.keys(t) : {{length(List.append(&2, U32, Tr.Tree.keys(~Unit, t), ys)) == Nat.add(_, length(ys)) : Nat}}
  length.append(Tr.Tree.keys(~Unit, t), ys)
'''
o=o.replace("def length.go(","""def length.two(+s: Nat, +lo: Nat, +hi: Nat, +acc: Nat, +a: Nat, +b: Nat, e: {a == Nat.add(hi, acc) : Nat}, f: {b == Nat.add(lo, a) : Nat}) -> {Nat.add(s, b) == Nat.add(Nat.add(s, Nat.add(lo, hi)), acc) : Nat}:
  Li.eq([s, lo, hi, acc, a, b], [Li.Two{Li.E.v{4n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.Two{Li.E.v{5n}, Li.E.a{Li.E.v{1n}, Li.E.v{4n}}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{5n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.v{3n}}, Tuple{e, Tuple{f, Unit{}}}, {==}, {==})

def length.go(""",1)
CX=lambda r,op,an_: f"L.Call{{node, w1, t0, under, root, {op}, {r}, {an_}, parts, away}}"
HX=lambda x,l='l':f"{{I.call({l}, c) == Some{{{x}}} : Maybe<&2, L.Call>}}"
RECT="+node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>"
OLD='Fine(l, q, Con{c, cs}, p, o)'
o+=f'''
# One call is stopped
# -------------------

def Stop.link(s: L.Stop) -> L.Link:
  match s:
    case L.Stop{{l, _}}:
      l

def Stop.more(s: L.Stop) -> L.Us():
  match s:
    case L.Stop{{_, more}}:
      more

def then.is(s: L.Stop, -rest: L.Us(), -next: L.Us() -> L.Link -> L.Link) -> {{L.Stop.then(s, rest, next) == next(List.append(&2, U32, Stop.more(s), rest))(Stop.link(s)) : L.Link}}:
  match s:
    case L.Stop{{_, _}}:
      {{==}}

# l: the link before. m: the one after, where cs are to be stopped
def Went(+l: L.Link, +m: L.Link, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat, -n: Nat) -> Data:
  K.P2(Fine(m, q, cs, p, o), K.P2(Tc.Turn(l, m, Nil{{}}, Nil{{}}), Li.Le(Nat.add(length(cs), left(L.Link.calls(m))), n)))

def Stopped(+l: L.Link, +s: L.Stop, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat, -n: Nat) -> Data:
  Went(l, Stop.link(s), q, List.append(&2, U32, Stop.more(s), cs), p, o, n)

def step.same(+a: Nat, +b: Nat, +p: Nat, +o: Nat) -> Li.Le(Nat.add(Nat.add(a, b), Nat.add(p, o)), Nat.add(Nat.add(a, b), Nat.add(p, o))):
  K.le.refl(Nat.add(Nat.add(a, b), Nat.add(p, o)))

# the work gets less by one, and by the parts that are listed now
def less.at(+n: Nat, +a: Nat, +b: Nat, +z: Nat, +w: Nat, +w2: Nat, e: {{Nat.add(0n, w) == Nat.add(a, w2) : Nat}}, f: {{z == Nat.add(a, b) : Nat}}, h: Li.Le(Nat.add(1n+b, w), 1n+n)) -> Li.Le(Nat.add(z, w2), n):
  Li.le([n, a, b, z, w, w2], [Li.Two{{Li.E.a{{Li.E.v{{1n}}, Li.E.v{{5n}}}}, Li.E.v{{4n}}}}, Li.Two{{Li.E.v{{3n}}, Li.E.a{{Li.E.v{{1n}}, Li.E.v{{2n}}}}}}, Li.Two{{Li.E.a{{Li.E.a{{Li.E.k{{1n}}, Li.E.v{{2n}}}}, Li.E.v{{4n}}}}, Li.E.a{{Li.E.k{{1n}}, Li.E.v{{0n}}}}}}],
    Li.E.a{{Li.E.v{{3n}}, Li.E.v{{5n}}}}, Li.E.v{{0n}}, Tuple{{Re.le.eq(Nat.add(a, w2), w, Equal.sym(Nat, w, Nat.add(a, w2), e)), Tuple{{Re.le.eq(z, Nat.add(a, b), f), Tuple{{h, Unit{{}}}}}}}}, {{==}})

def less.one(+n: Nat, +b: Nat, +w: Nat, +w2: Nat, e: {{w2 == w : Nat}}, h: Li.Le(Nat.add(1n+b, w), 1n+n)) -> Li.Le(Nat.add(b, w2), n):
  Li.le([n, b, w, w2], [Li.Two{{Li.E.v{{3n}}, Li.E.v{{2n}}}}, Li.Two{{Li.E.a{{Li.E.a{{Li.E.k{{1n}}, Li.E.v{{1n}}}}, Li.E.v{{2n}}}}, Li.E.a{{Li.E.k{{1n}}, Li.E.v{{0n}}}}}}], Li.E.a{{Li.E.v{{1n}}, Li.E.v{{3n}}}}, Li.E.v{{0n}},
    Tuple{{Re.le.eq(w2, w, e), Tuple{{h, Unit{{}}}}}}, {{==}})

def left.put(+l: L.Link, +c: U32, +x: L.Call, +y: L.Call, hx: {HX('x')}) -> {{Nat.add(due(0, y), left(L.Link.calls(l))) == Nat.add(due(0, x), left(L.Link.calls(L.Link.put(l, c, y)))) : Nat}}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.put(l, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)) : {{Nat.add(due(0, y), left(L.Link.calls(l))) == Nat.add(due(0, x), left(_)) : Nat}}
  Re.sum.put(~due, L.Link.calls(l), c, x, y, 0, hx)

def left.as(-l: L.Link, -m: L.Link, e: {{L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}) -> {{left(L.Link.calls(m)) == left(L.Link.calls(l)) : Nat}}:
  %e : {{left(L.Link.calls(m)) == left(_) : Nat}}
  {{==}}
'''
# stop of a new call
def fine2(ap): return ap
def step(name,kind,opx,y,links,seq_rest,seq_turn,calls_eq,more,opcall,less):
    global o
    x=CX(f'L.Runs.{kind}{{w0}}','is_open','ans')
    s=f"L.Runs.stop_by(L.Runs.{kind}{{w0}}, l, c, {x})"
    o+=f'''
def {name}(+l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), {RECT}, +is_open: Bool, +w0: L.Who, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat, +n: Nat,
  +hx: {HX(x)}, +ha: {{Bool.not(is_open && L.Answer.is_none(ans)) == True{{}} : Bool}}, +hf: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away)),
  +old: Spots(l, q, Con{{c, cs}}), +r: Rs.Rest(l, Mid.h(q), p, o), hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n)) ->
  Stopped(l, {s}, q, cs, p, o, n):
{opcall}
'''
x=CX('L.Runs.new{w0}','is_open','ans'); y=CX('L.Runs.none{}','is_open','ans')
PQ='W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), p, o'
step('one.new','new',None,None,None,None,None,None,None,f'''  +m = {{L.Link.put(l, c, {y}) : L.Link}}
  Tuple{{Tuple{{Sn.stop_new({PRE}, {REC}, is_open, w0, ans, parts, away, {LISTS('cs')}, hx, old, ha),
      Rs.rest.work(m, w0, c, Mid.h(q), p, o, Rs.rest.put(l, Mid.h(q), c, {x}, {y}, p, o, p, o, hx, {{==}}, hf, step.same({PQ}), r))}},
    Tuple{{Tc.turn.then(l, m, L.Link.del_work(m, w0, c), Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Tc.turn.put(False{{}}, False{{}}, l, c, {x}, {y}, hx, turn.opn(is_open, {REC}, L.Runs.new{{w0}}, L.Runs.none{{}}, ans, ans, parts, away), {{==}}, Unit{{}}, Tc.val.runs(is_open, {REC}, L.Runs.new{{w0}}, L.Runs.none{{}}, ans, parts, away)), Tc.turn.work(m, w0, c)),
      less.one(n, length(cs), left(L.Link.calls(l)), left(L.Link.calls(L.Link.del_work(m, w0, c))),
        Equal.trans(Nat, left(L.Link.calls(L.Link.del_work(m, w0, c))), left(L.Link.calls(m)), left(L.Link.calls(l)), left.as(m, L.Link.del_work(m, w0, c), At.set.calls(m, w0, L.Side.del_work(L.Link.side(m, w0), c))),
          Equal.sym(Nat, left(L.Link.calls(l)), left(L.Link.calls(m)), left.put(l, c, {x}, {y}, hx))), hn)}}}}''',None)
x=CX('L.Runs.at{w0}','is_open','ans'); y=CX('L.Runs.stop{w0}','is_open','ans')
PU='m, w0, False{}, L.What.cancel{}, c'
step('one.at','at',None,None,None,None,None,None,None,f'''  match hf:
    case Tuple{{+hp, +hq}}:
      +m = {{L.Link.put(l, c, {y}) : L.Link}}
      Tuple{{Tuple{{Sa.stop_at({PRE}, {REC}, is_open, w0, ans, parts, away, {LISTS('cs')}, hx, old, ha, hp),
          Rs.rest.push({PU}, Mid.h(q), p, o, Rs.rest.put(l, Mid.h(q), c, {x}, {y}, p, o, p, o, hx, {{==}}, Tuple{{hp, hq}}, step.same({PQ}), r))}},
        Tuple{{Tc.turn.then(l, m, L.Link.push({PU}), Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Tc.turn.put(False{{}}, False{{}}, l, c, {x}, {y}, hx, turn.opn(is_open, {REC}, L.Runs.at{{w0}}, L.Runs.stop{{w0}}, ans, ans, parts, away), {{==}}, Unit{{}}, Tc.val.runs(is_open, {REC}, L.Runs.at{{w0}}, L.Runs.stop{{w0}}, ans, parts, away)), Tc.turn.push({PU})),
          less.at(n, W.count(~Unit, parts), length(cs), length(List.append(&2, U32, Tr.Tree.keys(~Unit, parts), cs)), left(L.Link.calls(l)), left(L.Link.calls(L.Link.push({PU}))),
            (%Equal.sym(Nat, left(L.Link.calls(L.Link.push({PU}))), left(L.Link.calls(m)), left.as(m, L.Link.push({PU}), At.push.calls({PU}))) : {{Nat.add(0n, left(L.Link.calls(l))) == Nat.add(W.count(~Unit, parts), _) : Nat}}; left.put(l, c, {x}, {y}, hx)),
            length.more(parts, cs), hn)}}}}''',None)
o=o.replace('''
def one.new(''','''
# the offer of a call is not seen to change, when only who runs it does, or its answer
def turn.opn(b: Bool, -node: U32, -w1: L.Who, -t0: U32, -under: Maybe<&2, U32>, -root: Maybe<&2, U32>, -r: L.Runs, -r2: L.Runs, -a: L.Answer, -a2: L.Answer, -parts: L.Marks(), -away: L.Marks()) ->
  {Tc.Call.opn(L.Call{node, w1, t0, under, root, b, r2, a2, parts, away}) == Tc.Call.opn(L.Call{node, w1, t0, under, root, b, r, a, parts, away}) : Maybe<&2, Tc.Opn>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one.new(''',1)
# nobody runs it
o+=f'''
def none.goes(-l: L.Link, -c: U32, -x: L.Call, b: {{I.Runs.goes(L.Call.runs(x)) == False{{}} : Bool}}, h: {HX('x')}) -> {{Bool.not(I.c.goes(l, c)) == True{{}} : Bool}}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{{x}}, h) : {{Bool.not(I.there(L.Call, _, y => I.Runs.goes(L.Call.runs(y)))) == True{{}} : Bool}}
  %Equal.sym(Bool, I.Runs.goes(L.Call.runs(x)), False{{}}, b) : {{Bool.not(_) == True{{}} : Bool}}
  {{==}}

def none.due(-l: L.Link, -c: U32, -x: L.Call, b: {{Bool.not(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x))) == True{{}} : Bool}}, h: {HX('x')}) -> {{Bool.not(I.c.open(l, c) && I.c.silent(l, c)) == True{{}} : Bool}}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{{x}}, h) : {{Bool.not(I.there(L.Call, _, y => L.Call.is_open(y)) && I.there(L.Call, _, y => L.Answer.is_none(L.Call.answer(y)))) == True{{}} : Bool}}
  b

def one.no(+l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), +p: Nat, +o: Nat, +n: Nat, +hg: {{Bool.not(I.c.goes(l, c)) == True{{}} : Bool}}, +ha: {{Bool.not(I.c.open(l, c) && I.c.silent(l, c)) == True{{}} : Bool}},
  +old: Spots(l, q, Con{{c, cs}}), +r: Rs.Rest(l, Mid.h(q), p, o), hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n)) -> Went(l, l, q, cs, p, o, n):
  Tuple{{Tuple{{So.stop_no({PRE}, {LISTS('cs')}, old, hg, ha), r}}, Tuple{{Tc.turn.same(l), less.one(n, length(cs), left(L.Link.calls(l)), left(L.Link.calls(l)), {{==}}, hn)}}}}

def one.stop(runs: L.Runs, +l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), {RECT}, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat, +n: Nat,
  +hx: {HX(CX('runs','is_open','ans'))}, +ha: {{Bool.not(is_open && L.Answer.is_none(ans)) == True{{}} : Bool}},
  +old: Spots(l, q, Con{{c, cs}}), +r: Rs.Rest(l, Mid.h(q), p, o), hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n)) ->
  Stopped(l, L.Runs.stop_by(runs, l, c, {CX('runs','is_open','ans')}), q, cs, p, o, n):
  match runs:
'''
for k in ('new','at'):
    x=CX(f'L.Runs.{k}{{w0}}','is_open','ans')
    o+=f"    case L.Runs.{k}{{+w0}}:\n      one.{k}(l, q, c, cs, {REC}, is_open, w0, ans, parts, away, p, o, n, hx, ha, Rs.fits.of(l, Mid.h(q), p, o, c, {x}, hx, r), old, r, hn)\n"
for k in ('L.Runs.stop{+w0}','L.Runs.none{}'):
    x=CX(k.replace('+',''),'is_open','ans')
    o+=f"    case {k}:\n      one.no(l, q, c, cs, p, o, n, none.goes(l, c, {x}, {{==}}, hx), none.due(l, c, {x}, ha, hx), old, r, hn)\n"

W3=lambda l:f'Went({l}, m, q, cs, p, o, n)'
o+=f"""
def went.then(+l: L.Link, +a: L.Link, +m: L.Link, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat, -n: Nat, t: Tc.Turn(l, a, Nil{{}}, Nil{{}}), g: Went(a, m, q, cs, p, o, n)) -> Went(l, m, q, cs, p, o, n):
  match g:
    case Tuple{{f, Tuple{{u, h}}}}:
      Tuple{{f, Tuple{{Tc.turn.then(l, a, m, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, t, u), h}}}}

def went.fine(+l: L.Link, +m: L.Link, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat, -n: Nat, g: Went(l, m, q, cs, p, o, n)) -> Fine(m, q, cs, p, o):
  match g:
    case Tuple{{f, _}}:
      f

def went.turn(+l: L.Link, +m: L.Link, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat, -n: Nat, g: Went(l, m, q, cs, p, o, n)) -> Tc.Turn(l, m, Nil{{}}, Nil{{}}):
  match g:
    case Tuple{{_, Tuple{{u, _}}}}:
      u

def went.less(+l: L.Link, +m: L.Link, +q: Mid, +cs: L.Us(), -p: Nat, -o: Nat, -n: Nat, g: Went(l, m, q, cs, p, o, n)) -> Li.Le(Nat.add(length(cs), left(L.Link.calls(m))), n):
  match g:
    case Tuple{{_, Tuple{{_, h}}}}:
      h

# The call that is read
# ---------------------

def read(m: Maybe<&2, L.Call>) -> L.Call:
  Maybe.default(&2, L.Call, m, L.Call.none())

def answered.of(+x: L.Call, l: L.Link, +c: U32) -> L.Link:
  L.Link.answer.if(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), l, c, x, L.Answer.local{{}})

def stop.of(+x: L.Call, l: L.Link, +c: U32) -> L.Stop:
  L.Runs.stop_by(L.Call.runs(x), l, c, x)

# what one round of the loop does
def round(+l: L.Link, +c: U32) -> L.Stop:
  L.Link.stop(L.Link.answer(l, c, L.Answer.local{{}}), c)

# the call was answered now
def call.put(+l: L.Link, +c: U32, +y: L.Call) -> {{I.call(L.Link.put(l, c, y), c) == Some{{y}} : Maybe<&2, L.Call>}}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.put(l, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)) : {{Tr.Tree.get(~L.Call, _, c) == Some{{y}} : Maybe<&2, L.Call>}}
  Tp.get.same(~L.Call, L.Link.calls(l), c, y)

def call.to(-l: L.Link, -m: L.Link, -c: U32, -u: Maybe<&2, L.Call>, e: {{L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}, h: {{I.call(l, c) == u : Maybe<&2, L.Call>}}) -> {{I.call(m, c) == u : Maybe<&2, L.Call>}}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), e) : {{Tr.Tree.get(~L.Call, _, c) == u : Maybe<&2, L.Call>}}
  h

def now.no(x: L.Call, a: L.Answer, h: {{L.Answer.is_none(a) == False{{}} : Bool}}) -> {{Bool.not(L.Call.is_open(x) && L.Answer.is_none(a)) == True{{}} : Bool}}:
  match x:
    case L.Call{{_, _, _, _, _, True{{}}, _, _, _, _}}:
      %Equal.sym(Bool, L.Answer.is_none(a), False{{}}, h) : {{Bool.not(_) == True{{}} : Bool}}
      {{==}}
    case L.Call{{_, _, _, _, _, False{{}}, _, _, _, _}}:
      {{==}}
"""
x=CX('runs','True{}','L.Answer.none{}'); y=CX('runs','True{}','L.Answer.local{}')
S1=f'L.Link.put(l, c, {y})'
FA='m, w1, c'; PU="k, w1, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(k, w1)), c), L.What.answer{}, c"
NN='Nil{}, Nil{}, Nil{}, Nil{}'
o+=f"""
# an answer comes first, when there is none
def one.answer(+l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), {RECT}, +runs: L.Runs, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat, +n: Nat,
  +hx: {HX(x)}, +old: Spots(l, q, Con{{c, cs}}), +r: Rs.Rest(l, Mid.h(q), p, o), +hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n), +hr: {{L.Runs.is_none(runs) || (I.has(Con{{c, cs}}, c) || I.Runs.stops(runs)) == True{{}} : Bool}}) ->
  Stopped(l, L.Link.stop(answered.of({x}, l, c), c), q, cs, p, o, n):
  +m = {{{S1} : L.Link}}
  +k = {{L.Link.far({FA}) : L.Link}}
  +j = {{L.Link.push({PU}) : L.Link}}
  +ek = {{At.set.calls(m, w1, L.Side.with_near(L.Link.side(m, w1), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(m, w1)), c))) : {{L.Link.calls(k) == L.Link.calls(m) : L.Dict(L.Call)}}}}
  +ej = {{Equal.trans(L.Dict(L.Call), L.Link.calls(j), L.Link.calls(k), L.Link.calls(m), At.push.calls({PU}), ek) : {{L.Link.calls(j) == L.Link.calls(m) : L.Dict(L.Call)}}}}
  +hy = {{call.to(m, j, c, Some{{{y}}}, ej, call.put(l, c, {y})) : {HX(y,'j')}}}
  +t = {{Tc.turn.then(l, k, j, {NN}, Tc.turn.then(l, m, k, {NN}, Tc.turn.put(False{{}}, False{{}}, l, c, {x}, {y}, hx, {{==}}, has.ans(runs, {REC}, True{{}}, L.Answer.none{{}}, L.Answer.local{{}}, parts, away), Tc.new.ans(runs, {REC}, True{{}}, True{{}}, L.Answer.none{{}}, L.Answer.local{{}}, parts, away, away), Unit{{}}), Tc.turn.far({FA})), Tc.turn.push({PU})) : Tc.Turn(l, j, Nil{{}}, Nil{{}})}}
  +rj = {{Rs.rest.push({PU}, Mid.h(q), p, o, Rs.rest.far({FA}, Mid.h(q), p, o, Rs.rest.put(l, Mid.h(q), c, {x}, {y}, p, o, p, o, hx, {{==}}, Rs.fits.of(l, Mid.h(q), p, o, c, {x}, hx, r), step.same(W.count(~Unit, parts), I.one_if(Maybe.is_some(&2, U32, under)), p, o), r))) : Rs.Rest(j, Mid.h(q), p, o)}}
  +el = {{Equal.trans(Nat, left(L.Link.calls(j)), left(L.Link.calls(m)), left(L.Link.calls(l)), left.as(m, j, ej), same.left(runs, l, c, {REC}, parts, away, hx)) : {{left(L.Link.calls(j)) == left(L.Link.calls(l)) : Nat}}}}
  %Equal.sym(Maybe<&2, L.Call>, I.call(j, c), Some{{{y}}}, hy) : Stopped(l, stop.of(read(_), j, c), q, cs, p, o, n)
  went.then(l, j, Stop.link(stop.of({y}, j, c)), q, List.append(&2, U32, Stop.more(stop.of({y}, j, c)), cs), p, o, n, t,
    one.stop(runs, j, q, c, cs, {REC}, True{{}}, L.Answer.local{{}}, parts, away, p, o, n, hy, {{==}},
      An.answer({PRE}, {REC}, runs, parts, away, {LISTS('Con{c, cs}')}, hx, old, hr), rj,
      (%Equal.sym(Nat, left(L.Link.calls(j)), left(L.Link.calls(l)), el) : Li.Le(Nat.add(1n+length(cs), _), 1n+n); hn)))

# it needs no answer
def one.settled(+l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), {RECT}, +is_open: Bool, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +o: Nat, +n: Nat,
  +hx: {HX(CX('runs','is_open','ans'))}, +ha: {{Bool.not(is_open && L.Answer.is_none(ans)) == True{{}} : Bool}}, +old: Spots(l, q, Con{{c, cs}}), +r: Rs.Rest(l, Mid.h(q), p, o), +hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n)) ->
  Stopped(l, L.Link.stop(l, c), q, cs, p, o, n):
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{{{CX('runs','is_open','ans')}}}, hx) : Stopped(l, stop.of(read(_), l, c), q, cs, p, o, n)
  one.stop(runs, l, q, c, cs, {REC}, is_open, ans, parts, away, p, o, n, hx, ha, old, r, hn)

def there.no(+l: L.Link, +c: U32, h: {{I.call(l, c) == None{{}} : Maybe<&2, L.Call>}}, -p: L.Call -> Bool, -b: Bool) -> {{Bool.not(I.of(l, c, p) && b) == True{{}} : Bool}}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{{}}, h) : {{Bool.not(I.there(L.Call, _, p) && b) == True{{}} : Bool}}
  {{==}}

def there.goes(+l: L.Link, +c: U32, h: {{I.call(l, c) == None{{}} : Maybe<&2, L.Call>}}) -> {{Bool.not(I.c.goes(l, c)) == True{{}} : Bool}}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{{}}, h) : {{Bool.not(I.there(L.Call, _, y => I.Runs.goes(L.Call.runs(y)))) == True{{}} : Bool}}
  {{==}}

def asked.for(b: Bool, +cs: L.Us(), +c: U32, -z: Bool) -> {{b || (I.has(Con{{c, cs}}, c) || z) == True{{}} : Bool}}:
  match b:
    case True{{}}:
      {{==}}
    case False{{}}:
      %Equal.sym(Bool, U32.is_eq(c, c), True{{}}, At.eq.refl(c)) : {{(_ || I.has(cs, c)) || z == True{{}} : Bool}}
      {{==}}

def one.round(m: Maybe<&2, L.Call>, +l: L.Link, +q: Mid, +c: U32, +cs: L.Us(), +p: Nat, +o: Nat, +n: Nat, +hx: {{I.call(l, c) == m : Maybe<&2, L.Call>}},
  +old: Spots(l, q, Con{{c, cs}}), +r: Rs.Rest(l, Mid.h(q), p, o), +hn: Li.Le(Nat.add(1n+length(cs), left(L.Link.calls(l))), 1n+n)) -> Stopped(l, L.Link.stop(answered.of(read(m), l, c), c), q, cs, p, o, n):
  match m:
    case None{{}}:
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{{}}, hx) : Stopped(l, stop.of(read(_), l, c), q, cs, p, o, n)
      one.no(l, q, c, cs, p, o, n, there.goes(l, c, hx), there.no(l, c, hx, x => L.Call.is_open(x), I.c.silent(l, c)), old, r, hn)
    case Some{{L.Call{{+node, +w1, +t0, +under, +root, True{{}}, +runs, L.Answer.none{{}}, +parts, +away}}}}:
      one.answer(l, q, c, cs, {REC}, runs, parts, away, p, o, n, hx, old, r, hn, asked.for(L.Runs.is_none(runs), cs, c, I.Runs.stops(runs)))
"""
for ans in ('L.Answer.value{+v}','L.Answer.local{}'):
    a=ans.replace('+','')
    o+=f"    case Some{{L.Call{{+node, +w1, +t0, +under, +root, True{{}}, +runs, {ans}, +parts, +away}}}}:\n      one.settled(l, q, c, cs, {REC}, True{{}}, runs, {a}, parts, away, p, o, n, hx, {{==}}, old, r, hn)\n"
o+=f"    case Some{{L.Call{{+node, +w1, +t0, +under, +root, False{{}}, +runs, +ans, +parts, +away}}}}:\n      one.settled(l, q, c, cs, {REC}, False{{}}, runs, ans, parts, away, p, o, n, hx, {{==}}, old, r, hn)\n"
o=o.replace("# an answer comes first, when there is none\n","""def has.ans(r: L.Runs, -node: U32, -w1: L.Who, -t0: U32, -under: Maybe<&2, U32>, -root: Maybe<&2, U32>, -b: Bool, -a: L.Answer, -a2: L.Answer, -parts: L.Marks(), -away: L.Marks()) ->
  {Tc.Call.has(L.Call{node, w1, t0, under, root, b, r, a2, parts, away}) == Tc.Call.has(L.Call{node, w1, t0, under, root, b, r, a, parts, away}) : Maybe<&2, Tc.Has>}:
  match r:
    case L.Runs.at{_}:
      {==}
    case L.Runs.stop{_}:
      {==}
    case L.Runs.new{_}:
      {==}
    case L.Runs.none{}:
      {==}

def add.back(+d: Nat, +a: Nat, +b: Nat, e: {Nat.add(d, a) == Nat.add(d, b) : Nat}) -> {b == a : Nat}:
  Li.eq([d, a, b], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}], Li.E.v{2n}, Li.E.v{1n}, Tuple{Equal.sym(Nat, Nat.add(d, a), Nat.add(d, b), e), Unit{}}, {==}, {==})

def same.left(+runs: L.Runs, +l: L.Link, +c: U32, """+RECT+""", +parts: L.Marks(), +away: L.Marks(), hx: """+HX(x)+""") -> {left(L.Link.calls("""+S1+""")) == left(L.Link.calls(l)) : Nat}:
  add.back(due(0, """+x+"""), left(L.Link.calls(l)), left(L.Link.calls("""+S1+""")), left.put(l, c, """+x+""", """+y+""", hx))

# an answer comes first, when there is none
""",1)
R='round(l, c)'; MO=f'List.append(&2, U32, Stop.more({R}), rest)'; AFT=f'L.Link.stops(m, {MO}, Stop.link({R}))'
o+=f"""
# All of them
# -----------

def Done(+l: L.Link, +m: L.Link, +q: Mid, -p: Nat, -o: Nat) -> Data:
  K.P2(Fine(m, q, Nil{{}}, p, o), Tc.Turn(l, m, Nil{{}}, Nil{{}}))

def done.then(+l: L.Link, +a: L.Link, +m: L.Link, +q: Mid, -p: Nat, -o: Nat, t: Tc.Turn(l, a, Nil{{}}, Nil{{}}), g: Done(a, m, q, p, o)) -> Done(l, m, q, p, o):
  match g:
    case Tuple{{f, u}}:
      Tuple{{f, Tc.turn.then(l, a, m, {NN}, t, u)}}

def stops(n: Nat, cs: L.Us(), +l: L.Link, +q: Mid, +p: Nat, +o: Nat, f: Fine(l, q, cs, p, o), +hn: Li.Le(Nat.add(length(cs), left(L.Link.calls(l))), n)) -> Done(l, L.Link.stops(n, cs, l), q, p, o):
  match n cs f:
    case 0n Nil{{}} f:
      Tuple{{f, Tc.turn.same(l)}}
    case 0n Con{{+c, +rest}} _:
      K.ff(Done(l, L.Link.stops(0n, Con{{c, rest}}, l), q, p, o), hn)
    case 1n+_ Nil{{}} f:
      Tuple{{f, Tc.turn.same(l)}}
    case 1n++m Con{{+c, +rest}} Tuple{{+old, +r}}:
      +g = {{one.round(I.call(l, c), l, q, c, rest, p, o, m, {{==}}, old, r, hn) : Stopped(l, {R}, q, rest, p, o, m)}}
      %Equal.sym(L.Link, L.Stop.then({R}, rest, more => k => L.Link.stops(m, more, k)), {AFT}, then.is({R}, rest, more => k => L.Link.stops(m, more, k))) : Done(l, _, q, p, o)
      done.then(l, Stop.link({R}), {AFT}, q, p, o, went.turn(l, Stop.link({R}), q, {MO}, p, o, m, g),
        stops(m, {MO}, Stop.link({R}), q, p, o, went.fine(l, Stop.link({R}), q, {MO}, p, o, m, g), went.less(l, Stop.link({R}), q, {MO}, p, o, m, g)))
"""
o=o.replace("import ./keys.bend as Ks\n","import ../../../../Shared/proofs/tree.bend as Tp\nimport ./keys.bend as Ks\n",1)
open(B+'stops.bend','w').write(o)
