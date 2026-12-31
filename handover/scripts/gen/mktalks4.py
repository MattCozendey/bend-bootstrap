# mktalks4.py: writes talk_says.bend: what a command does to a talk
from talkhead import *
IT1='Bo.Item'
F8=['got','sent','lent','wait','open','work','rest','asked']
def T8(**k): return 'Ro.Talk{'+', '.join(k.get(f,f) for f in F8)+'}'
def P8(live=()): return 'Ro.Talk{'+', '.join('+'+f for f in F8)+'}'
HE='Maybe<&2, Ro.Heard>'
t=f'''# A command and the talk after it
# ===============================
#
# Written by mktalks4.py.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./tables.bend as Tb
import ./opens.bend as Op
import ./talks.bend as Ta

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

def Tabs(-u: Ro.Talk, -f: U32 -> Ta.Four) -> Data:
  K.P2(Ev.Every(k => {{Ta.talk4(u, k) == f(k) : Ta.Four}}), W.Once(u))

# The talks after the commands
# ----------------------------

# an offer has ended. g: the blocks that the talk has then
def ended(u: Ro.Talk, +j: U32, g: Ro.Blocks()) -> Ro.Talk:
  match u:
    case {P8()}:
      {T8(got='g',open='Ro.Table.del(~Ro.Open, open, j)')}

# nobody needs the call c
def stopped(u: Ro.Talk, +c: U32) -> Ro.Talk:
  match u:
    case {P8()}:
      {T8(open='Ro.Opens.without(open, c)',work='Ro.Table.del(~Pa.Offer, work, c)')}

def begun(u: Ro.Talk, +c: U32, g: Ro.Blocks(), o: Pa.Offer) -> Ro.Talk:
  match u:
    case {P8()}:
      {T8(got='g',wait='Ro.Wait.none{}',work='Ro.Table.put(~Pa.Offer, work, c, o)')}

def without(u: Ro.Talk, ks: L.Us()) -> Ro.Talk:
  match u:
    case {P8()}:
      {T8(got='Ro.Table.cut(~Bo.Item, ks, got)')}

# the talk has the blocks g
def with(u: Ro.Talk, g: Ro.Blocks()) -> Ro.Talk:
  match u:
    case {P8()}:
      {T8(got='g')}

# Each command is heard
# ---------------------

def local(u: Ro.Talk, +j: U32, +x: Ro.Open, h: {{Ro.Table.get(~Ro.Open, W.open(u), j) == Some{{x}} : {OP}}}) -> {{Ro.Talk.local(u, j) == Some{{Ro.Heard{{ended(u, j, Ro.Talk.got(u)), Nil{{}}}}}} : {HE}}}:
  match u:
    case {P8()}:
      %Equal.sym({OP}, Ro.Table.get(~Ro.Open, open, j), Some{{x}}, h) : {{Maybe.map(&2, Ro.Open, Ro.Heard, z => Ro.Heard{{{T8(open='Ro.Table.del(~Ro.Open, open, j)')}, Nil{{}}}}, _) == Some{{Ro.Heard{{{T8(open='Ro.Table.del(~Ro.Open, open, j)')}, Nil{{}}}}}} : {HE}}}
      {{==}}

def value(u: Ro.Talk, +j: U32, +g: Ro.Blocks(), +i: Maybe<&2, Bo.Item>, +p: Maybe<&2, U32>, +o: Pa.Offer, +y: Fl.Val, h: {{Ro.Table.get(~Ro.Open, W.open(u), j) == Some{{Ro.Open{{p, o}}}} : {OP}}}, e: {{Ro.Item.value(i) == Some{{y}} : Maybe<&2, Fl.Val>}}) ->
  {{Ro.Talk.value(u, j, Some{{Ro.Landed{{g, i}}}}) == Some{{Ro.Heard{{ended(u, j, g), [Ro.Claim.gives{{o, y}}]}}}} : {HE}}}:
  match u:
    case {P8()}:
      %Equal.sym({OP}, Ro.Table.get(~Ro.Open, open, j), Some{{Ro.Open{{p, o}}}}, h) : {{Maybe.bind(&2, Ro.Open, Ro.Heard, _, z => Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{{{T8(got='g',open='Ro.Table.del(~Ro.Open, open, j)')}, [Ro.Claim.gives{{Ro.Open.offer(z), v}}]}}, Ro.Item.value(i))) ==
        Some{{Ro.Heard{{{T8(got='g',open='Ro.Table.del(~Ro.Open, open, j)')}, [Ro.Claim.gives{{o, y}}]}}}} : {HE}}}
      %Equal.sym(Maybe<&2, Fl.Val>, Ro.Item.value(i), Some{{y}}, e) : {{Maybe.map(&2, Fl.Val, Ro.Heard, v => Ro.Heard{{{T8(got='g',open='Ro.Table.del(~Ro.Open, open, j)')}, [Ro.Claim.gives{{o, v}}]}}, _) == Some{{Ro.Heard{{{T8(got='g',open='Ro.Table.del(~Ro.Open, open, j)')}, [Ro.Claim.gives{{o, y}}]}}}} : {HE}}}
      {{==}}

def cancel(u: Ro.Talk, +c: U32, +o: Pa.Offer, h: {{Ro.Table.get(~Pa.Offer, W.work(u), c) == Some{{o}} : {OF}}}) -> {{Ro.Talk.cancel(u, c) == Some{{Ro.Heard{{stopped(u, c), Nil{{}}}}}} : {HE}}}:
  match u:
    case {P8()}:
      %Equal.sym({OF}, Ro.Table.get(~Pa.Offer, work, c), Some{{o}}, h) : {{Bool.pick({HE}, Maybe.is_some(&2, Pa.Offer, _), Some{{Ro.Heard{{{T8(open='Ro.Opens.without(open, c)',work='Ro.Table.del(~Pa.Offer, work, c)')}, Nil{{}}}}}}, None{{}}) == Some{{Ro.Heard{{{T8(open='Ro.Opens.without(open, c)',work='Ro.Table.del(~Pa.Offer, work, c)')}, Nil{{}}}}}} : {HE}}}
      {{==}}

def submit(u: Ro.Talk, +c: U32, +g: Ro.Blocks(), +i: Maybe<&2, Bo.Item>, +o: Pa.Offer, h: {{Ro.Table.get(~Pa.Offer, W.work(u), c) == None{{}} : {OF}}}, e: {{Ro.Item.offer(i) == Some{{o}} : {OF}}}) -> {{Ro.Talk.submit(u, c, Some{{Ro.Landed{{g, i}}}}) == Some{{Ro.Heard{{begun(u, c, g, o), [Ro.Claim.real{{o}}]}}}} : {HE}}}:
  match u:
    case {P8()}:
      %Equal.sym({OF}, Ro.Table.get(~Pa.Offer, work, c), None{{}}, h) : {{Maybe.map(&2, Pa.Offer, Ro.Heard, (+z) => Ro.Heard{{{T8(got='g',wait='Ro.Wait.none{}',work='Ro.Table.put(~Pa.Offer, work, c, z)')}, [Ro.Claim.real{{z}}]}}, Ro.Work.new(_, i)) == Some{{Ro.Heard{{{T8(got='g',wait='Ro.Wait.none{}',work='Ro.Table.put(~Pa.Offer, work, c, o)')}, [Ro.Claim.real{{o}}]}}}} : {HE}}}
      %Equal.sym({OF}, Ro.Item.offer(i), Some{{o}}, e) : {{Maybe.map(&2, Pa.Offer, Ro.Heard, (+z) => Ro.Heard{{{T8(got='g',wait='Ro.Wait.none{}',work='Ro.Table.put(~Pa.Offer, work, c, z)')}, [Ro.Claim.real{{z}}]}}, _) == Some{{Ro.Heard{{{T8(got='g',wait='Ro.Wait.none{}',work='Ro.Table.put(~Pa.Offer, work, c, o)')}, [Ro.Claim.real{{o}}]}}}} : {HE}}}
      {{==}}

# The tables after each one
# -------------------------
'''
# (name, term, premise params, new four in terms of f(k), once proof)
Q=lambda n:f'Ta.Four.{n}(f(k))'
def after(nm,extra,new,four,g_once,proofs,once):
    """extra: params text with names; new: talk; four: 4 texts; proofs: 4 proofs that the new table is so"""
    names=[p.split(':')[0].strip(' +-') for p in extra.split(', +')] if extra else []
    names=[n for n in names]
    fs=', '.join(names); fd=(', '+', '.join(extra.split(' ;; '))) if extra else ''
    return names
def tabs(nm,ps,new,cols,once,know=None,kp=None):
    """ps: list of (name,type) of data. cols: for each table (text of the get after, proof from get before)"""
    ty='u: Ro.Talk, f: Fours'+''.join(f', {n}: {t_}' for n,t_ in ps)
    vs='u, f'+''.join(f', {n}' for n,_ in ps); pv='+u, +f'+''.join(f', +{n}' for n,_ in ps)
    return ty,vs,pv
open(B0+'talk_says.bend','w').write(t)
