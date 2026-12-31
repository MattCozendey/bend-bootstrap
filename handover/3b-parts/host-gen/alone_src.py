S="SCRATCH/host/"
RE="H.Response<H.Host<E, X>>"; HO="H.Host<E, X>"
W=lambda g,p:"F.Host.waits(~E, ~X, %s, k, x, %s)"%(g,p)
RW=lambda r,p:"F.Response.waits(~E, ~X, %s, k, x, %s)"%(r,p)
CP="~C: Data, ~next: C -> H.Answer -> H.Action<C>, $P"; CA="~C, ~next, $A"
MORE="host => reply => H.Loop(~C, ~next, $A, n, host, next(c)(reply))"
COL="host => reply => Loop.collects(~C, ~next, $A, n, host, next(c)(reply), k)"
KX="+k: Nat, +x: X, +p0: H.Pulse<X>, +p: H.Pulse<X>"
def both(f): return "S.Ex("+HO+", g1 => S.Ex(H.Answer, a1 => K.P2({"+f("p0")+" == H.Response{"+W("g1","p0")+", a1} : "+RE+"}, {"+f("p")+" == H.Response{"+W("g1","p")+", a1} : "+RE+"})))"
RUN=lambda g:"{S.port(S.Host.ports(E, X, "+g+"), k) == Some{H.Port.running{pins}} : S.MP()}"
AN=[("ok{}","ok{}"),("links{+v}","links{v}"),("bit{+v}","bit{v}"),("output{+v, +u}","output{v, u}"),("region{+v}","region{v}"),("lost{}","lost{}"),("halt{+v}","halt{v}"),("yield{}","yield{}"),
("out_of_memory{}",)*2,("out_of_stack{}",)*2,("refused{}",)*2,("no_result{}",)*2,("trap{}",)*2]
t='''# A slice that is never collected
# ===============================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ./host.bend as S
import ./facts.bend as F
import ./moves.bend as M
import ./results.bend as Re
import ./hidden.bend as Hi
import ./collect.bend as Co

# does the loop go on after this answer, and does it then collect
def collects.at(~G: Data, g: G, a: H.Answer, more: G -> H.Answer -> Bool) -> Bool:
  match a:
    case H.Answer.unsupported{}:
      False{}
    case H.Answer.not_done{}:
      False{}
    case other:
      more(g)(other)

def collects.next(~G: Data, r: H.Response<G>, more: G -> H.Answer -> Bool) -> Bool:
  match r:
    case H.Response{g, a}:
      collects.at(~G, g, H.Answer.checked(a), more)

# the loop sends a collect of the slot k
def Loop.collects('''+CP+''', n: Nat, +h: '''+HO+''', act: H.Action<C>, +k: Nat) -> Bool:
  match n act:
    case 0n _:
      False{}
    case 1n+_ H.Action.done{_}:
      False{}
    case 1n+m H.Action.send{c, +q}:
      Bool.or(S.Request.is_collect(q, k), collects.next(~'''+HO+''', H.Host.perform($A, h, q), host => reply => Loop.collects('''+CA+''', m, host, next(c)(reply), k)))

# two runs that differ in the result of k alone end with the same answer, and their hosts differ in this result alone
def Same('''+CP+''', +n: Nat, +h: '''+HO+''', +act: H.Action<C>, '''+KX+''') -> Data:
  '''+both(lambda p:"H.Loop(~C, ~next, $A, n, "+W("h",p)+", act)")+'''

# the two parts of a request that hides the result
def hidden.rest($P, -h: '''+HO+''', -k: Nat, -x: X, -q: H.Request, u: Hi.Hidden($A, h, k, x, q)) -> '''+RE+''':
  (r, _) = u
  r

def hidden.same($P, -h: '''+HO+''', -k: Nat, -x: X, -q: H.Request, u: Hi.Hidden($A, h, k, x, q), +p: H.Pulse<X>) -> {H.Host.perform($A, '''+W("h","p")+''', q) == '''+RW("hidden.rest($A, h, k, x, q, u)","p")+" : "+RE+'''}:
  match u:
    case (r, f):
      f(p)

def answer.same('''+CP+''', b: H.Answer, +n: Nat, +g: '''+HO+''', +c: C, '''+KX+''',
  nc: {collects.at(~'''+HO+", "+W("g","p0")+", b, "+COL+''') == False{} : Bool},
  go: @+b: H.Answer -> {Loop.collects('''+CA+", n, "+W("g","p0")+''', next(c)(b), k) == False{} : Bool} -> Same('''+CA+''', n, g, next(c)(b), k, x, p0, p)) ->
  '''+both(lambda p:"H.Answer.next(~"+HO+", "+W("g",p)+", b, "+MORE+")")+''':
  match b:
'''
for a,b in AN: t+="    case H.Answer.%s:\n      go(H.Answer.%s)(nc)\n"%(a,b)
for a in ["unsupported{}","not_done{}"]: t+="    case H.Answer.%s:\n      (g, (H.Answer.%s, ({==}, {==})))\n"%(a,a)
NX=lambda z:"H.Response.next(~"+HO+", "+z+", "+MORE+")"
def two(a,b): return "S.Ex("+HO+", g1 => S.Ex(H.Answer, a1 => K.P2({"+a+" == H.Response{"+W("g1","p0")+", a1} : "+RE+"}, {"+b+" == H.Response{"+W("g1","p")+", a1} : "+RE+"})))"
F0=RW("H.Response{g, a}","p0"); F1=RW("H.Response{g, a}","p")
t+='''
def port.after(~E: Data, ~X: Data, +g: '''+HO+''', +k: Nat, +x: X, +p0: H.Pulse<X>, +pins: List<&2, H.Pin>, w: Re.Waits(~X, E, '''+W("g","p0")+''', k, x, p0, pins)) -> '''+RUN("g")+''':
  %Co.waits.ports(~E, ~X, g, k, x, p0) : {S.port(_, k) == Some{H.Port.running{pins}} : S.MP()}
  Co.waits.port(~X, E, '''+W("g","p0")+''', k, x, p0, pins, w)

def response.same('''+CP+", r: "+RE+", +ra: "+RE+", +rb: "+RE+''', +n: Nat, +c: C, '''+KX+''', +pins: List<&2, H.Pin>,
  +ea: {ra == '''+RW("r","p0")+" : "+RE+"}, eb: {rb == "+RW("r","p")+" : "+RE+'''}, w: Re.Waits(~X, E, S.Response.host('''+HO+''', ra), k, x, p0, pins),
  nc: {collects.next(~'''+HO+", ra, "+COL+''') == False{} : Bool},
  go: @+g: '''+HO+" -> @+b: H.Answer -> "+RUN("g")+" -> {Loop.collects("+CA+", n, "+W("g","p0")+''', next(c)(b), k) == False{} : Bool} -> Same('''+CA+''', n, g, next(c)(b), k, x, p0, p)) ->
  '''+two(NX("ra"),NX("rb"))+''':
  match r:
    case H.Response{+g, +a}:
      %Equal.sym('''+RE+", ra, "+F0+''', ea) : '''+two(NX("_"),NX("rb"))+'''
      %Equal.sym('''+RE+", rb, "+F1+''', eb) : '''+two(NX(F0),NX("_"))+'''
      answer.same('''+CA+''', H.Answer.checked(a), n, g, c, k, x, p0, p, (%ea : {collects.next(~'''+HO+", _, "+COL+''') == False{} : Bool}; nc),
        +b => no => go(g)(b)(port.after(~E, ~X, g, k, x, p0, pins, (%ea : Re.Waits(~X, E, S.Response.host('''+HO+''', _), k, x, p0, pins); w)))(no))

# LEMMA: while the slot k runs and the loop never collects it, its result changes nothing: every other answer, the end of the loop and the rest of the host are the same for each result, be it a reply, a halt or a trap
def uncollected.is_unseen('''+CP+", n: Nat, +h: "+HO+", act: H.Action<C>, "+KX+", +pins: List<&2, H.Pin>, +runs: "+RUN("h")+''',
  +nc: {Loop.collects('''+CA+", n, "+W("h","p0")+''', act, k) == False{} : Bool}) -> Same('''+CA+''', n, h, act, k, x, p0, p):
  match n act:
    case 0n H.Action.done{+a}:
      (h, (H.Answer.checked(a), ({==}, {==})))
    case 0n H.Action.send{_, _}:
      (h, (H.Answer.not_done{}, ({==}, {==})))
    case 1n+_ H.Action.done{+a}:
      (h, (H.Answer.checked(a), ({==}, {==})))
    case 1n+(+m) H.Action.send{+c, +q}:
      +no = Bo.or.f.l(S.Request.is_collect(q, k), REST, nc)
      response.same('''+CA+''', hidden.rest($A, h, k, x, q, Hi.result.is_hidden($A, h, k, x, q, pins, runs, no)), H.Host.perform($A, '''+W("h","p0")+", q), H.Host.perform($A, "+W("h","p")+''', q), m, c, k, x, p0, p, pins,
        hidden.same($A, h, k, x, q, Hi.result.is_hidden($A, h, k, x, q, pins, runs, no), p0), hidden.same($A, h, k, x, q, Hi.result.is_hidden($A, h, k, x, q, pins, runs, no), p),
        Re.step.waits($A, '''+W("h","p0")+''', q, k, x, p0, pins, no, Co.waits.start(~E, ~X, h, k, x, p0, pins, runs)),
        Bo.or.f.r(S.Request.is_collect(q, k), REST, nc),
        +g => +b => run => nc1 => uncollected.is_unseen('''+CA+''', m, g, next(c)(b), k, x, p0, p, pins, run, nc1))
'''
t=t.replace("REST","collects.next(~"+HO+", H.Host.perform($A, "+W("h","p0")+", q), host => reply => Loop.collects("+CA+", m, host, next(c)(reply), k))")
ST="S.Host.step($A, h, H.Request.step{k, H.Change{keep, drops}, i})"
t+='''
# LEMMA: the same from a launch on. z is the host after the launch with any result in the place of the one that drive gave
def Unseen('''+CP+", +n: Nat, +g: "+HO+", +act: H.Action<C>, +k: Nat, +p: H.Pulse<X>) -> Data:\n  S.Ex("+HO+", z => S.Ex(X, x => S.Ex(H.Pulse<X>, p0 => K.P2({g == "+W("z","p0")+" : "+HO+"}, Same("+CA+''', n, z, act, k, x, p0, p)))))

def put.unseen('''+CP+", +n: Nat, +g: "+HO+", +act: H.Action<C>, "+KX+", put: Co.Put(~E, ~X, g, k, x, p0), nc: {Loop.collects("+CA+", n, g, act, k) == False{} : Bool}) -> Unseen("+CA+''', n, g, act, k, p):
  (+z, (+pins, (+e, +runs))) = put
  (z, (x, (p0, (e, uncollected.is_unseen('''+CA+", n, z, act, k, x, p0, p, pins, runs, (%e : {Loop.collects("+CA+''', n, _, act, k) == False{} : Bool}; nc))))))

def launched.unseen('''+CP+", +n: Nat, +h: "+HO+", +g: "+HO+", +act: H.Action<C>, +k: Nat, +keep: List<&2, H.Range>, +i: H.Input, +p: H.Pulse<X>, l: Co.Launched($A, h, g, k, keep, i), nc: {Loop.collects("+CA+", n, g, act, k) == False{} : Bool}) -> Unseen("+CA+''', n, g, act, k, p):
  (+e, (+w, (+x, (+bs, (+pins, (_, (+p0, (_, (put, _))))))))) = l
  put.unseen('''+CA+''', n, g, act, k, x, p0, p, put, nc)

def launch.is_unseen('''+CP+", +n: Nat, +h: "+HO+", +act: H.Action<C>, +k: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +i: H.Input, +p: H.Pulse<X>,\n  ok: {S.Answer.is_wrong(S.Response.answer("+HO+", H.Host.perform($A, h, H.Request.step{k, H.Change{keep, drops}, i}))) == False{} : Bool}, nc: {Loop.collects("+CA+", n, "+ST+", act, k) == False{} : Bool}) ->\n  Unseen("+CA+", n, "+ST+''', act, k, p):
  launched.unseen('''+CA+", n, h, "+ST+", act, k, keep, i, p, Co.step.launched($A, h, k, keep, drops, i, ok), nc)\n"
open(S+"alone.txt","w",encoding="utf8",newline="\n").write(t)
