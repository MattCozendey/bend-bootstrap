# The message gives up each body once
# ===================================
#
# LAW proven: Once.law. Each number in `gone` is a use of a body, and a body has one use (Nodes of link/pair_heap.bend).

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../../Shared/proofs/numop.bend as Q
import ../../shared/target.bend as T
import ../role.bend as Ro
import ../link.bend as L
import ../nest.bend as N
import ./top_facts.bend as Fa
import ./top_heap.bend as He
import ./link/inv.bend as I
import ./link/every.bend as Ev
import ./link/rest.bend as Re
import ./link/free.bend as Fr
import ./link/wake.bend as Wa
import ./link/rows.bend as R
import ./link/row_start.bend as Rw
import ./link/goes.bend as G
import ./link/evict.bend as Ec
import ./link/row_go.bend as Rg
import ./link/near.bend as Nr
import ./link/out_law.bend as Ol
import ./link/pair_heap.bend as Ph
import ./link/pair_free.bend as Pr
import ./link/pair_say.bend as Py
import ./link/pair_p_small.bend as Sm
import ./link/pair_parts.bend as Pp

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# A number that is there at most once
# -----------------------------------

def Few(-ns: L.Us(), +n: U32) -> Data:
  Le(I.times(ns, n), 1n)

type Fs is Data:
  Fs{k: U32, r: L.Us()}

def fs.know(q: Fs) -> Data:
  match q:
    case Fs{k, r}: Ev.Every(n => Few(Con{k, r}, n))

def fs.goal(q: Fs, +n: U32) -> Data:
  match q:
    case Fs{_, r}: Few(r, n)

def less(b: Bool, +t: Nat, h: Le(Nat.add(Bool.pick(Nat, b, 1n, 0n), t), 1n)) -> Le(t, 1n):
  match b h:
    case False{} h1: h1
    case True{} h1: Li.lin([t], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{1n}}], Li.Ex.v{0n}, Li.Ex.k{1n}, {==}, (h1, {==}))

def fs.each(+q: Fs, +h: fs.know(q), +n: U32) -> fs.goal(q, n):
  match q h:
    case Fs{+k, +r} +h1: less(U32.is_eq(k, n), I.times(r, n), Ev.out(j => Few(Con{k, r}, j), h1, n))

def in.next(b: Bool, +t: Nat, -i: Bool, h: Le(Nat.add(Bool.pick(Nat, b, 1n, 0n), t), 0n), ih: Le(t, 0n) -> {i == False{} : Bool}) -> {b || i == False{} : Bool}:
  match b h:
    case False{} h1: ih(h1)
    case True{} no: K.ft({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, no))

def in.not(ns: L.Us(), +k: U32, h: Le(I.times(ns, k), 0n)) -> {He.In(ns, k) == False{} : Bool}:
  match ns:
    case Nil{}: {==}
    case Con{+n, +rest}: in.next(U32.is_eq(n, k), I.times(rest, k), He.In(rest, k), h, e => in.not(rest, k, e))

def drop(b: Bool, +t: Nat, e: {b == True{} : Bool}, h: Le(Nat.add(Bool.pick(Nat, b, 1n, 0n), t), 1n)) -> Le(t, 0n):
  match b e h:
    case True{} _ h1: h1
    case False{} no _: K.ff(Le(t, 0n), no)

def head(+k: U32, +r: L.Us(), h: Few(Con{k, r}, k)) -> {He.In(r, k) == False{} : Bool}:
  in.not(r, k, drop(U32.is_eq(k, k), I.times(r, k), Q.eq.same(k), h))

def once(ns: L.Us(), +h: Ev.Every(n => Few(ns, n))) -> He.Once(ns):
  match ns h:
    case Nil{} _: Unit{}
    case Con{+k, +r} +h1: (head(k, r, Ev.out(j => Few(Con{k, r}, j), h1, k)), once(r, Ev.in(~Fs, ~fs.know, ~fs.goal, ~fs.each, Fs{k, r}, h1)))

# The bodies that a link gives up
# -------------------------------

type No is Data:
  No{l: L.Link, z: I.Ranks()}

def no.know(q: No) -> Data:
  match q:
    case No{l, z}: Ph.Nodes(l, z)

def no.goal(q: No, +n: U32) -> Data:
  match q:
    case No{l, _}: Few(L.Link.gone(l), n)

def one.le(b: Bool) -> Le(I.one_if(b), 1n):
  match b:
    case True{}: {==}
    case False{}: {==}

def last.le(+x: Nat, +u: Nat, +t: Nat, h: Le(Nat.add(x, Nat.add(u, t)), 1n)) -> Le(t, 1n):
  Li.lin([x, u, t], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.k{1n}}], Li.Ex.v{2n}, Li.Ex.k{1n}, {==}, (h, {==}))

def no.each(+q: No, +h: no.know(q), +n: U32) -> no.goal(q, n):
  match q h:
    case No{+l, +z} +a:
      +x = {I.one_if(Maybe.is_some(&2, L.Shape, I.shape(l, n))) : Nat}
      +u = {Ph.Used(Re.seen(l), n) : Nat}
      +t = {I.times(L.Link.gone(l), n) : Nat}
      +o = {L.Dict.has(~Nat, z, n) : Bool}
      last.le(x, u, t, (%Equal.sym(Nat, Nat.add(x, Nat.add(u, t)), I.one_if(o), Pr.split(l, z, n, Ev.out(j => Re.Node.of(Re.seen(l), Re.users(l, j), Ph.H(z), j), a, n))) : Le(_, 1n); one.le(o)))

def link(+l: L.Link, +z: I.Ranks(), a: Ph.Nodes(l, z)) -> He.Once(L.Link.gone(l)):
  once(L.Link.gone(l), Ev.in(~No, ~no.know, ~no.goal, ~no.each, No{l, z}, a))

# From the row to the message no body goes
# ----------------------------------------

def Same(-l: L.Link, -m: L.Link) -> Data:
  {L.Link.gone(m) == L.Link.gone(l) : L.Us()}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: Same(l, m), b: Same(m, n)) -> Same(l, n):
  Equal.trans(L.Us(), L.Link.gone(n), L.Link.gone(m), L.Link.gone(l), b, a)

def near(+l: L.Link, +w: L.Who) -> Same(l, G.Woken.link(L.Link.near(l, w))):
  Py.stays.gone(l, G.Woken.link(L.Link.near(l, w)), Ol.looks.stays(l, G.Woken.link(L.Link.near(l, w)), Sm.looks.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), l, w)))

def Rest.link(x: L.Rest) -> L.Link:
  match x:
    case L.Rest{l, _}: l

def woken(x: L.Woken, -w: L.Who, -l: L.Link, h: Same(l, G.Woken.link(x))) -> Same(l, Rest.link(L.Woken.rest(x, w))):
  match x:
    case L.Woken{_, _}: h

def rest.all(x: L.Rest, b: Bool, -l: L.Link, h: Same(l, Rest.link(x))) -> Same(l, Rest.link(L.Rest.all(x, b))):
  match x b:
    case L.Rest{_, _} True{}: h
    case L.Rest{_, _} False{}: h

def rest.or(x: L.Rest, more: L.Link -> L.Rest, +l: L.Link, h: Same(l, Rest.link(x)), ih: @+k: L.Link -> Same(k, Rest.link(more(k)))) -> Same(l, Rest.link(L.Rest.or(x, more))):
  match x:
    case L.Rest{_, Some{_}}: h
    case L.Rest{+k, None{}}: then(l, k, Rest.link(more(k)), h, ih(k))

def rest(b: Bool, +l: L.Link, +o: Bool) -> Same(l, Rest.link(L.Link.rest(b, l, o))):
  match b:
    case True{}:
      rest.all(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), o || Bool.not(L.Link.runs(l)), l, woken(L.Link.near(l, L.Who.one{}), L.Who.one{}, l, near(l, L.Who.one{})))
    case False{}:
      rest.all(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})), Bool.not(L.Link.runs(l)) && Nat.is_lt(0n, L.Side.count(L.Link.side(l, L.Who.out{}))), l,
        rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), l, woken(L.Link.near(l, L.Who.one{}), L.Who.one{}, l, near(l, L.Who.one{})),
          +m => rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}, m, woken(L.Link.near(m, L.Who.two{}), L.Who.two{}, m, near(m, L.Who.two{})), +k => {==})))

def ask_said(l: L.Link) -> Same(l, L.Link.ask_said(l)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def end(x: L.Said, y: L.Rest, +l: L.Link, h: Same(l, Rest.link(y))) -> {Fa.Out.gone(L.Said.end(x, y)) == L.Link.gone(l) : L.Us()}:
  match x y:
    case L.Said{_, _} L.Rest{+k, _}: then(l, k, L.Link.ask_said(k), h, ask_said(k))

def out(x: L.Line, +b: Bool) -> {Fa.Out.gone(L.Line.out(x, b)) == L.Link.gone(L.Line.link(x)) : L.Us()}:
  match x:
    case L.Line{+l, +rev, _, _}:
      +o = {Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))) : Bool}
      end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), L.Rest.all(L.Link.rest(L.Link.main(l), l, b), o), l, rest.all(L.Link.rest(L.Link.main(l), l, b), o, l, rest(L.Link.main(l), l, b)))

# The message
# -----------

def message(+l: L.Link, +b: Bool, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +fl: Pr.Fine(l, d, g, z)) -> He.Once(Fa.Out.gone(L.Link.out_of(l, b))):
  +k = {Py.AFTER(l) : L.Link}
  +ev = {Ec.evict(l, L.Who.out{}, Wa.plain(d, g, Ph.H(z)), Nil{}, 0n, 0n, fl) : K.P2(Pr.Fine(k, d, g, z), Ec.Gave(l, k, L.Who.out{}, Ec.given(Ec.turned(l, L.Who.out{}))))}
  +vl = {Ol.gave.veil(l, k, Ec.given(Ec.turned(l, L.Who.out{})), K.p2.snd(Pr.Fine(k, d, g, z), Ec.Gave(l, k, L.Who.out{}, Ec.given(Ec.turned(l, L.Who.out{}))), ev)) : Rg.Veiled(l, k, L.Who.out{})}
  +us = {Rw.heard.main(l, L.Who.out{}, d, g, I.X.none(), Fr.fine.spots(l, Wa.plain(d, g, Ph.H(z)), Nil{}, 0n, 0n, fl)) : {L.Side.user(L.Link.side(l, L.Who.out{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}}
  +e = {Equal.trans(L.Us(), Fa.Out.gone(L.Link.out_of(l, b)), L.Link.gone(L.Line.link(Py.ROW(l))), L.Link.gone(k), out(Py.ROW(l), b), Py.stays.gone(k, L.Line.link(Py.ROW(l)), Ol.stays(l, vl, us))) : {Fa.Out.gone(L.Link.out_of(l, b)) == L.Link.gone(k) : L.Us()}}
  %Equal.sym(L.Us(), Fa.Out.gone(L.Link.out_of(l, b)), L.Link.gone(k), e) : He.Once(_)
  link(k, z, Pr.nodes.of(k, d, g, z, K.p2.fst(Pr.Fine(k, d, g, z), Ec.Gave(l, k, L.Who.out{}, Ec.given(Ec.turned(l, L.Who.out{}))), ev)))

def good(e: Pp.Env, +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, k: Pp.Good(e, t, l, h, a, b)) -> He.Once(Fa.Out.gone(L.Link.out_of(l, False{}))):
  match e h k:
    case Pp.Env{_, _, _, _} N.Heap{_, _} Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{Tuple{Tuple{_, Tuple{Tuple{+fl, _}, _}}, _}, _}}}}}: message(l, False{}, d, g, z, fl)

# the message gives up each body once
def Once.law() -> Type:
  @+e: Pp.Env -> @+t: Ro.Talk -> @+l: L.Link -> @+h: Pp.Heap() -> @+a: Ro.Talk -> @+b: Ro.Talk -> Pp.Good(e, t, l, h, a, b) -> He.Once(Fa.Out.gone(L.Link.out_of(l, False{})))

# LAW
def proven() -> Once.law():
  +e => +t => +l => +h => +a => +b => k => good(e, t, l, h, a, b, k)
