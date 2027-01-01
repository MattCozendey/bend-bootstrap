# What the pair keeps of the message of a role is not larger than the message
# ===========================================================================
#
# Small of pair_state.bend: the word of the user, the request and the names that wait to be said fit into what the due allows.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./rows.bend as R
import ./notes.bend as Nn
import ./sizes.bend as Sz
import ./most.bend as M
import ./dues.bend as Du
import ./told_law.bend as Tl
import ./pair_state.bend as Ps

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# What stays
# ----------

# no request is left, but the one of this message
def Quiet(last: Ro.Last, -m: L.Link) -> Data:
  match last:
    case Ro.Last.ask{_}:
      Unit
    case _:
      {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}

def Unasked(last: Ro.Last, -l: L.Link, -m: L.Link) -> Data:
  match last:
    case Ro.Last.ask{_}:
      Unit
    case _:
      {L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>}

def quiet(last: Ro.Last, -l: L.Link, -m: L.Link, e: {L.Link.ask(l) == None{} : Maybe<&2, L.Body>}, h: Unasked(last, l, m)) -> Quiet(last, m):
  match last h:
    case Ro.Last.ask{_} _:
      Unit{}
    case Ro.Last.go{} h1:
      Equal.trans(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), None{}, h1, e)
    case Ro.Last.wait{_} h1:
      Equal.trans(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), None{}, h1, e)

# w spoke, and its last word was last
def Stays(w: L.Who, last: Ro.Last, -l: L.Link, -m: L.Link) -> Data:
  match w:
    case L.Who.one{}:
      K.P2({L.Link.cap(m) == L.Link.cap(l) : Nat}, K.P2(Tl.Wordless(m, L.Who.one{}), Quiet(last, m)))
    case _:
      K.P2({L.Link.cap(m) == L.Link.cap(l) : Nat}, K.P2({L.Side.user(L.Link.side(m, L.Who.one{})) == L.Side.user(L.Link.side(l, L.Who.one{})) : Maybe<&2, Ro.Say<L.Body>>},
        K.P2({L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>}, {L.Side.wait(L.Link.side(m, L.Who.one{})) == L.Side.wait(L.Link.side(l, L.Who.one{})) : L.Wait})))

def closed(last: Ro.Last, +f: R.Fix, +y: R.Fix, -G: Type, h: Tl.Closed(last, f, y), k: Unasked(last, R.Fix.l0(f), R.Fix.l0(y)) -> Tl.Closed(last, f, y) -> G) -> G:
  match last h:
    case Ro.Last.ask{_} h1:
      k(Unit{})(h1)
    case Ro.Last.go{} Tuple{+a, b}:
      k(a)(Tuple{a, b})
    case Ro.Last.wait{_} Tuple{+a, b}:
      k(a)(Tuple{a, b})

# The last word
# -------------

def named.of(-l: L.Link, -s: L.Side, -x: L.Wait, -n: Nat, e: {L.Link.side(l, L.Who.one{}) == s : L.Side}, f: {I.Wait.names(L.Side.wait(s)) == I.Wait.names(x) : L.Us()}, h: Le(M.len(I.Wait.names(x)), n)) -> Le(Sz.named(l), n):
  %Equal.sym(L.Side, L.Link.side(l, L.Who.one{}), s, e) : Le(M.len(I.Wait.names(L.Side.wait(_))), n)
  %Equal.sym(L.Us(), I.Wait.names(L.Side.wait(s)), I.Wait.names(x), f) : Le(M.len(_), n)
  h

def set.one(l: L.Link, -s: L.Side) -> {L.Link.side(L.Link.set(l, L.Who.one{}, s), L.Who.one{}) == s : L.Side}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def ask.one(l: L.Link, -q: Maybe<&2, L.Body>) -> {L.Link.side(L.Link.with_ask(l, q), L.Who.one{}) == L.Link.side(l, L.Who.one{}) : L.Side}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def ask.is(l: L.Link, -q: Maybe<&2, L.Body>) -> {L.Link.ask(L.Link.with_ask(l, q)) == q : Maybe<&2, L.Body>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# LAW: role one names no more than its last word says
def named(x: Ro.Last, +l: L.Link, +q: Maybe<&2, L.Body>) -> Le(Sz.named(L.Link.last(x, L.Who.one{}, l, q)), Du.need(x)):
  match x:
    case Ro.Last.go{}:
      +o = {L.Link.side(l, L.Who.one{}) : L.Side}
      +s = {L.Side.rests(o, L.Wait.none{}, Tr.Tree.none{}, Nil{}) : L.Side}
      named.of(L.Link.set(l, L.Who.one{}, s), s, L.Wait.none{}, 0n, set.one(l, s), Du.rests.names(o, L.Wait.none{}, Tr.Tree.none{}, Nil{}), {==})
    case Ro.Last.ask{Ro.Spot{+a, +n}}:
      +o = {L.Link.side(l, L.Who.one{}) : L.Side}
      +s = {L.Side.rests(o, L.Wait.user{}, Tr.Tree.none{}, Nil{}) : L.Side}
      +m = {L.Link.set(l, L.Who.one{}, s) : L.Link}
      named.of(L.Link.with_ask(m, q), s, L.Wait.user{}, n, Equal.trans(L.Side, L.Link.side(L.Link.with_ask(m, q), L.Who.one{}), L.Link.side(m, L.Who.one{}), s, ask.one(m, q), set.one(l, s)), Du.rests.names(o, L.Wait.user{}, Tr.Tree.none{}, Nil{}), K.le.of_zero(n))
    case Ro.Last.wait{Nil{}}:
      +o = {L.Link.side(l, L.Who.one{}) : L.Side}
      +s = {L.Side.rests(o, L.Wait.any{}, Tr.Tree.none{}, Nil{}) : L.Side}
      named.of(L.Link.set(l, L.Who.one{}, s), s, L.Wait.any{}, 0n, set.one(l, s), Du.rests.names(o, L.Wait.any{}, Tr.Tree.none{}, Nil{}), {==})
    case Ro.Last.wait{Con{+t, +ts}}:
      +o = {L.Link.side(l, L.Who.one{}) : L.Side}
      +x0 = {L.Waits{Nil{}, Tr.Tree.none{}, Nil{}} : L.Waits}
      +y = {L.Waits.of(Con{t, ts}, l, L.Who.one{}, x0) : L.Waits}
      +s = {L.Side.waits(o, y) : L.Side}
      +cs = {Du.Waits.cs(y) : L.Us()}
      +n = {M.len(Con{t, ts}) : Nat}
      named.of(L.Link.set(l, L.Who.one{}, s), s, L.Wait.named{cs, Nil{}}, n, set.one(l, s), Du.waits.names(o, y),
        (%Equal.sym(Nat, M.len(cs), Nat.add(n, 0n), Du.waits.of(Con{t, ts}, l, L.Who.one{}, x0)) : Le(_, n); %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : Le(_, n); K.le.refl(n)))

# the request is as long as the message says
def Sized(last: Ro.Last, -q: Maybe<&2, L.Body>) -> Data:
  Le(Sz.Ask.size(q), Du.need(last))

def asked(x: Ro.Last, +l: L.Link, +q: Maybe<&2, L.Body>, hq: Sized(x, q), h: Quiet(x, L.Link.last(x, L.Who.one{}, l, q))) -> Le(Sz.Ask.size(L.Link.ask(L.Link.last(x, L.Who.one{}, l, q))), Du.need(x)):
  match x hq h:
    case Ro.Last.ask{Ro.Spot{_, +n}} hq1 _:
      +m = {L.Link.set(l, L.Who.one{}, L.Side.rests(L.Link.side(l, L.Who.one{}), L.Wait.user{}, Tr.Tree.none{}, Nil{})) : L.Link}
      %Equal.sym(Maybe<&2, L.Body>, L.Link.ask(L.Link.with_ask(m, q)), q, ask.is(m, q)) : Le(Sz.Ask.size(_), n)
      hq1
    case Ro.Last.go{} _ h1:
      %Equal.sym(Maybe<&2, L.Body>, L.Link.ask(L.Link.last(Ro.Last.go{}, L.Who.one{}, l, q)), None{}, h1) : Le(Sz.Ask.size(_), 0n)
      {==}
    case Ro.Last.wait{+ts} _ h1:
      %Equal.sym(Maybe<&2, L.Body>, L.Link.ask(L.Link.last(Ro.Last.wait{ts}, L.Who.one{}, l, q)), None{}, h1) : Le(Sz.Ask.size(_), M.len(ts))
      K.le.of_zero(M.len(ts))

# The message
# -----------

def Now.link(x: Tl.Now) -> L.Link:
  match x:
    case Tl.Now{l, _}:
      l

def Bound(last: Ro.Last, -l: L.Link) -> Data:
  K.P2(Le(Sz.Ask.size(L.Link.ask(l)), Du.need(last)), Le(Sz.named(l), Du.need(last)))

def Asked.sized(last: Ro.Last, k: Ne.Asked<T.Bytes()>) -> Data:
  match k:
    case Ne.Asked{_, q}:
      Sized(last, q)

def request.size(x: Ro.Last, q: Tl.Body(), h: Tl.Heap()) -> Asked.sized(x, Tl.request(x, q, h)):
  match x h:
    case Ro.Last.ask{Ro.Spot{_, +n}} Ne.Heap{_, _}:
      K.le.refl(n)
    case Ro.Last.go{} _:
      {==}
    case Ro.Last.wait{+ts} _:
      K.le.of_zero(M.len(ts))

def by.parts(p: Ne.Parts<T.Bytes()>, +l: L.Link, +ns: Nn.Notes(), +x: Ro.Last, +q: Maybe<&2, L.Body>, +hq: Sized(x, q), h: Quiet(x, Now.link(Tl.now.parts(p, l, L.Who.one{}, ns, x, q)))) -> Bound(x, Now.link(Tl.now.parts(p, l, L.Who.one{}, ns, x, q))):
  match p h:
    case Ne.Parts{_, +ps} h1:
      +n = {L.Link.notes(ns, L.Who.one{}, L.Link.parts(ps, L.Who.one{}, L.Link.taken(l, L.Who.one{}))) : L.Link}
      Tuple{asked(x, n, q, hq, h1), named(x, n, q)}

def by.asked(k: Ne.Asked<T.Bytes()>, +ps: List<&2, Tl.Piece>, +l: L.Link, +ns: Nn.Notes(), +x: Ro.Last, hk: Asked.sized(x, k), h: Quiet(x, Now.link(Tl.now.asked(k, ps, l, L.Who.one{}, ns, x)))) -> Bound(x, Now.link(Tl.now.asked(k, ps, l, L.Who.one{}, ns, x))):
  match k hk h:
    case Ne.Asked{+hp, +q} +hq h1:
      by.parts(Tl.parts(ps, Ne.Parts{hp, Nil{}}), l, ns, x, q, hq, h1)

# LAW: the request and the names of role one, after its message
def bound(m: Tl.Message, +l: L.Link, +hp: Tl.Heap(), h: Quiet(Tl.Message.last(m), Now.link(Tl.now(m, l, L.Who.one{}, hp)))) -> Bound(Tl.Message.last(m), Now.link(Tl.now(m, l, L.Who.one{}, hp))):
  match m h:
    case Tl.Message{+ps, +ns, +x, +q} h1:
      by.asked(Tl.request(x, q, hp), ps, l, ns, x, request.size(x, q, hp), h1)

# The due
# -------

def kept.le(+a: Nat, +n: Nat, -f: Nat, -g: Nat, +most: Nat, h: {Ro.Due.is_kept(Ro.Due{True{}, f, g, most}, n) == True{} : Bool}, k: Le(a, n)) -> Le(a, most):
  K.le.trans(a, n, most, k, h)

def one.of(all: Ro.Due, one: Ro.Due, +cap: Nat, +l: L.Link, +m: L.Link, +a: Nat, +n: Nat, h: Ps.Small.of(all, one, cap, l), ec: {L.Link.cap(m) == L.Link.cap(l) : Nat}, hw: Tl.Wordless(m, L.Who.one{}), ha: Le(Sz.Ask.size(L.Link.ask(m)), a), hn: Le(Sz.named(m), a), +hk: {Ro.Due.is_kept(one, n) == True{} : Bool}, +ka: Le(a, n)) -> Ps.Small.of(all, one, cap, m):
  match all one h hk:
    case Ro.Due{True{}, _, +long, _} Ro.Due{True{}, +f, +g, +most} Tuple{x, _} +hk1:
      Tuple{Equal.trans(Nat, L.Link.cap(m), L.Link.cap(l), cap, ec, x), Tuple{(%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(m, L.Who.one{})), None{}, hw) : Le(Sz.Word.size(_), long); K.le.of_zero(long)),
        Tuple{K.le.trans(Sz.Ask.size(L.Link.ask(m)), a, most, ha, kept.le(a, n, f, g, most, hk1, ka)), K.le.trans(Sz.named(m), a, most, hn, kept.le(a, n, f, g, most, hk1, ka))}}}
    case Ro.Due{True{}, _, _, _} Ro.Due{False{}, _, _, _} _ _:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{True{}, _, _, _} _ _:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{False{}, _, _, _} _ _:
      Unit{}

# a: what the last word needs. n: the size of the message
def one(d: Ps.Dues, +l: L.Link, +m: L.Link, +a: Nat, +n: Nat, h: Ps.Small(d, l), ec: {L.Link.cap(m) == L.Link.cap(l) : Nat}, hw: Tl.Wordless(m, L.Who.one{}), hb: K.P2(Le(Sz.Ask.size(L.Link.ask(m)), a), Le(Sz.named(m), a)), hk: {Ro.Due.is_kept(Ps.Dues.one(d), n) == True{} : Bool}, ka: Le(a, n)) -> Ps.Small(d, m):
  match d h hb hk:
    case Ps.Dues{+all, +one, _, +cap} h1 Tuple{ha, hn} hk1:
      one.of(all, one, cap, l, m, a, n, h1, ec, hw, ha, hn, hk1, ka)

def two.of(all: Ro.Due, one: Ro.Due, +cap: Nat, +l: L.Link, +m: L.Link, h: Ps.Small.of(all, one, cap, l), ec: {L.Link.cap(m) == L.Link.cap(l) : Nat}, eu: {L.Side.user(L.Link.side(m, L.Who.one{})) == L.Side.user(L.Link.side(l, L.Who.one{})) : Maybe<&2, Ro.Say<L.Body>>}, ea: {L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>},
  ew: {L.Side.wait(L.Link.side(m, L.Who.one{})) == L.Side.wait(L.Link.side(l, L.Who.one{})) : L.Wait}) -> Ps.Small.of(all, one, cap, m):
  match all one h:
    case Ro.Due{True{}, _, +long, _} Ro.Due{True{}, _, _, +most} Tuple{x, Tuple{y, Tuple{z, k}}}:
      Tuple{Equal.trans(Nat, L.Link.cap(m), L.Link.cap(l), cap, ec, x), Tuple{(%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(m, L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), eu) : Le(Sz.Word.size(_), long); y),
        Tuple{(%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), ea) : Le(Sz.Ask.size(_), most); z), (%Equal.sym(L.Wait, L.Side.wait(L.Link.side(m, L.Who.one{})), L.Side.wait(L.Link.side(l, L.Who.one{})), ew) : Le(List.length(&2, U32, I.Wait.names(_)), most); k)}}}
    case Ro.Due{True{}, _, _, _} Ro.Due{False{}, _, _, _} _:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{True{}, _, _, _} _:
      Unit{}
    case Ro.Due{False{}, _, _, _} Ro.Due{False{}, _, _, _} _:
      Unit{}

def two(d: Ps.Dues, +l: L.Link, +m: L.Link, h: Ps.Small(d, l), ec: {L.Link.cap(m) == L.Link.cap(l) : Nat}, eu: {L.Side.user(L.Link.side(m, L.Who.one{})) == L.Side.user(L.Link.side(l, L.Who.one{})) : Maybe<&2, Ro.Say<L.Body>>}, ea: {L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>},
  ew: {L.Side.wait(L.Link.side(m, L.Who.one{})) == L.Side.wait(L.Link.side(l, L.Who.one{})) : L.Wait}) -> Ps.Small(d, m):
  match d h:
    case Ps.Dues{+all, +one, _, +cap} h1:
      two.of(all, one, cap, l, m, h1, ec, eu, ea, ew)
