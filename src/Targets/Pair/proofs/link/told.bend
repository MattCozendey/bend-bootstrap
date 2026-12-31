# What a role said, proven
# ========================
#
# The blocks, the notes and the last word, one after the other.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./supply.bend as Su
import ./traces.bend as Tc
import ./notes.bend as Nn
import ./tokens.bend as Tk
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_cancel.bend as Rc
import ./line.bend as Ln
import ./grows.bend as Gr
import ./grows_bodies.bend as Gb
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_word.bend as Wo
import ./told_heap.bend as Hp
import ./told_side.bend as Sd
import ./told_last.bend as La
import ./told_run.bend as Ru
import ./told_ends.bend as Te
import ./told_list.bend as Nt
import ./told_first.bend as Fi
import ./told_talk.bend as Fk

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# A right request has its bytes
# -----------------------------

def two.end(-A: Data, +v: Ro.Talk, -next: Nn.Talks(), h: A & next(v)) -> Sigma<Ro.Talk, u => next(u)>:
  match h:
    case Tuple{_, a}:
      Tuple{v, a}

def fork.end(-r: Ro.Run, -main: Bool, +t: Ro.Talk, +under: Maybe<&2, U32>, +k: U32, -at: U32, -next: Nn.Talks(), h: {Ro.Parent.is_ok(main, under, W.work(t)) == True{} : Bool} & {Ro.Table.get(~Ro.Open, W.open(t), k) == None{} : Maybe<&2, Ro.Open>} & Sigma<Pa.Offer, o => {Ro.Item.offer(Ro.Table.get(~Bo.Item, W.sent(t), at)) == Some{o} : Maybe<&2, Pa.Offer>} & Ro.Offer.is_real(r, o) & next(Fk.forked(t, k, Ro.Open{under, o}))>) ->
  Sigma<Ro.Talk, u => next(u)>:
  match h:
    case Tuple{_, Tuple{_, Tuple{+o, Tuple{_, Tuple{_, a}}}}}:
      Tuple{Fk.forked(t, k, Ro.Open{under, o}), a}

def ready.end(-r: Ro.Run, +t: Ro.Talk, +k: U32, -at: U32, -next: Nn.Talks(), h: Sigma<Pa.Offer, o => Sigma<Fl.Val, v => {Ro.Table.get(~Pa.Offer, W.work(t), k) == Some{o} : Maybe<&2, Pa.Offer>} & {Ro.Item.value(Ro.Table.get(~Bo.Item, W.sent(t), at)) == Some{v} : Maybe<&2, Fl.Val>} & Ro.Offer.gives(r, o, v) & next(Sa.stopped(t, k))>>) -> Sigma<Ro.Talk, u => next(u)>:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}:
      Tuple{Sa.stopped(t, k), a}

def note.end(n: Ro.Note, +r: Ro.Run, -main: Bool, +t: Ro.Talk, -next: Nn.Talks(), h: Ro.Note.is_right(n, r, main, t, next)) -> Sigma<Ro.Talk, v => next(v)>:
  match n:
    case Ro.Note.fork{+under, +k, +at}:
      fork.end(r, main, t, under, k, at, next, Nt.fork.rule(t, r, main, under, k, at, next, h))
    case Ro.Note.ready{+k, +at}:
      ready.end(r, t, k, at, next, Nt.ready.rule(t, r, k, at, next, h))
    case Ro.Note.none{+k}:
      two.end({Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, W.work(t), k)) == True{} : Bool}, Sa.stopped(t, k), next, Nt.none.rule(t, k, next, h))
    case Ro.Note.drop{+k}:
      two.end({Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(t), k)) == True{} : Bool}, Wo.dropped(t, k), next, Nt.drop.rule(t, k, next, h))

def notes.more(-rest: Nn.Notes(), -r: Ro.Run, -main: Bool, -next: Nn.Talks(), h: Sigma<Ro.Talk, v => Ro.Notes.are_right(rest, r, main, v, next)>, f: @+v: Ro.Talk -> Ro.Notes.are_right(rest, r, main, v, next) -> Sigma<Ro.Talk, u => next(u)>) -> Sigma<Ro.Talk, u => next(u)>:
  match h:
    case Tuple{+v, a}:
      f(v)(a)

def notes.end(ns: Nn.Notes(), +r: Ro.Run, +main: Bool, +t: Ro.Talk, -next: Nn.Talks(), h: Ro.Notes.are_right(ns, r, main, t, next)) -> Sigma<Ro.Talk, v => next(v)>:
  match ns:
    case Nil{}:
      Tuple{t, h}
    case Con{+n, +rest}:
      notes.more(rest, r, main, next, note.end(n, r, main, t, u => Ro.Notes.are_right(rest, r, main, u, next), h), (+v) => g => notes.end(rest, r, main, v, next, g))

def under.next(t: Ro.Talk, s: Ro.Sent, -next: Nn.Talks(), h: Ro.Sent.next(t, s, next)) -> next(Nn.under(t, s)):
  match t s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}:
      h

def no.bytes(-r: Ro.Run, -main: Bool, -v: Ro.Talk, -next: Nn.Talks(), -G: Type, h: {main == True{} : Bool} & Sigma<T.Bytes(), q => Sigma<List<&2, Nat>, ns => {None{} == Some{q} : Tl.Body()} & Tl.Gives(r, W.asked(v), q, ns) & next(La.waited(v, Ro.Wait.response{}, List.append(&2, T.Bytes(), W.asked(v), [q])))>>) -> G:
  match h:
    case Tuple{_, Tuple{q, Tuple{_, Tuple{e, _}}}}:
      K.none.some(T.Bytes(), G, q, e)

def no.request(+r: Ro.Run, -main: Bool, -s: Ro.Spot, -next: Nn.Talks(), -G: Type, h: Sigma<Ro.Talk, v => Te.Ends(Ro.Last.ask{s}, r, main, None{}, v, next)>) -> G:
  match h:
    case Tuple{+v, a}:
      no.bytes(r, main, v, next, G, Te.ask.rule(r, main, v, None{}, next, a))

# From the first state to the last one
# ------------------------------------

# the message is right, with the bytes q of its request
def Right(ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +q: Tl.Body(), +r: Ro.Run, +main: Bool, +names: Bo.Names, +t: Ro.Talk, next: Nn.Talks()) -> Type:
  Sigma<Ro.Sent, s => {Tl.reads(ps, names, Some{Ro.Talk.sent(t)}) == Some{s} : Maybe<&2, Ro.Sent>} & Ro.Sent.next(t, s, u => Ro.Notes.are_right(ns, r, main, u, v => Te.Ends(last, r, main, q, v, next)))>

# after ps, ns and last. x: the state before them. m: the link after them
def Whole(+p: R.Fix, +ln: List<&2, Ro.Spot>, +ps: List<&2, Tl.Piece>, +last: Ro.Last, +m: L.Link, +hp: Ru.Heap(), next: Nn.Talks()) -> Type:
  Sigma<Ru.Cur, z => K.P2({Ru.Cur.l(z) == m : L.Link}, {Ru.heap(z) == Ru.after(ps, hp) : Ru.Heap()}) & next(Ru.Cur.t(z)) & {Ro.Talk.lent(Ru.Cur.t(z)) == ln : List<&2, Ro.Spot>} & Tk.Tokens(R.Fix.r(p), Ru.Cur.l(z), R.Fix.d(Ru.at(p, z))) & Tl.Closed(last, p, Ru.at(p, z)) &
    K.P2(Tl.Stands(Ru.at(p, z)), K.P2(R.Awake(Ru.Cur.l(z), R.Fix.w(p)), K.P2(Ln.Waits(Ru.Cur.l(z), R.Fix.w(p), Ru.Cur.t(z)), K.P2(Tl.Beside(p, Ru.at(p, z)), K.P2(Tl.Wordless(Ru.Cur.l(z), R.Fix.w(p)), {W.rest(Ru.Cur.t(z)) == W.rest(R.Fix.t(p)) : List<&2, I.Bs()>})))))>

def ask.same(+p: R.Fix, +y: R.Fix, h: S.Since(p, y)) -> {L.Link.ask(R.Fix.l0(y)) == L.Link.ask(R.Fix.l0(p)) : Maybe<&2, L.Body>}:
  Equal.cong(S.Own, Maybe<&2, L.Body>, z => S.Own.ask(z), S.own(R.Fix.l0(y), R.Fix.w(p)), S.own(R.Fix.l0(p), R.Fix.w(p)), Nt.since.own(p, y, h))

def word.same(+p: R.Fix, +y: R.Fix, h: S.Since(p, y)) -> {L.Side.user(L.Link.side(R.Fix.l0(y), R.Fix.w(p))) == L.Side.user(L.Link.side(R.Fix.l0(p), R.Fix.w(p))) : Maybe<&2, Ro.Say<L.Body>>}:
  Equal.cong(S.Own, Maybe<&2, Ro.Say<L.Body>>, z => S.Own.word(z), S.own(R.Fix.l0(y), R.Fix.w(p)), S.own(R.Fix.l0(p), R.Fix.w(p)), Nt.since.own(p, y, h))

def asked.same(+p: R.Fix, +y: R.Fix, h: S.Since(p, y)) -> {W.asked(R.Fix.t(y)) == W.asked(R.Fix.t(p)) : List<&2, I.Bs()>}:
  S.kin.asked(R.Fix.t(p), R.Fix.t(y), Nt.since.kin(p, y, h))

def quiet(+p: R.Fix, +c: Ru.Cur, +z: Ru.Cur, +b: S.Since(p, Ru.at(p, c)), h: K.P2({L.Link.ask(R.Fix.l0(Ru.at(Ru.at(p, c), z))) == L.Link.ask(R.Fix.l0(Ru.at(p, c))) : Maybe<&2, L.Body>}, K.P2({W.asked(R.Fix.t(Ru.at(Ru.at(p, c), z))) == W.asked(R.Fix.t(Ru.at(p, c))) : List<&2, T.Bytes()>}, {I.Wait.is_asking(W.wait(R.Fix.t(Ru.at(Ru.at(p, c), z)))) == False{} : Bool}))) ->
  K.P2({L.Link.ask(R.Fix.l0(Ru.at(p, z))) == L.Link.ask(R.Fix.l0(p)) : Maybe<&2, L.Body>}, K.P2({W.asked(R.Fix.t(Ru.at(p, z))) == W.asked(R.Fix.t(p)) : List<&2, T.Bytes()>}, {I.Wait.is_asking(W.wait(R.Fix.t(Ru.at(p, z)))) == False{} : Bool})):
  match z h:
    case Ru.Cur{+t, +l, _, _, _, _, _, _} Tuple{h1, Tuple{h2, h3}}:
      +y = {Ru.at(p, c) : R.Fix}
      Tuple{Equal.trans(Maybe<&2, L.Body>, L.Link.ask(l), L.Link.ask(R.Fix.l0(y)), L.Link.ask(R.Fix.l0(p)), h1, ask.same(p, y, b)), Tuple{Equal.trans(List<&2, T.Bytes()>, W.asked(t), W.asked(R.Fix.t(y)), W.asked(R.Fix.t(p)), h2, asked.same(p, y, b)), h3}}

# the last word is right for the state before too
def closed(x: Ro.Last, +p: R.Fix, c: Ru.Cur, z: Ru.Cur, +b: S.Since(p, Ru.at(p, c)), h: Tl.Closed(x, Ru.at(p, c), Ru.at(Ru.at(p, c), z))) -> Tl.Closed(x, p, Ru.at(p, z)):
  match x c z b h:
    case Ro.Last.ask{_} Ru.Cur{+t, +l, +d, +g, +h0, +a, +names, +bs} Ru.Cur{+t2, _, _, _, _, _, _, _} +b1 Tuple{+n, Tuple{+size, Tuple{+q, Tuple{+ns, Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, Tuple{h5, h6}}}}}}}}}:
      +e = {asked.same(p, Ru.at(p, Ru.Cur{t, l, d, g, h0, a, names, bs}), b1) : {W.asked(t) == W.asked(R.Fix.t(p)) : List<&2, T.Bytes()>}}
      Tuple{n, Tuple{size, Tuple{q, Tuple{ns, Tuple{h1, Tuple{h2, Tuple{(%e : Tl.Gives(R.Fix.r(p), _, q, ns); h3), Tuple{(%e : {W.asked(t2) == List.append(&2, T.Bytes(), _, [q]) : List<&2, T.Bytes()>}; h4), Tuple{h5, h6}}}}}}}}}
    case Ro.Last.go{} +c1 +z1 +b1 +h1:
      quiet(p, c1, z1, b1, h1)
    case Ro.Last.wait{_} +c1 +z1 +b1 +h1:
      quiet(p, c1, z1, b1, h1)

def read.few(m: Maybe<&2, T.Bytes()>, -k: Maybe<&2, T.Bytes()>, -sz: Nat, -q: T.Bytes(), f: Tc.Few(T.Bytes(), m, k), h: {Ro.Bytes.exact(m, sz) == Some{q} : Tl.Body()}) -> {Ro.Bytes.exact(k, sz) == Some{q} : Tl.Body()}:
  match m:
    case Some{+v}:
      %Equal.sym(Maybe<&2, T.Bytes()>, k, Some{v}, f) : {Ro.Bytes.exact(_, sz) == Some{q} : Tl.Body()}
      h
    case None{}:
      K.none.some(T.Bytes(), {Ro.Bytes.exact(k, sz) == Some{q} : Tl.Body()}, q, h)

def since.bytes(+p: R.Fix, +y: R.Fix, h: S.Since(p, y)) -> S.Fewer(R.Fix.b(p), R.Fix.b(y)):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, a}}}, _}:
      a

def since.beside(+p: R.Fix, +y: R.Fix, h: S.Since(p, y)) -> Tl.Beside.of(R.Fix.w(p), R.Fix.d(p), R.Fix.l0(p), R.Fix.b(p), R.Fix.d(y), R.Fix.l0(y), R.Fix.b(y)):
  match h:
    case Tuple{a, _}:
      a

# the request still waits in the heap
def pending(x: Ro.Last, q: Tl.Body(), e: Maybe<&2, L.Body>, +p: R.Fix, +y: R.Fix, +b: S.Since(p, y), h: Te.Pending(x, q, e, p)) -> Te.Pending(x, q, e, y):
  match x q e h:
    case Ro.Last.ask{_} Some{+qb} Some{L.Body{+n0, +sz}} Tuple{h1, h2}:
      Tuple{Equal.trans(Maybe<&2, L.Body>, L.Link.ask(R.Fix.l0(y)), L.Link.ask(R.Fix.l0(p)), None{}, ask.same(p, y, b), h1),
        read.few(Tr.Tree.get(~T.Bytes(), R.Fix.b(p), n0), Tr.Tree.get(~T.Bytes(), R.Fix.b(y), n0), sz, qb, Ev.out(n => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), R.Fix.b(p), n), Tr.Tree.get(~T.Bytes(), R.Fix.b(y), n)), since.bytes(p, y, b), n0), h2)}
    case Ro.Last.ask{_} None{} Some{L.Body{+n0, +sz}} Tuple{h1, _}:
      Tuple{Equal.trans(Maybe<&2, L.Body>, L.Link.ask(R.Fix.l0(y)), L.Link.ask(R.Fix.l0(p)), None{}, ask.same(p, y, b), h1), Unit{}}
    case Ro.Last.ask{_} _ None{} h1:
      h1
    case Ro.Last.go{} _ None{} _:
      Unit{}
    case Ro.Last.go{} _ Some{_} h1:
      h1
    case Ro.Last.wait{_} _ None{} _:
      Unit{}
    case Ro.Last.wait{_} _ Some{_} h1:
      h1

# The last word
# -------------

# p: the first state. c: the state after the notes
def done(+p: R.Fix, c: Ru.Cur, +ln: List<&2, Ro.Spot>, +ps: List<&2, Tl.Piece>, +last: Ro.Last, +m: L.Link, +hp: Ru.Heap(), -next: Nn.Talks(), +b: S.Since(p, Ru.at(p, c)), +eh: {Ru.heap(c) == Ru.after(ps, hp) : Ru.Heap()}, +el: {Ro.Talk.lent(Ru.Cur.t(c)) == ln : List<&2, Ro.Spot>}, h: Te.Done(Ru.at(p, c), last, m, next)) -> Whole(p, ln, ps, last, m, hp, next):
  match c b eh el h:
    case Ru.Cur{+t, +l, +d, +g, +h0, +a, +names, +bs} +b1 +e1 +l1 Tuple{Ru.Cur{+t2, +l2, +d2, +g2, +h2, +a2, +names2, +bs2}, Tuple{Tuple{+a3, +b3}, Tuple{n3, Tuple{Tuple{tk, Tuple{st, Tuple{aw, Tuple{wt, Tuple{bz, wl}}}}}, Tuple{cl, Tuple{re, le}}}}}}:
      +c1 = {Ru.Cur{t, l, d, g, h0, a, names, bs} : Ru.Cur}
      +y = {Ru.at(p, c1) : R.Fix}
      +z = {Ru.Cur{t2, l2, d2, g2, h2, a2, names2, bs2} : Ru.Cur}
      Tuple{z, Tuple{Tuple{a3, Equal.trans(Ru.Heap(), Ne.Heap{names2, bs2}, Ne.Heap{names, bs}, Ru.after(ps, hp), b3, e1)}, Tuple{n3, Tuple{Equal.trans(List<&2, Ro.Spot>, Ro.Talk.lent(t2), Ro.Talk.lent(t), ln, le, l1), Tuple{tk, Tuple{closed(last, p, c1, z, b1, cl),
        Tuple{st, Tuple{aw, Tuple{wt, Tuple{S.beside.then(R.Fix.w(p), R.Fix.d(p), R.Fix.l0(p), R.Fix.b(p), d, l, bs, d2, l2, bs2, since.beside(p, y, b1), bz), Tuple{wl, Equal.trans(List<&2, I.Bs()>, W.rest(t2), W.rest(t), W.rest(R.Fix.t(p)), re, S.kin.rest(R.Fix.t(p), t, Nt.since.kin(p, y, b1)))}}}}}}}}}}}

# what is known at the start
def Known(+p: R.Fix, +last: Ro.Last, +q: Tl.Body(), +e: Maybe<&2, L.Body>) -> Data:
  K.P2(Nt.Still(p), K.P2({L.Side.user(L.Link.side(R.Fix.l0(p), R.Fix.w(p))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, Te.Pending(last, q, e, p)))

def before.of(+p: R.Fix, +y: R.Fix, -last: Ro.Last, -q: Tl.Body(), -e: Maybe<&2, L.Body>, b: S.Since(p, y), tk: Tk.Tokens(R.Fix.r(p), R.Fix.l0(y), R.Fix.d(y)), n: S.Now(y), hp: Hp.Heaps(y, e), pe: Te.Pending(last, q, e, y), hu: {L.Side.user(L.Link.side(R.Fix.l0(y), R.Fix.w(p))) == None{} : Maybe<&2, Ro.Say<L.Body>>},
  er: {R.Fix.r(p) == R.Fix.r(y) : Ro.Run}, ew: {R.Fix.w(p) == R.Fix.w(y) : L.Who}, hs: Nt.Still(y)) -> S.Since(p, y) & Te.Before(y, last, q, e):
  match hs:
    case Tuple{hm, Tuple{hw, Tuple{_, hq}}}:
      Tuple{b, Tuple{(%er : Tk.Tokens(_, R.Fix.l0(y), R.Fix.d(y)); tk), Tuple{n, Tuple{hp, Tuple{pe, Tuple{hm, Tuple{hw, Tuple{(%ew : {L.Side.user(L.Link.side(R.Fix.l0(y), _)) == None{} : Maybe<&2, Ro.Say<L.Body>>}; hu), hq}}}}}}}}

def before(+p: R.Fix, c: Ru.Cur, +last: Ro.Last, +q: Tl.Body(), +e: Maybe<&2, L.Body>, kn: Known(p, last, q, e), g: Ru.Good(p, Ru.at(p, c), e)) -> S.Since(p, Ru.at(p, c)) & Te.Before(Ru.at(p, c), last, q, e):
  match c kn g:
    case Ru.Cur{+t, +l, +d, +g0, +h0, +a, +names, +bs} Tuple{+hs, Tuple{+hu, +pe}} Tuple{tk, Tuple{n, Tuple{+b, hp}}}:
      +c1 = {Ru.Cur{t, l, d, g0, h0, a, names, bs} : Ru.Cur}
      +y = {Ru.at(p, c1) : R.Fix}
      before.of(p, y, last, q, e, b, tk, n, hp, pending(last, q, e, p, y, b, pe), Equal.trans(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(l, R.Fix.w(p))), L.Side.user(L.Link.side(R.Fix.l0(p), R.Fix.w(p))), None{}, word.same(p, y, b), hu), {==}, {==}, Nt.still(p, c1, hs, b))

def ends(+p: R.Fix, +c: Ru.Cur, +ln: List<&2, Ro.Spot>, +ps: List<&2, Tl.Piece>, +last: Ro.Last, +q: Tl.Body(), +e: Maybe<&2, L.Body>, +hp: Ru.Heap(), -next: Nn.Talks(), +eh: {Ru.heap(c) == Ru.after(ps, hp) : Ru.Heap()}, +el: {Ro.Talk.lent(Ru.Cur.t(c)) == ln : List<&2, Ro.Spot>}, h: Te.Ends(last, R.Fix.r(Ru.at(p, c)), R.Fix.main(Ru.at(p, c)), q, R.Fix.t(Ru.at(p, c)), next),
  g: S.Since(p, Ru.at(p, c)) & Te.Before(Ru.at(p, c), last, q, e)) -> Whole(p, ln, ps, last, L.Link.last(last, R.Fix.w(Ru.at(p, c)), R.Fix.l0(Ru.at(p, c)), e), hp, next):
  match g:
    case Tuple{+b, g1}:
      done(p, c, ln, ps, last, L.Link.last(last, R.Fix.w(Ru.at(p, c)), R.Fix.l0(Ru.at(p, c)), e), hp, next, b, eh, el, Te.ends(last, Ru.at(p, c), q, e, next, g1, h))

# as the state says it
def ends.at(+p: R.Fix, c: Ru.Cur, +ln: List<&2, Ro.Spot>, +ps: List<&2, Tl.Piece>, +last: Ro.Last, +q: Tl.Body(), +e: Maybe<&2, L.Body>, +hp: Ru.Heap(), -next: Nn.Talks(), +eh: {Ru.heap(c) == Ru.after(ps, hp) : Ru.Heap()}, +el: {Ro.Talk.lent(Ru.Cur.t(c)) == ln : List<&2, Ro.Spot>}, h: Te.Ends(last, R.Fix.r(p), R.Fix.main(p), q, Ru.Cur.t(c), next), kn: Known(p, last, q, e), g: Ru.Good(p, Ru.at(p, c), e)) ->
  Whole(p, ln, ps, last, L.Link.last(last, R.Fix.w(p), Ru.Cur.l(c), e), hp, next):
  match c eh el h g:
    case Ru.Cur{+t, +l, +d, +g0, +h0, +a, +names, +bs} +e1 +l1 h1 g1:
      +c1 = {Ru.Cur{t, l, d, g0, h0, a, names, bs} : Ru.Cur}
      ends(p, c1, ln, ps, last, q, e, hp, next, e1, l1, h1, before(p, c1, last, q, e, kn, g1))

# The notes, then the last word
# -----------------------------

def noted(+p: R.Fix, +z: Ru.Cur, +ln: List<&2, Ro.Spot>, +ps: List<&2, Tl.Piece>, +last: Ro.Last, +q: Tl.Body(), +e: Maybe<&2, L.Body>, +hp: Ru.Heap(), -next: Nn.Talks(), +m: L.Link, +eh: {Ru.heap(z) == Ru.after(ps, hp) : Ru.Heap()}, +el: {Ro.Talk.lent(Ru.Cur.t(z)) == ln : List<&2, Ro.Spot>}, +kn: Known(p, last, q, e), h: Nt.Went(p, z, m, e, v => Te.Ends(last, R.Fix.r(p), R.Fix.main(p), q, v, next))) ->
  Whole(p, ln, ps, last, L.Link.last(last, R.Fix.w(p), m, e), hp, next):
  match h:
    case Tuple{+c, Tuple{Tuple{+a, Tuple{+b, +le}}, Tuple{hn, g}}}:
      %a : Whole(p, ln, ps, last, L.Link.last(last, R.Fix.w(p), _, e), hp, next)
      ends.at(p, c, ln, ps, last, q, e, hp, next, Equal.trans(Ru.Heap(), Ru.heap(c), Ru.heap(z), Ru.after(ps, hp), b, eh), Equal.trans(List<&2, Ro.Spot>, Ro.Talk.lent(Ru.Cur.t(c)), Ro.Talk.lent(Ru.Cur.t(z)), ln, le, el), hn, kn, g)

def link.end(+p: R.Fix, +ns: Nn.Notes(), +last: Ro.Last, +e: Maybe<&2, L.Body>, +l: L.Link) -> L.Link:
  L.Link.last(last, R.Fix.w(p), L.Link.notes(ns, R.Fix.w(p), l), e)

def ran(+p: R.Fix, +x: Ru.Cur, +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +q: Tl.Body(), +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +s: Ro.Sent, +kn: Known(p, last, q, e), +no: Su.Fa(L.Link.is_full(link.end(p, ns, last, e, L.Link.parts(Ru.said(ps, Ru.heap(x)), R.Fix.w(p), Ru.Cur.l(x))))),
  hn: Ro.Notes.are_right(ns, R.Fix.r(p), R.Fix.main(p), Nn.under(Ru.Cur.t(x), s), v => Te.Ends(last, R.Fix.r(p), R.Fix.main(p), q, v, next)), h: Ru.Run(p, x, ps, s, e)) -> Whole(p, Te.Sent.lent(s), ps, last, link.end(p, ns, last, e, L.Link.parts(Ru.said(ps, Ru.heap(x)), R.Fix.w(p), Ru.Cur.l(x))), Ru.heap(x), next):
  match h:
    case Tuple{+z, Tuple{Tuple{+a, Tuple{+b, +c}}, g}}:
      +w = {R.Fix.w(p) : L.Who}
      +m = {L.Link.notes(ns, w, Ru.Cur.l(z)) : L.Link}
      +n1 = {(%Equal.sym(L.Link, Ru.Cur.l(z), L.Link.parts(Ru.said(ps, Ru.heap(x)), w, Ru.Cur.l(x)), a) : Su.Fa(L.Link.is_full(link.end(p, ns, last, e, _))); no) : Su.Fa(L.Link.is_full(link.end(p, ns, last, e, Ru.Cur.l(z))))}
      %a : Whole(p, Te.Sent.lent(s), ps, last, link.end(p, ns, last, e, _), Ru.heap(x), next)
      noted(p, z, Te.Sent.lent(s), ps, last, q, e, Ru.heap(x), next, m, b, (%Equal.sym(Ro.Talk, Ru.Cur.t(z), Nn.under(Ru.Cur.t(x), s), c) : {Ro.Talk.lent(_) == Te.Sent.lent(s) : List<&2, Ro.Spot>}; Te.lent.under(Ru.Cur.t(x), s)), kn, Nt.all.went(p, z, ns, e, v => Te.Ends(last, R.Fix.r(p), R.Fix.main(p), q, v, next), Nt.notes(ns, p, z, e, v => Te.Ends(last, R.Fix.r(p), R.Fix.main(p), q, v, next), K.p2.fst(Nt.Still(p), K.P2({L.Side.user(L.Link.side(R.Fix.l0(p), R.Fix.w(p))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, Te.Pending(last, q, e, p)), kn),
        Gr.not_full(m, link.end(p, ns, last, e, Ru.Cur.l(z)), Gr.last(last, w, m, e), n1), g, (%Equal.sym(Ro.Talk, Ru.Cur.t(z), Nn.under(Ru.Cur.t(x), s), c) : Ro.Notes.are_right(ns, R.Fix.r(p), R.Fix.main(p), _, v => Te.Ends(last, R.Fix.r(p), R.Fix.main(p), q, v, next)); hn))))

# LAW: from the first state on
def whole(+p: R.Fix, +x: Ru.Cur, +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +q: Tl.Body(), +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +kn: Known(p, last, q, e), +nh: Su.Fa(Ne.Heap.is_full(T.Bytes(), Ru.after(ps, Ru.heap(x)))), +no: Su.Fa(L.Link.is_full(link.end(p, ns, last, e, L.Link.parts(Ru.said(ps, Ru.heap(x)), R.Fix.w(p), Ru.Cur.l(x))))),
  g: Ru.Good(p, Ru.at(p, x), e), h: Right(ps, ns, last, q, R.Fix.r(p), R.Fix.main(p), R.Fix.ns(p), Ru.Cur.t(x), next)) -> Whole(p, Tl.lends(ps, Ro.Talk.lent(Ru.Cur.t(x))), ps, last, link.end(p, ns, last, e, L.Link.parts(Ru.said(ps, Ru.heap(x)), R.Fix.w(p), Ru.Cur.l(x))), Ru.heap(x), next):
  match h:
    case Tuple{+s, Tuple{+rd, hn}}:
      %Te.reads.lent(ps, R.Fix.ns(p), Ro.Talk.sent(Ru.Cur.t(x)), s, Ro.Talk.lent(Ru.Cur.t(x)), Te.sent.lent(Ru.Cur.t(x)), rd) : Whole(p, _, ps, last, link.end(p, ns, last, e, L.Link.parts(Ru.said(ps, Ru.heap(x)), R.Fix.w(p), Ru.Cur.l(x))), Ru.heap(x), next)
      ran(p, x, ps, ns, last, q, e, next, s, kn, no, under.next(Ru.Cur.t(x), s, u => Ro.Notes.are_right(ns, R.Fix.r(p), R.Fix.main(p), u, v => Te.Ends(last, R.Fix.r(p), R.Fix.main(p), q, v, next)), hn), Ru.run(ps, p, x, s, e, nh, rd, g))

# The law
# -------

def self(+p: R.Fix) -> S.Since(p, p):
  Tuple{Tuple{{==}, Tuple{Wo.others.self(R.Fix.d(p), R.Fix.l0(p), R.Fix.w(p)), Tuple{S.older.few(R.Fix.l0(p), R.Fix.l0(p), R.Fix.w(p), R.older.calls(R.Fix.l0(p), R.Fix.l0(p), {==})), S.fewer.self(R.Fix.b(p))}}}, Tuple{{==}, {==}}}

# the state before the first word, with this heap
def first(+f: R.Fix, +names: L.Supply, +b: L.Dict(T.Bytes())) -> Ru.Cur:
  Ru.Cur{R.Fix.t(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)), R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), names, b}

def finish(+f: R.Fix, +names: L.Supply, +b: L.Dict(T.Bytes()), +ps: List<&2, Tl.Piece>, +last: Ro.Last, +m: L.Link, +hp: Ru.Heap(), -next: Nn.Talks(), +si: S.Since(f, Ru.at(f, first(f, names, b))), h: Whole(Ru.at(f, first(f, names, b)), Tl.lends(ps, Ro.Talk.lent(R.Fix.t(f))), ps, last, m, hp, next)) -> Tl.Told(f, ps, last, Tl.Now{m, Ru.after(ps, hp)}, next):
  match h:
    case Tuple{Ru.Cur{+t, +l, +d, +g, +h0, +a, +nm, +bs}, Tuple{Tuple{+e1, +e2}, Tuple{n3, Tuple{ln, Tuple{tk, Tuple{cl, Tuple{st, Tuple{aw, Tuple{wt, Tuple{bz, re}}}}}}}}}}:
      +z = {Ru.Cur{t, l, d, g, h0, a, nm, bs} : Ru.Cur}
      +p = {Ru.at(f, first(f, names, b)) : R.Fix}
      %e1 : Tl.Told(f, ps, last, Tl.Now{_, Ru.after(ps, hp)}, next)
      %e2 : Tl.Told(f, ps, last, Tl.Now{l, _}, next)
      Tuple{t, Tuple{d, Tuple{h0, Tuple{a, Tuple{g, Tuple{n3, Tuple{ln, Tuple{tk, Tuple{closed(last, f, first(f, names, b), z, si, cl), Tuple{st, Tuple{aw, Tuple{wt,
        Tuple{S.beside.then(R.Fix.w(f), R.Fix.d(f), R.Fix.l0(f), R.Fix.b(f), R.Fix.d(p), R.Fix.l0(p), b, d, l, bs, since.beside(f, p, si), bz), re}}}}}}}}}}}}}

def goes(+f: R.Fix, +names: L.Supply, +b: L.Dict(T.Bytes()), +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +q: Tl.Body(), +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +hs: Nt.Still(f), +hu: {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>},
  +pe: Te.Pending(last, q, e, Ru.at(f, first(f, names, b))), room: Tl.Room(Tl.Now{link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, Ne.Heap{names, b}), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Ne.Heap{names, b})}),
  h: Right(ps, ns, last, q, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next), g: Ru.Good(f, Ru.at(f, first(f, names, b)), e)) ->
  Tl.Told(f, ps, last, Tl.Now{link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, Ne.Heap{names, b}), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Ne.Heap{names, b})}, next):
  match room g:
    case Tuple{+no, +nh} Tuple{tk, Tuple{n, Tuple{+si, hp}}}:
      +x = {first(f, names, b) : Ru.Cur}
      +p = {Ru.at(f, x) : R.Fix}
      +kn = {Tuple{Nt.still(f, x, hs, si), Tuple{Equal.trans(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(R.Fix.l0(p), R.Fix.w(f))), L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))), None{}, word.same(f, p, si), hu), pe}} : Known(p, last, q, e)}
      finish(f, names, b, ps, last, link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, Ne.Heap{names, b}), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ne.Heap{names, b}, next, si,
        whole(p, x, ps, ns, last, q, e, next, kn, nh, no, Tuple{tk, Tuple{n, Tuple{self(p), hp}}}, h))

def ran.still(+f: R.Fix, +hm: Rc.Mains(f), h: Tl.Ran(f)) -> K.P2(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}):
  match h:
    case Tuple{hu, Tuple{_, Tuple{hw, Tuple{_, Tuple{hq, ho}}}}}:
      Tuple{Tuple{hm, Tuple{hw, Tuple{ho, hq}}}, hu}

def heaped(+f: R.Fix, h: Tl.Stands(f)) -> Tl.Heaped(f):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def first.good(-f: R.Fix, -x: Ru.Cur, -e: Maybe<&2, L.Body>, -hp: Ru.Heap(), h: Fi.First(f, x, e, hp)) -> Ru.Good(f, Ru.at(f, x), e):
  match h:
    case Tuple{_, g}:
      g

# as the pair names it
def named(+f: R.Fix, +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +e: Maybe<&2, L.Body>, +hp: Ru.Heap()) -> {Tl.now.parts(Tl.parts(ps, Ne.Parts{hp, Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, last, e) == Tl.Now{link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, hp), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, hp)} : Tl.Now}:
  Equal.cong(Ne.Parts<T.Bytes()>, Tl.Now, z => Tl.now.parts(z, R.Fix.l0(f), R.Fix.w(f), ns, last, e), Tl.parts(ps, Ne.Parts{hp, Nil{}}), Ne.Parts{Ru.after(ps, hp), Ru.said(ps, hp)}, Ru.parts.is(ps, hp))

# a message without a request
def plain(+f: R.Fix, +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +last: Ro.Last, +q: Tl.Body(), -next: Nn.Talks(), +hm: Rc.Mains(f), +hs: Tl.Stands(f), +hr: Tl.Ran(f), tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), pe: Te.Pending(last, q, None{}, Ru.at(f, first(f, R.Fix.names(f), R.Fix.b(f)))),
  room: Tl.Room(Tl.now.parts(Tl.parts(ps, Ne.Parts{Tl.heap(f), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, last, None{})), h: Right(ps, ns, last, q, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) ->
  Tl.Told(f, ps, last, Tl.now.parts(Tl.parts(ps, Ne.Parts{Tl.heap(f), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, last, None{}), next):
  +k = {ran.still(f, hm, hr) : K.P2(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>})}
  +n = {Tl.Now{link.end(f, ns, last, None{}, L.Link.parts(Ru.said(ps, Tl.heap(f)), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Tl.heap(f))} : Tl.Now}
  +m = {Tl.now.parts(Tl.parts(ps, Ne.Parts{Tl.heap(f), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, last, None{}) : Tl.Now}
  +en = {named(f, ps, ns, last, None{}, Tl.heap(f)) : {m == n : Tl.Now}}
  %Equal.sym(Tl.Now, m, n, en) : Tl.Told(f, ps, last, _, next)
  goes(f, R.Fix.names(f), R.Fix.b(f), ps, ns, last, q, None{}, next, K.p2.fst(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, k), K.p2.snd(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, k), pe,
    (%en : Tl.Room(_); room), h, first.good(f, Fi.bare(f), None{}, Tl.heap(f), Fi.plain(f, heaped(f, hs), Sd.start(f, hm, hs, hr, tk))))

def taken.ask(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.ask(L.Link.set(l, w, s)) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

# the first state has room for the request
def asks.at(+f: R.Fix, +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +a: Nat, +n: Nat, +bs: T.Bytes(), -next: Nn.Talks(), +k: K.P2(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}), +ha: {L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, +hn: {Ro.size(bs) == n : Nat},
  room: Tl.Room(Tl.Now{link.end(f, ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}}, L.Link.parts(Ru.said(ps, Ru.more(Tl.heap(f), bs)), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Ru.more(Tl.heap(f), bs))}),
  h: Right(ps, ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{bs}, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next), +he: Tl.Heaped(f), st: Sd.Started(f)) ->
  Tl.Told(f, ps, Ro.Last.ask{Ro.Spot{a, n}}, Tl.Now{link.end(f, ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}}, L.Link.parts(Ru.said(ps, Ru.more(Tl.heap(f), bs)), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, Ru.more(Tl.heap(f), bs))}, next):
  match room:
    case Tuple{+no, +nh}:
      +i = {L.Supply.next(R.Fix.names(f)) : U32}
      +e = {Some{L.Body{i, n}} : Maybe<&2, L.Body>}
      +nf = {Gb.not_full(T.Bytes(), Tl.heap(f), Ru.after(ps, Ru.more(Tl.heap(f), bs)), Gb.then(T.Bytes(), Tl.heap(f), Ru.more(Tl.heap(f), bs), Ru.after(ps, Ru.more(Tl.heap(f), bs)), Ru.more.on(Tl.heap(f), bs), Ru.after.on(ps, Ru.more(Tl.heap(f), bs))), nh) : Su.Fa(Ne.Heap.is_full(T.Bytes(), Tl.heap(f)))}
      goes(f, L.Supply.take(R.Fix.names(f)), Tr.Tree.add(~T.Bytes(), R.Fix.b(f), i, bs), ps, ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{bs}, e, next, K.p2.fst(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, k), K.p2.snd(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, k),
        Tuple{Equal.trans(Maybe<&2, L.Body>, L.Link.ask(L.Link.taken(R.Fix.l0(f), R.Fix.w(f))), L.Link.ask(R.Fix.l0(f)), None{}, taken.ask(R.Fix.l0(f), R.Fix.w(f), L.Side.with_runs(L.Link.side(R.Fix.l0(f), R.Fix.w(f)), False{})), ha), Fi.reads(f, bs, n, hn)}, Tuple{no, nh}, h,
        (%hn : Ru.Good(f, Ru.at(f, Fi.filled(f, bs)), Some{L.Body{i, _}}); first.good(f, Fi.filled(f, bs), Some{L.Body{i, Ro.size(bs)}}, Ru.more(Tl.heap(f), bs), Fi.with(f, bs, nf, he, st))))

# main asks
def asks(+f: R.Fix, +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +a: Nat, +n: Nat, +bs: T.Bytes(), -next: Nn.Talks(), +hm: Rc.Mains(f), +hs: Tl.Stands(f), +hr: Tl.Ran(f), +ha: {L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, +hn: {Ro.size(bs) == n : Nat}, tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)),
  room: Tl.Room(Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}})), h: Right(ps, ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{bs}, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) ->
  Tl.Told(f, ps, Ro.Last.ask{Ro.Spot{a, n}}, Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}}), next):
  +last = {Ro.Last.ask{Ro.Spot{a, n}} : Ro.Last}
  +i = {L.Supply.next(R.Fix.names(f)) : U32}
  +e = {Some{L.Body{i, n}} : Maybe<&2, L.Body>}
  +names = {L.Supply.take(R.Fix.names(f)) : L.Supply}
  +b = {Tr.Tree.add(~T.Bytes(), R.Fix.b(f), i, bs) : L.Dict(T.Bytes())}
  +hp = {Ne.Heap{names, b} : Ru.Heap()}
  +k = {ran.still(f, hm, hr) : K.P2(Nt.Still(f), {L.Side.user(L.Link.side(R.Fix.l0(f), R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>})}
  +en = {named(f, ps, ns, last, e, hp) : {Tl.now.parts(Tl.parts(ps, Ne.Parts{hp, Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, last, e) == Tl.Now{link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, hp), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, hp)} : Tl.Now}}
  %Equal.sym(Tl.Now, Tl.now.parts(Tl.parts(ps, Ne.Parts{hp, Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, last, e), Tl.Now{link.end(f, ns, last, e, L.Link.parts(Ru.said(ps, hp), R.Fix.w(f), L.Link.taken(R.Fix.l0(f), R.Fix.w(f)))), Ru.after(ps, hp)}, en) : Tl.Told(f, ps, last, _, next)
  asks.at(f, ps, ns, a, n, bs, next, k, ha, hn, (%en : Tl.Room(_); room), h, heaped(f, hs), Sd.start(f, hm, hs, hr, tk))

# a request without bytes is not right
def lost(+f: R.Fix, -ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +s: Ro.Spot, -next: Nn.Talks(), -G: Type, h: Right(ps, ns, Ro.Last.ask{s}, None{}, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) -> G:
  match h:
    case Tuple{+u, Tuple{_, hn}}:
      no.request(R.Fix.r(f), R.Fix.main(f), s, next, G, notes.end(ns, R.Fix.r(f), R.Fix.main(f), Nn.under(R.Fix.t(f), u), v => Te.Ends(Ro.Last.ask{s}, R.Fix.r(f), R.Fix.main(f), None{}, v, next),
        under.next(R.Fix.t(f), u, v => Ro.Notes.are_right(ns, R.Fix.r(f), R.Fix.main(f), v, x => Te.Ends(Ro.Last.ask{s}, R.Fix.r(f), R.Fix.main(f), None{}, x, next)), hn)))

def asks.if(v: Bool, +f: R.Fix, +ps: List<&2, Tl.Piece>, +ns: Nn.Notes(), +a: Nat, +n: Nat, +bs: T.Bytes(), -next: Nn.Talks(), +hv: {Nat.is_eq(Ro.size(bs), n) == v : Bool}, +hm: Rc.Mains(f), +hs: Tl.Stands(f), +hr: Tl.Ran(f), +ha: {L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)),
  room: Tl.Room(Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}})), h: Right(ps, ns, Ro.Last.ask{Ro.Spot{a, n}}, Bool.pick(Maybe<&2, T.Bytes()>, v, Some{bs}, None{}), R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) ->
  Tl.Told(f, ps, Ro.Last.ask{Ro.Spot{a, n}}, Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}}), next):
  match v:
    case True{}:
      asks(f, ps, ns, a, n, bs, next, hm, hs, hr, ha, K.eq.nat(Ro.size(bs), n, hv), tk, room, h)
    case False{}:
      lost(f, ps, ns, Ro.Spot{a, n}, next, Tl.Told(f, ps, Ro.Last.ask{Ro.Spot{a, n}}, Tl.now.parts(Tl.parts(ps, Ne.Parts{Ru.more(Tl.heap(f), bs), Nil{}}), R.Fix.l0(f), R.Fix.w(f), ns, Ro.Last.ask{Ro.Spot{a, n}}, Some{L.Body{L.Supply.next(R.Fix.names(f)), n}}), next), h)

# LAW: when a role that ran says a right message, the link after it is right for the talk after it, and the others see nothing of it
def told(+f: R.Fix, m: Tl.Message, -next: Nn.Talks(), +hm: Rc.Mains(f), +hs: Tl.Stands(f), +hr: Tl.Ran(f), hq: Tl.Quiet(m, R.Fix.l0(f)), tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), room: Tl.Room(Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) ->
  Tl.Told(f, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f)), next):
  match m hq:
    case Tl.Message{+ps, +ns, Ro.Last.ask{Ro.Spot{+a, +n}}, Some{+bs}} +ha:
      asks.if(Nat.is_eq(Ro.size(bs), n), f, ps, ns, a, n, bs, next, {==}, hm, hs, hr, ha, tk, room, h)
    case Tl.Message{+ps, +ns, Ro.Last.ask{Ro.Spot{+a, +n}}, None{}} _:
      lost(f, ps, ns, Ro.Spot{a, n}, next, Tl.Told(f, ps, Ro.Last.ask{Ro.Spot{a, n}}, Tl.now(Tl.Message{ps, ns, Ro.Last.ask{Ro.Spot{a, n}}, None{}}, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f)), next), h)
    case Tl.Message{+ps, +ns, Ro.Last.go{}, +q} _:
      plain(f, ps, ns, Ro.Last.go{}, q, next, hm, hs, hr, tk, Unit{}, room, h)
    case Tl.Message{+ps, +ns, Ro.Last.wait{+ts}, +q} _:
      plain(f, ps, ns, Ro.Last.wait{ts}, q, next, hm, hs, hr, tk, Unit{}, room, h)

def proven(-u: Unit) -> Tl.Law(u):
  +f => +m => next => +hm => +hs => +hr => hq => tk => room => h => told(f, m, next, hm, hs, hr, hq, tk, room, h)
