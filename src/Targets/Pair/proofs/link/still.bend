# A step that no talk sees
# ========================
#
# Written by mkstill.py. No call opens or ends for anybody. So each talk stays as it is, and who waits still waits for the same.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./opens.bend as Op
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./waits.bend as Wt
import ./line.bend as Ln

import ../../../../Shared/proofs/numop.bend as Q
import ./tables.bend as Tb
import ./over.bend as Ov
import ./ends.bend as En
import ./sees.bend as Se

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def cut.none(-A: Data, a: Maybe<&2, U32>, l: L.Link, -q: Tc.Opn -> Maybe<&2, A>) -> {Se.cut.at(A, a, l, Nil{}, q) == Se.by.tick(A, a, l, q) : Maybe<&2, A>}:
  match a:
    case Some{_}:
      {==}
    case None{}:
      {==}

# the offers and the calls of w
def open(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, +w: L.Who, +k: U32, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +t: Tc.Turn(l, m, Nil{}, Nil{})) -> {I.role.open(d, m, w, k) == I.role.open(d, l, w, k) : Maybe<&2, Ro.Open>}:
  +u = {Se.looks(False{}, l, m, Nil{}, Nil{}, t) : Se.Turns(l, m, Nil{}, Nil{})}
  Equal.trans(Maybe<&2, Ro.Open>, I.role.open(d, m, w, k), Se.cut.at(Ro.Open, Se.tick(l, w, k), l, Nil{}, o => Se.see.open(d, o)), I.role.open(d, l, w, k), Se.role.open.turn(l, m, d, g, x, y, hl, hm, Nil{}, Nil{}, u, w, k),
    Equal.trans(Maybe<&2, Ro.Open>, Se.cut.at(Ro.Open, Se.tick(l, w, k), l, Nil{}, o => Se.see.open(d, o)), Se.by.tick(Ro.Open, Se.tick(l, w, k), l, o => Se.see.open(d, o)), I.role.open(d, l, w, k), cut.none(Ro.Open, Se.tick(l, w, k), l, o => Se.see.open(d, o)),
      Equal.sym(Maybe<&2, Ro.Open>, I.role.open(d, l, w, k), Se.by.tick(Ro.Open, Se.tick(l, w, k), l, o => Se.see.open(d, o)), Se.role.open(l, d, g, x, hl, w, k))))

def role(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, +w: L.Who, +k: U32, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +t: Tc.Turn(l, m, Nil{}, Nil{})) -> {Ta.role4(d, m, w, k) == Ta.role4(d, l, w, k) : Ta.Four}:
  +e = {En.side.turn(l, m, Nil{}, Nil{}, w, t) : {Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}}
  Ta.four.eq(I.role.got(d, m, w, k), I.role.got(d, l, w, k), I.role.sent(d, m, w, k), I.role.sent(d, l, w, k), I.role.open(d, m, w, k), I.role.open(d, l, w, k), I.role.work(d, m, w, k), I.role.work(d, l, w, k),
    Ta.got.calm(d, l, m, w, k, e), Ta.sent.calm(d, l, m, w, k, e), open(l, m, d, g, x, y, w, k, hl, hm, t), Se.role.work.turn(l, m, d, Nil{}, Nil{}, Se.looks(False{}, l, m, Nil{}, Nil{}, t), w, k))

def work.out(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, +k: U32, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +t: Tc.Turn(l, m, Nil{}, Nil{})) -> {I.out.work(d, m, k) == I.out.work(d, l, k) : Maybe<&2, Pa.Offer>}:
  +u = {Se.looks(False{}, l, m, Nil{}, Nil{}, t) : Se.Turns(l, m, Nil{}, Nil{})}
  Equal.trans(Maybe<&2, Pa.Offer>, I.out.work(d, m, k), Se.cut.at(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, Nil{}, o => Se.see.offer(d, o)), I.out.work(d, l, k), Se.out.work.turn(l, m, d, g, x, y, hl, hm, Nil{}, Nil{}, u, k),
    Equal.trans(Maybe<&2, Pa.Offer>, Se.cut.at(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, Nil{}, o => Se.see.offer(d, o)), Se.by.tick(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, o => Se.see.offer(d, o)), I.out.work(d, l, k), cut.none(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, o => Se.see.offer(d, o)),
      Equal.sym(Maybe<&2, Pa.Offer>, I.out.work(d, l, k), Se.by.tick(Pa.Offer, Se.tick(l, L.Who.out{}, k), l, o => Se.see.offer(d, o)), Se.out.work(l, d, g, x, hl, k))))

def out(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, +k: U32, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +t: Tc.Turn(l, m, Nil{}, Nil{})) -> {Ta.out4(d, m, k) == Ta.out4(d, l, k) : Ta.Four}:
  +e = {En.side.turn(l, m, Nil{}, Nil{}, L.Who.out{}, t) : {Tc.calm.side(L.Link.side(m, L.Who.out{})) == Tc.calm.side(L.Link.side(l, L.Who.out{})) : Tc.CalmSide}}
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), I.out.open(d, l, k), I.out.work(d, m, k), I.out.work(d, l, k),
    Ta.sent.calm(d, l, m, L.Who.out{}, k, e), Ta.got.calm(d, l, m, L.Who.out{}, k, e), Se.out.open.turn(l, m, d, g, x, y, hl, hm, Nil{}, Nil{}, Se.looks(False{}, l, m, Nil{}, Nil{}, t), k), work.out(l, m, d, g, x, y, k, hl, hm, t))

type Pn is Data:
  Pn{l: L.Link, m: L.Link, d: I.Items(), g: I.Ranks(), x: I.X, y: I.X, v: L.Who, u: Ro.Talk}

def know(q: Pn) -> Data:
  match q:
    case Pn{l, m, d, g, x, y, _, _}:
      K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, y), Tc.Turn(l, m, Nil{}, Nil{})))

def goal(q: Pn, +k: U32) -> Data:
  match q:
    case Pn{l, m, d, _, _, _, v, _}:
      Ta.Same.at(d, l, m, v, k)

def side.is(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, v: L.Who, +k: U32, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +t: Tc.Turn(l, m, Nil{}, Nil{})) -> Ta.Same.at(d, l, m, v, k):
  match v:
    case L.Who.one{}:
      role(l, m, d, g, x, y, L.Who.one{}, k, hl, hm, t)
    case L.Who.two{}:
      role(l, m, d, g, x, y, L.Who.two{}, k, hl, hm, t)
    case L.Who.out{}:
      out(l, m, d, g, x, y, k, hl, hm, t)

def each(+q: Pn, +h: know(q), +k: U32) -> goal(q, k):
  match q h:
    case Pn{+l, +m, +d, +g, +x, +y, +v, _} Tuple{+hl, Tuple{+hm, +t}}:
      side.is(l, m, d, g, x, y, v, k, hl, hm, t)

def unless(b: Bool, -G: Data, h: G) -> W.Unless(b, G):
  match b:
    case True{}:
      Unit{}
    case False{}:
      h

def one(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, +v: L.Who, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +t: Tc.Turn(l, m, Nil{}, Nil{})) -> Ev.Every(k => Ta.Same.at(d, l, m, v, k)):
  Ev.in(~Pn, ~know, ~goal, ~each, Pn{l, m, d, g, x, y, v, Ro.Talk.new(False{}, Nil{})}, Tuple{hl, Tuple{hm, t}})

# LAW: the others
def others(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, +w: L.Who, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +t: Tc.Turn(l, m, Nil{}, Nil{})) -> Ta.Others(d, l, m, w):
  W.Three{unless(L.Who.is_same(w, L.Who.one{}), Ev.Every(k => Ta.Same.at(d, l, m, L.Who.one{}, k)), one(l, m, d, g, x, y, L.Who.one{}, hl, hm, t)), unless(L.Who.is_same(w, L.Who.two{}), Ev.Every(k => Ta.Same.at(d, l, m, L.Who.two{}, k)), one(l, m, d, g, x, y, L.Who.two{}, hl, hm, t)), unless(L.Who.is_same(w, L.Who.out{}), Ev.Every(k => Ta.Same.at(d, l, m, L.Who.out{}, k)), one(l, m, d, g, x, y, L.Who.out{}, hl, hm, t))}

def talk.know(q: Pn) -> Data:
  match q:
    case Pn{l, m, d, g, x, y, v, u}:
      K.P2(Ev.Every(k => {Ta.talk4(u, k) == Ta.role4(d, l, v, k) : Ta.Four}), know(Pn{l, m, d, g, x, y, v, u}))

def talk.goal(q: Pn, +k: U32) -> Data:
  match q:
    case Pn{l, m, d, _, _, _, v, u}:
      {Ta.talk4(u, k) == Ta.role4(d, m, v, k) : Ta.Four}

def talk.each(+q: Pn, +h: talk.know(q), +k: U32) -> talk.goal(q, k):
  match q h:
    case Pn{+l, +m, +d, +g, +x, +y, +v, +u} Tuple{+a, Tuple{+hl, Tuple{+hm, +t}}}:
      Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.role4(d, l, v, k), Ta.role4(d, m, v, k), Ev.out(j => {Ta.talk4(u, j) == Ta.role4(d, l, v, j) : Ta.Four}, a, k), Equal.sym(Ta.Four, Ta.role4(d, m, v, k), Ta.role4(d, l, v, k), role(l, m, d, g, x, y, v, k, hl, hm, t)))

# LAW: the talk of w
def talks(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, +w: L.Who, +u: Ro.Talk, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +t: Tc.Turn(l, m, Nil{}, Nil{}), h: Ta.Talks(l, d, w, u)) -> Ta.Talks(m, d, w, u):
  match h:
    case Tuple{+a, o}:
      Tuple{Ev.in(~Pn, ~talk.know, ~talk.goal, ~talk.each, Pn{l, m, d, g, x, y, w, u}, Tuple{a, Tuple{hl, Tuple{hm, t}}}), o}

# Who waits
# ---------

# a call that is open keeps its ticket
def seen.open(m: Maybe<&2, L.Call>) -> {Maybe.is_some(&2, Tc.Opn, I.by(L.Call, Tc.Opn, m, Tc.Call.opn)) == I.there(L.Call, m, x => L.Call.is_open(x)) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, True{}, _, _, _, _}}:
      {==}
    case Some{L.Call{_, _, _, _, _, False{}, _, _, _, _}}:
      {==}

def opn.same(-l: L.Link, -m: L.Link, +k: U32, t: Tc.Turn(l, m, Nil{}, Nil{})) -> {Tc.opn(m, k) == Tc.opn(l, k) : Maybe<&2, Tc.Opn>}:
  Se.turn.opn(l, m, Nil{}, Nil{}, Se.looks(False{}, l, m, Nil{}, Nil{}, t), k)

def open.same(+l: L.Link, +m: L.Link, +k: U32, t: Tc.Turn(l, m, Nil{}, Nil{})) -> {I.c.open(m, k) == I.c.open(l, k) : Bool}:
  %seen.open(I.call(m, k)) : {_ == I.c.open(l, k) : Bool}
  %seen.open(I.call(l, k)) : {Maybe.is_some(&2, Tc.Opn, Tc.opn(m, k)) == _ : Bool}
  Equal.cong(Maybe<&2, Tc.Opn>, Bool, z => Maybe.is_some(&2, Tc.Opn, z), Tc.opn(m, k), Tc.opn(l, k), opn.same(l, m, k, t))

# the calls cs are open
def Opens(cs: L.Us(), -l: L.Link) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{c, r}:
      K.P2({I.c.open(l, c) == True{} : Bool}, Opens(r, l))

def stay(cs: L.Us(), +l: L.Link, +m: L.Link, +t: Tc.Turn(l, m, Nil{}, Nil{}), h: Opens(cs, l)) -> Wt.Stay(cs, l, m):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{+c, +r} Tuple{+a, b}:
      Tuple{Tuple{a, Equal.trans(Bool, I.c.open(m, c), I.c.open(l, c), True{}, open.same(l, m, c, t), a)}, Tuple{opn.same(l, m, c, t), stay(r, l, m, t, b)}}

type Ls is Data:
  Ls{c: U32, r: L.Us(), all: L.Us()}

def ls.know(q: Ls) -> Data:
  match q:
    case Ls{+c, +r, +all}:
      Ev.Every(j => So(Tt.so(I.has(Con{c, r}, j), I.has(all, j))))

def ls.goal(q: Ls, +j: U32) -> Data:
  match q:
    case Ls{_, +r, +all}:
      So(Tt.so(I.has(r, j), I.has(all, j)))

def so.drop(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a || b, c))) -> So(Tt.so(b, c)):
  match a b:
    case True{} True{}:
      h
    case True{} False{}:
      {==}
    case False{} True{}:
      h
    case False{} False{}:
      {==}

def ls.each(+q: Ls, +h: ls.know(q), +j: U32) -> ls.goal(q, j):
  match q:
    case Ls{+c, +r, +all}:
      so.drop(U32.is_eq(c, j), I.has(r, j), I.has(all, j), Ev.out(i => So(Tt.so(I.has(Con{c, r}, i), I.has(all, i))), h, j))

def named.at(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +w: L.Who, +c: U32, +hr: So(Bool.not(I.s.runs(l, w))), +ho: So(Bool.not(I.x.over(x, w))), +old: Se.Fine(l, d, g, x), h: So(I.s.named(l, w, c))) -> So(I.c.open(l, c)):
  Wt.and.l(I.c.open(l, c), I.c.from(l, c, w) && Tt.so(I.c.silent(l, c) && I.c.near(l, c), I.s.wakes(l, w, c)), Wt.and.r(I.s.awaits(l, w, c), I.c.open(l, c) && (I.c.from(l, c, w) && Tt.so(I.c.silent(l, c) && I.c.near(l, c), I.s.wakes(l, w, c))),
    Tt.so.get(Bool.not(I.s.runs(l, w)) && (Bool.not(I.x.over(x, w)) && I.s.named(l, w, c)), I.s.awaits(l, w, c) && (I.c.open(l, c) && (I.c.from(l, c, w) && Tt.so(I.c.silent(l, c) && I.c.near(l, c), I.s.wakes(l, w, c)))),
      Wt.and.in(Bool.not(I.s.runs(l, w)), Bool.not(I.x.over(x, w)) && I.s.named(l, w, c), hr, Wt.and.in(Bool.not(I.x.over(x, w)), I.s.named(l, w, c), ho, h)), Ge.named(l, d, g, x, old, w, c, 0, 0))))

# all: the calls that w names
def named.open(cs: L.Us(), +all: L.Us(), +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +w: L.Who, +e: {I.Wait.names(L.Side.wait(L.Link.side(l, w))) == all : L.Us()}, +hs: Ev.Every(j => So(Tt.so(I.has(cs, j), I.has(all, j)))), +hr: So(Bool.not(I.s.runs(l, w))), +ho: So(Bool.not(I.x.over(x, w))), +old: Se.Fine(l, d, g, x)) -> Opens(cs, l):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+c, +r}:
      Tuple{named.at(l, d, g, x, w, c, hr, ho, old, (%Equal.sym(L.Us(), I.Wait.names(L.Side.wait(L.Link.side(l, w))), all, e) : So(I.has(_, c)); Tt.so.get(I.has(Con{c, r}, c), I.has(all, c), (%Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : So(_ || I.has(r, c)); {==}), Ev.out(j => So(Tt.so(I.has(Con{c, r}, j), I.has(all, j))), hs, c)))),
        named.open(r, all, l, d, g, x, w, e, Ev.in(~Ls, ~ls.know, ~ls.goal, ~ls.each, Ls{c, r, all}, hs), hr, ho, old)}

type All is Data:
  All{all: L.Us()}

def all.know(q: All) -> Data:
  Unit

def all.goal(q: All, +j: U32) -> Data:
  match q:
    case All{+all}:
      So(Tt.so(I.has(all, j), I.has(all, j)))

def so.refl(b: Bool) -> So(Tt.so(b, b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def all.each(+q: All, +h: all.know(q), +j: U32) -> all.goal(q, j):
  match q:
    case All{+all}:
      so.refl(I.has(all, j))

def Calm.wait(s: Tc.CalmSide) -> L.Wait:
  match s:
    case Tc.CalmSide{_, _, w, _, _, _, _, _}:
      w

def wait.is(s: L.Side) -> {Calm.wait(Tc.calm.side(s)) == L.Side.wait(s) : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wait.turn(+l: L.Link, +m: L.Link, -cut: L.Us(), -done: L.Us(), +w: L.Who, t: Tc.Turn(l, m, cut, done)) -> {L.Side.wait(L.Link.side(m, w)) == L.Side.wait(L.Link.side(l, w)) : L.Wait}:
  %wait.is(L.Link.side(m, w)) : {_ == L.Side.wait(L.Link.side(l, w)) : L.Wait}
  %wait.is(L.Link.side(l, w)) : {Calm.wait(Tc.calm.side(L.Link.side(m, w))) == _ : L.Wait}
  Equal.cong(Tc.CalmSide, L.Wait, z => Calm.wait(z), Tc.calm.side(L.Link.side(m, w)), Tc.calm.side(L.Link.side(l, w)), En.side.turn(l, m, cut, done, w, t))

# LAW: w waits for the same
def waits(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +w: L.Who, +u: Ro.Talk, +hr: So(Bool.not(I.s.runs(l, w))), +ho: So(Bool.not(I.x.over(x, w))), +old: Se.Fine(l, d, g, x), +t: Tc.Turn(l, m, Nil{}, Nil{}), h: Ln.Waits(l, w, u)) -> Ln.Waits(m, w, u):
  %Equal.sym(L.Wait, L.Side.wait(L.Link.side(m, w)), L.Side.wait(L.Link.side(l, w)), wait.turn(l, m, Nil{}, Nil{}, w, t)) : {I.is.waiting(False{}, _, W.wait(u), W.open(u), m) == True{} : Bool}
  +cs = {I.Wait.names(L.Side.wait(L.Link.side(l, w))) : L.Us()}
  Wt.waiting.stay(False{}, L.Side.wait(L.Link.side(l, w)), W.wait(u), W.open(u), l, m, stay(cs, l, m, t, named.open(cs, cs, l, d, g, x, w, {==}, Ev.in(~All, ~all.know, ~all.goal, ~all.each, All{cs}, Unit{}), hr, ho, old)), h)

# Nobody heard of the call c, and it is done
# ------------------------------------------

type Nl is Data:
  Nl{l: L.Link, m: L.Link, c: U32}

def nil.know(q: Nl) -> Data:
  match q:
    case Nl{l, m, +c}:
      K.P2(Ev.Every(k => Tc.Turn.at(l, m, Nil{}, [c], k)), {Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>})

def nil.goal(q: Nl, +k: U32) -> Data:
  match q:
    case Nl{l, m, _}:
      Tc.Turn.at(l, m, Nil{}, Nil{}, k)

def nil.if(b: Bool, -l: L.Link, -m: L.Link, +c: U32, +k: U32, +e: {U32.is_eq(c, k) == b : Bool}, hc: {Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}, h: {Tc.has(m, k) == Tb.pick(Tc.Has, b || False{}, None{}, Tc.has(l, k)) : Maybe<&2, Tc.Has>}) -> {Tc.has(m, k) == Tc.has(l, k) : Maybe<&2, Tc.Has>}:
  match b:
    case False{}:
      h
    case True{}:
      Equal.trans(Maybe<&2, Tc.Has>, Tc.has(m, k), None{}, Tc.has(l, k), h, (%Q.eq.of(c, k, e) : {None{} == Tc.has(l, _) : Maybe<&2, Tc.Has>}; Equal.sym(Maybe<&2, Tc.Has>, Tc.has(l, c), None{}, hc)))

def nil.at(-l: L.Link, -m: L.Link, +c: U32, +k: U32, h: Tc.Turn.at(l, m, Nil{}, [c], k), +hc: {Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}) -> Tc.Turn.at(l, m, Nil{}, Nil{}, k):
  match h:
    case Tuple{a, Tuple{b, Tuple{n, v}}}:
      Tuple{a, Tuple{nil.if(U32.is_eq(c, k), l, m, c, k, {==}, hc, b), Tuple{Tk.gone.few(I.has([c], k), Tc.new(m, k), Tc.new(l, k), n), v}}}

def nil.each(+q: Nl, +h: nil.know(q), +k: U32) -> nil.goal(q, k):
  match q h:
    case Nl{+l, +m, +c} Tuple{+a, +b}:
      nil.at(l, m, c, k, Ev.out(j => Tc.Turn.at(l, m, Nil{}, [c], j), a, k), b)

def nil(+l: L.Link, +m: L.Link, +c: U32, t: Tc.Turn(l, m, Nil{}, [c]), +h: {Tc.has(l, c) == None{} : Maybe<&2, Tc.Has>}) -> Tc.Turn(l, m, Nil{}, Nil{}):
  match t:
    case Tuple{e, +a}:
      Tuple{e, Ev.in(~Nl, ~nil.know, ~nil.goal, ~nil.each, Nl{l, m, c}, Tuple{a, h})}
