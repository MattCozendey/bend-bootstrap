# The last word of a message
# ==========================
#
# go: the role can go on. ask: main asks the user. wait: the role waits for calls, by their names or for any of them.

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
import ./atoms.bend as At
import ./opens.bend as Op
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./alike.bend as Al
import ./supply.bend as Su
import ./stops.bend as St
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cancel.bend as Rc
import ./line.bend as Ln
import ./due_no.bend as Dno
import ./rested.bend as Rstd
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_word.bend as Wo
import ./told_heap.bend as Hp
import ./told_side.bend as Sd
import ./told_waits.bend as Tw
import ./told_ask.bend as As

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The talk after it
# -----------------

def waited(u: Ro.Talk, x: Ro.Wait, as: List<&2, I.Bs()>) -> Ro.Talk:
  match u:
    case Ro.Talk{got, sent, lent, _, open, work, rest, _}:
      Ro.Talk{got, sent, lent, x, open, work, rest, as}

type Wq is Data:
  Wq{u: Ro.Talk, x: Ro.Wait, as: List<&2, I.Bs()>}

def wq.know(q: Wq) -> Data:
  Unit

def wq.goal(q: Wq, +k: U32) -> Data:
  match q:
    case Wq{+u, +x, +as}:
      {Ta.talk4(waited(u, x, as), k) == Ta.talk4(u, k) : Ta.Four}

def wq.each(+q: Wq, +h: Unit, +k: U32) -> wq.goal(q, k):
  match q:
    case Wq{Ro.Talk{_, _, _, _, _, _, _, _}, _, _}:
      {==}

def waited.once(u: Ro.Talk, -x: Ro.Wait, -as: List<&2, I.Bs()>, h: W.Once(u)) -> W.Once(waited(u, x, as)):
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def waited.wait(u: Ro.Talk, -x: Ro.Wait, -as: List<&2, I.Bs()>) -> {W.wait(waited(u, x, as)) == x : Ro.Wait}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def waited.open(u: Ro.Talk, -x: Ro.Wait, -as: List<&2, I.Bs()>) -> {W.open(waited(u, x, as)) == W.open(u) : Ro.Table(Ro.Open)}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def waited.asked(u: Ro.Talk, -x: Ro.Wait, -as: List<&2, I.Bs()>) -> {W.asked(waited(u, x, as)) == as : List<&2, I.Bs()>}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def waited.rest(u: Ro.Talk, -x: Ro.Wait, -as: List<&2, I.Bs()>) -> {W.rest(waited(u, x, as)) == W.rest(u) : List<&2, I.Bs()>}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def waited.lent(u: Ro.Talk, -x: Ro.Wait, -as: List<&2, I.Bs()>) -> {Ro.Talk.lent(waited(u, x, as)) == Ro.Talk.lent(u) : List<&2, Ro.Spot>}:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# The side after it
# -----------------

def rests(s: L.Side, -x: L.Wait, -m: L.Marks(), -f: L.Us()) -> Sd.Same(s, L.Side.rests(s, x, m, f)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rests.idle(s: L.Side, -x: L.Wait, -m: L.Marks(), -f: L.Us(), h: So(L.Side.is_idle(s))) -> So(L.Side.is_idle(L.Side.rests(s, x, m, f))):
  match s h:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}} _:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}} e:
      e
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}} e:
      e
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}} e:
      e

def rests.wait(s: L.Side, -x: L.Wait, -m: L.Marks(), -f: L.Us()) -> {L.Side.wait(L.Side.rests(s, x, m, f)) == x : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# What it waits for
# -----------------

type Say is Data:
  Say{wt: L.Wait, aw: L.Marks(), fi: L.Us()}

# the link lets w wait so
def Fits(+l: L.Link, +w: L.Who, +s: Say) -> Data:
  match s:
    case Say{+wt, +aw, +fi}:
      K.P2(Ev.Every(j => So(Tt.so(I.has(I.Wait.names(wt), j), L.Dict.has(~Unit, aw, j) && (I.c.open(l, j) && (I.c.from(l, j, w) && Tt.so(I.c.silent(l, j) && I.c.near(l, j), I.has(I.Wait.wakes(wt), j))))))),
        K.P2(Ev.Every(j => So(Tt.so(L.Dict.has(~Unit, aw, j), I.has(I.Wait.names(wt), j)))), K.P2(Ev.Every(j => So(Tt.so(I.has(fi, j), L.Dict.has(~Unit, aw, j)))),
          K.P2(Ev.Every(j => So(Tt.so(L.Dict.has(~Unit, aw, j) && Bool.not(I.c.silent(l, j)), I.has(fi, j)))), So(Tt.so(I.is_user(wt), L.Link.main(l) && L.Who.is_same(w, L.Who.one{})))))))

def side(+l: L.Link, +w: L.Who, s: Say) -> L.Side:
  match s:
    case Say{wt, aw, fi}:
      L.Side.rests(L.Link.side(l, w), wt, aw, fi)

def base(+y: R.Fix, +h: I.Ranks()) -> St.Mid:
  St.Mid{R.Fix.d(y), R.Fix.g(y), Re.Held{h, Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}

# m: the link. v: the talk. All but the heap and the request
def Rested(+y: R.Fix, +m: L.Link, +v: Ro.Talk) -> Type:
  Tk.Tokens(R.Fix.r(y), m, R.Fix.d(y)) & K.P2(St.Fine(m, base(y, R.Fix.h(y)), Nil{}, 0n, 0n), K.P2(Bl.Blocks(m, R.mean(y)), K.P2(Ta.Talks(m, R.Fix.d(y), R.Fix.w(y), v), K.P2(R.Awake(m, R.Fix.w(y)),
    K.P2(Tl.Beside.of(R.Fix.w(y), R.Fix.d(y), R.Fix.l0(y), R.Fix.b(y), R.Fix.d(y), m, R.Fix.b(y)), S.Keep(R.Fix.l0(y), m, R.Fix.w(y)))))))

def rested.of(+y: R.Fix, +m: L.Link, +v: Ro.Talk, f: St.Fine(m, base(y, R.Fix.h(y)), Nil{}, 0n, 0n), aw: R.Awake(m, R.Fix.w(y)), h: Sd.Moved(y, m, v)) -> Rested(y, m, v):
  match h:
    case Tuple{tk, Tuple{hb, Tuple{ht, Tuple{bs, kp}}}}:
      Tuple{tk, Tuple{f, Tuple{hb, Tuple{ht, Tuple{aw, Tuple{bs, kp}}}}}}

def no.word(m: Maybe<&2, Ro.Say<L.Body>>, h: {m == None{} : Maybe<&2, Ro.Say<L.Body>>}) -> So(Bool.not(Maybe.is_some(&2, Ro.Say<L.Body>, m))):
  %Equal.sym(Maybe<&2, Ro.Say<L.Body>>, m, None{}, h) : So(Bool.not(Maybe.is_some(&2, Ro.Say<L.Body>, _)))
  {==}

# LAW: w waits so from now on
def settle(+y: R.Fix, +s: Say, +x: Ro.Wait, +as: List<&2, I.Bs()>, hs: Fits(R.Fix.l0(y), R.Fix.w(y), s), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(y), L.Who.out{}))), +hd: {L.Side.user(L.Link.side(R.Fix.l0(y), R.Fix.w(y))) == None{} : Maybe<&2, Ro.Say<L.Body>>}, +n: S.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y))) ->
  Rested(y, Sd.put(y, side(R.Fix.l0(y), R.Fix.w(y), s)), waited(R.Fix.t(y), x, as)):
  match s hs:
    case Say{+wt, +aw, +fi} Tuple{+hn, Tuple{+ha, Tuple{+hf, Tuple{+hh, +hu}}}}:
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +d = {R.Fix.d(y) : I.Items()}
      +g = {R.Fix.g(y) : I.Ranks()}
      +s1 = {L.Side.rests(L.Link.side(l, w), wt, aw, fi) : L.Side}
      +e = {rests(L.Link.side(l, w), wt, aw, fi) : Sd.Same(L.Link.side(l, w), s1)}
      +m = {L.Link.set(l, w, s1) : L.Link}
      +u = {R.Fix.t(y) : Ro.Talk}
      +hl = {Re.Held{R.Fix.h(y), Nil{}} : Re.Held}
      rested.of(y, m, waited(u, x, as), Tuple{Rstd.rested(l, d, g, w, wt, aw, fi, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Dno.due_no(l, d, g, w, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{w}, Wo.now.spots(y, n)), hn, ha, hf, hh, hu, hw, no.word(L.Side.user(L.Link.side(l, w)), hd)),
          Sd.rest(l, w, s1, hl, e, K.p2.snd(St.Spots(l, S.mid(y), Nil{}), Rs.Rest(l, hl, 0n, 0n), Wo.now.fine(y, n)))},
        (%Equal.sym(L.Side, L.Link.side(m, w), s1, Rw.side.set(l, w, s1)) : So(L.Side.is_idle(_)); rests.idle(L.Link.side(l, w), wt, aw, fi, Wo.now.awake(y, n))),
        Sd.moved(y, s1, waited(u, x, as), e, Wo.now.blocks(y, n), Wo.now.talks(y, n), tk, Ev.in(~Wq, ~wq.know, ~wq.goal, ~wq.each, Wq{u, x, as}, Unit{}), waited.once(u, x, as)))

# with the wait of the link looked up
def Waiting(+m: L.Link, +wt: L.Wait, +x: Ro.Wait, +os: Ro.Table(Ro.Open)) -> Data:
  So(I.is.waiting(False{}, wt, x, os, m))

def Say.wt(s: Say) -> L.Wait:
  match s:
    case Say{wt, _, _}:
      wt

def waiting(+l: L.Link, +w: L.Who, s: Say, +n: L.Link, +u: Ro.Talk, +x: Ro.Wait, +as: List<&2, I.Bs()>, +es: {L.Link.side(n, w) == side(l, w, s) : L.Side}, h: Waiting(n, Say.wt(s), x, W.open(u))) -> Ln.Waits(n, w, waited(u, x, as)):
  match s:
    case Say{+wt, +aw, +fi}:
      %Equal.sym(L.Side, L.Link.side(n, w), L.Side.rests(L.Link.side(l, w), wt, aw, fi), es) : So(I.is.waiting(False{}, L.Side.wait(_), W.wait(waited(u, x, as)), W.open(waited(u, x, as)), n))
      %Equal.sym(L.Wait, L.Side.wait(L.Side.rests(L.Link.side(l, w), wt, aw, fi)), wt, rests.wait(L.Link.side(l, w), wt, aw, fi)) : So(I.is.waiting(False{}, _, W.wait(waited(u, x, as)), W.open(waited(u, x, as)), n))
      %Equal.sym(Ro.Wait, W.wait(waited(u, x, as)), x, waited.wait(u, x, as)) : So(I.is.waiting(False{}, wt, _, W.open(waited(u, x, as)), n))
      %Equal.sym(Ro.Table(Ro.Open), W.open(waited(u, x, as)), W.open(u), waited.open(u, x, as)) : So(I.is.waiting(False{}, wt, x, _, n))
      h

# The state after the message
# ---------------------------

def Ended(+y: R.Fix, +z: R.Fix) -> Type:
  Tk.Tokens(R.Fix.r(z), R.Fix.l0(z), R.Fix.d(z)) & K.P2(Tl.Stands(z), K.P2(R.Awake(R.Fix.l0(z), R.Fix.w(z)), K.P2(Ln.Waits(R.Fix.l0(z), R.Fix.w(z), R.Fix.t(z)), K.P2(Tl.Beside.of(R.Fix.w(y), R.Fix.d(y), R.Fix.l0(y), R.Fix.b(y), R.Fix.d(z), R.Fix.l0(z), R.Fix.b(z)), Tl.Wordless(R.Fix.l0(z), R.Fix.w(z))))))

def wordless(+l: L.Link, +m: L.Link, +w: L.Who, hd: Tl.Wordless(l, w), kp: S.Keep(l, m, w)) -> Tl.Wordless(m, w):
  Equal.trans(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(m, w)), L.Side.user(L.Link.side(l, w)), None{}, Equal.cong(S.Own, Maybe<&2, Ro.Say<L.Body>>, q => S.Own.word(q), S.own(m, w), S.own(l, w), S.keep.own(l, m, w, kp)), hd)

def heaped(+y: R.Fix, h: Hp.Heaps(y, None{})) -> K.P2(Su.Free(~T.Bytes(), R.Fix.names(y), R.Fix.b(y)), Ev.Every(n => {Tr.Tree.get(~Nat, R.Fix.h(y), n) == Maybe.map(&2, T.Bytes(), Nat, bs => Ro.size(bs), Tr.Tree.get(~T.Bytes(), R.Fix.b(y), n)) : Maybe<&2, Nat>})):
  match h:
    case Tuple{a, Tuple{b, _}}:
      Tuple{a, b}

# nothing is asked
def still(+y: R.Fix, +m: L.Link, +v: Ro.Talk, hd: Tl.Wordless(R.Fix.l0(y), R.Fix.w(y)), he: Hp.Heaps(y, None{}), hw: Ln.Waits(m, R.Fix.w(y), v), h: Rested(y, m, v)) -> Ended(y, Wo.with(y, m, v)) & S.Keep(R.Fix.l0(y), m, R.Fix.w(y)):
  match h:
    case Tuple{tk, Tuple{f, Tuple{hb, Tuple{ht, Tuple{aw, Tuple{bs, +kp}}}}}}:
      Tuple{Tuple{tk, Tuple{Tuple{f, Tuple{hb, Tuple{heaped(y, he), ht}}}, Tuple{aw, Tuple{hw, Tuple{bs, wordless(R.Fix.l0(y), m, R.Fix.w(y), hd, kp)}}}}}, kp}

# main asks: n0 is the body of the request, and sz its size
def asked(+y: R.Fix, +m: L.Link, +v: Ro.Talk, +n0: U32, +sz: Nat) -> R.Fix:
  R.Fix{R.Fix.r(y), R.Fix.main(y), v, As.with(m, n0, sz), R.Fix.w(y), R.Fix.d(y), R.Fix.g(y), Tr.Tree.add(~Nat, R.Fix.h(y), n0, sz), R.Fix.a(y), R.Fix.ns(y), R.Fix.names(y), R.Fix.b(y)}

def asks(+y: R.Fix, +m: L.Link, +v: Ro.Talk, +n0: U32, +sz: Nat, +ha: {L.Link.ask(R.Fix.l0(y)) == None{} : Maybe<&2, L.Body>}, hd: Tl.Wordless(R.Fix.l0(y), R.Fix.w(y)), he: Hp.Heaps(y, Some{L.Body{n0, sz}}), hw: Ln.Waits(As.with(m, n0, sz), R.Fix.w(y), v), h: Rested(y, m, v)) -> Ended(y, asked(y, m, v, n0, sz)):
  match he h:
    case Tuple{+a, Tuple{+b, +c}} Tuple{tk, Tuple{Tuple{+old, r}, Tuple{+hb, Tuple{ht, Tuple{aw, Tuple{Tuple{b1, Tuple{b2, Tuple{+b3, +b4}}}, +kp}}}}}}:
      +l = {R.Fix.l0(y) : L.Link}
      +w = {R.Fix.w(y) : L.Who}
      +d = {R.Fix.d(y) : I.Items()}
      +g = {R.Fix.g(y) : I.Ranks()}
      +h0 = {R.Fix.h(y) : I.Ranks()}
      +z = {As.with(m, n0, sz) : L.Link}
      +ec = {As.calls.is(m, n0, sz) : {L.Link.calls(z) == L.Link.calls(m) : L.Dict(L.Call)}}
      +e0 = {Equal.trans(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), None{}, Equal.cong(S.Own, Maybe<&2, L.Body>, q => S.Own.ask(q), S.own(m, w), S.own(l, w), S.keep.own(l, m, w, kp)), ha) : {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}}
      Tuple{Ln.tokens.calls(R.Fix.r(y), m, z, d, ec, tk),
        Tuple{Tuple{Tuple{Al.alike(m, d, g, z, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, old, As.alike(m, n0, sz)), As.rest(m, h0, n0, sz, e0, c, r)},
            Tuple{Bl.fewer(m, z, R.mean(y), R.fewer.bones(m, z, Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), q => Tc.bones(q), L.Link.shapes(z), L.Link.shapes(m), As.shapes.is(m, n0, sz))), hb), Tuple{Tuple{a, As.heap(h0, R.Fix.b(y), n0, sz, b)},
              As.talks(m, n0, sz, d, w, v, ht)}}},
          Tuple{(%Equal.sym(L.Side, L.Link.side(z, w), L.Link.side(m, w), As.side.is(m, n0, sz, w)) : So(L.Side.is_idle(_)); aw), Tuple{hw,
            Tuple{S.beside.then(w, d, l, R.Fix.b(y), d, m, R.Fix.b(y), d, z, R.Fix.b(y), Tuple{b1, Tuple{b2, Tuple{b3, b4}}}, As.beside(m, n0, sz, d, w, R.Fix.b(y))),
              (%Equal.sym(L.Side, L.Link.side(z, w), L.Link.side(m, w), As.side.is(m, n0, sz, w)) : {L.Side.user(_) == None{} : Maybe<&2, Ro.Say<L.Body>>}; wordless(l, m, w, hd, kp))}}}}}
