# The message of a role, whatever it waited for before
# ====================================================
#
# While a role runs, its old wait is still there. Law of told_law.bend asks that only main waited for the user. That is not needed: the last word writes the wait again, and nothing before it reads the wait.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cancel.bend as Rc
import ./notes.bend as Nn
import ./to_quit.bend as Qt
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_word.bend as Wo
import ./told_side.bend as Sd
import ./told_last.bend as La
import ./told_seat.bend as Se
import ./told_wait.bend as Wt
import ./told.bend as To

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Ran of told_law.bend, without the wait of the link
def Ran(+f: R.Fix) -> Data:
  K.P2(Tl.Wordless(R.Fix.l0(f), R.Fix.w(f)), K.P2(So(Bool.not(I.s.dead(R.Fix.l0(f), R.Fix.w(f)))), K.P2(So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), K.P2({W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, So(Bool.not(I.s.dead(R.Fix.l0(f), L.Who.out{})))))))

def no.of(b: Bool, h: So(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, h)

# w does not run, and waits for nothing
# -------------------------------------

def quit(s: L.Side) -> L.Side:
  L.Side.with_wait(L.Side.with_runs(s, False{}), L.Wait.none{})

def quit.same(s: L.Side) -> Sd.Same(s, quit(s)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def quit.wait(s: L.Side) -> {L.Side.wait(quit(s)) == L.Wait.none{} : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def quit.dead(s: L.Side) -> {L.Side.is_dead(quit(s)) == L.Side.is_dead(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def link(+l: L.Link, +w: L.Who) -> L.Link:
  L.Link.set(l, w, quit(L.Link.side(l, w)))

def taken.side(s: L.Side) -> {L.Side.with_runs(quit(s), False{}) == Wt.bare(L.Side.with_runs(s, False{})) : L.Side}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def taken.is(l: L.Link, w: L.Who) -> {L.Link.taken(link(l, w), w) == Wt.hide(L.Link.taken(l, w), w) : L.Link}:
  match l w:
    case L.Link{main, cap, slots, names, shapes, calls, +one, two, out, places, ask, asked, loose, gone} L.Who.one{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, z, two, out, places, ask, asked, loose, gone}, L.Side.with_runs(quit(one), False{}), Wt.bare(L.Side.with_runs(one, False{})), taken.side(one))
    case L.Link{main, cap, slots, names, shapes, calls, one, +two, out, places, ask, asked, loose, gone} L.Who.two{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, one, z, out, places, ask, asked, loose, gone}, L.Side.with_runs(quit(two), False{}), Wt.bare(L.Side.with_runs(two, False{})), taken.side(two))
    case L.Link{main, cap, slots, names, shapes, calls, one, two, +out, places, ask, asked, loose, gone} L.Who.out{}:
      Equal.cong(L.Side, L.Link, z => L.Link{main, cap, slots, names, shapes, calls, one, two, z, places, ask, asked, loose, gone}, L.Side.with_runs(quit(out), False{}), Wt.bare(L.Side.with_runs(out, False{})), taken.side(out))

def told.is(+l: L.Link, +w: L.Who, +ps: List<&2, L.Part>, +ns: Nn.Notes(), +x: Ro.Last, +q: Maybe<&2, L.Body>) -> {L.Link.told(L.Link.taken(link(l, w), w), w, ps, ns, x, q) == L.Link.told(L.Link.taken(l, w), w, ps, ns, x, q) : L.Link}:
  %Equal.sym(L.Link, L.Link.taken(link(l, w), w), Wt.hide(L.Link.taken(l, w), w), taken.is(l, w)) : {L.Link.told(_, w, ps, ns, x, q) == L.Link.told(L.Link.taken(l, w), w, ps, ns, x, q) : L.Link}
  Wt.told(L.Link.taken(l, w), w, ps, ns, x, q)

def by.parts(p: Ne.Parts<T.Bytes()>, +l: L.Link, +w: L.Who, +ns: Nn.Notes(), +x: Ro.Last, +q: Maybe<&2, L.Body>) -> {Tl.now.parts(p, link(l, w), w, ns, x, q) == Tl.now.parts(p, l, w, ns, x, q) : Tl.Now}:
  match p:
    case Ne.Parts{+hp, +ps}:
      Equal.cong(L.Link, Tl.Now, z => Tl.Now{z, hp}, L.Link.told(L.Link.taken(link(l, w), w), w, ps, ns, x, q), L.Link.told(L.Link.taken(l, w), w, ps, ns, x, q), told.is(l, w, ps, ns, x, q))

def by.asked(k: Ne.Asked<T.Bytes()>, +ps: List<&2, Tl.Piece>, +l: L.Link, +w: L.Who, +ns: Nn.Notes(), +x: Ro.Last) -> {Tl.now.asked(k, ps, link(l, w), w, ns, x) == Tl.now.asked(k, ps, l, w, ns, x) : Tl.Now}:
  match k:
    case Ne.Asked{+hp, +q}:
      by.parts(Tl.parts(ps, Ne.Parts{hp, Nil{}}), l, w, ns, x, q)

# LAW: the message gives the same link and the same heap
def now.is(m: Tl.Message, +l: L.Link, +w: L.Who, +hp: Tl.Heap()) -> {Tl.now(m, link(l, w), w, hp) == Tl.now(m, l, w, hp) : Tl.Now}:
  match m:
    case Tl.Message{+ps, +ns, +x, +q}:
      by.asked(Tl.request(x, q, hp), ps, l, w, ns, x)

# The state
# ---------

type Lw is Data:
  Lw{l: L.Link, w: L.Who}

def lw.know(q: Lw) -> Data:
  match q:
    case Lw{l, w}:
      {I.Wait.names(L.Side.wait(L.Link.side(l, w))) == Nil{} : L.Us()}

def lw.goal(q: Lw, +j: U32) -> Data:
  match q:
    case Lw{+l, +w}:
      So(Bool.not(I.s.named(l, w, j)))

def lw.each(+q: Lw, +h: lw.know(q), +j: U32) -> lw.goal(q, j):
  match q h:
    case Lw{+l, +w} +e:
      %Equal.sym(L.Us(), I.Wait.names(L.Side.wait(L.Link.side(l, w))), Nil{}, e) : So(Bool.not(I.has(_, j)))
      {==}

def names.no(x: L.Wait, h: {I.is_user(x) == True{} : Bool}) -> {I.Wait.names(x) == Nil{} : L.Us()}:
  match x:
    case L.Wait.none{}:
      {==}
    case L.Wait.user{}:
      {==}
    case L.Wait.named{+a, +b}:
      K.ff({a == Nil{} : L.Us()}, h)
    case L.Wait.any{}:
      {==}

def fix(+f: R.Fix) -> R.Fix:
  Wo.with(f, link(R.Fix.l0(f), R.Fix.w(f)), R.Fix.t(f))

def fine(+f: R.Fix, +hu: Tl.Wordless(R.Fix.l0(f), R.Fix.w(f)), +e: {I.s.waits_user(R.Fix.l0(f), R.Fix.w(f)) == True{} : Bool}, h: St.Fine(R.Fix.l0(f), Rw.base(f), Nil{}, 0n, 0n)) -> St.Fine(link(R.Fix.l0(f), R.Fix.w(f)), Rw.base(f), Nil{}, 0n, 0n):
  match h:
    case Tuple{+old, r}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {R.Fix.w(f) : L.Who}
      Tuple{Qt.to_quit(l, R.Fix.d(f), R.Fix.g(f), w, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, I.Due{None{}, None{}}, old, Ev.in(~Lw, ~lw.know, ~lw.goal, ~lw.each, Lw{l, w}, names.no(L.Side.wait(L.Link.side(l, w)), e)), La.no.word(L.Side.user(L.Link.side(l, w)), hu)),
        Sd.rest(l, w, quit(L.Link.side(l, w)), Re.Held{R.Fix.h(f), Nil{}}, quit.same(L.Link.side(l, w)), r)}

def quiet(m: Tl.Message, -l: L.Link, -k: L.Link, e: {L.Link.ask(k) == L.Link.ask(l) : Maybe<&2, L.Body>}, h: Tl.Quiet(m, l)) -> Tl.Quiet(m, k):
  match m h:
    case Tl.Message{_, _, Ro.Last.ask{_}, _} h1:
      Equal.trans(Maybe<&2, L.Body>, L.Link.ask(k), L.Link.ask(l), None{}, e, h1)
    case Tl.Message{_, _, Ro.Last.go{}, _} _:
      Unit{}
    case Tl.Message{_, _, Ro.Last.wait{_}, _} _:
      Unit{}

def ran(+f: R.Fix, +as: Se.Aside(R.Fix.l0(f), link(R.Fix.l0(f), R.Fix.w(f)), R.Fix.w(f)), +kp: S.Keep(R.Fix.l0(f), link(R.Fix.l0(f), R.Fix.w(f)), R.Fix.w(f)), h: Ran(f)) -> Tl.Ran(fix(f)):
  match h:
    case Tuple{hu, Tuple{hd, Tuple{+hw, Tuple{hq, ho}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {R.Fix.w(f) : L.Who}
      +s = {quit(L.Link.side(l, w)) : L.Side}
      +m = {link(l, w) : L.Link}
      +es = {Rw.side.set(l, w, s) : {L.Link.side(m, w) == s : L.Side}}
      Tuple{La.wordless(l, m, w, hu, kp), Tuple{(%Equal.sym(L.Side, L.Link.side(m, w), s, es) : So(Bool.not(L.Side.is_dead(_))); %Equal.sym(Bool, L.Side.is_dead(s), I.s.dead(l, w), quit.dead(L.Link.side(l, w))) : So(Bool.not(_)); hd), Tuple{hw,
        Tuple{(%Equal.sym(L.Side, L.Link.side(m, w), s, es) : So(Tt.so(I.is_user(L.Side.wait(_)), R.Fix.main(f))); %Equal.sym(L.Wait, L.Side.wait(s), L.Wait.none{}, quit.wait(L.Link.side(l, w))) : So(Tt.so(I.is_user(_), R.Fix.main(f))); {==}), Tuple{hq,
          (%Equal.sym(Bool, I.s.dead(m, L.Who.out{}), I.s.dead(l, L.Who.out{}), Se.dead.eq(l, m, L.Who.out{}, Se.views(l, m, w, L.Who.out{}, no.of(L.Who.is_same(w, L.Who.out{}), hw), as))) : So(Bool.not(_)); ho)}}}}}

# From the state without the wait back
# ------------------------------------

def closed(x: Ro.Last, +f: R.Fix, +y: R.Fix, +e: {L.Link.ask(R.Fix.l0(fix(f))) == L.Link.ask(R.Fix.l0(f)) : Maybe<&2, L.Body>}, h: Tl.Closed(x, fix(f), y)) -> Tl.Closed(x, f, y):
  match x h:
    case Ro.Last.ask{_} h1:
      h1
    case Ro.Last.go{} Tuple{a, b}:
      Tuple{Equal.trans(Maybe<&2, L.Body>, L.Link.ask(R.Fix.l0(y)), L.Link.ask(R.Fix.l0(fix(f))), L.Link.ask(R.Fix.l0(f)), a, e), b}
    case Ro.Last.wait{_} Tuple{a, b}:
      Tuple{Equal.trans(Maybe<&2, L.Body>, L.Link.ask(R.Fix.l0(y)), L.Link.ask(R.Fix.l0(fix(f))), L.Link.ask(R.Fix.l0(f)), a, e), b}

def of.told(+f: R.Fix, +ps: List<&2, Tl.Piece>, +last: Ro.Last, x: Tl.Now, -next: Nn.Talks(), +e: {L.Link.ask(R.Fix.l0(fix(f))) == L.Link.ask(R.Fix.l0(f)) : Maybe<&2, L.Body>},
  +bs: Tl.Beside.of(R.Fix.w(f), R.Fix.d(f), R.Fix.l0(f), R.Fix.b(f), R.Fix.d(f), link(R.Fix.l0(f), R.Fix.w(f)), R.Fix.b(f)), h: Tl.Told(fix(f), ps, last, x, next)) -> Tl.Told(f, ps, last, x, next):
  match x h:
    case Tl.Now{+m, Ne.Heap{+nm, +b2}} Tuple{+v, Tuple{+d, Tuple{+h1, Tuple{+o, Tuple{+g, Tuple{n, Tuple{le, Tuple{tk, Tuple{cl, Tuple{st, Tuple{aw, Tuple{wt, Tuple{b, re}}}}}}}}}}}}}:
      Tuple{v, Tuple{d, Tuple{h1, Tuple{o, Tuple{g, Tuple{n, Tuple{le, Tuple{tk, Tuple{closed(last, f, R.Fix{R.Fix.r(f), R.Fix.main(f), v, m, R.Fix.w(f), d, g, h1, o, R.Fix.ns(f), nm, b2}, e, cl), Tuple{st, Tuple{aw, Tuple{wt,
        Tuple{S.beside.then(R.Fix.w(f), R.Fix.d(f), R.Fix.l0(f), R.Fix.b(f), R.Fix.d(f), link(R.Fix.l0(f), R.Fix.w(f)), R.Fix.b(f), d, m, b2, bs, b), re}}}}}}}}}}}}}

def user.at(+f: R.Fix, +m: Tl.Message, -next: Nn.Talks(), +hm: Rc.Mains(f), +hz: Tl.Heaped(f), +fl: St.Fine(link(R.Fix.l0(f), R.Fix.w(f)), Rw.base(f), Nil{}, 0n, 0n), +hr: Ran(f), hq: Tl.Quiet(m, R.Fix.l0(f)), mv: Sd.Moved(f, link(R.Fix.l0(f), R.Fix.w(f)), R.Fix.t(f)),
  room: Tl.Room(Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) -> Tl.Told(f, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f)), next):
  match mv:
    case Tuple{tk, Tuple{bl, Tuple{ta, Tuple{+bs, +kp}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {R.Fix.w(f) : L.Who}
      +k = {link(l, w) : L.Link}
      +as = {K.p2.fst(Se.Aside(l, k, w), K.P2(W.Sides(v => W.Unless(L.Who.is_same(w, v), Ev.Every(j => Tl.Same.at(R.Fix.d(f), l, R.Fix.d(f), k, v, j)))), K.P2(Ev.Every(j => Tl.Older.at(l, k, w, j)), Ev.Every(n => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n), Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n))))), bs) : Se.Aside(l, k, w)}
      +ea = {Equal.cong(S.Own, Maybe<&2, L.Body>, q => S.Own.ask(q), S.own(k, w), S.own(l, w), S.keep.own(l, k, w, kp)) : {L.Link.ask(k) == L.Link.ask(l) : Maybe<&2, L.Body>}}
      +en = {now.is(m, l, w, Tl.heap(f)) : {Tl.now(m, k, w, Tl.heap(f)) == Tl.now(m, l, w, Tl.heap(f)) : Tl.Now}}
      %en : Tl.Told(f, Tl.Message.ps(m), Tl.Message.last(m), _, next)
      of.told(f, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, k, w, Tl.heap(f)), next, ea, bs,
        To.told(fix(f), m, next, (%Equal.sym(Bool, L.Link.main(k), L.Link.main(l), Se.main.eq(l, k, w, as)) : {R.Fix.main(f) == _ && L.Who.is_same(w, L.Who.one{}) : Bool}; hm), Tuple{fl, Tuple{bl, Tuple{hz, ta}}}, ran(f, as, kp, hr), quiet(m, l, k, ea, hq), tk,
          (%Equal.sym(Tl.Now, Tl.now(m, k, w, Tl.heap(f)), Tl.now(m, l, w, Tl.heap(f)), en) : Tl.Room(_); room), h))

def user(+f: R.Fix, +m: Tl.Message, -next: Nn.Talks(), +hm: Rc.Mains(f), hs: Tl.Stands(f), +hr: Ran(f), hq: Tl.Quiet(m, R.Fix.l0(f)), tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), +e: {I.s.waits_user(R.Fix.l0(f), R.Fix.w(f)) == True{} : Bool},
  room: Tl.Room(Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) -> Tl.Told(f, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f)), next):
  match hs:
    case Tuple{+fl, Tuple{+hb, Tuple{+hz, ht}}}:
      +s = {L.Link.side(R.Fix.l0(f), R.Fix.w(f)) : L.Side}
      user.at(f, m, next, hm, hz, fine(f, K.p2.fst(Tl.Wordless(R.Fix.l0(f), R.Fix.w(f)), K.P2(So(Bool.not(I.s.dead(R.Fix.l0(f), R.Fix.w(f)))), K.P2(So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), K.P2({W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, So(Bool.not(I.s.dead(R.Fix.l0(f), L.Who.out{})))))), hr), e, fl), hr, hq,
        Sd.moved(f, quit(s), R.Fix.t(f), quit.same(s), hb, ht, tk, Ev.in(~Sd.Tw, ~Sd.tw.know, ~Sd.tw.goal, ~Sd.tw.each, Sd.Tw{R.Fix.t(f)}, Unit{}), o => o), room, h)

def ran.no(+f: R.Fix, e: {I.s.waits_user(R.Fix.l0(f), R.Fix.w(f)) == False{} : Bool}, h: Ran(f)) -> Tl.Ran(f):
  match h:
    case Tuple{hu, Tuple{hd, Tuple{hw, Tuple{hq, ho}}}}:
      Tuple{hu, Tuple{hd, Tuple{hw, Tuple{(%Equal.sym(Bool, I.s.waits_user(R.Fix.l0(f), R.Fix.w(f)), False{}, e) : So(Tt.so(_, R.Fix.main(f))); {==}), Tuple{hq, ho}}}}}

def told.if(b: Bool, +f: R.Fix, +m: Tl.Message, -next: Nn.Talks(), +eb: {I.s.waits_user(R.Fix.l0(f), R.Fix.w(f)) == b : Bool}, +hm: Rc.Mains(f), hs: Tl.Stands(f), +hr: Ran(f), hq: Tl.Quiet(m, R.Fix.l0(f)), tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)),
  room: Tl.Room(Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) -> Tl.Told(f, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f)), next):
  match b:
    case True{}:
      user(f, m, next, hm, hs, hr, hq, tk, eb, room, h)
    case False{}:
      To.told(f, m, next, hm, hs, ran.no(f, eb, hr), hq, tk, room, h)

# LAW: Law of told_law.bend, and w may have waited for the user
def told(+f: R.Fix, +m: Tl.Message, -next: Nn.Talks(), +hm: Rc.Mains(f), hs: Tl.Stands(f), +hr: Ran(f), hq: Tl.Quiet(m, R.Fix.l0(f)), tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)),
  room: Tl.Room(Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f), next)) -> Tl.Told(f, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), R.Fix.w(f), Tl.heap(f)), next):
  told.if(I.s.waits_user(R.Fix.l0(f), R.Fix.w(f)), f, m, next, {==}, hm, hs, hr, hq, tk, room, h)
