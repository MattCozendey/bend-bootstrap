# What the other sides keep when a role speaks
# ============================================
#
# From Beside of told_law.bend: another side waits and runs as before, hears the same word, and has the same talk. It waits for the same calls, as nobody else ends a call that is not its own.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./traces.bend as Tc
import ./talks.bend as Ta
import ./waits.bend as Wt
import ./rows.bend as R
import ./still.bend as Sl
import ./rest_word.bend as Lt
import ./roles.bend as Rk
import ./told_law.bend as Tl
import ./pair_state.bend as Ps

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Say() -> Data:
  Maybe<&2, Ro.Say<L.Body>>

def Aside(-l: L.Link, -m: L.Link, -w: L.Who) -> Data:
  {Tl.aside(m, w) == Tl.aside(l, w) : Tl.Aside}

# A side
# ------

def look(a: Tl.Aside, v: L.Who) -> Tc.CalmSide:
  match a v:
    case Tl.Aside{_, _, _, x, _, _, _, _} L.Who.one{}:
      x
    case Tl.Aside{_, _, _, _, x, _, _, _} L.Who.two{}:
      x
    case Tl.Aside{_, _, _, _, _, x, _, _} L.Who.out{}:
      x

def look.is(l: L.Link, w: L.Who, v: L.Who, e: {L.Who.is_same(w, v) == False{} : Bool}) -> {look(Tl.aside(l, w), v) == R.less(Tc.calm.side(L.Link.side(l, v))) : Tc.CalmSide}:
  match l w v:
    case L.Link{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +a10, +a11, +a12, +a13, +a14} L.Who.one{} L.Who.one{}:
      K.ft({look(Tl.aside(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14}, L.Who.one{}), L.Who.one{}) == R.less(Tc.calm.side(a7)) : Tc.CalmSide}, e)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.one{}:
      {==}
    case L.Link{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +a10, +a11, +a12, +a13, +a14} L.Who.two{} L.Who.two{}:
      K.ft({look(Tl.aside(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14}, L.Who.two{}), L.Who.two{}) == R.less(Tc.calm.side(a8)) : Tc.CalmSide}, e)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.two{}:
      {==}
    case L.Link{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +a10, +a11, +a12, +a13, +a14} L.Who.out{} L.Who.out{}:
      K.ft({look(Tl.aside(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14}, L.Who.out{}), L.Who.out{}) == R.less(Tc.calm.side(a9)) : Tc.CalmSide}, e)

def Views(-l: L.Link, -m: L.Link, -v: L.Who) -> Data:
  {R.less(Tc.calm.side(L.Link.side(m, v))) == R.less(Tc.calm.side(L.Link.side(l, v))) : Tc.CalmSide}

def views(+l: L.Link, +m: L.Link, +w: L.Who, +v: L.Who, +e: {L.Who.is_same(w, v) == False{} : Bool}, a: Aside(l, m, w)) -> Views(l, m, v):
  %look.is(m, w, v, e) : {_ == R.less(Tc.calm.side(L.Link.side(l, v))) : Tc.CalmSide}
  %look.is(l, w, v, e) : {look(Tl.aside(m, w), v) == _ : Tc.CalmSide}
  Equal.cong(Tl.Aside, Tc.CalmSide, z => look(z, v), Tl.aside(m, w), Tl.aside(l, w), a)

def wait.eq(+l: L.Link, +m: L.Link, +v: L.Who, a: Views(l, m, v)) -> {L.Side.wait(L.Link.side(m, v)) == L.Side.wait(L.Link.side(l, v)) : L.Wait}:
  %Rk.see.wait(L.Link.side(m, v)) : {_ == L.Side.wait(L.Link.side(l, v)) : L.Wait}
  %Rk.see.wait(L.Link.side(l, v)) : {Rk.Side.wait(R.less(Tc.calm.side(L.Link.side(m, v)))) == _ : L.Wait}
  Equal.cong(Tc.CalmSide, L.Wait, z => Rk.Side.wait(z), R.less(Tc.calm.side(L.Link.side(m, v))), R.less(Tc.calm.side(L.Link.side(l, v))), a)

def runs.eq(+l: L.Link, +m: L.Link, +v: L.Who, a: Views(l, m, v)) -> {I.s.runs(m, v) == I.s.runs(l, v) : Bool}:
  %Rk.see.runs(L.Link.side(m, v)) : {_ == I.s.runs(l, v) : Bool}
  %Rk.see.runs(L.Link.side(l, v)) : {Rk.Side.runs(R.less(Tc.calm.side(L.Link.side(m, v)))) == _ : Bool}
  Equal.cong(Tc.CalmSide, Bool, z => Rk.Side.runs(z), R.less(Tc.calm.side(L.Link.side(m, v))), R.less(Tc.calm.side(L.Link.side(l, v))), a)

def dead.eq(+l: L.Link, +m: L.Link, +v: L.Who, a: Views(l, m, v)) -> {I.s.dead(m, v) == I.s.dead(l, v) : Bool}:
  %Rk.see.dead(L.Link.side(m, v)) : {_ == I.s.dead(l, v) : Bool}
  %Rk.see.dead(L.Link.side(l, v)) : {Rk.Side.dead(R.less(Tc.calm.side(L.Link.side(m, v)))) == _ : Bool}
  Equal.cong(Tc.CalmSide, Bool, z => Rk.Side.dead(z), R.less(Tc.calm.side(L.Link.side(m, v))), R.less(Tc.calm.side(L.Link.side(l, v))), a)

def user.eq(+l: L.Link, +m: L.Link, +v: L.Who, a: Views(l, m, v)) -> {L.Side.user(L.Link.side(m, v)) == L.Side.user(L.Link.side(l, v)) : Say()}:
  %Rk.see.user(L.Link.side(m, v)) : {_ == L.Side.user(L.Link.side(l, v)) : Say()}
  %Rk.see.user(L.Link.side(l, v)) : {Rk.Side.user(R.less(Tc.calm.side(L.Link.side(m, v)))) == _ : Say()}
  Equal.cong(Tc.CalmSide, Say(), z => Rk.Side.user(z), R.less(Tc.calm.side(L.Link.side(m, v))), R.less(Tc.calm.side(L.Link.side(l, v))), a)

# The link
# --------

def Aside.main(a: Tl.Aside) -> Bool:
  match a:
    case Tl.Aside{x, _, _, _, _, _, _, _}:
      x

def Aside.asked(a: Tl.Aside) -> L.Us():
  match a:
    case Tl.Aside{_, _, _, _, _, _, x, _}:
      x

def Aside.cap(a: Tl.Aside) -> Nat:
  match a:
    case Tl.Aside{_, x, _, _, _, _, _, _}:
      x

def cap.is(l: L.Link, -w: L.Who) -> {Aside.cap(Tl.aside(l, w)) == L.Link.cap(l) : Nat}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def cap.eq(+l: L.Link, +m: L.Link, +w: L.Who, a: Aside(l, m, w)) -> {L.Link.cap(m) == L.Link.cap(l) : Nat}:
  %cap.is(m, w) : {_ == L.Link.cap(l) : Nat}
  %cap.is(l, w) : {Aside.cap(Tl.aside(m, w)) == _ : Nat}
  Equal.cong(Tl.Aside, Nat, z => Aside.cap(z), Tl.aside(m, w), Tl.aside(l, w), a)

def main.is(l: L.Link, -w: L.Who) -> {Aside.main(Tl.aside(l, w)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def asked.is(l: L.Link, -w: L.Who) -> {Aside.asked(Tl.aside(l, w)) == I.asked(l) : L.Us()}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def main.eq(+l: L.Link, +m: L.Link, +w: L.Who, a: Aside(l, m, w)) -> {L.Link.main(m) == L.Link.main(l) : Bool}:
  %main.is(m, w) : {_ == L.Link.main(l) : Bool}
  %main.is(l, w) : {Aside.main(Tl.aside(m, w)) == _ : Bool}
  Equal.cong(Tl.Aside, Bool, z => Aside.main(z), Tl.aside(m, w), Tl.aside(l, w), a)

def asked.eq(+l: L.Link, +m: L.Link, +w: L.Who, a: Aside(l, m, w)) -> {I.asked(m) == I.asked(l) : L.Us()}:
  %asked.is(m, w) : {_ == I.asked(l) : L.Us()}
  %asked.is(l, w) : {Aside.asked(Tl.aside(m, w)) == _ : L.Us()}
  Equal.cong(Tl.Aside, L.Us(), z => Aside.asked(z), Tl.aside(m, w), Tl.aside(l, w), a)

# The calls that it waits for
# ---------------------------

def who.not(b: Bool, +z: L.Who, +v: L.Who, +w: L.Who, eb: {L.Who.is_same(z, w) == b : Bool}, e: {L.Who.is_same(w, v) == False{} : Bool}, h: So(L.Who.is_same(z, v))) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, L.Who.is_same(w, v), True{}, Equal.sym(Bool, L.Who.is_same(w, v), False{}, e),
        Tt.so.get(L.Who.is_same(w, z) && L.Who.is_same(z, v), L.Who.is_same(w, v), K.and.i(L.Who.is_same(w, z), L.Who.is_same(z, v), Tt.so.get(L.Who.is_same(z, w), L.Who.is_same(w, z), eb, At.who.sym(z, w)), h), At.who.trans(w, z, v))))

def from.not(k: Maybe<&2, L.Call>, +v: L.Who, +w: L.Who, e: {L.Who.is_same(w, v) == False{} : Bool}, h: So(I.there(L.Call, k, x => L.Who.is_same(L.Call.from(x), v)))) -> {I.there(L.Call, k, x => L.Who.is_same(L.Call.from(x), w)) == False{} : Bool}:
  match k:
    case Some{L.Call{_, +z, _, _, _, _, _, _, _, _}}:
      who.not(L.Who.is_same(z, w), z, v, w, {==}, e, h)
    case None{}:
      {==}

def named.from(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +v: L.Who, +c: U32, +hr: So(Bool.not(I.s.runs(l, v))), +old: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), h: So(I.s.named(l, v, c))) -> So(I.c.from(l, c, v)):
  Wt.and.l(I.c.from(l, c, v), Tt.so(I.c.silent(l, c) && I.c.near(l, c), I.s.wakes(l, v, c)), Wt.and.r(I.c.open(l, c), I.c.from(l, c, v) && Tt.so(I.c.silent(l, c) && I.c.near(l, c), I.s.wakes(l, v, c)), Wt.and.r(I.s.awaits(l, v, c), I.c.open(l, c) && (I.c.from(l, c, v) && Tt.so(I.c.silent(l, c) && I.c.near(l, c), I.s.wakes(l, v, c))),
    Tt.so.get(Bool.not(I.s.runs(l, v)) && (Bool.not(I.x.over(I.X.none(), v)) && I.s.named(l, v, c)), I.s.awaits(l, v, c) && (I.c.open(l, c) && (I.c.from(l, c, v) && Tt.so(I.c.silent(l, c) && I.c.near(l, c), I.s.wakes(l, v, c)))),
      Wt.and.in(Bool.not(I.s.runs(l, v)), Bool.not(I.x.over(I.X.none(), v)) && I.s.named(l, v, c), hr, h), Ge.named(l, d, g, I.X.none(), old, v, c, 0, 0)))))

# all: the calls that v names. w: the side that spoke
def stay(cs: L.Us(), +all: L.Us(), +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +v: L.Who, +e: {L.Who.is_same(w, v) == False{} : Bool}, +ea: {I.Wait.names(L.Side.wait(L.Link.side(m, v))) == all : L.Us()}, +hs: Ev.Every(j => So(Tt.so(I.has(cs, j), I.has(all, j)))),
  +hr: So(Bool.not(I.s.runs(m, v))), +old: W.Spots(y => I.Local(m, d, g, I.X.none(), y)), +o: Ev.Every(k => Tl.Older.at(l, m, w, k))) -> Wt.Stay(cs, l, m):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+c, +r}:
      +hn = {(%Equal.sym(L.Us(), I.Wait.names(L.Side.wait(L.Link.side(m, v))), all, ea) : So(I.has(_, c)); Tt.so.get(I.has(Con{c, r}, c), I.has(all, c), (%Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : So(_ || I.has(r, c)); {==}), Ev.out(j => So(Tt.so(I.has(Con{c, r}, j), I.has(all, j))), hs, c))) : So(I.s.named(m, v, c))}
      +a = {Sl.named.at(m, d, g, I.X.none(), v, c, hr, {==}, old, hn) : So(I.c.open(m, c))}
      +f = {Rk.unless.no(I.c.from(m, c, w), Tc.Few(Tc.Opn, Tc.opn(m, c), Tc.opn(l, c)), from.not(I.call(m, c), v, w, e, named.from(m, d, g, v, c, hr, old, hn)), Ev.out(k => Tl.Older.at(l, m, w, k), o, c)) : Tc.Few(Tc.Opn, Tc.opn(m, c), Tc.opn(l, c))}
      +s = {Equal.trans(Bool, Maybe.is_some(&2, Tc.Opn, Tc.opn(m, c)), I.c.open(m, c), True{}, Sl.seen.open(I.call(m, c)), a) : So(Maybe.is_some(&2, Tc.Opn, Tc.opn(m, c)))}
      +q = {Rk.few.same(Tc.opn(m, c), Tc.opn(l, c), s, f) : {Tc.opn(m, c) == Tc.opn(l, c) : Maybe<&2, Tc.Opn>}}
      Tuple{Tuple{(%Sl.seen.open(I.call(l, c)) : {_ == True{} : Bool}; %q : {Maybe.is_some(&2, Tc.Opn, _) == True{} : Bool}; s), a}, Tuple{q,
        stay(r, all, l, m, d, g, w, v, e, ea, Ev.in(~Sl.Ls, ~Sl.ls.know, ~Sl.ls.goal, ~Sl.ls.each, Sl.Ls{c, r, all}, hs), hr, old, o)}}

def waits.if(b: Bool, +l: L.Link, +m: L.Link, +x: L.Wait, +y: Ro.Wait, +os: Ro.Table(Ro.Open), f: So(Bool.not(b)) -> Wt.Stay(I.Wait.names(x), l, m), h: So(I.is.waiting(b, x, y, os, l))) -> So(I.is.waiting(b, x, y, os, m)):
  match b:
    case True{}:
      Rk.still.runs(y, x, os, l, m, h)
    case False{}:
      Wt.waiting.stay(False{}, x, y, os, l, m, f({==}), h)

# The talk
# --------

type Tq is Data:
  Tq{l: L.Link, m: L.Link, d: I.Items(), e: I.Items(), v: L.Who, u: Ro.Talk}

def tq.know(q: Tq) -> Data:
  match q:
    case Tq{l, m, d, e, v, u}:
      K.P2(Ev.Every(k => {Ta.talk4(u, k) == Ta.side4(d, l, v, k) : Ta.Four}), Ev.Every(k => Tl.Same.at(d, l, e, m, v, k)))

def tq.goal(q: Tq, +k: U32) -> Data:
  match q:
    case Tq{_, +m, _, +e, +v, +u}:
      {Ta.talk4(u, k) == Ta.side4(e, m, v, k) : Ta.Four}

def tq.each(+q: Tq, +h: tq.know(q), +k: U32) -> tq.goal(q, k):
  match q h:
    case Tq{+l, +m, +d, +e, +v, +u} Tuple{+a, +b}:
      Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.side4(d, l, v, k), Ta.side4(e, m, v, k), Ev.out(j => {Ta.talk4(u, j) == Ta.side4(d, l, v, j) : Ta.Four}, a, k), Equal.sym(Ta.Four, Ta.side4(e, m, v, k), Ta.side4(d, l, v, k), Ev.out(j => Tl.Same.at(d, l, e, m, v, j), b, k)))

# LAW: a side that did not speak has the same talk
def talk(+l: L.Link, +m: L.Link, +d: I.Items(), +e: I.Items(), +v: L.Who, +u: Ro.Talk, +b: Ev.Every(k => Tl.Same.at(d, l, e, m, v, k)), +a: Ev.Every(k => {Ta.talk4(u, k) == Ta.side4(d, l, v, k) : Ta.Four})) -> Ev.Every(k => {Ta.talk4(u, k) == Ta.side4(e, m, v, k) : Ta.Four}):
  Ev.in(~Tq, ~tq.know, ~tq.goal, ~tq.each, Tq{l, m, d, e, v, u}, Tuple{a, b})

def talks(v: L.Who, +l: L.Link, +m: L.Link, +d: I.Items(), +e: I.Items(), +u: Ro.Talk, r: Rk.is.role(v), +b: Ev.Every(k => Tl.Same.at(d, l, e, m, v, k)), h: Ta.Talks(l, d, v, u)) -> Ta.Talks(m, e, v, u):
  match v h:
    case L.Who.one{} Tuple{+a, o}:
      Tuple{talk(l, m, d, e, L.Who.one{}, u, b, a), o}
    case L.Who.two{} Tuple{+a, o}:
      Tuple{talk(l, m, d, e, L.Who.two{}, u, b, a), o}
    case L.Who.out{} _:
      Empty.absurd(Ta.Talks(m, e, L.Who.out{}, u), r)

def same.of(+l: L.Link, +m: L.Link, +d: I.Items(), +e: I.Items(), +w: L.Who, +v: L.Who, +n: {L.Who.is_same(w, v) == False{} : Bool}, h: W.Sides(z => W.Unless(L.Who.is_same(w, z), Ev.Every(k => Tl.Same.at(d, l, e, m, z, k))))) -> Ev.Every(k => Tl.Same.at(d, l, e, m, v, k)):
  Rk.unless.no(L.Who.is_same(w, v), Ev.Every(k => Tl.Same.at(d, l, e, m, v, k)), n, Ge.side(z => W.Unless(L.Who.is_same(w, z), Ev.Every(k => Tl.Same.at(d, l, e, m, z, k))), h, v))

def Sat(+l: L.Link, -d: I.Items(), +v: L.Who, -u: Ro.Talk) -> Data:
  K.P2(Ta.Talks(l, d, v, u), {I.is.waiting(I.s.runs(l, v), L.Side.wait(L.Link.side(l, v)), W.wait(u), W.open(u), l) == True{} : Bool})

def sat(+l: L.Link, +m: L.Link, +d: I.Items(), +e: I.Items(), +g: I.Ranks(), +w: L.Who, +v: L.Who, +u: Ro.Talk, +r: Rk.is.role(v), +n: {L.Who.is_same(w, v) == False{} : Bool}, +a: Views(l, m, v), +b: Ev.Every(k => Tl.Same.at(d, l, e, m, v, k)), +o: Ev.Every(k => Tl.Older.at(l, m, w, k)),
  +old: W.Spots(y => I.Local(m, e, g, I.X.none(), y)), h: Sat(l, d, v, u)) -> Sat(m, e, v, u):
  match h:
    case Tuple{x, y}:
      +x1 = {L.Side.wait(L.Link.side(l, v)) : L.Wait}
      Tuple{talks(v, l, m, d, e, u, r, b, x),
        (%Equal.sym(Bool, I.s.runs(m, v), I.s.runs(l, v), runs.eq(l, m, v, a)) : So(I.is.waiting(_, L.Side.wait(L.Link.side(m, v)), W.wait(u), W.open(u), m)); %Equal.sym(L.Wait, L.Side.wait(L.Link.side(m, v)), x1, wait.eq(l, m, v, a)) : So(I.is.waiting(I.s.runs(l, v), _, W.wait(u), W.open(u), m));
          waits.if(I.s.runs(l, v), l, m, x1, W.wait(u), W.open(u),
            z => stay(I.Wait.names(x1), I.Wait.names(x1), l, m, e, g, w, v, n, Equal.cong(L.Wait, L.Us(), q => I.Wait.names(q), L.Side.wait(L.Link.side(m, v)), x1, wait.eq(l, m, v, a)), Ev.in(~Sl.All, ~Sl.all.know, ~Sl.all.goal, ~Sl.all.each, Sl.All{I.Wait.names(x1)}, Unit{}),
              (%Equal.sym(Bool, I.s.runs(m, v), I.s.runs(l, v), runs.eq(l, m, v, a)) : So(Bool.not(_)); z), old, o), y))}

# LAW: the other role waits as before
def seat(+l: L.Link, +m: L.Link, +d: I.Items(), +e: I.Items(), +g: I.Ranks(), +w: L.Who, +v: L.Who, +u: Ro.Talk, +r: Rk.is.role(v), +n: {L.Who.is_same(w, v) == False{} : Bool}, +a: Views(l, m, v), +b: Ev.Every(k => Tl.Same.at(d, l, e, m, v, k)), +o: Ev.Every(k => Tl.Older.at(l, m, w, k)),
  +old: W.Spots(y => I.Local(m, e, g, I.X.none(), y)), h: Ps.Seat(l, d, v, u)) -> Ps.Seat(m, e, v, u):
  %Equal.sym(Bool, I.s.dead(m, v), I.s.dead(l, v), dead.eq(l, m, v, a)) : W.Unless(_, Sat(m, e, v, u))
  Lt.unless.map(I.s.dead(l, v), Sat(l, d, v, u), Sat(m, e, v, u), x => sat(l, m, d, e, g, w, v, u, r, n, a, b, o, old, x), h)
