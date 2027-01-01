# What a step of one side leaves to the others
# ============================================
#
# A step of the side w can only end calls. So another role keeps its talk, and it waits for the same calls.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./traces.bend as Tc
import ./talks.bend as Ta
import ./waits.bend as Wt
import ./rows.bend as R
import ./still.bend as Sl
import ./message_make.bend as Me
import ./rest_word.bend as Lt
import ./stuck.bend as Sk

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What stays of a side
# --------------------

def look(c: Tc.Calm, v: L.Who) -> Tc.CalmSide:
  match c v:
    case Tc.Calm{_, _, _, _, a, _, _, _, _, _, _} L.Who.one{}:
      a
    case Tc.Calm{_, _, _, _, _, a, _, _, _, _, _} L.Who.two{}:
      a
    case Tc.Calm{_, _, _, _, _, _, a, _, _, _, _} L.Who.out{}:
      a

def aside.see(l: L.Link, w: L.Who, v: L.Who, e: {L.Who.is_same(w, v) == False{} : Bool}) -> {look(R.aside(Tc.calm(l), w), v) == R.less(Tc.calm.side(L.Link.side(l, v))) : Tc.CalmSide}:
  match l w v:
    case L.Link{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +a10, +a11, +a12, +a13, +a14} L.Who.one{} L.Who.one{}:
      K.ft({look(R.aside(Tc.calm(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14}), L.Who.one{}), L.Who.one{}) == R.less(Tc.calm.side(L.Link.side(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14}, L.Who.one{}))) : Tc.CalmSide}, e)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.one{}:
      {==}
    case L.Link{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +a10, +a11, +a12, +a13, +a14} L.Who.two{} L.Who.two{}:
      K.ft({look(R.aside(Tc.calm(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14}), L.Who.two{}), L.Who.two{}) == R.less(Tc.calm.side(L.Link.side(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14}, L.Who.two{}))) : Tc.CalmSide}, e)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.two{}:
      {==}
    case L.Link{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +a10, +a11, +a12, +a13, +a14} L.Who.out{} L.Who.out{}:
      K.ft({look(R.aside(Tc.calm(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14}), L.Who.out{}), L.Who.out{}) == R.less(Tc.calm.side(L.Link.side(L.Link{a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14}, L.Who.out{}))) : Tc.CalmSide}, e)

def side.eq(+l: L.Link, +m: L.Link, +w: L.Who, +v: L.Who, +e: {L.Who.is_same(w, v) == False{} : Bool}, h: R.Quiet(l, m, w)) -> {R.less(Tc.calm.side(L.Link.side(m, v))) == R.less(Tc.calm.side(L.Link.side(l, v))) : Tc.CalmSide}:
  match h:
    case Tuple{a, _}:
      %aside.see(m, w, v, e) : {_ == R.less(Tc.calm.side(L.Link.side(l, v))) : Tc.CalmSide}
      %aside.see(l, w, v, e) : {look(R.aside(Tc.calm(m), w), v) == _ : Tc.CalmSide}
      Equal.cong(Tc.Calm, Tc.CalmSide, z => look(z, v), R.aside(Tc.calm(m), w), R.aside(Tc.calm(l), w), a)

def Side.wait(s: Tc.CalmSide) -> L.Wait:
  match s:
    case Tc.CalmSide{_, _, a, _, _, _, _, _}:
      a

def Side.runs(s: Tc.CalmSide) -> Bool:
  match s:
    case Tc.CalmSide{_, _, _, _, _, _, a, _}:
      a

def Side.dead(s: Tc.CalmSide) -> Bool:
  match s:
    case Tc.CalmSide{_, _, _, _, _, _, _, a}:
      a

def Side.user(s: Tc.CalmSide) -> Maybe<&2, Ro.Say<L.Body>>:
  match s:
    case Tc.CalmSide{_, _, _, _, _, a, _, _}:
      a

def see.wait(s: L.Side) -> {Side.wait(R.less(Tc.calm.side(s))) == L.Side.wait(s) : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.runs(s: L.Side) -> {Side.runs(R.less(Tc.calm.side(s))) == L.Side.runs(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.dead(s: L.Side) -> {Side.dead(R.less(Tc.calm.side(s))) == L.Side.is_dead(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.user(s: L.Side) -> {Side.user(R.less(Tc.calm.side(s))) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wait.eq(+l: L.Link, +m: L.Link, +w: L.Who, +v: L.Who, +e: {L.Who.is_same(w, v) == False{} : Bool}, +h: R.Quiet(l, m, w)) -> {L.Side.wait(L.Link.side(m, v)) == L.Side.wait(L.Link.side(l, v)) : L.Wait}:
  %see.wait(L.Link.side(m, v)) : {_ == L.Side.wait(L.Link.side(l, v)) : L.Wait}
  %see.wait(L.Link.side(l, v)) : {Side.wait(R.less(Tc.calm.side(L.Link.side(m, v)))) == _ : L.Wait}
  Equal.cong(Tc.CalmSide, L.Wait, z => Side.wait(z), R.less(Tc.calm.side(L.Link.side(m, v))), R.less(Tc.calm.side(L.Link.side(l, v))), side.eq(l, m, w, v, e, h))

def runs.eq(+l: L.Link, +m: L.Link, +w: L.Who, +v: L.Who, +e: {L.Who.is_same(w, v) == False{} : Bool}, +h: R.Quiet(l, m, w)) -> {I.s.runs(m, v) == I.s.runs(l, v) : Bool}:
  %see.runs(L.Link.side(m, v)) : {_ == I.s.runs(l, v) : Bool}
  %see.runs(L.Link.side(l, v)) : {Side.runs(R.less(Tc.calm.side(L.Link.side(m, v)))) == _ : Bool}
  Equal.cong(Tc.CalmSide, Bool, z => Side.runs(z), R.less(Tc.calm.side(L.Link.side(m, v))), R.less(Tc.calm.side(L.Link.side(l, v))), side.eq(l, m, w, v, e, h))

def dead.eq(+l: L.Link, +m: L.Link, +w: L.Who, +v: L.Who, +e: {L.Who.is_same(w, v) == False{} : Bool}, +h: R.Quiet(l, m, w)) -> {I.s.dead(m, v) == I.s.dead(l, v) : Bool}:
  %see.dead(L.Link.side(m, v)) : {_ == I.s.dead(l, v) : Bool}
  %see.dead(L.Link.side(l, v)) : {Side.dead(R.less(Tc.calm.side(L.Link.side(m, v)))) == _ : Bool}
  Equal.cong(Tc.CalmSide, Bool, z => Side.dead(z), R.less(Tc.calm.side(L.Link.side(m, v))), R.less(Tc.calm.side(L.Link.side(l, v))), side.eq(l, m, w, v, e, h))

def user.eq(+l: L.Link, +m: L.Link, +w: L.Who, +v: L.Who, +e: {L.Who.is_same(w, v) == False{} : Bool}, +h: R.Quiet(l, m, w)) -> {L.Side.user(L.Link.side(m, v)) == L.Side.user(L.Link.side(l, v)) : Maybe<&2, Ro.Say<L.Body>>}:
  %see.user(L.Link.side(m, v)) : {_ == L.Side.user(L.Link.side(l, v)) : Maybe<&2, Ro.Say<L.Body>>}
  %see.user(L.Link.side(l, v)) : {Side.user(R.less(Tc.calm.side(L.Link.side(m, v)))) == _ : Maybe<&2, Ro.Say<L.Body>>}
  Equal.cong(Tc.CalmSide, Maybe<&2, Ro.Say<L.Body>>, z => Side.user(z), R.less(Tc.calm.side(L.Link.side(m, v))), R.less(Tc.calm.side(L.Link.side(l, v))), side.eq(l, m, w, v, e, h))

# The calls that it waits for
# ---------------------------

def few.same(m: Maybe<&2, Tc.Opn>, -a: Maybe<&2, Tc.Opn>, h: So(Maybe.is_some(&2, Tc.Opn, m)), f: Tc.Few(Tc.Opn, m, a)) -> {m == a : Maybe<&2, Tc.Opn>}:
  match m:
    case Some{+x}:
      Equal.sym(Maybe<&2, Tc.Opn>, a, Some{x}, f)
    case None{}:
      K.ff({None{} == a : Maybe<&2, Tc.Opn>}, h)

def stay(cs: L.Us(), +l: L.Link, +m: L.Link, +o: R.Older(l, m), h: Sl.Opens(cs, m)) -> Wt.Stay(cs, l, m):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{+c, +r} Tuple{+a, b}:
      +e = {few.same(Tc.opn(m, c), Tc.opn(l, c), Equal.trans(Bool, Maybe.is_some(&2, Tc.Opn, Tc.opn(m, c)), I.c.open(m, c), True{}, Sl.seen.open(I.call(m, c)), a), Ev.out(j => Tc.Few(Tc.Opn, Tc.opn(m, j), Tc.opn(l, j)), o, c)) : {Tc.opn(m, c) == Tc.opn(l, c) : Maybe<&2, Tc.Opn>}}
      Tuple{Tuple{(%Sl.seen.open(I.call(l, c)) : {_ == True{} : Bool}; %e : {Maybe.is_some(&2, Tc.Opn, _) == True{} : Bool}; Equal.trans(Bool, Maybe.is_some(&2, Tc.Opn, Tc.opn(m, c)), I.c.open(m, c), True{}, Sl.seen.open(I.call(m, c)), a)), a}, Tuple{e, stay(r, l, m, o, b)}}

def still.runs(y: Ro.Wait, x: L.Wait, -os: Ro.Table(Ro.Open), -l: L.Link, -m: L.Link, h: So(I.is.waiting(True{}, x, y, os, l))) -> So(I.is.waiting(True{}, x, y, os, m)):
  match y x:
    case Ro.Wait.none{} L.Wait.none{}:
      h
    case Ro.Wait.none{} L.Wait.user{}:
      h
    case Ro.Wait.none{} L.Wait.any{}:
      h
    case Ro.Wait.none{} L.Wait.named{_, _}:
      h
    case Ro.Wait.begin{} L.Wait.none{}:
      h
    case Ro.Wait.begin{} L.Wait.user{}:
      h
    case Ro.Wait.begin{} L.Wait.any{}:
      h
    case Ro.Wait.begin{} L.Wait.named{_, _}:
      h
    case Ro.Wait.response{} L.Wait.none{}:
      h
    case Ro.Wait.response{} L.Wait.user{}:
      h
    case Ro.Wait.response{} L.Wait.any{}:
      h
    case Ro.Wait.response{} L.Wait.named{_, _}:
      h
    case Ro.Wait.any{_} L.Wait.none{}:
      h
    case Ro.Wait.any{_} L.Wait.user{}:
      h
    case Ro.Wait.any{_} L.Wait.any{}:
      h
    case Ro.Wait.any{_} L.Wait.named{_, _}:
      h

def stay.if(b: Bool, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: L.Wait, +y: Ro.Wait, +os: Ro.Table(Ro.Open), +o: R.Older(l, m), f: So(Bool.not(b)) -> Sl.Opens(I.Wait.names(x), m), h: So(I.is.waiting(b, x, y, os, l))) -> So(I.is.waiting(b, x, y, os, m)):
  match b:
    case True{}:
      still.runs(y, x, os, l, m, h)
    case False{}:
      Wt.waiting.stay(False{}, x, y, os, l, m, stay(I.Wait.names(x), l, m, o, f({==})), h)

# The other role
# --------------

type Tk5 is Data:
  Tk5{l: L.Link, m: L.Link, d: I.Items(), v: L.Who, u: Ro.Talk}

def is.role(v: L.Who) -> Data:
  match v:
    case L.Who.out{}:
      Empty
    case _:
      Unit

def same.at(v: L.Who, +l: L.Link, +m: L.Link, +d: I.Items(), +u: Ro.Talk, +k: U32, r: is.role(v), a: {Ta.talk4(u, k) == Ta.role4(d, l, v, k) : Ta.Four}, b: Ta.Same.at(d, l, m, v, k)) -> {Ta.talk4(u, k) == Ta.role4(d, m, v, k) : Ta.Four}:
  match v:
    case L.Who.one{}:
      Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.role4(d, l, L.Who.one{}, k), Ta.role4(d, m, L.Who.one{}, k), a, Equal.sym(Ta.Four, Ta.role4(d, m, L.Who.one{}, k), Ta.role4(d, l, L.Who.one{}, k), b))
    case L.Who.two{}:
      Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.role4(d, l, L.Who.two{}, k), Ta.role4(d, m, L.Who.two{}, k), a, Equal.sym(Ta.Four, Ta.role4(d, m, L.Who.two{}, k), Ta.role4(d, l, L.Who.two{}, k), b))
    case L.Who.out{}:
      Empty.absurd({Ta.talk4(u, k) == Ta.role4(d, m, L.Who.out{}, k) : Ta.Four}, r)

def tk.know(q: Tk5) -> Data:
  match q:
    case Tk5{l, m, d, v, u}:
      K.P2(is.role(v), K.P2(Ev.Every(k => {Ta.talk4(u, k) == Ta.role4(d, l, v, k) : Ta.Four}), Ev.Every(k => Ta.Same.at(d, l, m, v, k))))

def tk.goal(q: Tk5, +k: U32) -> Data:
  match q:
    case Tk5{_, +m, +d, +v, +u}:
      {Ta.talk4(u, k) == Ta.role4(d, m, v, k) : Ta.Four}

def tk.each(+q: Tk5, +h: tk.know(q), +k: U32) -> tk.goal(q, k):
  match q h:
    case Tk5{+l, +m, +d, +v, +u} Tuple{+r, Tuple{+a, +b}}:
      same.at(v, l, m, d, u, k, r, Ev.out(i => {Ta.talk4(u, i) == Ta.role4(d, l, v, i) : Ta.Four}, a, k), Ev.out(i => Ta.Same.at(d, l, m, v, i), b, k))

def talks(+l: L.Link, +m: L.Link, +d: I.Items(), +v: L.Who, +u: Ro.Talk, +r: is.role(v), +b: Ev.Every(k => Ta.Same.at(d, l, m, v, k)), h: Ta.Talks(l, d, v, u)) -> Ta.Talks(m, d, v, u):
  match h:
    case Tuple{+a, o}:
      Tuple{Ev.in(~Tk5, ~tk.know, ~tk.goal, ~tk.each, Tk5{l, m, d, v, u}, Tuple{r, Tuple{a, b}}), o}

def unless.no(b: Bool, -G: Data, e: {b == False{} : Bool}, h: W.Unless(b, G)) -> G:
  match b:
    case True{}:
      K.ft(G, e)
    case False{}:
      h

def others.at(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +v: L.Who, +e: {L.Who.is_same(w, v) == False{} : Bool}, h: Ta.Others(d, l, m, w)) -> Ev.Every(k => Ta.Same.at(d, l, m, v, k)):
  unless.no(L.Who.is_same(w, v), Ev.Every(k => Ta.Same.at(d, l, m, v, k)), e, Ge.side(z => W.Unless(L.Who.is_same(w, z), Ev.Every(k => Ta.Same.at(d, l, m, z, k))), h, v))

def role.at(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +v: L.Who, +u: Ro.Talk, +r: is.role(v), +e: {L.Who.is_same(w, v) == False{} : Bool}, +q: R.Quiet(l, m, w), +o: Ta.Others(d, l, m, w), +old: W.Spots(y => I.Local(m, d, g, I.X.none(), y)), h: K.P2(Ta.Talks(l, d, v, u), So(I.is.waiting(I.s.runs(l, v), L.Side.wait(L.Link.side(l, v)), W.wait(u), W.open(u), l)))) -> K.P2(Ta.Talks(m, d, v, u), So(I.is.waiting(I.s.runs(m, v), L.Side.wait(L.Link.side(m, v)), W.wait(u), W.open(u), m))):
  match h:
    case Tuple{a, b}:
      Tuple{talks(l, m, d, v, u, r, others.at(d, l, m, w, v, e, o), a),
        (%Equal.sym(Bool, I.s.runs(m, v), I.s.runs(l, v), runs.eq(l, m, w, v, e, q)) : So(I.is.waiting(_, L.Side.wait(L.Link.side(m, v)), W.wait(u), W.open(u), m)); %Equal.sym(L.Wait, L.Side.wait(L.Link.side(m, v)), L.Side.wait(L.Link.side(l, v)), wait.eq(l, m, w, v, e, q)) : So(I.is.waiting(I.s.runs(l, v), _, W.wait(u), W.open(u), m));
          stay.if(I.s.runs(l, v), l, m, d, g, L.Side.wait(L.Link.side(l, v)), W.wait(u), W.open(u), K.p2.snd({R.aside(Tc.calm(m), w) == R.aside(Tc.calm(l), w) : Tc.Calm}, R.Older(l, m), q),
            n => (%wait.eq(l, m, w, v, e, q) : Sl.Opens(I.Wait.names(_), m); Sl.named.open(I.Wait.names(L.Side.wait(L.Link.side(m, v))), I.Wait.names(L.Side.wait(L.Link.side(m, v))), m, d, g, I.X.none(), v, {==}, Ev.in(~Sl.All, ~Sl.all.know, ~Sl.all.goal, ~Sl.all.each, Sl.All{I.Wait.names(L.Side.wait(L.Link.side(m, v)))}, Unit{}), (%Equal.sym(Bool, I.s.runs(m, v), I.s.runs(l, v), runs.eq(l, m, w, v, e, q)) : So(Bool.not(_)); n), {==}, old)), b))}

# LAW: the role v after a step of w
def role(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +v: L.Who, +u: Ro.Talk, +r: is.role(v), +e: {L.Who.is_same(w, v) == False{} : Bool}, +q: R.Quiet(l, m, w), +o: Ta.Others(d, l, m, w), +old: W.Spots(y => I.Local(m, d, g, I.X.none(), y)), h: Sk.Rl(l, d, v, u)) -> Sk.Rl(m, d, v, u):
  %Equal.sym(Bool, I.s.dead(m, v), I.s.dead(l, v), dead.eq(l, m, w, v, e, q)) : W.Unless(_, K.P2(Ta.Talks(m, d, v, u), So(I.is.waiting(I.s.runs(m, v), L.Side.wait(L.Link.side(m, v)), W.wait(u), W.open(u), m))))
  Lt.unless.map(I.s.dead(l, v), K.P2(Ta.Talks(l, d, v, u), So(I.is.waiting(I.s.runs(l, v), L.Side.wait(L.Link.side(l, v)), W.wait(u), W.open(u), l))), K.P2(Ta.Talks(m, d, v, u), So(I.is.waiting(I.s.runs(m, v), L.Side.wait(L.Link.side(m, v)), W.wait(u), W.open(u), m))), x => role.at(l, m, d, g, w, v, u, r, e, q, o, old, x), h)

# LAW: and the talk with the outside
type To5 is Data:
  To5{l: L.Link, m: L.Link, d: I.Items(), u: Ro.Talk}

def to.know(q: To5) -> Data:
  match q:
    case To5{l, m, d, u}:
      K.P2(Me.Talks(l, d, u), Ev.Every(k => Ta.Same.at(d, l, m, L.Who.out{}, k)))

def to.goal(q: To5, +k: U32) -> Data:
  match q:
    case To5{_, +m, +d, +u}:
      {Ta.talk4(u, k) == Ta.out4(d, m, k) : Ta.Four}

def to.each(+q: To5, +h: to.know(q), +k: U32) -> to.goal(q, k):
  match q h:
    case To5{+l, +m, +d, +u} Tuple{+a, +b}:
      Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.out4(d, l, k), Ta.out4(d, m, k), Me.talks.at(l, d, u, a, k), Equal.sym(Ta.Four, Ta.out4(d, m, k), Ta.out4(d, l, k), Ev.out(i => Ta.Same.at(d, l, m, L.Who.out{}, i), b, k)))

def out(+l: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}, +o: Ta.Others(d, l, m, w), +h: Me.Talks(l, d, u)) -> Me.Talks(m, d, u):
  Tuple{Ev.in(~To5, ~to.know, ~to.goal, ~to.each, To5{l, m, d, u}, Tuple{h, others.at(d, l, m, w, L.Who.out{}, e, o)}), Me.talks.once(l, d, u, h)}
