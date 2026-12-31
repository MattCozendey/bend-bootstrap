# The pair hears a row
# ====================
#
# The part Hear of pair_parts.bend, word for word, from the law of says.bend. The roles keep their seat, the pair waits for nothing, and the word of the user is no longer than the row.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./traces.bend as Tc
import ./supply.bend as Su
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./fields.bend as Fi
import ./commands.bend as Cm
import ./rows.bend as R
import ./line.bend as Ln
import ./still.bend as Sq
import ./rest_word.bend as Lt
import ./roles.bend as Rk
import ./sizes.bend as Sz
import ./dues.bend as Du
import ./says_law.bend as Sl
import ./says_room.bend as Sr
import ./says.bend as Sy
import ./told_law.bend as Tl
import ./told_seat.bend as Te
import ./asks.bend as As
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp
import ./pair_fit.bend as Pf
import ./pair_keep.bend as Kp
import ./pair_p_small.bend as Pm

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Heard() -> Data:
  Maybe<&2, Ro.Heard>

# The pair waits for nothing after a row
# --------------------------------------

def Over(m: Heard()) -> Data:
  match m:
    case Some{Ro.Heard{u, _}}:
      {W.wait(u) == Ro.Wait.none{} : Ro.Wait}
    case None{}:
      Unit

def over.also(-cs: List<&2, Ro.Claim>, m: Heard(), h: Over(m)) -> Over(Ro.Heard.also(cs, m)):
  match m:
    case Some{Ro.Heard{_, _}}:
      h
    case None{}:
      Unit{}

def over.next(m: Heard(), more: Ro.Talk -> Heard(), h: @+u: Ro.Talk -> Over(more(u))) -> Over(Ro.Heard.next(m, more)):
  match m:
    case Some{Ro.Heard{+u, +cs}}:
      over.also(cs, more(u), h(u))
    case None{}:
      Unit{}

def over.pick(b: Bool, -u: Ro.Talk, h: {W.wait(u) == Ro.Wait.none{} : Ro.Wait}) -> Over(Bool.pick(Heard(), b, Some{Ro.Heard{u, Nil{}}}, None{})):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def over.ready(t: Ro.Talk) -> Over(Ro.Talk.ready(t)):
  match t:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      over.pick(Ro.Wait.is_over(wait, open), Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked}, {==})

def over(ss: List<&2, Ro.Say<T.Bytes()>>, +main: Bool, +ns: Bo.Names, +t: Ro.Talk) -> Over(Ro.Says.hear(ss, main, ns, t)):
  match ss:
    case Nil{}:
      over.ready(t)
    case Con{+s, +rest}:
      over.next(Ro.Say.hear(s, main, ns, t), u => Ro.Says.hear(rest, main, ns, u), +u => over(rest, main, ns, u))

def none(-m: Heard(), -u: Ro.Talk, -cs: List<&2, Ro.Claim>, e: {m == Some{Ro.Heard{u, cs}} : Heard()}, h: Over(m)) -> {W.wait(u) == Ro.Wait.none{} : Ro.Wait}:
  %e : Over(_)
  h

# The word is no longer than the row
# ----------------------------------

def Low(s: Ro.Say<L.Body>, -n: Nat) -> Data:
  Ps.Le(Sz.Word.size(Some{s}), n)

def Lows(ss: List<&2, Ro.Say<L.Body>>, -n: Nat) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      K.P2(Low(s, n), Lows(rest, n))

def lows.onto(as: List<&2, Ro.Say<L.Body>>, bs: List<&2, Ro.Say<L.Body>>, -n: Nat, h: Lows(as, n), g: Lows(bs, n)) -> Lows(List.reverse.go(&2, Ro.Say<L.Body>, as, bs), n):
  match as h:
    case Nil{} _:
      g
    case Con{s, rest} Tuple{a, b}:
      lows.onto(rest, Con{s, bs}, n, b, Tuple{a, g})

# the row before it is named. begin and response are the words of the user
def Short(s: Ro.Say<T.Bytes()>, -n: Nat) -> Data:
  match s:
    case Ro.Say.begin{i}:
      Ps.Le(Ro.size(i), n)
    case Ro.Say.response{r}:
      Ps.Le(Ro.size(r), n)
    case _:
      Unit

def Shorts(ss: List<&2, Ro.Say<T.Bytes()>>, -n: Nat) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      K.P2(Short(s, n), Shorts(rest, n))

def short(s: Ro.Say<T.Bytes()>, +tail: T.Bytes(), +n: Nat, h: Ps.Le(Ro.size(Ro.Say.put(s, tail)), n)) -> Short(s, n):
  match s:
    case Ro.Say.begin{+i}:
      K.le.trans(Ro.size(i), Ro.size(Ro.Say.put(Ro.Say.begin{i}, tail)), n, Fi.field.size(1n, Ro.Bytes.put(i, tail), i, Du.put.more(i, tail)), h)
    case Ro.Say.response{+r}:
      K.le.trans(Ro.size(r), Ro.size(Ro.Say.put(Ro.Say.response{r}, tail)), n, Fi.field.size(2n, Ro.Bytes.put(r, tail), r, Du.put.more(r, tail)), h)
    case Ro.Say.submit{_, _}:
      Unit{}
    case Ro.Say.value{_, _}:
      Unit{}
    case Ro.Say.cancel{_}:
      Unit{}
    case Ro.Say.local{_}:
      Unit{}
    case Ro.Say.evict{_}:
      Unit{}
    case Ro.Say.welcome{_}:
      Unit{}

def shorts(ss: List<&2, Ro.Say<T.Bytes()>>, +n: Nat, +h: Ps.Le(Ro.size(Ro.Says.bytes(ss)), n)) -> Shorts(ss, n):
  match ss:
    case Nil{}:
      Unit{}
    case Con{+s, +rest}:
      +tail = {Ro.Says.bytes(rest) : T.Bytes()}
      Tuple{short(s, tail, n, h), shorts(rest, n, K.le.trans(Ro.size(tail), Ro.size(Ro.Say.put(s, tail)), n, Fi.weak(Ro.size(tail), Ro.size(Ro.Say.put(s, tail)), Cm.say.size(s, tail)), h))}

def Named(x: Ne.Says<T.Bytes()>, -n: Nat) -> Data:
  match x:
    case Ne.Says{_, rev}:
      Lows(rev, n)

def by.low(x: Ne.Slices<T.Bytes()>, -rev: List<&2, Ro.Say<L.Body>>, -f: List<&2, Ro.Slice<L.Body>> -> Ro.Say<L.Body>, +n: Nat, a: @+xs: List<&2, Ro.Slice<L.Body>> -> Low(f(xs), n), h: Lows(rev, n)) -> Named(Ne.Says.by(T.Bytes(), x, rev, f), n):
  match x:
    case Ne.Slices{_, +ss}:
      Tuple{a(ss), h}

def body.low(k: Ne.Kept<T.Bytes()>, -z: Nat, -rev: List<&2, Ro.Say<L.Body>>, -f: L.Body -> Ro.Say<L.Body>, +n: Nat, a: @+at: U32 -> Low(f(L.Body{at, z}), n), h: Lows(rev, n)) -> Named(Ne.Says.body(T.Bytes(), k, z, rev, f), n):
  match k:
    case Ne.Kept{_, +at}:
      Tuple{a(at), h}

def name.low(s: Ro.Say<T.Bytes()>, x: Ne.Says<T.Bytes()>, +n: Nat, +a: Short(s, n), h: Named(x, n)) -> Named(Ne.Say.name(~T.Bytes(), ~Ro.size, s, x), n):
  match s x:
    case Ro.Say.begin{+i} Ne.Says{+hp, +rev}:
      body.low(Ne.Heap.add(~T.Bytes(), hp, i), Ro.size(i), rev, b => Ro.Say.begin{b}, n, +at => a, h)
    case Ro.Say.response{+r} Ne.Says{+hp, +rev}:
      body.low(Ne.Heap.add(~T.Bytes(), hp, r), Ro.size(r), rev, b => Ro.Say.response{b}, n, +at => a, h)
    case Ro.Say.submit{+t, Ro.Handle{+root, +ss}} Ne.Says{+hp, +rev}:
      by.low(Ne.Slices.name(~T.Bytes(), ~Ro.size, ss, Ne.Slices{hp, Nil{}}), rev, xs => Ro.Say.submit{t, Ro.Handle{root, xs}}, n, +xs => K.le.of_zero(n), h)
    case Ro.Say.value{+t, Ro.Handle{+root, +ss}} Ne.Says{+hp, +rev}:
      by.low(Ne.Slices.name(~T.Bytes(), ~Ro.size, ss, Ne.Slices{hp, Nil{}}), rev, xs => Ro.Say.value{t, Ro.Handle{root, xs}}, n, +xs => K.le.of_zero(n), h)
    case Ro.Say.cancel{_} Ne.Says{_, _}:
      Tuple{K.le.of_zero(n), h}
    case Ro.Say.local{_} Ne.Says{_, _}:
      Tuple{K.le.of_zero(n), h}
    case Ro.Say.evict{_} Ne.Says{_, _}:
      Tuple{K.le.of_zero(n), h}
    case Ro.Say.welcome{_} Ne.Says{_, _}:
      Tuple{K.le.of_zero(n), h}

def names.low(ss: List<&2, Ro.Say<T.Bytes()>>, x: Ne.Says<T.Bytes()>, +n: Nat, a: Shorts(ss, n), h: Named(x, n)) -> Named(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, x), n):
  match ss x a:
    case Nil{} Ne.Says{_, +rev} _:
      lows.onto(rev, Nil{}, n, h, Unit{})
    case Con{+s, +rest} +x Tuple{+b, c}:
      names.low(rest, Ne.Say.name(~T.Bytes(), ~Ro.size, s, x), n, c, name.low(s, x, n, b, h))

def heard.low(s: Ro.Say<L.Body>, -m: Maybe<&2, Ro.Say<L.Body>>, -n: Nat, a: Low(s, n), h: Ps.Le(Sz.Word.size(m), n)) -> Ps.Le(Sz.Word.size(As.heard(s, m)), n):
  match s:
    case Ro.Say.begin{_}:
      a
    case Ro.Say.response{_}:
      a
    case Ro.Say.submit{_, _}:
      h
    case Ro.Say.value{_, _}:
      h
    case Ro.Say.cancel{_}:
      h
    case Ro.Say.local{_}:
      h
    case Ro.Say.evict{_}:
      h
    case Ro.Say.welcome{_}:
      h

def Has.user(x: As.Has) -> Maybe<&2, Ro.Say<L.Body>>:
  match x:
    case As.Has{_, u}:
      u

def Has.asked(x: As.Has) -> L.Us():
  match x:
    case As.Has{a, _}:
      a

def Its(l: L.Link, -n: Nat) -> Data:
  K.P2({I.asked(l) == Nil{} : L.Us()}, Ps.Le(Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{}))), n))

def its(ss: List<&2, Ro.Say<L.Body>>, +l: L.Link, +n: Nat, a: Lows(ss, n), h: Its(l, n)) -> Its(L.Link.says(ss, l), n):
  match ss a h:
    case Nil{} _ h:
      h
    case Con{+s, +rest} Tuple{b, c} Tuple{ea, eu}:
      +m = {L.Link.say(s, l) : L.Link}
      +u = {L.Side.user(L.Link.side(l, L.Who.one{})) : Maybe<&2, Ro.Say<L.Body>>}
      +e = {As.say(s, l) : {As.its(m) == As.Has{I.asked(l), As.heard(s, u)} : As.Has}}
      its(rest, m, n, c, Tuple{Equal.trans(L.Us(), I.asked(m), I.asked(l), Nil{}, Equal.cong(As.Has, L.Us(), z => Has.asked(z), As.its(m), As.Has{I.asked(l), As.heard(s, u)}, e), ea),
        (%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(m, L.Who.one{})), As.heard(s, u), Equal.cong(As.Has, Maybe<&2, Ro.Say<L.Body>>, z => Has.user(z), As.its(m), As.Has{I.asked(l), As.heard(s, u)}, e)) : Ps.Le(Sz.Word.size(_), n); heard.low(s, u, n, b, eu))})

# The seats
# ---------

def look(a: Sl.Roles, v: L.Who) -> Tc.CalmSide:
  match a v:
    case Sl.Roles{_, _, _, x, _, _} L.Who.one{}:
      x
    case Sl.Roles{_, _, _, _, x, _} _:
      x

def look.is(l: L.Link, v: L.Who, r: Rk.is.role(v)) -> {look(Sl.roles(l), v) == Sl.plain(Tc.calm.side(L.Link.side(l, v))) : Tc.CalmSide}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case +l L.Who.out{}:
      Empty.absurd({look(Sl.roles(l), L.Who.out{}) == Sl.plain(Tc.calm.side(L.Link.side(l, L.Who.out{}))) : Tc.CalmSide}, r)

def Views(-l: L.Link, -m: L.Link, -v: L.Who) -> Data:
  {Sl.plain(Tc.calm.side(L.Link.side(m, v))) == Sl.plain(Tc.calm.side(L.Link.side(l, v))) : Tc.CalmSide}

def views(+l: L.Link, +m: L.Link, +v: L.Who, +r: Rk.is.role(v), a: {Sl.roles(m) == Sl.roles(l) : Sl.Roles}) -> Views(l, m, v):
  %look.is(m, v, r) : {_ == Sl.plain(Tc.calm.side(L.Link.side(l, v))) : Tc.CalmSide}
  %look.is(l, v, r) : {look(Sl.roles(m), v) == _ : Tc.CalmSide}
  Equal.cong(Sl.Roles, Tc.CalmSide, z => look(z, v), Sl.roles(m), Sl.roles(l), a)

def see.wait(s: L.Side) -> {Rk.Side.wait(Sl.plain(Tc.calm.side(s))) == L.Side.wait(s) : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.runs(s: L.Side) -> {Rk.Side.runs(Sl.plain(Tc.calm.side(s))) == L.Side.runs(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.dead(s: L.Side) -> {Rk.Side.dead(Sl.plain(Tc.calm.side(s))) == L.Side.is_dead(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def eq.of(-A: Data, -f: Tc.CalmSide -> A, -g: L.Side -> A, +l: L.Link, +m: L.Link, +v: L.Who, a: Views(l, m, v), i: {f(Sl.plain(Tc.calm.side(L.Link.side(m, v)))) == g(L.Link.side(m, v)) : A}, j: {f(Sl.plain(Tc.calm.side(L.Link.side(l, v)))) == g(L.Link.side(l, v)) : A}) -> {g(L.Link.side(m, v)) == g(L.Link.side(l, v)) : A}:
  %i : {_ == g(L.Link.side(l, v)) : A}
  %j : {f(Sl.plain(Tc.calm.side(L.Link.side(m, v)))) == _ : A}
  Equal.cong(Tc.CalmSide, A, z => f(z), Sl.plain(Tc.calm.side(L.Link.side(m, v))), Sl.plain(Tc.calm.side(L.Link.side(l, v))), a)

def wait.eq(+l: L.Link, +m: L.Link, +v: L.Who, a: Views(l, m, v)) -> {L.Side.wait(L.Link.side(m, v)) == L.Side.wait(L.Link.side(l, v)) : L.Wait}:
  eq.of(L.Wait, z => Rk.Side.wait(z), z => L.Side.wait(z), l, m, v, a, see.wait(L.Link.side(m, v)), see.wait(L.Link.side(l, v)))

def runs.eq(+l: L.Link, +m: L.Link, +v: L.Who, a: Views(l, m, v)) -> {I.s.runs(m, v) == I.s.runs(l, v) : Bool}:
  eq.of(Bool, z => Rk.Side.runs(z), z => L.Side.runs(z), l, m, v, a, see.runs(L.Link.side(m, v)), see.runs(L.Link.side(l, v)))

def dead.eq(+l: L.Link, +m: L.Link, +v: L.Who, a: Views(l, m, v)) -> {I.s.dead(m, v) == I.s.dead(l, v) : Bool}:
  eq.of(Bool, z => Rk.Side.dead(z), z => L.Side.is_dead(z), l, m, v, a, see.dead(L.Link.side(m, v)), see.dead(L.Link.side(l, v)))

# Te.sat and Te.seat, when a side can have a new word
def sat(+l: L.Link, +m: L.Link, +d: I.Items(), +e: I.Items(), +g: I.Ranks(), +v: L.Who, +u: Ro.Talk, +r: Rk.is.role(v), +n: {L.Who.is_same(L.Who.out{}, v) == False{} : Bool}, +a: Views(l, m, v), +b: Ev.Every(k => Tl.Same.at(d, l, e, m, v, k)), +o: Ev.Every(k => Tl.Older.at(l, m, L.Who.out{}, k)),
  +old: W.Spots(y => I.Local(m, e, g, I.X.none(), y)), h: Te.Sat(l, d, v, u)) -> Te.Sat(m, e, v, u):
  match h:
    case Tuple{x, y}:
      +x1 = {L.Side.wait(L.Link.side(l, v)) : L.Wait}
      Tuple{Te.talks(v, l, m, d, e, u, r, b, x),
        (%Equal.sym(Bool, I.s.runs(m, v), I.s.runs(l, v), runs.eq(l, m, v, a)) : So(I.is.waiting(_, L.Side.wait(L.Link.side(m, v)), W.wait(u), W.open(u), m)); %Equal.sym(L.Wait, L.Side.wait(L.Link.side(m, v)), x1, wait.eq(l, m, v, a)) : So(I.is.waiting(I.s.runs(l, v), _, W.wait(u), W.open(u), m));
          Te.waits.if(I.s.runs(l, v), l, m, x1, W.wait(u), W.open(u),
            z => Te.stay(I.Wait.names(x1), I.Wait.names(x1), l, m, e, g, L.Who.out{}, v, n, Equal.cong(L.Wait, L.Us(), q => I.Wait.names(q), L.Side.wait(L.Link.side(m, v)), x1, wait.eq(l, m, v, a)), Ev.in(~Sq.All, ~Sq.all.know, ~Sq.all.goal, ~Sq.all.each, Sq.All{I.Wait.names(x1)}, Unit{}),
              (%Equal.sym(Bool, I.s.runs(m, v), I.s.runs(l, v), runs.eq(l, m, v, a)) : So(Bool.not(_)); z), old, o), y))}

def seat(+l: L.Link, +m: L.Link, +d: I.Items(), +e: I.Items(), +g: I.Ranks(), +v: L.Who, +u: Ro.Talk, +r: Rk.is.role(v), +n: {L.Who.is_same(L.Who.out{}, v) == False{} : Bool}, +a: Views(l, m, v), +b: Ev.Every(k => Tl.Same.at(d, l, e, m, v, k)), +o: Ev.Every(k => Tl.Older.at(l, m, L.Who.out{}, k)),
  +old: W.Spots(y => I.Local(m, e, g, I.X.none(), y)), h: Ps.Seat(l, d, v, u)) -> Ps.Seat(m, e, v, u):
  %Equal.sym(Bool, I.s.dead(m, v), I.s.dead(l, v), dead.eq(l, m, v, a)) : W.Unless(_, Te.Sat(m, e, v, u))
  Lt.unless.map(I.s.dead(l, v), Te.Sat(l, d, v, u), Te.Sat(m, e, v, u), x => sat(l, m, d, e, g, v, u, r, n, a, b, o, old, x), h)

# The link before the row
# -----------------------

def next.fields(l: L.Link, -ps: List<&2, L.Who>) -> K.P2({Sl.roles(L.Link.next(l, ps)) == Sl.roles(l) : Sl.Roles}, {I.asked(L.Link.next(l, ps)) == Nil{} : L.Us()}):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, {==}}

def four(l: L.Link, -ps: List<&2, L.Who>, -d: I.Items(), v: L.Who, -k: U32) -> {Ta.role4(d, L.Link.next(l, ps), v, k) == Ta.role4(d, l, v, k) : Ta.Four}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

type Sq2 is Data:
  Sq2{l: L.Link, ps: List<&2, L.Who>, d: I.Items(), e: I.Items(), m: L.Link, v: L.Who}

def same.know(q: Sq2) -> Data:
  match q:
    case Sq2{+l, +ps, +d, +e, +m, +v}:
      K.P2(Rk.is.role(v), Ev.Every(k => Sl.Same.at(d, L.Link.next(l, ps), e, m, v, k)))

def same.goal(q: Sq2, +k: U32) -> Data:
  match q:
    case Sq2{+l, _, +d, +e, +m, +v}:
      Tl.Same.at(d, l, e, m, v, k)

def same.each(+q: Sq2, +hs: same.know(q), +k: U32) -> same.goal(q, k):
  match q hs:
    case Sq2{+l, +ps, +d, +e, +m, L.Who.one{}} Tuple{_, +h}:
      Equal.trans(Ta.Four, Ta.role4(e, m, L.Who.one{}, k), Ta.role4(d, L.Link.next(l, ps), L.Who.one{}, k), Ta.role4(d, l, L.Who.one{}, k), Ev.out(j => Sl.Same.at(d, L.Link.next(l, ps), e, m, L.Who.one{}, j), h, k), four(l, ps, d, L.Who.one{}, k))
    case Sq2{+l, +ps, +d, +e, +m, L.Who.two{}} Tuple{_, +h}:
      Equal.trans(Ta.Four, Ta.role4(e, m, L.Who.two{}, k), Ta.role4(d, L.Link.next(l, ps), L.Who.two{}, k), Ta.role4(d, l, L.Who.two{}, k), Ev.out(j => Sl.Same.at(d, L.Link.next(l, ps), e, m, L.Who.two{}, j), h, k), four(l, ps, d, L.Who.two{}, k))
    case Sq2{+l, _, +d, +e, +m, L.Who.out{}} Tuple{r, _}:
      Empty.absurd(Tl.Same.at(d, l, e, m, L.Who.out{}, k), r)

type Oq is Data:
  Oq{l: L.Link, ps: List<&2, L.Who>, m: L.Link}

def older.know(q: Oq) -> Data:
  match q:
    case Oq{+l, +ps, +m}:
      Ev.Every(k => Sl.Older.at(L.Link.next(l, ps), m, k))

def older.goal(q: Oq, +k: U32) -> Data:
  match q:
    case Oq{+l, _, +m}:
      Tl.Older.at(l, m, L.Who.out{}, k)

def opn.next(l: L.Link, -ps: List<&2, L.Who>, -k: U32) -> {Tc.opn(L.Link.next(l, ps), k) == Tc.opn(l, k) : Maybe<&2, Tc.Opn>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def older.each(+q: Oq, +hs: older.know(q), +k: U32) -> older.goal(q, k):
  match q hs:
    case Oq{+l, +ps, +m} +h:
      %opn.next(l, ps, k) : W.Unless(I.c.from(m, k, L.Who.out{}), Tc.Few(Tc.Opn, Tc.opn(m, k), _))
      Ev.out(j => Sl.Older.at(L.Link.next(l, ps), m, j), h, k)

# The state after the row
# -----------------------

def Roles.main(a: Sl.Roles) -> Bool:
  match a:
    case Sl.Roles{x, _, _, _, _, _}:
      x

def Roles.ask(a: Sl.Roles) -> Maybe<&2, L.Body>:
  match a:
    case Sl.Roles{_, _, _, _, _, x}:
      x

def Roles.cap(a: Sl.Roles) -> Nat:
  match a:
    case Sl.Roles{_, x, _, _, _, _}:
      x

def waiting.if(b: Bool, -P: Data, -Q: Data, h: W.Unless(b, K.P2(P, Q))) -> W.Unless(b, Q):
  match b h:
    case True{} _:
      Unit{}
    case False{} Tuple{_, x}:
      x

def waiting(+l: L.Link, -d: I.Items(), -u: Ro.Talk, h: Ps.Seat(l, d, L.Who.one{}, u)) -> W.Waiting(l, L.Who.one{}, u):
  waiting.if(I.s.dead(l, L.Who.one{}), Ta.Talks(l, d, L.Who.one{}, u), {I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(L.Link.side(l, L.Who.one{})), W.wait(u), W.open(u), l) == True{} : Bool}, h)

def dead.main(+l: L.Link, +m: L.Link, +b: Bool, +a: Views(l, m, L.Who.one{}), h: Su.Fa(b && I.s.dead(l, L.Who.one{}))) -> Su.Fa(b && I.s.dead(m, L.Who.one{})):
  %Equal.sym(Bool, I.s.dead(m, L.Who.one{}), I.s.dead(l, L.Who.one{}), dead.eq(l, m, L.Who.one{}, a)) : Su.Fa(b && _)
  h

# what stays small. A row has no request, so there is none
def small(d: Ps.Dues, +l: L.Link, +m: L.Link, +n: Nat, +r: {Sl.roles(m) == Sl.roles(l) : Sl.Roles}, ea: {L.Link.ask(l) == None{} : Maybe<&2, L.Body>}, +hu: Ps.Le(Sz.Word.size(L.Side.user(L.Link.side(m, L.Who.one{}))), n), hf: Ps.Fits(Ps.Dues.all(d), n), h: Ps.Small(d, l)) -> Ps.Small(d, m):
  match d h:
    case Ps.Dues{Ro.Due{True{}, _, +long, _}, Ro.Due{True{}, _, _, +most}, _, +cap} Tuple{a, Tuple{_, Tuple{_, c}}}:
      Tuple{Equal.trans(Nat, L.Link.cap(m), L.Link.cap(l), cap, Equal.cong(Sl.Roles, Nat, z => Roles.cap(z), Sl.roles(m), Sl.roles(l), r), a), Tuple{K.le.trans(Sz.Word.size(L.Side.user(L.Link.side(m, L.Who.one{}))), n, long, hu, hf),
        Tuple{(%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), None{}, Equal.trans(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), None{}, Equal.cong(Sl.Roles, Maybe<&2, L.Body>, z => Roles.ask(z), Sl.roles(m), Sl.roles(l), r), ea)) : Ps.Le(Sz.Ask.size(_), most); K.le.of_zero(most)),
          (%Equal.sym(L.Wait, L.Side.wait(L.Link.side(m, L.Who.one{})), L.Side.wait(L.Link.side(l, L.Who.one{})), wait.eq(l, m, L.Who.one{}, views(l, m, L.Who.one{}, Unit{}, r))) : Ps.Le(List.length(&2, U32, I.Wait.names(_)), most); c)}}}
    case Ps.Dues{Ro.Due{True{}, _, _, _}, Ro.Due{False{}, _, _, _}, _, _} _:
      Unit{}
    case Ps.Dues{Ro.Due{False{}, _, _, _}, Ro.Due{_, _, _, _}, _, _} _:
      Unit{}

def asked.none(-l: L.Link, -a: Ro.Talk, -t: Ro.Talk, h: W.Asked(l, a, t)) -> {L.Link.ask(l) == None{} : Maybe<&2, L.Body>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def spots(+y: R.Fix, h: Sl.Stands(y)) -> W.Spots(z => I.Local(R.Fix.l0(y), R.Fix.d(y), R.Fix.g(y), I.X.none(), z)):
  match h:
    case Tuple{f, _}:
      Kp.stood.spots(y, R.Fix.l0(y), f)

# f: the state before the row, y: the one after it
def state(+f: R.Fix, +y: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +ps: List<&2, L.Who>, +em: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +ey: {R.Fix.main(y) == R.Fix.main(f) : Bool}, +ea: {L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, nd: Su.Fa(R.Fix.main(f) && I.s.dead(R.Fix.l0(f), L.Who.one{})),
  sa: Ps.Seat(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a), sb: Ps.Seat(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b), +ew: {W.wait(R.Fix.t(y)) == Ro.Wait.none{} : Ro.Wait}, es: {I.asked(R.Fix.l0(y)) == Nil{} : L.Us()}, +r: {Sl.roles(R.Fix.l0(y)) == Sl.roles(R.Fix.l0(f)) : Sl.Roles}, tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), +st: Sl.Stands(y),
  be: Sl.Beside(R.Fix.d(f), L.Link.next(R.Fix.l0(f), ps), R.Fix.d(y), R.Fix.l0(y)), wd: Sl.Words(y, a)) -> Ps.Mid(y, a, b):
  match be wd:
    case Tuple{_, Tuple{+s1, Tuple{+s2, +ol}}} Tuple{wa, ws}:
      +l = {R.Fix.l0(f) : L.Link}
      +m = {R.Fix.l0(y) : L.Link}
      +d = {R.Fix.d(f) : I.Items()}
      +e = {R.Fix.d(y) : I.Items()}
      +v1 = {views(l, m, L.Who.one{}, Unit{}, r) : Views(l, m, L.Who.one{})}
      +v2 = {views(l, m, L.Who.two{}, Unit{}, r) : Views(l, m, L.Who.two{})}
      +o = {Ev.in(~Oq, ~older.know, ~older.goal, ~older.each, Oq{l, ps, m}, ol) : Ev.Every(k => Tl.Older.at(l, m, L.Who.out{}, k))}
      +old = {spots(y, st) : W.Spots(z => I.Local(m, e, R.Fix.g(y), I.X.none(), z))}
      Tuple{Tuple{tk, Tuple{st, Tuple{Equal.trans(Bool, R.Fix.main(y), R.Fix.main(f), L.Link.main(m), ey, Equal.trans(Bool, R.Fix.main(f), L.Link.main(l), L.Link.main(m), em, Equal.sym(Bool, L.Link.main(m), L.Link.main(l), Equal.cong(Sl.Roles, Bool, z => Roles.main(z), Sl.roles(m), Sl.roles(l), r)))),
        Tuple{(%Equal.sym(Bool, R.Fix.main(y), R.Fix.main(f), ey) : Su.Fa(_ && I.s.dead(m, L.Who.one{})); dead.main(l, m, R.Fix.main(f), v1, nd)),
          Tuple{seat(l, m, d, e, R.Fix.g(y), L.Who.one{}, a, Unit{}, {==}, v1, Ev.in(~Sq2, ~same.know, ~same.goal, ~same.each, Sq2{l, ps, d, e, m, L.Who.one{}}, Tuple{Unit{}, s1}), o, old, sa),
            seat(l, m, d, e, R.Fix.g(y), L.Who.two{}, b, Unit{}, {==}, v2, Ev.in(~Sq2, ~same.know, ~same.goal, ~same.each, Sq2{l, ps, d, e, m, L.Who.two{}}, Tuple{Unit{}, s2}), o, old, sb)}}}}},
        Tuple{Tuple{ew, Tuple{es, ws}}, (%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), None{}, Equal.trans(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), None{}, Equal.cong(Sl.Roles, Maybe<&2, L.Body>, z => Roles.ask(z), Sl.roles(m), Sl.roles(l), r), ea)) : Ps.Owes(y, a, _); wa)}}

# The part
# --------

def Beside.roles(-d: I.Items(), -l: L.Link, -e: I.Items(), -m: L.Link, h: Sl.Beside(d, l, e, m)) -> {Sl.roles(m) == Sl.roles(l) : Sl.Roles}:
  match h:
    case Tuple{x, _}:
      x

type Row is Data:
  Row{n: Ps.Dues, ps: List<&2, L.Who>, u: Ro.Talk, k: Nat}

def Row.n(q: Row) -> Ps.Dues:
  match q:
    case Row{x, _, _, _}:
      x

def Row.ps(q: Row) -> List<&2, L.Who>:
  match q:
    case Row{_, x, _, _}:
      x

def Row.u(q: Row) -> Ro.Talk:
  match q:
    case Row{_, _, x, _}:
      x

def Row.k(q: Row) -> Nat:
  match q:
    case Row{_, _, _, x}:
      x

# x: the row with its names
def took(x: Ne.Says<T.Bytes()>, +f: R.Fix, +q: Row, +a: Ro.Talk, +b: Ro.Talk, +ew: {W.wait(Row.u(q)) == Ro.Wait.none{} : Ro.Wait}, +em: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +ea: {L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, nd: Su.Fa(R.Fix.main(f) && I.s.dead(R.Fix.l0(f), L.Who.one{})),
  sa: Ps.Seat(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a), sb: Ps.Seat(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b), +eu: {L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{})) == None{} : Maybe<&2, Ro.Say<L.Body>>}, hn: Named(x, Row.k(q)), hf: Ps.Fits(Ps.Dues.all(Row.n(q)), Row.k(q)), hs: Ps.Small(Row.n(q), R.Fix.l0(f)), kw: Pf.Worded(Sl.heap.of(x), Sl.said(x, L.Link.next(R.Fix.l0(f), Row.ps(q)))), h: Sl.Took(f, a, Row.u(q), L.Link.next(R.Fix.l0(f), Row.ps(q)), x)) ->
  Pp.Good(Pp.Env{R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), Row.n(q)}, Row.u(q), Sl.said(x, L.Link.next(R.Fix.l0(f), Row.ps(q))), Sl.heap.of(x), a, b):
  match x kw h:
    case Ne.Says{Ne.Heap{+names, +bs}, +ss} kw Tuple{+d, Tuple{+z, Tuple{+o, Tuple{tk, Tuple{+st, Tuple{+be, wd}}}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +p = {L.Link.next(l, Row.ps(q)) : L.Link}
      +m = {L.Link.says(ss, p) : L.Link}
      +y = {R.Fix{R.Fix.r(f), R.Fix.main(f), Row.u(q), m, L.Who.out{}, d, R.Fix.g(f), z, o, R.Fix.ns(f), names, bs} : R.Fix}
      +nx = {next.fields(l, Row.ps(q)) : K.P2({Sl.roles(p) == Sl.roles(l) : Sl.Roles}, {I.asked(p) == Nil{} : L.Us()})}
      +r = {Equal.trans(Sl.Roles, Sl.roles(m), Sl.roles(p), Sl.roles(l), Beside.roles(R.Fix.d(f), p, d, m, be), K.p2.fst({Sl.roles(p) == Sl.roles(l) : Sl.Roles}, {I.asked(p) == Nil{} : L.Us()}, nx)) : {Sl.roles(m) == Sl.roles(l) : Sl.Roles}}
      +i = {its(ss, p, Row.k(q), hn, Tuple{K.p2.snd({Sl.roles(p) == Sl.roles(l) : Sl.Roles}, {I.asked(p) == Nil{} : L.Us()}, nx),
        (%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(p, L.Who.one{})), None{}, Equal.trans(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(p, L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), None{}, Equal.cong(L.Side, Maybe<&2, Ro.Say<L.Body>>, z1 => L.Side.user(z1), L.Link.side(p, L.Who.one{}), L.Link.side(l, L.Who.one{}), Sy.next.side(l, Row.ps(q), L.Who.one{})), eu)) : Ps.Le(Sz.Word.size(_), Row.k(q)); K.le.of_zero(Row.k(q)))}) : Its(m, Row.k(q))}
      +ia = {K.p2.fst({I.asked(m) == Nil{} : L.Us()}, Ps.Le(Sz.Word.size(L.Side.user(L.Link.side(m, L.Who.one{}))), Row.k(q)), i) : {I.asked(m) == Nil{} : L.Us()}}
      +iu = {K.p2.snd({I.asked(m) == Nil{} : L.Us()}, Ps.Le(Sz.Word.size(L.Side.user(L.Link.side(m, L.Who.one{}))), Row.k(q)), i) : Ps.Le(Sz.Word.size(L.Side.user(L.Link.side(m, L.Who.one{}))), Row.k(q))}
      Tuple{d, Tuple{R.Fix.g(f), Tuple{z, Tuple{o, Tuple{state(f, y, a, b, Row.ps(q), em, {==}, ea, nd, sa, sb, ew, ia, r, tk, st, be, wd), Tuple{small(Row.n(q), l, m, Row.k(q), r, ea, iu, hf, hs), kw}}}}}}

# the supply after the row is not full
def no.full(x: Ne.Says<T.Bytes()>, +l: L.Link, h: Sr.Ends(x, l)) -> Pf.NoFull(x):
  match x h:
    case Ne.Says{Ne.Heap{_, _}, _} Tuple{a, _}:
      a

def hears(+f: R.Fix, +n: Ps.Dues, +a: Ro.Talk, +b: Ro.Talk, +ss: List<&2, Ro.Say<T.Bytes()>>, +ps: List<&2, L.Who>, +u: Ro.Talk, +cs: List<&2, Ro.Claim>, h: Ps.Start(f, a, b), hs: Ps.Small(n, R.Fix.l0(f)), +hv: Su.Free(~T.Bytes(), R.Fix.names(f), R.Fix.b(f)), +e: {Ro.Says.hear(ss, R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f)) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, hc: Ro.Claims.hold(R.Fix.r(f), cs), hf: Ps.Fits(Ps.Dues.all(n), Ro.size(Ro.Says.bytes(ss))),
  +room: Sr.Ends(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Sl.heap(f), Nil{}}), L.Link.next(R.Fix.l0(f), ps))) ->
  Pp.Good(Pp.Env{R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), n}, u, Sl.said(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Sl.heap(f), Nil{}}), L.Link.next(R.Fix.l0(f), ps)), Sl.heap.of(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Sl.heap(f), Nil{}})), a, b):
  match h:
    case Tuple{Tuple{tk, Tuple{+st, Tuple{+em, Tuple{+nd, Tuple{+sa, sb}}}}}, Tuple{+eu, +wa}}:
      +l = {R.Fix.l0(f) : L.Link}
      +k = {Ro.size(Ro.Says.bytes(ss)) : Nat}
      took(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Sl.heap(f), Nil{}}), f, Row{n, ps, u, k}, a, b, none(Ro.Says.hear(ss, R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f)), u, cs, e, over(ss, R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f))), em, asked.none(l, a, R.Fix.t(f), wa), nd, sa, sb, eu,
        names.low(ss, Ne.Says{Sl.heap(f), Nil{}}, k, shorts(ss, k, K.le.refl(k)), Unit{}), hf, hs,
        Pf.hear(ss, R.Fix.names(f), R.Fix.b(f), L.Link.next(l, ps), Equal.trans(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(L.Link.next(l, ps), L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), None{}, Equal.cong(L.Side, Maybe<&2, Ro.Say<L.Body>>, z => L.Side.user(z), L.Link.side(L.Link.next(l, ps), L.Who.one{}), L.Link.side(l, L.Who.one{}), Sy.next.side(l, ps, L.Who.one{})), eu), hv,
          no.full(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Sl.heap(f), Nil{}}), L.Link.next(l, ps), room)),
        Sy.says(Unit{})(f)(a)(ss)(ps)(u)(cs)(em)(st)(waiting(l, R.Fix.d(f), a, sa))(Tuple{wa, (%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(l, L.Who.one{})), None{}, eu) : Ln.Speaks(Sl.first(f, a), _); Unit{})})(eu)(nd)(tk)(e)(hc)(Sr.room(ss, R.Fix.names(f), R.Fix.b(f), L.Link.next(l, ps), room)))

def ends.swap(a: Bool, b: Bool, h: {(a || b) == False{} : Bool}) -> K.P2({b == False{} : Bool}, {a == False{} : Bool}):
  match a:
    case False{}:
      Tuple{h, {==}}
    case True{}:
      K.ft(K.P2({b == False{} : Bool}, {True{} == False{} : Bool}), h)

def ends(+l: L.Link, x: Ne.Says<T.Bytes()>, h: Pp.Free(Sl.said(x, l), Sl.heap.of(x))) -> Sr.Ends(x, l):
  match x:
    case Ne.Says{Ne.Heap{+names, +bs}, +ss}:
      ends.swap(L.Link.is_full(L.Link.says(ss, l)), L.Supply.is_full(names), h)

def hear.of(e: Pp.Env, +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, +ss: List<&2, Ro.Say<T.Bytes()>>, +ps: List<&2, L.Who>, +u: Ro.Talk, +cs: List<&2, Ro.Claim>, k: Pp.Begin(e, t, l, h, a, b), +he: {Ro.Says.hear(ss, Pp.Env.main(e), Pp.Env.ns(e), t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, hc: Ro.Claims.hold(Pp.Env.r(e), cs), hf: Ps.Fits(Pp.Env.all(e), Ro.size(Ro.Says.bytes(ss))),
  room: Pp.Free(Sl.said(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{h, Nil{}}), L.Link.next(l, ps)), Sl.heap.of(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{h, Nil{}})))) ->
  Pp.Good(e, u, Sl.said(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{h, Nil{}}), L.Link.next(l, ps)), Sl.heap.of(Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{h, Nil{}})), a, b):
  match e h k:
    case Pp.Env{+r, +main, +ns, +n} Ne.Heap{+names, +bs} Tuple{+d, Tuple{+g, Tuple{+z, Tuple{+o, Tuple{Tuple{Tuple{x1, Tuple{Tuple{x2, Tuple{x3, Tuple{Tuple{+hv, x4}, x5}}}, x6}}, x7}, Tuple{y, _}}}}}}:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs} : R.Fix}
      hears(f, n, a, b, ss, ps, u, cs, Tuple{Tuple{x1, Tuple{Tuple{x2, Tuple{x3, Tuple{Tuple{hv, x4}, x5}}}, x6}}, x7}, y, hv, he, hc, hf, ends(L.Link.next(l, ps), Ne.Says.name(~T.Bytes(), ~Ro.size, ss, Ne.Says{Ne.Heap{names, bs}, Nil{}}), room))

# LAW
def hear() -> Pp.Hear(Unit{}):
  +e => +t => +l => +h => +a => +b => +ss => +ps => +u => +cs => k => he => hc => hf => room => hear.of(e, t, l, h, a, b, ss, ps, u, cs, k, he, hc, hf, room)
