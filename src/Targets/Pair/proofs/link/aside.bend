# What the roles and the user see of a step of the outside
# ========================================================
#
# aside: all that the law of the outside says of the roles, but for their tables. When it stays, the roles stay as they are, and main hears the same word.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./traces.bend as Tc
import ./look.bend as Lo
import ./release_run.bend as Rn
import ./firm.bend as Fm
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./rows.bend as R
import ./line.bend as Ln
import ./says_law.bend as Sl

type Aside is Data:
  Aside{main: Bool, cap: Nat, slots: U32, one: Tc.CalmSide, two: Tc.CalmSide, ask: Maybe<&2, L.Body>}

def aside(l: L.Link) -> Aside:
  match l:
    case L.Link{main, cap, slots, _, _, _, one, two, _, _, ask, _, _, _}:
      Aside{main, cap, slots, R.less(Tc.calm.side(one)), R.less(Tc.calm.side(two)), ask}

def Near(-l: L.Link, -m: L.Link) -> Data:
  {aside(m) == aside(l) : Aside}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: Near(l, m), b: Near(m, n)) -> Near(l, n):
  Equal.trans(Aside, aside(n), aside(m), aside(l), b, a)

# Where it comes from
# -------------------

def of.hush(h: Rn.Hush) -> Aside:
  match h:
    case Rn.Hush{main, cap, slots, _, _, one, two, _, _, ask, _}:
      Aside{main, cap, slots, R.less(Tc.calm.side(one)), R.less(Tc.calm.side(two)), ask}

def hush.is(l: L.Link) -> {of.hush(Rn.hush(l)) == aside(l) : Aside}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _}:
      {==}

def hush(+l: L.Link, +m: L.Link, e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}) -> Near(l, m):
  %hush.is(m) : {_ == aside(l) : Aside}
  %hush.is(l) : {of.hush(Rn.hush(m)) == _ : Aside}
  Equal.cong(Rn.Hush, Aside, z => of.hush(z), Rn.hush(m), Rn.hush(l), e)

def of.calm(h: Tc.Calm) -> Aside:
  match h:
    case Tc.Calm{main, cap, slots, _, one, two, _, _, ask, _, _}:
      Aside{main, cap, slots, R.less(one), R.less(two), ask}

def calm.is(l: L.Link) -> {of.calm(Tc.calm(l)) == aside(l) : Aside}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def calm(+l: L.Link, +m: L.Link, e: {Tc.calm(m) == Tc.calm(l) : Tc.Calm}) -> Near(l, m):
  %calm.is(m) : {_ == aside(l) : Aside}
  %calm.is(l) : {of.calm(Tc.calm(m)) == _ : Aside}
  Equal.cong(Tc.Calm, Aside, z => of.calm(z), Tc.calm(m), Tc.calm(l), e)

def of.still(s: Fm.Still) -> Tc.CalmSide:
  match s:
    case Fm.Still{view, keys, _, wait, awaits, _, user, runs, is_dead}:
      Tc.CalmSide{view, keys, wait, awaits, Nil{}, user, runs, is_dead}

def of.firm(h: Fm.Firm) -> Aside:
  match h:
    case Fm.Firm{main, cap, slots, _, _, one, two, _, ask, _, _, _}:
      Aside{main, cap, slots, of.still(one), of.still(two), ask}

def firm.is(l: L.Link) -> {of.firm(Fm.firm(l)) == aside(l) : Aside}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _}:
      {==}

def firm(+l: L.Link, +m: L.Link, e: Fm.Same(l, m)) -> Near(l, m):
  %firm.is(m) : {_ == aside(l) : Aside}
  %firm.is(l) : {of.firm(Fm.firm(m)) == _ : Aside}
  Equal.cong(Fm.Firm, Aside, z => of.firm(z), Fm.firm(m), Fm.firm(l), e)

def set.out(l: L.Link, -s: L.Side) -> Near(l, L.Link.set(l, L.Who.out{}, s)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def shapes(l: L.Link, -t: L.Dict(L.Shape)) -> Near(l, L.Link.with_shapes(l, t)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# What it says
# ------------

def Aside.roles(a: Aside) -> Sl.Roles:
  match a:
    case Aside{main, cap, slots, one, two, ask}:
      Sl.Roles{main, cap, slots, Sl.plain(one), Sl.plain(two), ask}

def roles.is(l: L.Link) -> {Aside.roles(aside(l)) == Sl.roles(l) : Sl.Roles}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _}:
      {==}

def roles(+l: L.Link, +m: L.Link, e: Near(l, m)) -> {Sl.roles(m) == Sl.roles(l) : Sl.Roles}:
  %roles.is(m) : {_ == Sl.roles(l) : Sl.Roles}
  %roles.is(l) : {Aside.roles(aside(m)) == _ : Sl.Roles}
  Equal.cong(Aside, Sl.Roles, z => Aside.roles(z), aside(m), aside(l), e)

def Aside.user(a: Aside) -> Maybe<&2, Ro.Say<L.Body>>:
  match a:
    case Aside{_, _, _, Tc.CalmSide{_, _, _, _, _, user, _, _}, _, _}:
      user

def user.is(l: L.Link) -> {Aside.user(aside(l)) == L.Side.user(L.Link.side(l, L.Who.one{})) : Maybe<&2, Ro.Say<L.Body>>}:
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      {==}

def user(+l: L.Link, +m: L.Link, e: Near(l, m)) -> {L.Side.user(L.Link.side(m, L.Who.one{})) == L.Side.user(L.Link.side(l, L.Who.one{})) : Maybe<&2, Ro.Say<L.Body>>}:
  %user.is(m) : {_ == L.Side.user(L.Link.side(l, L.Who.one{})) : Maybe<&2, Ro.Say<L.Body>>}
  %user.is(l) : {Aside.user(aside(m)) == _ : Maybe<&2, Ro.Say<L.Body>>}
  Equal.cong(Aside, Maybe<&2, Ro.Say<L.Body>>, z => Aside.user(z), aside(m), aside(l), e)

def AskedBy(a: Aside, -x: Ro.Talk, -t: Ro.Talk) -> Data:
  match a:
    case Aside{_, _, _, Tc.CalmSide{_, _, wait, _, _, +user, runs, _}, _, ask}:
      K.P2({Tt.same(I.is_user(wait) && Bool.not(runs) && Bool.not(Maybe.is_some(&2, Ro.Say<L.Body>, user)), I.Wait.is_asking(W.wait(t))) && Tt.so(I.Wait.is_asking(W.wait(t)), Tt.same(I.Wait.is_begin(W.wait(x)), I.Wait.is_begin(W.wait(t)))) == True{} : Bool},
        K.P2({W.asked(x) == W.asked(t) : List<&2, I.Bs()>}, K.P2({ask == None{} : Maybe<&2, L.Body>}, W.Rests(Maybe.is_some(&2, Ro.Say<L.Body>, user) && Bool.not(I.Wait.is_begin(W.wait(x))), W.rest(x), W.rest(t)))))

def asked.to(l: L.Link, -x: Ro.Talk, -t: Ro.Talk, h: W.Asked(l, x, t)) -> AskedBy(aside(l), x, t):
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      h

def asked.from(l: L.Link, -x: Ro.Talk, -t: Ro.Talk, h: AskedBy(aside(l), x, t)) -> W.Asked(l, x, t):
  match l:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _}:
      h

def asked(+l: L.Link, +m: L.Link, -x: Ro.Talk, -t: Ro.Talk, e: Near(l, m), h: W.Asked(l, x, t)) -> W.Asked(m, x, t):
  asked.from(m, x, t, (%Equal.sym(Aside, aside(m), aside(l), e) : AskedBy(_, x, t); asked.to(l, x, t, h)))

# the talk of the outside waits as before, for the same
def Like(-t: Ro.Talk, -u: Ro.Talk) -> Data:
  K.P2({W.wait(u) == W.wait(t) : Ro.Wait}, K.P2({W.asked(u) == W.asked(t) : List<&2, I.Bs()>}, {W.rest(u) == W.rest(t) : List<&2, I.Bs()>}))

def like(-l: L.Link, -x: Ro.Talk, -t: Ro.Talk, -u: Ro.Talk, e: Like(t, u), h: W.Asked(l, x, t)) -> W.Asked(l, x, u):
  match e h:
    case Tuple{+e1, Tuple{e2, e3}} Tuple{a, Tuple{b, Tuple{c, f}}}:
      Tuple{(%Equal.sym(Ro.Wait, W.wait(u), W.wait(t), e1) : {I.is.asked(l, W.wait(x), _) == True{} : Bool}; a),
        Tuple{(%Equal.sym(List<&2, I.Bs()>, W.asked(u), W.asked(t), e2) : {W.asked(x) == _ : List<&2, I.Bs()>}; b),
          Tuple{c, (%Equal.sym(List<&2, I.Bs()>, W.rest(u), W.rest(t), e3) : W.Rests(I.s.word(l, L.Who.one{}) && Bool.not(I.Wait.is_begin(W.wait(x))), W.rest(x), _); f)}}}

# The word
# --------

# the word m has the same bytes in the heap b2
def Same.word(m: Maybe<&2, Ro.Say<L.Body>>, +b: L.Dict(T.Bytes()), +b2: L.Dict(T.Bytes())) -> Data:
  match m:
    case Some{Ro.Say.begin{L.Body{+n, _}}}:
      {Tr.Tree.get(~T.Bytes(), b2, n) == Tr.Tree.get(~T.Bytes(), b, n) : Maybe<&2, T.Bytes()>}
    case Some{Ro.Say.response{L.Body{+n, _}}}:
      {Tr.Tree.get(~T.Bytes(), b2, n) == Tr.Tree.get(~T.Bytes(), b, n) : Maybe<&2, T.Bytes()>}
    case _:
      Unit

def fix(+r: Ro.Run, +main: Bool, +a: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes())) -> R.Fix:
  R.Fix{r, main, a, l, L.Who.one{}, d, g, h, o, ns, names, b}

def bytes(m: Maybe<&2, T.Bytes()>) -> T.Bytes():
  Maybe.default(&2, T.Bytes(), m, Nil{})

def speaks(m: Maybe<&2, Ro.Say<L.Body>>, +r: Ro.Run, +main: Bool, +a: Ro.Talk, +l: L.Link, +d: I.Items(), +h: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +b: L.Dict(T.Bytes()), +g: I.Ranks(), +ns: Bo.Names, +l2: L.Link, +d2: I.Items(), +h2: I.Ranks(), +o2: I.Ranks(), +names2: L.Supply, +b2: L.Dict(T.Bytes()),
  e: Same.word(m, b, b2), s: Ln.Speaks(fix(r, main, a, l, d, g, h, o, ns, names, b), m)) -> Ln.Speaks(fix(r, main, a, l2, d2, g, h2, o2, ns, names2, b2), m):
  match m e s:
    case None{} _ _:
      Unit{}
    case Some{Ro.Say.begin{L.Body{+n, _}}} e1 Tuple{x, Tuple{y, z}}:
      Tuple{x, Tuple{y, (%Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), b2, n), Tr.Tree.get(~T.Bytes(), b, n), e1) : {bytes(_) == Ln.Inp(r) : T.Bytes()}; z)}}
    case Some{Ro.Say.response{L.Body{+n, _}}} e1 Tuple{x, Tuple{y, z}}:
      Tuple{x, Tuple{y, (%Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), b2, n), Tr.Tree.get(~T.Bytes(), b, n), e1) : {W.rest(a) == Con{bytes(_), Ln.after(W.rest(a))} : List<&2, I.Bs()>}; z)}}
    case Some{Ro.Say.submit{_, _}} _ x:
      x
    case Some{Ro.Say.cancel{_}} _ x:
      x
    case Some{Ro.Say.local{_}} _ x:
      x
    case Some{Ro.Say.value{_, _}} _ x:
      x
    case Some{Ro.Say.evict{_}} _ x:
      x
    case Some{Ro.Say.welcome{_}} _ x:
      x

def word.self(m: Maybe<&2, Ro.Say<L.Body>>, -b: L.Dict(T.Bytes())) -> Same.word(m, b, b):
  match m:
    case Some{Ro.Say.begin{L.Body{_, _}}}:
      {==}
    case Some{Ro.Say.response{L.Body{_, _}}}:
      {==}
    case Some{Ro.Say.submit{_, _}}:
      Unit{}
    case Some{Ro.Say.cancel{_}}:
      Unit{}
    case Some{Ro.Say.local{_}}:
      Unit{}
    case Some{Ro.Say.value{_, _}}:
      Unit{}
    case Some{Ro.Say.evict{_}}:
      Unit{}
    case Some{Ro.Say.welcome{_}}:
      Unit{}
    case None{}:
      Unit{}

# the outside with the talk t
def at(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes())) -> R.Fix:
  R.Fix{r, main, t, l, L.Who.out{}, d, g, h, o, ns, names, b}

# LAW: main waits for the same word
def words(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk,
  +u: Ro.Talk, +l2: L.Link, +d2: I.Items(), +h2: I.Ranks(), +o2: I.Ranks(), +names2: L.Supply, +b2: L.Dict(T.Bytes()), +e: Near(l, l2), k: Like(t, u), w: Same.word(L.Side.user(L.Link.side(l, L.Who.one{})), b, b2), h0: Sl.Words(at(r, main, t, l, d, g, h, o, ns, names, b), a)) -> Sl.Words(at(r, main, u, l2, d2, g, h2, o2, ns, names2, b2), a):
  match h0:
    case Tuple{x, y}:
      Tuple{like(l2, a, t, u, k, asked(l, l2, a, t, e, x)), (%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(l2, L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), user(l, l2, e)) : Ln.Speaks(fix(r, main, a, l2, d2, g, h2, o2, ns, names2, b2), _);
        speaks(L.Side.user(L.Link.side(l, L.Who.one{})), r, main, a, l, d, h, o, names, b, g, ns, l2, d2, h2, o2, names2, b2, w, y))}

# Beside
# ------

def of.out(x: Tc.Opn) -> Bool:
  match x:
    case Tc.Opn{_, w, _, _, _}:
      L.Who.is_same(w, L.Who.out{})

def from.is(m: Maybe<&2, L.Call>, -x: Tc.Opn, h: {I.by(L.Call, Tc.Opn, m, Tc.Call.opn) == Some{x} : Maybe<&2, Tc.Opn>}) -> {I.there(L.Call, m, z => L.Who.is_same(L.Call.from(z), L.Who.out{})) == of.out(x) : Bool}:
  match m:
    case Some{L.Call{+n, +w, +t, +u, +r, True{}, _, _, _, _}}:
      %K.some.inj(Tc.Opn, Tc.Opn{n, w, t, u, r}, x, h) : {L.Who.is_same(w, L.Who.out{}) == of.out(_) : Bool}
      {==}
    case Some{L.Call{_, +w, _, _, _, False{}, _, _, _, _}}:
      K.none.some(Tc.Opn, {L.Who.is_same(w, L.Who.out{}) == of.out(x) : Bool}, x, h)
    case None{}:
      K.none.some(Tc.Opn, {False{} == of.out(x) : Bool}, x, h)

def older.if(b: Bool, c: Bool, n: Maybe<&2, Tc.Opn>, -m: Maybe<&2, Tc.Opn>, -o: Maybe<&2, Tc.Opn>, hb: @+x: Tc.Opn -> {n == Some{x} : Maybe<&2, Tc.Opn>} -> {b == of.out(x) : Bool}, hc: @+x: Tc.Opn -> {m == Some{x} : Maybe<&2, Tc.Opn>} -> {c == of.out(x) : Bool},
  f: W.Unless(c, Tc.Few(Tc.Opn, m, o)), g: W.Unless(b, Tc.Few(Tc.Opn, n, m))) -> W.Unless(b, Tc.Few(Tc.Opn, n, o)):
  match b c n:
    case True{} _ _:
      Unit{}
    case False{} False{} Some{x}:
      Tc.few.then(Tc.Opn, Some{x}, m, o, g, f)
    case False{} False{} None{}:
      Unit{}
    case False{} True{} None{}:
      Unit{}
    case False{} True{} Some{+x}:
      K.ft(Tc.Few(Tc.Opn, Some{x}, o), Equal.trans(Bool, True{}, of.out(x), False{}, hc(x)(g), Equal.sym(Bool, False{}, of.out(x), hb(x)({==}))))

type Trio is Data:
  Trio{l: L.Link, m: L.Link, n: L.Link}

def older.know(q: Trio) -> Data:
  match q:
    case Trio{l, m, n}:
      K.P2(Ev.Every(k => Sl.Older.at(l, m, k)), Ev.Every(k => Sl.Older.at(m, n, k)))

def older.goal(q: Trio, +k: U32) -> Data:
  match q:
    case Trio{l, _, +n}:
      Sl.Older.at(l, n, k)

def older.each(+q: Trio, +h: older.know(q), +k: U32) -> older.goal(q, k):
  match q h:
    case Trio{+l, +m, +n} Tuple{+a, +b}:
      older.if(I.c.from(n, k, L.Who.out{}), I.c.from(m, k, L.Who.out{}), Tc.opn(n, k), Tc.opn(m, k), Tc.opn(l, k), +x => e => from.is(I.call(n, k), x, e), +x => e => from.is(I.call(m, k), x, e), Ev.out(j => Sl.Older.at(l, m, j), a, k), Ev.out(j => Sl.Older.at(m, n, j), b, k))

type Pairs is Data:
  Pairs{d: I.Items(), l: L.Link, e: I.Items(), m: L.Link, f: I.Items(), n: L.Link, w: L.Who}

def same.know(q: Pairs) -> Data:
  match q:
    case Pairs{d, l, e, m, f, n, w}:
      K.P2(Ev.Every(k => Sl.Same.at(d, l, e, m, w, k)), Ev.Every(k => Sl.Same.at(e, m, f, n, w, k)))

def same.goal(q: Pairs, +k: U32) -> Data:
  match q:
    case Pairs{d, l, _, _, f, n, w}:
      Sl.Same.at(d, l, f, n, w, k)

def same.each(+q: Pairs, +h: same.know(q), +k: U32) -> same.goal(q, k):
  match q h:
    case Pairs{+d, +l, +e, +m, +f, +n, +w} Tuple{+a, +b}:
      Equal.trans(Ta.Four, Ta.role4(f, n, w, k), Ta.role4(e, m, w, k), Ta.role4(d, l, w, k), Ev.out(j => Sl.Same.at(e, m, f, n, w, j), b, k), Ev.out(j => Sl.Same.at(d, l, e, m, w, j), a, k))

# LAW: two steps are one
def beside.then(+d: I.Items(), +l: L.Link, +e: I.Items(), +m: L.Link, +f: I.Items(), +n: L.Link, a: Sl.Beside(d, l, e, m), b: Sl.Beside(e, m, f, n)) -> Sl.Beside(d, l, f, n):
  match a b:
    case Tuple{a1, Tuple{a2, Tuple{a3, a4}}} Tuple{b1, Tuple{b2, Tuple{b3, b4}}}:
      Tuple{Equal.trans(Sl.Roles, Sl.roles(n), Sl.roles(m), Sl.roles(l), b1, a1), Tuple{Ev.in(~Pairs, ~same.know, ~same.goal, ~same.each, Pairs{d, l, e, m, f, n, L.Who.one{}}, Tuple{a2, b2}),
        Tuple{Ev.in(~Pairs, ~same.know, ~same.goal, ~same.each, Pairs{d, l, e, m, f, n, L.Who.two{}}, Tuple{a3, b3}), Ev.in(~Trio, ~older.know, ~older.goal, ~older.each, Trio{l, m, n}, Tuple{a4, b4})}}}

# nothing new is open
def few.know(q: Trio) -> Data:
  match q:
    case Trio{l, m, _}:
      Ev.Every(k => Tc.Few(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k)))

def few.goal(q: Trio, +k: U32) -> Data:
  match q:
    case Trio{l, +m, _}:
      Sl.Older.at(l, m, k)

def unless(b: Bool, -P: Data, h: P) -> W.Unless(b, P):
  match b:
    case True{}:
      Unit{}
    case False{}:
      h

def few.each(+q: Trio, +h: few.know(q), +k: U32) -> few.goal(q, k):
  match q:
    case Trio{+l, +m, _}:
      unless(I.c.from(m, k, L.Who.out{}), Tc.Few(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k)), Ev.out(j => Tc.Few(Tc.Opn, Tc.opn(m, j), Tc.opn(l, j)), h, k))

def older.few(+l: L.Link, +m: L.Link, +h: Ev.Every(k => Tc.Few(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k)))) -> Ev.Every(k => Sl.Older.at(l, m, k)):
  Ev.in(~Trio, ~few.know, ~few.goal, ~few.each, Trio{l, m, m}, h)

def calls.know(q: Trio) -> Data:
  match q:
    case Trio{l, m, _}:
      {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}

def calls.goal(q: Trio, +k: U32) -> Data:
  match q:
    case Trio{l, m, _}:
      Tc.Few(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k))

def calls.each(+q: Trio, +h: calls.know(q), +k: U32) -> calls.goal(q, k):
  match q:
    case Trio{+l, +m, _}:
      Tc.few.eq(Tc.Opn, Tc.opn(m, k), Tc.opn(l, k), Tc.ask.to(Tc.Opn, l, m, k, Tc.Call.opn, h))

def older.calls(+l: L.Link, +m: L.Link, +h: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}) -> Ev.Every(k => Sl.Older.at(l, m, k)):
  older.few(l, m, Ev.in(~Trio, ~calls.know, ~calls.goal, ~calls.each, Trio{l, m, m}, h))

def none.know(q: Pairs) -> Data:
  Unit

def none.goal(q: Pairs, +k: U32) -> Data:
  match q:
    case Pairs{d, l, _, _, _, _, w}:
      Sl.Same.at(d, l, d, l, w, k)

def none.each(+q: Pairs, +h: Unit, +k: U32) -> none.goal(q, k):
  match q:
    case Pairs{+d, +l, _, _, _, _, +w}:
      {==}

# LAW: no step
def beside.self(+d: I.Items(), +l: L.Link) -> Sl.Beside(d, l, d, l):
  Tuple{{==}, Tuple{Ev.in(~Pairs, ~none.know, ~none.goal, ~none.each, Pairs{d, l, d, l, d, l, L.Who.one{}}, Unit{}), Tuple{Ev.in(~Pairs, ~none.know, ~none.goal, ~none.each, Pairs{d, l, d, l, d, l, L.Who.two{}}, Unit{}), older.calls(l, l, {==})}}}
