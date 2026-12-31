# LAW: the message of a role keeps the state of the pair
# ======================================================
#
# Told of pair_parts.bend: a right message of a role that was taken in leaves the pair in a right state, with the talk of that role after its message.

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
import ./free.bend as Fr
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./rows.bend as R
import ./line.bend as Ln
import ./row_start.bend as Rw
import ./row_cancel.bend as Rc
import ./supply.bend as Su
import ./notes.bend as Nn
import ./aside.bend as As
import ./roles.bend as Rk
import ./says_law.bend as Sl
import ./told_law.bend as Tl
import ./told_names.bend as Na
import ./told_seat.bend as Se
import ./told_stand.bend as Sd
import ./told_small.bend as Sm
import ./told.bend as To
import ./told_any.bend as An
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Say() -> Data:
  Maybe<&2, Ro.Say<L.Body>>

# After the message
# -----------------

# the pair after it
def then(+f: R.Fix, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +b: L.Dict(T.Bytes())) -> R.Fix:
  R.Fix{R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), m, L.Who.out{}, d, g, h, o, R.Fix.ns(f), names, b}

# all that one needs of the message, with y the state of w after it
def Moved(+f: R.Fix, +w: L.Who, +m: L.Link, +d: I.Items(), +b: L.Dict(T.Bytes())) -> Data:
  Tl.Beside.of(w, R.Fix.d(f), R.Fix.l0(f), R.Fix.b(f), d, m, b)

def moved.aside(+f: R.Fix, +w: L.Who, -m: L.Link, -d: I.Items(), -b: L.Dict(T.Bytes()), h: Moved(f, w, m, d, b)) -> Se.Aside(R.Fix.l0(f), m, w):
  match h:
    case Tuple{a, _}:
      a

def moved.same(+f: R.Fix, +w: L.Who, +m: L.Link, +d: I.Items(), -b: L.Dict(T.Bytes()), +v: L.Who, +e: {L.Who.is_same(w, v) == False{} : Bool}, h: Moved(f, w, m, d, b)) -> Ev.Every(k => Tl.Same.at(R.Fix.d(f), R.Fix.l0(f), d, m, v, k)):
  match h:
    case Tuple{_, Tuple{a, _}}:
      Se.same.of(R.Fix.l0(f), m, R.Fix.d(f), d, w, v, e, a)

def moved.older(-f: R.Fix, -w: L.Who, -m: L.Link, -d: I.Items(), -b: L.Dict(T.Bytes()), h: Moved(f, w, m, d, b)) -> Ev.Every(k => Tl.Older.at(R.Fix.l0(f), m, w, k)):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def moved.bytes(-f: R.Fix, -w: L.Who, -m: L.Link, -d: I.Items(), -b: L.Dict(T.Bytes()), h: Moved(f, w, m, d, b)) -> Ev.Every(n => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n), Tr.Tree.get(~T.Bytes(), b, n))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, a}}}:
      a

def moved.views(+f: R.Fix, +w: L.Who, +m: L.Link, -d: I.Items(), -b: L.Dict(T.Bytes()), +v: L.Who, +e: {L.Who.is_same(w, v) == False{} : Bool}, h: Moved(f, w, m, d, b)) -> Se.Views(R.Fix.l0(f), m, v):
  Se.views(R.Fix.l0(f), m, w, v, e, moved.aside(f, w, m, d, b, h))

def awake.same(+l: L.Link, +m: L.Link, +v: L.Who, +a: Se.Views(l, m, v), +h: R.Awake(l, v)) -> R.Awake(m, v):
  Sd.idle.of(L.Link.side(m, v), Equal.trans(Bool, I.s.runs(m, v), I.s.runs(l, v), False{}, Se.runs.eq(l, m, v, a), Sd.awake.runs(l, v, h)), Equal.trans(Bool, I.s.dead(m, v), I.s.dead(l, v), False{}, Se.dead.eq(l, m, v, a), Sd.awake.dead(l, v, h)))

def out.talks(+l: L.Link, +m: L.Link, +d: I.Items(), +e: I.Items(), +t: Ro.Talk, +b: Ev.Every(k => Tl.Same.at(d, l, e, m, L.Who.out{}, k)), h: Sl.Talks(l, d, t)) -> Sl.Talks(m, e, t):
  match h:
    case Tuple{+a, o}:
      Tuple{Se.talk(l, m, d, e, L.Who.out{}, t, b, a), o}

# the state of the outside after it
def stands(+f: R.Fix, +w: L.Who, +mn: Bool, +u: Ro.Talk, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +b: L.Dict(T.Bytes()), +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}, +mv: Moved(f, w, m, d, b),
  st: Tl.Stands(R.Fix{R.Fix.r(f), mn, u, m, w, d, g, h, o, R.Fix.ns(f), names, b}), old: Sl.Stands(f)) -> Sl.Stands(then(f, m, d, g, h, o, names, b)):
  match st old:
    case Tuple{fl, Tuple{bl, Tuple{Tuple{fr, sz}, _}}} Tuple{_, Tuple{_, Tuple{_, Tuple{ta, aw}}}}:
      Tuple{fl, Tuple{bl, Tuple{Tuple{fr, Sd.to.sizes(h, b, sz)}, Tuple{out.talks(R.Fix.l0(f), m, R.Fix.d(f), d, R.Fix.t(f), moved.same(f, w, m, d, b, L.Who.out{}, e, mv), ta),
        awake.same(R.Fix.l0(f), m, L.Who.out{}, moved.views(f, w, m, d, b, L.Who.out{}, e, mv), aw)}}}}

def spots(+f: R.Fix, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +b: L.Dict(T.Bytes()), s: Sl.Stands(then(f, m, d, g, h, o, names, b))) -> W.Spots(y => I.Local(m, d, g, I.X.none(), y)):
  match s:
    case Tuple{fl, _}:
      Fr.fine.spots(m, Rw.base(then(f, m, d, g, h, o, names, b)), Nil{}, 0n, 0n, fl)

# the other role
def other(+f: R.Fix, +w: L.Who, +v: L.Who, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +b: L.Dict(T.Bytes()), +u: Ro.Talk, +r: Rk.is.role(v), +e: {L.Who.is_same(w, v) == False{} : Bool}, +mv: Moved(f, w, m, d, b),
  s: Sl.Stands(then(f, m, d, g, h, o, names, b)), old: Ps.Seat(R.Fix.l0(f), R.Fix.d(f), v, u)) -> Ps.Seat(m, d, v, u):
  Se.seat(R.Fix.l0(f), m, R.Fix.d(f), d, g, w, v, u, r, e, moved.views(f, w, m, d, b, v, e, mv), moved.same(f, w, m, d, b, v, e, mv), moved.older(f, w, m, d, b, mv), spots(f, m, d, g, h, o, names, b, s), old)

# the role itself
def self(+m: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, +aw: R.Awake(m, w), t: Ta.Talks(m, d, w, u), h: Ln.Waits(m, w, u)) -> Ps.Seat(m, d, w, u):
  %Equal.sym(Bool, I.s.dead(m, w), False{}, Sd.awake.dead(m, w, aw)) : W.Unless(_, Se.Sat(m, d, w, u))
  Tuple{t, (%Equal.sym(Bool, I.s.runs(m, w), False{}, Sd.awake.runs(m, w, aw)) : So(I.is.waiting(_, L.Side.wait(L.Link.side(m, w)), W.wait(u), W.open(u), m)); h)}

def stands.talks(-y: R.Fix, h: Tl.Stands(y)) -> Ta.Talks(R.Fix.l0(y), R.Fix.d(y), R.Fix.w(y), R.Fix.t(y)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, t}}}:
      t

# What role one asks
# ------------------

def waits.user(x: L.Wait, y: Ro.Wait, -os: Ro.Table(Ro.Open), -l: L.Link, +b: Bool, e: {I.Wait.is_asking(y) == b : Bool}, h: So(I.is.waiting(False{}, x, y, os, l))) -> {I.is_user(x) == b : Bool}:
  match x y:
    case L.Wait.none{} Ro.Wait.none{}:
      e
    case L.Wait.none{} Ro.Wait.begin{}:
      K.ff({False{} == b : Bool}, h)
    case L.Wait.none{} Ro.Wait.response{}:
      K.ff({False{} == b : Bool}, h)
    case L.Wait.none{} Ro.Wait.any{_}:
      K.ff({False{} == b : Bool}, h)
    case L.Wait.user{} Ro.Wait.none{}:
      K.ff({True{} == b : Bool}, h)
    case L.Wait.user{} Ro.Wait.begin{}:
      e
    case L.Wait.user{} Ro.Wait.response{}:
      e
    case L.Wait.user{} Ro.Wait.any{_}:
      K.ff({True{} == b : Bool}, h)
    case L.Wait.named{_, _} Ro.Wait.none{}:
      e
    case L.Wait.named{_, _} Ro.Wait.begin{}:
      K.ff({False{} == b : Bool}, h)
    case L.Wait.named{_, _} Ro.Wait.response{}:
      K.ff({False{} == b : Bool}, h)
    case L.Wait.named{_, _} Ro.Wait.any{_}:
      e
    case L.Wait.any{} Ro.Wait.none{}:
      e
    case L.Wait.any{} Ro.Wait.begin{}:
      K.ff({False{} == b : Bool}, h)
    case L.Wait.any{} Ro.Wait.response{}:
      K.ff({False{} == b : Bool}, h)
    case L.Wait.any{} Ro.Wait.any{_}:
      e

def is.user(x: L.Wait, h: {I.is_user(x) == True{} : Bool}) -> {x == L.Wait.user{} : L.Wait}:
  match x:
    case L.Wait.none{}:
      K.ff({L.Wait.none{} == L.Wait.user{} : L.Wait}, h)
    case L.Wait.user{}:
      {==}
    case L.Wait.named{+a, +b}:
      K.ff({L.Wait.named{a, b} == L.Wait.user{} : L.Wait}, h)
    case L.Wait.any{}:
      K.ff({L.Wait.any{} == L.Wait.user{} : L.Wait}, h)

def gives(r: Ro.Run, -as: List<&2, T.Bytes()>, -q: T.Bytes(), -ns: List<&2, Nat>, h: Tl.Gives(r, as, q, ns)) -> Ps.Gives(r, as, q, ns):
  match r:
    case Ro.Run{_, _, _, _}:
      h

def no.word(+m: L.Link, +w: L.Who, h: Tl.Wordless(m, w)) -> {I.s.word(m, w) == False{} : Bool}:
  Equal.cong(Say(), Bool, z => Maybe.is_some(&2, Ro.Say<L.Body>, z), L.Side.user(L.Link.side(m, w)), None{}, h)

# what the talk of role one said before, when it heard all
def heard(+l: L.Link, +a: Ro.Talk, +t: Ro.Talk, +hu: Tl.Wordless(l, L.Who.one{}), h: W.Asked(l, a, t)) -> K.P2({W.asked(a) == W.asked(t) : List<&2, I.Bs()>}, {W.rest(a) == W.rest(t) : List<&2, I.Bs()>}):
  match h:
    case Tuple{_, Tuple{x, Tuple{_, y}}}:
      Tuple{x, (%no.word(l, L.Who.one{}, hu) : W.Rests(_ && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t)); y)}

# a role that asks nothing has said all of its requests
def said(+m: L.Link, +v: Ro.Talk, +t: Ro.Talk, +hu: Tl.Wordless(m, L.Who.one{}), +ek: {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}, +et: {W.wait(t) == Ro.Wait.none{} : Ro.Wait}, +eb: {I.Wait.is_asking(W.wait(v)) == False{} : Bool}, +wt: Ln.Waits(m, L.Who.one{}, v),
  +ea: {W.asked(v) == W.asked(t) : List<&2, I.Bs()>}, +er: {W.rest(v) == W.rest(t) : List<&2, I.Bs()>}) -> W.Asked(m, v, t):
  Tuple{(%Equal.sym(Ro.Wait, W.wait(t), Ro.Wait.none{}, et) : {I.is.asked(m, W.wait(v), _) == True{} : Bool};
      %Equal.sym(Bool, I.is_user(L.Side.wait(L.Link.side(m, L.Who.one{}))), False{}, waits.user(L.Side.wait(L.Link.side(m, L.Who.one{})), W.wait(v), W.open(v), m, False{}, eb, wt)) : {Tt.same(_ && Bool.not(I.s.runs(m, L.Who.one{})) && Bool.not(I.s.word(m, L.Who.one{})), False{}) && True{} == True{} : Bool}; {==}),
    Tuple{ea, Tuple{ek, (%Equal.sym(Bool, I.s.word(m, L.Who.one{}), False{}, no.word(m, L.Who.one{}, hu)) : W.Rests(_ && Bool.not(I.Wait.is_begin(W.wait(v))), W.rest(v), W.rest(t)); er)}}}

def asks(+f: R.Fix, +u: Ro.Talk, +v: Ro.Talk, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +b: L.Dict(T.Bytes()), +n: U32, +sz: Nat, +q: T.Bytes(), +ns: List<&2, Nat>, +aw: R.Awake(m, L.Who.one{}), +hu: Tl.Wordless(m, L.Who.one{}), +wt: Ln.Waits(m, L.Who.one{}, v),
  +ea: {W.asked(u) == W.asked(R.Fix.t(f)) : List<&2, I.Bs()>}, +er: {W.rest(v) == W.rest(R.Fix.t(f)) : List<&2, I.Bs()>}, k: Tl.Asks.at(Sd.seen(f, L.Who.one{}, R.Fix.main(f), u), R.Fix{R.Fix.r(f), R.Fix.main(f), v, m, L.Who.one{}, d, g, h, o, R.Fix.ns(f), names, b}, n, sz, q, ns)) ->
  Ps.Owes(then(f, m, d, g, h, o, names, b), v, L.Link.ask(m)):
  match k:
    case Tuple{+k1, Tuple{k2, Tuple{k3, Tuple{k4, Tuple{k5, +k6}}}}}:
      %Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), Some{L.Body{n, sz}}, k1) : Ps.Owes(then(f, m, d, g, h, o, names, b), v, _)
      Tuple{q, Tuple{ns, Tuple{k5, Tuple{k2, Tuple{gives(R.Fix.r(f), W.asked(R.Fix.t(f)), q, ns, (%ea : Tl.Gives(R.Fix.r(f), _, q, ns); k3)), Tuple{(%ea : {W.asked(v) == List.append(&2, T.Bytes(), _, [q]) : List<&2, T.Bytes()>}; k4), Tuple{er, Tuple{k6,
        Tuple{is.user(L.Side.wait(L.Link.side(m, L.Who.one{})), waits.user(L.Side.wait(L.Link.side(m, L.Who.one{})), W.wait(v), W.open(v), m, True{}, Equal.cong(Ro.Wait, Bool, z => I.Wait.is_asking(z), W.wait(v), Ro.Wait.response{}, k6), wt)),
          Tuple{Sd.awake.runs(m, L.Who.one{}, aw), no.word(m, L.Who.one{}, hu)}}}}}}}}}}

def quiet(+f: R.Fix, +u: Ro.Talk, +v: Ro.Talk, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +b: L.Dict(T.Bytes()), +hu: Tl.Wordless(m, L.Who.one{}), +wt: Ln.Waits(m, L.Who.one{}, v), +et: {W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, +e0: {L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>},
  +ea: {W.asked(u) == W.asked(R.Fix.t(f)) : List<&2, I.Bs()>}, +er: {W.rest(v) == W.rest(R.Fix.t(f)) : List<&2, I.Bs()>}, k: K.P2({L.Link.ask(m) == L.Link.ask(R.Fix.l0(f)) : Maybe<&2, L.Body>}, K.P2({W.asked(v) == W.asked(u) : List<&2, T.Bytes()>}, {I.Wait.is_asking(W.wait(v)) == False{} : Bool}))) ->
  Ps.Owes(then(f, m, d, g, h, o, names, b), v, L.Link.ask(m)):
  match k:
    case Tuple{+k1, Tuple{+k2, +k3}}:
      +e = {Equal.trans(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(R.Fix.l0(f)), None{}, k1, e0) : {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}}
      %Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), None{}, e) : Ps.Owes(then(f, m, d, g, h, o, names, b), v, _)
      said(m, v, R.Fix.t(f), hu, e, et, k3, wt, Equal.trans(List<&2, I.Bs()>, W.asked(v), W.asked(u), W.asked(R.Fix.t(f)), k2, ea), er)

# u: the talk of role one before, v: after it
def owes.one(last: Ro.Last, +f: R.Fix, +u: Ro.Talk, +v: Ro.Talk, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +b: L.Dict(T.Bytes()), +aw: R.Awake(m, L.Who.one{}), +hu: Tl.Wordless(m, L.Who.one{}), +wt: Ln.Waits(m, L.Who.one{}, v), +et: {W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, +e0: {L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>},
  +ea: {W.asked(u) == W.asked(R.Fix.t(f)) : List<&2, I.Bs()>}, +er: {W.rest(v) == W.rest(R.Fix.t(f)) : List<&2, I.Bs()>}, k: Tl.Closed(last, Sd.seen(f, L.Who.one{}, R.Fix.main(f), u), R.Fix{R.Fix.r(f), R.Fix.main(f), v, m, L.Who.one{}, d, g, h, o, R.Fix.ns(f), names, b})) ->
  Ps.Owes(then(f, m, d, g, h, o, names, b), v, L.Link.ask(m)):
  match last k:
    case Ro.Last.ask{_} Tuple{+n, Tuple{+sz, Tuple{+q, Tuple{+ns, k1}}}}:
      asks(f, u, v, m, d, g, h, o, names, b, n, sz, q, ns, aw, hu, wt, ea, er, k1)
    case Ro.Last.go{} k1:
      quiet(f, u, v, m, d, g, h, o, names, b, hu, wt, et, e0, ea, er, k1)
    case Ro.Last.wait{_} k1:
      quiet(f, u, v, m, d, g, h, o, names, b, hu, wt, et, e0, ea, er, k1)

# When role two spoke
# -------------------

# the words of the user, with other ghosts
def speaks(k: Say(), +f: R.Fix, +a: Ro.Talk, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +b: L.Dict(T.Bytes()), e: As.Same.word(k, R.Fix.b(f), b), s: Ln.Speaks(Sl.first(f, a), k)) -> Ln.Speaks(Sl.first(then(f, m, d, g, h, o, names, b), a), k):
  match k e s:
    case None{} _ _:
      Unit{}
    case Some{Ro.Say.begin{L.Body{+n, _}}} e1 Tuple{x, Tuple{y, z}}:
      Tuple{x, Tuple{y, (%Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), b, n), Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n), e1) : {As.bytes(_) == Ln.Inp(R.Fix.r(f)) : T.Bytes()}; z)}}
    case Some{Ro.Say.response{L.Body{+n, _}}} e1 Tuple{x, Tuple{y, z}}:
      Tuple{x, Tuple{y, (%Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), b, n), Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n), e1) : {W.rest(a) == Con{As.bytes(_), Ln.after(W.rest(a))} : List<&2, I.Bs()>}; z)}}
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

def word.eq(+l: L.Link, +m: L.Link, a: Se.Views(l, m, L.Who.one{})) -> {I.s.word(m, L.Who.one{}) == I.s.word(l, L.Who.one{}) : Bool}:
  Equal.cong(Say(), Bool, z => Maybe.is_some(&2, Ro.Say<L.Body>, z), L.Side.user(L.Link.side(m, L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), Se.user.eq(l, m, L.Who.one{}, a))

def asked(+l: L.Link, +m: L.Link, +a: Ro.Talk, +t: Ro.Talk, +v: Se.Views(l, m, L.Who.one{}), +ek: {L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>}, h: W.Asked(l, a, t)) -> W.Asked(m, a, t):
  match h:
    case Tuple{x, Tuple{y, Tuple{z, r}}}:
      Tuple{(%Equal.sym(L.Wait, L.Side.wait(L.Link.side(m, L.Who.one{})), L.Side.wait(L.Link.side(l, L.Who.one{})), Se.wait.eq(l, m, L.Who.one{}, v)) :
            {Tt.same(I.is_user(_) && Bool.not(I.s.runs(m, L.Who.one{})) && Bool.not(I.s.word(m, L.Who.one{})), I.Wait.is_asking(W.wait(t))) && Tt.so(I.Wait.is_asking(W.wait(t)), Tt.same(I.Wait.is_begin(W.wait(a)), I.Wait.is_begin(W.wait(t)))) == True{} : Bool};
          %Equal.sym(Bool, I.s.runs(m, L.Who.one{}), I.s.runs(l, L.Who.one{}), Se.runs.eq(l, m, L.Who.one{}, v)) :
            {Tt.same(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) && Bool.not(_) && Bool.not(I.s.word(m, L.Who.one{})), I.Wait.is_asking(W.wait(t))) && Tt.so(I.Wait.is_asking(W.wait(t)), Tt.same(I.Wait.is_begin(W.wait(a)), I.Wait.is_begin(W.wait(t)))) == True{} : Bool};
          %Equal.sym(Bool, I.s.word(m, L.Who.one{}), I.s.word(l, L.Who.one{}), word.eq(l, m, v)) :
            {Tt.same(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{}))) && Bool.not(I.s.runs(l, L.Who.one{})) && Bool.not(_), I.Wait.is_asking(W.wait(t))) && Tt.so(I.Wait.is_asking(W.wait(t)), Tt.same(I.Wait.is_begin(W.wait(a)), I.Wait.is_begin(W.wait(t)))) == True{} : Bool}; x),
        Tuple{y, Tuple{Equal.trans(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), None{}, ek, z), (%Equal.sym(Bool, I.s.word(m, L.Who.one{}), I.s.word(l, L.Who.one{}), word.eq(l, m, v)) : W.Rests(_ && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t)); r)}}}

def owes.stay(k: Maybe<&2, L.Body>, +f: R.Fix, +a: Ro.Talk, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +b: L.Dict(T.Bytes()), +v: Se.Views(R.Fix.l0(f), m, L.Who.one{}), +ek: {L.Link.ask(m) == L.Link.ask(R.Fix.l0(f)) : Maybe<&2, L.Body>},
  +fb: Ev.Every(n => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n), Tr.Tree.get(~T.Bytes(), b, n))), s: Ps.Owes(f, a, k)) -> Ps.Owes(then(f, m, d, g, h, o, names, b), a, k):
  match k s:
    case None{} x:
      asked(R.Fix.l0(f), m, a, R.Fix.t(f), v, ek, x)
    case Some{L.Body{+n, +sz}} Tuple{+q, Tuple{+ns, Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, Tuple{x6, Tuple{x7, Tuple{x8, x9}}}}}}}}}}:
      Tuple{q, Tuple{ns, Tuple{x1, Tuple{To.read.few(Tr.Tree.get(~T.Bytes(), R.Fix.b(f), n), Tr.Tree.get(~T.Bytes(), b, n), sz, q, Ev.out(j => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), R.Fix.b(f), j), Tr.Tree.get(~T.Bytes(), b, j)), fb, n), x2), Tuple{x3, Tuple{x4, Tuple{x5, Tuple{x6,
        Tuple{Equal.trans(L.Wait, L.Side.wait(L.Link.side(m, L.Who.one{})), L.Side.wait(L.Link.side(R.Fix.l0(f), L.Who.one{})), L.Wait.user{}, Se.wait.eq(R.Fix.l0(f), m, L.Who.one{}, v), x7),
          Tuple{Equal.trans(Bool, I.s.runs(m, L.Who.one{}), I.s.runs(R.Fix.l0(f), L.Who.one{}), False{}, Se.runs.eq(R.Fix.l0(f), m, L.Who.one{}, v), x8), Equal.trans(Bool, I.s.word(m, L.Who.one{}), I.s.word(R.Fix.l0(f), L.Who.one{}), False{}, word.eq(R.Fix.l0(f), m, v), x9)}}}}}}}}}}

# role two asks nothing
def ask.stays(last: Ro.Last, +f: R.Fix, -u: Ro.Talk, +y: R.Fix, k: Tl.Closed(last, Sd.seen(f, L.Who.two{}, False{}, u), y)) -> {L.Link.ask(R.Fix.l0(y)) == L.Link.ask(R.Fix.l0(f)) : Maybe<&2, L.Body>}:
  match last k:
    case Ro.Last.ask{_} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}}}}}:
      K.ff({L.Link.ask(R.Fix.l0(y)) == L.Link.ask(R.Fix.l0(f)) : Maybe<&2, L.Body>}, x)
    case Ro.Last.go{} Tuple{x, _}:
      x
    case Ro.Last.wait{_} Tuple{x, _}:
      x

# The state after it
# ------------------

# the message ps of w gave this link and this heap. N: what comes after it
def Got(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +ps: List<&2, Tl.Piece>, +last: Ro.Last, x: Tl.Now, N: Nn.Talks()) -> Type:
  match x:
    case Tl.Now{+m, Ne.Heap{+names, +bs}}:
      Sigma<Ro.Talk, v => N(v) & Sm.Stays(w, last, R.Fix.l0(f), m) & {Ro.Talk.lent(v) == Tl.lends(ps, Ro.Talk.lent(Pp.pick(w, a, b))) : List<&2, Ro.Spot>} & Sigma<I.Items(), d => Sigma<I.Ranks(), g => Sigma<I.Ranks(), h => Sigma<I.Ranks(), o => Ps.Mid(then(f, m, d, g, h, o, names, bs), Pp.put.one(w, a, v), Pp.put.two(w, b, v))>>>>>

# what holds before it, but for the tokens and for what is asked
def Before(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk) -> Data:
  K.P2(Sl.Stands(f), K.P2({R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, K.P2(Su.Fa(R.Fix.main(f) && I.s.dead(R.Fix.l0(f), L.Who.one{})), K.P2(K.P2(Ps.Seat(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a), Ps.Seat(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b)),
    K.P2({W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, K.P2({I.asked(R.Fix.l0(f)) == Nil{} : L.Us()}, Ln.Speaks(Sl.first(f, a), L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{})))))))))

def after.one(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +ps: List<&2, Tl.Piece>, +last: Ro.Last, x: Tl.Now, -next: Nn.Talks(), hb: Before(f, a, b), e: K.P2({L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, K.P2({W.asked(a) == W.asked(R.Fix.t(f)) : List<&2, I.Bs()>}, {W.rest(a) == W.rest(R.Fix.t(f)) : List<&2, I.Bs()>})),
  h: Tl.Told(Sd.seen(f, L.Who.one{}, R.Fix.main(f), a), ps, last, x, next)) -> Got(f, a, b, L.Who.one{}, ps, last, x, next):
  match x hb e h:
    case Tl.Now{+m, Ne.Heap{+names, +bs}} Tuple{+st, Tuple{+em, Tuple{_, Tuple{Tuple{_, sb}, Tuple{+et, Tuple{+ek, _}}}}}} Tuple{+e0, Tuple{+ea, +er}} Tuple{+v, Tuple{+d, Tuple{+h1, Tuple{+o, Tuple{+g, Tuple{n, Tuple{le, Tuple{tk, Tuple{cl, Tuple{+s, Tuple{+aw, Tuple{+wt, Tuple{+mv0, Tuple{+wl, +re}}}}}}}}}}}}}}:
      +w = {L.Who.one{} : L.Who}
      +l = {R.Fix.l0(f) : L.Link}
      +mv = {mv0 : Moved(f, w, m, d, bs)}
      +y = {R.Fix{R.Fix.r(f), R.Fix.main(f), v, m, w, d, g, h1, o, R.Fix.ns(f), names, bs} : R.Fix}
      +z = {stands(f, w, R.Fix.main(f), v, m, d, g, h1, o, names, bs, {==}, mv, s, st) : Sl.Stands(then(f, m, d, g, h1, o, names, bs))}
      +as = {moved.aside(f, w, m, d, bs, mv) : Se.Aside(l, m, w)}
      +f1 = {Sd.seen(f, w, R.Fix.main(f), a) : R.Fix}
      Sm.closed(last, f1, y, Got(f, a, b, w, ps, last, Tl.Now{m, Ne.Heap{names, bs}}, next), cl, ua => cl1 => Tuple{v, Tuple{n, Tuple{Tuple{Se.cap.eq(l, m, w, as), Tuple{wl, Sm.quiet(last, l, m, e0, ua)}}, Tuple{le, Tuple{d, Tuple{g, Tuple{h1, Tuple{o,
        Tuple{Tuple{tk, Tuple{z, Tuple{Equal.trans(Bool, R.Fix.main(f), L.Link.main(l), L.Link.main(m), em, Equal.sym(Bool, L.Link.main(m), L.Link.main(l), Se.main.eq(l, m, w, as))),
          Tuple{(%Equal.sym(Bool, I.s.dead(m, w), False{}, Sd.awake.dead(m, w, aw)) : Su.Fa(R.Fix.main(f) && _); K.and.f(R.Fix.main(f))),
            Tuple{self(m, d, w, v, aw, stands.talks(y, s), wt), other(f, w, L.Who.two{}, m, d, g, h1, o, names, bs, b, Unit{}, {==}, mv, z, sb)}}}}},
        Tuple{Tuple{et, Tuple{Equal.trans(L.Us(), I.asked(m), I.asked(l), Nil{}, Se.asked.eq(l, m, w, as), ek), (%Equal.sym(Say(), L.Side.user(L.Link.side(m, w)), None{}, wl) : Ln.Speaks(Sl.first(then(f, m, d, g, h1, o, names, bs), v), _); Unit{})}},
          owes.one(last, f, a, v, m, d, g, h1, o, names, bs, aw, wl, wt, et, e0, ea, Equal.trans(List<&2, I.Bs()>, W.rest(v), W.rest(a), W.rest(R.Fix.t(f)), re, er), cl1)}}}}}}}}}})

def after.two(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +ps: List<&2, Tl.Piece>, +last: Ro.Last, x: Tl.Now, -next: Nn.Talks(), hb: Before(f, a, b), ow: Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))),
  h: Tl.Told(Sd.seen(f, L.Who.two{}, False{}, b), ps, last, x, next)) -> Got(f, a, b, L.Who.two{}, ps, last, x, next):
  match x hb h:
    case Tl.Now{+m, Ne.Heap{+names, +bs}} Tuple{+st, Tuple{+em, Tuple{+nd, Tuple{Tuple{sa, _}, Tuple{+et, Tuple{+ek, +sp}}}}}} Tuple{+v, Tuple{+d, Tuple{+h1, Tuple{+o, Tuple{+g, Tuple{n, Tuple{le, Tuple{tk, Tuple{cl, Tuple{+s, Tuple{+aw, Tuple{+wt, Tuple{+mv0, _}}}}}}}}}}}}}:
      +w = {L.Who.two{} : L.Who}
      +l = {R.Fix.l0(f) : L.Link}
      +mv = {mv0 : Moved(f, w, m, d, bs)}
      +y = {R.Fix{R.Fix.r(f), False{}, v, m, w, d, g, h1, o, R.Fix.ns(f), names, bs} : R.Fix}
      +z = {stands(f, w, False{}, v, m, d, g, h1, o, names, bs, {==}, mv, s, st) : Sl.Stands(then(f, m, d, g, h1, o, names, bs))}
      +as = {moved.aside(f, w, m, d, bs, mv) : Se.Aside(l, m, w)}
      +vs = {moved.views(f, w, m, d, bs, L.Who.one{}, {==}, mv) : Se.Views(l, m, L.Who.one{})}
      +fb = {moved.bytes(f, w, m, d, bs, mv) : Ev.Every(j => Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), R.Fix.b(f), j), Tr.Tree.get(~T.Bytes(), bs, j)))}
      +eq = {ask.stays(last, f, b, y, cl) : {L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>}}
      +k = {L.Side.user(L.Link.side(l, L.Who.one{})) : Say()}
      Tuple{v, Tuple{n, Tuple{Tuple{Se.cap.eq(l, m, w, as), Tuple{Se.user.eq(l, m, L.Who.one{}, vs), Tuple{eq, Se.wait.eq(l, m, L.Who.one{}, vs)}}}, Tuple{le, Tuple{d, Tuple{g, Tuple{h1, Tuple{o,
        Tuple{Tuple{tk, Tuple{z, Tuple{Equal.trans(Bool, R.Fix.main(f), L.Link.main(l), L.Link.main(m), em, Equal.sym(Bool, L.Link.main(m), L.Link.main(l), Se.main.eq(l, m, w, as))),
          Tuple{(%Equal.sym(Bool, I.s.dead(m, L.Who.one{}), I.s.dead(l, L.Who.one{}), Se.dead.eq(l, m, L.Who.one{}, vs)) : Su.Fa(R.Fix.main(f) && _); nd),
            Tuple{other(f, w, L.Who.one{}, m, d, g, h1, o, names, bs, a, Unit{}, {==}, mv, z, sa), self(m, d, w, v, aw, stands.talks(y, s), wt)}}}}},
        Tuple{Tuple{et, Tuple{Equal.trans(L.Us(), I.asked(m), I.asked(l), Nil{}, Se.asked.eq(l, m, w, as), ek), (%Equal.sym(Say(), L.Side.user(L.Link.side(m, L.Who.one{})), k, Se.user.eq(l, m, L.Who.one{}, vs)) : Ln.Speaks(Sl.first(then(f, m, d, g, h1, o, names, bs), a), _);
            speaks(k, f, a, m, d, g, h1, o, names, bs, Sd.word.bytes(k, R.Fix.b(f), bs, +j => +e => Sd.word.zero(f, st, j, e), fb), sp))}},
          (%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), eq) : Ps.Owes(then(f, m, d, g, h1, o, names, bs), a, _); owes.stay(L.Link.ask(l), f, a, m, d, g, h1, o, names, bs, vs, eq, fb, ow))}}}}}}}}}}

# The message
# -----------

def ask.none(m: Tl.Message, -l: L.Link, e: {L.Link.ask(l) == None{} : Maybe<&2, L.Body>}) -> Tl.Quiet(m, l):
  match m:
    case Tl.Message{_, _, Ro.Last.ask{_}, _}:
      e
    case Tl.Message{_, _, Ro.Last.go{}, _}:
      Unit{}
    case Tl.Message{_, _, Ro.Last.wait{_}, _}:
      Unit{}

def ask.never(m: Tl.Message, +f: R.Fix, +t: Ro.Talk, -next: Nn.Talks(), h: Tl.Right(m, R.Fix.r(f), False{}, R.Fix.ns(f), t, next)) -> Tl.Quiet(m, R.Fix.l0(f)) & Tl.Right(m, R.Fix.r(f), False{}, R.Fix.ns(f), t, next):
  match m h:
    case Tl.Message{+ps, +ns, Ro.Last.ask{+s}, +q} h1:
      Sd.silent(ns, s, q, ps, R.Fix.r(f), R.Fix.ns(f), t, next, Tl.Quiet(Tl.Message{ps, ns, Ro.Last.ask{s}, q}, R.Fix.l0(f)) & Tl.Right(Tl.Message{ps, ns, Ro.Last.ask{s}, q}, R.Fix.r(f), False{}, R.Fix.ns(f), t, next), h1)
    case Tl.Message{_, _, Ro.Last.go{}, _} h1:
      Tuple{Unit{}, h1}
    case Tl.Message{_, _, Ro.Last.wait{_}, _} h1:
      Tuple{Unit{}, h1}

def before(-f: R.Fix, -a: Ro.Talk, -b: Ro.Talk, h: Ps.Mid(f, a, b)) -> Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) & Before(f, a, b) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))):
  match h:
    case Tuple{Tuple{tk, Tuple{st, Tuple{em, Tuple{nd, Tuple{sa, sb}}}}}, Tuple{Tuple{et, Tuple{ek, sp}}, ow}}:
      Tuple{tk, Tuple{Tuple{st, Tuple{em, Tuple{nd, Tuple{Tuple{sa, sb}, Tuple{et, Tuple{ek, sp}}}}}}, ow}}

def mains.one(+f: R.Fix, +a: Ro.Talk, e: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}) -> Rc.Mains(Sd.seen(f, L.Who.one{}, R.Fix.main(f), a)):
  Equal.trans(Bool, R.Fix.main(f), L.Link.main(R.Fix.l0(f)), L.Link.main(R.Fix.l0(f)) && True{}, e, Equal.sym(Bool, L.Link.main(R.Fix.l0(f)) && True{}, L.Link.main(R.Fix.l0(f)), K.and.t(L.Link.main(R.Fix.l0(f)))))

def mains.two(+f: R.Fix, +b: Ro.Talk) -> Rc.Mains(Sd.seen(f, L.Who.two{}, False{}, b)):
  Equal.sym(Bool, L.Link.main(R.Fix.l0(f)) && False{}, False{}, K.and.f(L.Link.main(R.Fix.l0(f))))

def one.at(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -next: Nn.Talks(), +hr: Sd.Ran(R.Fix.l0(f), L.Who.one{}), +room: Tl.Room(Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f))), h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), a, next),
  tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), +hb: Before(f, a, b), +st: Sl.Stands(f), +em: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool}, +sa: Sd.Sat(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a), +hq: {W.wait(a) == Ro.Wait.none{} : Ro.Wait}, +hu: Tl.Wordless(R.Fix.l0(f), L.Who.one{}),
  o: K.P2({L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, W.Asked(R.Fix.l0(f), a, R.Fix.t(f)))) -> Got(f, a, b, L.Who.one{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f)), next):
  match o:
    case Tuple{+e0, +as}:
      after.one(f, a, b, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f)), next, hb, Tuple{e0, heard(R.Fix.l0(f), a, R.Fix.t(f), hu, as)},
        An.told(Sd.seen(f, L.Who.one{}, R.Fix.main(f), a), m, next, mains.one(f, a, em), Sd.stands(f, L.Who.one{}, R.Fix.main(f), a, st, K.p2.fst(Ta.Talks(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a), So(I.is.waiting(I.s.runs(R.Fix.l0(f), L.Who.one{}), L.Side.wait(L.Link.side(R.Fix.l0(f), L.Who.one{})), W.wait(a), W.open(a), R.Fix.l0(f))), sa)),
          Sd.ran(f, L.Who.one{}, R.Fix.main(f), a, Unit{}, hr, hu, hq, Sd.awake.out(f, st)), ask.none(m, R.Fix.l0(f), e0), tk, room, h))

# LAW: role one spoke
def one(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -next: Nn.Talks(), h0: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) & Before(f, a, b) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))), +hr: Sd.Ran(R.Fix.l0(f), L.Who.one{}), +room: Tl.Room(Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f))),
  h: Tl.Right(m, R.Fix.r(f), R.Fix.main(f), R.Fix.ns(f), a, next)) -> Got(f, a, b, L.Who.one{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.one{}, Sl.heap(f)), next):
  match h0:
    case Tuple{tk, Tuple{Tuple{+st, Tuple{+em, Tuple{+nd, Tuple{Tuple{+sa, +sb}, Tuple{+et, Tuple{+ek, +sp}}}}}}, ow}}:
      +s = {Sd.sat(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a, hr, sa) : Sd.Sat(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a)}
      +hq = {Sd.rests(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a, hr, s) : {W.wait(a) == Ro.Wait.none{} : Ro.Wait}}
      one.at(f, a, b, m, next, hr, room, h, tk, Tuple{st, Tuple{em, Tuple{nd, Tuple{Tuple{sa, sb}, Tuple{et, Tuple{ek, sp}}}}}}, st, em, s, hq, Sd.word.one(L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{})), Sl.first(f, a), sp, hq), Sd.owes.none(L.Link.ask(R.Fix.l0(f)), f, a, hq, ow))

def two.at(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -next: Nn.Talks(), +hr: Sd.Ran(R.Fix.l0(f), L.Who.two{}), +room: Tl.Room(Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f))), h: Tl.Quiet(m, R.Fix.l0(f)) & Tl.Right(m, R.Fix.r(f), False{}, R.Fix.ns(f), b, next),
  tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), +hb: Before(f, a, b), +st: Sl.Stands(f), +sb: Sd.Sat(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b), ow: Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f)))) -> Got(f, a, b, L.Who.two{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f)), next):
  match h:
    case Tuple{qu, h1}:
      after.two(f, a, b, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f)), next, hb, ow,
        An.told(Sd.seen(f, L.Who.two{}, False{}, b), m, next, mains.two(f, b), Sd.stands(f, L.Who.two{}, False{}, b, st, K.p2.fst(Ta.Talks(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b), So(I.is.waiting(I.s.runs(R.Fix.l0(f), L.Who.two{}), L.Side.wait(L.Link.side(R.Fix.l0(f), L.Who.two{})), W.wait(b), W.open(b), R.Fix.l0(f))), sb)),
          Sd.ran(f, L.Who.two{}, False{}, b, Unit{}, hr, Sd.word.two(f, st), Sd.rests(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b, hr, sb), Sd.awake.out(f, st)), qu, tk, room, h1))

# LAW: role two spoke
def two(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: Tl.Message, -next: Nn.Talks(), h0: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)) & Before(f, a, b) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))), +hr: Sd.Ran(R.Fix.l0(f), L.Who.two{}), +room: Tl.Room(Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f))),
  h: Tl.Right(m, R.Fix.r(f), False{}, R.Fix.ns(f), b, next)) -> Got(f, a, b, L.Who.two{}, Tl.Message.ps(m), Tl.Message.last(m), Tl.now(m, R.Fix.l0(f), L.Who.two{}, Sl.heap(f)), next):
  match h0:
    case Tuple{tk, Tuple{Tuple{+st, Tuple{+em, Tuple{+nd, Tuple{Tuple{+sa, +sb}, Tuple{+et, Tuple{+ek, +sp}}}}}}, ow}}:
      two.at(f, a, b, m, next, hr, room, ask.never(m, f, b, next, h), tk, Tuple{st, Tuple{em, Tuple{nd, Tuple{Tuple{sa, sb}, Tuple{et, Tuple{ek, sp}}}}}}, st, Sd.sat(R.Fix.l0(f), R.Fix.d(f), L.Who.two{}, b, hr, sb), ow)
