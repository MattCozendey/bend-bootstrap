# LAW: the start of a role keeps the state of the pair
# ====================================================
#
# Launch of pair_parts.bend, out of row_go.bend: a role that is ready hears a right row, or it goes on waiting.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./free.bend as Fr
import ./stops.bend as St
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./rows.bend as R
import ./line.bend as Ln
import ./row_start.bend as Rw
import ./row_cancel.bend as Rc
import ./row_end.bend as Re2
import ./row_go.bend as Rg
import ./roles.bend as Rk
import ./supply.bend as Su
import ./sizes.bend as Sz
import ./sizes_row.bend as Sr
import ./goes.bend as G
import ./goes_word.bend as Gw
import ./goes_due.bend as Gd
import ./says_law.bend as Sl
import ./told_stand.bend as Sd
import ./told_law.bend as Tl
import ./told_mid.bend as Mi
import ./told_seat.bend as Se
import ./pair_keep.bend as Kp
import ./launch_talk.bend as Lt
import ./launch_size.bend as Ls
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp
import ./traces.bend as Tc
import ./pair_heap.bend as Ph
import ./pair_free.bend as Pr
import ./pair_fit.bend as Pf

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Say() -> Data:
  Maybe<&2, Ro.Say<L.Body>>

# Truths
# ------

# a side that waits for the user without a word does not hear
def hears.no(s: L.Side, -k: Bool, ew: {L.Side.wait(s) == L.Wait.user{} : L.Wait}, eu: {Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(s)) == False{} : Bool}) -> {L.Side.hears(s) || (L.Wait.is_none(L.Side.wait(s)) && k) == False{} : Bool}:
  %Equal.sym(L.Wait, L.Side.wait(s), L.Wait.user{}, ew) : {L.Side.hears.of(_, s) || (L.Wait.is_none(_) && k) == False{} : Bool}
  %Equal.sym(Bool, Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(s)), False{}, eu) : {_ || False{} == False{} : Bool}
  {==}

# role one that asked, and has no answer, is not ready
def ready.no(+l: L.Link, -G: Type, h: So(L.Link.is_ready(l, L.Who.one{})), ew: {L.Side.wait(L.Link.side(l, L.Who.one{})) == L.Wait.user{} : L.Wait}, eu: {I.s.word(l, L.Who.one{}) == False{} : Bool}) -> G:
  +s = {L.Link.side(l, L.Who.one{}) : L.Side}
  +k = {(L.Link.main(l) && True{}) || Nat.is_lt(0n, L.Side.count(s)) : Bool}
  +r = {L.Side.hears(s) || (L.Wait.is_none(L.Side.wait(s)) && k) : Bool}
  K.ff(G, Equal.trans(Bool, False{}, r, True{}, Equal.sym(Bool, r, False{}, hears.no(s, k, ew, eu)), K.and.r(L.Side.is_idle(s), r, h)))

def owes(k: Maybe<&2, L.Body>, +f: R.Fix, +a: Ro.Talk, hr: So(L.Link.is_ready(R.Fix.l0(f), L.Who.one{})), h: Ps.Owes(f, a, k)) -> K.P2({k == None{} : Maybe<&2, L.Body>}, W.Asked(R.Fix.l0(f), a, R.Fix.t(f))):
  match k h:
    case None{} h1:
      Tuple{{==}, h1}
    case Some{L.Body{+n, +sz}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, Tuple{_, y}}}}}}}}}}:
      ready.no(R.Fix.l0(f), K.P2({Some{L.Body{n, sz}} == None{} : Maybe<&2, L.Body>}, W.Asked(R.Fix.l0(f), a, R.Fix.t(f))), hr, x, y)

# What the wait of role one says
# ------------------------------

def user.asks(x: L.Wait, y: Ro.Wait, -os: Ro.Table(Ro.Open), -l: L.Link, h: So(I.is.waiting(False{}, x, y, os, l))) -> {I.is_user(x) == I.Wait.is_asking(y) : Bool}:
  match x y:
    case L.Wait.none{} Ro.Wait.none{}:
      {==}
    case L.Wait.none{} Ro.Wait.begin{}:
      K.ff({False{} == True{} : Bool}, h)
    case L.Wait.none{} Ro.Wait.response{}:
      K.ff({False{} == True{} : Bool}, h)
    case L.Wait.none{} Ro.Wait.any{_}:
      {==}
    case L.Wait.user{} Ro.Wait.none{}:
      K.ff({True{} == False{} : Bool}, h)
    case L.Wait.user{} Ro.Wait.begin{}:
      {==}
    case L.Wait.user{} Ro.Wait.response{}:
      {==}
    case L.Wait.user{} Ro.Wait.any{_}:
      K.ff({True{} == False{} : Bool}, h)
    case L.Wait.named{_, _} Ro.Wait.none{}:
      {==}
    case L.Wait.named{_, _} Ro.Wait.begin{}:
      K.ff({False{} == True{} : Bool}, h)
    case L.Wait.named{_, _} Ro.Wait.response{}:
      K.ff({False{} == True{} : Bool}, h)
    case L.Wait.named{_, _} Ro.Wait.any{_}:
      {==}
    case L.Wait.any{} Ro.Wait.none{}:
      {==}
    case L.Wait.any{} Ro.Wait.begin{}:
      K.ff({False{} == True{} : Bool}, h)
    case L.Wait.any{} Ro.Wait.response{}:
      K.ff({False{} == True{} : Bool}, h)
    case L.Wait.any{} Ro.Wait.any{_}:
      {==}

def not.user(a: Bool, -r: Bool, -w: Bool, h: So(Tt.same(a && Bool.not(r) && Bool.not(w), False{}) && True{}), er: {r == False{} : Bool}, ew: {w == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, (%ew : So(Tt.same(Bool.not(False{}) && Bool.not(_), False{}) && True{}); %er : So(Tt.same(Bool.not(_) && Bool.not(w), False{}) && True{}); h))

# without a word, role one does not wait for the user
def silent(+l: L.Link, +a: Ro.Talk, +t: Ro.Talk, h: W.Asked(l, a, t), +et: {W.wait(t) == Ro.Wait.none{} : Ro.Wait}, +er: {I.s.runs(l, L.Who.one{}) == False{} : Bool}, +wt: Ln.Waits(l, L.Who.one{}, a), +ew: {I.s.word(l, L.Who.one{}) == False{} : Bool}) -> {I.Wait.is_asking(W.wait(a)) == False{} : Bool}:
  match h:
    case Tuple{x, _}:
      +s = {L.Link.side(l, L.Who.one{}) : L.Side}
      Equal.trans(Bool, I.Wait.is_asking(W.wait(a)), I.is_user(L.Side.wait(s)), False{}, Equal.sym(Bool, I.is_user(L.Side.wait(s)), I.Wait.is_asking(W.wait(a)), user.asks(L.Side.wait(s), W.wait(a), W.open(a), l, wt)),
        not.user(I.is_user(L.Side.wait(s)), I.s.runs(l, L.Who.one{}), I.s.word(l, L.Who.one{}), (%et : So(I.is.asked(l, W.wait(a), _)); x), er, ew))

def word.of(+l: L.Link, h: Tl.Wordless(l, L.Who.one{})) -> {I.s.word(l, L.Who.one{}) == False{} : Bool}:
  Mi.no.word(l, L.Who.one{}, h)

def asked.of(+l: L.Link, +a: Ro.Talk, +t: Ro.Talk, h: W.Asked(l, a, t)) -> K.P2({W.asked(a) == W.asked(t) : List<&2, I.Bs()>}, W.Rests(I.s.word(l, L.Who.one{}) && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t))):
  match h:
    case Tuple{_, Tuple{x, Tuple{_, y}}}:
      Tuple{x, y}

def same.no(a: Bool, -w: Bool) -> So(Tt.same(a && False{} && w, False{}) && True{}):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# role one runs, and heard its word
def asked.runs(+m: L.Link, +v: Ro.Talk, +t: Ro.Talk, +et: {W.wait(t) == Ro.Wait.none{} : Ro.Wait}, +er: {I.s.runs(m, L.Who.one{}) == True{} : Bool}, +hu: Tl.Wordless(m, L.Who.one{}), ek: {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}, ea: {W.asked(v) == W.asked(t) : List<&2, I.Bs()>}, es: {W.rest(v) == W.rest(t) : List<&2, I.Bs()>}) -> W.Asked(m, v, t):
  Tuple{(%Equal.sym(Ro.Wait, W.wait(t), Ro.Wait.none{}, et) : {I.is.asked(m, W.wait(v), _) == True{} : Bool};
      %Equal.sym(Bool, I.s.runs(m, L.Who.one{}), True{}, er) : {Tt.same(I.is_user(L.Side.wait(L.Link.side(m, L.Who.one{}))) && Bool.not(_) && Bool.not(I.s.word(m, L.Who.one{})), False{}) && True{} == True{} : Bool}; same.no(I.is_user(L.Side.wait(L.Link.side(m, L.Who.one{}))), Bool.not(I.s.word(m, L.Who.one{})))),
    Tuple{ea, Tuple{ek, (%Equal.sym(Bool, I.s.word(m, L.Who.one{}), False{}, word.of(m, hu)) : W.Rests(_ && Bool.not(I.Wait.is_begin(W.wait(v))), W.rest(v), W.rest(t)); es)}}}

# The state after the start
# -------------------------

def hold.quiet(+f: R.Fix, -m: L.Link, h: Re2.Holds(f, m, False{})) -> R.Quiet(R.Fix.l0(f), m, R.Fix.w(f)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, q}}}:
      q

def hold.others(+f: R.Fix, -m: L.Link, h: Re2.Holds(f, m, False{})) -> Ta.Others(R.Fix.d(f), R.Fix.l0(f), m, R.Fix.w(f)):
  match h:
    case Tuple{_, Tuple{o, _}}:
      o

def hold.spots(+f: R.Fix, +w: L.Who, +mn: Bool, +u: Ro.Talk, +m: L.Link, h: Re2.Holds(Sd.seen(f, w, mn, u), m, False{})) -> W.Spots(y => I.Local(m, R.Fix.d(f), R.Fix.g(f), I.X.none(), y)):
  match h:
    case Tuple{fl, _}:
      Fr.fine.spots(m, Rw.base(f), Nil{}, 0n, 0n, fl)

def stands(+f: R.Fix, +w: L.Who, +mn: Bool, +u: Ro.Talk, +m: L.Link, +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}, h: Re2.Holds(Sd.seen(f, w, mn, u), m, False{}), st: Sl.Stands(f)) -> Sl.Stands(Kp.to(f, m)):
  match h st:
    case Tuple{fl, Tuple{+o, Tuple{bl, +q}}} Tuple{_, Tuple{_, Tuple{hp, Tuple{ta, aw}}}}:
      Tuple{fl, Tuple{bl, Tuple{hp, Tuple{Rk.out(R.Fix.l0(f), m, R.Fix.d(f), w, R.Fix.t(f), e, o, ta), Mi.awake.same(R.Fix.l0(f), m, L.Who.out{}, Rk.side.eq(R.Fix.l0(f), m, w, L.Who.out{}, e, q), aw)}}}}

# the other role
def other(+f: R.Fix, +w: L.Who, +mn: Bool, +u: Ro.Talk, +m: L.Link, +v: L.Who, +x: Ro.Talk, +r: Rk.is.role(v), +e: {L.Who.is_same(w, v) == False{} : Bool}, +h: Re2.Holds(Sd.seen(f, w, mn, u), m, False{}), s: Ps.Seat(R.Fix.l0(f), R.Fix.d(f), v, x)) -> Ps.Seat(m, R.Fix.d(f), v, x):
  Rk.role(R.Fix.l0(f), m, R.Fix.d(f), R.Fix.g(f), w, v, x, r, e, hold.quiet(Sd.seen(f, w, mn, u), m, h), hold.others(Sd.seen(f, w, mn, u), m, h), hold.spots(f, w, mn, u, m, h), s)

# the role itself: it runs, or it waits as before
def seat.runs(+m: L.Link, +d: I.Items(), +w: L.Who, +v: Ro.Talk, t: Ta.Talks(m, d, w, v), ev: {W.wait(v) == Ro.Wait.none{} : Ro.Wait}, h: Rg.Runs(m, w, True{})) -> Ps.Seat(m, d, w, v):
  match h:
    case Tuple{+a, Tuple{+b, _}}:
      %Equal.sym(Bool, I.s.dead(m, w), False{}, b) : W.Unless(_, Se.Sat(m, d, w, v))
      Tuple{t, (%Equal.sym(Bool, I.s.runs(m, w), True{}, a) : So(I.is.waiting(_, L.Side.wait(L.Link.side(m, w)), W.wait(v), W.open(v), m)); %Equal.sym(Ro.Wait, W.wait(v), Ro.Wait.none{}, ev) : So(I.is.waiting(True{}, L.Side.wait(L.Link.side(m, w)), _, W.open(v), m)); {==})}

def seat.waits(+m: L.Link, +d: I.Items(), +w: L.Who, +v: Ro.Talk, t: Ta.Talks(m, d, w, v), wt: Ln.Waits(m, w, v), h: Rg.Runs(m, w, False{})) -> Ps.Seat(m, d, w, v):
  match h:
    case Tuple{+a, Tuple{+b, _}}:
      %Equal.sym(Bool, I.s.dead(m, w), False{}, b) : W.Unless(_, Se.Sat(m, d, w, v))
      Tuple{t, (%Equal.sym(Bool, I.s.runs(m, w), False{}, a) : So(I.is.waiting(_, L.Side.wait(L.Link.side(m, w)), W.wait(v), W.open(v), m)); wt)}

def runs.dead(-m: L.Link, -w: L.Who, -b: Bool, h: Rg.Runs(m, w, b)) -> {I.s.dead(m, w) == False{} : Bool}:
  match h:
    case Tuple{_, Tuple{x, _}}:
      x

def runs.user(-m: L.Link, -w: L.Who, -b: Bool, h: Rg.Runs(m, w, b)) -> Tl.Wordless(m, w):
  match h:
    case Tuple{_, Tuple{_, x}}:
      x

def runs.runs(-m: L.Link, -w: L.Who, -b: Bool, h: Rg.Runs(m, w, b)) -> {I.s.runs(m, w) == b : Bool}:
  match h:
    case Tuple{x, _}:
      x

# Mid after role one started, or not. a: its talk before, v: after. own: its seat
def one.mid(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: L.Link, +v: Ro.Talk, tk: Tk.Tokens(R.Fix.r(f), m, R.Fix.d(f)), +h: Re2.Holds(Sd.seen(f, L.Who.one{}, R.Fix.main(f), a), m, False{}), +hb: Mi.Before(f, a, b), own: Ps.Seat(m, R.Fix.d(f), L.Who.one{}, v), +nd: {I.s.dead(m, L.Who.one{}) == False{} : Bool}, +hu: Tl.Wordless(m, L.Who.one{}),
  ek: {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}, ow: W.Asked(m, v, R.Fix.t(f))) -> Ps.Mid(Kp.to(f, m), v, b):
  match hb:
    case Tuple{+st, Tuple{+em, Tuple{_, Tuple{Tuple{_, sb}, Tuple{et, Tuple{ek0, _}}}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {L.Who.one{} : L.Who}
      +q = {hold.quiet(Sd.seen(f, w, R.Fix.main(f), a), m, h) : R.Quiet(l, m, w)}
      Tuple{Tuple{tk, Tuple{stands(f, w, R.Fix.main(f), a, m, {==}, h, st), Tuple{Equal.trans(Bool, R.Fix.main(f), L.Link.main(l), L.Link.main(m), em, Equal.sym(Bool, L.Link.main(m), L.Link.main(l), Kp.main.eq(l, m, w, q))),
          Tuple{(%Equal.sym(Bool, I.s.dead(m, w), False{}, nd) : Su.Fa(R.Fix.main(f) && _); K.and.f(R.Fix.main(f))), Tuple{own, other(f, w, R.Fix.main(f), a, m, L.Who.two{}, b, Unit{}, {==}, h, sb)}}}}},
        Tuple{Tuple{et, Tuple{Equal.trans(L.Us(), I.asked(m), I.asked(l), Nil{}, Kp.asked.eq(l, m, w, q), ek0), (%Equal.sym(Say(), L.Side.user(L.Link.side(m, w)), None{}, hu) : Ln.Speaks(Sl.first(Kp.to(f, m), v), _); Unit{})}},
          (%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), None{}, ek) : Ps.Owes(Kp.to(f, m), v, _); ow)}}

# and role two. Role one keeps all
def two.mid(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: L.Link, +v: Ro.Talk, tk: Tk.Tokens(R.Fix.r(f), m, R.Fix.d(f)), +h: Re2.Holds(Sd.seen(f, L.Who.two{}, False{}, b), m, False{}), +hb: Mi.Before(f, a, b), own: Ps.Seat(m, R.Fix.d(f), L.Who.two{}, v), ow: Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f)))) -> Ps.Mid(Kp.to(f, m), a, v):
  match hb:
    case Tuple{+st, Tuple{+em, Tuple{+nd, Tuple{Tuple{sa, _}, Tuple{et, Tuple{ek0, sp}}}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {L.Who.two{} : L.Who}
      +q = {hold.quiet(Sd.seen(f, w, False{}, b), m, h) : R.Quiet(l, m, w)}
      Tuple{Tuple{tk, Tuple{stands(f, w, False{}, b, m, {==}, h, st), Tuple{Equal.trans(Bool, R.Fix.main(f), L.Link.main(l), L.Link.main(m), em, Equal.sym(Bool, L.Link.main(m), L.Link.main(l), Kp.main.eq(l, m, w, q))),
          Tuple{(%Equal.sym(Bool, I.s.dead(m, L.Who.one{}), I.s.dead(l, L.Who.one{}), Rk.dead.eq(l, m, w, L.Who.one{}, {==}, q)) : Su.Fa(R.Fix.main(f) && _); nd), Tuple{other(f, w, False{}, b, m, L.Who.one{}, a, Unit{}, {==}, h, sa), own}}}}},
        Kp.between(f, a, m, Kp.asking.quiet(l, m, w, {==}, q), Tuple{Tuple{et, Tuple{ek0, sp}}, ow})}

# The parts of the law
# --------------------

# what Launched of pair_parts.bend says, for the ghosts of f. The size of the row and the dues are apart
def Flag(-l: L.Link, -m: L.Link, -w: L.Who, x: Bool) -> Data:
  match x:
    case False{}:
      K.P2({I.s.word(m, w) == False{} : Bool}, K.P2(Pp.Flags(l, m, L.Who.one{}), Pp.Flags(l, m, L.Who.two{})))
    case True{}:
      K.P2({I.s.word(m, w) == False{} : Bool}, K.P2(Pp.Flags(l, m, L.Who.other(w)), K.P2({I.s.runs(l, w) == False{} : Bool}, K.P2({I.s.dead(l, w) == False{} : Bool}, K.P2({I.s.runs(m, w) == True{} : Bool}, {I.s.dead(m, w) == False{} : Bool})))))

# the word of the user stays, or it is gone
def Lower.of(-k: Say(), -j: Say()) -> Data:
  K.P2({Nat.is_le(Sz.Word.size(j), Sz.Word.size(k)) == True{} : Bool}, Tc.Few(Ro.Say<L.Body>, j, k))

def Lower(-l: L.Link, -m: L.Link) -> Data:
  Lower.of(L.Side.user(L.Link.side(l, L.Who.one{})), L.Side.user(L.Link.side(m, L.Who.one{})))

def lower.none(+l: L.Link, -m: L.Link, h: Tl.Wordless(m, L.Who.one{})) -> Lower(l, m):
  %Equal.sym(Say(), L.Side.user(L.Link.side(m, L.Who.one{})), None{}, h) : Lower.of(L.Side.user(L.Link.side(l, L.Who.one{})), _)
  Tuple{K.le.of_zero(Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{})))), Unit{}}

def few.own(k: Say()) -> Tc.Few(Ro.Say<L.Body>, k, k):
  match k:
    case None{}:
      Unit{}
    case Some{_}:
      {==}

def lower.same(+l: L.Link, +m: L.Link, h: {L.Side.user(L.Link.side(m, L.Who.one{})) == L.Side.user(L.Link.side(l, L.Who.one{})) : Say()}) -> Lower(l, m):
  %Equal.sym(Say(), L.Side.user(L.Link.side(m, L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), h) : Lower.of(L.Side.user(L.Link.side(l, L.Who.one{})), _)
  Tuple{K.le.refl(Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{})))), few.own(L.Side.user(L.Link.side(l, L.Who.one{})))}

def lower.fits(j: Say(), +k: Say(), -h: Sz.Heap(), f: Tc.Few(Ro.Say<L.Body>, j, k), a: Sz.Word.fits(h, k)) -> Sz.Word.fits(h, j):
  match j:
    case None{}:
      {==}
    case Some{+x}:
      %f : Sz.Word.fits(h, _)
      a

def Went(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +mn: Bool, x: L.Launch) -> Type:
  match x:
    case L.Launch{+m, None{}}:
      Ps.Mid(Kp.to(f, m), a, b) & Lower(R.Fix.l0(f), m) & Flag(R.Fix.l0(f), m, w, False{})
    case L.Launch{+m, Some{+ss}}:
      Sigma<Ro.Talk, v => Sigma<Ln.Claims(), cs => {Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, Sl.heap(f)), mn, R.Fix.ns(f), Pp.pick(w, a, b)) == Some{Ro.Heard{v, cs}} : Maybe<&2, Ro.Heard>} & Ro.Claims.hold(R.Fix.r(f), cs) &
        Ps.Mid(Kp.to(f, m), Pp.put.one(w, a, v), Pp.put.two(w, b, v)) & Lower(R.Fix.l0(f), m) & Flag(R.Fix.l0(f), m, w, True{})>>

def flags.same(+l: L.Link, +m: L.Link, +w: L.Who, +v: L.Who, +e: {L.Who.is_same(w, v) == False{} : Bool}, +q: R.Quiet(l, m, w)) -> Pp.Flags(l, m, v):
  Tuple{Rk.runs.eq(l, m, w, v, e, q), Rk.dead.eq(l, m, w, v, e, q)}

def flags.own(-l: L.Link, -m: L.Link, -w: L.Who, +a: {I.s.runs(l, w) == False{} : Bool}, +b: {I.s.dead(l, w) == False{} : Bool}, h: Rg.Runs(m, w, False{})) -> Pp.Flags(l, m, w):
  match h:
    case Tuple{x, Tuple{y, _}}:
      Tuple{Equal.trans(Bool, I.s.runs(m, w), False{}, I.s.runs(l, w), x, Equal.sym(Bool, I.s.runs(l, w), False{}, a)), Equal.trans(Bool, I.s.dead(m, w), False{}, I.s.dead(l, w), y, Equal.sym(Bool, I.s.dead(l, w), False{}, b))}

def absurd.runs(-m: L.Link, -G: Type, a: {I.s.runs(m, L.Who.one{}) == False{} : Bool}, b: So(I.s.runs(m, L.Who.one{}))) -> G:
  K.ff(G, Equal.trans(Bool, False{}, I.s.runs(m, L.Who.one{}), True{}, Equal.sym(Bool, I.s.runs(m, L.Who.one{}), False{}, a), b))

# when role one stays, there was no word for it
def no.word(b: Bool, +l: L.Link, -m: L.Link, eb: {I.s.word(l, L.Who.one{}) == b : Bool}, a: {I.s.runs(m, L.Who.one{}) == False{} : Bool}, go: So(I.s.word(l, L.Who.one{})) -> So(I.s.runs(m, L.Who.one{}))) -> {I.s.word(l, L.Who.one{}) == False{} : Bool}:
  match b:
    case False{}:
      eb
    case True{}:
      absurd.runs(m, {I.s.word(l, L.Who.one{}) == False{} : Bool}, a, go(eb))

def rest.no(+l: L.Link, -w: Bool, -rs: List<&2, I.Bs()>, -ts: List<&2, I.Bs()>, e: {I.s.word(l, L.Who.one{}) == False{} : Bool}, h: W.Rests(I.s.word(l, L.Who.one{}) && w, rs, ts)) -> {rs == ts : List<&2, I.Bs()>}:
  (%e : W.Rests(_ && w, rs, ts); h)

def none.word(-k: Say(), h: {k == None{} : Say()}) -> {Maybe.is_some(&2, Ro.Say<L.Body>, k) == False{} : Bool}:
  Equal.cong(Say(), Bool, z => Maybe.is_some(&2, Ro.Say<L.Body>, z), k, None{}, h)

# LAW: role one. go: with its word it starts
def one(x: L.Launch, +f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +hb: Mi.Before(f, a, b), o: K.P2({L.Link.ask(R.Fix.l0(f)) == None{} : Maybe<&2, L.Body>}, W.Asked(R.Fix.l0(f), a, R.Fix.t(f))), +et: {W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, +er: {I.s.runs(R.Fix.l0(f), L.Who.one{}) == False{} : Bool}, +ed: {I.s.dead(R.Fix.l0(f), L.Who.one{}) == False{} : Bool},
  +wt: Ln.Waits(R.Fix.l0(f), L.Who.one{}, a), +sp: Ln.Speaks(Sl.first(f, a), L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{}))), go: So(I.s.word(R.Fix.l0(f), L.Who.one{})) -> So(I.s.runs(Pp.Launch.link(x), L.Who.one{})), h: Rg.Launched(Sd.seen(f, L.Who.one{}, R.Fix.main(f), a), x)) -> Went(f, a, b, L.Who.one{}, R.Fix.main(f), x):
  match x o go h:
    case L.Launch{+m, None{}} Tuple{+e0, +as} go1 Tuple{tk, Tuple{+hd, Tuple{+ta, Tuple{+w2, +rn}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {L.Who.one{} : L.Who}
      +t = {R.Fix.t(f) : Ro.Talk}
      +q = {hold.quiet(Sd.seen(f, w, R.Fix.main(f), a), m, hd) : R.Quiet(l, m, w)}
      +hu = {runs.user(m, w, False{}, rn) : Tl.Wordless(m, w)}
      +nw = {no.word(I.s.word(l, w), l, m, {==}, runs.runs(m, w, False{}, rn), go1) : {I.s.word(l, w) == False{} : Bool}}
      +ek = {Equal.trans(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), None{}, Kp.ask.eq(l, m, w, q), e0) : {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}}
      +ar = {asked.of(l, a, t, as) : K.P2({W.asked(a) == W.asked(t) : List<&2, I.Bs()>}, W.Rests(I.s.word(l, w) && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t)))}
      Tuple{one.mid(f, a, b, m, a, tk, hd, hb, seat.waits(m, R.Fix.d(f), w, a, ta, w2, rn), runs.dead(m, w, False{}, rn), hu, ek,
          Mi.said(m, a, t, hu, ek, et, silent(l, a, t, as, et, er, wt, nw), w2, K.p2.fst({W.asked(a) == W.asked(t) : List<&2, I.Bs()>}, W.Rests(I.s.word(l, w) && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t)), ar),
            rest.no(l, Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t), nw, K.p2.snd({W.asked(a) == W.asked(t) : List<&2, I.Bs()>}, W.Rests(I.s.word(l, w) && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t)), ar)))),
        Tuple{lower.none(l, m, hu), Tuple{word.of(m, hu), Tuple{flags.own(l, m, w, er, ed, rn), flags.same(l, m, w, L.Who.two{}, {==}, q)}}}}
    case L.Launch{+m, Some{+ss}} Tuple{+e0, +as} _ Tuple{+v, Tuple{+cs, Tuple{+eh, Tuple{hc, Tuple{tk, Tuple{+hd, Tuple{+ta, Tuple{+ev, +rn}}}}}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {L.Who.one{} : L.Who}
      +t = {R.Fix.t(f) : Ro.Talk}
      +q = {hold.quiet(Sd.seen(f, w, R.Fix.main(f), a), m, hd) : R.Quiet(l, m, w)}
      +hu = {runs.user(m, w, True{}, rn) : Tl.Wordless(m, w)}
      +ek = {Equal.trans(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), None{}, Kp.ask.eq(l, m, w, q), e0) : {L.Link.ask(m) == None{} : Maybe<&2, L.Body>}}
      +ar = {asked.of(l, a, t, as) : K.P2({W.asked(a) == W.asked(t) : List<&2, I.Bs()>}, W.Rests(I.s.word(l, w) && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t)))}
      +lf = {Lt.left(R.Fix.main(f), W.wait(a), W.rest(a)) : List<&2, I.Bs()>}
      +hv = {Lt.heard(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, Sl.heap(f)), R.Fix.main(f), R.Fix.ns(f), a, v, cs, eh, ev) : K.P2({W.rest(v) == lf : List<&2, I.Bs()>}, {W.asked(v) == W.asked(a) : List<&2, I.Bs()>})}
      +lo = {Lt.outside(L.Side.user(L.Link.side(l, w)), R.Fix.main(f), W.wait(a), W.rest(a), W.rest(t), K.p2.snd({W.asked(a) == W.asked(t) : List<&2, I.Bs()>}, W.Rests(I.s.word(l, w) && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t)), ar),
          e => silent(l, a, t, as, et, er, wt, none.word(L.Side.user(L.Link.side(l, w)), e)), Sl.first(f, a), {==}, {==}, sp) : {lf == W.rest(t) : List<&2, I.Bs()>}}
      Tuple{v, Tuple{cs, Tuple{eh, Tuple{hc, Tuple{one.mid(f, a, b, m, v, tk, hd, hb, seat.runs(m, R.Fix.d(f), w, v, ta, ev, rn), runs.dead(m, w, True{}, rn), hu, ek,
          asked.runs(m, v, t, et, runs.runs(m, w, True{}, rn), hu, ek, Equal.trans(List<&2, I.Bs()>, W.asked(v), W.asked(a), W.asked(t), K.p2.snd({W.rest(v) == lf : List<&2, I.Bs()>}, {W.asked(v) == W.asked(a) : List<&2, I.Bs()>}, hv), K.p2.fst({W.asked(a) == W.asked(t) : List<&2, I.Bs()>}, W.Rests(I.s.word(l, w) && Bool.not(I.Wait.is_begin(W.wait(a))), W.rest(a), W.rest(t)), ar)),
            Equal.trans(List<&2, I.Bs()>, W.rest(v), lf, W.rest(t), K.p2.fst({W.rest(v) == lf : List<&2, I.Bs()>}, {W.asked(v) == W.asked(a) : List<&2, I.Bs()>}, hv), lo))),
        Tuple{lower.none(l, m, hu), Tuple{word.of(m, hu), Tuple{flags.same(l, m, w, L.Who.two{}, {==}, q), Tuple{er, Tuple{ed, Tuple{runs.runs(m, w, True{}, rn), runs.dead(m, w, True{}, rn)}}}}}}}}}}}

# LAW: role two
def two(x: L.Launch, +f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +hb: Mi.Before(f, a, b), ow: Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))), +er: {I.s.runs(R.Fix.l0(f), L.Who.two{}) == False{} : Bool}, +ed: {I.s.dead(R.Fix.l0(f), L.Who.two{}) == False{} : Bool}, h: Rg.Launched(Sd.seen(f, L.Who.two{}, False{}, b), x)) -> Went(f, a, b, L.Who.two{}, False{}, x):
  match x h:
    case L.Launch{+m, None{}} Tuple{tk, Tuple{+hd, Tuple{+ta, Tuple{+w2, +rn}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {L.Who.two{} : L.Who}
      +q = {hold.quiet(Sd.seen(f, w, False{}, b), m, hd) : R.Quiet(l, m, w)}
      +hu = {runs.user(m, w, False{}, rn) : Tl.Wordless(m, w)}
      Tuple{two.mid(f, a, b, m, b, tk, hd, hb, seat.waits(m, R.Fix.d(f), w, b, ta, w2, rn), ow), Tuple{lower.same(l, m, Kp.user.eq(l, m, w, L.Who.one{}, {==}, q)), Tuple{Mi.no.word(m, w, hu), Tuple{flags.same(l, m, w, L.Who.one{}, {==}, q), flags.own(l, m, w, er, ed, rn)}}}}
    case L.Launch{+m, Some{+ss}} Tuple{+v, Tuple{+cs, Tuple{+eh, Tuple{hc, Tuple{tk, Tuple{+hd, Tuple{+ta, Tuple{+ev, +rn}}}}}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {L.Who.two{} : L.Who}
      +q = {hold.quiet(Sd.seen(f, w, False{}, b), m, hd) : R.Quiet(l, m, w)}
      +hu = {runs.user(m, w, True{}, rn) : Tl.Wordless(m, w)}
      Tuple{v, Tuple{cs, Tuple{eh, Tuple{hc, Tuple{two.mid(f, a, b, m, v, tk, hd, hb, seat.runs(m, R.Fix.d(f), w, v, ta, ev, rn), ow),
        Tuple{lower.same(l, m, Kp.user.eq(l, m, w, L.Who.one{}, {==}, q)), Tuple{Mi.no.word(m, w, hu), Tuple{flags.same(l, m, w, L.Who.one{}, {==}, q), Tuple{er, Tuple{ed, Tuple{runs.runs(m, w, True{}, rn), runs.dead(m, w, True{}, rn)}}}}}}}}}}}

# A role that is not ready has no word
# ------------------------------------

def runs.not(r: Bool, x: L.Wait, y: Ro.Wait, -os: Ro.Table(Ro.Open), -l: L.Link, e: {I.Wait.is_asking(y) == True{} : Bool}, h: So(I.is.waiting(r, x, y, os, l))) -> {r == False{} : Bool}:
  match r y e h:
    case False{} _ _ _:
      {==}
    case True{} Ro.Wait.none{} e1 _:
      K.ff({True{} == False{} : Bool}, e1)
    case True{} Ro.Wait.begin{} _ h1:
      K.ff({True{} == False{} : Bool}, h1)
    case True{} Ro.Wait.response{} _ h1:
      K.ff({True{} == False{} : Bool}, h1)
    case True{} Ro.Wait.any{_} e1 _:
      K.ff({True{} == False{} : Bool}, e1)

# a word is there: main asked for it
def word.asks(k: Say(), +f: R.Fix, h: Ln.Speaks(f, k), e: {Maybe.is_some(&2, Ro.Say<L.Body>, k) == True{} : Bool}) -> K.P2({R.Fix.main(f) == True{} : Bool}, {I.Wait.is_asking(W.wait(R.Fix.t(f))) == True{} : Bool}):
  match k h e:
    case None{} _ e1:
      K.ff(K.P2({R.Fix.main(f) == True{} : Bool}, {I.Wait.is_asking(W.wait(R.Fix.t(f))) == True{} : Bool}), e1)
    case Some{Ro.Say.begin{_}} Tuple{a, Tuple{b, _}} _:
      Tuple{a, Equal.cong(Ro.Wait, Bool, z => I.Wait.is_asking(z), W.wait(R.Fix.t(f)), Ro.Wait.begin{}, b)}
    case Some{Ro.Say.response{_}} Tuple{a, Tuple{b, _}} _:
      Tuple{a, Equal.cong(Ro.Wait, Bool, z => I.Wait.is_asking(z), W.wait(R.Fix.t(f)), Ro.Wait.response{}, b)}
    case Some{Ro.Say.submit{_, _}} x _:
      Empty.absurd(K.P2({R.Fix.main(f) == True{} : Bool}, {I.Wait.is_asking(W.wait(R.Fix.t(f))) == True{} : Bool}), x)
    case Some{Ro.Say.cancel{_}} x _:
      Empty.absurd(K.P2({R.Fix.main(f) == True{} : Bool}, {I.Wait.is_asking(W.wait(R.Fix.t(f))) == True{} : Bool}), x)
    case Some{Ro.Say.local{_}} x _:
      Empty.absurd(K.P2({R.Fix.main(f) == True{} : Bool}, {I.Wait.is_asking(W.wait(R.Fix.t(f))) == True{} : Bool}), x)
    case Some{Ro.Say.value{_, _}} x _:
      Empty.absurd(K.P2({R.Fix.main(f) == True{} : Bool}, {I.Wait.is_asking(W.wait(R.Fix.t(f))) == True{} : Bool}), x)
    case Some{Ro.Say.evict{_}} x _:
      Empty.absurd(K.P2({R.Fix.main(f) == True{} : Bool}, {I.Wait.is_asking(W.wait(R.Fix.t(f))) == True{} : Bool}), x)
    case Some{Ro.Say.welcome{_}} x _:
      Empty.absurd(K.P2({R.Fix.main(f) == True{} : Bool}, {I.Wait.is_asking(W.wait(R.Fix.t(f))) == True{} : Bool}), x)

# what the word makes: role one is idle, and waits for the user
def Ripe(-l: L.Link) -> Data:
  K.P2(So(L.Side.is_idle(L.Link.side(l, L.Who.one{}))), So(I.is_user(L.Side.wait(L.Link.side(l, L.Who.one{})))))

def ripe.of(+l: L.Link, +a: Ro.Talk, +ey: {I.Wait.is_asking(W.wait(a)) == True{} : Bool}, +ed: {I.s.dead(l, L.Who.one{}) == False{} : Bool}, h: So(I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(L.Link.side(l, L.Who.one{})), W.wait(a), W.open(a), l))) -> Ripe(l):
  +s = {L.Link.side(l, L.Who.one{}) : L.Side}
  +hh = {h : So(I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(s), W.wait(a), W.open(a), l))}
  +er = {runs.not(I.s.runs(l, L.Who.one{}), L.Side.wait(s), W.wait(a), W.open(a), l, ey, hh) : {I.s.runs(l, L.Who.one{}) == False{} : Bool}}
  Tuple{Sd.idle.of(s, er, ed), Equal.trans(Bool, I.is_user(L.Side.wait(s)), I.Wait.is_asking(W.wait(a)), True{}, user.asks(L.Side.wait(s), W.wait(a), W.open(a), l, (%er : So(I.is.waiting(_, L.Side.wait(s), W.wait(a), W.open(a), l)); hh)), ey)}

def ripe.at(+f: R.Fix, +a: Ro.Talk, h: K.P2({R.Fix.main(f) == True{} : Bool}, {I.Wait.is_asking(W.wait(a)) == True{} : Bool}), nd: Su.Fa(R.Fix.main(f) && I.s.dead(R.Fix.l0(f), L.Who.one{})), sa: Ps.Seat(R.Fix.l0(f), R.Fix.d(f), L.Who.one{}, a)) -> Ripe(R.Fix.l0(f)):
  match h:
    case Tuple{+em, +ey}:
      +l = {R.Fix.l0(f) : L.Link}
      +ed = {(%em : Su.Fa(_ && I.s.dead(l, L.Who.one{})); nd) : {I.s.dead(l, L.Who.one{}) == False{} : Bool}}
      ripe.of(l, a, ey, ed, K.p2.snd(Ta.Talks(l, R.Fix.d(f), L.Who.one{}, a), So(I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(L.Link.side(l, L.Who.one{})), W.wait(a), W.open(a), l)), Rk.unless.no(I.s.dead(l, L.Who.one{}), Se.Sat(l, R.Fix.d(f), L.Who.one{}, a), ed, sa)))

def ripe(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, hb: Mi.Before(f, a, b), +e: So(I.s.word(R.Fix.l0(f), L.Who.one{}))) -> Ripe(R.Fix.l0(f)):
  match hb:
    case Tuple{_, Tuple{_, Tuple{nd, Tuple{Tuple{sa, _}, Tuple{_, Tuple{_, sp}}}}}}:
      ripe.at(f, a, word.asks(L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{})), Sl.first(f, a), sp, e), nd, sa)

def ripe.ready(+l: L.Link, +e: So(I.s.word(l, L.Who.one{})), h: Ripe(l)) -> So(L.Link.is_ready(l, L.Who.one{})):
  match h:
    case Tuple{+i, +u}:
      +s = {L.Link.side(l, L.Who.one{}) : L.Side}
      Gd.ready(L.Side.is_idle(s), L.Side.hears(s), L.Wait.is_none(L.Side.wait(s)) && ((L.Link.main(l) && True{}) || Nat.is_lt(0n, L.Side.count(s))), i, Gw.hears(s, u, e))

def word.idle(b: Bool, +f: R.Fix, +a: Ro.Talk, +b1: Ro.Talk, +hb: Mi.Before(f, a, b1), +eb: {I.s.word(R.Fix.l0(f), L.Who.one{}) == b : Bool}, er: {L.Link.is_ready(R.Fix.l0(f), L.Who.one{}) == False{} : Bool}) -> {I.s.word(R.Fix.l0(f), L.Who.one{}) == False{} : Bool}:
  match b:
    case False{}:
      eb
    case True{}:
      +l = {R.Fix.l0(f) : L.Link}
      K.ff({I.s.word(l, L.Who.one{}) == False{} : Bool}, Equal.trans(Bool, False{}, L.Link.is_ready(l, L.Who.one{}), True{}, Equal.sym(Bool, L.Link.is_ready(l, L.Who.one{}), False{}, er), ripe.ready(l, eb, ripe(f, a, b1, hb, eb))))

# With the word it starts
# -----------------------

def link.is(x: L.Launch) -> {G.Launch.link(x) == Pp.Launch.link(x) : L.Link}:
  match x:
    case L.Launch{_, _}:
      {==}

def goes.of(+l: L.Link, +er: {L.Link.is_ready(l, L.Who.one{}) == True{} : Bool}, +e: So(I.s.word(l, L.Who.one{})), h: Ripe(l)) -> So(I.s.runs(Pp.Launch.link(L.Link.launch.if(True{}, l, L.Who.one{})), L.Who.one{})):
  match h:
    case Tuple{i, u}:
      %er : So(I.s.runs(Pp.Launch.link(L.Link.launch.if(_, l, L.Who.one{})), L.Who.one{}))
      %link.is(L.Link.launch(l, L.Who.one{})) : So(I.s.runs(_, L.Who.one{}))
      Gw.word(l)(i)(u)(e)

# A role that is ready
# --------------------

def fine(-f: R.Fix, h: Sl.Stands(f)) -> K.P2(St.Fine(R.Fix.l0(f), Rw.base(f), Nil{}, 0n, 0n), Bl.Blocks(R.Fix.l0(f), R.mean(f))):
  match h:
    case Tuple{x, Tuple{y, _}}:
      Tuple{x, y}

def one.ready(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), +hb: Mi.Before(f, a, b), ow: Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))), +er: {L.Link.is_ready(R.Fix.l0(f), L.Who.one{}) == True{} : Bool}) -> Went(f, a, b, L.Who.one{}, R.Fix.main(f), L.Link.launch.if(True{}, R.Fix.l0(f), L.Who.one{})):
  match hb:
    case Tuple{+st, Tuple{+em, Tuple{+nd, Tuple{Tuple{+sa, +sb}, Tuple{+et, Tuple{+ek, +sp}}}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {L.Who.one{} : L.Who}
      +s = {L.Link.side(l, w) : L.Side}
      +aw = {K.and.l(L.Side.is_idle(s), L.Side.hears(s) || (L.Wait.is_none(L.Side.wait(s)) && ((L.Link.main(l) && True{}) || Nat.is_lt(0n, L.Side.count(s)))), er) : R.Awake(l, w)}
      +rn = {Sd.awake.runs(l, w, aw) : {I.s.runs(l, w) == False{} : Bool}}
      +dn = {Sd.awake.dead(l, w, aw) : {I.s.dead(l, w) == False{} : Bool}}
      +sat = {Rk.unless.no(I.s.dead(l, w), Se.Sat(l, R.Fix.d(f), w, a), dn, sa) : Se.Sat(l, R.Fix.d(f), w, a)}
      +ta = {K.p2.fst(Ta.Talks(l, R.Fix.d(f), w, a), So(I.is.waiting(I.s.runs(l, w), L.Side.wait(s), W.wait(a), W.open(a), l)), sat) : Ta.Talks(l, R.Fix.d(f), w, a)}
      +wt = {(%rn : So(I.is.waiting(_, L.Side.wait(s), W.wait(a), W.open(a), l)); K.p2.snd(Ta.Talks(l, R.Fix.d(f), w, a), So(I.is.waiting(I.s.runs(l, w), L.Side.wait(s), W.wait(a), W.open(a), l)), sat)) : Ln.Waits(l, w, a)}
      +fb = {fine(f, st) : K.P2(St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), Bl.Blocks(l, R.mean(f)))}
      one(L.Link.launch.if(True{}, l, w), f, a, b, Tuple{st, Tuple{em, Tuple{nd, Tuple{Tuple{sa, sb}, Tuple{et, Tuple{ek, sp}}}}}}, owes(L.Link.ask(l), f, a, er, ow), et, rn, dn, wt, sp,
        +e => goes.of(l, er, e, ripe(f, a, b, Tuple{st, Tuple{em, Tuple{nd, Tuple{Tuple{sa, sb}, Tuple{et, Tuple{ek, sp}}}}}}, e)),
        Rg.launch(Sd.seen(f, w, R.Fix.main(f), a), l, {==}, K.p2.fst(St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), Bl.Blocks(l, R.mean(f)), fb), K.p2.snd(St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), Bl.Blocks(l, R.mean(f)), fb), aw, ta, wt, sp, {==}, Mi.mains.one(f, a, em), tk))

def two.ready(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), +hb: Mi.Before(f, a, b), ow: Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))), +er: {L.Link.is_ready(R.Fix.l0(f), L.Who.two{}) == True{} : Bool}) -> Went(f, a, b, L.Who.two{}, False{}, L.Link.launch.if(True{}, R.Fix.l0(f), L.Who.two{})):
  match hb:
    case Tuple{+st, Tuple{+em, Tuple{+nd, Tuple{Tuple{+sa, +sb}, +r}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +w = {L.Who.two{} : L.Who}
      +s = {L.Link.side(l, w) : L.Side}
      +aw = {K.and.l(L.Side.is_idle(s), L.Side.hears(s) || (L.Wait.is_none(L.Side.wait(s)) && ((L.Link.main(l) && False{}) || Nat.is_lt(0n, L.Side.count(s)))), er) : R.Awake(l, w)}
      +rn = {Sd.awake.runs(l, w, aw) : {I.s.runs(l, w) == False{} : Bool}}
      +dn = {Sd.awake.dead(l, w, aw) : {I.s.dead(l, w) == False{} : Bool}}
      +sat = {Rk.unless.no(I.s.dead(l, w), Se.Sat(l, R.Fix.d(f), w, b), dn, sb) : Se.Sat(l, R.Fix.d(f), w, b)}
      +ta = {K.p2.fst(Ta.Talks(l, R.Fix.d(f), w, b), So(I.is.waiting(I.s.runs(l, w), L.Side.wait(s), W.wait(b), W.open(b), l)), sat) : Ta.Talks(l, R.Fix.d(f), w, b)}
      +wt = {(%rn : So(I.is.waiting(_, L.Side.wait(s), W.wait(b), W.open(b), l)); K.p2.snd(Ta.Talks(l, R.Fix.d(f), w, b), So(I.is.waiting(I.s.runs(l, w), L.Side.wait(s), W.wait(b), W.open(b), l)), sat)) : Ln.Waits(l, w, b)}
      +fb = {fine(f, st) : K.P2(St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), Bl.Blocks(l, R.mean(f)))}
      two(L.Link.launch.if(True{}, l, w), f, a, b, Tuple{st, Tuple{em, Tuple{nd, Tuple{Tuple{sa, sb}, r}}}}, ow, rn, dn,
        Rg.launch(Sd.seen(f, w, False{}, b), l, {==}, K.p2.fst(St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), Bl.Blocks(l, R.mean(f)), fb), K.p2.snd(St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), Bl.Blocks(l, R.mean(f)), fb), aw, ta, wt,
          (%Equal.sym(Say(), L.Side.user(s), None{}, Sd.word.two(f, st)) : Ln.Speaks(Sd.seen(f, w, False{}, b), _); Unit{}), {==}, Mi.mains.two(f, b), tk))

# Ready or not
# ------------

def mid.of(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), hb: Mi.Before(f, a, b), ow: Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f)))) -> Ps.Mid(Kp.to(f, R.Fix.l0(f)), a, b):
  match hb:
    case Tuple{Tuple{fl, Tuple{bl, Tuple{hp, r}}}, Tuple{em, Tuple{nd, Tuple{Tuple{sa, sb}, Tuple{et, Tuple{ek, sp}}}}}}:
      Tuple{Tuple{tk, Tuple{Tuple{fl, Tuple{bl, Tuple{hp, r}}}, Tuple{em, Tuple{nd, Tuple{sa, sb}}}}}, Tuple{Tuple{et, Tuple{ek, Kp.speaks(L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{})), f, R.Fix.l0(f), a, sp)}},
        Kp.owes(L.Link.ask(R.Fix.l0(f)), f, R.Fix.l0(f), a, {==}, {==}, ow)}}

def stays(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, -mn: Bool, tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), hb: Mi.Before(f, a, b), ow: Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))), nw: {I.s.word(R.Fix.l0(f), w) == False{} : Bool}) -> Went(f, a, b, w, mn, L.Launch{R.Fix.l0(f), None{}}):
  Tuple{mid.of(f, a, b, tk, hb, ow), Tuple{lower.same(R.Fix.l0(f), R.Fix.l0(f), {==}), Tuple{nw, Tuple{Tuple{{==}, {==}}, Tuple{{==}, {==}}}}}}

def one.if(c: Bool, +f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), +hb: Mi.Before(f, a, b), ow: Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))), +er: {L.Link.is_ready(R.Fix.l0(f), L.Who.one{}) == c : Bool}) -> Went(f, a, b, L.Who.one{}, R.Fix.main(f), L.Link.launch.if(c, R.Fix.l0(f), L.Who.one{})):
  match c:
    case True{}:
      one.ready(f, a, b, tk, hb, ow, er)
    case False{}:
      stays(f, a, b, L.Who.one{}, R.Fix.main(f), tk, hb, ow, word.idle(I.s.word(R.Fix.l0(f), L.Who.one{}), f, a, b, hb, {==}, er))

def before.stands(-f: R.Fix, -a: Ro.Talk, -b: Ro.Talk, h: Mi.Before(f, a, b)) -> Sl.Stands(f):
  match h:
    case Tuple{x, _}:
      x

def two.if(c: Bool, +f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, tk: Tk.Tokens(R.Fix.r(f), R.Fix.l0(f), R.Fix.d(f)), +hb: Mi.Before(f, a, b), ow: Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f))), +er: {L.Link.is_ready(R.Fix.l0(f), L.Who.two{}) == c : Bool}) -> Went(f, a, b, L.Who.two{}, False{}, L.Link.launch.if(c, R.Fix.l0(f), L.Who.two{})):
  match c:
    case True{}:
      two.ready(f, a, b, tk, hb, ow, er)
    case False{}:
      stays(f, a, b, L.Who.two{}, False{}, tk, hb, ow, Mi.no.word(R.Fix.l0(f), L.Who.two{}, Sd.word.two(f, before.stands(f, a, b, hb))))

# The text of pair_parts.bend
# ---------------------------

def sized(+ds: Ps.Dues, +l: L.Link, +m: L.Link, -h: Sz.Heap(), hs: Ps.Small(ds, l), ks: Ls.Same(l, m), lw: Lower(l, m), fw: Sz.Word.fits(h, L.Side.user(L.Link.side(l, L.Who.one{})))) -> Ps.Sized(ds, h, m):
  match lw:
    case Tuple{a, b}:
      Tuple{Ls.small(ds, l, m, hs, ks, a), lower.fits(L.Side.user(L.Link.side(m, L.Who.one{})), L.Side.user(L.Link.side(l, L.Who.one{})), h, b, fw)}

# n: how long the row may be
def give(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +ds: Ps.Dues, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +bs: L.Dict(T.Bytes()), +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, -mn: Bool, -n: Nat, x: L.Launch, h: Went(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, a, b, w, mn, x),
  em: {mn == Pp.leads(Pp.Env{r, main, ns, ds}, w) : Bool}, hs: Ps.Small(ds, l), fw: Sz.Word.fits(Ne.Heap{names, bs}, L.Side.user(L.Link.side(l, L.Who.one{}))), ks: Ls.Same(l, Pp.Launch.link(x)), rb: Sz.Row.fits(Ne.Heap{names, bs}, Sz.Launch.row(x), n), ft: @+k: Nat -> {Nat.is_le(k, n) == True{} : Bool} -> Ps.Fits(Pp.due(Pp.Env{r, main, ns, ds}, w), k)) ->
  Pp.Launched(Pp.Env{r, main, ns, ds}, t, l, Ne.Heap{names, bs}, a, b, w, x):
  match x h em ks rb:
    case L.Launch{+m, None{}} Tuple{md, Tuple{+lw, fl}} _ +ks1 _:
      Tuple{Tuple{d, Tuple{g, Tuple{z, Tuple{o, Tuple{md, sized(ds, l, m, Ne.Heap{names, bs}, hs, ks1, lw, fw)}}}}}, fl}
    case L.Launch{+m, Some{+ss}} Tuple{+v, Tuple{+cs, Tuple{eh, Tuple{hc, Tuple{md, Tuple{+lw, fl}}}}}} em1 +ks1 rb1:
      Tuple{v, Tuple{cs, Tuple{(%em1 : {Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, Ne.Heap{names, bs}), _, ns, Pp.pick(w, a, b)) == Some{Ro.Heard{v, cs}} : Maybe<&2, Ro.Heard>}; eh), Tuple{hc, Tuple{ft(Ro.size(Ro.Says.bytes(Ne.Says.of(~T.Bytes(), ~Nil{}, ss, Ne.Heap{names, bs}))))(rb1),
        Tuple{Tuple{d, Tuple{g, Tuple{z, Tuple{o, Tuple{md, sized(ds, l, m, Ne.Heap{names, bs}, hs, ks1, lw, fw)}}}}}, fl}}}}}}

def counts(+f: R.Fix, +l: L.Link, h: St.Fine(l, Rw.base(f), Nil{}, 0n, 0n)) -> W.Counts(l):
  Ls.counts(l, Rw.base(f), h)

def word.fits(+h: Sz.Heap(), -k: Say(), e: {k == None{} : Say()}) -> Sz.Word.fits(h, k):
  %Equal.sym(Say(), k, None{}, e) : Sz.Word.fits(h, _)
  {==}

def small.two(+l: L.Link, h: Tl.Wordless(l, L.Who.two{})) -> {Nat.is_le(Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.two{}))), Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{})))) == True{} : Bool}:
  %Equal.sym(Say(), L.Side.user(L.Link.side(l, L.Who.two{})), None{}, h) : {Nat.is_le(Sz.Word.size(_), Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{})))) == True{} : Bool}
  K.le.of_zero(Sz.Word.size(L.Side.user(L.Link.side(l, L.Who.one{}))))

def at.one(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +ds: Ps.Dues, +cv: Ps.Covers(ds), +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +bs: L.Dict(T.Bytes()), +a: Ro.Talk, +b: Ro.Talk, +hs: Ps.Small(ds, l), +fs: Sz.Shapes.fit(Ne.Heap{names, bs}, l), +fw: Sz.Word.fits(Ne.Heap{names, bs}, L.Side.user(L.Link.side(l, L.Who.one{}))),
  h: Tk.Tokens(r, l, d) & Mi.Before(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, a, b) & Ps.Owes(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, a, L.Link.ask(l))) -> Pp.Launched(Pp.Env{r, main, ns, ds}, t, l, Ne.Heap{names, bs}, a, b, L.Who.one{}, L.Link.launch(l, L.Who.one{})):
  match h:
    case Tuple{tk, Tuple{+hb, ow}}:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs} : R.Fix}
      +w = {L.Who.one{} : L.Who}
      +hp = {Ne.Heap{names, bs} : Pp.Heap()}
      +n = {Sz.Row.most(L.Link.cap(l), Sz.Word.size(L.Side.user(L.Link.side(l, w))), Sz.turns(l)) : Nat}
      +fb = {fine(f, before.stands(f, a, b, hb)) : K.P2(St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), Bl.Blocks(l, R.mean(f)))}
      +hc = {counts(f, l, K.p2.fst(St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), Bl.Blocks(l, R.mean(f)), fb)) : W.Counts(l)}
      give(r, main, ns, ds, t, l, d, g, z, o, names, bs, a, b, w, main, n, L.Link.launch(l, w), one.if(L.Link.is_ready(l, w), f, a, b, tk, hb, ow, {==}), {==}, hs, fw, Ls.kept(L.Link.is_ready(l, w), l, w, hp, fs), Sr.row(l, w, hp)(fs)(fw),
        +k => q => Ls.fits(ds, w, l, k, K.le.refl(Sz.Word.size(L.Side.user(L.Link.side(l, w)))), cv, hs, hc, q))

def at.two(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +ds: Ps.Dues, +cv: Ps.Covers(ds), +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +bs: L.Dict(T.Bytes()), +a: Ro.Talk, +b: Ro.Talk, +hs: Ps.Small(ds, l), +fs: Sz.Shapes.fit(Ne.Heap{names, bs}, l), +fw: Sz.Word.fits(Ne.Heap{names, bs}, L.Side.user(L.Link.side(l, L.Who.one{}))),
  h: Tk.Tokens(r, l, d) & Mi.Before(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, a, b) & Ps.Owes(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, a, L.Link.ask(l))) -> Pp.Launched(Pp.Env{r, main, ns, ds}, t, l, Ne.Heap{names, bs}, a, b, L.Who.two{}, L.Link.launch(l, L.Who.two{})):
  match h:
    case Tuple{tk, Tuple{+hb, ow}}:
      +f = {R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs} : R.Fix}
      +w = {L.Who.two{} : L.Who}
      +hp = {Ne.Heap{names, bs} : Pp.Heap()}
      +n = {Sz.Row.most(L.Link.cap(l), Sz.Word.size(L.Side.user(L.Link.side(l, w))), Sz.turns(l)) : Nat}
      +st = {before.stands(f, a, b, hb) : Sl.Stands(f)}
      +nw = {Sd.word.two(f, st) : Tl.Wordless(l, w)}
      +fb = {fine(f, st) : K.P2(St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), Bl.Blocks(l, R.mean(f)))}
      +hc = {counts(f, l, K.p2.fst(St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), Bl.Blocks(l, R.mean(f)), fb)) : W.Counts(l)}
      give(r, main, ns, ds, t, l, d, g, z, o, names, bs, a, b, w, False{}, n, L.Link.launch(l, w), two.if(L.Link.is_ready(l, w), f, a, b, tk, hb, ow, {==}), {==}, hs, fw, Ls.kept(L.Link.is_ready(l, w), l, w, hp, fs), Sr.row(l, w, hp)(fs)(word.fits(hp, L.Side.user(L.Link.side(l, w)), nw)),
        +k => q => Ls.fits(ds, w, l, k, small.two(l, nw), cv, hs, hc, q))

def fit(+f: R.Fix, h: Sl.Stands(f)) -> Sz.Shapes.fit(Sl.heap(f), R.Fix.l0(f)):
  match h:
    case Tuple{fl, Tuple{_, Tuple{Tuple{_, sz}, _}}}:
      Pf.shapes(R.Fix.l0(f), R.Fix.names(f), R.Fix.b(f), R.Fix.h(f), Pr.nodes.of(R.Fix.l0(f), R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), fl), sz)

def at.of(w: L.Who, rl: Rk.is.role(w), +r: Ro.Run, +main: Bool, +ns: Bo.Names, +ds: Ps.Dues, +cv: Ps.Covers(ds), +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +bs: L.Dict(T.Bytes()), +a: Ro.Talk, +b: Ro.Talk, sm: Ps.Sized(ds, Ne.Heap{names, bs}, l), +fs: Sz.Shapes.fit(Ne.Heap{names, bs}, l),
  h: Tk.Tokens(r, l, d) & Mi.Before(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, a, b) & Ps.Owes(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, a, L.Link.ask(l))) -> Pp.Launched(Pp.Env{r, main, ns, ds}, t, l, Ne.Heap{names, bs}, a, b, w, L.Link.launch(l, w)):
  match w rl sm:
    case L.Who.one{} _ Tuple{+hs, +fw}:
      at.one(r, main, ns, ds, cv, t, l, d, g, z, o, names, bs, a, b, hs, fs, fw, h)
    case L.Who.two{} _ Tuple{+hs, +fw}:
      at.two(r, main, ns, ds, cv, t, l, d, g, z, o, names, bs, a, b, hs, fs, fw, h)
    case L.Who.out{} x _:
      Empty.absurd(Pp.Launched(Pp.Env{r, main, ns, ds}, t, l, Ne.Heap{names, bs}, a, b, L.Who.out{}, L.Link.launch(l, L.Who.out{})), x)

def at(w: L.Who, rl: Rk.is.role(w), +r: Ro.Run, +main: Bool, +ns: Bo.Names, +ds: Ps.Dues, +cv: Ps.Covers(ds), +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +z: I.Ranks(), +o: I.Ranks(), +names: L.Supply, +bs: L.Dict(T.Bytes()), +a: Ro.Talk, +b: Ro.Talk, sm: Ps.Sized(ds, Ne.Heap{names, bs}, l),
  h: Tk.Tokens(r, l, d) & Mi.Before(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, a, b) & Ps.Owes(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, a, L.Link.ask(l))) -> Pp.Launched(Pp.Env{r, main, ns, ds}, t, l, Ne.Heap{names, bs}, a, b, w, L.Link.launch(l, w)):
  match h:
    case Tuple{tk, Tuple{+hb, ow}}:
      at.of(w, rl, r, main, ns, ds, cv, t, l, d, g, z, o, names, bs, a, b, sm, fit(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, before.stands(R.Fix{r, main, t, l, L.Who.out{}, d, g, z, o, ns, names, bs}, a, b, hb)), Tuple{tk, Tuple{hb, ow}})

def launch(e: Pp.Env, +cv: Ps.Covers(Pp.Env.d(e)), +t: Ro.Talk, +l: L.Link, h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, w: L.Who, rl: Rk.is.role(w), g: Pp.Good(e, t, l, h, a, b)) -> Pp.Launched(e, t, l, h, a, b, w, L.Link.launch(l, w)):
  match e cv h g:
    case Pp.Env{+r, +main, +ns, +ds} +cv1 Ne.Heap{+names, +bs} Tuple{+d, Tuple{+k, Tuple{+z, Tuple{+o, Tuple{md, sm}}}}}:
      at(w, rl, r, main, ns, ds, cv1, t, l, d, k, z, o, names, bs, a, b, sm, Mi.before(R.Fix{r, main, t, l, L.Who.out{}, d, k, z, o, ns, names, bs}, a, b, md))

# LAW: Launch of pair_parts.bend
def proven(-u: Unit) -> Pp.Launch(u):
  +e => cv => +t => +l => +h => +a => +b => +w => rl => g => launch(e, cv, t, l, h, a, b, w, rl, g)
