# A role ends, and the pair goes on
# =================================
#
# The part Fell of pair_parts.bend, from Mid to Mid (pair_state.bend). w is the role that ends. It is not the main of the pair, so no word of the user and no request goes with it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./atoms.bend as At
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./rest_end.bend as Rd
import ./release_run.bend as Rn
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as En
import ./died.bend as Di
import ./dies.bend as Dy
import ./sees.bend as Se
import ./supply.bend as Su
import ./grows.bend as Gr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./rows.bend as R
import ./line.bend as Ln
import ./row_start.bend as Rw
import ./row_end.bend as Re3
import ./roles.bend as Rk
import ./says_law.bend as Sl
import ./pair_awake.bend as Aw
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp
import ./pair_keep.bend as Kp
import ./pair_quiet.bend as Pq
import ./pair_calm.bend as Pc
import ./pair_p_quiet.bend as Pn
import ./pair_p_ends.bend as Pe

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def not_out(w: L.Who, r: Rk.is.role(w)) -> So(Bool.not(L.Who.is_same(w, L.Who.out{}))):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      Empty.absurd(So(False{}), r)

def no.out(w: L.Who, r: Rk.is.role(w)) -> {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}:
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      Empty.absurd({True{} == False{} : Bool}, r)

# What the others see of it
# -------------------------

# all that a step of w leaves
def Left(-d: I.Items(), -l: L.Link, -m: L.Link, +w: L.Who) -> Data:
  K.P2(Ta.Others(d, l, m, w), K.P2(R.Quiet(l, m, w), Rn.Fewer(l, m)))

def left.then(+d: I.Items(), +l: L.Link, +m: L.Link, +n: L.Link, +w: L.Who, a: Left(d, l, m, w), b: Left(d, m, n, w)) -> Left(d, l, n, w):
  match a b:
    case Tuple{+o1, Tuple{+q1, +w1}} Tuple{+o2, Tuple{+q2, +w2}}:
      Tuple{Ts.others.then(d, l, m, n, w, o1, o2), Tuple{R.quiet.then(l, m, n, w, q1, q2), Rn.fewer.then(l, m, n, w1, w2)}}

def left.set(+d: I.Items(), +l: L.Link, +w: L.Who, +s: L.Side) -> Left(d, l, L.Link.set(l, w, s), w):
  Tuple{Ts.others.set(d, l, w, s), Tuple{R.quiet.set(l, w, s), Re3.shapes.set(l, w, s)}}

def left.turn(+d: I.Items(), +l: L.Link, +m: L.Link, +cut: L.Us(), +done: L.Us(), +w: L.Who, +t: Tc.Turn(l, m, cut, done), o: Ta.Others(d, l, m, w)) -> Left(d, l, m, w):
  Tuple{o, Tuple{R.quiet.turn(False{}, l, m, cut, done, w, t), R.fewer.calm(l, m, R.turn.calm(False{}, l, m, cut, done, t))}}

def left.hush(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}, k: Rn.Fewer(l, m)) -> Left(d, l, m, w):
  Tuple{Ts.others.hush(d, l, m, w, e), Tuple{Rw.quiet.hush(l, m, w, e), k}}

type Gone is Data:
  Gone{l: L.Link, m: L.Link, d: I.Items(), w: L.Who}

# r: the run
def Ends(+r: Ro.Run, -l: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who) -> Type:
  Left(d, l, m, w) & (Tk.Tokens(r, l, d) -> Tk.Tokens(r, m, d))

# the three pieces of Di.Died together
def ends.of(+r: Ro.Run, +l: L.Link, +w: L.Who, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +oa: Ta.Others(d, Di.ended(l, w), Di.undone(l, w), w), +ob: Ta.Others(d, Di.undone(l, w), Di.closed(l, w), w), x: Di.Died(l, w, m, d, g, h)) -> Ends(r, l, m, d, w):
  match x:
    case Tuple{_, Tuple{Tuple{+t, +u}, Tuple{+e, +k}}}:
      +a = {Di.ended(l, w) : L.Link}
      +b = {Di.undone(l, w) : L.Link}
      +c = {Di.closed(l, w) : L.Link}
      +c1 = {En.cuts(Di.works(l, w), a) : L.Us()}
      +d1 = {Fr.undone(Di.works(l, w)) : L.Us()}
      +c2 = {Fr.undone(Di.offered(b, w)) : L.Us()}
      Tuple{left.then(d, l, a, m, w, left.set(d, l, w, L.Side.end(L.Link.side(l, w))), left.then(d, a, b, m, w, left.turn(d, a, b, c1, d1, w, t, oa), left.then(d, b, c, m, w, left.turn(d, b, c, c2, Nil{}, w, u, ob), left.hush(d, c, m, w, e, k)))),
        z => Ln.tokens.calls(r, c, m, d, Rn.calls.eq(c, m, e), Tk.turn(r, b, c, d, c2, Nil{}, u, Tk.turn(r, a, b, d, c1, d1, t, Ln.tokens.calls(r, l, a, d, At.set.calls(l, w, L.Side.end(L.Link.side(l, w))), z))))}

def fine.of(-l: L.Link, -w: L.Who, -m: L.Link, -d: I.Items(), -g: I.Ranks(), -h: I.Ranks(), x: Di.Died(l, w, m, d, g, h)) -> St.Fine(m, Di.whole(d, g, h), Nil{}, 0n, 0n):
  match x:
    case Tuple{f, _}:
      f

# the values up to the last turn are those of Di.died
def ends(+r: Ro.Run, +l: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +hw: Cs.So(Bool.not(L.Who.is_same(w, L.Who.out{}))), +hu: {Rd.user(Re.seen(l), w) == Nil{} : L.Us()}, +f: St.Fine(l, Di.whole(d, g, h), Nil{}, 0n, 0n)) -> Ends(r, l, L.Link.died(l, w), d, w):
  +s = {L.Link.side(l, w) : L.Side}
  +v = {Rd.nodes(s) : L.Us()}
  +a = {Di.ended(l, w) : L.Link}
  +b = {Di.undone(l, w) : L.Link}
  +q = {Di.mid(d, g, Re.Held{h, v}, I.Due{Some{w}, None{}}) : St.Mid}
  +x = {I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{Some{w}, None{}}} : I.X}
  +es = {Di.end.side(l, w, L.Side.end(s)) : {L.Link.side(a, w) == L.Side.end(s) : L.Side}}
  +ew = {Equal.trans(L.Marks(), L.Side.work(L.Link.side(a, w)), L.Side.work(L.Side.end(s)), L.Side.work(s), Equal.cong(L.Side, L.Marks(), z => L.Side.work(z), L.Link.side(a, w), L.Side.end(s), es), Di.end.work(s)) : {L.Side.work(L.Link.side(a, w)) == L.Side.work(s) : L.Marks()}}
  +ec = {Equal.cong(L.Marks(), L.Us(), z => Tr.Tree.keys(~Unit, z), L.Side.work(L.Link.side(a, w)), L.Side.work(s), ew) : {Di.works(a, w) == Di.works(l, w) : L.Us()}}
  +fa = {Tuple{Dy.dies(l, d, g, w, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, Di.spots(l, Di.whole(d, g, h), Nil{}, 0n, 0n, f), hw), Rd.end.rest(l, w, h, 0n, 0n, hu, Di.rests(l, Di.whole(d, g, h), Nil{}, 0n, 0n, f))} : St.Fine(a, q, Nil{}, 0n, 0n)}
  +fw = {Di.fit.work(L.Link.side(a, w), Rs.fitted.at(a, w, Di.fits(a, q, Nil{}, 0n, 0n, fa))) : Ks.Fit(Unit, L.Side.work(L.Link.side(a, w)))}
  +mu = {(%Equal.sym(L.Side, L.Link.side(a, w), L.Side.end(s), es) : Cs.So(En.mute(Tc.calm.side(_))); Di.end.mute(s)) : Cs.So(En.mute(Tc.calm.side(L.Link.side(a, w))))}
  +oc = {(%ec : En.Of(a, _, w); Di.all.of(a, d, g, x, w, Di.spots(a, q, Nil{}, 0n, 0n, fa), fw)) : En.Of(a, Di.works(l, w), w)}
  +t1 = {En.end.all(Di.works(l, w), a, q, Nil{}, w, 0n, oc, mu, fa) : Fr.Then(a, b, q, Nil{}, 0n, 0n, En.cuts(Di.works(l, w), a), Fr.undone(Di.works(l, w)))}
  +tb = {Fr.then.turn(a, b, q, Nil{}, 0n, 0n, En.cuts(Di.works(l, w), a), Fr.undone(Di.works(l, w)), t1) : Tc.Turn(a, b, En.cuts(Di.works(l, w), a), Fr.undone(Di.works(l, w)))}
  +fb = {Fr.then.fine(a, b, q, Nil{}, 0n, 0n, En.cuts(Di.works(l, w), a), Fr.undone(Di.works(l, w)), t1) : St.Fine(b, q, Nil{}, 0n, 0n)}
  +fo = {Di.fit.open(L.Link.side(b, w), Rs.fitted.at(b, w, Di.fits(b, q, Nil{}, 0n, 0n, fb))) : Ks.Fit(U32, Di.opens(b, w))}
  ends.of(r, l, w, L.Link.died(l, w), d, g, h, Pe.end.all(Di.works(l, w), a, d, g, Re.Held{h, v}, Nil{}, None{}, I.Due{Some{w}, None{}}, w, 0n, oc, mu, fa),
    Pe.close.all(Di.offered(b, w), b, d, g, Re.Held{h, v}, Nil{}, None{}, I.Due{Some{w}, None{}}, w, 0n, Di.all.from(b, d, g, x, w, Di.spots(b, q, Nil{}, 0n, 0n, fb), fo), hw, En.mute.turn(a, b, En.cuts(Di.works(l, w), a), Fr.undone(Di.works(l, w)), w, tb, mu), fb),
    Di.died(l, w, d, g, h, hw, hu, f))

# The word of the user
# --------------------

# w is not the main of a main pair
def Lead(b: Bool, w: L.Who) -> Bool:
  b && L.Who.is_same(w, L.Who.one{})

def no.and(b: Bool) -> {(b && False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def word.of(a: Bool, b: Bool, c: Bool, -u: Bool, hl: {(b && c) == False{} : Bool}, h: So(Tt.so(a, b && (c && u)))) -> So(Bool.not(a)):
  match a b c:
    case False{} _ _:
      {==}
    case True{} True{} True{}:
      K.ft(So(False{}), hl)
    case True{} True{} False{}:
      h
    case True{} False{} _:
      h

# so no word is for it, and it does not wait for one
def word.no(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +hl: {Lead(L.Link.main(l), w) == False{} : Bool}, +old: W.Spots(y => I.Local(l, d, g, I.X.none(), y))) -> So(Bool.not(I.s.word(l, w) || (I.s.waits_user(l, w) && Bool.not(I.s.runs(l, w))))):
  word.of(I.s.word(l, w) || (I.s.waits_user(l, w) && Bool.not(I.s.runs(l, w))), L.Link.main(l), L.Who.is_same(w, L.Who.one{}), I.s.waits_user(l, w), hl, Ge.word(l, d, g, I.X.none(), old, w, 0, 0, 0))

def user.none(m: Maybe<&2, Ro.Say<L.Body>>, -b: Bool, h: So(Bool.not(Maybe.is_some(&2, Ro.Say<L.Body>, m) || b))) -> {m == None{} : Maybe<&2, Ro.Say<L.Body>>}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      K.ff({Some{x} == None{} : Maybe<&2, Ro.Say<L.Body>>}, h)

def user.seen(+l: L.Link, w: L.Who, r: Rk.is.role(w), h: {L.Side.user(L.Link.side(l, w)) == None{} : Maybe<&2, Ro.Say<L.Body>>}) -> {Rd.user(Re.seen(l), w) == Nil{} : L.Us()}:
  match w:
    case L.Who.one{}:
      Equal.trans(L.Us(), Re.word(L.Link.side(l, L.Who.one{})), I.user.body(L.Side.user(L.Link.side(l, L.Who.one{}))), Nil{}, {==}, Equal.cong(Maybe<&2, Ro.Say<L.Body>>, L.Us(), z => I.user.body(z), L.Side.user(L.Link.side(l, L.Who.one{})), None{}, h))
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      Empty.absurd({Rd.user(Re.seen(l), L.Who.out{}) == Nil{} : L.Us()}, r)

# The state
# ---------

def dead.of(-l: L.Link, -m: L.Link, -w: L.Who, -A: Data, -B: Data, -C: Data, h: K.P2(A, K.P2(B, K.P2({I.s.dead(m, w) == True{} : Bool}, C)))) -> {I.s.dead(m, w) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def seat.dead(-m: L.Link, -d: I.Items(), -w: L.Who, -u: Ro.Talk, e: {I.s.dead(m, w) == True{} : Bool}) -> Ps.Seat(m, d, w, u):
  %Equal.sym(Bool, I.s.dead(m, w), True{}, e) : W.Unless(_, K.P2(Ta.Talks(m, d, w, u), {I.is.waiting(I.s.runs(m, w), L.Side.wait(L.Link.side(m, w)), W.wait(u), W.open(u), m) == True{} : Bool}))
  Unit{}

# the two roles after the end of w
def seats(w: L.Who, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +a: Ro.Talk, +b: Ro.Talk, r: Rk.is.role(w), +e: {I.s.dead(m, w) == True{} : Bool}, +o: Ta.Others(d, l, m, w), +q: R.Quiet(l, m, w), +fm: W.Spots(y => I.Local(m, d, g, I.X.none(), y)), sa: Ps.Seat(l, d, L.Who.one{}, a), sb: Ps.Seat(l, d, L.Who.two{}, b)) ->
  K.P2(Ps.Seat(m, d, L.Who.one{}, a), Ps.Seat(m, d, L.Who.two{}, b)):
  match w:
    case L.Who.one{}:
      Tuple{seat.dead(m, d, L.Who.one{}, a, e), Rk.role(l, m, d, g, L.Who.one{}, L.Who.two{}, b, Unit{}, {==}, q, o, fm, sb)}
    case L.Who.two{}:
      Tuple{Rk.role(l, m, d, g, L.Who.two{}, L.Who.one{}, a, Unit{}, {==}, q, o, fm, sa), seat.dead(m, d, L.Who.two{}, b, e)}
    case L.Who.out{}:
      Empty.absurd(K.P2(Ps.Seat(m, d, L.Who.one{}, a), Ps.Seat(m, d, L.Who.two{}, b)), r)

def and.no(a: Bool, -b: Bool, h: {(a && True{}) == False{} : Bool}) -> Su.Fa(a && b):
  match a:
    case True{}:
      K.ft(Su.Fa(b), h)
    case False{}:
      {==}

# the main of a main pair still lives
def main.lives(w: L.Who, +x: Bool, +l: L.Link, +m: L.Link, r: Rk.is.role(w), hl: {Lead(x, w) == False{} : Bool}, +q: R.Quiet(l, m, w), h: Su.Fa(x && I.s.dead(l, L.Who.one{}))) -> Su.Fa(x && I.s.dead(m, L.Who.one{})):
  match w:
    case L.Who.one{}:
      and.no(x, I.s.dead(m, L.Who.one{}), hl)
    case L.Who.two{}:
      %Equal.sym(Bool, I.s.dead(m, L.Who.one{}), I.s.dead(l, L.Who.one{}), Rk.dead.eq(l, m, L.Who.two{}, L.Who.one{}, {==}, q)) : Su.Fa(x && _)
      h
    case L.Who.out{}:
      Empty.absurd(Su.Fa(x && I.s.dead(m, L.Who.one{})), r)

def holds(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +m: L.Link, +r: Rk.is.role(w), +hl: {Lead(R.Fix.main(f), w) == False{} : Bool}, +fm: Kp.Stood(f, m), +e: {I.s.dead(m, w) == True{} : Bool}, x: Ends(R.Fix.r(f), R.Fix.l0(f), m, R.Fix.d(f), w), h: Ps.Holds(f, a, b)) -> Ps.Holds(Kp.to(f, m), a, b):
  match x h:
    case Tuple{Tuple{+o, Tuple{+q, +fw}}, go} Tuple{tk0, Tuple{Tuple{_, Tuple{bl, Tuple{hp, Tuple{+tk, aw}}}}, Tuple{em, Tuple{nd, Tuple{sa, sb}}}}}:
      +l = {R.Fix.l0(f) : L.Link}
      +no = {no.out(w, r) : {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}}
      Tuple{go(tk0), Tuple{Tuple{fm, Tuple{Bl.fewer(l, m, R.mean(f), fw, bl), Tuple{hp, Tuple{Rk.out(l, m, R.Fix.d(f), w, R.Fix.t(f), no, o, tk),
        Aw.awake.eq(l, m, L.Who.out{}, Rk.runs.eq(l, m, w, L.Who.out{}, no, q), Rk.dead.eq(l, m, w, L.Who.out{}, no, q), aw)}}}},
        Tuple{Equal.trans(Bool, R.Fix.main(f), L.Link.main(l), L.Link.main(m), em, Equal.sym(Bool, L.Link.main(m), L.Link.main(l), Kp.main.eq(l, m, w, q))),
          Tuple{main.lives(w, R.Fix.main(f), l, m, r, hl, q, nd), seats(w, l, m, R.Fix.d(f), R.Fix.g(f), a, b, r, e, o, q, Kp.stood.spots(f, m, fm), sa, sb)}}}}

# What is asked, when role one of a helper ends
# ---------------------------------------------

def rests.word(b: Bool, -c: Bool, -d: Bool, +as: List<&2, I.Bs()>, +ts: List<&2, I.Bs()>, e: So(Bool.not(b || d)), h: W.Rests(b && c, as, ts)) -> {as == ts : List<&2, I.Bs()>}:
  match b:
    case False{}:
      h
    case True{}:
      K.ff({as == ts : List<&2, I.Bs()>}, e)

def rests.back(b: Bool, -c: Bool, -d: Bool, +as: List<&2, I.Bs()>, -ts: List<&2, I.Bs()>, e: So(Bool.not(b || d)), h: {as == ts : List<&2, I.Bs()>}) -> W.Rests(b && c, as, ts):
  match b:
    case False{}:
      h
    case True{}:
      K.ff(W.Rests(c, as, ts), e)

# u: main waits for the user. n: it runs. wd: it has the word
def asked.no(u: Bool, n: Bool, wd: Bool, -aw: Ro.Wait, e: So(Bool.not(wd || (u && Bool.not(n))))) -> So(Tt.same(u && Bool.not(n) && Bool.not(wd), False{}) && Tt.so(False{}, Tt.same(I.Wait.is_begin(aw), False{}))):
  match u n wd:
    case True{} False{} False{}:
      K.ff(So(False{}), e)
    case True{} False{} True{}:
      {==}
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def asked(+l: L.Link, +m: L.Link, +a: Ro.Talk, +t: Ro.Talk, +ew: {W.wait(t) == Ro.Wait.none{} : Ro.Wait}, +ea: {L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>}, +nl: So(Bool.not(I.s.word(l, L.Who.one{}) || (I.s.waits_user(l, L.Who.one{}) && Bool.not(I.s.runs(l, L.Who.one{}))))),
  +nm: So(Bool.not(I.s.word(m, L.Who.one{}) || (I.s.waits_user(m, L.Who.one{}) && Bool.not(I.s.runs(m, L.Who.one{}))))), h: W.Asked(l, a, t)) -> W.Asked(m, a, t):
  match h:
    case Tuple{_, Tuple{as, Tuple{ek, rs}}}:
      Tuple{(%Equal.sym(Ro.Wait, W.wait(t), Ro.Wait.none{}, ew) : So(I.is.asked(m, W.wait(a), _)); asked.no(I.s.waits_user(m, L.Who.one{}), I.s.runs(m, L.Who.one{}), I.s.word(m, L.Who.one{}), W.wait(a), nm)),
        Tuple{as, Tuple{Equal.trans(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), None{}, ea, ek),
          rests.back(I.s.word(m, L.Who.one{}), Bool.not(I.Wait.is_begin(W.wait(a))), I.s.waits_user(m, L.Who.one{}) && Bool.not(I.s.runs(m, L.Who.one{})), W.rest(a), W.rest(t), nm,
            rests.word(I.s.word(l, L.Who.one{}), Bool.not(I.Wait.is_begin(W.wait(a))), I.s.waits_user(l, L.Who.one{}) && Bool.not(I.s.runs(l, L.Who.one{})), W.rest(a), W.rest(t), nl, rs))}}}

def and.true(a: Bool, h: {(a && True{}) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def owes(k: Maybe<&2, L.Body>, +f: R.Fix, +m: L.Link, +a: Ro.Talk, +hl: {R.Fix.main(f) == False{} : Bool}, +ew: {W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, +ea: {L.Link.ask(m) == L.Link.ask(R.Fix.l0(f)) : Maybe<&2, L.Body>}, +nl: So(Bool.not(I.s.word(R.Fix.l0(f), L.Who.one{}) || (I.s.waits_user(R.Fix.l0(f), L.Who.one{}) && Bool.not(I.s.runs(R.Fix.l0(f), L.Who.one{}))))),
  +nm: So(Bool.not(I.s.word(m, L.Who.one{}) || (I.s.waits_user(m, L.Who.one{}) && Bool.not(I.s.runs(m, L.Who.one{}))))), h: Ps.Owes(f, a, k)) -> Ps.Owes(Kp.to(f, m), a, k):
  match k h:
    case None{} h:
      asked(R.Fix.l0(f), m, a, R.Fix.t(f), ew, ea, nl, nm, h)
    case Some{L.Body{+n, +size}} Tuple{_, Tuple{_, Tuple{x, _}}}:
      K.ft(Ps.Owes(Kp.to(f, m), a, Some{L.Body{n, size}}), Equal.trans(Bool, True{}, R.Fix.main(f), False{}, Equal.sym(Bool, R.Fix.main(f), True{}, x), hl))

def between.one(+f: R.Fix, +a: Ro.Talk, +m: L.Link, +hl: {R.Fix.main(f) == False{} : Bool}, +q: R.Quiet(R.Fix.l0(f), m, L.Who.one{}), +nl: So(Bool.not(I.s.word(R.Fix.l0(f), L.Who.one{}) || (I.s.waits_user(R.Fix.l0(f), L.Who.one{}) && Bool.not(I.s.runs(R.Fix.l0(f), L.Who.one{}))))),
  +nm: So(Bool.not(I.s.word(m, L.Who.one{}) || (I.s.waits_user(m, L.Who.one{}) && Bool.not(I.s.runs(m, L.Who.one{}))))), h: Kp.Between(f, a)) -> Kp.Between(Kp.to(f, m), a):
  match h:
    case Tuple{Tuple{+tw, Tuple{ek, _}}, ow}:
      +l = {R.Fix.l0(f) : L.Link}
      +ea = {Kp.ask.eq(l, m, L.Who.one{}, q) : {L.Link.ask(m) == L.Link.ask(l) : Maybe<&2, L.Body>}}
      Tuple{Tuple{tw, Tuple{Equal.trans(L.Us(), I.asked(m), I.asked(l), Nil{}, Kp.asked.eq(l, m, L.Who.one{}, q), ek),
        (%Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(L.Link.side(m, L.Who.one{})), None{}, user.none(L.Side.user(L.Link.side(m, L.Who.one{})), I.s.waits_user(m, L.Who.one{}) && Bool.not(I.s.runs(m, L.Who.one{})), nm)) : Ln.Speaks(Sl.first(Kp.to(f, m), a), _); Unit{})}},
        (%Equal.sym(Maybe<&2, L.Body>, L.Link.ask(m), L.Link.ask(l), ea) : Ps.Owes(Kp.to(f, m), a, _); owes(L.Link.ask(l), f, m, a, hl, tw, ea, nl, nm, ow))}

def between(w: L.Who, +f: R.Fix, +a: Ro.Talk, +m: L.Link, r: Rk.is.role(w), hl: {Lead(R.Fix.main(f), w) == False{} : Bool}, +q: R.Quiet(R.Fix.l0(f), m, w), +nl: So(Bool.not(I.s.word(R.Fix.l0(f), w) || (I.s.waits_user(R.Fix.l0(f), w) && Bool.not(I.s.runs(R.Fix.l0(f), w))))),
  +nm: So(Bool.not(I.s.word(m, w) || (I.s.waits_user(m, w) && Bool.not(I.s.runs(m, w))))), h: Kp.Between(f, a)) -> Kp.Between(Kp.to(f, m), a):
  match w:
    case L.Who.one{}:
      between.one(f, a, m, and.true(R.Fix.main(f), hl), q, nl, nm, h)
    case L.Who.two{}:
      Kp.between(f, a, m, Kp.asking.quiet(R.Fix.l0(f), m, L.Who.two{}, {==}, q), h)
    case L.Who.out{}:
      Empty.absurd(Kp.Between(Kp.to(f, m), a), r)

# The end
# -------

def quiet.of(-r: Ro.Run, -l: L.Link, -m: L.Link, -d: I.Items(), -w: L.Who, x: Ends(r, l, m, d, w)) -> R.Quiet(l, m, w):
  match x:
    case Tuple{Tuple{_, Tuple{q, _}}, _}:
      q

def lead.eq(+f: R.Fix, +m: L.Link, +w: L.Who, +e: {R.Fix.main(f) == L.Link.main(m) : Bool}, h: {Lead(R.Fix.main(f), w) == False{} : Bool}) -> {Lead(L.Link.main(m), w) == False{} : Bool}:
  %e : {Lead(_, w) == False{} : Bool}
  h

def main.of(+f: R.Fix, -a: Ro.Talk, -b: Ro.Talk, h: Ps.Holds(f, a, b)) -> {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool} & Ps.Holds(f, a, b):
  match h:
    case Tuple{t, Tuple{x, Tuple{+e, y}}}:
      Tuple{e, Tuple{t, Tuple{x, Tuple{e, y}}}}

def died.of(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +r: Rk.is.role(w), +hl: {Lead(R.Fix.main(f), w) == False{} : Bool}, +fl: Kp.Stood(f, R.Fix.l0(f)), h: {R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) : Bool} & Ps.Holds(f, a, b), y: Kp.Between(f, a)) -> Ps.Mid(Kp.to(f, L.Link.died(R.Fix.l0(f), w)), a, b):
  match h:
    case Tuple{+e, x}:
      +l = {R.Fix.l0(f) : L.Link}
      +m = {L.Link.died(l, w) : L.Link}
      +d = {R.Fix.d(f) : I.Items()}
      +g = {R.Fix.g(f) : I.Ranks()}
      +nl = {word.no(l, d, g, w, lead.eq(f, l, w, e, hl), Kp.stood.spots(f, l, fl)) : So(Bool.not(I.s.word(l, w) || (I.s.waits_user(l, w) && Bool.not(I.s.runs(l, w)))))}
      +hu = {user.seen(l, w, r, user.none(L.Side.user(L.Link.side(l, w)), I.s.waits_user(l, w) && Bool.not(I.s.runs(l, w)), nl)) : {Rd.user(Re.seen(l), w) == Nil{} : L.Us()}}
      +hw = {not_out(w, r) : So(Bool.not(L.Who.is_same(w, L.Who.out{})))}
      +fm = {fine.of(l, w, m, d, g, R.Fix.h(f), Di.died(l, w, d, g, R.Fix.h(f), hw, hu, fl)) : Kp.Stood(f, m)}
      +q = {quiet.of(R.Fix.r(f), l, m, d, w, ends(R.Fix.r(f), l, w, d, g, R.Fix.h(f), hw, hu, fl)) : R.Quiet(l, m, w)}
      +em = {Equal.trans(Bool, R.Fix.main(f), L.Link.main(l), L.Link.main(m), e, Equal.sym(Bool, L.Link.main(m), L.Link.main(l), Kp.main.eq(l, m, w, q))) : {R.Fix.main(f) == L.Link.main(m) : Bool}}
      Tuple{holds(f, a, b, w, m, r, hl, fm, dead.of(l, m, w, {L.Link.main(m) == L.Link.main(l) : Bool}, Gr.On(l, m), K.P2({I.s.runs(m, w) == False{} : Bool}, K.P2(Pp.Flags(l, m, L.Who.other(w)), Pp.Flags(l, m, L.Who.out{}))), Pc.Died.calm(Unit{})(l)(w)(r)), ends(R.Fix.r(f), l, w, d, g, R.Fix.h(f), hw, hu, fl), x),
        between(w, f, a, m, r, hl, q, nl, word.no(m, d, g, w, lead.eq(f, m, w, em, hl), Kp.stood.spots(f, m, fm)), y)}

def died.split(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +r: Rk.is.role(w), +hl: {Lead(R.Fix.main(f), w) == False{} : Bool}, h: Kp.Stood(f, R.Fix.l0(f)) & Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, L.Link.died(R.Fix.l0(f), w)), a, b):
  match h:
    case Tuple{+fl, Tuple{x, y}}:
      died.of(f, a, b, w, r, hl, fl, main.of(f, a, b, x), y)

# LAW
def died(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +r: Rk.is.role(w), +hl: {Lead(R.Fix.main(f), w) == False{} : Bool}, h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, L.Link.died(R.Fix.l0(f), w)), a, b):
  died.split(f, a, b, w, r, hl, Pn.stood(f, a, b, h))
