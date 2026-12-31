# A step of a role starts with its row
# ====================================
#
# Written by mkrowend.py. What has no room goes back to the queues. Then the side gives up the cells that nobody needs, and the step runs.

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
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./waits.bend as Wt
import ./rows.bend as R
import ./line.bend as Ln

import ../../nest.bend as Ne
import ./tables.bend as Tb
import ./hears.bend as He
import ./sees.bend as Se
import ./look.bend as Lo
import ./release_run.bend as Rn
import ./evict.bend as Ec
import ./keep.bend as Kp
import ./to_run.bend as Tr0
import ./fresh.bend as Fh
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt
import ./row_start.bend as Rw
import ./row_shut.bend as Rh
import ./row_answer.bend as Ra
import ./row_cancel.bend as Ca
import ./row_line.bend as Rl

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Without a row
# -------------

def mid0(+f: R.Fix, +over: Bool) -> St.Mid:
  St.Mid{R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), I.Due{None{}, None{}}}

def Holds(+f: R.Fix, +l: L.Link, +over: Bool) -> Data:
  K.P2(St.Fine(l, mid0(f, over), Nil{}, 0n, 0n), K.P2(Ta.Others(R.Fix.d(f), R.Fix.l0(f), l, R.Fix.w(f)), K.P2(Bl.Blocks(l, R.mean(f)), R.Quiet(R.Fix.l0(f), l, R.Fix.w(f)))))

def holds.of(+f: R.Fix, +l: L.Link, +m: L.Link, +over: Bool, k: Holds(f, l, over), +o2: Bool, fm: St.Fine(m, mid0(f, o2), Nil{}, 0n, 0n), o: Ta.Others(R.Fix.d(f), l, m, R.Fix.w(f)), +b: Rn.Fewer(l, m), q: R.Quiet(l, m, R.Fix.w(f))) -> Holds(f, m, o2):
  match k:
    case Tuple{_, Tuple{o0, Tuple{+b0, q0}}}:
      Tuple{fm, Tuple{Ts.others.then(R.Fix.d(f), R.Fix.l0(f), l, m, R.Fix.w(f), o0, o), Tuple{Bl.fewer(l, m, R.mean(f), b, b0), R.quiet.then(R.Fix.l0(f), l, m, R.Fix.w(f), q0, q)}}}

def holds.fine(+f: R.Fix, +l: L.Link, +over: Bool, k: Holds(f, l, over)) -> St.Fine(l, mid0(f, over), Nil{}, 0n, 0n):
  match k:
    case Tuple{a, _}:
      a

# A change of the side w that no table sees
# -----------------------------------------

def rest.side(+l: L.Link, +w: L.Who, +s: L.Side, +h: Re.Held, -p: Nat, -o: Nat, +ek: {Re.kept(s) == Re.kept(L.Link.side(l, w)) : Re.Kept}, fs: W.Fits.side(L.Link.side(l, w)) -> W.Fits.side(s), r: Rs.Rest(l, h, p, o)) -> Rs.Rest(L.Link.set(l, w, s), h, p, o):
  match r:
    case Tuple{t, +g}:
      Rs.rest.keep(l, L.Link.set(l, w, s), h, p, o, Re.set.seen(l, w, s, ek), At.set.calls(l, w, s), Rs.fitted.set(l, w, s, fs(Rs.fitted.at(l, w, g)), g), t)

def shapes.set(+l: L.Link, +w: L.Who, +s: L.Side) -> Rn.Fewer(l, L.Link.set(l, w, s)):
  R.fewer.bones(l, L.Link.set(l, w, s), Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(L.Link.set(l, w, s)), L.Link.shapes(l), At.set.shapes(l, w, s)))

type Tk4 is Data:
  Tk4{u: Ro.Talk}

def same.know(q: Tk4) -> Data:
  Unit

def same.goal(q: Tk4, +k: U32) -> Data:
  match q:
    case Tk4{+u}:
      {Ta.talk4(u, k) == Ta.talk4(u, k) : Ta.Four}

def same.each(+q: Tk4, +h: same.know(q), +k: U32) -> same.goal(q, k):
  match q:
    case Tk4{+u}:
      {==}

def talks.side(+l: L.Link, +w: L.Who, +s: L.Side, +d: I.Items(), +u: Ro.Talk, es: {Ts.seen(s) == Ts.seen(L.Link.side(l, w)) : Ts.Seen}, h: Ta.Talks(l, d, w, u)) -> Ta.Talks(L.Link.set(l, w, s), d, w, u):
  Ln.talks.same(l, L.Link.set(l, w, s), d, w, u, u, h, Ev.in(~Tk4, ~same.know, ~same.goal, ~same.each, Tk4{u}, Unit{}), x => x, At.set.calls(l, w, s),
    Equal.trans(Ts.Seen, Ts.seen(L.Link.side(L.Link.set(l, w, s), w)), Ts.seen(s), Ts.seen(L.Link.side(l, w)), Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(L.Link.set(l, w, s), w), s, Rw.side.set(l, w, s)), es))

def news.kept(s: L.Side, -n: L.News) -> {Re.kept(L.Side.with_news(s, n)) == Re.kept(s) : Re.Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def news.seen(s: L.Side, -n: L.News) -> {Ts.seen(L.Side.with_news(s, n)) == Ts.seen(s) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def news.wait(s: L.Side, -n: L.News) -> {L.Side.wait(L.Side.with_news(s, n)) == L.Side.wait(s) : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def news.fits(s: L.Side, -n: L.News, h: W.Fits.side(s)) -> W.Fits.side(L.Side.with_news(s, n)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def runs.kept(s: L.Side) -> {Re.kept(L.Side.with_runs(s, True{})) == Re.kept(s) : Re.Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def runs.seen(s: L.Side) -> {Ts.seen(L.Side.with_runs(s, True{})) == Ts.seen(s) : Ts.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def runs.wait(s: L.Side) -> {L.Side.wait(L.Side.with_runs(s, True{})) == L.Side.wait(s) : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def runs.fits(s: L.Side, h: W.Fits.side(s)) -> W.Fits.side(L.Side.with_runs(s, True{})):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def news.idle(s: L.Side, -n: L.News) -> {L.Side.is_idle(L.Side.with_news(s, n)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}

def news.user(s: L.Side, -n: L.News) -> {L.Side.user(L.Side.with_news(s, n)) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# What stays in the queues
# ------------------------

def todo(q: L.Queue) -> L.Us():
  match q:
    case L.Queue{t, _}:
      t

def join.has(q: L.Queue, new: L.Queue, +j: U32, h: {todo(new) == Nil{} : L.Us()}) -> So(Tt.so(I.in_queue(new, j) || I.has(Rw.order(q), j), I.in_queue(L.Queue.join(q, new), j))):
  match q new:
    case L.Queue{+todo, +late} L.Queue{+t2, +more}:
      %Equal.sym(L.Us(), t2, Nil{}, h) : So(Tt.so((I.has(_, j) || I.has(more, j)) || I.has(Rw.order(L.Queue{todo, late}), j), I.has(todo, j) || I.has(List.append(&2, U32, more, late), j)))
      %Equal.sym(Bool, I.has(Rw.order(L.Queue{todo, late}), j), I.has(todo, j) || I.has(late, j), Rw.order.has(L.Queue{todo, late}, j)) : So(Tt.so((False{} || I.has(more, j)) || _, I.has(todo, j) || I.has(List.append(&2, U32, more, late), j)))
      %Equal.sym(Bool, I.has(List.append(&2, U32, more, late), j), I.has(more, j) || I.has(late, j), At.in.append(more, late, j)) : So(Tt.so((False{} || I.has(more, j)) || (I.has(todo, j) || I.has(late, j)), I.has(todo, j) || _))
      Tt.by(3n, [], Tt.F.so{Tt.F.or{Tt.F.or{Tt.F.not{Tt.F.t{}}, Tt.F.v{0n}}, Tt.F.or{Tt.F.v{1n}, Tt.F.v{2n}}}, Tt.F.or{Tt.F.v{1n}, Tt.F.or{Tt.F.v{0n}, Tt.F.v{2n}}}}, [I.has(more, j), I.has(todo, j), I.has(late, j)], Unit{}, Unit{}, {==})

def Old.answers(o: Fh.Old) -> L.Us():
  match o:
    case Fh.Old{L.News{x, _, _}, _}:
      todo(x)

def old.answers(s: L.Side) -> {Old.answers(Fh.old(s)) == todo(I.answers(L.Side.news(s))) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{L.Queue{_, _}, _, _}, _, _}:
      {==}

def join.answers(+a: L.Queue, +s: L.Queue, +c: L.Queue, new: L.News) -> {I.answers(L.News.join(L.News{a, s, c}, new)) == L.Queue.join(a, I.answers(new)) : L.Queue}:
  match new:
    case L.News{_, _, _}:
      {==}

type Lf is Data:
  Lf{l: L.Link, w: L.Who, a: L.Queue, s: L.Queue, c: L.Queue, qf: L.Us()}

def left.know(q: Lf) -> Data:
  match q:
    case Lf{+l, +w, _, _, _, _}:
      K.P2({Fh.old(L.Link.side(l, w)) == Fh.Old{L.News.none(), None{}} : Fh.Old}, Unit)

def left.answers.goal(q: Lf, +j: U32) -> Data:
  match q:
    case Lf{+l, +w, +a, +s, +c, _}:
      {Tt.so(I.s.answers(l, w, j) || I.has(Rw.order(a), j), I.in_queue(I.answers(L.News.join(L.News{a, s, c}, L.Side.news(L.Link.side(l, w)))), j)) == True{} : Bool}

def left.answers(+q: Lf, +h: left.know(q), +j: U32) -> left.answers.goal(q, j):
  match q h:
    case Lf{+l, +w, +a, +s, +c, _} Tuple{+e, _}:
      %Equal.sym(L.Queue, I.answers(L.News.join(L.News{a, s, c}, L.Side.news(L.Link.side(l, w)))), L.Queue.join(a, I.answers(L.Side.news(L.Link.side(l, w)))), join.answers(a, s, c, L.Side.news(L.Link.side(l, w)))) : {Tt.so(I.s.answers(l, w, j) || I.has(Rw.order(a), j), I.in_queue(_, j)) == True{} : Bool}
      join.has(a, I.answers(L.Side.news(L.Link.side(l, w))), j, (%old.answers(L.Link.side(l, w)) : {_ == Nil{} : L.Us()}; Equal.cong(Fh.Old, L.Us(), z => Old.answers(z), Fh.old(L.Link.side(l, w)), Fh.Old{L.News.none(), None{}}, e)))

def Old.submits(o: Fh.Old) -> L.Us():
  match o:
    case Fh.Old{L.News{_, x, _}, _}:
      todo(x)

def old.submits(s: L.Side) -> {Old.submits(Fh.old(s)) == todo(I.submits(L.Side.news(s))) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, L.Queue{_, _}, _}, _, _}:
      {==}

def join.submits(+a: L.Queue, +s: L.Queue, +c: L.Queue, new: L.News) -> {I.submits(L.News.join(L.News{a, s, c}, new)) == L.Queue.join(s, I.submits(new)) : L.Queue}:
  match new:
    case L.News{_, _, _}:
      {==}

def left.submits.goal(q: Lf, +j: U32) -> Data:
  match q:
    case Lf{+l, +w, +a, +s, +c, _}:
      {Tt.so(I.s.submits(l, w, j) || I.has(Rw.order(s), j), I.in_queue(I.submits(L.News.join(L.News{a, s, c}, L.Side.news(L.Link.side(l, w)))), j)) == True{} : Bool}

def left.submits(+q: Lf, +h: left.know(q), +j: U32) -> left.submits.goal(q, j):
  match q h:
    case Lf{+l, +w, +a, +s, +c, _} Tuple{+e, _}:
      %Equal.sym(L.Queue, I.submits(L.News.join(L.News{a, s, c}, L.Side.news(L.Link.side(l, w)))), L.Queue.join(s, I.submits(L.Side.news(L.Link.side(l, w)))), join.submits(a, s, c, L.Side.news(L.Link.side(l, w)))) : {Tt.so(I.s.submits(l, w, j) || I.has(Rw.order(s), j), I.in_queue(_, j)) == True{} : Bool}
      join.has(s, I.submits(L.Side.news(L.Link.side(l, w))), j, (%old.submits(L.Link.side(l, w)) : {_ == Nil{} : L.Us()}; Equal.cong(Fh.Old, L.Us(), z => Old.submits(z), Fh.old(L.Link.side(l, w)), Fh.Old{L.News.none(), None{}}, e)))

def Old.cancels(o: Fh.Old) -> L.Us():
  match o:
    case Fh.Old{L.News{_, _, x}, _}:
      todo(x)

def old.cancels(s: L.Side) -> {Old.cancels(Fh.old(s)) == todo(I.cancels(L.Side.news(s))) : L.Us()}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, L.Queue{_, _}}, _, _}:
      {==}

def join.cancels(+a: L.Queue, +s: L.Queue, +c: L.Queue, new: L.News) -> {I.cancels(L.News.join(L.News{a, s, c}, new)) == L.Queue.join(c, I.cancels(new)) : L.Queue}:
  match new:
    case L.News{_, _, _}:
      {==}

def left.cancels.goal(q: Lf, +j: U32) -> Data:
  match q:
    case Lf{+l, +w, +a, +s, +c, _}:
      {Tt.so(I.s.cancels(l, w, j) || I.has(Rw.order(c), j), I.in_queue(I.cancels(L.News.join(L.News{a, s, c}, L.Side.news(L.Link.side(l, w)))), j)) == True{} : Bool}

def left.cancels(+q: Lf, +h: left.know(q), +j: U32) -> left.cancels.goal(q, j):
  match q h:
    case Lf{+l, +w, +a, +s, +c, _} Tuple{+e, _}:
      %Equal.sym(L.Queue, I.cancels(L.News.join(L.News{a, s, c}, L.Side.news(L.Link.side(l, w)))), L.Queue.join(c, I.cancels(L.Side.news(L.Link.side(l, w)))), join.cancels(a, s, c, L.Side.news(L.Link.side(l, w)))) : {Tt.so(I.s.cancels(l, w, j) || I.has(Rw.order(c), j), I.in_queue(_, j)) == True{} : Bool}
      join.has(c, I.cancels(L.Side.news(L.Link.side(l, w))), j, (%old.cancels(L.Link.side(l, w)) : {_ == Nil{} : L.Us()}; Equal.cong(Fh.Old, L.Us(), z => Old.cancels(z), Fh.old(L.Link.side(l, w)), Fh.Old{L.News.none(), None{}}, e)))

type Fr2 is Data:
  Fr2{qf: L.Us(), over: Bool, w: L.Who}

# the answers that w waits for stay only when the wait is over
def Over(qf: L.Us(), -over: Bool) -> Data:
  match qf:
    case Nil{}:
      Unit
    case Con{_, _}:
      {over == True{} : Bool}

def first.know(q: Fr2) -> Data:
  match q:
    case Fr2{+qf, over, _}:
      Over(qf, over)

def first.goal(q: Fr2, +j: U32) -> Data:
  match q:
    case Fr2{+qf, +over, +w}:
      So(Tt.so(I.has(qf, j), I.is_who(R.turn(over, w), w)))

def over.who(over: Bool, +w: L.Who, h: {over == True{} : Bool}) -> So(I.is_who(R.turn(over, w), w)):
  match over:
    case True{}:
      At.who.refl(w)
    case False{}:
      h

def first.of(qf: L.Us(), +over: Bool, +w: L.Who, +j: U32, h: Over(qf, over)) -> So(Tt.so(I.has(qf, j), I.is_who(R.turn(over, w), w))):
  match qf h:
    case Nil{} _:
      {==}
    case Con{+x, +r} e:
      Rl.so.always(U32.is_eq(x, j) || I.has(r, j), I.is_who(R.turn(over, w), w), over.who(over, w, e))

def first.each(+q: Fr2, +h: first.know(q), +j: U32) -> first.goal(q, j):
  match q:
    case Fr2{+qf, +over, +w}:
      first.of(qf, over, w, j, h)

# LAW: after the row its rest is in the queues again
def Ok0.at(+f: R.Fix, +l: L.Link, +over: Bool, +rev: List<&2, L.Put>, +u: Ro.Talk, +cs: Ln.Claims()) -> Type:
  {Ln.heard(f, rev) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>} & Ro.Claims.hold(R.Fix.r(f), cs) & Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f)) & K.P2(Holds(f, l, over), K.P2(Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), u), K.P2(Ln.Ready(f, l, u, over, rev), K.P2(R.Awake(l, R.Fix.w(f)), {L.Side.user(L.Link.side(l, R.Fix.w(f))) == None{} : Maybe<&2, Ro.Say<L.Body>>}))))

def Ok0(+f: R.Fix, x: L.Line) -> Type:
  match x:
    case L.Line{+l, +rev, _, +over}:
      Sigma<Ro.Talk, u => Sigma<Ln.Claims(), cs => Ok0.at(f, l, over, rev, u, cs)>>

def ready.news(over: Bool, +f: R.Fix, +l: L.Link, +n: L.News, +u: Ro.Talk, +rev: List<&2, L.Put>, h: Ln.Ready(f, l, u, over, rev)) -> Ln.Ready(f, L.Link.set(l, R.Fix.w(f), L.Side.with_news(L.Link.side(l, R.Fix.w(f)), n)), u, over, rev):
  match over h:
    case True{} r:
      r
    case False{} Tuple{a, Tuple{b, d}}:
      Tuple{a, Tuple{b, (%Equal.sym(L.Side, L.Link.side(L.Link.set(l, R.Fix.w(f), L.Side.with_news(L.Link.side(l, R.Fix.w(f)), n)), R.Fix.w(f)), L.Side.with_news(L.Link.side(l, R.Fix.w(f)), n), Rw.side.set(l, R.Fix.w(f), L.Side.with_news(L.Link.side(l, R.Fix.w(f)), n))) : {I.is.waiting(False{}, L.Side.wait(_), W.wait(u), W.open(u), L.Link.set(l, R.Fix.w(f), L.Side.with_news(L.Link.side(l, R.Fix.w(f)), n))) == True{} : Bool};
        %Equal.sym(L.Wait, L.Side.wait(L.Side.with_news(L.Link.side(l, R.Fix.w(f)), n)), L.Side.wait(L.Link.side(l, R.Fix.w(f))), news.wait(L.Link.side(l, R.Fix.w(f)), n)) : {I.is.waiting(False{}, _, W.wait(u), W.open(u), L.Link.set(l, R.Fix.w(f), L.Side.with_news(L.Link.side(l, R.Fix.w(f)), n))) == True{} : Bool};
        Wt.waiting.calls(False{}, L.Side.wait(L.Link.side(l, R.Fix.w(f))), W.wait(u), W.open(u), l, L.Link.set(l, R.Fix.w(f), L.Side.with_news(L.Link.side(l, R.Fix.w(f)), n)), At.set.calls(l, R.Fix.w(f), L.Side.with_news(L.Link.side(l, R.Fix.w(f)), n)), d))}}

def Old.user(o: Fh.Old) -> Maybe<&2, Ro.Say<L.Body>>:
  match o:
    case Fh.Old{_, u}:
      u

def side.old(s: L.Side) -> {Old.user(Fh.old(s)) == L.Side.user(s) : Maybe<&2, Ro.Say<L.Body>>}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, _}, _, _}:
      {==}

def keep.at(+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +a: L.Queue, +s: L.Queue, +c: L.Queue, +qf: L.Us(), +e: {Fh.old(L.Link.side(l, R.Fix.w(f))) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +ho: Over(qf, over), x1: Ln.Ok(f, L.Line{l, rev, room, over}, I.Row{R.Fix.w(f), Rw.order(a), Rw.order(s), Rw.order(c), qf})) -> Ok0(f, L.Line.keep(L.Line{l, rev, room, over}, R.Fix.w(f), L.News{a, s, c})):
  match x1:
    case Tuple{+u, Tuple{+cs, Tuple{eh, Tuple{hold, Tuple{tok, Tuple{Tuple{+fl, Tuple{o0, Tuple{b0, Tuple{q0, +aw}}}}, Tuple{ht, hr}}}}}}}:
      +n1 = {L.News.join(L.News{a, s, c}, L.Side.news(L.Link.side(l, R.Fix.w(f)))) : L.News}
      +sn = {L.Side.with_news(L.Link.side(l, R.Fix.w(f)), n1) : L.Side}
      +m = {L.Link.set(l, R.Fix.w(f), sn) : L.Link}
      +lf = {Lf{l, R.Fix.w(f), a, s, c, qf} : Lf}
      +old = {Fr.fine.spots(l, R.mid(f, over, I.Row{R.Fix.w(f), Rw.order(a), Rw.order(s), Rw.order(c), qf}), Nil{}, 0n, 0n, fl) : St.Spots(l, R.mid(f, over, I.Row{R.Fix.w(f), Rw.order(a), Rw.order(s), Rw.order(c), qf}), Nil{})}
      Tuple{u, Tuple{cs, Tuple{eh, Tuple{hold, Tuple{Ln.tokens.calls(R.Fix.r(f), l, m, R.Fix.d(f), At.set.calls(l, R.Fix.w(f), sn), tok),
        Tuple{Tuple{Tuple{Kp.keep(l, R.Fix.d(f), R.Fix.g(f), R.Fix.w(f), n1, Rw.order(a), Rw.order(s), Rw.order(c), qf, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, R.Fix.w(f)), old, Ev.in(~Lf, ~left.know, ~left.answers.goal, ~left.answers, lf, Tuple{e, Unit{}}), Ev.in(~Lf, ~left.know, ~left.submits.goal, ~left.submits, lf, Tuple{e, Unit{}}), Ev.in(~Lf, ~left.know, ~left.cancels.goal, ~left.cancels, lf, Tuple{e, Unit{}}), Ev.in(~Fr2, ~first.know, ~first.goal, ~first.each, Fr2{qf, over, R.Fix.w(f)}, ho)),
              rest.side(l, R.Fix.w(f), sn, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, news.kept(L.Link.side(l, R.Fix.w(f)), n1), z => news.fits(L.Link.side(l, R.Fix.w(f)), n1, z), Fr.fine.rest(l, R.mid(f, over, I.Row{R.Fix.w(f), Rw.order(a), Rw.order(s), Rw.order(c), qf}), Nil{}, 0n, 0n, fl))},
            Tuple{Ts.others.then(R.Fix.d(f), R.Fix.l0(f), l, m, R.Fix.w(f), o0, Ts.others.set(R.Fix.d(f), l, R.Fix.w(f), sn)), Tuple{Bl.fewer(l, m, R.mean(f), shapes.set(l, R.Fix.w(f), sn), b0), R.quiet.then(R.Fix.l0(f), l, m, R.Fix.w(f), q0, R.quiet.set(l, R.Fix.w(f), sn))}}},
          Tuple{talks.side(l, R.Fix.w(f), sn, R.Fix.d(f), u, news.seen(L.Link.side(l, R.Fix.w(f)), n1), ht), Tuple{ready.news(over, f, l, n1, u, rev, hr),
            Tuple{(%Equal.sym(L.Side, L.Link.side(m, R.Fix.w(f)), sn, Rw.side.set(l, R.Fix.w(f), sn)) : {L.Side.is_idle(_) == True{} : Bool}; %Equal.sym(Bool, L.Side.is_idle(sn), L.Side.is_idle(L.Link.side(l, R.Fix.w(f))), news.idle(L.Link.side(l, R.Fix.w(f)), n1)) : {_ == True{} : Bool}; aw),
              (%Equal.sym(L.Side, L.Link.side(m, R.Fix.w(f)), sn, Rw.side.set(l, R.Fix.w(f), sn)) : {L.Side.user(_) == None{} : Maybe<&2, Ro.Say<L.Body>>}; %Equal.sym(Maybe<&2, Ro.Say<L.Body>>, L.Side.user(sn), L.Side.user(L.Link.side(l, R.Fix.w(f))), news.user(L.Link.side(l, R.Fix.w(f)), n1)) : {_ == None{} : Maybe<&2, Ro.Say<L.Body>>};
                %side.old(L.Link.side(l, R.Fix.w(f))) : {_ == None{} : Maybe<&2, Ro.Say<L.Body>>}; Equal.cong(Fh.Old, Maybe<&2, Ro.Say<L.Body>>, z => Old.user(z), Fh.old(L.Link.side(l, R.Fix.w(f))), Fh.Old{L.News.none(), None{}}, e))}}}}}}}}}

def keep(+f: R.Fix, x: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +qf: L.Us(), +e: {Fh.old(L.Link.side(L.Line.link(x), R.Fix.w(f))) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +ho: Over(qf, L.Line.is_over(x)), x1: Ln.Ok(f, x, I.Row{R.Fix.w(f), Rw.order(a), Rw.order(s), Rw.order(c), qf})) -> Ok0(f, L.Line.keep(x, R.Fix.w(f), L.News{a, s, c})):
  match x:
    case L.Line{+l, +rev, +room, +over}:
      keep.at(f, l, rev, room, over, a, s, c, qf, e, ho, x1)

# The whole row
# -------------

def none(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def no.con(-A: Data, -G: Type, -p: A, -ps: List<&2, A>, e: {Con{p, ps} == Nil{} : List<&2, A>}) -> G:
  K.ff(G, Equal.cong(List<&2, A>, Bool, z => none(A, z), Con{p, ps}, Nil{}, e))

def full.over(over: Bool, qf: L.Us(), +f: R.Fix, -l: L.Link, rev: List<&2, L.Put>, -room: Nat, -u: Ro.Talk, h: Rl.Full(L.Line{l, rev, room, over}, qf), r: Ln.Ready(f, l, u, over, rev)) -> Over(qf, over):
  match over qf rev h r:
    case _ Nil{} _ _ _:
      Unit{}
    case True{} Con{_, _} _ _ _:
      {==}
    case False{} Con{_, _} Nil{} e _:
      Equal.sym(Bool, True{}, False{}, e)
    case False{} Con{_, _} Con{+p, +ps} _ Tuple{e, _}:
      no.con(L.Put, {False{} == True{} : Bool}, p, ps, e)

def full.ok(+f: R.Fix, x: L.Line, +row: I.Row, +qf: L.Us(), h: Rl.Full(x, qf), x1: Ln.Ok(f, x, row)) -> Ln.Ok(f, x, row) & Over(qf, L.Line.is_over(x)):
  match x x1:
    case L.Line{+l, +rev, +room, +over} Tuple{+u, Tuple{+cs, Tuple{e, Tuple{hold, Tuple{tok, Tuple{+k, Tuple{+ht, +hr}}}}}}}:
      Tuple{Tuple{u, Tuple{cs, Tuple{e, Tuple{hold, Tuple{tok, Tuple{k, Tuple{ht, hr}}}}}}}, full.over(over, qf, f, l, rev, room, u, h, hr)}

def cancels(+f: R.Fix, t: L.Taken, +x: L.Line, +a: L.Queue, +s: L.Queue, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), R.Fix.w(f))) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +y: Rl.Young(x0, x, R.Fix.w(f)), h: Rl.Taken.cancel(f, t, x, Rw.order(a), Rw.order(s), Nil{})) -> Ok0(f, L.Taken.cancels(t, R.Fix.w(f), a, s)):
  match t h:
    case L.Taken{+z, +c} Tuple{k, Tuple{_, +y2}}:
      keep(f, z, a, s, c, Nil{}, Equal.trans(Fh.Old, Fh.old(L.Link.side(L.Line.link(z), R.Fix.w(f))), Fh.old(L.Link.side(L.Line.link(x0), R.Fix.w(f))), Fh.Old{L.News.none(), None{}}, Fh.then(L.Line.link(x0), L.Line.link(x), L.Line.link(z), R.Fix.w(f), y, y2), e), Unit{}, k)

def answers(+f: R.Fix, t: L.Taken, +x: L.Line, +s: L.Queue, +c: L.Queue, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), R.Fix.w(f))) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +y: Rl.Young(x0, x, R.Fix.w(f)), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), h: Rl.Taken.answer(f, t, x, Rw.order(s), Rw.order(c), Nil{})) -> Ok0(f, L.Taken.answers(t, R.Fix.w(f), s, c)):
  match t h:
    case L.Taken{+z, +a} Tuple{k, Tuple{_, +y2}}:
      cancels(f, L.Line.queue.if(L.Line.is_over(z), c, z, L.What.cancel{}, R.Fix.w(f)), z, a, s, x0, e, Fh.then(L.Line.link(x0), L.Line.link(x), L.Line.link(z), R.Fix.w(f), y, y2), Rl.queue.if.cancel(L.Line.is_over(z), c, f, z, Rw.order(a), Rw.order(s), Nil{}, hw, hm, {==}, k))

def can.is(x: L.Line, -w: L.Who) -> {Ra.can(x, w) == L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))) : Bool}:
  match x:
    case L.Line{_, _, _, _}:
      {==}

def submits(+f: R.Fix, t: L.Taken, +x: L.Line, +a: L.Queue, +c: L.Queue, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), R.Fix.w(f))) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +y: Rl.Young(x0, x, R.Fix.w(f)), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), h: Rl.Taken.submit(f, t, x, Rw.order(a), Rw.order(c), Nil{})) -> Ok0(f, L.Taken.submits(t, R.Fix.w(f), a, c)):
  match t h:
    case L.Taken{+z, +s} Tuple{k, Tuple{_, +y2}}:
      +b = {L.Line.is_over(z) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(z), R.Fix.w(f)))) : Bool}
      answers(f, L.Line.queue.if(b, a, z, L.What.answer{}, R.Fix.w(f)), z, s, c, x0, e, Fh.then(L.Line.link(x0), L.Line.link(x), L.Line.link(z), R.Fix.w(f), y, y2), hw, hm, Rl.queue.if.answer(b, a, f, z, Rw.order(s), Rw.order(c), Nil{}, hw, hm, can.is(z, R.Fix.w(f)), k))

def first.nil(+f: R.Fix, +x: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), R.Fix.w(f))) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), h: Rl.Went.first(f, L.Went{x, Nil{}}, x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c))) -> Ok0(f, L.Taken.submits(L.Line.queue(s, x, L.What.submit{}, R.Fix.w(f)), R.Fix.w(f), a, c)):
  match h:
    case Tuple{k, Tuple{_, Tuple{_, +y}}}:
      submits(f, L.Line.queue(s, x, L.What.submit{}, R.Fix.w(f)), x, a, c, x0, e, y, hw, hm, Rl.queue.submit(s, f, x, Rw.order(a), Rw.order(c), Nil{}, hw, hm, k))

def con.keep(+f: R.Fix, +x: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +qf: L.Us(), +e: {Fh.old(L.Link.side(L.Line.link(x), R.Fix.w(f))) == Fh.Old{L.News.none(), None{}} : Fh.Old}, h: Ln.Ok(f, x, I.Row{R.Fix.w(f), Rw.order(a), Rw.order(s), Rw.order(c), qf}) & Over(qf, L.Line.is_over(x))) -> Ok0(f, L.Line.keep(x, R.Fix.w(f), L.News{a, s, c})):
  match h:
    case Tuple{k, ho}:
      keep(f, x, a, s, c, qf, e, ho, k)

def first.con(+f: R.Fix, +x: L.Line, +k0: U32, +r: L.Us(), +a: L.Queue, +s: L.Queue, +c: L.Queue, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), R.Fix.w(f))) == Fh.Old{L.News.none(), None{}} : Fh.Old}, h: Rl.Went.first(f, L.Went{x, Con{k0, r}}, x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c))) -> Ok0(f, L.Line.keep(x, R.Fix.w(f), L.News{a, s, c})):
  match h:
    case Tuple{k, Tuple{fu, Tuple{_, +y}}}:
      con.keep(f, x, a, s, c, Con{k0, List.append(&2, U32, r, Nil{})}, Equal.trans(Fh.Old, Fh.old(L.Link.side(L.Line.link(x), R.Fix.w(f))), Fh.old(L.Link.side(L.Line.link(x0), R.Fix.w(f))), Fh.Old{L.News.none(), None{}}, y, e), full.ok(f, x, I.Row{R.Fix.w(f), Rw.order(a), Rw.order(s), Rw.order(c), Con{k0, List.append(&2, U32, r, Nil{})}}, Con{k0, List.append(&2, U32, r, Nil{})}, fu, k))

def first(+f: R.Fix, g: L.Went, n: L.News, +x0: L.Line, +e: {Fh.old(L.Link.side(L.Line.link(x0), R.Fix.w(f))) == Fh.Old{L.News.none(), None{}} : Fh.Old}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), h: @+a: L.Queue -> @+s: L.Queue -> @+c: L.Queue -> {n == L.News{a, s, c} : L.News} -> Rl.Went.first(f, g, x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c))) -> Ok0(f, L.Went.first(g, R.Fix.w(f), n)):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      first.nil(f, x, a, s, c, x0, e, hw, hm, h(a)(s)(c)({==}))
    case L.Went{+x, Con{+k, +r}} L.News{+a, +s, +c}:
      first.con(f, x, k, r, a, s, c, x0, e, h(a)(s)(c)({==}))

def old.unheard(s: L.Side) -> {Fh.old(L.Side.unheard(s)) == Fh.Old{L.News.none(), None{}} : Fh.Old}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def user.link(m: Maybe<&2, Ro.Say<L.Body>>, l: L.Link, +w: L.Who, -c: Nat, -o: Bool) -> {L.Link.side(L.Line.link(L.Line.user(L.Line{l, Nil{}, c, o}, m)), w) == L.Link.side(l, w) : L.Side}:
  match m:
    case Some{+u}:
      Rw.side.gone(l, L.Say.body(u), w)
    case None{}:
      {==}

def whole(+f: R.Fix, +l: L.Link, +x0: L.Line, +a: L.Queue, +s: L.Queue, +c: L.Queue, +en: {L.Side.news(L.Link.side(l, R.Fix.w(f))) == L.News{a, s, c} : L.News}, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), x1: Ln.Ok(f, x0, Rw.row0(l, R.Fix.w(f)))) -> Rl.Went.first(f, L.Line.go(L.Side.first(L.Link.side(l, R.Fix.w(f))), L.What.answer{}, R.Fix.w(f), x0), x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c)):
  +qf = {L.Side.first(L.Link.side(l, R.Fix.w(f))) : L.Us()}
  Rl.go.first(qf, f, x0, Nil{}, Rw.order(a), Rw.order(s), Rw.order(c), hw, hm, (%Equal.sym(L.Us(), List.append(&2, U32, qf, Nil{}), qf, K.app.nil(U32, qf)) : Ln.Ok(f, x0, I.Row{R.Fix.w(f), Rw.order(a), Rw.order(s), Rw.order(c), _});
    %en : Ln.Ok(f, x0, I.Row{R.Fix.w(f), Rw.order(I.answers(_)), Rw.order(I.submits(_)), Rw.order(I.cancels(_)), qf}); x1))

# LAW: the row of the role w
def line(+f: R.Fix, +l: L.Link, +c0: Nat, +e0: {R.Fix.l0(f) == l : L.Link}, +fl: St.Fine(l, Rw.base(f), Nil{}, 0n, 0n), hb: Bl.Blocks(l, R.mean(f)), ha: R.Awake(l, R.Fix.w(f)), ht: Ta.Talks(l, R.Fix.d(f), R.Fix.w(f), R.Fix.t(f)), hq: Ln.Waits(l, R.Fix.w(f), R.Fix.t(f)), +hu: Ln.Speaks(f, L.Side.user(L.Link.side(l, R.Fix.w(f)))), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), +hm: Ca.Mains(f), tk: Tk.Tokens(R.Fix.r(f), l, R.Fix.d(f))) ->
  Ok0(f, L.Link.line(R.Fix.w(f), L.Line{l, Nil{}, c0, L.Wait.is_none(L.Side.wait(L.Link.side(l, R.Fix.w(f))))})):
  +x0 = {L.Line.user(L.Line{L.Link.set(l, R.Fix.w(f), L.Side.unheard(L.Link.side(l, R.Fix.w(f)))), Nil{}, c0, L.Wait.is_none(L.Side.wait(L.Link.side(l, R.Fix.w(f))))}, L.Side.user(L.Link.side(l, R.Fix.w(f)))) : L.Line}
  +u1 = {L.Link.set(l, R.Fix.w(f), L.Side.unheard(L.Link.side(l, R.Fix.w(f)))) : L.Link}
  +e = {Equal.trans(Fh.Old, Fh.old(L.Link.side(L.Line.link(x0), R.Fix.w(f))), Fh.old(L.Side.unheard(L.Link.side(l, R.Fix.w(f)))), Fh.Old{L.News.none(), None{}}, Equal.cong(L.Side, Fh.Old, z => Fh.old(z), L.Link.side(L.Line.link(x0), R.Fix.w(f)), L.Side.unheard(L.Link.side(l, R.Fix.w(f))),
    Equal.trans(L.Side, L.Link.side(L.Line.link(x0), R.Fix.w(f)), L.Link.side(u1, R.Fix.w(f)), L.Side.unheard(L.Link.side(l, R.Fix.w(f))), user.link(L.Side.user(L.Link.side(l, R.Fix.w(f))), u1, R.Fix.w(f), c0, L.Wait.is_none(L.Side.wait(L.Link.side(l, R.Fix.w(f))))), Rw.side.set(l, R.Fix.w(f), L.Side.unheard(L.Link.side(l, R.Fix.w(f)))))), old.unheard(L.Link.side(l, R.Fix.w(f)))) : {Fh.old(L.Link.side(L.Line.link(x0), R.Fix.w(f))) == Fh.Old{L.News.none(), None{}} : Fh.Old}}
  first(f, L.Line.go(L.Side.first(L.Link.side(l, R.Fix.w(f))), L.What.answer{}, R.Fix.w(f), x0), L.Side.news(L.Link.side(l, R.Fix.w(f))), x0, e, hw, hm, +a => +s => +c => en =>
    whole(f, l, x0, a, s, c, en, hw, hm, Ln.start(f, l, c0, e0, fl, hb, ha, ht, hq, hu, tk)))

