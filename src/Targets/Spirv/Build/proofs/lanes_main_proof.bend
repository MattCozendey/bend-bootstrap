# A dispatch keeps what the lanes stand for: the proof from the laws of its parts
# ================================================================================
#
# lanes_main.bend has the statements. Here: the lanes one after the other (work, rest), what M1 asks of them (stands), and X1.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together_writes.bend as Wr
import ../../Machine/proofs/host/settle.bend as Se
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_goal.bend as Tg
import ../../Machine/proofs/together_order.bend as Or
import ../../Machine/proofs/together_law.bend as Tl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M

def Runs(p: Nat, +l: Nat, +d: M.Disp, +bs: Mm.Buffers) -> Maybe<&2, Mm.Buffers>:
  T.Runs(p, l, G.Group.shader(), M.Vars(d), M.Disp.k(d), bs)

def Fits(+t: N.Turn, +d: M.Disp, +bs: Mm.Buffers) -> Data:
  M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs)

# Numbers
# -------

def next.sum(+p: Nat, +l: Nat, +n: Nat, e: {Nat.add(1n+p, l) == n : Nat}) -> {Nat.add(p, 1n+l) == n : Nat}:
  Equal.trans(Nat, Nat.add(p, 1n+l), 1n+Nat.add(p, l), n, K.add.succ(p, l), e)

def next.le(+p: Nat, +l: Nat, +n: Nat, e: {Nat.add(1n+p, l) == n : Nat}) -> Gc.Le(1n+l, n):
  %e : Gc.Le(1n+l, _)
  K.le.both(l, Nat.add(p, l), K.le.right(p, l))

# The lanes that take no part
# ---------------------------

def rest.go(+p: Nat, +t: N.Turn, +d: M.Disp, +l: Nat, +bs: Mm.Buffers, x: Sigma<&2, &2, Me.St, x => K.P2({M.Run(d, l, bs) == Some{x} : Maybe<&2, Me.St>}, {T.St.buffers(x) == bs : Mm.Buffers})>,
  h: {Runs(p, 1n+l, d, bs) == Some{bs} : Maybe<&2, Mm.Buffers>}) -> {Runs(1n+p, l, d, bs) == Some{bs} : Maybe<&2, Mm.Buffers>}:
  match x:
    case (+x, (+e1, +e2)):
      Tl.bind.some(M.Run(d, l, bs), x, z => Runs(p, 1n+l, d, T.St.buffers(z)), Some{bs}, e1, (%Equal.sym(Mm.Buffers, T.St.buffers(x), bs, e2) : {Runs(p, 1n+l, d, _) == Some{bs} : Maybe<&2, Mm.Buffers>}; h))

def rest(q: Nat, laws: M.Rest.laws(q), +t: N.Turn, +d: M.Disp, +l: Nat, +bs: Mm.Buffers, +le: Gc.Le(M.Turn.w(t), l), +e: {Nat.add(q, l) == M.Disp.n(d) : Nat}, +f: Fits(t, d, bs)) -> {Runs(q, l, d, bs) == Some{bs} : Maybe<&2, Mm.Buffers>}:
  match q laws:
    case 0n _:
      {==}
    case 1n++p Tuple{one, more}:
      rest.go(p, t, d, l, bs, one(t)(d)(l)(bs)(le)(next.le(p, l, M.Disp.n(d), e))(f),
        rest(p, more, t, d, 1n+l, bs, K.le.succ(M.Turn.w(t), l, le), next.sum(p, l, M.Disp.n(d), e), f))

# The lanes that take part, one after the other
# ---------------------------------------------

def Ends(+n: Nat, +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, Mm.Buffers, u => Od.And({Runs(n, l, d, bs) == Some{u} : Maybe<&2, Mm.Buffers>}, N.Mid(t, M.Turn.w(t), w0, u))>

def work.go(+p: Nat, +t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +bs: Mm.Buffers, +x: Me.St, +e: {M.Run(d, l, bs) == Some{x} : Maybe<&2, Me.St>}, h: Ends(p, 1n+l, t, d, w0, T.St.buffers(x))) -> Ends(1n+p, l, t, d, w0, bs):
  match h:
    case (+u, (+g, mid)):
      (u, (Tl.bind.some(M.Run(d, l, bs), x, z => Runs(p, 1n+l, d, T.St.buffers(z)), Some{u}, e, g), mid))

def work.next(+p: Nat, +t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +bs: Mm.Buffers, x: M.Lane.after(t, d, l, w0, bs),
  go: @+x: Me.St -> @+f: Fits(t, d, T.St.buffers(x)) -> N.Mid(t, 1n+l, w0, T.St.buffers(x)) -> Ends(p, 1n+l, t, d, w0, T.St.buffers(x))) -> Ends(1n+p, l, t, d, w0, bs):
  match x:
    case (+x, (+e, (mid, +f))):
      work.go(p, t, d, l, w0, bs, x, e, go(x)(f)(mid))

# p lanes from l on have their turn, and then q lanes that take no part
def work(p: Nat, +q: Nat, +t: N.Turn, +d: M.Disp, laws: M.Lane.laws(p, t, d), rests: M.Rest.laws(q), +l: Nat, +w0: Nat, +bs: Mm.Buffers, +e: {Nat.add(p, l) == M.Turn.w(t) : Nat}, +n: {Nat.add(q, M.Turn.w(t)) == M.Disp.n(d) : Nat}, +f: Fits(t, d, bs), +y: M.Ready(l, M.Turn.two(t), bs), mid: N.Mid(t, l, w0, bs)) ->
  Ends(Nat.add(p, q), l, t, d, w0, bs):
  match p laws:
    case 0n _:
      %Equal.sym(Nat, l, M.Turn.w(t), e) : Ends(q, _, t, d, w0, bs)
      (bs, (rest(q, rests, t, d, M.Turn.w(t), bs, K.le.refl(M.Turn.w(t)), n, f), (%e : N.Mid(t, _, w0, bs); mid)))
    case 1n++p1 Tuple{one, Tuple{right, more}}:
      work.next(Nat.add(p1, q), t, d, l, w0, bs, one(t)(d)(l)(w0)(bs)(right)(next.le(p1, l, M.Turn.w(t), e))(f)(y)(mid),
        x => fx => m => work(p1, q, t, d, more, rests, 1n+l, w0, T.St.buffers(x), next.sum(p1, l, M.Turn.w(t), e), n, fx, Inl{K.le.both(0n, l, K.le.of_zero(l))}, m))

# What M1 asks
# ------------

def Stands(+n: Nat, +l: Nat, +ls: Od.Lanes(), +d: M.Disp, +c: Ln.Code, +r: Nat, +bs: Mm.Buffers) -> Type:
  Od.And(Tl.All.stand(n, l, ls, G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, bs), Tl.Alones(n, l, ls, G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, bs))

def stands.more(+p: Nat, +l: Nat, +x: Ln.Lane, +rest: Od.Lanes(), +d: M.Disp, +c: Ln.Code, +r: Nat, +bs: Mm.Buffers, a: Tl.Stands(G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, Gr.U(l), x, bs),
  b: Tg.Alone(G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, Gr.U(l), x, bs), h: Stands(p, 1n+l, rest, d, c, r, bs)) -> Stands(1n+p, l, Con{x, rest}, d, c, r, bs):
  match h:
    case (g, k):
      ((a, g), (b, k))

# each lane that is alone ends, so the lanes of the model do what the shader says
def stands(n: Nat, +l: Nat, ls: Od.Lanes(), laws: M.Alone.laws(n), +t: N.Turn, +d: M.Disp, +c: Ln.Code, +r: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +e: {Nat.add(n, l) == M.Disp.n(d) : Nat}, +f: Fits(t, d, bs), +y: M.Answered(M.Turn.two(t), bs), +h: N.Within(t, 0n, w0, a, bs),
  m: M.Module.go(n, l, ls, d, c, r, bs)) -> Stands(n, l, ls, d, c, r, bs):
  match n ls laws m:
    case 0n Nil{} _ _:
      (Unit{}, Unit{})
    case 0n Con{+x, +rest} _ z:
      Empty.absurd(Stands(0n, l, Con{x, rest}, d, c, r, bs), z)
    case 1n++p Nil{} _ z:
      Empty.absurd(Stands(1n+p, l, Nil{}, d, c, r, bs), z)
    case 1n++p Con{+x, +rest} Tuple{one, more} Tuple{go, Tuple{alone, ms}}:
      stands.more(p, l, x, rest, d, c, r, bs, go(one(t)(d)(l)(w0)(a)(bs)(next.le(p, l, M.Disp.n(d), e))(f)(y)(h)), alone, stands(p, 1n+l, rest, more, t, d, c, r, w0, a, bs, next.sum(p, l, M.Disp.n(d), e), f, y, h, ms))

# as Tl.goal, and the buffers have no marks at the end, as they had none at the start
def Goal(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +w: Nat, +ls: Od.Lanes(), +m: Mm.Buffers, +order: List<&2, Nat>) -> Type:
  Sigma<&2, &1, Mm.Buffers, t => Od.And(Tl.Clean(t), Od.And({T.Runs(w, 0n, s, vs, k, m) == Some{t} : Maybe<&2, Mm.Buffers>}, Od.Done(Nat.mul(w, r), c, t, Ds.Run.on{ls, m}, order)))>

def goal(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +w: Nat, +ls: Od.Lanes(), +m: Mm.Buffers, +order: List<&2, Nat>, +em: Tl.Clean(m), +h: Tl.All.stand(w, 0n, ls, s, vs, k, c, r, m),
  alone: Tl.Alones(w, 0n, ls, s, vs, k, c, r, m), +g: Or.Apart(Tl.Touches.of(w, 0n, s, vs, k, m))) -> Goal(s, vs, k, c, r, w, ls, m, order):
  +ps = Tl.Parts.of(w, 0n, ls, s, vs, k, r, m)
  (Wr.Dos(Or.Left(ps, c), m), (Tl.clean.dos(Or.Left(ps, c), m, em), (Tl.runs(w, 0n, ls, s, vs, k, c, r, m, m, em, em, h, alone, g, Tl.sees.start(w, 0n, s, vs, k, m, em)),
    (%Tl.sum.of(w, 0n, ls, s, vs, k, c, r, m, h) : Od.Done(_, c, Wr.Dos(Or.Left(ps, c), m), Ds.Run.on{ls, m}, order);
      (%Tl.lanes.of(w, 0n, ls, s, vs, k, c, r, m, h) : Od.Done(Or.Sum(ps), c, Wr.Dos(Or.Left(ps, c), m), Ds.Run.on{_, m}, order);
        (%em : Od.Done(Or.Sum(ps), c, Wr.Dos(Or.Left(ps, c), _), Ds.Run.on{Or.Lanes(ps), m}, order);
          Or.any_order(ps, c, m, order, Tl.helds.of(w, 0n, ls, s, vs, k, c, r, m, em, h),
            (%Tl.words.of(w, 0n, ls, s, vs, k, c, r, m, h) : Or.Apart(_); g))))))))

# THE LAW
# -------

# the laws of the parts, as often as they are used
def Laws(+t: N.Turn, +d: M.Disp) -> Type:
  M.Open.law() & M.Lane.laws(M.Turn.w(t), t, d) & M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))) & M.Alone.laws(M.Disp.n(d)) & M.Apart.law() & M.Close.law()

def Kept(+t: N.Turn, +d: M.Disp, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>) -> Type:
  Sigma<Mm.Buffers, u => Od.Done(Nat.mul(M.Disp.n(d), r), c, u, Ds.Run.on{ls, Mm.Buffers.settle(bs)}, order) & (Sigma<U32, e => N.State(M.Turn.next(t, e), u)> & N.Question.now(u, M.Turn.two(t)))>

def one.end(+a: Mm.Buffers, +b: Mm.Buffers, x: Maybe<&2, Mm.Buffers>, e: {x == Some{a} : Maybe<&2, Mm.Buffers>}, g: {x == Some{b} : Maybe<&2, Mm.Buffers>}) -> {a == b : Mm.Buffers}:
  Equal.cong(Maybe<&2, Mm.Buffers>, Mm.Buffers, z => Maybe.default(&2, Mm.Buffers, z, a), Some{a}, Some{b}, (%e : {_ == Some{b} : Maybe<&2, Mm.Buffers>}; g))

def means.next(t: N.Turn, +e: U32, a: S.All, h: N.Means(t, a)) -> N.Means(M.Turn.next(t, e), a):
  match t h:
    case N.Turn{_, _, _, _, _, _} x:
      x

def marked(+t: N.Turn, +u: Mm.Buffers, +cl: Tl.Clean(u), h: Sigma<U32, e => Sigma<S.All, a => N.Means(t, a) & N.Between(M.Turn.next(t, e), a, u)>>) -> Sigma<U32, e => N.State(M.Turn.next(t, e), u)>:
  match h:
    case (+e, (+a, (means, +x))):
      (e, (a, (means.next(t, e, a, means), (%Equal.sym(Mm.Buffers, Mm.Buffers.settle(u), u, cl) : N.Between(M.Turn.next(t, e), a, _); x))))

def asked(+t: N.Turn, +u: Mm.Buffers, +cl: Tl.Clean(u), h: Sigma<U32, e => Sigma<S.All, a => N.Means(t, a) & N.Between(M.Turn.next(t, e), a, u)>> & N.Question.now(u, M.Turn.two(t))) -> Sigma<U32, e => N.State(M.Turn.next(t, e), u)> & N.Question.now(u, M.Turn.two(t)):
  match h:
    case (x, k):
      (marked(t, u, cl, x), k)

def ended(+t: N.Turn, +w0: Nat, +u: Mm.Buffers, +cl: Tl.Clean(u), close: M.Close.law(), +w1: Gc.Le(1n, M.Turn.w(t)), h: N.Mid(t, M.Turn.w(t), w0, u)) -> Sigma<U32, e => N.State(M.Turn.next(t, e), u)> & N.Question.now(u, M.Turn.two(t)):
  match h:
    case (+a, (means, +x)):
      asked(t, u, cl, close(t)(w0)(a)(u)(w1)(means)(x))

def closed(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, close: M.Close.law(), +w1: Gc.Le(1n, M.Turn.w(t)), g: Goal(G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, M.Disp.n(d), ls, Mm.Buffers.settle(bs), order),
  h: Ends(M.Disp.n(d), 0n, t, d, w0, Mm.Buffers.settle(bs))) -> Kept(t, d, bs, ls, c, r, order):
  match g h:
    case Tuple{+u, Tuple{+cl, Tuple{+e, done}}} Tuple{+v, Tuple{+k, mid}}:
      (u, (done, ended(t, w0, u, cl, close, w1, (%one.end(v, u, Runs(M.Disp.n(d), 0n, d, Mm.Buffers.settle(bs)), k, e) : N.Mid(t, M.Turn.w(t), w0, _); mid))))

def fits.one(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, f: M.Fits(d, two, w, bs)) -> Gc.Le(1n, w):
  match d f:
    case M.Disp{_, _, _} Tuple{_, Tuple{Tuple{e, _}, _}}:
      e

def fits.le(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, f: M.Fits(d, two, w, bs)) -> Gc.Le(w, M.Disp.n(d)):
  match d f:
    case M.Disp{_, _, _} Tuple{_, Tuple{Tuple{_, Tuple{e, _}}, _}}:
      e

# all n lanes, of which the first w take part
def all.lanes(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers, lane: M.Lane.laws(M.Turn.w(t), t, d), rests: M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))), +f: Fits(t, d, bs), +y: M.Answered(M.Turn.two(t), bs), mid: N.Mid(t, 0n, w0, bs)) -> Ends(M.Disp.n(d), 0n, t, d, w0, bs):
  +w = M.Turn.w(t)
  +n = M.Disp.n(d)
  +sum = K.le.sub(w, n, fits.le(d, M.Turn.two(t), w, bs, f))
  %sum : Ends(_, 0n, t, d, w0, bs)
  work(w, Nat.sub(n, w), t, d, lane, rests, 0n, w0, bs, K.add.zero(w), Equal.trans(Nat, Nat.add(Nat.sub(n, w), w), Nat.add(w, Nat.sub(n, w)), n, K.add.comm(Nat.sub(n, w), w), sum), f, Inr{y}, mid)

def ordered(+d: M.Disp, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, h: Stands(M.Disp.n(d), 0n, ls, d, c, r, Mm.Buffers.settle(bs)),
  g: Or.Apart(Tl.Touches.of(M.Disp.n(d), 0n, G.Group.shader(), M.Vars(d), M.Disp.k(d), Mm.Buffers.settle(bs)))) -> Goal(G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, M.Disp.n(d), ls, Mm.Buffers.settle(bs), order):
  match h:
    case (+x, y):
      goal(G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, M.Disp.n(d), ls, Mm.Buffers.settle(bs), order, Se.twice(bs), x, y, g)

def opened(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, lane: M.Lane.laws(M.Turn.w(t), t, d), rests: M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))), alone: M.Alone.laws(M.Disp.n(d)), apart: M.Apart.law(), close: M.Close.law(),
  +f: Fits(t, d, Mm.Buffers.settle(bs)), +y: M.Answered(M.Turn.two(t), Mm.Buffers.settle(bs)), m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)), x: N.Mid(t, 0n, w0, Mm.Buffers.settle(bs))) -> Kept(t, d, bs, ls, c, r, order):
  match x:
    case (+a, (means, +h)):
      closed(t, d, w0, bs, ls, c, r, order, close, fits.one(d, M.Turn.two(t), M.Turn.w(t), Mm.Buffers.settle(bs), f),
        ordered(d, bs, ls, c, r, order, stands(M.Disp.n(d), 0n, ls, alone, t, d, c, r, w0, a, Mm.Buffers.settle(bs), K.add.zero(M.Disp.n(d)), f, y, h, m), apart(t)(d)(w0)(a)(Mm.Buffers.settle(bs))(f)(y)(h)),
        all.lanes(t, d, w0, Mm.Buffers.settle(bs), lane, rests, f, y, (a, (means, h))))

# what a means does not depend on the bank or on how many lanes there are
def means.last(t: N.Turn, +w0: Nat, a: S.All, h: N.Means(M.Turn.last(t, w0), a)) -> N.Means(t, a):
  match t h:
    case N.Turn{_, _, _, _, _, _} x:
      x

# X1, from the laws of the parts: M.X1.law with Laws before it
def dispatch(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, laws: Laws(t, d), +o: Gc.Le(1n, w0), st: N.State(M.Turn.last(t, w0), bs), +f: Fits(t, d, Mm.Buffers.settle(bs)), +y: M.Answered(M.Turn.two(t), Mm.Buffers.settle(bs)), m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs))) ->
  Kept(t, d, bs, ls, c, r, order):
  match laws st:
    case Tuple{open, Tuple{lane, Tuple{rests, Tuple{alone, Tuple{apart, close}}}}} Tuple{+a, Tuple{means, +h}}:
      opened(t, d, w0, bs, ls, c, r, order, lane, rests, alone, apart, close, f, y, m, open(t)(d)(w0)(a)(Mm.Buffers.settle(bs))(o)(f)(y)(means.last(t, w0, a, means))(h))

# the same, as the law says it
def x1(laws: @+t: N.Turn -> @+d: M.Disp -> Laws(t, d)) -> M.X1.law():
  t => d => w0 => bs => ls => c => r => order => o => st => f => y => m => dispatch(t, d, w0, bs, ls, c, r, order, laws(t)(d), o, st, f, y, m)
