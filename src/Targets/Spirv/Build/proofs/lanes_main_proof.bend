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

# What M1 asks
# ------------

def Stands(+n: Nat, +l: Nat, +ls: Od.Lanes(), +d: M.Disp, +c: Ln.Code, +r: Nat, +bs: Mm.Buffers) -> Type:
  Od.And(Tl.All.stand(n, l, ls, G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, bs), Tl.Alones(n, l, ls, G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, bs))

def stands.more(+p: Nat, +l: Nat, +x: Ln.Lane, +rest: Od.Lanes(), +d: M.Disp, +c: Ln.Code, +r: Nat, +bs: Mm.Buffers, a: Tl.Stands(G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, Gr.U(l), x, bs),
  b: Tg.Alone(G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, Gr.U(l), x, bs), h: Stands(p, 1n+l, rest, d, c, r, bs)) -> Stands(1n+p, l, Con{x, rest}, d, c, r, bs):
  match h:
    case (g, k):
      ((a, g), (b, k))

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

def one.end(+a: Mm.Buffers, +b: Mm.Buffers, x: Maybe<&2, Mm.Buffers>, e: {x == Some{a} : Maybe<&2, Mm.Buffers>}, g: {x == Some{b} : Maybe<&2, Mm.Buffers>}) -> {a == b : Mm.Buffers}:
  Equal.cong(Maybe<&2, Mm.Buffers>, Mm.Buffers, z => Maybe.default(&2, Mm.Buffers, z, a), Some{a}, Some{b}, (%e : {_ == Some{b} : Maybe<&2, Mm.Buffers>}; g))

def means.next(t: N.Turn, +e: U32, a: S.All, h: N.Means(t, a)) -> N.Means(M.Turn.next(t, e), a):
  match t h:
    case N.Turn{_, _, _, _, _, _} x:
      x

def fits.one(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, f: M.Fits(d, two, w, bs)) -> Gc.Le(1n, w):
  match d f:
    case M.Disp{_, _, _} Tuple{_, Tuple{Tuple{e, _}, _}}:
      e

def fits.le(d: M.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, f: M.Fits(d, two, w, bs)) -> Gc.Le(w, M.Disp.n(d)):
  match d f:
    case M.Disp{_, _, _} Tuple{_, Tuple{Tuple{_, Tuple{e, _}}, _}}:
      e

def ordered(+d: M.Disp, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, h: Stands(M.Disp.n(d), 0n, ls, d, c, r, Mm.Buffers.settle(bs)),
  g: Or.Apart(Tl.Touches.of(M.Disp.n(d), 0n, G.Group.shader(), M.Vars(d), M.Disp.k(d), Mm.Buffers.settle(bs)))) -> Goal(G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, M.Disp.n(d), ls, Mm.Buffers.settle(bs), order):
  match h:
    case (+x, y):
      goal(G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, M.Disp.n(d), ls, Mm.Buffers.settle(bs), order, Se.twice(bs), x, y, g)

