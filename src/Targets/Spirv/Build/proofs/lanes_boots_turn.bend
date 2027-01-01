# A dispatch between two calls: Turn.law of lanes_boots.bend from the laws of its parts
# =======================================================================================
#
# As lanes_main_proof.bend for a dispatch with a call. The first lane goes one step of its Road, or comes to the call. When it comes to the call, the others go on as in lanes_main.bend. Else none of them has
# work, and each does the same (./lanes_idle_law.bend). A Road is a function, and a function can be used once. So the first lane goes first here, and what its run gives is an equation that the others and M1 use.
#   First.law  the first lane, from Boots. All that it touches is in its part of the deal
#   in_order   LEMMA: so is what each other lane touches (./lanes_idle_share.bend). So no two lanes race, and the word 1 stays (./lanes_boots_deal.bend). That each lane ends alone is quiet of
#              ./lanes_idle_quiet.bend. What the end of the state of all lanes is for the host: LEMMA ends of ./lanes_over.bend
#   turn       LEMMA: Turn.law, from these and from the laws of lanes_main.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../shared/target.bend as Tt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together_writes.bend as Wr
import ../../Machine/proofs/together_marks.bend as Tk
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/settle.bend as Se
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_goal.bend as Tg
import ../../Machine/proofs/together_order.bend as Or
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/together_each.bend as Te
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_main_proof.bend as Mp
import ./lanes_boots.bend as B
import ./lanes_boots_question.bend as Bq
import ./lanes_over.bend as La
import ./lanes_idle_law.bend as Il
import ./lanes_idle_quiet.bend as Iq
import ./lanes_idle_share.bend as Ih
import ./lanes_boots_deal.bend as Bd
import ./lanes_stay_deal.bend as Sd
import ./lanes_stay_one.bend as So

# The laws of the parts
# ---------------------

# the same in the middle of a dispatch
def Amid(t: N.Turn, +l: Nat, +w0: Nat, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(B.Others(N.Turn{g, q, s, r, e, w}, g, r, e, l, bs), Gc.And(Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, 0, 0, 0, 0), N.Boards.quiet(w0, bs, N.Prog.two(g), N.Other(r), e)),
        Gc.And(N.Firsts(bs, N.Prog.two(g), r, e, w, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), r, l, w))))

# and of the first lane
def Root.of(+said: Bool, +k: Nat, +d: B.Driver, +o: B.Says, t: N.Turn, +xs: Md.Bytes(), +bs: Mm.Buffers) -> Type:
  match t:
    case N.Turn{+g, +q, +s, _, +e, _}:
      B.Root(said, k, d, g, q, s, e, o, xs, bs)

# the first lane came nearer to the call, or the call came
def First.gives(+t: N.Turn, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers) -> Type:
  Either<(Sigma<Nat, j => S.Yes(Nat.is_lt(j, k)) & B.Mid(j, h, o, t, xs, 1n, w0, bs)>), ({o == B.Says.has{} : B.Says} & N.Mid(t, 1n, w0, bs))>

# how many words the memory has
def Mem(+bs: Mm.Buffers) -> Nat:
  U32.to_nat(Maybe.default(&2, U32, W.Size(bs, 1), 0))

# who may touch what in this dispatch: all of the memory and the arrays are the first lane's
def Deals(+t: N.Turn, +bs: Mm.Buffers) -> D.Deals():
  Ih.Deals(t, bs, Mem(bs))

def First.own(+t: N.Turn, +d: M.Disp, +bs: Mm.Buffers) -> Data:
  Zo.Inside(So.Touched(d, 0n, bs), D.Zones(0n, Deals(t, bs)))

# M.Right is used once: one for the run of the passes, one for what they touch
def Twice(+k: Nat, +t: N.Turn) -> Type:
  M.Rights(k, t) & M.Rights(k, t)

def First.after(+t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, Me.St, x => {M.Run(d, 0n, bs) == Some{x} : Maybe<&2, Me.St>} & First.own(t, d, bs) & First.gives(t, w0, k, h, o, xs, T.St.buffers(x)) & Mp.Fits(t, d, T.St.buffers(x))>

# after the call the lane works on, and each pass needs M.Right
def First.law() -> Type:
  @+t: N.Turn -> @+d: M.Disp -> @+w0: Nat -> @+k: Nat -> @+h: B.Driver -> @+o: B.Says -> @+xs: Md.Bytes() -> @+bs: Mm.Buffers -> Twice(3n+M.Disp.k(d), t) -> Gc.Le(1n, w0) -> Mp.Fits(t, d, Mm.Buffers.settle(bs)) -> M.Few(M.Turn.two(t), Mm.Buffers.settle(bs)) -> B.Code.of(t, Mm.Buffers.settle(bs)) ->
    B.Boots(True{}, k, h, o, M.Turn.last(t, w0), xs, bs) -> First.after(t, d, w0, k, h, o, xs, Mm.Buffers.settle(bs))

# the lane 1 + l keeps the state of a dispatch in which the call did not come: idle of ./lanes_idle_law.bend
def Idle.after(+t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, Me.St, x => {M.Run(d, 1n+l, bs) == Some{x} : Maybe<&2, Me.St>} & B.Mid(k, h, o, t, xs, 2n+l, w0, T.St.buffers(x)) & Mp.Fits(t, d, T.St.buffers(x))>

# The state in parts
# ------------------

def boots.around(t: N.Turn, +said: Bool, +k: Nat, +d: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, h: B.Boots(said, k, d, o, t, xs, bs)) -> Root.of(said, k, d, o, t, xs, Mm.Buffers.settle(bs)) & Iq.Around(t, Mm.Buffers.settle(bs)):
  match t h:
    case N.Turn{_, _, _, _, _, _} x:
      x

def boots.of(t: N.Turn, +said: Bool, +k: Nat, +d: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, h: Root.of(said, k, d, o, t, xs, Mm.Buffers.settle(bs)), a: Iq.Around(t, Mm.Buffers.settle(bs))) -> B.Boots(said, k, d, o, t, xs, bs):
  match t h a:
    case N.Turn{_, _, _, _, _, _} x y:
      (x, y)

# after the last lane, the state is that between two dispatches
def mid.boots(t: N.Turn, +k: Nat, +d: B.Driver, +o: B.Says, +xs: Md.Bytes(), +w0: Nat, +bs: Mm.Buffers, +cl: Tl.Clean(bs), h: B.Mid(k, d, o, t, xs, M.Turn.w(t), w0, bs)) -> B.Boots(False{}, k, d, o, t, xs, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{root, Tuple{+others, Tuple{_, Tuple{+firsts, +banks}}}}:
      %Equal.sym(Mm.Buffers, Mm.Buffers.settle(bs), bs, cl) : B.Root(False{}, k, d, g, q, s, e, o, xs, _) & Gc.And(B.Others(N.Turn{g, q, s, r, e, w}, g, r, e, w, _), Gc.And(N.Firsts(_, N.Prog.two(g), r, e, w, 0, 0, 0, 0), N.Banks.now(_, N.Prog.two(g), r, w, w)))
      (root, (others, (firsts, banks)))

# Sizes
# -----

def size.word(d: Mm.Buffer, +i: U32, +x: Word(32n)) -> {Mm.Buffer.size(Mm.Buffer.with_word(d, i, x)) == Mm.Buffer.size(d) : U32}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def size.put(q: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +i: U32, +x: Word(32n), e: {Mm.Buffers.at(m, b) == q : Maybe<&2, Mm.Buffer>}) -> {Tk.Sizes(Wr.Put.at(q, m, b, i, x)) == Tk.Sizes(m) : Tr.Tree<U32>}:
  match q:
    case None{}:
      {==}
    case Some{+d}:
      Tk.size.with(m, b, Mm.Buffer.with_word(d, i, x), d, e, size.word(d, i, x))

def size.do(e: Wr.Ev, +m: Mm.Buffers) -> {Tk.Sizes(Wr.Do(e, m)) == Tk.Sizes(m) : Tr.Tree<U32>}:
  match e:
    case Wr.Ev.none{}:
      {==}
    case Wr.Ev.read{_, _}:
      {==}
    case Wr.Ev.write{+b, +i, +x}:
      size.put(Mm.Buffers.at(m, b), m, b, i, x, {==})

def size.dos(es: Or.Evs(), +m: Mm.Buffers) -> {Tk.Sizes(Wr.Dos(es, m)) == Tk.Sizes(m) : Tr.Tree<U32>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.trans(Tr.Tree<U32>, Tk.Sizes(Wr.Dos(rest, Wr.Do(e, m))), Tk.Sizes(Wr.Do(e, m)), Tk.Sizes(m), size.dos(rest, Wr.Do(e, m)), size.do(e, m))

def size.of(+u: Mm.Buffers, +m: Mm.Buffers, +b: U32, +e: {Tk.Sizes(u) == Tk.Sizes(m) : Tr.Tree<U32>}) -> {W.Size(u, b) == W.Size(m, b) : Maybe<&2, U32>}:
  K.trans3(Maybe<&2, U32>, W.Size(u, b), Tr.Tree.get(U32, Tk.Sizes(u), b), Tr.Tree.get(U32, Tk.Sizes(m), b), W.Size(m, b),
    Equal.sym(Maybe<&2, U32>, Tr.Tree.get(U32, Tk.Sizes(u), b), W.Size(u, b), Tk.size.at(u, b)), Equal.cong(Tr.Tree<U32>, Maybe<&2, U32>, x => Tr.Tree.get(U32, x, b), Tk.Sizes(u), Tk.Sizes(m), e), Tk.size.at(m, b))

# LEMMA: the size of each buffer is the same, also when the marks went away
def sizes(+u: Mm.Buffers, +bs: Mm.Buffers, +e: {Tk.Sizes(u) == Tk.Sizes(Mm.Buffers.settle(bs)) : Tr.Tree<U32>}) -> B.Sizes(bs, u):
  +f = {Equal.trans(Tr.Tree<U32>, Tk.Sizes(u), Tk.Sizes(Mm.Buffers.settle(bs)), Tk.Sizes(bs), e, Tl.sizes(bs)) : {Tk.Sizes(u) == Tk.Sizes(bs) : Tr.Tree<U32>}}
  (size.of(u, bs, 0, f), (size.of(u, bs, 1, f), (size.of(u, bs, 2, f), size.of(u, bs, 3, f))))

# The lanes one after the other
# -----------------------------

# the lanes from l on, after which the call has not come
def Ends(+n: Nat, +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, Mm.Buffers, u => Od.And({Mp.Runs(n, l, d, bs) == Some{u} : Maybe<&2, Mm.Buffers>}, B.Mid(k, h, o, t, xs, M.Turn.w(t), w0, u))>

def idle.go(+p: Nat, +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +x: Me.St, +e: {M.Run(d, l, bs) == Some{x} : Maybe<&2, Me.St>}, y: Ends(p, 1n+l, t, d, w0, k, h, o, xs, T.St.buffers(x))) ->
  Ends(1n+p, l, t, d, w0, k, h, o, xs, bs):
  match y:
    case (+u, (+g, mid)):
      (u, (Tl.bind.some(M.Run(d, l, bs), x, z => Mp.Runs(p, 1n+l, d, T.St.buffers(z)), Some{u}, e, g), mid))

def idle.next(+p: Nat, +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, y: Idle.after(t, d, l, w0, k, h, o, xs, bs),
  go: @+x: Me.St -> @+f: Mp.Fits(t, d, T.St.buffers(x)) -> B.Mid(k, h, o, t, xs, 2n+l, w0, T.St.buffers(x)) -> Ends(p, 2n+l, t, d, w0, k, h, o, xs, T.St.buffers(x))) -> Ends(1n+p, 1n+l, t, d, w0, k, h, o, xs, bs):
  match y:
    case (+x, (+e, (mid, +f))):
      idle.go(p, 1n+l, t, d, w0, k, h, o, xs, bs, x, e, go(x)(f)(mid))

# the last dispatch had no more lanes than there can be
def last.few(t: N.Turn, +w0: Nat, +bs: Mm.Buffers, a: Iq.Around(M.Turn.last(t, w0), bs)) -> Gc.Le(w0, 64n):
  match t a:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{Tuple{Tuple{_, +le}, _}, _}:
      le

# p lanes without work from 1 + l on, and then q lanes that take no part
def idle(p: Nat, +q: Nat, +t: N.Turn, rests: M.Rest.laws(q), +d: M.Disp, +l: Nat, +w0: Nat, +w64: Gc.Le(w0, 64n), +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +e: {Nat.add(p, 1n+l) == M.Turn.w(t) : Nat},
  +n: {Nat.add(q, M.Turn.w(t)) == M.Disp.n(d) : Nat}, +f: Mp.Fits(t, d, bs), mid: B.Mid(k, h, o, t, xs, 1n+l, w0, bs)) -> Ends(Nat.add(p, q), 1n+l, t, d, w0, k, h, o, xs, bs):
  match p:
    case 0n:
      %Equal.sym(Nat, 1n+l, M.Turn.w(t), e) : Ends(q, _, t, d, w0, k, h, o, xs, bs)
      (bs, (Mp.rest(q, rests, t, d, M.Turn.w(t), bs, K.le.refl(M.Turn.w(t)), n, f), (%e : B.Mid(k, h, o, t, xs, _, w0, bs); mid)))
    case 1n++p1:
      idle.next(Nat.add(p1, q), l, t, d, w0, k, h, o, xs, bs, Il.idle(t, d, l, w0, k, h, o, xs, bs, Mp.next.le(p1, 1n+l, M.Turn.w(t), e), w64, f, mid),
        x => fx => m => idle(p1, q, t, rests, d, 1n+l, w0, w64, k, h, o, xs, T.St.buffers(x), Mp.next.sum(p1, 1n+l, M.Turn.w(t), e), n, fx, m))

# What M1 asks
# ------------

# each of the n lanes from l on ends when it is alone
def Alls(n: Nat, +l: Nat, +d: M.Disp, +bs: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(S.Yes(Maybe.is_some(&2, Me.St, M.Run(d, l, bs))), Alls(p, 1n+l, d, bs))

def alls(n: Nat, +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +w1: Gc.Le(1n, w0), +bs: Mm.Buffers, +e: {Nat.add(n, 1n+l) == M.Disp.n(d) : Nat}, +f: Mp.Fits(t, d, bs), +a: Iq.Around(M.Turn.last(t, w0), bs)) -> Alls(n, 1n+l, d, bs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Iq.quiet(t, d, l, w0, bs, Mp.next.le(p, 1n+l, M.Disp.n(d), e), w1, f, a), alls(p, 1n+l, t, d, w0, w1, bs, Mp.next.sum(p, 1n+l, M.Disp.n(d), e), f, a))

# and what it touches is in its part of the deal
def each(n: Nat, +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +w1: Gc.Le(1n, w0), +bs: Mm.Buffers, +e: {Nat.add(n, 1n+l) == M.Disp.n(d) : Nat}, +f: Mp.Fits(t, d, bs), +a: Iq.Around(M.Turn.last(t, w0), bs)) ->
  Te.Alone(n, 1n+l, G.Group.shader(), M.Vars(d), M.Disp.k(d), Deals(t, bs), bs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ((Iq.quiet(t, d, l, w0, bs, Mp.next.le(p, 1n+l, M.Disp.n(d), e), w1, f, a), Ih.share(t, d, l, w0, bs, Mem(bs), Mp.next.le(p, 1n+l, M.Disp.n(d), e), w1, f, a)), each(p, 1n+l, t, d, w0, w1, bs, Mp.next.sum(p, 1n+l, M.Disp.n(d), e), f, a))

# LEMMA: all lanes one after the other. n is one more than m
def in_order(+m: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +w1: Gc.Le(1n, w0), +bs: Mm.Buffers, +n: {1n+m == M.Disp.n(d) : Nat}, +f: Mp.Fits(t, d, bs), +a: Iq.Around(M.Turn.last(t, w0), bs), +some: S.Yes(Maybe.is_some(&2, Me.St, M.Run(d, 0n, bs))), +o: First.own(t, d, bs)) -> Bd.InOrder(d, Deals(t, bs), bs):
  Te.all(M.Disp.n(d), G.Group.shader(), M.Vars(d), M.Disp.k(d), Deals(t, bs), bs, Bd.fine(M.Turn.two(t), Sd.Bank(t), Gr.U(M.Turn.w(t)), Sd.Code(bs), Sd.Arrays(bs), Mem(bs)),
    (%n : Te.Alone(_, 0n, G.Group.shader(), M.Vars(d), M.Disp.k(d), Deals(t, bs), bs); ((some, o), each(m, 0n, t, d, w0, w1, bs, Equal.trans(Nat, Nat.add(m, 1n), 1n+m, M.Disp.n(d), K.add.comm(m, 1n), n), f, a))))

def stands(n: Nat, +l: Nat, ls: Od.Lanes(), +d: M.Disp, +c: Ln.Code, +r: Nat, +bs: Mm.Buffers, y: Alls(n, l, d, bs), m: M.Module.go(n, l, ls, d, c, r, bs)) -> Mp.Stands(n, l, ls, d, c, r, bs):
  match n ls y m:
    case 0n Nil{} _ _:
      (Unit{}, Unit{})
    case 0n Con{+x, +rest} _ z:
      Empty.absurd(Mp.Stands(0n, l, Con{x, rest}, d, c, r, bs), z)
    case 1n++p Nil{} _ z:
      Empty.absurd(Mp.Stands(1n+p, l, Nil{}, d, c, r, bs), z)
    case 1n++p Con{+x, +rest} Tuple{one, more} Tuple{go, Tuple{alone, ms}}:
      Mp.stands.more(p, l, x, rest, d, c, r, bs, go(one), alone, stands(p, 1n+l, rest, d, c, r, bs, more, ms))

# as Mp.Goal, and no buffer gets longer or shorter
def Goal(+d: M.Disp, +c: Ln.Code, +r: Nat, +ls: Od.Lanes(), +m: Mm.Buffers, +order: List<&2, Nat>) -> Type:
  Sigma<&2, &1, Mm.Buffers, u => Od.And(Tl.Clean(u), Od.And({Tk.Sizes(u) == Tk.Sizes(m) : Tr.Tree<U32>}, Od.And({Mp.Runs(M.Disp.n(d), 0n, d, m) == Some{u} : Maybe<&2, Mm.Buffers>}, Od.Done(Nat.mul(M.Disp.n(d), r), c, u, Ds.Run.on{ls, m}, order))))>

def goal(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +w: Nat, +ls: Od.Lanes(), +m: Mm.Buffers, +order: List<&2, Nat>, +em: Tl.Clean(m), +h: Tl.All.stand(w, 0n, ls, s, vs, k, c, r, m), alone: Tl.Alones(w, 0n, ls, s, vs, k, c, r, m),
  +g: Or.Apart(Tl.Touches.of(w, 0n, s, vs, k, m))) ->
  Sigma<&2, &1, Mm.Buffers, u => Od.And(Tl.Clean(u), Od.And({Tk.Sizes(u) == Tk.Sizes(m) : Tr.Tree<U32>}, Od.And({T.Runs(w, 0n, s, vs, k, m) == Some{u} : Maybe<&2, Mm.Buffers>}, Od.Done(Nat.mul(w, r), c, u, Ds.Run.on{ls, m}, order))))>:
  +ps = Tl.Parts.of(w, 0n, ls, s, vs, k, r, m)
  (Wr.Dos(Or.Left(ps, c), m), (Tl.clean.dos(Or.Left(ps, c), m, em), (size.dos(Or.Left(ps, c), m), (Tl.runs(w, 0n, ls, s, vs, k, c, r, m, m, em, em, h, alone, g, Tl.sees.start(w, 0n, s, vs, k, m, em)),
    (%Tl.sum.of(w, 0n, ls, s, vs, k, c, r, m, h) : Od.Done(_, c, Wr.Dos(Or.Left(ps, c), m), Ds.Run.on{ls, m}, order);
      (%Tl.lanes.of(w, 0n, ls, s, vs, k, c, r, m, h) : Od.Done(Or.Sum(ps), c, Wr.Dos(Or.Left(ps, c), m), Ds.Run.on{_, m}, order);
        (%em : Od.Done(Or.Sum(ps), c, Wr.Dos(Or.Left(ps, c), _), Ds.Run.on{Or.Lanes(ps), m}, order);
          Or.any_order(ps, c, m, order, Tl.helds.of(w, 0n, ls, s, vs, k, c, r, m, em, h),
            (%Tl.words.of(w, 0n, ls, s, vs, k, c, r, m, h) : Or.Apart(_); g)))))))))

def ordered(+d: M.Disp, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, h: Mp.Stands(M.Disp.n(d), 0n, ls, d, c, r, Mm.Buffers.settle(bs)),
  +g: Or.Apart(Tl.Touches.of(M.Disp.n(d), 0n, G.Group.shader(), M.Vars(d), M.Disp.k(d), Mm.Buffers.settle(bs)))) -> Goal(d, c, r, ls, Mm.Buffers.settle(bs), order):
  match h:
    case (+x, y):
      goal(G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, M.Disp.n(d), ls, Mm.Buffers.settle(bs), order, Se.twice(bs), x, y, g)

# The law
# -------

# the laws of the parts, as often as they are used
def Laws(+t: N.Turn, +d: M.Disp) -> Type:
  (First.law() & Twice(3n+M.Disp.k(d), t)) & M.Lane.laws(Nat.sub(M.Turn.w(t), 1n), t, d) & M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))) & M.Close.law()

# after all lanes: the call has not come, or it has
def After(+t: N.Turn, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +u: Mm.Buffers) -> Type:
  Either<(Sigma<Nat, j => S.Yes(Nat.is_lt(j, k)) & B.Mid(j, h, o, t, xs, M.Turn.w(t), w0, u)>), ({o == B.Says.has{} : B.Says} & N.Mid(t, M.Turn.w(t), w0, u))>

def All.after(+n: Nat, +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, Mm.Buffers, u => Od.And({Mp.Runs(n, l, d, bs) == Some{u} : Maybe<&2, Mm.Buffers>}, After(t, w0, k, h, o, xs, u))>

def left.of(+n: Nat, +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +j: Nat, +lt: S.Yes(Nat.is_lt(j, k)), y: Ends(n, l, t, d, w0, j, h, o, xs, bs)) -> All.after(n, l, t, d, w0, k, h, o, xs, bs):
  match y:
    case (+u, (+e, mid)):
      (u, (e, Inl{(j, (lt, mid))}))

def right.of(+n: Nat, +l: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +e: {o == B.Says.has{} : B.Says}, y: Mp.Ends(n, l, t, d, w0, bs)) -> All.after(n, l, t, d, w0, k, h, o, xs, bs):
  match y:
    case (+u, (+g, mid)):
      (u, (g, Inr{(e, mid)}))

# the lanes after the first one
def others(+p: Nat, +q: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +w64: Gc.Le(w0, 64n), lanes: M.Lane.laws(p, t, d), rests: M.Rest.laws(q), +e: {Nat.add(p, 1n) == M.Turn.w(t) : Nat},
  +n: {Nat.add(q, M.Turn.w(t)) == M.Disp.n(d) : Nat}, +f: Mp.Fits(t, d, bs), y: First.gives(t, w0, k, h, o, xs, bs)) -> All.after(Nat.add(p, q), 1n, t, d, w0, k, h, o, xs, bs):
  match y:
    case Inl{Tuple{+j, Tuple{+lt, mid}}}:
      left.of(Nat.add(p, q), 1n, t, d, w0, k, h, o, xs, bs, j, lt, idle(p, q, t, rests, d, 0n, w0, w64, j, h, o, xs, bs, e, n, f, mid))
    case Inr{Tuple{+g, mid}}:
      right.of(Nat.add(p, q), 1n, t, d, w0, k, h, o, xs, bs, g, Mp.work(p, q, t, d, lanes, rests, 1n, w0, bs, e, n, f, Inl{{==}}, mid))

def first.go(+m: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +x: Me.St, +e: {M.Run(d, 0n, bs) == Some{x} : Maybe<&2, Me.St>}, y: All.after(m, 1n, t, d, w0, k, h, o, xs, T.St.buffers(x))) ->
  All.after(1n+m, 0n, t, d, w0, k, h, o, xs, bs):
  match y:
    case (+u, (+g, a)):
      (u, (Tl.bind.some(M.Run(d, 0n, bs), x, z => Mp.Runs(m, 1n, d, T.St.buffers(z)), Some{u}, e, g), a))

def Goal.gives(+t: N.Turn, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +u: Mm.Buffers) -> Type:
  Either<(Sigma<Nat, j => S.Yes(Nat.is_lt(j, k)) & B.Boots(False{}, j, h, o, t, xs, u)>), (Sigma<U32, e => {o == B.Says.has{} : B.Says} & La.Ends(M.Turn.next(t, e), u)>)>

# what the law gives
def Kept(+t: N.Turn, +d: M.Disp, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>) -> Type:
  Sigma<Mm.Buffers, u => Od.Done(Nat.mul(M.Disp.n(d), r), c, u, Ds.Run.on{ls, Mm.Buffers.settle(bs)}, order) & B.Sizes(bs, u) & {Me.Read(u, 0, 1) == Me.Read(bs, 0, 1) : Maybe<&2, U32>} & N.Question.now(Mm.Buffers.settle(u), M.Turn.two(t)) &
    Goal.gives(t, k, h, o, xs, u)>

def came(+t: N.Turn, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +u: Mm.Buffers, +cl: Tl.Clean(u), +g: {o == B.Says.has{} : B.Says}, y: Sigma<U32, e => N.State(M.Turn.next(t, e), u)> & N.Question.now(u, M.Turn.two(t))) -> N.Question.now(Mm.Buffers.settle(u), M.Turn.two(t)) & Goal.gives(t, k, h, o, xs, u):
  match y:
    case Tuple{Tuple{+e, x}, +q}:
      +qs = {(%Equal.sym(Mm.Buffers, Mm.Buffers.settle(u), u, cl) : N.Question.now(_, M.Turn.two(t)); q) : N.Question.now(Mm.Buffers.settle(u), M.Turn.two(t))}
      (qs, Inr{(e, (g, La.ends(M.Turn.next(t, e), u, x)))})

def Aside(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(B.Others(N.Turn{g, q, s, r, e, w}, g, r, e, l, bs), Gc.And(Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, 0, 0, 0, 0), N.Boards.quiet(w0, bs, N.Prog.two(g), N.Other(r), e)), Gc.And(N.Firsts(bs, N.Prog.two(g), r, e, w, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), r, l, w))))

def mid.back(+k: Nat, +d: B.Driver, +o: B.Says, +xs: Md.Bytes(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +bs: Mm.Buffers, +a: Aside(g, q, s, r, e, w, l, w0, bs), h: N.Question.now(bs, N.Prog.two(g)) & B.Root(False{}, k, d, g, q, s, e, o, xs, bs)) ->
  N.Question.now(bs, M.Turn.two(N.Turn{g, q, s, r, e, w})) & B.Mid(k, d, o, N.Turn{g, q, s, r, e, w}, xs, l, w0, bs):
  match h:
    case Tuple{+x, root}:
      (x, (root, a))

def near(+t: N.Turn, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +u: Mm.Buffers, +cl: Tl.Clean(u), +j: Nat, +lt: S.Yes(Nat.is_lt(j, k)), y: N.Question.now(u, M.Turn.two(t)) & B.Mid(j, h, o, t, xs, M.Turn.w(t), w0, u)) -> N.Question.now(Mm.Buffers.settle(u), M.Turn.two(t)) & Goal.gives(t, k, h, o, xs, u):
  match y:
    case Tuple{+q, mid}:
      ((%Equal.sym(Mm.Buffers, Mm.Buffers.settle(u), u, cl) : N.Question.now(_, M.Turn.two(t)); q), Inl{(j, (lt, mid.boots(t, j, h, o, xs, w0, u, cl, mid)))})

# what the host is asked for, after the last lane
def mid.asked(t: N.Turn, +k: Nat, +d: B.Driver, +o: B.Says, +xs: Md.Bytes(), +l: Nat, +w0: Nat, +bs: Mm.Buffers, h: B.Mid(k, d, o, t, xs, l, w0, bs)) -> N.Question.now(bs, M.Turn.two(t)) & B.Mid(k, d, o, t, xs, l, w0, bs):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{root, Tuple{Tuple{Tuple{+f, +o1}, +o2}, +more}}:
      mid.back(k, d, o, xs, g, q, s, r, e, w, l, w0, bs, (((f, o1), o2), more), Bq.question(k, d, g, q, s, e, o, xs, bs, f, root))

def after.end(+t: N.Turn, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +u: Mm.Buffers, +cl: Tl.Clean(u), +w1: Gc.Le(1n, M.Turn.w(t)), close: M.Close.law(), y: After(t, w0, k, h, o, xs, u)) ->
  N.Question.now(Mm.Buffers.settle(u), M.Turn.two(t)) & Goal.gives(t, k, h, o, xs, u):
  match y:
    case Inl{Tuple{+j, Tuple{+lt, mid}}}:
      near(t, w0, k, h, o, xs, u, cl, j, lt, mid.asked(t, j, h, o, xs, M.Turn.w(t), w0, u, mid))
    case Inr{Tuple{+g, mid}}:
      came(t, k, h, o, xs, u, cl, g, Mp.ended(t, w0, u, cl, close, w1, mid))

def word.one(+u: Mm.Buffers, +bs: Mm.Buffers, h: {Me.Read(u, 0, 1) == Me.Read(Mm.Buffers.settle(bs), 0, 1) : Maybe<&2, U32>}) -> {Me.Read(u, 0, 1) == Me.Read(bs, 0, 1) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 1), Me.Read(Mm.Buffers.settle(bs), 0, 1), Me.Read(bs, 0, 1), h, Tl.read(bs, 0, 1))

def closed(+t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, +w1: Gc.Le(1n, M.Turn.w(t)), +ino: Bd.InOrder(d, Deals(t, Mm.Buffers.settle(bs)), Mm.Buffers.settle(bs)), end: M.Close.law(), g: Goal(d, c, r, ls, Mm.Buffers.settle(bs), order),
  y: All.after(M.Disp.n(d), 0n, t, d, w0, k, h, o, xs, Mm.Buffers.settle(bs))) -> Kept(t, d, k, h, o, xs, bs, ls, c, r, order):
  match g y:
    case Tuple{+u, Tuple{+cl, Tuple{+z, Tuple{+e, done}}}} Tuple{+v, Tuple{+i, a}}:
      (u, (done, (sizes(u, bs, z), (word.one(u, bs, Bd.module(d, M.Turn.two(t), Sd.Bank(t), Gr.U(M.Turn.w(t)), Sd.Code(Mm.Buffers.settle(bs)), Sd.Arrays(Mm.Buffers.settle(bs)), Mem(Mm.Buffers.settle(bs)), Mm.Buffers.settle(bs), u, ino, e)), after.end(t, w0, k, h, o, xs, u, cl, w1, end, (%Mp.one.end(v, u, Mp.Runs(M.Disp.n(d), 0n, d, Mm.Buffers.settle(bs)), i, e) : After(t, w0, k, h, o, xs, _); a))))))

def is_some.of(+m: Maybe<&2, Me.St>, +x: Me.St, e: {m == Some{x} : Maybe<&2, Me.St>}) -> S.Yes(Maybe.is_some(&2, Me.St, m)):
  %Equal.sym(Maybe<&2, Me.St>, m, Some{x}, e) : S.Yes(Maybe.is_some(&2, Me.St, _))
  {==}

# n is one more than m
def begun(+m: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, +n: {1n+m == M.Disp.n(d) : Nat}, +w1: Gc.Le(1n, M.Turn.w(t)), +f: Mp.Fits(t, d, Mm.Buffers.settle(bs)),
  +a: Iq.Around(M.Turn.last(t, w0), Mm.Buffers.settle(bs)), +wa: Gc.Le(1n, w0), close: M.Close.law(), go: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)), +x: Me.St, +own: First.own(t, d, Mm.Buffers.settle(bs)), +e: {M.Run(d, 0n, Mm.Buffers.settle(bs)) == Some{x} : Maybe<&2, Me.St>},
  y: All.after(m, 1n, t, d, w0, k, h, o, xs, T.St.buffers(x))) -> Kept(t, d, k, h, o, xs, bs, ls, c, r, order):
  +some = {is_some.of(M.Run(d, 0n, Mm.Buffers.settle(bs)), x, e) : S.Yes(Maybe.is_some(&2, Me.St, M.Run(d, 0n, Mm.Buffers.settle(bs))))}
  +ino = {in_order(m, t, d, w0, wa, Mm.Buffers.settle(bs), n, f, a, some, own) : Bd.InOrder(d, Deals(t, Mm.Buffers.settle(bs)), Mm.Buffers.settle(bs))}
  closed(t, d, w0, k, h, o, xs, bs, ls, c, r, order, w1, ino, close,
    ordered(d, bs, ls, c, r, order, stands(M.Disp.n(d), 0n, ls, d, c, r, Mm.Buffers.settle(bs),
      (%n : Alls(_, 0n, d, Mm.Buffers.settle(bs)); (some, alls(m, 0n, t, d, w0, wa, Mm.Buffers.settle(bs), Equal.trans(Nat, Nat.add(m, 1n), 1n+m, M.Disp.n(d), K.add.comm(m, 1n), n), f, a))), go), Bd.apart(d, M.Turn.two(t), Sd.Bank(t), Gr.U(M.Turn.w(t)), Sd.Code(Mm.Buffers.settle(bs)), Sd.Arrays(Mm.Buffers.settle(bs)), Mem(Mm.Buffers.settle(bs)), Mm.Buffers.settle(bs), ino)),
    (%n : All.after(_, 0n, t, d, w0, k, h, o, xs, Mm.Buffers.settle(bs)); first.go(m, t, d, w0, k, h, o, xs, Mm.Buffers.settle(bs), x, e, y)))

# the numbers of the lanes: the first one, the others that take part, and those that do not
def count(+w: Nat, +n: Nat, +w1: Gc.Le(1n, w), +le: Gc.Le(w, n)) -> {1n+Nat.add(Nat.sub(w, 1n), Nat.sub(n, w)) == n : Nat}:
  Equal.trans(Nat, 1n+Nat.add(Nat.sub(w, 1n), Nat.sub(n, w)), Nat.add(w, Nat.sub(n, w)), n, Equal.cong(Nat, Nat, x => Nat.add(x, Nat.sub(n, w)), 1n+Nat.sub(w, 1n), w, K.le.sub(1n, w, w1)), K.le.sub(w, n, le))

def firsts(+t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>,
  +wa: Gc.Le(1n, w0), lanes: M.Lane.laws(Nat.sub(M.Turn.w(t), 1n), t, d), rests: M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))), close: M.Close.law(), +w1: Gc.Le(1n, M.Turn.w(t)), +le: Gc.Le(M.Turn.w(t), M.Disp.n(d)), +f: Mp.Fits(t, d, Mm.Buffers.settle(bs)),
  +a: Iq.Around(M.Turn.last(t, w0), Mm.Buffers.settle(bs)), go: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)), y: First.after(t, d, w0, k, h, o, xs, Mm.Buffers.settle(bs))) -> Kept(t, d, k, h, o, xs, bs, ls, c, r, order):
  match y:
    case (+x, (+e, (+own, (gives, +f1)))):
      +w = M.Turn.w(t)
      +p = Nat.sub(w, 1n)
      +q = Nat.sub(M.Disp.n(d), w)
      begun(Nat.add(p, q), t, d, w0, k, h, o, xs, bs, ls, c, r, order, count(w, M.Disp.n(d), w1, le), w1, f, a, wa, close, go, x, own, e,
        others(p, q, t, d, w0, k, h, o, xs, T.St.buffers(x), last.few(t, w0, Mm.Buffers.settle(bs), a), lanes, rests, Equal.trans(Nat, Nat.add(p, 1n), 1n+p, w, K.add.comm(p, 1n), K.le.sub(1n, w, w1)),
          Equal.trans(Nat, Nat.add(q, w), Nat.add(w, q), M.Disp.n(d), K.add.comm(q, w), K.le.sub(w, M.Disp.n(d), le)), f1, gives))

def opened(+t: N.Turn, +d: M.Disp, +w0: Nat, +k: Nat, +h: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, laws: Laws(t, d), +wa: Gc.Le(1n, w0), +few: M.Few(M.Turn.two(t), Mm.Buffers.settle(bs)), +ld: B.Code.of(t, Mm.Buffers.settle(bs)), +f: Mp.Fits(t, d, Mm.Buffers.settle(bs)),
  go: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)), st: Root.of(True{}, k, h, o, M.Turn.last(t, w0), xs, Mm.Buffers.settle(bs)) & Iq.Around(M.Turn.last(t, w0), Mm.Buffers.settle(bs))) -> Kept(t, d, k, h, o, xs, bs, ls, c, r, order):
  match laws st:
    case Tuple{Tuple{first, right}, Tuple{lanes, Tuple{rests, close}}} Tuple{root, +a}:
      firsts(t, d, w0, k, h, o, xs, bs, ls, c, r, order, wa, lanes, rests, close, Mp.fits.one(d, M.Turn.two(t), M.Turn.w(t), Mm.Buffers.settle(bs), f), Mp.fits.le(d, M.Turn.two(t), M.Turn.w(t), Mm.Buffers.settle(bs), f), f, a, go,
        first(t)(d)(w0)(k)(h)(o)(xs)(bs)(right)(wa)(f)(few)(ld)(boots.of(M.Turn.last(t, w0), True{}, k, h, o, xs, bs, root, a)))

# the law for one turn and one dispatch
def Goes(+t: N.Turn, +d: M.Disp) -> Type:
  @+w0: Nat -> @+k: Nat -> @+h: B.Driver -> @+o: B.Says -> @+xs: Md.Bytes() -> @+bs: Mm.Buffers -> @+ls: Od.Lanes() -> @+c: Ln.Code -> @+r: Nat -> @+order: List<&2, Nat> ->
    Gc.Le(1n, w0) -> B.Boots(True{}, k, h, o, M.Turn.last(t, w0), xs, bs) -> M.Few(M.Turn.two(t), Mm.Buffers.settle(bs)) -> B.Code.of(t, Mm.Buffers.settle(bs)) -> Mp.Fits(t, d, Mm.Buffers.settle(bs)) -> M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)) -> Kept(t, d, k, h, o, xs, bs, ls, c, r, order)

# LEMMA: it, from the laws of its parts
def goes(+t: N.Turn, +d: M.Disp, laws: Laws(t, d)) -> Goes(t, d):
  w0 => k => h => o => xs => bs => ls => c => r => order => wa => st => few => +ld => f => go =>
    opened(t, d, w0, k, h, o, xs, bs, ls, c, r, order, laws, wa, few, ld, f, go, boots.around(M.Turn.last(t, w0), True{}, k, h, o, xs, bs, st))

# LEMMA: the law. The proof of M.Right is for one turn, so the laws of the parts are too
def turn(laws: @+t: N.Turn -> @+d: M.Disp -> Laws(t, d)) -> B.Turn.law():
  t => d => w0 => k => h => o => xs => bs => ls => c => r => order => _ => wa => st => few => +ld => f => go =>
    goes(t, d, laws(t)(d))(w0)(k)(h)(o)(xs)(bs)(ls)(c)(r)(order)(wa)(st)(few)(ld)(f)(go)
