import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_call_quiet.bend as Cq
import ./lanes_enter_deal.bend as Ed
import ./lanes_enter_offer.bend as Eo
import ./lanes_enter_way.bend as Ew
import ./lanes_kept_back.bend as Kb
import ./lanes_left_boards.bend as Lb
import ./lanes_left_which.bend as Lh
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_works_board.bend as Wb

# A lane that has nothing to do has no task
# =========================================
#
# The lane 1 + k knows that its link 17 is neither 1 nor 4, and the boards that it read give it no offer, or its own board says nothing. So no task of the state is in its hand (LEMMA none). bs: the memory that it reads, ds: the one after Kept.code, of
# which the state speaks.

def Xs() -> Data:
  List<&2, U32>

def Len(xs: Xs()) -> Nat:
  List.length(&2, U32, xs)

def Tasks() -> Data:
  List<&2, S.Task>

# What it knows
# -------------

# what it does is neither 1 nor 4
def Calm(+ds: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(ds, l, two, v), Hp.Ex(U32, d => Gc.And(S.Link.is(v, two, 17, d), Gc.And({U32.is_eq(d, 1) == False{} : Bool}, {U32.is_eq(d, 4) == False{} : Bool})))))

def Busy(+y: U32) -> Data:
  Gc.Alt({y == 1 : U32}, {y == 4 : U32})

def busy.no(+y: U32, +n1: {U32.is_eq(y, 1) == False{} : Bool}, +n4: {U32.is_eq(y, 4) == False{} : Bool}, b: Busy(y)) -> Empty:
  match b:
    case Inl{+e}:
      K.ft(Empty, (%e : {U32.is_eq(_, 1) == False{} : Bool}; n1))
    case Inr{+e}:
      K.ft(Empty, (%e : {U32.is_eq(_, 4) == False{} : Bool}; n4))

def never(+ds: Mm.Buffers, +two: Nat, +l: Nat, +u: Mm.Buffers, +y: U32, +sm: Sw.Small(two), +uw: S.View.of(ds, l, two, u), +g: S.Link.is(u, two, 17, y), +b: Busy(y), c: Calm(ds, two, l)) -> Empty:
  match c:
    case Tuple{+v, Tuple{+vw, Tuple{+d, Tuple{+a, Tuple{+n1, +n4}}}}}:
      +e = {Lh.agree(ds, two, l, v, u, d, y, sm, vw, uw, a, g) : {d == y : U32}}
      busy.no(y, (%e : {U32.is_eq(_, 1) == False{} : Bool}; n1), (%e : {U32.is_eq(_, 4) == False{} : Bool}; n4), b)

# An offer that it takes
# ----------------------

def given.true(+xs: Xs(), +l: Nat, +j: Nat, +h: Nat, t: As.Takes(xs, l, j, h)) -> {Ew.Given(l, xs) == True{} : Bool}:
  (+a, (+b, +c)) = t
  +o = As.Opens(As.First(j, xs))
  +p = {(%b : Gc.Le(1n+_, Nat.add(o, As.Open(Gr.Nth(j, xs)))); (%K.add.succ(o, h) : Gc.Le(_, Nat.add(o, As.Open(Gr.Nth(j, xs)))); K.le.mono(o, 1n+h, As.Open(Gr.Nth(j, xs)), K.lt.le(h, As.Open(Gr.Nth(j, xs)), c)))) : Gc.Le(1n+As.Frees(As.First(l, xs)), Nat.add(o, As.Open(Gr.Nth(j, xs))))}
  +q = {As.opens.step(j, 1n+j, xs, K.le.refl(1n+j)) : Gc.Le(Nat.add(o, As.Open(Gr.Nth(j, xs))), As.Opens(As.First(1n+j, xs)))}
  +s = {(%Equal.sym(Nat, As.Opens(xs), Nat.add(As.Opens(As.First(1n+j, xs)), As.Opens(Bt.After(1n+j, xs))), Se.opens.halves(1n+j, xs)) : Gc.Le(As.Opens(As.First(1n+j, xs)), _); K.le.add(As.Opens(As.First(1n+j, xs)), As.Opens(Bt.After(1n+j, xs)))) : Gc.Le(As.Opens(As.First(1n+j, xs)), As.Opens(xs))}
  +lt = {K.le.lt(As.Frees(As.First(l, xs)), As.Opens(xs), K.le.trans(1n+As.Frees(As.First(l, xs)), Nat.add(o, As.Open(Gr.Nth(j, xs))), As.Opens(xs), p, K.le.trans(Nat.add(o, As.Open(Gr.Nth(j, xs))), As.Opens(As.First(1n+j, xs)), As.Opens(xs), q, s))) : {Nat.is_lt(As.Frees(As.First(l, xs)), As.Opens(xs)) == True{} : Bool}}
  %Equal.sym(Bool, As.Free(Gr.Nth(l, xs)), True{}, a) : {_ && Nat.is_lt(As.Frees(As.First(l, xs)), As.Opens(xs)) == True{} : Bool}
  lt

# a board that says nothing is not of a free lane
def mute.if(q: Bool, +w: U32, +e: U32, +o: {As.Free(w) == False{} : Bool}, +eq: {U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == q : Bool}) -> {As.Free(Bt.Counted(w, e)) == False{} : Bool}:
  match q:
    case True{}:
      %Equal.sym(U32, Bt.Counted(w, e), w, Wb.counted(True{}, w, e, eq)) : {As.Free(_) == False{} : Bool}
      o
    case False{}:
      %Equal.sym(U32, Bt.Counted(w, e), 0, Wb.counted(False{}, w, e, eq)) : {As.Free(_) == False{} : Bool}
      {==}

def mute.at(q: Bool, +xs: Xs(), +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +w: U32, +eq: {Nat.is_lt(l, Len(xs)) == q : Bool}, +z: {U32.and(w, 29) == 0 : U32}, +sl: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), +sh: Bt.Shown(xs, 0n, bs, two, b, e)) -> {As.Free(Gr.Nth(l, xs)) == False{} : Bool}:
  match q:
    case True{}:
      +lt = {K.lt.le(l, Len(xs), eq) : Gc.Le(1n+l, Len(xs))}
      %Lb.at.one(bs, two, b, e, l, Bt.Counted(w, e), Gr.Nth(l, xs), (w, (sl, {==})), (%K.add.zero(l) : Lb.At(bs, two, b, e, _, Gr.Nth(l, xs)); Lb.nth(xs, l, 0n, bs, two, b, e, sh, lt))) : {As.Free(_) == False{} : Bool}
      mute.if(U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)), w, e, K.p2.fst({As.Free(w) == False{} : Bool}, {As.Open(w) == 0n : Nat}, Cq.nothing(w, z)), {==})
    case False{}:
      %Equal.sym(U32, Gr.Nth(l, xs), 0, Lb.past(xs, l, eq)) : {As.Free(_) == False{} : Bool}
      {==}

def min.le(n: Nat, a: Nat, b: Nat, h: Gc.Le(n, a), g: Gc.Le(n, b)) -> Gc.Le(n, Nat.min(a, b)):
  match n a b h g:
    case 0n +a +b _ _:
      K.le.of_zero(Nat.min(a, b))
    case 1n+(+n) 0n +b h _:
      K.ff(Gc.Le(1n+n, Nat.min(0n, b)), h)
    case 1n+(+n) 1n+(+a) 0n _ g:
      K.ff(Gc.Le(1n+n, Nat.min(1n+a, 0n)), g)
    case 1n+(+n) 1n+(+a) 1n+(+b) h g:
      min.le(n, a, b, h, g)

# what it read. b: the bank, w and w0: how many lanes there are, and there were
def Heard(+k: Nat, +two: Nat, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Hp.Ex(U32, x => Gc.And({U32.and(x, 29) == 0 : U32}, Bt.Slot.is(bs, two, 1n+k, Bt.Place(b, 0n), x))), Hp.Ex(Xs(), xs => Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), Gc.And({Len(xs) == Nat.min(w, w0) : Nat}, {Ew.Given(1n+k, xs) == False{} : Bool}))))

def heard(+k: Nat, +two: Nat, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +bs: Mm.Buffers, +ys: Xs(), +j: Nat, +h: Nat, +sy: Bt.Shown(ys, 0n, bs, two, b, e), +lw: Gc.Le(Len(ys), w), +l0: Gc.Le(Len(ys), w0), +t: As.Takes(ys, 1n+k, j, h), g: Heard(k, two, b, e, w, w0, bs)) -> Empty:
  match g:
    case Inl{Tuple{+x, Tuple{+z, +sl}}}:
      K.ft(Empty, Equal.trans(Bool, True{}, As.Free(Gr.Nth(1n+k, ys)), False{}, Equal.sym(Bool, As.Free(Gr.Nth(1n+k, ys)), True{}, K.p2.fst(As.Yes(As.Free(Gr.Nth(1n+k, ys))), K.P2({Nat.add(As.Opens(As.First(j, ys)), h) == As.Frees(As.First(1n+k, ys)) : Nat}, As.Yes(Nat.is_lt(h, As.Open(Gr.Nth(j, ys))))), t)), mute.at(Nat.is_lt(1n+k, Len(ys)), ys, 1n+k, bs, two, b, e, x, {==}, z, sl, sy)))
    case Inr{Tuple{+xs, Tuple{+sx, Tuple{+n, +no}}}}:
      +le = {(%Equal.sym(Nat, Len(xs), Nat.min(w, w0), n) : Gc.Le(Len(ys), _); min.le(Len(ys), w, w0, lw, l0)) : Gc.Le(Len(ys), Len(xs))}
      +a = {Eo.takes.up(ys, xs, 1n+k, j, h, Eo.cut(ys, xs, 0n, bs, two, b, e, sy, sx, le), t) : As.Takes(xs, 1n+k, j, h)}
      K.ft(Empty, Equal.trans(Bool, True{}, Ew.Given(1n+k, xs), False{}, Equal.sym(Bool, Ew.Given(1n+k, xs), True{}, given.true(xs, 1n+k, j, h, a)), no))

# the last dispatch was no wider than w0
def Wide(+ds: Mm.Buffers, +two: Nat, +r: U32, +w0: Nat) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Link.is(ds, two, U32.add(G.At.width(), r), x), Gc.Le(U32.to_nat(x), w0)))

def wide(+n: Nat, +ds: Mm.Buffers, +two: Nat, +r: U32, +w0: Nat, a: Wide(ds, two, r, w0), b: Hp.Ex(U32, x => Gc.And(S.Link.is(ds, two, U32.add(G.At.width(), r), x), Gc.Le(n, U32.to_nat(x))))) -> Gc.Le(n, w0):
  match a b:
    case Tuple{+x, Tuple{+p, +lx}} Tuple{+y, Tuple{+q, +ly}}:
      +m = {Me.Read(ds, 0, U32.add(Gr.U(Sl.Slice.links(two)), U32.add(G.At.width(), r))) : Maybe<&2, U32>}
      +e = {K.some.inj(U32, y, x, Equal.trans(Maybe<&2, U32>, Some{y}, m, Some{x}, Equal.sym(Maybe<&2, U32>, m, Some{y}, q), p)) : {y == x : U32}}
      K.le.trans(n, U32.to_nat(x), w0, (%e : Gc.Le(n, U32.to_nat(_)); ly), lx)

def Deaf(+k: Nat, +two: Nat, +r: U32, +e: U32, +w: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Kb.Saves(1n+k, two, Gr.U(1n+k), vs, bs, v, ws, ds), Gc.And(Kb.Fits(two), Gc.And(Gc.Le(2n+k, 64n), Gc.Le(w0, 64n)))), Gc.And(Wide(ds, two, N.Other(r), w0), Heard(k, two, U32.is_eq(N.Other(r), 1), e, w, w0, bs)))

def deaf(+k: Nat, +two: Nat, +r: U32, +e: U32, +w: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +ys: Xs(), +j: Nat, +h: Nat, +sy: N.Shows(ys, ds, two, N.Other(r), e), +t: As.Takes(ys, 1n+k, j, h), rw: N.Read.wide(ys, ds, two, N.Other(r), w), d: Deaf(k, two, r, e, w, w0, vs, bs, v, ws, ds)) -> Empty:
  match rw d:
    case Tuple{+lw, +x} Tuple{Tuple{+sa, Tuple{+f, Tuple{+hl, +h0}}}, Tuple{+wi, +g}}:
      +b = U32.is_eq(N.Other(r), 1)
      +l0 = {wide(Len(ys), ds, two, N.Other(r), w0, wi, x) : Gc.Le(Len(ys), w0)}
      +sz = {Ed.back(k, two, Gr.U(1n+k), vs, bs, v, ws, ds, sa, f, hl, b, e, ys, 0n, (%Equal.sym(Nat, Nat.add(Len(ys), 0n), Len(ys), K.add.zero(Len(ys))) : Gc.Le(_, 64n); K.le.trans(Len(ys), w0, 64n, l0, h0)), sy) : Bt.Shown(ys, 0n, bs, two, b, e)}
      heard(k, two, b, e, w, w0, bs, ys, j, h, sz, lw, l0, t, g)

# The tasks
# ---------

def goes(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +ds: Mm.Buffers, +l: Nat, +sm: Sw.Small(N.Prog.two(g)), +ca: Calm(ds, N.Prog.two(g), l), u: S.Task, he: S.Tasks.help([u]), h: {S.Nats.has(S.Tasks.lanes([u]), l) == True{} : Bool}, a: N.Task.goes.far(i, g, e, said, cs, ds, u)) -> Empty:
  match u he h a:
    case S.Task{Some{_}, S.Hand.runs{+m}, S.Point.call{_}, _} _ +h Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{+d, _}, _}}}}}:
      never(ds, N.Prog.two(g), l, v, 1, sm, (%Equal.sym(Nat, l, m, Lh.own.lane(l, m, h)) : S.View.of(ds, _, N.Prog.two(g), v); vw), d, Inl{{==}}, ca)
    case S.Task{None{}, _, _, _} he _ _:
      he
    case S.Task{Some{_}, S.Hand.runs{_}, S.Point.waits{_, _, _, _}, _} _ _ a:
      a
    case S.Task{Some{_}, S.Hand.parks{}, _, _} _ _ a:
      a
    case S.Task{Some{_}, S.Hand.leaves{_}, _, _} _ _ a:
      a
    case S.Task{Some{_}, S.Hand.left{}, _, _} _ _ a:
      a

def due(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +cs: S.Cells, +k: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +df: Deaf(k, N.Prog.two(g), r, e, w, w0, vs, bs, v, ws, ds), u: S.Task, h: {S.Nats.has(S.Tasks.lanes([u]), 1n+k) == True{} : Bool}, a: N.Task.due(N.Turn{g, q, s, r, e, w}, n, cs, ds, u)) -> Empty:
  match u h a:
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.runs{+m}, _, _} +h Tuple{_, Tuple{_, Tuple{_, Tuple{+ys, Tuple{+j, Tuple{+x, Tuple{_, Tuple{+sy, Tuple{+rw, Tuple{+tk, _}}}}}}}}}}:
      deaf(k, N.Prog.two(g), r, e, w, w0, vs, bs, v, ws, ds, ys, j, x, sy, (%Equal.sym(Nat, 1n+k, m, Lh.own.lane(1n+k, m, h)) : As.Takes(ys, _, j, x); tk), rw, df)
    case S.Task{None{}, _, _, _} _ a:
      a
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} _ a:
      a
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} _ a:
      a
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} _ a:
      a

def four(+g: N.Prog, +b: Bool, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +ds: Mm.Buffers, +own: Maybe<&2, S.Own>, +l: Nat, +id: Nat, +o: S.Offer, +x: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, +sm: Sw.Small(N.Prog.two(g)), +ca: Calm(ds, N.Prog.two(g), l), h: N.Task.leaves(g, Me.Bit(b), e, said, cs, ds, S.Task{own, S.Hand.leaves{l}, S.Point.waits{id, o, x, fs}, es})) -> Empty:
  match h:
    case Tuple{_, Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+a, _}, _}}}}}}}}}}}}}}}}}:
      never(ds, N.Prog.two(g), l, v, 4, sm, vw, a, Inr{{==}}, ca)

# it is about to leave: then its link 17 is 4
def quits(+g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +ds: Mm.Buffers, +l: Nat, +sm: Sw.Small(N.Prog.two(g)), +ca: Calm(ds, N.Prog.two(g), l), +u: S.Task, h: Lh.Leaving(u, g, e, said, cs, ds, l)) -> Empty:
  match h:
    case Tuple{+b, Tuple{+own, Tuple{+id, Tuple{+o, Tuple{+x, Tuple{+fs, Tuple{+es, Tuple{_, +a}}}}}}}}:
      Empty.absurd(Empty, four(g, b, e, said, cs, ds, own, l, id, o, x, fs, es, sm, ca, a))

def task(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +said: List<&2, Nat>, +cs: S.Cells, +k: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +ca: Calm(ds, N.Prog.two(g), 1n+k), +df: Deaf(k, N.Prog.two(g), Me.Bit(c), e, w, w0, vs, bs, v, ws, ds), +u: S.Task, +he: S.Tasks.help([u]), +h: {S.Nats.has(S.Tasks.lanes([u]), 1n+k) == True{} : Bool}, a: N.Task.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, n, said, cs, ds, u)) -> Empty:
  match a:
    case Inl{a}:
      goes(i, g, e, said, cs, ds, 1n+k, sm, ca, u, he, h, a)
    case Inr{Inl{a}}:
      due(g, q, s, Me.Bit(c), e, w, n, cs, k, w0, vs, bs, v, ws, ds, df, u, h, a)
    case Inr{Inr{Inl{a}}}:
      quits(g, e, said, cs, ds, 1n+k, sm, ca, u, Lh.leaving(u, c, g, Me.Bit(c), e, w, said, cs, ds, 1n+k, u, {==}, h, a))
    case Inr{Inr{Inr{Inl{a}}}}:
      quits(g, e, said, cs, ds, 1n+k, sm, ca, u, Lh.leaving(u, Bool.not(c), g, Me.Bit(c), e, w, said, cs, ds, 1n+k, u, {==}, h, (%Equal.sym(U32, Me.Bit(Bool.not(c)), N.Other(Me.Bit(c)), Lh.turn(c)) : N.Task.leaves(g, _, e, said, cs, ds, u); a)))
    case Inr{Inr{Inr{Inr{a}}}}:
      quits(g, e, said, cs, ds, 1n+k, sm, ca, u, Lh.nobody(u, g, Me.Bit(c), e, w, said, cs, ds, 1n+k, u, h, a))

def tasks.if(z: Bool, +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +said: List<&2, Nat>, +cs: S.Cells, +k: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +ca: Calm(ds, N.Prog.two(g), 1n+k), +df: Deaf(k, N.Prog.two(g), Me.Bit(c), e, w, w0, vs, bs, v, ws, ds), +u: S.Task, +rest: Tasks(), +ez: {S.Nats.has(S.Tasks.lanes([u]), 1n+k) == z : Bool}, +he: S.Tasks.help([u]), a: N.Task.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, n, said, cs, ds, u), more: {S.Nats.has(S.Tasks.lanes(rest), 1n+k) == False{} : Bool}) -> {Bool.or(z, S.Nats.has(S.Tasks.lanes(rest), 1n+k)) == False{} : Bool}:
  match z:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, task(i, g, q, s, c, e, w, n, said, cs, k, w0, vs, bs, v, ws, ds, sm, ca, df, u, he, ez, a))
    case False{}:
      more

def help.one(u: S.Task, +rest: Tasks(), h: S.Tasks.help(Con{u, rest})) -> S.Tasks.help([u]):
  match u h:
    case S.Task{Some{_}, S.Hand.runs{_}, _, _} _:
      Unit{}
    case S.Task{Some{_}, S.Hand.leaves{_}, _, _} _:
      Unit{}
    case S.Task{Some{_}, S.Hand.left{}, _, _} _:
      Unit{}
    case S.Task{Some{_}, S.Hand.parks{}, _, _} h:
      h
    case S.Task{None{}, _, _, _} h:
      h

def help.rest(u: S.Task, +rest: Tasks(), h: S.Tasks.help(Con{u, rest})) -> S.Tasks.help(rest):
  match u h:
    case S.Task{Some{_}, S.Hand.runs{_}, _, _} h:
      h
    case S.Task{Some{_}, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{Some{_}, S.Hand.left{}, _, _} h:
      h
    case S.Task{Some{_}, S.Hand.parks{}, _, _} h:
      Empty.absurd(S.Tasks.help(rest), h)
    case S.Task{None{}, _, _, _} h:
      Empty.absurd(S.Tasks.help(rest), h)

def rest.no(ts: Tasks(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +said: List<&2, Nat>, +cs: S.Cells, +k: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +ca: Calm(ds, N.Prog.two(g), 1n+k), +df: Deaf(k, N.Prog.two(g), Me.Bit(c), e, w, w0, vs, bs, v, ws, ds), he: S.Tasks.help(ts), a: N.Tasks.now.far(i, ts, N.Turn{g, q, s, Me.Bit(c), e, w}, n, said, cs, ds)) -> {S.Nats.has(S.Tasks.lanes(ts), 1n+k) == False{} : Bool}:
  match ts he a:
    case Nil{} _ _:
      {==}
    case Con{+u, +rest} +he Tuple{+b, +more}:
      %Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(Con{u, rest}), 1n+k), Bool.or(S.Nats.has(S.Tasks.lanes([u]), 1n+k), S.Nats.has(S.Tasks.lanes(rest), 1n+k)), Lh.one(u, rest, 1n+k)) : {_ == False{} : Bool}
      tasks.if(S.Nats.has(S.Tasks.lanes([u]), 1n+k), i, g, q, s, c, e, w, n, said, cs, k, w0, vs, bs, v, ws, ds, sm, ca, df, u, rest, {==}, help.one(u, rest, he), b, rest.no(rest, i, g, q, s, c, e, w, n, said, cs, k, w0, vs, bs, v, ws, ds, sm, ca, df, help.rest(u, rest, he), more))

# the first task is of the first lane, or of nobody
def lead.no(ts: Tasks(), +k: Nat, l: S.Tasks.lead(ts), +h: {S.Nats.has(S.Tasks.lanes(S.Tasks.rest(ts)), 1n+k) == False{} : Bool}) -> {S.Nats.has(S.Tasks.lanes(ts), 1n+k) == False{} : Bool}:
  match ts l:
    case Con{S.Task{None{}, S.Hand.runs{+m}, _, _}, +more} +e:
      %Equal.sym(Nat, m, 0n, e) : {Bool.or(Nat.is_eq(1n+k, _), S.Nats.has(S.Tasks.lanes(more), 1n+k)) == False{} : Bool}
      h
    case Con{S.Task{None{}, S.Hand.parks{}, _, _}, +more} _:
      h
    case Con{S.Task{None{}, S.Hand.leaves{+x}, +p, +es}, +more} l:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(Con{S.Task{None{}, S.Hand.leaves{x}, p, es}, more}), 1n+k) == False{} : Bool}, l)
    case Con{S.Task{None{}, S.Hand.left{}, +p, +es}, +more} l:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(Con{S.Task{None{}, S.Hand.left{}, p, es}, more}), 1n+k) == False{} : Bool}, l)
    case Con{S.Task{Some{+o}, +x, +p, +es}, +more} l:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(Con{S.Task{Some{o}, x, p, es}, more}), 1n+k) == False{} : Bool}, l)
    case Nil{} l:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(Nil{}), 1n+k) == False{} : Bool}, l)

def tasks.rest(ts: Tasks(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +said: List<&2, Nat>, +cs: S.Cells, +ds: Mm.Buffers, a: N.Tasks.now.far(i, ts, N.Turn{g, q, s, r, e, w}, n, said, cs, ds)) -> N.Tasks.now.far(i, S.Tasks.rest(ts), N.Turn{g, q, s, r, e, w}, n, said, cs, ds):
  match ts a:
    case Nil{} _:
      Unit{}
    case Con{_, _} Tuple{_, +more}:
      more

# all tasks, and all but the first one
def Both(+ts: Tasks(), +k: Nat) -> Data:
  Gc.And({S.Nats.has(S.Tasks.lanes(ts), 1n+k) == False{} : Bool}, {S.Nats.has(S.Tasks.lanes(S.Tasks.rest(ts)), 1n+k) == False{} : Bool})

def both(+us: Tasks(), +ts: Tasks(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +said: List<&2, Nat>, +cs: S.Cells, +ds: Mm.Buffers, p: Gc.Alt({us == ts : Tasks()}, {us == S.Tasks.rest(ts) : Tasks()}), +a: N.Tasks.now.far(i, us, N.Turn{g, q, s, r, e, w}, n, said, cs, ds)) -> N.Tasks.now.far(i, S.Tasks.rest(ts), N.Turn{g, q, s, r, e, w}, n, said, cs, ds):
  match p:
    case Inl{+x}:
      tasks.rest(ts, i, g, q, s, r, e, w, n, said, cs, ds, (%x : N.Tasks.now.far(i, _, N.Turn{g, q, s, r, e, w}, n, said, cs, ds); a))
    case Inr{+x}:
      %x : N.Tasks.now.far(i, _, N.Turn{g, q, s, r, e, w}, n, said, cs, ds)
      a

# LEMMA. us: the tasks of which the state speaks. They are all, or all but the first one
def none(+us: Tasks(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +said: List<&2, Nat>, +cs: S.Cells, +k: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +ca: Calm(ds, N.Prog.two(g), 1n+k), +df: Deaf(k, N.Prog.two(g), Me.Bit(c), e, w, w0, vs, bs, v, ws, ds), a: S.All, p: Gc.Alt({us == N.All.tasks(a) : Tasks()}, {us == S.Tasks.rest(N.All.tasks(a)) : Tasks()}), on: S.All.once(a), t: N.Tasks.now.far(i, us, N.Turn{g, q, s, Me.Bit(c), e, w}, n, said, cs, ds)) -> Both(N.All.tasks(a), k):
  match a p on:
    case S.All{+ts, _, _} p Tuple{+le, Tuple{+he, _}}:
      +z = {rest.no(S.Tasks.rest(ts), i, g, q, s, c, e, w, n, said, cs, k, w0, vs, bs, v, ws, ds, sm, ca, df, he, both(us, ts, i, g, q, s, Me.Bit(c), e, w, n, said, cs, ds, p, t)) : {S.Nats.has(S.Tasks.lanes(S.Tasks.rest(ts)), 1n+k) == False{} : Bool}}
      (lead.no(ts, k, le, z), z)
