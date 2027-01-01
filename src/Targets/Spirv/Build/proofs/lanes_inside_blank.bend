# The turn of a helper at the arrays, and all turns together
# ===========================================================
#
# A helper reads 0 in place of a word of the arrays. So do the walk and the lane: LEMMA blank. With LEMMA real of ./lanes_inside_ended.bend: LEMMA ended, each turn of the walk that touches only what is the lane's is a turn of the lane (Turned of ./lanes_inside_ahead.bend).

import Base
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_exp.bend as Xt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_track.bend as Tr
import ./lanes_walk_turn.bend as Wt
import ./lanes_behind_sees.bend as Be
import ./lanes_inside_owned.bend as Ow
import ./lanes_inside_touch.bend as To
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_head.bend as Hd
import ./lanes_inside_zeros.bend as Ze
import ./lanes_inside_quit.bend as Qu
import ./lanes_inside_turned.bend as Td
import ./lanes_inside_headed.bend as Hx
import ./lanes_inside_ended.bend as En
import ./lanes_lane.bend as L
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_holds.bend as H

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The end of a turn, from its operation
# -------------------------------------

def tail.two(+k: U32, +xs: Vs(), +w: Mm.Buffers, +ys1: Vs(), +z: Mm.Buffers, +s0: Me.St, +a: R.Is(Mu.Num(), xs, w, k), +ca: Gt.Runs(To.Ops(), k, 0, xs, w, ys1, z), +h: {R.Run(Ks.Turn.sw(), 0, 0, xs, w) == Some{s0} : Mst()}) -> {R.Run(Hd.Tail(), 0, 0, ys1, z) == Some{s0} : Mst()}:
  %ca : {R.Then(_, Hd.Tail(), 0, 0) == Some{s0} : Mst()}
  (%a : {Maybe.bind(&2, U32, Me.St, _, x0 => R.Then(R.Run(To.Ops(), x0, 0, xs, w), Hd.Tail(), 0, 0)) == Some{s0} : Mst()}; h)

def tail.one(+vs: Vs(), +w: Mm.Buffers, +xs: Vs(), +s0: Me.St, +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, w), +run: {R.Run(Ma.Turn(), 0, 0, vs, w) == Some{s0} : Mst()}) -> {R.Run(Ks.Turn.sw(), 0, 0, xs, w) == Some{s0} : Mst()}:
  %h : {R.Then(_, Ks.Turn.sw(), 0, 0) == Some{s0} : Mst()}
  Equal.trans(Mst(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, w), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, w), Some{s0},
    Equal.sym(Mst(), R.Run(Ma.Turn(), 0, 0, vs, w), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, w), Ks.Turn.sw(), 0, 0),
      (%Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {R.Run(_, 0, 0, vs, w) == R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, w), Ks.Turn.sw(), 0, 0) : Mst()}; Gt.seq(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, vs, w, {==}))), run)

# LEMMA
def tail(+vs: Vs(), +w: Mm.Buffers, +k: U32, +xs: Vs(), +ys1: Vs(), +z: Mm.Buffers, +s0: Me.St, +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, w), +a: R.Is(Mu.Num(), xs, w, k), +ca: Gt.Runs(To.Ops(), k, 0, xs, w, ys1, z), +run: {R.Run(Ma.Turn(), 0, 0, vs, w) == Some{s0} : Mst()}) -> {R.Run(Hd.Tail(), 0, 0, ys1, z) == Some{s0} : Mst()}:
  tail.two(k, xs, w, ys1, z, s0, a, ca, tail.one(vs, w, xs, s0, h, run))

# The variables behind the made-up words
# --------------------------------------

def With.at(+xs: Vs(), +at: U32) -> Vs():
  Me.With(U32, xs, Ma.U(), 0, at)

def code.at(+xs: Vs(), +i: U32, +x1: U32, +e: {U32.is_eq(i, Ma.Code()) == False{} : Bool}, +A: Mu(), +h: {Me.At(U32, xs, Ma.Code(), 0) == A : Mu()}) -> {Me.At(U32, Me.With(U32, xs, i, 0, x1), Ma.Code(), 0) == A : Mu()}:
  Equal.trans(Mu(), Me.At(U32, Me.With(U32, xs, i, 0, x1), Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), A, Sc.with.other(xs, i, 0, x1, Ma.Code(), e), h)

def num(+xs: Vs(), +at: U32, +w: Mm.Buffers, +v: Mm.Buffers, +k: U32, +a: R.Is(Mu.Num(), xs, w, k)) -> R.Is(Mu.Num(), Gt.Heads.none(With.at(xs, at)), v, k):
  +A = Me.At(U32, xs, Ma.Code(), 0)
  +x1 = With.at(xs, at)
  +x2 = Me.With(U32, x1, Ma.RL(), 0, 0)
  +x3 = Me.With(U32, x2, Ma.RH(), 0, 0)
  %Equal.sym(Mu(), Me.At(U32, Gt.Heads.none(With.at(xs, at)), Ma.Code(), 0), A, code.at(x3, Ma.Many.var(), 1, {==}, A, code.at(x2, Ma.RH(), 0, {==}, A, code.at(x1, Ma.RL(), 0, {==}, A, code.at(xs, Ma.U(), at, {==}, A, {==}))))) :
    {Maybe.bind(&2, U32, U32, _, +i => Maybe.bind(&2, U32, U32, Some{127}, b => Me.Bin.eval(Sh.Bin.and{}, i, b))) == Some{k} : Mu()}
  a

# A helper reads a word of the arrays
# -----------------------------------

def out.of(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +vs: Vs(), +vm: Vs(), +more: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers, +us: Vs(), +zs: Vs(), +v2: Mm.Buffers, +t2: Mm.Buffers,
  +r: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us, v), +a: R.Is(Mu.Num(), us, v, En.Flat.get()), +hh: Mu.Header(Gt.Lane.vars(us, more), v), +hp: Mu.Helper(Gt.Lane.vars(us, more), v), +se: Wt.Sees(l, y, ks, ys, n, s, two, False{}, u1, t2, v2), +sa: Wt.Same(t, v, T.Code.touches(Hd.Tail(), 0, 0, 0, zs, w), t2, v2),
  +su: Xt.Subs(T.Code.touches(Hd.Tail(), 0, 0, 0, zs, w), Be.Touched(vs, w)), +ca: Yes(To.All.calm(Ow.Helps(l), T.Code.touches(Hd.Tail(), 0, 0, 0, zs, w))), h: Ts.Same(Tr.More(), R.Run(Hd.Tail(), 0, 0, Gt.Heads.none(us), v), Me.St{ws, v2})) -> En.Comes(l, y, ks, ys, n, s, two, vs, vm, more, w, t, v, ws, u1):
  (+us3, h1) = h
  (+r3, h2) = h1
  (+al, _) = h2
  (us3, (v2, (t2, (T.Code.touches(Hd.Tail(), 0, 0, 0, zs, w), ((Inr{(us, (v, ((r, a), ((hh, hp), r3))))}, al), (se, (sa, (su, ca))))))))

def out(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +ws: Vs(), +u1: Mm.Buffers, +xs: Vs(), +us: Vs(), +at: U32, +r: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us, v), +a0: R.Is(Mu.Num(), xs, w, En.Flat.get()), +a: R.Is(Mu.Num(), us, v, En.Flat.get()), +q: {Ts.Only(xs, Ts.Seen()) == Ts.Only(us, Ts.Seen()) : Vs()}, +fx: Gt.Full(xs), +fu: Gt.Full(us),
  +hh: Mu.Header(Gt.Lane.vars(us, more), v), +hp: Mu.Helper(Gt.Lane.vars(us, more), v), +su: Xt.Subs(T.Code.touches(Hd.Tail(), 0, 0, 0, Gt.Heads.none(With.at(xs, at)), w), Be.Touched(vs, w)), +ca: Yes(To.All.calm(Ow.Helps(l), T.Code.touches(Hd.Tail(), 0, 0, 0, Gt.Heads.none(With.at(xs, at)), w))),
  h: Wt.After(Hd.Tail(), l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), Gt.Heads.none(With.at(xs, at)), t, v, ws, w, u1)) -> En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1):
  (+v2, h1) = h
  (+t2, h2) = h1
  (+r2, h3) = h2
  (+se, +sa) = h3
  +x1 = With.at(xs, at)
  +f1 = Ts.full.with(xs, Ma.U(), at, fx)
  +zs = Gt.Heads.none(x1)
  out.of(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1, us, zs, v2, t2, r, a, hh, hp, se, sa, su, ca,
    Hd.ends(En.Flat.get(), zs, Gt.Heads.none(us), v, Me.St{ws, v2}, {==}, num(xs, at, w, v, En.Flat.get(), a0), Hd.zeros(x1, us, v, Hd.rest(xs, us, at, q), f1, fu), Td.none.full(x1, f1), Td.none.full(us, fu), r2))

def blank.at(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +ws: Vs(), +u1: Mm.Buffers, +xs: Vs(), +us: Vs(), +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +hh: Mu.Header(Gt.Lane.vars(us, more), v), +hp: Mu.Helper(Gt.Lane.vars(us, more), v), hd: Hx.Head(vs, vm, w, v, En.Flat.get(), xs, us), fo: Ze.Found(xs, w)) -> En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1):
  match hd fo:
    case Tuple{Tuple{+h, +r}, Tuple{Tuple{+a0, +a}, Tuple{+q, Tuple{+fx, +fu}}}} Tuple{+at, Tuple{_, +fr}}:
      +zs = Gt.Heads.none(With.at(xs, at))
      +su = Hd.tails(vs, w, En.Flat.get(), xs, w, zs, w, h, a0, fr)
      +ca = To.code(Ow.Helps(l), Hd.Tail(), 0, 0, 0, zs, w, To.tail.ok(Ow.Helps(l)))
      out(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, more, ws, u1, xs, us, at, r, a0, a, q, fx, fu, hh, hp, su, ca, Hx.part(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, Hd.Tail(), zs, ws, u1, f, su, ca, tail(vs, w, En.Flat.get(), xs, zs, w, Me.St{ws, u1}, h, a0, fr, run)))

def blank(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +xs: Vs(), +us: Vs(), +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +go: Qu.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +ne: Qu.Help.er(me), +z: S.Words.zero(17n, w, 2), +hd: Hx.Head(vs, vm, w, v, En.Flat.get(), xs, us), l1: Qu.Lane(vm, more, v, bs, start, size, wd, me), h: Hx.Head(vs, vm, w, v, En.Flat.get(), xs, us)) -> En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1):
  match l1 h:
    case Tuple{_, Tuple{+fm, Tuple{_, +own}}} Tuple{Tuple{_, +r}, Tuple{Tuple{_, +a}, Tuple{+q, Tuple{+fx, _}}}}:
      +hh = Qu.get(n1, vm, more, v, bs, start, size, wd, me, us, v, la, ne, go, r, a)
      blank.at(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, more, ws, u1, xs, us, run, f, hh, Qu.helper(vm, more, v, me, us, v, fm, own, ne, r), hd, Ze.zeros(xs, us, more, v, w, fx, q, z, hh))

# LEMMA. A helper that does not fail comes to no store in the arrays
def no.set(+vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +xs: Vs(), +us: Vs(), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +go: Qu.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +ne: Qu.Help.er(me), h: Hx.Head(vs, vm, w, v, En.Flat.set(), xs, us)) -> Empty:
  ((_, +r), ((_, +a), _)) = h
  Qu.set(n1, vm, more, v, bs, start, size, wd, me, us, v, la, ne, go, r, a)

# Which one it is
# ---------------

def off.if(b: Bool, +n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +k: U32, +xs: Vs(), +us: Vs(), +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +go: Qu.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +ne: Qu.Help.er(me), +z: S.Words.zero(17n, w, 2), +hd: Hx.Head(vs, vm, w, v, k, xs, us), +e: {U32.is_eq(k, En.Flat.get()) == b : Bool}, o: {Bool.or(b, U32.is_eq(k, En.Flat.set())) == True{} : Bool}) -> En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1):
  match b:
    case True{}:
      +h = {(%U32p.u32.eq(k, En.Flat.get(), e) : Hx.Head(vs, vm, w, v, _, xs, us); hd) : Hx.Head(vs, vm, w, v, En.Flat.get(), xs, us)}
      blank(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, n1, more, bs, start, size, wd, me, ws, u1, xs, us, run, f, la, go, ne, z, h, la, h)
    case False{}:
      Empty.absurd(En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1), no.set(vs, vm, w, v, n1, more, bs, start, size, wd, me, xs, us, la, go, ne, (%U32p.u32.eq(k, En.Flat.set(), o) : Hx.Head(vs, vm, w, v, _, xs, us); hd)))

def off(j: Nat, +n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +k: U32, +xs: Vs(), +us: Vs(), +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +go: Qu.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +ne: En.Num.of(j, me), +z: N.Arrays.none(j, w), +hd: Hx.Head(vs, vm, w, v, k, xs, us), e: {(Ow.Helps(j) && To.Off(k)) == True{} : Bool}) -> En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1):
  match j ne z e:
    case 0n _ _ e:
      K.ff(En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1), e)
    case 1n+_ +ne +z e:
      off.if(U32.is_eq(k, En.Flat.get()), n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, n1, more, bs, start, size, wd, me, ws, u1, k, xs, us, run, f, la, go, ne, z, hd, {==}, e)

def case.of(b: Bool, +n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +k: U32, +xs: Vs(), +us: Vs(), +ys1: Vs(), +z: Mm.Buffers, +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +go: Qu.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +ne: En.Num.of(l, me), +zs: N.Arrays.none(l, w), +fr: Mr.Frames(Kr.Rule(n9, x, p), On.Notes(ys, n, s), Gt.Mid{k, xs, w, ys1, z}, w), +hd: Hx.Head(vs, vm, w, v, k, xs, us), l1: Qu.Lane(vm, more, v, bs, start, size, wd, me), +e: {(Ow.Helps(l) && To.Off(k)) == b : Bool}) -> En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1):
  match b l1:
    case True{} _:
      off(l, n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, n1, more, bs, start, size, wd, me, ws, u1, k, xs, us, run, f, la, go, ne, zs, hd, e)
    case False{} Tuple{_, Tuple{_, Tuple{_, +own}}}:
      En.real(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, more, me, k, xs, us, ws, u1, ys1, z, e, ne, own, fr, hd, run, f, hd)

def with.head(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +k: U32, +xs: Vs(), +ys1: Vs(), +z: Mm.Buffers, +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +go: Qu.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +ne: En.Num.of(l, me), +zs: N.Arrays.none(l, w), +fr: Mr.Frames(Kr.Rule(n9, x, p), On.Notes(ys, n, s), Gt.Mid{k, xs, w, ys1, z}, w), h: Hp.Ex(Vs(), us => Hx.Head(vs, vm, w, v, k, xs, us))) -> En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1):
  (+us, +hd) = h
  case.of(Ow.Helps(l) && To.Off(k), n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, n1, more, bs, start, size, wd, me, ws, u1, k, xs, us, ys1, z, run, f, la, go, ne, zs, fr, hd, la, {==})

def at.mid(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +k: U32, +xs: Vs(), +y: Mm.Buffers, +ys1: Vs(), +z: Mm.Buffers, +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +go: Qu.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +ne: En.Num.of(l, me), +zs: N.Arrays.none(l, w), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, y), +a: R.Is(Mu.Num(), xs, y, k), +fr: Mr.Frames(Kr.Rule(n9, x, p), On.Notes(ys, n, s), Gt.Mid{k, xs, y, ys1, z}, w)) -> En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1):
  +e = Hd.still(vs, w, xs, y, h)
  with.head(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, n1, more, bs, start, size, wd, me, ws, u1, k, xs, ys1, z, run, f, la, go, ne, zs, fr, Hx.head(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, k, xs, (%e : Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, _); h), a, f))

def none.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v)) -> N.Arrays.none(l, w):
  match f:
    case Tuple{_, Tuple{Tuple{_, Tuple{Tuple{_, +z}, _}}, _}}:
      z

def by.mid(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +go: Qu.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +ne: En.Num.of(l, me), h: Hp.Ex(Gt.Mid, m0 => Gc.And(Gt.Mid.is(vs, w, m0), Mr.Frames(Kr.Rule(n9, x, p), On.Notes(ys, n, s), m0, w)))) -> En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1):
  match h:
    case Tuple{Gt.Mid{+k, +xs, +y, +ys1, +z}, Tuple{Tuple{+h, Tuple{+a, _}}, +fr}}:
      at.mid(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, n1, more, bs, start, size, wd, me, ws, u1, k, xs, y, ys1, z, run, f, la, go, ne, none.of(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, f), h, a, fr)

# LEMMA. One turn of the lane behind one turn of the walk
def ended(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +go: Qu.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +ne: En.Num.of(l, me), h: Mr.More(l, N.Prog.two(g), Kr.Rule(n9, x, p), On.Notes(ys, n, s), vs, w, ws, u1)) -> En.Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1):
  (_, h1) = h
  (h2, _) = h1
  (h3, _) = h2
  by.mid(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, n1, more, bs, start, size, wd, me, ws, u1, run, f, la, go, ne, h3)
