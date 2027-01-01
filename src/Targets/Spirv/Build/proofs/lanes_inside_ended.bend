# The turn of a lane behind the turn of the walk
# ==============================================
#
# The walk makes a turn from vs and w to ws and u1, and it touches what is the lane's. Then the lane, whose pass does not fail, makes the same turn on its view v (Comes): a turn of the machine, or, for a helper that reads a word of the arrays, what it does in its place (Turned of ./lanes_inside_ahead.bend). LEMMA real: the turn of the machine.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_law.bend as Tl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_walk_turn.bend as Wt
import ./lanes_behind_sees.bend as Be
import ./lanes_inside_owned.bend as Ow
import ./lanes_inside_touch.bend as To
import ./lanes_inside_part.bend as Pt
import ./lanes_inside_seen.bend as Se
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_quit.bend as Qu
import ./lanes_inside_headed.bend as Hx
import ./lanes_inside_flags.bend as Fl
import ./lanes_inside_ahead.bend as Ah
import ./lanes_holds.bend as H
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/together_marks.bend as Tm

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Flat.get() -> U32:
  Ma.Op.number(Ma.Op.flat_get{})

def Flat.set() -> U32:
  Ma.Op.number(Ma.Op.flat_set{})

# What comes of it
# ----------------

# ts: what the lane touched. Each of them is a touch of the walk
def Done(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +vs: Vs(), +vm: Vs(), +more: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers, +us: Vs(), +v3: Mm.Buffers, +t3: Mm.Buffers, +ts: T.Touches()) -> Data:
  Gc.And(Gc.And(Ah.Turned(vm, more, v, us, v3), Se.Alike(ws, us)), Gc.And(Wt.Sees(l, y, ks, ys, n, s, two, False{}, u1, t3, v3), Gc.And(Wt.Same(t, v, ts, t3, v3), Gc.And(Xt.Subs(ts, Be.Touched(vs, w)), Yes(To.All.calm(Ow.Helps(l), ts))))))

def Comes(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +vs: Vs(), +vm: Vs(), +more: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, v3 => Hp.Ex(Mm.Buffers, t3 => Hp.Ex(T.Touches(), ts => Done(l, y, ks, ys, n, s, two, vs, vm, more, w, t, v, ws, u1, us, v3, t3, ts)))))

# One head, one operation
# -----------------------

def vars.is(+vs: Vs(), +w: Mm.Buffers, +xs: Vs(), +y: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +a: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, y), +b: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, us, u)) -> {Me.St{xs, y} == Me.St{us, u} : Me.St}:
  K.some.inj(Me.St, Me.St{xs, y}, Me.St{us, u}, Equal.trans(R.End(), Some{Me.St{xs, y}}, R.Run(Ks.Turn.head(), 0, 0, vs, w), Some{Me.St{us, u}}, Equal.sym(R.End(), R.Run(Ks.Turn.head(), 0, 0, vs, w), Some{Me.St{xs, y}}, a), b))

def num.is(+xs: Vs(), +w: Mm.Buffers, +k: U32, +j: U32, +a: R.Is(Mu.Num(), xs, w, k), +b: R.Is(Mu.Num(), xs, w, j)) -> {k == j : U32}:
  K.some.inj(U32, k, j, Equal.trans(Mu(), Some{k}, Me.Exp.eval(Mu.Num(), 0, xs, w), Some{j}, Equal.sym(Mu(), Me.Exp.eval(Mu.Num(), 0, xs, w), Some{k}, a), b))

def Nums(s: Me.St) -> Mu():
  match s:
    case Me.St{+vs, +v}:
      Me.Exp.eval(Mu.Num(), 0, vs, v)

def Mem.of(s: Me.St) -> Mm.Buffers:
  match s:
    case Me.St{_, v}:
      v

def looks.num(+us: Vs(), +v: Mm.Buffers, +us2: Vs(), +y2: Mm.Buffers, +k: U32, +k2: U32, +e: {Me.St{us, v} == Me.St{us2, y2} : Me.St}, +a: R.Is(Mu.Num(), us, v, k), +a1: R.Is(Mu.Num(), us2, y2, k2)) -> {k == k2 : U32}:
  K.some.inj(U32, k, k2, Equal.trans(Mu(), Some{k}, Nums(Me.St{us, v}), Some{k2}, Equal.sym(Mu(), Nums(Me.St{us, v}), Some{k}, a), (%Equal.sym(Me.St, Me.St{us, v}, Me.St{us2, y2}, e) : {Nums(_) == Some{k2} : Mu()}; a1)))

# the operation of a turn is that of its head
def one(+hp: Bool, +vs: Vs(), +w: Mm.Buffers, +k: U32, +xs: Vs(), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, w), +a: R.Is(Mu.Num(), xs, w, k), +o: To.On(hp, k), +us: Vs(), +u: Mm.Buffers, +r: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, us, u), +x: U32, +e: R.Is(Mu.Num(), us, u, x)) -> To.On(hp, x):
  %K.some.inj(U32, k, x, Equal.trans(Mu(), Some{k}, Nums(Me.St{xs, w}), Some{x}, Equal.sym(Mu(), Nums(Me.St{xs, w}), Some{k}, a), (%Equal.sym(Me.St, Me.St{xs, w}, Me.St{us, u}, vars.is(vs, w, xs, w, us, u, h, r)) : {Nums(_) == Some{x} : Mu()}; e))) : To.On(hp, _)
  o

def calm(+hp: Bool, +vs: Vs(), +w: Mm.Buffers, +k: U32, +xs: Vs(), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, w), +a: R.Is(Mu.Num(), xs, w, k), +o: To.On(hp, k)) -> Yes(To.All.calm(hp, Be.Touched(vs, w))):
  To.turn(hp, vs, w, +us => +u => +r => +x => +e => one(hp, vs, w, k, xs, h, a, o, us, u, r, x, e))

# The number of the lane
# ----------------------

def Num.of(l: Nat, +me: U32) -> Data:
  match l:
    case 0n:
      {me == 0 : U32}
    case 1n+_:
      Qu.Help.er(me)

def only.in(b: Bool, -D: Data, d: D) -> Gt.Only(b, D):
  match b:
    case True{}:
      d
    case False{}:
      Unit{}

def only.no(b: Bool, -D: Data, e: {b == False{} : Bool}) -> Gt.Only(b, D):
  match b:
    case True{}:
      K.ft(Gt.Only(True{}, D), e)
    case False{}:
      Unit{}

def or.left(a: Bool, +b: Bool, e: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      {==}

# The turn of the machine
# -----------------------

def seen.at(l: Nat, +k: U32, +us: Vs(), +more: Vs(), +y: Mm.Buffers, +me: U32, o: To.On(Ow.Helps(l), k), n: Num.of(l, me), +f: Gt.Full(us), +own: Gt.Own(more, G.Me(), me)) -> Ah.Seen(Gt.Mid{k, us, y, Nil{}, y}, more):
  match l o n:
    case 0n _ n:
      only.in(U32.is_eq(k, Flat.get()), Gc.Alt(Gt.Zero(Gt.Arrays.test(), Gt.Lane.vars(us, more), y), Gt.Zero(Ma.V(G.Me()), Gt.Lane.vars(us, more), y)), Inr{(%n : R.Is(Ma.V(G.Me()), Gt.Lane.vars(us, more), y, _); Gt.own(us, more, G.Me(), me, f, {==}, own))})
    case 1n+_ o _:
      only.no(U32.is_eq(k, Flat.get()), Gc.Alt(Gt.Zero(Gt.Arrays.test(), Gt.Lane.vars(us, more), y), Gt.Zero(Ma.V(G.Me()), Gt.Lane.vars(us, more), y)), or.left(U32.is_eq(k, Flat.get()), U32.is_eq(k, Flat.set()), o))

def looks.at(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +me: U32, +k: U32, +xs: Vs(), +us: Vs(), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +ys1: Vs(), +z: Mm.Buffers, +o: To.On(Ow.Helps(l), k), +nm: Num.of(l, me), +own: Gt.Own(more, G.Me(), me), +fr: Mr.Frames(Kr.Rule(n9, x, p), On.Notes(ys, n, s), Gt.Mid{k, xs, w, ys1, z}, w), +hd: Hx.Head(vs, vm, w, v, k, xs, us),
  +k2: U32, +us2: Vs(), +y2: Mm.Buffers, +ws2: Vs(), +z2: Mm.Buffers, +h1: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us2, y2), +a1: R.Is(Mu.Num(), us2, y2, k2), +c1: Gt.Runs(To.Ops(), k2, 0, us2, y2, ws2, z2), +r: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us, v), +a: R.Is(Mu.Num(), us, v, k), +fu: Gt.Full(us), +e: {Me.St{us, v} == Me.St{us2, y2} : Me.St}) -> Ah.Looks(vm, more, v):
  +eu = {Equal.cong(Me.St, Vs(), s0 => Fl.Vars.of(s0), Me.St{us, v}, Me.St{us2, y2}, e) : {us == us2 : Vs()}}
  +ev = {Equal.cong(Me.St, Mm.Buffers, s0 => Mem.of(s0), Me.St{us, v}, Me.St{us2, y2}, e) : {v == y2 : Mm.Buffers}}
  (Gt.Mid{k, us, v, ws2, z2}, (((r, (a, (%Equal.sym(U32, k, k2, looks.num(us, v, us2, y2, k, k2, e, a, a1)) : Gt.Runs(To.Ops(), _, 0, us, v, ws2, z2); (%Equal.sym(Vs(), us, us2, eu) : Gt.Runs(To.Ops(), k2, 0, _, v, ws2, z2); (%Equal.sym(Mm.Buffers, v, y2, ev) : Gt.Runs(To.Ops(), k2, 0, us2, _, ws2, z2); c1)))))), (Fl.frames(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, k, xs, us, ys1, z, hd, f, fr), seen.at(l, k, us, more, v, me, o, nm, fu, own))))

def looks.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +me: U32, +k: U32, +xs: Vs(), +us: Vs(), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +ys1: Vs(), +z: Mm.Buffers, +o: To.On(Ow.Helps(l), k), +nm: Num.of(l, me), +own: Gt.Own(more, G.Me(), me), +fr: Mr.Frames(Kr.Rule(n9, x, p), On.Notes(ys, n, s), Gt.Mid{k, xs, w, ys1, z}, w), +hd: Hx.Head(vs, vm, w, v, k, xs, us), h: Hp.Ex(Gt.Mid, m => Gt.Mid.is(vm, v, m)), g1: Hx.Head(vs, vm, w, v, k, xs, us)) -> Ah.Looks(vm, more, v):
  match h g1:
    case Tuple{Gt.Mid{+k2, +us2, +y2, +ws2, +z2}, Tuple{+h1, Tuple{+a1, +c1}}} Tuple{Tuple{_, +r}, Tuple{Tuple{_, +a}, Tuple{_, Tuple{_, +fu}}}}:
      looks.at(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, more, me, k, xs, us, f, ys1, z, o, nm, own, fr, hd, k2, us2, y2, ws2, z2, h1, a1, c1, r, a, fu, vars.is(vm, v, us, v, us2, y2, r, h1))

def turned.at(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +vs: Vs(), +vm: Vs(), +more: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +u1: Mm.Buffers, +ca: Yes(To.All.calm(Ow.Helps(l), Be.Touched(vs, w))), lo: @+v3: Mm.Buffers -> @+us: Vs() -> @+r: Gt.Runs(Ma.Turn(), 0, 0, vm, v, us, v3) -> Ah.Looks(vm, more, v),
  h: Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, v3 => Hp.Ex(Mm.Buffers, t3 => Se.Seen(l, y, ks, ys, n, s, two, w, t, vm, v, u1, vs, ws, us, v3, t3))))) -> Comes(l, y, ks, ys, n, s, two, vs, vm, more, w, t, v, ws, u1):
  (+us, h1) = h
  (+v3, h2) = h1
  (+t3, h3) = h2
  (+r, h4) = h3
  (+al, h5) = h4
  (+se, +sa) = h5
  (us, (v3, (t3, (Be.Touched(vs, w), ((Inl{(r, lo(v3)(us)(r))}, al), (se, (sa, (Tl.subs.all(Be.Touched(vs, w)), ca))))))))

def real.of(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +me: U32, +k: U32, +xs: Vs(), +us: Vs(), +ws: Vs(), +u1: Mm.Buffers, +ys1: Vs(), +z: Mm.Buffers, +o: To.On(Ow.Helps(l), k), +nm: Num.of(l, me), +own: Gt.Own(more, G.Me(), me), +fr: Mr.Frames(Kr.Rule(n9, x, p), On.Notes(ys, n, s), Gt.Mid{k, xs, w, ys1, z}, w), +hd: Hx.Head(vs, vm, w, v, k, xs, us), +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +ca: Yes(To.All.calm(Ow.Helps(l), Be.Touched(vs, w))), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), f2: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v)) -> Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1):
  match f2:
    case Tuple{Tuple{+z0, +st}, Tuple{Tuple{+go, +se}, Tuple{+f1, +fm}}}:
      turned.at(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1, ca, +v3 => +us3 => +r => looks.of(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, more, me, k, xs, us, f, ys1, z, o, nm, own, fr, hd, Gt.mid(vm, v, Me.St{us3, v3}, r), hd),
        Se.seen(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, zh, w, t, vm, v, u1, vs, ws, z0, f1, fm, run, se, Pt.owns(n9, g, x, l, cs, m, ks, s, p, ys, n, last, w, Be.Touched(vs, w), st, go, ca, Th.code(Ma.Turn(), 0, 0, 0, vs, w, Tm.Sizes(w), Me.St{ws, u1}, run, {==}))))

def real(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +more: Vs(), +me: U32, +k: U32, +xs: Vs(), +us: Vs(), +ws: Vs(), +u1: Mm.Buffers, +ys1: Vs(), +z: Mm.Buffers, +o: To.On(Ow.Helps(l), k), +nm: Num.of(l, me), +own: Gt.Own(more, G.Me(), me), +fr: Mr.Frames(Kr.Rule(n9, x, p), On.Notes(ys, n, s), Gt.Mid{k, xs, w, ys1, z}, w), +hd: Hx.Head(vs, vm, w, v, k, xs, us), +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), h: Hx.Head(vs, vm, w, v, k, xs, us)) -> Comes(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, vm, more, w, t, v, ws, u1):
  ((+r, _), ((+a, _), _)) = h
  real.of(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, more, me, k, xs, us, ws, u1, ys1, z, o, nm, own, fr, hd, run, calm(Ow.Helps(l), vs, w, k, xs, r, a, o), f, f)
