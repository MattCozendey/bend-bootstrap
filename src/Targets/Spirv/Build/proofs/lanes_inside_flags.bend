# The flags that a turn looks at
# ==============================
#
# A jump with a frame, and a push of a task, look at the flags of a frame: one word of the buffer 1. When the rule of the walk lets it read this word (Reaches of ./lanes_inside_more.bend), it is the lane's own, and the lane finds the same. LEMMA look: one such word. LEMMA frames: Frames of ./lanes_inside_mute.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_memory.bend as Mo
import ./lanes_jumps.bend as J
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_walk_reads.bend as Wr
import ./lanes_walk_turn.bend as Wt
import ./lanes_inside_owned.bend as Ow
import ./lanes_inside_touch.bend as To
import ./lanes_inside_part.bend as Pt
import ./lanes_inside_store.bend as Sr
import ./lanes_inside_more.bend as Mr
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_headed.bend as Hx
import ../../Shader/proofs/exp.bend as X
import ../../Machine/proofs/bulk_slide.bend as Bs

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What the look at the flags touches
# ----------------------------------

def One(il: U32) -> Sh.Exp:
  G.Flags(Ma.V(il))

# one word of the buffer 1, which it reads
def only(x: Mu(), +y: Mu(), +hp: Bool, +l: Nat, +two: Nat, +last: Bool) -> Gc.And(Yes(Wr.Reads.own(T.Both(T.Next(x, j => [T.Touch{False{}, 1, j}]), T.Next(y, _ => Nil{})), two, last)), Gc.And(Ow.First.all(T.Both(T.Next(x, j => [T.Touch{False{}, 1, j}]), T.Next(y, _ => Nil{}))), Yes(To.All.calm(hp, T.Both(T.Next(x, j => [T.Touch{False{}, 1, j}]), T.Next(y, _ => Nil{})))))):
  match x y hp:
    case None{} None{} _:
      ({==}, (Unit{}, {==}))
    case None{} Some{_} _:
      ({==}, (Unit{}, {==}))
    case Some{_} None{} True{}:
      ({==}, ((Unit{}, Unit{}), {==}))
    case Some{_} Some{_} True{}:
      ({==}, ((Unit{}, Unit{}), {==}))
    case Some{_} None{} False{}:
      ({==}, ((Unit{}, Unit{}), {==}))
    case Some{_} Some{_} False{}:
      ({==}, ((Unit{}, Unit{}), {==}))

def only.at(+il: U32, +vs: Vs(), +w: Mm.Buffers, +hp: Bool, +l: Nat, +two: Nat, +last: Bool) -> Gc.And(Yes(Wr.Reads.own(Mr.Looked(One(il), vs, w), two, last)), Gc.And(Ow.First.all(Mr.Looked(One(il), vs, w)), Yes(To.All.calm(hp, Mr.Looked(One(il), vs, w))))):
  only(Me.Exp.eval(Ma.Add(Ma.Shr(Ma.V(il), 2), Ma.K(1)), 0, vs, w), Me.Exp.eval(One(il), 0, vs, w), hp, l, two, last)

def firsts(l: Nat, +ts: T.Touches(), h: Ow.First.all(ts)) -> Ow.Firsts(l, ts):
  match l:
    case 0n:
      Unit{}
    case 1n+_:
      h

# The same word on the view
# -------------------------

def Vars.of(s: Me.St) -> Vs():
  match s:
    case Me.St{vs, _}:
      vs

def same.word(+vs: Vs(), +a: U32, +x: U32, +y: U32, +ha: {Me.At(U32, vs, Ma.W(), 0) == Some{a} : Mu()}, +h: {Me.With(U32, vs, Ma.W(), 0, y) == Me.With(U32, vs, Ma.W(), 0, x) : Vs()}) -> {y == x : U32}:
  K.some.inj(U32, y, x, Equal.trans(Mu(), Some{y}, Me.At(U32, Me.With(U32, vs, Ma.W(), 0, y), Ma.W(), 0), Some{x}, Equal.sym(Mu(), Me.At(U32, Me.With(U32, vs, Ma.W(), 0, y), Ma.W(), 0), Some{y}, Bs.with.same(vs, Ma.W(), 0, y, a, ha)),
    Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, Ma.W(), 0, y), Ma.W(), 0), Me.At(U32, Me.With(U32, vs, Ma.W(), 0, x), Ma.W(), 0), Some{x}, Equal.cong(Vs(), Mu(), q => Me.At(U32, q, Ma.W(), 0), Me.With(U32, vs, Ma.W(), 0, y), Me.With(U32, vs, Ma.W(), 0, x), h), Bs.with.same(vs, Ma.W(), 0, x, a, ha))))

def back.of(+e: Sh.Exp, +vs: Vs(), +v: Mm.Buffers, +v2: Mm.Buffers, +x: U32, +r: Gt.Runs(Mr.Look(e), 0, 0, vs, v, Me.With(U32, vs, Ma.W(), 0, x), v2), h: Hp.Ex(U32, a => {Me.At(U32, vs, Ma.W(), 0) == Some{a} : Mu()})) -> R.Is(e, vs, v, x):
  (+a, +ha) = h
  X.given(U32, Me.St, R.Is(e, vs, v, x), Me.Exp.eval(e, 0, vs, v), y => Me.Code.run(Ma.End(), 0, 0, 0, Me.With(U32, vs, Ma.W(), 0, y), v), Me.St{Me.With(U32, vs, Ma.W(), 0, x), v2}, r,
    +y => +p => +q => (%same.word(vs, a, x, y, ha, Equal.cong(Me.St, Vs(), s => Vars.of(s), Me.St{Me.With(U32, vs, Ma.W(), 0, y), v}, Me.St{Me.With(U32, vs, Ma.W(), 0, x), v2}, K.some.inj(Me.St, Me.St{Me.With(U32, vs, Ma.W(), 0, y), v}, Me.St{Me.With(U32, vs, Ma.W(), 0, x), v2}, q))) : R.Is(e, vs, v, _); p))

def back(+n9: Nat, +g: N.Prog, +x0: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +il: U32, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +x: U32, +full: Gt.Full(vs), h: Wt.After(Mr.Look(One(il)), l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), vs, t, v, Me.With(U32, vs, Ma.W(), 0, x), w, w)) -> R.Is(One(il), vs, v, x):
  (+v2, h1) = h
  (_, h2) = h1
  (+r, _) = h2
  back.of(One(il), vs, v, v2, x, r, Ts.total(Ma.V(Ma.W()), vs, v, {==}, full))

def goods(+il: U32, +q: Ck.Rule, +ns: O.Ps(), +l: Nat, +two: Nat, +last: Bool, +vs: Vs(), +w: Mm.Buffers, +my: Mo.Yes(Mo.Touches.may(q, Mr.Looked(One(il), vs, w))), +fr: O.Frees(ns, Mr.Looked(One(il), vs, w)), h: Gc.And(Yes(Wr.Reads.own(Mr.Looked(One(il), vs, w), two, last)), Gc.And(Ow.First.all(Mr.Looked(One(il), vs, w)), Yes(To.All.calm(Ow.Helps(l), Mr.Looked(One(il), vs, w)))))) ->
  Gc.And(Pt.Good(q, ns, l, two, last, Mr.Looked(One(il), vs, w)), Yes(To.All.calm(Ow.Helps(l), Mr.Looked(One(il), vs, w)))):
  (+a, h1) = h
  (+b, +c) = h1
  (((my, a), (fr, firsts(l, Mr.Looked(One(il), vs, w), b))), c)

def look.of(+n9: Nat, +g: N.Prog, +x0: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +il: U32, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +x: U32, +full: Gt.Full(vs), +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +st: Sr.Stand(n9, g, x0, l, cs, m, ks, s, p), +se: Wt.Sees(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v), +hx: R.Is(One(il), vs, w, x),
  h: Gc.And(Pt.Good(Kr.Rule(n9, x0, p), On.Notes(ys, n, s), l, N.Prog.two(g), last, Mr.Looked(One(il), vs, w)), Yes(To.All.calm(Ow.Helps(l), Mr.Looked(One(il), vs, w))))) -> R.Is(One(il), vs, v, x):
  (+go, +ca) = h
  back(n9, g, x0, l, cs, m, ks, s, p, ys, n, last, il, vs, t, v, w, x, full, Pt.code(Mr.Look(One(il)), n9, g, x0, l, cs, m, ks, s, p, ys, n, last, vs, t, v, Me.With(U32, vs, Ma.W(), 0, x), w, w,
    R.set(q => {q == Some{Me.St{Me.With(U32, vs, Ma.W(), 0, x), w}} : R.End()}, Ma.W(), One(il), Ma.End(), 0, 0, vs, w, x, hx, {==}), z0, st, go, ca, se))

# LEMMA. The flags that the walk reads are those that the lane reads
def look(+n9: Nat, +g: N.Prog, +x0: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +il: U32, +vs: Vs(), +t: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +full: Gt.Full(vs), +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +st: Sr.Stand(n9, g, x0, l, cs, m, ks, s, p), +se: Wt.Sees(l, N.Prog.layout(g), ks, ys, n, s, N.Prog.two(g), last, w, t, v), h: Mr.Reaches(Kr.Rule(n9, x0, p), On.Notes(ys, n, s), One(il), vs, w)) ->
  Hp.Ex(U32, x => Gc.And(R.Is(One(il), vs, w, x), R.Is(One(il), vs, v, x))):
  ((+x, +hx), (+my, +fr)) = h
  (x, (hx, look.of(n9, g, x0, l, cs, m, ks, s, p, ys, n, last, il, vs, t, v, w, x, full, z0, st, se, hx, goods(il, Kr.Rule(n9, x0, p), On.Notes(ys, n, s), l, N.Prog.two(g), last, vs, w, my, fr, only.at(il, vs, w, Ow.Helps(l), l, N.Prog.two(g), last)))))

# The jumps with a frame
# ----------------------

def high(+ih: U32, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +us: Vs(), +y: U32, +ri: Yes(Ts.Exp.reads(Ma.V(ih), Ts.Seen())), hd: Hx.Head(vs, vm, w, v, k, xs, us), +h: S.Vars.has(xs, ih, y)) -> S.Vars.has(us, ih, y):
  (_, (_, (+q, _))) = hd
  Ts.value(Ma.V(ih), Ts.Seen(), xs, us, v, y, ri, q, h)

def framed.by(+il: U32, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +us: Vs(), +rd: Yes(Ts.Exp.reads(One(il), Ts.Seen())), hd: Hx.Head(vs, vm, w, v, k, xs, us), h: Hp.Ex(U32, x => Gc.And(R.Is(One(il), xs, w, x), R.Is(One(il), xs, v, x)))) -> Mu.Worth(One(il), us, v):
  match hd h:
    case Tuple{_, Tuple{_, Tuple{+q, _}}} Tuple{+x, Tuple{_, +e}}:
      (x, Ts.value(One(il), Ts.Seen(), xs, us, v, x, rd, q, e))

def framed.at(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +il: U32, +k: U32, +xs: Vs(), +us: Vs(), +rd: Yes(Ts.Exp.reads(One(il), Ts.Seen())), hd: Hx.Head(vs, vm, w, v, k, xs, us), f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), h: Mr.Reaches(Kr.Rule(n9, x, p), On.Notes(ys, n, s), One(il), xs, w)) -> Mu.Worth(One(il), us, v):
  match hd f:
    case Tuple{+h1, Tuple{+h2, Tuple{+q, Tuple{+fx, +fu}}}} Tuple{Tuple{+z0, +st}, Tuple{Tuple{_, +se}, _}}:
      framed.by(il, vs, vm, w, v, k, xs, us, rd, (h1, (h2, (q, (fx, fu)))), look(n9, g, x, l, cs, m, ks, s, p, ys, n, last, il, xs, t, v, w, fx, z0, st, se, h))

def framed.if(b: Bool, +n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +il: U32, +k: U32, +xs: Vs(), +us: Vs(), +rd: Yes(Ts.Exp.reads(One(il), Ts.Seen())), +hd: Hx.Head(vs, vm, w, v, k, xs, us), f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), h: Gt.Only(b, Mr.Reaches(Kr.Rule(n9, x, p), On.Notes(ys, n, s), One(il), xs, w))) -> Gt.Only(b, Mu.Worth(One(il), us, v)):
  match b f h:
    case True{} f h:
      framed.at(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, il, k, xs, us, rd, hd, f, h)
    case False{} _ _:
      Unit{}

def framed(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +il: U32, +ih: U32, +k: U32, +xs: Vs(), +us: Vs(), +rd: Yes(Ts.Exp.reads(One(il), Ts.Seen())), +ri: Yes(Ts.Exp.reads(Ma.V(ih), Ts.Seen())), +hd: Hx.Head(vs, vm, w, v, k, xs, us), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), h: Mr.Framed(Kr.Rule(n9, x, p), On.Notes(ys, n, s), il, ih, xs, w)) -> Mu.Framed(il, ih, us, v):
  (+y, h1) = h
  (+hy, h2) = h1
  (y, (high(ih, vs, vm, w, v, k, xs, us, y, ri, hd, hy), framed.if(J.Jump.is_frame(y), n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, il, k, xs, us, rd, hd, f, h2)))

def if.on(b: Bool, +n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +il: U32, +ih: U32, +k: U32, +xs: Vs(), +us: Vs(), +rd: Yes(Ts.Exp.reads(One(il), Ts.Seen())), +ri: Yes(Ts.Exp.reads(Ma.V(ih), Ts.Seen())), +hd: Hx.Head(vs, vm, w, v, k, xs, us), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), h: Gt.Only(b, Mr.Framed(Kr.Rule(n9, x, p), On.Notes(ys, n, s), il, ih, xs, w))) -> Gt.Only(b, Mu.Framed(il, ih, us, v)):
  match b h:
    case True{} h:
      framed(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, il, ih, k, xs, us, rd, ri, hd, f, h)
    case False{} _:
      Unit{}

# LEMMA
def frames(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +us: Vs(), +ys1: Vs(), +z: Mm.Buffers, +hd: Hx.Head(vs, vm, w, v, k, xs, us), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), h: Mr.Frames(Kr.Rule(n9, x, p), On.Notes(ys, n, s), Gt.Mid{k, xs, w, ys1, z}, w)) -> Mu.Frames(k, us, v):
  (a, (b, c)) = h
  (if.on(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_one{})), n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, Ma.XL(), Ma.XHi(), k, xs, us, {==}, {==}, hd, f, a), (if.on(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_two{})), n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, Ma.YL(), Ma.YHi(), k, xs, us, {==}, {==}, hd, f, b), if.on(U32.is_eq(k, Ma.Op.number(Ma.Op.goto_one{})), n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, Ma.YL(), Ma.YHi(), k, xs, us, {==}, {==}, hd, f, c)))
