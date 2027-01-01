# What the turns before a call read, on the slice that the lane has
# =================================================================
#
# The state names the buffers that the lane left, and the lane has others that are the same where these turns read (Loads.same of ./lanes_now.bend). Here what it reads goes from the first ones to the second ones. And the last word of a call is a
# pointer to a frame whose flags the lane has, or no frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ../../../../Compiler/Select/impl.bend as Sel
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/slice.bend as Sc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/exp.bend as Ex
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_jumps.bend as J
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Le
import ./lanes_ticks.bend as Ti
import ./lanes_walk_more.bend as Wm
import ./lanes_told_words.bend as Tw
import ./lanes_see.bend as Se2
import ./lanes_mark_chosen.bend as Mc
import ./lanes_walks_puts.bend as Pu

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

# The variables of the machine
# ----------------------------

def Zeros(n: Nat) -> Vs():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{0, Zeros(p)}

def Tail(l: Vs()) -> Vs():
  match l:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def Is.nil(l: Vs()) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def Go(n: Nat, P: Vs() -> Type) -> Type:
  match n:
    case 0n:
      P(Nil{})
    case 1n+p:
      @+x: U32 -> Go(p, r => P(Con{x, r}))

def peel(n: Nat, -P: Vs() -> Type, vs: Vs(), f: {Gt.Shape(vs) == Zeros(n) : Vs()}, go: Go(n, P)) -> P(vs):
  match n vs f go:
    case 0n Nil{} _ go:
      go
    case 0n Con{x, rest} f _:
      K.ft(P(Con{x, rest}), Equal.cong(Vs(), Bool, l => Is.nil(l), Nil{}, Con{0, Gt.Shape(rest)}, Equal.sym(Vs(), Con{0, Gt.Shape(rest)}, Nil{}, f)))
    case 1n+p Nil{} f _:
      K.ft(P(Nil{}), Equal.cong(Vs(), Bool, l => Is.nil(l), Nil{}, Con{0, Zeros(p)}, f))
    case 1n+p Con{+x, +rest} f go:
      peel(p, r => P(Con{x, r}), rest, Equal.cong(Vs(), Vs(), l => Tail(l), Con{0, Gt.Shape(rest)}, Con{0, Zeros(p)}, f), go(x))

def Rowed(+pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +m: Mm.Buffers, +vs: Vs()) -> Type:
  {Me.At(U32, vs, 2, 0) == Some{pc} : Mu()} -> {Me.At(U32, vs, 4, 0) == Some{fp} : Mu()} -> {Me.At(U32, vs, 5, 0) == Some{alt} : Mu()} -> {Me.At(U32, vs, 6, 0) == Some{sp} : Mu()} -> {Me.At(U32, vs, 7, 0) == Some{two} : Mu()} -> {Me.At(U32, vs, 8, 0) == Some{acc} : Mu()} ->
    Ti.Row(vs, S.Cpu{pc, fp, alt, sp, acc}, two, m)

def row.of(+vs: Vs(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +m: Mm.Buffers, +f: Gt.Full(vs)) -> Rowed(pc, fp, alt, sp, acc, two, m, vs):
  peel(28n, vs => Rowed(pc, fp, alt, sp, acc, two, m, vs), vs, f, +x0 => +x1 => +x2 => +x3 => +x4 => +x5 => +x6 => +x7 => +x8 => +x9 => +x10 => +x11 => +x12 => +x13 => +x14 => +x15 => +x16 => +x17 => +x18 => +x19 => +x20 => +x21 => +x22 => +x23 => +x24 => +x25 => +x26 => +x27 =>
    a => b => c => d => e => f => (x0, (x1, (
      %K.some.inj(U32, x2, pc, a) : {Some{T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}} == Some{T.Kept{x0, x1, _, fp, alt, sp, two, acc, m}} : Maybe<&2, T.Kept>};
      %K.some.inj(U32, x4, fp, b) : {Some{T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}} == Some{T.Kept{x0, x1, x2, _, alt, sp, two, acc, m}} : Maybe<&2, T.Kept>};
      %K.some.inj(U32, x5, alt, c) : {Some{T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}} == Some{T.Kept{x0, x1, x2, x4, _, sp, two, acc, m}} : Maybe<&2, T.Kept>};
      %K.some.inj(U32, x6, sp, d) : {Some{T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}} == Some{T.Kept{x0, x1, x2, x4, x5, _, two, acc, m}} : Maybe<&2, T.Kept>};
      %K.some.inj(U32, x7, two, e) : {Some{T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}} == Some{T.Kept{x0, x1, x2, x4, x5, x6, _, acc, m}} : Maybe<&2, T.Kept>};
      %K.some.inj(U32, x8, acc, f) : {Some{T.Kept{x0, x1, x2, x4, x5, x6, x7, x8, m}} == Some{T.Kept{x0, x1, x2, x4, x5, x6, x7, _, m}} : Maybe<&2, T.Kept>};
      {==}))))

# LEMMA
def row(+vs: Vs(), x: S.Cpu, +two: U32, +m: Mm.Buffers, +f: Gt.Full(vs), c: S.Vars.cpu(vs, x), t: Wm.Two.is(vs, two)) -> Ti.Row(vs, x, two, m):
  match x c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}:
      row.of(vs, pc, fp, alt, sp, acc, two, m, f)(a)(b)(c)(d)(t)(e)

# The stack
# ---------

def Ctl(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n, v, 0, 16n)

def ctl(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +a: Gc.Le(16n, p), +b: Gc.Le(1n+p, Sl.Slice.links(two)), +h: Ctl(two, u, v)) -> {Me.Read(u, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  +e = {K.le.sub(16n, p, a) : {Nat.add(16n, Nat.sub(p, 16n)) == p : Nat}}
  %e : {Me.Read(u, 0, Gr.U(_)) == Me.Read(v, 0, Gr.U(_)) : Mu()}
  Se2.both.at(Nat.sub(Sl.Slice.links(two), 16n), 16n, Nat.sub(p, 16n), u, v, (%K.sub.add(16n, 1n+Nat.sub(p, 16n)) : Gc.Le(_, Nat.sub(Sl.Slice.links(two), 16n)); Tw.sub.mono(17n+Nat.sub(p, 16n), Sl.Slice.links(two), 16n, (%Equal.sym(Nat, Nat.add(16n, Nat.sub(p, 16n)), p, e) : Gc.Le(1n+_, Sl.Slice.links(two)); b))), h)

def back(+x: Mu(), +y: Mu(), +l: U32, +e: {x == y : Mu()}, h: {x == Some{l} : Mu()}) -> {y == Some{l} : Mu()}:
  Equal.trans(Mu(), y, x, Some{l}, Equal.sym(Mu(), x, y, e), h)

def under(+tp: Nat, +q: Nat, +b: Gc.Le(1n+q, Fr.Frame.end(tp))) -> Gc.Le(2n+Nat.double(q), Sl.Slice.links(Nat.double(tp))):
  %Mc.links(tp) : Gc.Le(2n+Nat.double(q), _)
  K.double.le(1n+q, Fr.Frame.end(tp), b)

def over(+q: Nat, +a: Gc.Le(64n, q)) -> Gc.Le(16n, Nat.double(q)):
  K.le.trans(16n, 128n, Nat.double(q), {==}, K.double.le(64n, q, a))

# LEMMA. A word of the stack, or its first half
def first(+tp: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +l: U32, +a: Gc.Le(64n, q), +b: Gc.Le(1n+q, Fr.Frame.end(tp)), +c: Ctl(Nat.double(tp), u, v), h: {Me.Read(u, 0, Ls.At(q)) == Some{l} : Mu()}) -> {Me.Read(v, 0, Ls.At(q)) == Some{l} : Mu()}:
  back(Me.Read(u, 0, Ls.At(q)), Me.Read(v, 0, Ls.At(q)), l, (%Equal.sym(U32, Ls.At(q), Gr.U(Nat.double(q)), Ls.at.u(q)) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : Mu()};
    ctl(Nat.double(tp), u, v, Nat.double(q), over(q, a), K.le.trans(1n+Nat.double(q), 2n+Nat.double(q), Sl.Slice.links(Nat.double(tp)), K.le.right(1n, 1n+Nat.double(q)), under(tp, q, b)), c)), h)

def holds(+tp: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +lo: U32, +hi: U32, +a: Gc.Le(64n, q), +b: Gc.Le(1n+q, Fr.Frame.end(tp)), +c: Ctl(Nat.double(tp), u, v), h: W.Holds(u, 0, Ls.At(q), lo, hi)) -> W.Holds(v, 0, Ls.At(q), lo, hi):
  (x, y) = h
  (first(tp, u, v, q, lo, a, b, c, x), back(Me.Read(u, 0, U32.add(Ls.At(q), 1)), Me.Read(v, 0, U32.add(Ls.At(q), 1)), hi, (%Equal.sym(U32, U32.add(Ls.At(q), 1), Gr.U(1n+Nat.double(q)), Pu.high(q)) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : Mu()};
    ctl(Nat.double(tp), u, v, 1n+Nat.double(q), K.le.trans(16n, Nat.double(q), 1n+Nat.double(q), over(q, a), K.le.right(1n, Nat.double(q))), under(tp, q, b), c)), y))

# The memory
# ----------

def Same1(+m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  S.Words.both(Nat.double(List.length(&2, Nt.Wd, m)), u, 1, 0n, v, 1, 0n)

# LEMMA. A word of the memory
def word(+m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +k: Nat, +lo: U32, +hi: U32, +l: Gc.Le(1n+k, List.length(&2, Nt.Wd, m)), +s: Same1(m, u, v), h: W.Holds(u, 1, Ls.At(k), lo, hi)) -> W.Holds(v, 1, Ls.At(k), lo, hi):
  (x, y) = h
  (back(Me.Read(u, 1, Ls.At(k)), Me.Read(v, 1, Ls.At(k)), lo, (%K.add.zero(k) : {Me.Read(u, 1, Ls.At(_)) == Me.Read(v, 1, Ls.At(_)) : Mu()}; Tw.half(k, List.length(&2, Nt.Wd, m), 0n, u, v, l, s)), x),
    back(Me.Read(u, 1, U32.add(Ls.At(k), 1)), Me.Read(v, 1, U32.add(Ls.At(k), 1)), hi, (%K.add.zero(k) : {Me.Read(u, 1, U32.add(Ls.At(_), 1)) == Me.Read(v, 1, U32.add(Ls.At(_), 1)) : Mu()}; Tw.other(k, List.length(&2, Nt.Wd, m), 0n, u, v, l, s)), y))

def all.of(ws: H.Mem(), +m: H.Mem(), +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +l: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), i), List.length(&2, Nt.Wd, m)), +s: Same1(m, u, v), h: Ls.Words(ws, n, u, 1, i)) -> Ls.Words(ws, n, v, 1, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{x, y}}}, more}:
      +e = {K.add.succ(List.length(&2, Nt.Wd, rest), i) : {Nat.add(List.length(&2, Nt.Wd, rest), 1n+i) == 1n+Nat.add(List.length(&2, Nt.Wd, rest), i) : Nat}}
      ((lo, (hi, (x, word(m, u, v, i, lo, hi, K.le.trans(1n+i, 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), List.length(&2, Nt.Wd, m), K.le.right(List.length(&2, Nt.Wd, rest), i), l), s, y)))),
        all.of(rest, m, n, u, v, 1n+i, (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), e) : Gc.Le(_, List.length(&2, Nt.Wd, m)); l), s, more))

# LEMMA. All of it
def all(+m: H.Mem(), +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +s: Same1(m, u, v), h: Ls.Words(m, n, u, 1, 0n)) -> Ls.Words(m, n, v, 1, 0n):
  all.of(m, m, n, u, v, 0n, (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, m), 0n), List.length(&2, Nt.Wd, m), K.add.zero(List.length(&2, Nt.Wd, m))) : Gc.Le(_, List.length(&2, Nt.Wd, m)); K.le.refl(List.length(&2, Nt.Wd, m))), s, h)

# The words of a call
# -------------------

def Bare(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.raw{_}:
      True{}
    case _:
      False{}

def inside(m: H.Mem(), k: Nat, h: {Bare(Nt.Mem.get(m, k)) == False{} : Bool}) -> Gc.Le(1n+k, List.length(&2, Nt.Wd, m)):
  match m k h:
    case Nil{} 0n h:
      K.ft(Gc.Le(1n, 0n), h)
    case Nil{} 1n+p h:
      K.ft(Gc.Le(2n+p, 0n), h)
    case Con{_, +rest} 0n _:
      K.le.of_zero(List.length(&2, Nt.Wd, rest))
    case Con{_, rest} 1n+p h:
      inside(rest, p, h)

def plain(w: Nt.Wd, h: {Gc.Wd.is_plain(w) == True{} : Bool}) -> {Bare(w) == False{} : Bool}:
  match w h:
    case Nt.Wd.raw{_} h:
      Equal.sym(Bool, False{}, True{}, h)
    case Nt.Wd.ptr{_, _, _, _} _:
      {==}
    case Nt.Wd.ctor{_} _:
      {==}
    case Nt.Wd.odd{_} _:
      {==}
    case Nt.Wd.lab{_} _:
      {==}
    case Nt.Wd.rfl{} _:
      {==}
    case Nt.Wd.opq{} _:
      {==}
    case Nt.Wd.nil{} _:
      {==}
    case Nt.Wd.nat{_} _:
      {==}
    case Nt.Wd.word{_, _} _:
      {==}
    case Nt.Wd.u32{_} _:
      {==}
    case Nt.Wd.fun{_} _:
      {==}
    case Nt.Wd.exp{_} _:
      {==}
    case Nt.Wd.none{} _:
      {==}
    case Nt.Wd.hdr{_, _} _:
      {==}
    case Nt.Wd.fwd{_} _:
      {==}
    case Nt.Wd.adr{_} _:
      {==}
    case Nt.Wd.num{_} _:
      {==}
    case Nt.Wd.arr{_, _, _, _} _:
      {==}
    case Nt.Wd.flat{_, _} _:
      {==}
    case Nt.Wd.slot{_, _} _:
      {==}

def held.cell(+t: Nt.Cell, +d: Bool, +w: Nt.Wd, -X: Nat -> Data, h: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Gc.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, X(a))))) -> {Bare(w) == False{} : Bool}:
  (+a, (+o, (+e, _))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : {Bare(_) == False{} : Bool}
  {==}

def held.at(z: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +w: Nt.Wd, h: S.Holds.at(z, m, new, old, shown, Gc.At.word{w})) -> {Bare(w) == False{} : Bool}:
  match z h:
    case Gc.Tree.leaf{_} Tuple{_, p}:
      plain(w, p)
    case Gc.Tree.cell{+t, +d, +xs} h:
      held.cell(t, d, w, a => H.Cell.in(t, xs, m, new, old, shown, a), H.points(t, d, xs, m, new, old, shown, w, h))
    case Gc.Tree.nil{} h:
      Empty.absurd({Bare(w) == False{} : Bool}, h)
    case Gc.Tree.con{_, _} h:
      Empty.absurd({Bare(w) == False{} : Bool}, h)

def held(+z: Gc.Tree, +m: H.Mem(), y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, h: S.Holds(m, y, shown, z, w)) -> {Bare(w) == False{} : Bool}:
  match y h:
    case S.Lay{+new, +old} Inl{p}:
      held.at(z, m, new, old, shown, w, p)
    case S.Lay{+new, +old} Inr{Tuple{_, Tuple{_, Tuple{+x, Tuple{_, p}}}}}:
      held.at(x, m, new, old, shown, w, p)

# LEMMA. The word i of the n words is in the memory
def there(n: Nat, zs: Gc.Tree, i: Nat, +m: H.Mem(), +a: Nat, +y: S.Lay, +shown: H.Spots(), +lt: Gc.Le(1n+i, n), h: S.Holds.all(m, y, shown, zs, Hp.Mem.words(n, m, a))) -> Gc.Le(1n+Nat.add(i, a), List.length(&2, Nt.Wd, m)):
  match n zs i h:
    case 0n _ i _:
      K.ff(Gc.Le(1n+Nat.add(i, a), List.length(&2, Nt.Wd, m)), lt)
    case 1n+_ Gc.Tree.con{+z, _} 0n Tuple{x, _}:
      inside(m, a, held(z, m, y, shown, Nt.Mem.get(m, a), x))
    case 1n+p Gc.Tree.con{_, rest} 1n+(+j) Tuple{_, more}:
      %K.add.succ(j, a) : Gc.Le(1n+_, List.length(&2, Nt.Wd, m))
      there(p, rest, j, m, 1n+a, y, shown, lt, more)
    case 1n+_ Gc.Tree.leaf{_} i h:
      Empty.absurd(Gc.Le(1n+Nat.add(i, a), List.length(&2, Nt.Wd, m)), h)
    case 1n+_ Gc.Tree.cell{_, _, _} i h:
      Empty.absurd(Gc.Le(1n+Nat.add(i, a), List.length(&2, Nt.Wd, m)), h)
    case 1n+_ Gc.Tree.nil{} i h:
      Empty.absurd(Gc.Le(1n+Nat.add(i, a), List.length(&2, Nt.Wd, m)), h)

# The last word
# -------------

def End(+z: Gc.Tree) -> Data:
  Gc.Alt(Hp.Ex(Gc.Tree, xs => {z == Gc.Tree.cell{Nt.Cell.frame{}, False{}, xs} : Gc.Tree}), {z == Gc.Tree.leaf{Nt.Wd.nil{}} : Gc.Tree})

def Ends.of(rest: Gc.Tree, +x: Gc.Tree) -> Data:
  match rest:
    case Gc.Tree.con{+y, more}:
      Ends.of(more, y)
    case _:
      End(x)

def Ends(zs: Gc.Tree) -> Data:
  match zs:
    case Gc.Tree.con{+x, rest}:
      Ends.of(rest, x)
    case _:
      Unit

def frames(fs: List<&2, Fl.Frame>) -> End(Re.Frames.tree(fs)):
  match fs:
    case Nil{}:
      Inl{(Re.Pair.trees(Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sel.Rt.done()}}}, Gc.Tree.leaf{Nt.Wd.none{}}), {==})}
    case Con{Fl.Frame{+f, +vs}, +rest}:
      Inl{(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Re.Frames.tree(rest), Re.Val.tree(vs, True{})}}, {==})}

def append.of(xs: Gc.Tree, +k: Gc.Tree, +x: Gc.Tree, +e: End(k)) -> Ends.of(Re.Trees.append(xs, Gc.Tree.con{k, Gc.Tree.nil{}}), x):
  match xs:
    case Gc.Tree.con{+y, rest}:
      append.of(rest, k, y, e)
    case Gc.Tree.nil{}:
      e
    case Gc.Tree.leaf{_}:
      e
    case Gc.Tree.cell{_, _, _}:
      e

def append(xs: Gc.Tree, +k: Gc.Tree, +e: End(k)) -> Ends(Re.Trees.append(xs, Gc.Tree.con{k, Gc.Tree.nil{}})):
  match xs:
    case Gc.Tree.con{+y, rest}:
      append.of(rest, k, y, e)
    case Gc.Tree.nil{}:
      e
    case Gc.Tree.leaf{_}:
      e
    case Gc.Tree.cell{_, _, _}:
      e

def block(w: Fl.Way, +f: Nt.Fn, vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> Ends(Re.Block.trees(w, f, vs, fs)):
  match w vs:
    case Fl.Way.run{} +vs:
      append(Re.Val.tree(vs, True{}), Re.Frames.tree(fs), frames(fs))
    case Fl.Way.fun{False{}} Fl.Val.con{_, _}:
      frames(fs)
    case Fl.Way.fun{True{}} Fl.Val.con{_, _}:
      Inr{{==}}
    case Fl.Way.exp{} _:
      frames(fs)
    case Fl.Way.frame{} Fl.Val.con{_, +hs}:
      frames(Con{Fl.Frame{f, hs}, fs})
    case Fl.Way.fun{_} Fl.Val.lab{_}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.rfl{}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.opq{}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.nat{_}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.u32{_}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.word{_, _}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.odd{_}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.nil{}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.lab{_}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.rfl{}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.opq{}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.nat{_}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.u32{_}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.word{_, _}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.odd{_}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.nil{}:
      Unit{}

def call(c: Ss.Call) -> Ends(Ss.Call.trees(c)):
  match c:
    case Ss.Call.done{_}:
      frames(Nil{})
    case Ss.Call.block{+f, w, vs, +fs}:
      block(w, f, vs, fs)
    case Ss.Call.eval{_, fs}:
      frames(fs)
    case Ss.Call.apply{_, _, _, fs}:
      frames(fs)
    case Ss.Call.call{_, _, _, _, fs}:
      frames(fs)

def Near(+m: H.Mem(), +w: Nt.Wd) -> Data:
  Gc.Alt(Le.Header(m, w), {w == Nt.Wd.nil{} : Nt.Wd})

def leaf.rep(y: Gc.Tree, +ds: List<&2, As.Blk>, +v: Nt.Wd, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +w: Nt.Wd, r: As.Rep(ds, Gc.Tree.leaf{v}, y), h: S.Holds.at(y, m, new, old, shown, Gc.At.word{w})) -> {w == v : Nt.Wd}:
  match y r h:
    case Gc.Tree.leaf{+u} +r Tuple{+e, _}:
      Equal.sym(Nt.Wd, v, w, Equal.trans(Nt.Wd, v, u, w, r, e))
    case Gc.Tree.cell{_, _, _} r _:
      Empty.absurd({w == v : Nt.Wd}, r)
    case Gc.Tree.nil{} r _:
      Empty.absurd({w == v : Nt.Wd}, r)
    case Gc.Tree.con{_, _} r _:
      Empty.absurd({w == v : Nt.Wd}, r)

def leaf(+v: Nt.Wd, +m: H.Mem(), y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, h: S.Holds(m, y, shown, Gc.Tree.leaf{v}, w)) -> {w == v : Nt.Wd}:
  match y h:
    case S.Lay{_, _} Inl{Tuple{+e, _}}:
      Equal.sym(Nt.Wd, v, w, e)
    case S.Lay{+new, +old} Inr{Tuple{+ds, Tuple{_, Tuple{+x, Tuple{r, p}}}}}:
      leaf.rep(x, ds, v, m, new, old, shown, w, r, p)

def near(+z: Gc.Tree, +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, e: End(z), h: S.Holds(m, y, shown, z, w)) -> Near(m, w):
  match e:
    case Inl{Tuple{+xs, +q}}:
      Inl{Le.header(xs, m, y, shown, w, (%q : S.Holds(m, y, shown, _, w); h))}
    case Inr{+q}:
      Inr{leaf(Nt.Wd.nil{}, m, y, shown, w, (%q : S.Holds(m, y, shown, _, w); h))}

# LEMMA. The last one of the words of a call
def last(i: Nat, zs: Gc.Tree, +m: H.Mem(), +a: Nat, +y: S.Lay, +shown: H.Spots(), e: Ends(zs), h: S.Holds.all(m, y, shown, zs, Hp.Mem.words(1n+i, m, a))) -> Near(m, Nt.Mem.get(m, Nat.add(i, a))):
  match i zs e h:
    case 0n Gc.Tree.con{+x, Gc.Tree.nil{}} e Tuple{z, _}:
      near(x, m, y, shown, Nt.Mem.get(m, a), e, z)
    case 1n+(+j) Gc.Tree.con{_, Gc.Tree.con{+x, +rest}} e Tuple{_, more}:
      %K.add.succ(j, a) : Near(m, Nt.Mem.get(m, _))
      last(j, Gc.Tree.con{x, rest}, m, 1n+a, y, shown, e, more)
    case 0n Gc.Tree.leaf{_} _ h:
      Empty.absurd(Near(m, Nt.Mem.get(m, a)), h)
    case 1n+(+j) Gc.Tree.leaf{_} _ h:
      Empty.absurd(Near(m, Nt.Mem.get(m, 1n+Nat.add(j, a))), h)
    case 0n Gc.Tree.cell{_, _, _} _ h:
      Empty.absurd(Near(m, Nt.Mem.get(m, a)), h)
    case 1n+(+j) Gc.Tree.cell{_, _, _} _ h:
      Empty.absurd(Near(m, Nt.Mem.get(m, 1n+Nat.add(j, a))), h)
    case 0n Gc.Tree.nil{} _ h:
      Empty.absurd(Near(m, Nt.Mem.get(m, a)), h)
    case 1n+(+j) Gc.Tree.nil{} _ h:
      Empty.absurd(Near(m, Nt.Mem.get(m, 1n+Nat.add(j, a))), h)
    case 0n Gc.Tree.con{_, Gc.Tree.leaf{_}} _ Tuple{_, h}:
      Empty.absurd(Near(m, Nt.Mem.get(m, a)), h)
    case 0n Gc.Tree.con{_, Gc.Tree.cell{_, _, _}} _ Tuple{_, h}:
      Empty.absurd(Near(m, Nt.Mem.get(m, a)), h)
    case 0n Gc.Tree.con{_, Gc.Tree.con{_, _}} _ Tuple{_, h}:
      Empty.absurd(Near(m, Nt.Mem.get(m, a)), h)
    case 1n+(+j) Gc.Tree.con{_, Gc.Tree.leaf{_}} _ Tuple{_, h}:
      Empty.absurd(Near(m, Nt.Mem.get(m, 1n+Nat.add(j, a))), h)
    case 1n+(+j) Gc.Tree.con{_, Gc.Tree.cell{_, _, _}} _ Tuple{_, h}:
      Empty.absurd(Near(m, Nt.Mem.get(m, 1n+Nat.add(j, a))), h)
    case 1n+(+j) Gc.Tree.con{_, Gc.Tree.nil{}} _ Tuple{_, h}:
      Empty.absurd(Near(m, Nt.Mem.get(m, 1n+Nat.add(j, a))), h)

# The flags
# ---------

def only(b: Bool, -d: Data, x: d) -> Gt.Only(b, d):
  match b:
    case True{}:
      x
    case False{}:
      Unit{}

def no(-d: Data, b: Bool, h: {b == False{} : Bool}) -> Gt.Only(b, d):
  match b h:
    case True{} h:
      K.ft(Gt.Only(True{}, d), h)
    case False{} _:
      Unit{}

def nil.k(n: Lr.Nums) -> {J.Jump.is_frame(Lr.Hi(n, Cd.Wd.ref(Nt.Wd.nil{}))) == False{} : Bool}:
  match n:
    case Lr.Nums{_, _, _}:
      {==}

def nil.high(+n: Lr.Nums, +l: U32, +h: U32, r: Lr.Is(n, Nt.Wd.nil{}, l, h)) -> {J.Jump.is_frame(h) == False{} : Bool}:
  (_, (_, e)) = r
  %Equal.sym(U32, h, Lr.Hi(n, Cd.Wd.ref(Nt.Wd.nil{})), e) : {J.Jump.is_frame(_) == False{} : Bool}
  nil.k(n)

# LEMMA
def flags(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +ws: Lw.Words(m, n, ms, v, 1, 0n), +w: Nt.Wd, g: Near(m, w), r: Lr.Is(n, w, l, h)) -> Gt.Only(J.Jump.is_frame(h), Le.Flags.read(v, l)):
  match g:
    case Inl{x}:
      only(J.Jump.is_frame(h), Le.Flags.read(v, l), Le.flags.of(m, n, ms, v, q, l, h, fq, pg, ws, w, x, r))
    case Inr{+e}:
      no(Le.Flags.read(v, l), J.Jump.is_frame(h), nil.high(n, l, h, (%e : Lr.Is(n, _, l, h); r)))
