# The functions of a home with its new blocks
# ===========================================
#
# The builder takes the functions of a home (Sl.Blocks.sel), and behind them those of its new blocks, one by one (Sl.Blocks.each). Flow sees both lists as one home. LEMMA home: the selection of that home gives the same functions.
#
# Only Array.new has another function than its code says, and the selection finds it by the names of its two frames at their places. At a place behind the old blocks is a new one, whose name is another one; and a new block is
# never Array.new, since then an old frame would jump to it, and old blocks jump only to old ones.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Sam
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/raw_spec.bend as Raw
import ../../../../Compiler/Select/proofs/walks.bend as Ws
import ../group.bend as Gb
import ./both_find.bend as Bf
import ./hoist_early.bend as He
import ./lanes_names.bend as On
import ./lane_named.bend as Ld
import ./lane_named_both.bend as Lb

def Bs() -> Data:
  List<&2, Fl.Block>

# What a walk gives
# -----------------

def plain.if(b: Bool, t: Sl.Walk, +x: Fl.Block, h: {On.Walk.is_new(t) == False{} : Bool}) -> {Sl.Fun.walk(Sl.Walk.if(b, t), x) == Sl.Block.fun(x) : Nt.Fun}:
  match b t:
    case False{} _:
      {==}
    case True{} Sl.Walk.none{}:
      {==}
    case True{} Sl.Walk.size{_, _}:
      {==}
    case True{} Sl.Walk.get{_, _}:
      {==}
    case True{} Sl.Walk.set{_, _}:
      {==}
    case True{} Sl.Walk.new{_, _}:
      K.ft({Sl.Fun.fast(x) == Sl.Block.fun(x) : Nt.Fun}, h)

def both.plain(+s: Sl.Walk, +t: Sl.Walk, +h: Nt.Home, +xs: Bs(), +ys: Bs(), +b: Fl.Block, +p: {On.Walk.is_new(s) == False{} : Bool}, +q: {On.Walk.is_new(t) == False{} : Bool}) -> {Sl.Fun.walk(Sl.Walk.sure(s, h, xs, b), b) == Sl.Fun.walk(Sl.Walk.sure(t, h, ys, b), b) : Nt.Fun}:
  Equal.trans(Nt.Fun, Sl.Fun.walk(Sl.Walk.sure(s, h, xs, b), b), Sl.Block.fun(b), Sl.Fun.walk(Sl.Walk.sure(t, h, ys, b), b), plain.if(Sl.Walk.is(s, h, xs, b), s, b, p), Equal.sym(Nt.Fun, Sl.Fun.walk(Sl.Walk.sure(t, h, ys, b), b), Sl.Block.fun(b), plain.if(Sl.Walk.is(t, h, ys, b), t, b, q)))

def new.same(+u: Nat, +v: Nat, +h: Nt.Home, +xs: Bs(), +ys: Bs(), +b: Fl.Block, e: {Sl.Walk.is(Sl.Walk.new{u, v}, h, xs, b) == Sl.Walk.is(Sl.Walk.new{u, v}, h, ys, b) : Bool}) -> {Sl.Fun.walk(Sl.Walk.sure(Sl.Walk.new{u, v}, h, xs, b), b) == Sl.Fun.walk(Sl.Walk.sure(Sl.Walk.new{u, v}, h, ys, b), b) : Nt.Fun}:
  Equal.cong(Bool, Nt.Fun, z => Sl.Fun.walk(Sl.Walk.if(z, Sl.Walk.new{u, v}), b), Sl.Walk.is(Sl.Walk.new{u, v}, h, xs, b), Sl.Walk.is(Sl.Walk.new{u, v}, h, ys, b), e)

# in two homes: b is Array.new in both, or in none
def Alike(+h: Nt.Home, +xs: Bs(), +ys: Bs(), +b: Fl.Block) -> Type:
  @+u: Nat -> @+v: Nat -> {Sl.Walk.is(Sl.Walk.new{u, v}, h, xs, b) == Sl.Walk.is(Sl.Walk.new{u, v}, h, ys, b) : Bool}

def guess.same(n: Nat, us: List<&2, Nat>, +h: Nt.Home, +xs: Bs(), +ys: Bs(), +b: Fl.Block, k: Alike(h, xs, ys, b)) -> {Sl.Fun.walk(Sl.Walk.sure(Sl.Walk.guess(n, us, xs), h, xs, b), b) == Sl.Fun.walk(Sl.Walk.sure(Sl.Walk.guess(n, us, ys), h, ys, b), b) : Nt.Fun}:
  match n us:
    case 0n Nil{}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 0n Con{+u, Nil{}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 0n Con{+u, Con{+v, Nil{}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 0n Con{+u, Con{+v, Con{_, _}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 1n Nil{}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 1n Con{+u, Nil{}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 1n Con{+u, Con{+v, Nil{}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 1n Con{+u, Con{+v, Con{_, _}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 2n Nil{}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 2n Con{+u, Nil{}}:
      both.plain(Sl.Walk.size{u, Sl.Block.other(List.get(&2, Fl.Block, xs, u))}, Sl.Walk.size{u, Sl.Block.other(List.get(&2, Fl.Block, ys, u))}, h, xs, ys, b, {==}, {==})
    case 2n Con{+u, Con{+v, Nil{}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 2n Con{+u, Con{+v, Con{_, _}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 3n Nil{}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 3n Con{+u, Nil{}}:
      new.same(u, 2n+u, h, xs, ys, b, k(u)(2n+u))
    case 3n Con{+u, Con{+v, Nil{}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 3n Con{+u, Con{+v, Con{_, _}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 4n Nil{}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 4n Con{+u, Nil{}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 4n Con{+u, Con{+v, Nil{}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 4n Con{+u, Con{+v, Con{_, _}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 5n Nil{}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 5n Con{+u, Nil{}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 5n Con{+u, Con{+v, Nil{}}}:
      both.plain(Sl.Walk.get{u, v}, Sl.Walk.get{u, v}, h, xs, ys, b, {==}, {==})
    case 5n Con{+u, Con{+v, Con{_, _}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 6n Nil{}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 6n Con{+u, Nil{}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 6n Con{+u, Con{+v, Nil{}}}:
      both.plain(Sl.Walk.set{u, v}, Sl.Walk.set{u, v}, h, xs, ys, b, {==}, {==})
    case 6n Con{+u, Con{+v, Con{_, _}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 7n+_ Nil{}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 7n+_ Con{+u, Nil{}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 7n+_ Con{+u, Con{+v, Nil{}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})
    case 7n+_ Con{+u, Con{+v, Con{_, _}}}:
      both.plain(Sl.Walk.none{}, Sl.Walk.none{}, h, xs, ys, b, {==}, {==})

# b is not Array.new in the home
def None(+h: Nt.Home, +xs: Bs(), +b: Fl.Block) -> Type:
  @+u: Nat -> @+v: Nat -> {Sl.Walk.is(Sl.Walk.new{u, v}, h, xs, b) == False{} : Bool}

def plain.no(b: Bool, +u: Nat, +v: Nat, +x: Fl.Block, h: {b == False{} : Bool}) -> {Sl.Fun.walk(Sl.Walk.if(b, Sl.Walk.new{u, v}), x) == Sl.Block.fun(x) : Nt.Fun}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({Sl.Fun.fast(x) == Sl.Block.fun(x) : Nt.Fun}, h)

def guess.plain(n: Nat, us: List<&2, Nat>, +h: Nt.Home, +xs: Bs(), +b: Fl.Block, k: None(h, xs, b)) -> {Sl.Fun.walk(Sl.Walk.sure(Sl.Walk.guess(n, us, xs), h, xs, b), b) == Sl.Block.fun(b) : Nt.Fun}:
  match n us:
    case 0n Nil{}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 0n Con{+u, Nil{}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 0n Con{+u, Con{+v, Nil{}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 0n Con{+u, Con{+v, Con{_, _}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 1n Nil{}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 1n Con{+u, Nil{}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 1n Con{+u, Con{+v, Nil{}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 1n Con{+u, Con{+v, Con{_, _}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 2n Nil{}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 2n Con{+u, Nil{}}:
      plain.if(Sl.Walk.is(Sl.Walk.size{u, Sl.Block.other(List.get(&2, Fl.Block, xs, u))}, h, xs, b), Sl.Walk.size{u, Sl.Block.other(List.get(&2, Fl.Block, xs, u))}, b, {==})
    case 2n Con{+u, Con{+v, Nil{}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 2n Con{+u, Con{+v, Con{_, _}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 3n Nil{}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 3n Con{+u, Nil{}}:
      plain.no(Sl.Walk.is(Sl.Walk.new{u, 2n+u}, h, xs, b), u, 2n+u, b, k(u)(2n+u))
    case 3n Con{+u, Con{+v, Nil{}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 3n Con{+u, Con{+v, Con{_, _}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 4n Nil{}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 4n Con{+u, Nil{}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 4n Con{+u, Con{+v, Nil{}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 4n Con{+u, Con{+v, Con{_, _}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 5n Nil{}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 5n Con{+u, Nil{}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 5n Con{+u, Con{+v, Nil{}}}:
      plain.if(Sl.Walk.is(Sl.Walk.get{u, v}, h, xs, b), Sl.Walk.get{u, v}, b, {==})
    case 5n Con{+u, Con{+v, Con{_, _}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 6n Nil{}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 6n Con{+u, Nil{}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 6n Con{+u, Con{+v, Nil{}}}:
      plain.if(Sl.Walk.is(Sl.Walk.set{u, v}, h, xs, b), Sl.Walk.set{u, v}, b, {==})
    case 6n Con{+u, Con{+v, Con{_, _}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 7n+_ Nil{}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 7n+_ Con{+u, Nil{}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 7n+_ Con{+u, Con{+v, Nil{}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})
    case 7n+_ Con{+u, Con{+v, Con{_, _}}}:
      plain.if(Sl.Walk.is(Sl.Walk.none{}, h, xs, b), Sl.Walk.none{}, b, {==})

def walk.same(b: Fl.Block, +h: Nt.Home, +xs: Bs(), +ys: Bs(), k: Alike(h, xs, ys, b)) -> {Sl.Fun.walk(Sl.Walk.of(h, xs, b), b) == Sl.Fun.walk(Sl.Walk.of(h, ys, b), b) : Nt.Fun}:
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      guess.same(n, Sl.Code.frames(Sl.Walk.depth(), c, Nil{}), h, xs, ys, Fl.Block{f, w, n, c}, k)

def walk.plain(b: Fl.Block, +h: Nt.Home, +xs: Bs(), k: None(h, xs, b)) -> {Sl.Fun.walk(Sl.Walk.of(h, xs, b), b) == Sl.Block.fun(b) : Nt.Fun}:
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      guess.plain(n, Sl.Code.frames(Sl.Walk.depth(), c, Nil{}), h, xs, Fl.Block{f, w, n, c}, k)

# The places behind the old blocks
# --------------------------------

def same.not(b: Fl.Block, +f: Nt.Fn, +g: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, a: F.T(Fl.Block.is_at(b, g)), no: {Nt.Fn.is_eq(f, g) == False{} : Bool}) -> {Sl.Block.same(b, f, w, n, c) == False{} : Bool}:
  match b:
    case Fl.Block{+x, +v, +m, +d}:
      %Equal.sym(Nt.Fn, x, g, Sam.fn.eq(x, g, a)) : {Nt.Fn.is_eq(f, _) && (Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c))) == False{} : Bool}
      %Equal.sym(Bool, Nt.Fn.is_eq(f, g), False{}, no) : {_ && (Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c))) == False{} : Bool}
      {==}

def Nots(+l: Bs(), u: Nat, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code) -> Data:
  {Sl.Blocks.has(l, u, f, w, n, c) == False{} : Bool}

def nil.has(u: Nat, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code) -> Nots(Nil{}, u, f, w, n, c):
  match u:
    case 0n:
      {==}
    case 1n+_:
      {==}

def k.next(+i: Nat) -> {Nat.add(Bf.Big(), 1n+i) == 1n+Nat.add(Bf.Big(), i) : Nat}:
  K.add.succ(Bf.Big(), i)

# the next block, at the same place
def past(+v: Nat, +i: Nat, +u: Nat, +l: Gc.Le(1n+v, Nat.add(Nat.add(Bf.Big(), i), u))) -> Gc.Le(1n+v, Nat.add(Nat.add(Bf.Big(), 1n+i), u)):
  +k = Nat.add(Bf.Big(), i)
  %Equal.sym(Nat, Nat.add(Bf.Big(), 1n+i), 1n+k, k.next(i)) : Gc.Le(1n+v, Nat.add(_, u))
  K.le.trans(1n+v, Nat.add(k, u), 1n+Nat.add(k, u), l, K.le.right(1n, Nat.add(k, u)))

# and at the next one
def on(+v: Nat, +i: Nat, +p: Nat, +l: Gc.Le(1n+v, Nat.add(Nat.add(Bf.Big(), i), 1n+p))) -> Gc.Le(1n+v, Nat.add(Nat.add(Bf.Big(), 1n+i), p)):
  +k = Nat.add(Bf.Big(), i)
  %Equal.sym(Nat, Nat.add(Bf.Big(), 1n+i), 1n+k, k.next(i)) : Gc.Le(1n+v, Nat.add(_, p))
  %K.add.succ(k, p) : Gc.Le(1n+v, _)
  l

def here(+x: Fl.Block, +t: Gb.Hoists(), +h: Nt.Home, +i: Nat, +v: Nat, +w: Fl.Way, +n: Nat, +c: Fl.Code, +a: F.T(Fl.Block.is_at(x, Nt.Home.fn(h, i))), +r: Lb.Own(h), +l: Gc.Le(1n+v, Nat.add(Nat.add(Bf.Big(), i), 0n))) -> {Sl.Block.same(Gb.Block.hoist(x, t), Nt.Home.fn(h, v), w, n, c) == False{} : Bool}:
  +k = Nat.add(Bf.Big(), i)
  +l2 = {(%K.add.zero(k) : Gc.Le(1n+v, _); l) : Gc.Le(1n+v, k)}
  same.not(Gb.Block.hoist(x, t), Nt.Home.fn(h, v), Nt.Home.fn(h, k), w, n, c, Lb.new.at(x, t, h, i, a, r), Bf.fn.ne(h, v, k, K.lt.ne(v, k, K.le.lt(v, k, l2))))

def place(e: Gb.Early, u: Nat, +x: Fl.Block, +l: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +i: Nat, +v: Nat, +w: Fl.Way, +n: Nat, +c: Fl.Code, +a: F.T(Fl.Block.is_at(x, Nt.Home.fn(h, i))), +r: Lb.Own(h), +le: Gc.Le(1n+v, Nat.add(Nat.add(Bf.Big(), i), u)),
  next: @+q: Nat -> Gc.Le(1n+v, Nat.add(Nat.add(Bf.Big(), 1n+i), q)) -> Nots(l, q, Nt.Home.fn(h, v), w, n, c)) -> Nots(Gb.Blocks.add(e, x, t, l), u, Nt.Home.fn(h, v), w, n, c):
  match e u:
    case Gb.Early.none{} +u0:
      next(u0)(past(v, i, u0, le))
    case Gb.Early.frame{} 0n:
      here(x, t, h, i, v, w, n, c, a, r, le)
    case Gb.Early.block{} 0n:
      here(x, t, h, i, v, w, n, c, a, r, le)
    case Gb.Early.frame{} 1n+(+p):
      next(p)(on(v, i, p, le))
    case Gb.Early.block{} 1n+(+p):
      next(p)(on(v, i, p, le))

# the place u of the new blocks from the number i on has a name of 2^20 + i + u or more
def news.nots(cs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +i: Nat, +u: Nat, +v: Nat, +w: Fl.Way, +n: Nat, +c: Fl.Code, +o: F.T(Fs.Blocks.are_of(cs, h, i)), +r: Lb.Own(h), +l: Gc.Le(1n+v, Nat.add(Nat.add(Bf.Big(), i), u))) -> Nots(Gb.Blocks.early(cs, t), u, Nt.Home.fn(h, v), w, n, c):
  match cs:
    case Nil{}:
      nil.has(u, Nt.Home.fn(h, v), w, n, c)
    case Con{+x, +rest}:
      +one = Fl.Block.is_at(x, Nt.Home.fn(h, i))
      +two = Fs.Blocks.are_of(rest, h, 1n+i)
      +ro = K.and.r(one, two, o)
      place(Gb.Block.early(x, t), u, x, Gb.Blocks.early(rest, t), t, h, i, v, w, n, c, K.and.l(one, two, o), r, l, +q => g => news.nots(rest, t, h, 1n+i, q, v, w, n, c, ro, r, g))

# a question for a place of both lists
def has.on(bs: Bs(), +ns: Bs(), u: Nat, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, k: @+q: Nat -> {u == Nat.add(List.length(&2, Fl.Block, bs), q) : Nat} -> Nots(ns, q, f, w, n, c)) -> {Sl.Blocks.has(On.On(bs, ns), u, f, w, n, c) == Sl.Blocks.has(bs, u, f, w, n, c) : Bool}:
  match bs u:
    case Nil{} +u0:
      Equal.trans(Bool, Sl.Blocks.has(ns, u0, f, w, n, c), False{}, Sl.Blocks.has(Nil{}, u0, f, w, n, c), k(u0)({==}), Equal.sym(Bool, Sl.Blocks.has(Nil{}, u0, f, w, n, c), False{}, nil.has(u0, f, w, n, c)))
    case Con{+b, +rest} 0n:
      {==}
    case Con{+b, +rest} 1n+(+p):
      has.on(rest, ns, p, f, w, n, c, +q => +e => k(q)(Equal.cong(Nat, Nat, z => 1n+z, p, Nat.add(List.length(&2, Fl.Block, rest), q), e)))

# The premises
# ------------

# the home h has less than 2^20 blocks
def Few(+bs: Bs()) -> Data:
  Gc.Le(1n+List.length(&2, Fl.Block, bs), Bf.Big())

def le.both(a: Nat, b: Nat, +q: Nat, +l: Gc.Le(a, b)) -> Gc.Le(Nat.add(a, q), Nat.add(b, q)):
  match a b:
    case 0n +b0:
      K.le.right(b0, q)
    case 1n+(+m) 0n:
      K.ff(Gc.Le(1n+Nat.add(m, q), q), l)
    case 1n+(+m) 1n+(+n):
      le.both(m, n, q, l)

def few.at(+m: Nat, +q: Nat, +u: Nat, +l: Gc.Le(1n+m, Bf.Big()), +e: {u == Nat.add(m, q) : Nat}) -> Gc.Le(1n+u, Nat.add(Nat.add(Bf.Big(), 0n), q)):
  %Equal.sym(Nat, u, Nat.add(m, q), e) : Gc.Le(1n+_, Nat.add(Nat.add(Bf.Big(), 0n), q))
  %Equal.sym(Nat, Nat.add(Bf.Big(), 0n), Bf.Big(), K.add.zero(Bf.Big())) : Gc.Le(1n+Nat.add(m, q), Nat.add(_, q))
  le.both(1n+m, Bf.Big(), q, l)

def has.same(+bs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +u: Nat, +w: Fl.Way, +n: Nat, +c: Fl.Code, +o: F.T(Fs.Blocks.are_of(bs, h, 0n)), +r: Lb.Own(h), +l: Few(bs)) -> {Sl.Blocks.has(On.On(bs, Gb.Blocks.early(bs, t)), u, Nt.Home.fn(h, u), w, n, c) == Sl.Blocks.has(bs, u, Nt.Home.fn(h, u), w, n, c) : Bool}:
  has.on(bs, Gb.Blocks.early(bs, t), u, Nt.Home.fn(h, u), w, n, c, +q => +e => news.nots(bs, t, h, 0n, q, u, w, n, c, o, r, few.at(List.length(&2, Fl.Block, bs), q, u, l, e)))

def is.new(+f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +u: Nat, +v: Nat, +h: Nt.Home, +xs: Bs(), +ys: Bs(), +a: {Sl.Blocks.has(xs, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Sl.Loc(0n)], Fl.Code.jump{f, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}) == Sl.Blocks.has(ys, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Sl.Loc(0n)], Fl.Code.jump{f, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}) : Bool},
  +b: {Sl.Blocks.has(xs, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}) == Sl.Blocks.has(ys, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}) : Bool}) ->
    {Sl.Walk.is(Sl.Walk.new{u, v}, h, xs, Fl.Block{f, w, n, c}) == Sl.Walk.is(Sl.Walk.new{u, v}, h, ys, Fl.Block{f, w, n, c}) : Bool}:
  +s = Sl.Block.same(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 3n, Sl.Code.new(f, Nt.Home.fn(h, u)))
  +x1 = Sl.Blocks.has(xs, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Sl.Loc(0n)], Fl.Code.jump{f, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}})
  +y1 = Sl.Blocks.has(ys, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Sl.Loc(0n)], Fl.Code.jump{f, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}})
  +x2 = Sl.Blocks.has(xs, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}})
  +y2 = Sl.Blocks.has(ys, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}})
  Equal.trans(Bool, s && (x1 && x2), s && (y1 && x2), s && (y1 && y2), Equal.cong(Bool, Bool, z => s && (z && x2), x1, y1, a), Equal.cong(Bool, Bool, z => s && (y1 && z), x2, y2, b))

# LEMMA: a block is Array.new in the home with the new blocks when it is so in the old one
def alike(b: Fl.Block, +bs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +u: Nat, +v: Nat, +o: F.T(Fs.Blocks.are_of(bs, h, 0n)), +r: Lb.Own(h), +l: Few(bs)) -> {Sl.Walk.is(Sl.Walk.new{u, v}, h, On.On(bs, Gb.Blocks.early(bs, t)), b) == Sl.Walk.is(Sl.Walk.new{u, v}, h, bs, b) : Bool}:
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      is.new(f, w, n, c, u, v, h, On.On(bs, Gb.Blocks.early(bs, t)), bs, has.same(bs, t, h, u, Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Sl.Loc(0n)], Fl.Code.jump{f, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}, o, r, l),
        has.same(bs, t, h, v, Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}, o, r, l))

# Nobody jumps to a new name
# --------------------------

def May() -> Data:
  Maybe<&2, Fl.Block>

# if g is the home h, it has so few
def Near(+bs: Bs(), +g: Nt.Home, +h: Nt.Home) -> Data:
  Gc.Alt({Nt.Home.is_eq(h, g) == False{} : Bool}, Few(bs))

def Nears(ps: List<&2, Fs.Part>, +h: Nt.Home) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Fs.Part{+g, +bs}, rest}:
      K.P2(Near(bs, g, h), Nears(rest, h))

def New(+h: Nt.Home, +i: Nat) -> Nt.Fn:
  Nt.Home.fn(h, Nat.add(Bf.Big(), i))

def few.le(+m: Nat, +l: Gc.Le(1n+m, Bf.Big())) -> Gc.Le(Nat.add(0n, m), Bf.Big()):
  K.lt.weak(m, Bf.Big(), K.le.lt(m, Bf.Big(), l))

def part.if(q: Bool, +bs: Bs(), +g: Nt.Home, +h: Nt.Home, +i: Nat, +o: F.T(Fs.Blocks.are_of(bs, g, 0n)), l: Near(bs, g, h), +e: {Nt.Home.is_eq(h, g) == q : Bool}) -> {Fl.Block.find(bs, New(h, i)) == None{} : May()}:
  match q l:
    case True{} Inl{+n}:
      K.ft({Fl.Block.find(bs, New(h, i)) == None{} : May()}, Equal.trans(Bool, True{}, Nt.Home.is_eq(h, g), False{}, Equal.sym(Bool, Nt.Home.is_eq(h, g), True{}, e), n))
    case True{} Inr{+l0}:
      He.big.none(bs, h, 0n, Bf.Big(), i, (%Equal.sym(Nt.Home, h, g, Sam.home.eq(h, g, e)) : F.T(Fs.Blocks.are_of(bs, _, 0n)); o), few.le(List.length(&2, Fl.Block, bs), l0))
    case False{} _:
      Fo.find.none(bs, h, Nat.add(Bf.Big(), i), Fo.apart.of(bs, g, 0n, o, h, (%Equal.sym(Bool, Nt.Home.is_eq(h, g), False{}, e) : F.T(Bool.not(_)); {==})))

def app.none(+xs: Bs(), +ys: Bs(), +f: Nt.Fn, +a: {Fl.Block.find(xs, f) == None{} : May()}, +b: {Fl.Block.find(ys, f) == None{} : May()}) -> {Fl.Block.find(List.append(&2, Fl.Block, xs, ys), f) == None{} : May()}:
  Equal.trans(May(), Fl.Block.find(List.append(&2, Fl.Block, xs, ys), f), Maybe.or(&2, Fl.Block, Fl.Block.find(xs, f), Fl.Block.find(ys, f)), None{}, F.block.app(xs, ys, f),
    Equal.trans(May(), Maybe.or(&2, Fl.Block, Fl.Block.find(xs, f), Fl.Block.find(ys, f)), Fl.Block.find(ys, f), None{}, Fo.or.none(Fl.Block, Fl.Block.find(xs, f), Fl.Block.find(ys, f), a), b))

def parts.none(ps: List<&2, Fs.Part>, +h: Nt.Home, +i: Nat, +n: F.T(Fs.Parts.are_named(ps)), l: Nears(ps, h)) -> {Fl.Block.find(Fs.Parts.blocks(ps), New(h, i)) == None{} : May()}:
  match ps l:
    case Nil{} _:
      {==}
    case Con{Fs.Part{+g, +bs}, +rest} Tuple{a, b}:
      app.none(bs, Fs.Parts.blocks(rest), New(h, i), part.if(Nt.Home.is_eq(h, g), bs, g, h, i, Fo.named.of(g, bs, rest, n), a, {==}), parts.none(rest, h, i, Fo.named.rest(g, bs, rest, n), b))

# what is asked of the program without new blocks
# and of the home whose new blocks are looked at
def Good(+st: Bs(), +ps: List<&2, Fs.Part>, +h: Nt.Home) -> Data:
  K.P2(F.Named(st, ps), K.P2(Nears(ps, h), F.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps})))))

def prog.none(+st: Bs(), +ps: List<&2, Fs.Part>, +h: Nt.Home, +i: Nat, +r: Lb.Own(h), g: Good(st, ps, h)) -> {Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), New(h, i)) == None{} : May()}:
  ((+a, +n), (l, _)) = g
  %Fo.pre.eq(st, ps) : {Fl.Block.find(_, New(h, i)) == None{} : May()}
  app.none(Fo.Pre(st), Fs.Parts.blocks(ps), New(h, i), Fo.find.none(Fo.Pre(st), h, Nat.add(Bf.Big(), i), Fo.apart.app(F.Prog.rt(), st, h, Fo.rt.apart(h, r), Fo.apart.of(st, Nt.Home.rt{}, Fs.Prog.start(), a, h, r))), parts.none(ps, h, i, n, l))

# A new block is never Array.new
# ------------------------------

def ok.at(bs: Bs(), u: Nat, +x: Fl.Block, +all: Bs(), +ok: F.T(Fs.Blocks.are_ok(bs, all)), e: Ws.At(bs, u, x)) -> F.T(Fs.Block.is_ok(x, all)):
  match bs u:
    case Nil{} _:
      K.none.some(Fl.Block, F.T(Fs.Block.is_ok(x, all)), x, e)
    case Con{+b, +rest} 0n:
      %K.some.inj(Fl.Block, b, x, e) : F.T(Fs.Block.is_ok(_, all))
      K.and.l(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), ok)
    case Con{+b, +rest} 1n+p:
      ok.at(rest, p, x, all, K.and.r(Fs.Block.is_ok(b, all), Fs.Blocks.are_ok(rest, all), ok), e)

def is.start(+b: Fl.Block, +f: Nt.Fn, +h: Nt.Home, +u: Nat, +v: Nat, +e: {b == Ws.Start(Ws.New{h, f, u, v}) : Fl.Block}) -> {F.Name.of(b) == f : Nt.Fn}:
  Equal.cong(Fl.Block, Nt.Fn, x => F.Name.of(x), b, Ws.Start(Ws.New{h, f, u, v}), e)

def no.frame(+bs: Bs(), +all: Bs(), +f: Nt.Fn, +h: Nt.Home, +u: Nat, +v: Nat, +ok: F.T(Fs.Blocks.are_ok(bs, all)), +e: Ws.At(bs, u, Ws.First(Ws.New{h, f, u, v})), +no: {Fl.Block.find(all, f) == None{} : May()}) -> Empty:
  +x = Ws.First(Ws.New{h, f, u, v})
  +j = {K.and.r(Fl.Block.fits(x, Fs.Room.most()), Fs.Block.jumps(x, all), ok.at(bs, u, x, all, ok, e)) : F.T(Fs.Block.takes(Fl.Block.find(all, f), 3n))}
  K.ff(Empty, (%no : F.T(Fs.Block.takes(_, 3n)); j))

def new.has(+bs: Bs(), +all: Bs(), +h: Nt.Home, +i: Nat, +b: Fl.Block, +ok: F.T(Fs.Blocks.are_ok(bs, all)), +a: F.T(Fl.Block.is_at(b, New(h, i))), +no: {Fl.Block.find(all, New(h, i)) == None{} : May()}, w: Ws.Is.new(h, bs, b)) -> Empty:
  (+f, w1) = w
  (+u, w2) = w1
  (+v, w3) = w2
  ((+at, _), +eb) = w3
  +n = {Equal.trans(Nt.Fn, New(h, i), F.Name.of(b), f, Equal.sym(Nt.Fn, F.Name.of(b), New(h, i), F.at.name(b, New(h, i), a)), is.start(b, f, h, u, v, eb)) : {New(h, i) == f : Nt.Fn}}
  no.frame(bs, all, f, h, u, v, ok, at, (%n : {Fl.Block.find(all, _) == None{} : May()}; no))

def new.if(q: Bool, +bs: Bs(), +all: Bs(), +h: Nt.Home, +i: Nat, +b: Fl.Block, +u: Nat, +v: Nat, +ok: F.T(Fs.Blocks.are_ok(bs, all)), +a: F.T(Fl.Block.is_at(b, New(h, i))), +no: {Fl.Block.find(all, New(h, i)) == None{} : May()}, +e: {Sl.Walk.is(Sl.Walk.new{u, v}, h, bs, b) == q : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, new.has(bs, all, h, i, b, ok, a, no, Ws.new.is(b, h, bs, u, v, e)))

# The functions
# -------------

def Fun(+h: Nt.Home, +all: Bs(), +b: Fl.Block) -> Nt.Fun:
  Sl.Fun.walk(Sl.Walk.of(h, all, b), b)

def walk.app(xs: Bs(), +ys: Bs(), +h: Nt.Home, +all: Bs()) -> {Sl.Funs.walk(On.On(xs, ys), h, all) == List.append(&2, Nt.Fun, Sl.Funs.walk(xs, h, all), Sl.Funs.walk(ys, h, all)) : List<&2, Nt.Fun>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(List<&2, Nt.Fun>, List<&2, Nt.Fun>, z => Con{Fun(h, all, b), z}, Sl.Funs.walk(On.On(rest, ys), h, all), List.append(&2, Nt.Fun, Sl.Funs.walk(rest, h, all), Sl.Funs.walk(ys, h, all)), walk.app(rest, ys, h, all))

def each.app(xs: Bs(), +ys: Bs()) -> {Sl.Blocks.each(On.On(xs, ys)) == List.append(&2, Nt.Fun, Sl.Blocks.each(xs), Sl.Blocks.each(ys)) : List<&2, Nt.Fun>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(List<&2, Nt.Fun>, List<&2, Nt.Fun>, z => Con{Sl.Block.fun(b), z}, Sl.Blocks.each(On.On(rest, ys)), List.append(&2, Nt.Fun, Sl.Blocks.each(rest), Sl.Blocks.each(ys)), each.app(rest, ys))

def olds(xs: Bs(), +bs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +o: F.T(Fs.Blocks.are_of(bs, h, 0n)), +r: Lb.Own(h), +l: Few(bs)) -> {Sl.Funs.walk(xs, h, On.On(bs, Gb.Blocks.early(bs, t))) == Sl.Funs.walk(xs, h, bs) : List<&2, Nt.Fun>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +all = On.On(bs, Gb.Blocks.early(bs, t))
      %Equal.sym(Nt.Fun, Fun(h, all, b), Fun(h, bs, b), walk.same(b, h, all, bs, +u => +v => alike(b, bs, t, h, u, v, o, r, l))) : {Con{_, Sl.Funs.walk(rest, h, all)} == Con{Fun(h, bs, b), Sl.Funs.walk(rest, h, bs)} : List<&2, Nt.Fun>}
      Equal.cong(List<&2, Nt.Fun>, List<&2, Nt.Fun>, z => Con{Fun(h, bs, b), z}, Sl.Funs.walk(rest, h, all), Sl.Funs.walk(rest, h, bs), olds(rest, bs, t, h, o, r, l))

def add.plain(e: Gb.Early, +x: Fl.Block, +t: Gb.Hoists(), +ns: Bs(), +h: Nt.Home, +all: Bs(), a: {Fun(h, all, Gb.Block.hoist(x, t)) == Sl.Block.fun(Gb.Block.hoist(x, t)) : Nt.Fun}, k: {Sl.Funs.walk(ns, h, all) == Sl.Blocks.each(ns) : List<&2, Nt.Fun>}) -> {Sl.Funs.walk(Gb.Blocks.add(e, x, t, ns), h, all) == Sl.Blocks.each(Gb.Blocks.add(e, x, t, ns)) : List<&2, Nt.Fun>}:
  match e:
    case Gb.Early.none{}:
      k
    case Gb.Early.frame{}:
      %Equal.sym(Nt.Fun, Fun(h, all, Gb.Block.hoist(x, t)), Sl.Block.fun(Gb.Block.hoist(x, t)), a) : {Con{_, Sl.Funs.walk(ns, h, all)} == Con{Sl.Block.fun(Gb.Block.hoist(x, t)), Sl.Blocks.each(ns)} : List<&2, Nt.Fun>}
      Equal.cong(List<&2, Nt.Fun>, List<&2, Nt.Fun>, z => Con{Sl.Block.fun(Gb.Block.hoist(x, t)), z}, Sl.Funs.walk(ns, h, all), Sl.Blocks.each(ns), k)
    case Gb.Early.block{}:
      %Equal.sym(Nt.Fun, Fun(h, all, Gb.Block.hoist(x, t)), Sl.Block.fun(Gb.Block.hoist(x, t)), a) : {Con{_, Sl.Funs.walk(ns, h, all)} == Con{Sl.Block.fun(Gb.Block.hoist(x, t)), Sl.Blocks.each(ns)} : List<&2, Nt.Fun>}
      Equal.cong(List<&2, Nt.Fun>, List<&2, Nt.Fun>, z => Con{Sl.Block.fun(Gb.Block.hoist(x, t)), z}, Sl.Funs.walk(ns, h, all), Sl.Blocks.each(ns), k)

def new.none(+x: Fl.Block, +i: Nat, +bs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +u: Nat, +v: Nat, +st: Bs(), +ps: List<&2, Fs.Part>, +o: F.T(Fs.Blocks.are_of(bs, h, 0n)), +r: Lb.Own(h), +l: Few(bs), +g: Good(st, ps, h), +ok: F.T(Fs.Blocks.are_ok(bs, Fs.Prog.blocks(Fs.Prog{st, ps}))),
  +a: F.T(Fl.Block.is_at(x, Nt.Home.fn(h, i)))) -> {Sl.Walk.is(Sl.Walk.new{u, v}, h, On.On(bs, Gb.Blocks.early(bs, t)), Gb.Block.hoist(x, t)) == False{} : Bool}:
  +b = Gb.Block.hoist(x, t)
  Equal.trans(Bool, Sl.Walk.is(Sl.Walk.new{u, v}, h, On.On(bs, Gb.Blocks.early(bs, t)), b), Sl.Walk.is(Sl.Walk.new{u, v}, h, bs, b), False{}, alike(b, bs, t, h, u, v, o, r, l),
    new.if(Sl.Walk.is(Sl.Walk.new{u, v}, h, bs, b), bs, Fs.Prog.blocks(Fs.Prog{st, ps}), h, i, b, u, v, ok, Lb.new.at(x, t, h, i, a, r), prog.none(st, ps, h, i, r, g), {==}))

def news(cs: Bs(), +i: Nat, +bs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +st: Bs(), +ps: List<&2, Fs.Part>, +c: F.T(Fs.Blocks.are_of(cs, h, i)), +o: F.T(Fs.Blocks.are_of(bs, h, 0n)), +r: Lb.Own(h), +l: Few(bs), +g: Good(st, ps, h), +ok: F.T(Fs.Blocks.are_ok(bs, Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  {Sl.Funs.walk(Gb.Blocks.early(cs, t), h, On.On(bs, Gb.Blocks.early(bs, t))) == Sl.Blocks.each(Gb.Blocks.early(cs, t)) : List<&2, Nt.Fun>}:
  match cs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +all = On.On(bs, Gb.Blocks.early(bs, t))
      +one = Fl.Block.is_at(x, Nt.Home.fn(h, i))
      +two = Fs.Blocks.are_of(rest, h, 1n+i)
      +a = K.and.l(one, two, c)
      add.plain(Gb.Block.early(x, t), x, t, Gb.Blocks.early(rest, t), h, all, walk.plain(Gb.Block.hoist(x, t), h, all, +u => +v => new.none(x, i, bs, t, h, u, v, st, ps, o, r, l, g, ok, a)), news(rest, 1n+i, bs, t, h, st, ps, K.and.r(one, two, c), o, r, l, g, ok))

# The selection
# -------------

def Both(+bs: Bs(), +t: Gb.Hoists()) -> Bs():
  On.On(bs, Gb.Blocks.early(bs, t))

def open.side(s: Nt.Side, n: Nat, +k: List<&2, Word(8n)>, +u: Nat, +w: Fl.Way, +d: Fl.Code, +c: Fl.Block, +r: Bs(), +q: Bs()) ->
  {Sl.Blocks.are_open(Con{Fl.Block{Nt.Fn.def{s, k, u}, w, n, d}, Con{c, r}}) == Sl.Blocks.are_open(Con{Fl.Block{Nt.Fn.def{s, k, u}, w, n, d}, Con{c, q}}) : Bool}:
  match s n:
    case Nt.Side.call{} 0n:
      {==}
    case Nt.Side.call{} 1n+(+m):
      {==}
    case Nt.Side.value{} 0n:
      {==}
    case Nt.Side.value{} 1n+(+m):
      {==}
    case Nt.Side.tree{} 0n:
      {==}
    case Nt.Side.tree{} 1n+(+m):
      {==}

def open.name(f: Nt.Fn, +n: Nat, +w: Fl.Way, +d: Fl.Code, +c: Fl.Block, +r: Bs(), +q: Bs()) -> {Sl.Blocks.are_open(Con{Fl.Block{f, w, n, d}, Con{c, r}}) == Sl.Blocks.are_open(Con{Fl.Block{f, w, n, d}, Con{c, q}}) : Bool}:
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      open.side(s, n, k, u, w, d, c, r, q)
    case Nt.Fn.rt{+u}:
      {==}

def open.same(b: Fl.Block, +c: Fl.Block, +r: Bs(), +q: Bs()) -> {Sl.Blocks.are_open(Con{b, Con{c, r}}) == Sl.Blocks.are_open(Con{b, Con{c, q}}) : Bool}:
  match b:
    case Fl.Block{+f, +w, +n, +d}:
      open.name(f, n, w, d, c, r, q)

def one.side(s: Nt.Side, n: Nat, +k: List<&2, Word(8n)>, +u: Nat, +w: Fl.Way, +d: Fl.Code) -> {Sl.Blocks.are_open([Fl.Block{Nt.Fn.def{s, k, u}, w, n, d}]) == False{} : Bool}:
  match s n:
    case Nt.Side.call{} 0n:
      {==}
    case Nt.Side.call{} 1n+(+m):
      {==}
    case Nt.Side.value{} 0n:
      {==}
    case Nt.Side.value{} 1n+(+m):
      {==}
    case Nt.Side.tree{} 0n:
      {==}
    case Nt.Side.tree{} 1n+(+m):
      {==}

def one.name(f: Nt.Fn, +n: Nat, +w: Fl.Way, +d: Fl.Code) -> {Sl.Blocks.are_open([Fl.Block{f, w, n, d}]) == False{} : Bool}:
  match f:
    case Nt.Fn.def{+s, +k, +u}:
      one.side(s, n, k, u, w, d)
    case Nt.Fn.rt{+u}:
      {==}

def open.one(b: Fl.Block) -> {Sl.Blocks.are_open([b]) == False{} : Bool}:
  match b:
    case Fl.Block{+f, +w, +n, +d}:
      one.name(f, n, w, d)

# the walk over all of them
def walked(+bs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +st: Bs(), +ps: List<&2, Fs.Part>, +o: F.T(Fs.Blocks.are_of(bs, h, 0n)), +r: Lb.Own(h), +l: Few(bs), +g: Good(st, ps, h), +ok: F.T(Fs.Blocks.are_ok(bs, Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  {Sl.Funs.walk(Both(bs, t), h, Both(bs, t)) == List.append(&2, Nt.Fun, Sl.Funs.walk(bs, h, bs), Sl.Blocks.each(Gb.Blocks.early(bs, t))) : List<&2, Nt.Fun>}:
  +ns = Gb.Blocks.early(bs, t)
  +all = Both(bs, t)
  Equal.trans(List<&2, Nt.Fun>, Sl.Funs.walk(all, h, all), List.append(&2, Nt.Fun, Sl.Funs.walk(bs, h, all), Sl.Funs.walk(ns, h, all)), List.append(&2, Nt.Fun, Sl.Funs.walk(bs, h, bs), Sl.Blocks.each(ns)), walk.app(bs, ns, h, all),
    (%Equal.sym(List<&2, Nt.Fun>, Sl.Funs.walk(bs, h, all), Sl.Funs.walk(bs, h, bs), olds(bs, bs, t, h, o, r, l)) : {List.append(&2, Nt.Fun, _, Sl.Funs.walk(ns, h, all)) == List.append(&2, Nt.Fun, Sl.Funs.walk(bs, h, bs), Sl.Blocks.each(ns)) : List<&2, Nt.Fun>};
     %Equal.sym(List<&2, Nt.Fun>, Sl.Funs.walk(ns, h, all), Sl.Blocks.each(ns), news(bs, 0n, bs, t, h, st, ps, o, o, r, l, g, ok)) : {List.append(&2, Nt.Fun, Sl.Funs.walk(bs, h, bs), _) == List.append(&2, Nt.Fun, Sl.Funs.walk(bs, h, bs), Sl.Blocks.each(ns)) : List<&2, Nt.Fun>};
     {==}))

# one block alone is not Array.new: the start is no frame
def Block.is_run(b: Fl.Block) -> Bool:
  match b:
    case Fl.Block{_, Fl.Way.run{}, _, _}:
      True{}
    case _:
      False{}

def way.start(+f: Nt.Fn, +h: Nt.Home, +u: Nat, +v: Nat) -> {Block.is_run(Ws.Start(Ws.New{h, f, u, v})) == True{} : Bool}:
  {==}

def way.first(+f: Nt.Fn, +h: Nt.Home, +u: Nat, +v: Nat) -> {Block.is_run(Ws.First(Ws.New{h, f, u, v})) == False{} : Bool}:
  {==}

def only.at(u: Nat, +b: Fl.Block, +x: Fl.Block, e: Ws.At([b], u, x)) -> {b == x : Fl.Block}:
  match u:
    case 0n:
      K.some.inj(Fl.Block, b, x, e)
    case 1n+_:
      K.none.some(Fl.Block, {b == x : Fl.Block}, x, e)

def only.new(+b: Fl.Block, +h: Nt.Home, w: Ws.Is.new(h, [b], b)) -> Empty:
  (+f, w1) = w
  (+u, w2) = w1
  (+v, w3) = w2
  ((at, _), +eb) = w3
  +n = {Ws.New{h, f, u, v} : Ws.New}
  +e = {only.at(u, b, Ws.First(n), at) : {b == Ws.First(n) : Fl.Block}}
  K.ff(Empty, Equal.trans(Bool, False{}, Block.is_run(b), True{}, Equal.sym(Bool, Block.is_run(b), False{}, Equal.trans(Bool, Block.is_run(b), Block.is_run(Ws.First(n)), False{}, Equal.cong(Fl.Block, Bool, z => Block.is_run(z), b, Ws.First(n), e), way.first(f, h, u, v))),
    Equal.trans(Bool, Block.is_run(b), Block.is_run(Ws.Start(n)), True{}, Equal.cong(Fl.Block, Bool, z => Block.is_run(z), b, Ws.Start(n), eb), way.start(f, h, u, v))))

def only.if(q: Bool, +b: Fl.Block, +h: Nt.Home, +u: Nat, +v: Nat, +e: {Sl.Walk.is(Sl.Walk.new{u, v}, h, [b], b) == q : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, only.new(b, h, Ws.new.is(b, h, [b], u, v, e)))

def only(+b: Fl.Block, +h: Nt.Home) -> {Sl.Funs.walk([b], h, [b]) == Sl.Blocks.each([b]) : List<&2, Nt.Fun>}:
  Equal.cong(Nt.Fun, List<&2, Nt.Fun>, z => Con{z, Nil{}}, Fun(h, [b], b), Sl.Block.fun(b), walk.plain(b, h, [b], +u => +v => only.if(Sl.Walk.is(Sl.Walk.new{u, v}, h, [b], b), b, h, u, v, {==})))

# either way of the selection gives them
def either(q: Bool, +all: Bs(), +h: Nt.Home, +out: List<&2, Nt.Fun>, +e: {Sl.Blocks.home(all) == h : Nt.Home}, a: {Sl.Funs.walk(all, h, all) == out : List<&2, Nt.Fun>}, b: {Sl.Blocks.each(all) == out : List<&2, Nt.Fun>}) -> {Sl.Funs.if(q, all) == out : List<&2, Nt.Fun>}:
  match q:
    case True{}:
      %Equal.sym(Nt.Home, Sl.Blocks.home(all), h, e) : {Sl.Funs.walk(all, _, all) == out : List<&2, Nt.Fun>}
      a
    case False{}:
      b

# both ways, the same one before and after
def alike.if(q: Bool, +bs: Bs(), +ns: Bs(), +h: Nt.Home, +e: {Sl.Blocks.home(On.On(bs, ns)) == h : Nt.Home}, +e2: {Sl.Blocks.home(bs) == h : Nt.Home}, a: {Sl.Funs.walk(On.On(bs, ns), h, On.On(bs, ns)) == List.append(&2, Nt.Fun, Sl.Funs.walk(bs, h, bs), Sl.Blocks.each(ns)) : List<&2, Nt.Fun>}) ->
  {Sl.Funs.if(q, On.On(bs, ns)) == List.append(&2, Nt.Fun, Sl.Funs.if(q, bs), Sl.Blocks.each(ns)) : List<&2, Nt.Fun>}:
  match q:
    case True{}:
      %Equal.sym(Nt.Home, Sl.Blocks.home(On.On(bs, ns)), h, e) : {Sl.Funs.walk(On.On(bs, ns), _, On.On(bs, ns)) == List.append(&2, Nt.Fun, Sl.Funs.walk(bs, Sl.Blocks.home(bs), bs), Sl.Blocks.each(ns)) : List<&2, Nt.Fun>}
      %Equal.sym(Nt.Home, Sl.Blocks.home(bs), h, e2) : {Sl.Funs.walk(On.On(bs, ns), h, On.On(bs, ns)) == List.append(&2, Nt.Fun, Sl.Funs.walk(bs, _, bs), Sl.Blocks.each(ns)) : List<&2, Nt.Fun>}
      a
    case False{}:
      each.app(bs, ns)

# LEMMA
def home(bs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +st: Bs(), +ps: List<&2, Fs.Part>, +o: F.T(Fs.Blocks.are_of(bs, h, 0n)), +r: Lb.Own(h), +l: Few(bs), +g: Good(st, ps, h), +ok: F.T(Fs.Blocks.are_ok(bs, Fs.Prog.blocks(Fs.Prog{st, ps})))) ->
  {Sl.Blocks.sel(Both(bs, t)) == List.append(&2, Nt.Fun, Sl.Blocks.sel(bs), Sl.Blocks.each(Gb.Blocks.early(bs, t))) : List<&2, Nt.Fun>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, Nil{}}:
      +ns = Gb.Blocks.early([b], t)
      +w = {walked([b], t, h, st, ps, o, r, l, g, ok) : {Sl.Funs.walk(Con{b, ns}, h, Con{b, ns}) == List.append(&2, Nt.Fun, Sl.Funs.walk([b], h, [b]), Sl.Blocks.each(ns)) : List<&2, Nt.Fun>}}
      %Equal.sym(Bool, Sl.Blocks.are_open([b]), False{}, open.one(b)) : {Sl.Funs.if(Sl.Blocks.are_open(Con{b, ns}), Con{b, ns}) == List.append(&2, Nt.Fun, Sl.Funs.if(_, [b]), Sl.Blocks.each(ns)) : List<&2, Nt.Fun>}
      either(Sl.Blocks.are_open(Con{b, ns}), Con{b, ns}, h, Con{Sl.Block.fun(b), Sl.Blocks.each(ns)}, Fo.home.of(b, ns, h, 0n, K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, 0n)), True{}, o)),
        (%only(b, h) : {Sl.Funs.walk(Con{b, ns}, h, Con{b, ns}) == List.append(&2, Nt.Fun, _, Sl.Blocks.each(ns)) : List<&2, Nt.Fun>}; w), {==})
    case Con{+b, Con{+c, +rest}}:
      +xs = {Con{b, Con{c, rest}} : Bs()}
      +ns = Gb.Blocks.early(xs, t)
      +a = K.and.l(Fl.Block.is_at(b, Nt.Home.fn(h, 0n)), Fs.Blocks.are_of(Con{c, rest}, h, 1n), o)
      %open.same(b, c, On.On(rest, ns), rest) : {Sl.Funs.if(Sl.Blocks.are_open(On.On(xs, ns)), On.On(xs, ns)) == List.append(&2, Nt.Fun, Sl.Funs.if(_, xs), Sl.Blocks.each(ns)) : List<&2, Nt.Fun>}
      alike.if(Sl.Blocks.are_open(On.On(xs, ns)), xs, ns, h, Fo.home.of(b, On.On(Con{c, rest}, ns), h, 0n, a), Fo.home.of(b, Con{c, rest}, h, 0n, a), walked(xs, t, h, st, ps, o, r, l, g, ok))
