# LAW: the mark of Rt.slide, for the link (Slide.law of lanes_bulk_fn.bend)
# =========================================================================
#
# What holds between two turns (Mid): the lane is at a place of the slide of lanes_slides.bend, with the state of the link of lanes_slide_state.bend there, and the two words of the slice that a scan uses are 0. A right heap (Slide.right of
# bulk_mark.bend) gives the first place. How much is left is how many words there are to move.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/puts.bend as Pu
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/slide_means.bend as Sm
import ../../Link/proofs/slide_word.bend as Sw
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn_spec.bend as Ts
import ./lanes_scans.bend as Sc
import ./lanes_scan_fit.bend as Sf
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../../../Compiler/Runtime/proofs/lane_slide.bend as Lsl
import ../../../../Compiler/Runtime/proofs/gc_slide.bend as Gsl
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/host/low.bend as Lo
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/slide_spec.bend as Sls
import ../../Link/proofs/slide_code.bend as Slc
import ../../Link/proofs/turn.bend as Tt
import ../../Link/proofs/turn_mem.bend as Tm
import ./lanes_scan_state.bend as Sst
import ./lanes_slides.bend as Sd
import ./lanes_slide_fit.bend as Sdf
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Gst
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Link/proofs/lane_start.bend as Lst
import ../../Link/proofs/scan_spec.bend as Sp
import ../../Link/proofs/turn_next.bend as Tn
import ../../Machine/proofs/stores.bend as Sto
import ./lanes_steps.bend as T
import ./lanes_jumps.bend as J
import ./lanes_watch.bend as Wa
import ./lanes_bulk_fn.bend as Bf
import ./lanes_slide_state.bend as Ssl

# The words of Native
# -------------------

def adr.of(w: Nt.Wd, +l: Li.Le(1n, Bm.Adr(w))) -> {w == Nt.Wd.adr{Bm.Adr(w)} : Nt.Wd}:
  match w:
    case Nt.Wd.adr{a}:
      {==}
    case Nt.Wd.ptr{+za1, +za2, +za3, +za4}:
      K.ff({Nt.Wd.ptr{za1, za2, za3, za4} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.ctor{+za1}:
      K.ff({Nt.Wd.ctor{za1} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.odd{+za1}:
      K.ff({Nt.Wd.odd{za1} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.lab{+za1}:
      K.ff({Nt.Wd.lab{za1} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.rfl{}:
      K.ff({Nt.Wd.rfl{} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.opq{}:
      K.ff({Nt.Wd.opq{} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.nil{}:
      K.ff({Nt.Wd.nil{} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.nat{+za1}:
      K.ff({Nt.Wd.nat{za1} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.word{+za1, +za2}:
      K.ff({Nt.Wd.word{za1, za2} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.u32{+za1}:
      K.ff({Nt.Wd.u32{za1} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.fun{+za1}:
      K.ff({Nt.Wd.fun{za1} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.exp{+za1}:
      K.ff({Nt.Wd.exp{za1} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.none{}:
      K.ff({Nt.Wd.none{} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.hdr{+za1, +za2}:
      K.ff({Nt.Wd.hdr{za1, za2} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.fwd{+za1}:
      K.ff({Nt.Wd.fwd{za1} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.num{+za1}:
      K.ff({Nt.Wd.num{za1} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.arr{+za1, +za2, +za3, +za4}:
      K.ff({Nt.Wd.arr{za1, za2, za3, za4} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.flat{+za1, +za2}:
      K.ff({Nt.Wd.flat{za1, za2} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.slot{+za1, +za2}:
      K.ff({Nt.Wd.slot{za1, za2} == Nt.Wd.adr{0n} : Nt.Wd}, l)
    case Nt.Wd.raw{+za1}:
      K.ff({Nt.Wd.raw{za1} == Nt.Wd.adr{0n} : Nt.Wd}, l)

# a register with an address
def Reg(+gs: Ss.Ws(), +k: Nat) -> Data:
  Gc.And({List.get(&2, Nt.Wd, gs, k) == Some{Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, k))}} : Maybe<&2, Nt.Wd>}, {Nt.Wds.set(gs, k, Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, k))}) == gs : Ss.Ws()})

def reg.next(+w: Nt.Wd, +rest: Ss.Ws(), +p: Nat, h: Reg(rest, p)) -> Reg(Con{w, rest}, 1n+p):
  (+a, +b) = h
  (a, Equal.cong(Ss.Ws(), Ss.Ws(), z => Con{w, z}, Nt.Wds.set(rest, p, Nt.Wd.adr{Bm.Adr(Nt.Mem.get(rest, p))}), rest, b))

def reg.of(gs: Ss.Ws(), k: Nat, +l: Li.Le(1n, Bm.Adr(Nt.Mem.get(gs, k)))) -> Reg(gs, k):
  match gs k:
    case Nil{} +k0:
      K.ff(Reg(Nil{}, k0), l)
    case Con{+w, +rest} 0n:
      +e = adr.of(w, l)
      (Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, z => Some{z}, w, Nt.Wd.adr{Bm.Adr(w)}, e), Equal.cong(Nt.Wd, Ss.Ws(), z => Con{z, rest}, Nt.Wd.adr{Bm.Adr(w)}, w, Equal.sym(Nt.Wd, w, Nt.Wd.adr{Bm.Adr(w)}, e)))
    case Con{+w, +rest} 1n++p:
      reg.next(w, rest, p, reg.of(rest, p, l))

# The entry
# ---------

# the words of the function are two addresses
def Shape(+us: Ss.Ws(), +s: Nt.State, +e: Bm.Entry) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Nat, j => Gc.And({us == [Nt.Wd.adr{i}, Nt.Wd.adr{j}] : Ss.Ws()}, {Bm.Slide.at(i, j, s) == Some{e} : Maybe<&2, Bm.Entry>})))

def shape.none(+us: Ss.Ws(), +s: Nt.State, +e: Bm.Entry, h: {None{} == Some{e} : Maybe<&2, Bm.Entry>}) -> Shape(us, s, e):
  K.none.some(Bm.Entry, Shape(us, s, e), e, h)

def shape.end(+i: Nat, +j: Nat, rest: Ss.Ws(), +s: Nt.State, +e: Bm.Entry, h: {Bm.Slide.entry(Con{Nt.Wd.adr{i}, Con{Nt.Wd.adr{j}, rest}}, s) == Some{e} : Maybe<&2, Bm.Entry>}) -> Shape(Con{Nt.Wd.adr{i}, Con{Nt.Wd.adr{j}, rest}}, s, e):
  match rest:
    case Nil{}:
      (i, (j, ({==}, h)))
    case Con{+w, +more}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.adr{j}, Con{w, more}}}, s, e, h)

def shape.two(+i: Nat, w: Nt.Wd, +rest: Ss.Ws(), +s: Nt.State, +e: Bm.Entry, h: {Bm.Slide.entry(Con{Nt.Wd.adr{i}, Con{w, rest}}, s) == Some{e} : Maybe<&2, Bm.Entry>}) -> Shape(Con{Nt.Wd.adr{i}, Con{w, rest}}, s, e):
  match w:
    case Nt.Wd.adr{+j}:
      shape.end(i, j, rest, s, e, h)
    case Nt.Wd.ptr{+zb1, +zb2, +zb3, +zb4}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.ptr{zb1, zb2, zb3, zb4}, rest}}, s, e, h)
    case Nt.Wd.ctor{+zb1}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.ctor{zb1}, rest}}, s, e, h)
    case Nt.Wd.odd{+zb1}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.odd{zb1}, rest}}, s, e, h)
    case Nt.Wd.lab{+zb1}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.lab{zb1}, rest}}, s, e, h)
    case Nt.Wd.rfl{}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.rfl{}, rest}}, s, e, h)
    case Nt.Wd.opq{}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.opq{}, rest}}, s, e, h)
    case Nt.Wd.nil{}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.nil{}, rest}}, s, e, h)
    case Nt.Wd.nat{+zb1}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.nat{zb1}, rest}}, s, e, h)
    case Nt.Wd.word{+zb1, +zb2}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.word{zb1, zb2}, rest}}, s, e, h)
    case Nt.Wd.u32{+zb1}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.u32{zb1}, rest}}, s, e, h)
    case Nt.Wd.fun{+zb1}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.fun{zb1}, rest}}, s, e, h)
    case Nt.Wd.exp{+zb1}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.exp{zb1}, rest}}, s, e, h)
    case Nt.Wd.none{}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.none{}, rest}}, s, e, h)
    case Nt.Wd.hdr{+zb1, +zb2}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.hdr{zb1, zb2}, rest}}, s, e, h)
    case Nt.Wd.fwd{+zb1}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.fwd{zb1}, rest}}, s, e, h)
    case Nt.Wd.num{+zb1}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.num{zb1}, rest}}, s, e, h)
    case Nt.Wd.arr{+zb1, +zb2, +zb3, +zb4}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.arr{zb1, zb2, zb3, zb4}, rest}}, s, e, h)
    case Nt.Wd.flat{+zb1, +zb2}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.flat{zb1, zb2}, rest}}, s, e, h)
    case Nt.Wd.slot{+zb1, +zb2}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.slot{zb1, zb2}, rest}}, s, e, h)
    case Nt.Wd.raw{+zb1}:
      shape.none(Con{Nt.Wd.adr{i}, Con{Nt.Wd.raw{zb1}, rest}}, s, e, h)

def shape.one(+i: Nat, rest: Ss.Ws(), +s: Nt.State, +e: Bm.Entry, h: {Bm.Slide.entry(Con{Nt.Wd.adr{i}, rest}, s) == Some{e} : Maybe<&2, Bm.Entry>}) -> Shape(Con{Nt.Wd.adr{i}, rest}, s, e):
  match rest:
    case Nil{}:
      shape.none([Nt.Wd.adr{i}], s, e, h)
    case Con{+w, +more}:
      shape.two(i, w, more, s, e, h)

def shape.con(w: Nt.Wd, +rest: Ss.Ws(), +s: Nt.State, +e: Bm.Entry, h: {Bm.Slide.entry(Con{w, rest}, s) == Some{e} : Maybe<&2, Bm.Entry>}) -> Shape(Con{w, rest}, s, e):
  match w:
    case Nt.Wd.adr{+i}:
      shape.one(i, rest, s, e, h)
    case Nt.Wd.ptr{+zc1, +zc2, +zc3, +zc4}:
      shape.none(Con{Nt.Wd.ptr{zc1, zc2, zc3, zc4}, rest}, s, e, h)
    case Nt.Wd.ctor{+zc1}:
      shape.none(Con{Nt.Wd.ctor{zc1}, rest}, s, e, h)
    case Nt.Wd.odd{+zc1}:
      shape.none(Con{Nt.Wd.odd{zc1}, rest}, s, e, h)
    case Nt.Wd.lab{+zc1}:
      shape.none(Con{Nt.Wd.lab{zc1}, rest}, s, e, h)
    case Nt.Wd.rfl{}:
      shape.none(Con{Nt.Wd.rfl{}, rest}, s, e, h)
    case Nt.Wd.opq{}:
      shape.none(Con{Nt.Wd.opq{}, rest}, s, e, h)
    case Nt.Wd.nil{}:
      shape.none(Con{Nt.Wd.nil{}, rest}, s, e, h)
    case Nt.Wd.nat{+zc1}:
      shape.none(Con{Nt.Wd.nat{zc1}, rest}, s, e, h)
    case Nt.Wd.word{+zc1, +zc2}:
      shape.none(Con{Nt.Wd.word{zc1, zc2}, rest}, s, e, h)
    case Nt.Wd.u32{+zc1}:
      shape.none(Con{Nt.Wd.u32{zc1}, rest}, s, e, h)
    case Nt.Wd.fun{+zc1}:
      shape.none(Con{Nt.Wd.fun{zc1}, rest}, s, e, h)
    case Nt.Wd.exp{+zc1}:
      shape.none(Con{Nt.Wd.exp{zc1}, rest}, s, e, h)
    case Nt.Wd.none{}:
      shape.none(Con{Nt.Wd.none{}, rest}, s, e, h)
    case Nt.Wd.hdr{+zc1, +zc2}:
      shape.none(Con{Nt.Wd.hdr{zc1, zc2}, rest}, s, e, h)
    case Nt.Wd.fwd{+zc1}:
      shape.none(Con{Nt.Wd.fwd{zc1}, rest}, s, e, h)
    case Nt.Wd.num{+zc1}:
      shape.none(Con{Nt.Wd.num{zc1}, rest}, s, e, h)
    case Nt.Wd.arr{+zc1, +zc2, +zc3, +zc4}:
      shape.none(Con{Nt.Wd.arr{zc1, zc2, zc3, zc4}, rest}, s, e, h)
    case Nt.Wd.flat{+zc1, +zc2}:
      shape.none(Con{Nt.Wd.flat{zc1, zc2}, rest}, s, e, h)
    case Nt.Wd.slot{+zc1, +zc2}:
      shape.none(Con{Nt.Wd.slot{zc1, zc2}, rest}, s, e, h)
    case Nt.Wd.raw{+zc1}:
      shape.none(Con{Nt.Wd.raw{zc1}, rest}, s, e, h)

def shape(us: Ss.Ws(), +s: Nt.State, +e: Bm.Entry, h: {Bm.Slide.entry(us, s) == Some{e} : Maybe<&2, Bm.Entry>}) -> Shape(us, s, e):
  match us:
    case Nil{}:
      shape.none(Nil{}, s, e, h)
    case Con{+w, +rest}:
      shape.con(w, rest, s, e, h)

def pick.some(b: Bool, +x: Bm.Entry, +e: Bm.Entry, h: {Bool.pick(Maybe<&2, Bm.Entry>, b, Some{x}, None{}) == Some{e} : Maybe<&2, Bm.Entry>}) -> Gc.And({b == True{} : Bool}, {x == e : Bm.Entry}):
  match b:
    case True{}:
      ({==}, K.some.inj(Bm.Entry, x, e, h))
    case False{}:
      K.none.some(Bm.Entry, Gc.And({False{} == True{} : Bool}, {x == e : Bm.Entry}), e, h)

# what the test of the heap says
def Right(+m: Ss.Ws(), +i: Nat, +j: Nat, +to: Nat, +top: Nat, +end: Nat) -> Data:
  Gc.And(Gc.And(Li.Le(2n, j), Li.Le(j, i)), Gc.And(Gc.And(Li.Le(i, top), Li.Le(top, end)), Gc.And(Gc.And(Li.Le(1n, to), Gc.And(Li.Le(Nat.sub(i, j), to), Li.Le(to, top))), Sls.Asks(Nat.sub(top, i), m, i))))

def some.of(m: Maybe<&2, Bool>, h: {Bm.Is.some(Bool, m) == True{} : Bool}) -> Hp.Ex(Bool, b => {m == Some{b} : Maybe<&2, Bool>}):
  match m:
    case Some{+b}:
      (b, {==})
    case None{}:
      K.ff(Hp.Ex(Bool, b => {None{} == Some{b} : Maybe<&2, Bool>}), h)

def asks.of(k: Nat, +ws: Ss.Ws(), +i: Nat, +h: {Bm.Asks.ok(k, ws, i) == True{} : Bool}) -> Sls.Asks(k, ws, i):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (some.of(Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, i), Nt.Wd.none{}), K.and.l(Bm.Is.some(Bool, Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, i), Nt.Wd.none{})), Bm.Asks.ok(p, ws, 1n+i), h)), asks.of(p, ws, 1n+i, K.and.r(Bm.Is.some(Bool, Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, i), Nt.Wd.none{})), Bm.Asks.ok(p, ws, 1n+i), h)))

def right.of(+m: Ss.Ws(), +i: Nat, +j: Nat, +to: Nat, +top: Nat, +end: Nat, +h: {Bm.Slide.right(m, i, j, to, top, end) == True{} : Bool}) -> Right(m, i, j, to, top, end):
  +a = K.and.l(Bool.and(Nat.is_le(2n, j), Nat.is_le(j, i)), Bool.and(Bool.and(Nat.is_le(i, top), Nat.is_le(top, end)), Bool.and(Bool.and(Bool.and(Nat.is_le(1n, to), Nat.is_le(Nat.sub(i, j), to)), Nat.is_le(to, top)), Bm.Asks.ok(Nat.sub(top, i), m, i))), h)
  +r = K.and.r(Bool.and(Nat.is_le(2n, j), Nat.is_le(j, i)), Bool.and(Bool.and(Nat.is_le(i, top), Nat.is_le(top, end)), Bool.and(Bool.and(Bool.and(Nat.is_le(1n, to), Nat.is_le(Nat.sub(i, j), to)), Nat.is_le(to, top)), Bm.Asks.ok(Nat.sub(top, i), m, i))), h)
  +b = K.and.l(Bool.and(Nat.is_le(i, top), Nat.is_le(top, end)), Bool.and(Bool.and(Bool.and(Nat.is_le(1n, to), Nat.is_le(Nat.sub(i, j), to)), Nat.is_le(to, top)), Bm.Asks.ok(Nat.sub(top, i), m, i)), r)
  +s = K.and.r(Bool.and(Nat.is_le(i, top), Nat.is_le(top, end)), Bool.and(Bool.and(Bool.and(Nat.is_le(1n, to), Nat.is_le(Nat.sub(i, j), to)), Nat.is_le(to, top)), Bm.Asks.ok(Nat.sub(top, i), m, i)), r)
  +c = K.and.l(Bool.and(Bool.and(Nat.is_le(1n, to), Nat.is_le(Nat.sub(i, j), to)), Nat.is_le(to, top)), Bm.Asks.ok(Nat.sub(top, i), m, i), s)
  +d = K.and.l(Bool.and(Nat.is_le(1n, to), Nat.is_le(Nat.sub(i, j), to)), Nat.is_le(to, top), c)
  ((K.and.l(Nat.is_le(2n, j), Nat.is_le(j, i), a), K.and.r(Nat.is_le(2n, j), Nat.is_le(j, i), a)), ((K.and.l(Nat.is_le(i, top), Nat.is_le(top, end), b), K.and.r(Nat.is_le(i, top), Nat.is_le(top, end), b)), ((K.and.l(Nat.is_le(1n, to), Nat.is_le(Nat.sub(i, j), to), d), (K.and.r(Nat.is_le(1n, to), Nat.is_le(Nat.sub(i, j), to), d), K.and.r(Bool.and(Nat.is_le(1n, to), Nat.is_le(Nat.sub(i, j), to)), Nat.is_le(to, top), c))), asks.of(Nat.sub(top, i), m, i, K.and.r(Bool.and(Bool.and(Nat.is_le(1n, to), Nat.is_le(Nat.sub(i, j), to)), Nat.is_le(to, top)), Bm.Asks.ok(Nat.sub(top, i), m, i), s)))))

def down.same(k: Nat, +x: Nat, +to: Nat, +top: Nat, +ws: Ss.Ws(), +i: Nat, +j: Nat) -> {Bm.Down(k, x, to, top, ws, i, j) == Sls.Down(k, x, to, top, ws, i, j) : Ss.Ws()}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      down.same(p, x, to, top, Nt.Wds.set(ws, j, Lsl.Shift.word(x, to, top, Nt.Mem.get(ws, i))), 1n+i, 1n+j)

# The first place
# ---------------

# the slide of the function
def Gl(+gs: Ss.Ws(), +m: Ss.Ws(), +i: Nat, +j: Nat) -> Sd.Goal:
  Sd.Goal{j, Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), j), Nat.sub(i, j), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Sls.Down(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), Nat.sub(i, j), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), m, i, j)}

def Heap(+gs: Ss.Ws(), +m: Ss.Ws(), +i: Nat, +j: Nat, +pg: Nat) -> Data:
  Right(m, i, j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()))

def ord.of(+m: Ss.Ws(), +i: Nat, +j: Nat, +to: Nat, +top: Nat, +end: Nat, h: Right(m, i, j, to, top, end)) -> Sd.Ord(Sd.Goal{j, Nat.add(Nat.sub(top, i), j), Nat.sub(i, j), to, top, Sls.Down(Nat.sub(top, i), Nat.sub(i, j), to, top, m, i, j)}, Sd.Row{Nat.sub(top, i), i, j, m}):
  ((_, ji), ((it, _), ((_, xt), as))) = h
  ((Gst.gap(i, top, it), {==}), ((K.le.refl(j), ji), (({==}, xt), (as, {==}))))

# the low half of an address
def low.of(n: Lr.Nums, +a: Nat, +lo: U32, +hi: U32, h: Lr.Is(n, Nt.Wd.adr{a}, lo, hi)) -> {lo == Cd.Low8(a) : U32}:
  match n h:
    case Lr.Nums{_, _, _} Tuple{_, Tuple{e, _}}:
      e

def half.of(+n: Lr.Nums, +a: Nat, +v: Mm.Buffers, +p: Nat, h: Ls.Has(n, Nt.Wd.adr{a}, v, 0, p)) -> Gc.And({Me.Read(v, 0, Ls.At(p)) == Some{Cd.Low8(a)} : Ss.Mu()}, Tn.There(v, U32.add(Ls.At(p), 1))):
  (+lo, (+hi, (ei, (r, r2)))) = h
  ((%low.of(n, a, lo, hi, ei) : {Me.Read(v, 0, Ls.At(p)) == Some{_} : Ss.Mu()}; r), (hi, r2))

# The memory is not longer than its buffer, as in lanes_watch.bend
def here(ws: Ss.Ws(), k: Nat, +n: Lr.Nums, +v: Mm.Buffers, +i: Nat, h: Ls.Words(ws, n, v, 1, i), le: Gc.Le(1n+k, Nv.Wds.length(ws))) -> J.Read.some(v, 1, Ls.At(Nat.add(k, i))):
  match ws k h:
    case Nil{} k0 _:
      K.ff(J.Read.some(v, 1, Ls.At(Nat.add(k0, i))), le)
    case Con{_, _} 0n Tuple{Tuple{+lo, Tuple{_, Tuple{_, Tuple{r, _}}}}, _}:
      (lo, r)
    case Con{_, +rest} 1n++j Tuple{_, more}:
      %K.add.succ(j, i) : J.Read.some(v, 1, Ls.At(_))
      here(rest, j, n, v, 1n+i, more, le)

def long.if(+ws: Ss.Ws(), +n: Lr.Nums, +v: Mm.Buffers, +p: Nat, +f: {Nm.fits(Nms.n32(), Nat.double(p)) == True{} : Bool}, +e: {W.Size(v, 1) == Some{Gu.U(Nat.double(p))} : Maybe<&2, U32>}, h: Ls.Words(ws, n, v, 1, 0n), o: Gc.Alt(Gc.Le(Nv.Wds.length(ws), p), Gc.Le(1n+p, Nv.Wds.length(ws)))) -> Gc.Le(Nv.Wds.length(ws), p):
  match o:
    case Inl{a}:
      a
    case Inr{b}:
      K.ff(Gc.Le(Nv.Wds.length(ws), p), Wa.past(p, v, f, e, T.in.some(v, 1, Ls.At(p), (%K.add.zero(p) : J.Read.some(v, 1, Ls.At(_)); here(ws, p, n, v, 0n, h, b)))))

def long(+ws: Ss.Ws(), +n: Lr.Nums, +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +e: Wa.Pages(v, q), h: Ls.Words(ws, n, v, 1, 0n)) -> {Nm.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool}:
  +p = Q.times2(13n, q)
  +f30 = Dou.fits.times2(14n, Nms.n16(), q, fq)
  Wa.fits31(Nv.Wds.length(ws), q, fq, long.if(ws, n, v, p, (%Equal.sym(Nat, Nat.double(p), Q.times2(14n, q), Q.times2.out(13n, q)) : {Nm.fits(Nms.n32(), _) == True{} : Bool}; Nu.small(Nms.n30(), Q.times2(14n, q), {==}, f30)),
    (%Equal.sym(Nat, Nat.double(p), Q.times2(14n, q), Q.times2.out(13n, q)) : {W.Size(v, 1) == Some{Gu.U(_)} : Maybe<&2, U32>};
      Equal.trans(Maybe<&2, U32>, W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Some{Gu.U(Q.times2(14n, q))}, e, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.mul(U32.from_nat(q), 16384), Gu.U(Q.times2(14n, q)), Fr.u32.mul.page(q, fq)))),
    h, Gm.le.or(Nv.Wds.length(ws), p)))

def f16(+q: Nat, +h: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}) -> {Nm.fits(Nms.n16(), q) == True{} : Bool}:
  Nm.fits.le(Nms.n16(), q, U32.to_nat(65535), K.lt.le(q, Nms.n65536(), h), {==})

def room.of(+a: Nat, +pg: Nat, +q: Nat, +fq: {Nm.fits(Nms.n16(), q) == True{} : Bool}, +le: Li.Le(pg, q), +l: Li.Le(a, Nat.mul(pg, Nt.Page.words()))) -> Sc.Room(q, a):
  (fq, K.le.trans(a, Q.times2(13n, pg), Q.times2(13n, q), (%Tt.page.mul.eq(pg) : Li.Le(a, _); l), Dou.times2.le(13n, pg, q, le)))

def heap.regs(+gs: Ss.Ws(), +m: Ss.Ws(), +i: Nat, +j: Nat, +pg: Nat, h: Heap(gs, m, i, j, pg)) -> Gc.And(Reg(gs, Nt.Reg.to()), Reg(gs, Nt.Reg.top())):
  (_, (_, ((+a, (_, +b)), _))) = h
  (reg.of(gs, Nt.Reg.to(), a), reg.of(gs, Nt.Reg.top(), K.le.trans(1n, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), a, b)))

def heap.end(+gs: Ss.Ws(), +m: Ss.Ws(), +i: Nat, +j: Nat, +pg: Nat, h: Heap(gs, m, i, j, pg)) -> Li.Le(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())):
  (_, ((_, a), _)) = h
  a

# the lane at the mark is at the first place of the slide
def start(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +v: Mm.Buffers, +hp: Heap(gs, m, i, j, pg), +mk: Mt.Marked(v, pc, 1), +calm: S.Control.is(v, 0, 0), rs: Gc.And(Reg(gs, Nt.Reg.to()), Reg(gs, Nt.Reg.top())), st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], cs, bank, v, most)) -> Sd.At(n, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), v, Sd.Row{Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), i, j, m}):
  ((+r1, _), (+r2, _)) = rs
  ((_, (_, ((+hg, (+cells, ((+q, (+pq, (+qt, (+size, _)))), _))), ((+hx, (+hy, _)), _)))), _) = st
  +fq = f16(q, qt)
  +hi = half.of(n, i, v, Ss.Slot(cs, top, bank), hx)
  +x0 = K.p2.fst({Me.Read(v, 0, Ls.At(Ss.Slot(cs, top, bank))) == Some{Cd.Low8(i)} : Ss.Mu()}, Tn.There(v, U32.add(Ls.At(Ss.Slot(cs, top, bank)), 1)), hi)
  +x1 = K.p2.snd({Me.Read(v, 0, Ls.At(Ss.Slot(cs, top, bank))) == Some{Cd.Low8(i)} : Ss.Mu()}, Tn.There(v, U32.add(Ls.At(Ss.Slot(cs, top, bank)), 1)), hi)
  +hj = half.of(n, j, v, 1n+Ss.Slot(cs, top, bank), hy)
  +y0 = K.p2.fst({Me.Read(v, 0, Ls.At(1n+Ss.Slot(cs, top, bank))) == Some{Cd.Low8(j)} : Ss.Mu()}, Tn.There(v, U32.add(Ls.At(1n+Ss.Slot(cs, top, bank)), 1)), hj)
  +y1 = K.p2.snd({Me.Read(v, 0, Ls.At(1n+Ss.Slot(cs, top, bank))) == Some{Cd.Low8(j)} : Ss.Mu()}, Tn.There(v, U32.add(Ls.At(1n+Ss.Slot(cs, top, bank)), 1)), hj)
  +l0 = Equal.sym(U32, B.Local(U32.from_nat(Ss.Slot(cs, top, bank)), 0), Ls.At(Ss.Slot(cs, top, bank)), Sst.local.at(Ss.Slot(cs, top, bank)))
  +l1 = Sdf.one.at(Ss.Slot(cs, top, bank))
  (q, (room.of(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), pg, q, fq, pq, heap.end(gs, m, i, j, pg, hp)), (calm, ((mk, ((%l0 : Tn.There(v, U32.add(_, 1)); x1), (%l1 : Tn.There(v, U32.add(_, 1)); y1))), ((cells, (size, long(m, n, v, q, fq, size, cells))),
    ((((%l0 : {Me.Read(v, 0, _) == Some{Cd.Low8(i)} : Ss.Mu()}; x0), (%l1 : {Me.Read(v, 0, _) == Some{Cd.Low8(j)} : Ss.Mu()}; y0)),
        (K.p2.fst({Me.Read(v, 0, 22) == Some{Cd.Low8(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())))} : Ss.Mu()}, Tn.There(v, 23), half.of(n, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), v, 11n, Ls.word.get(gs, Nt.Reg.to(), n, v, 0, 8n, Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to()))}, hg, r1))), K.p2.fst({Me.Read(v, 0, 24) == Some{Cd.Low8(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())))} : Ss.Mu()}, Tn.There(v, 25), half.of(n, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), v, 12n, Ls.word.get(gs, Nt.Reg.top(), n, v, 0, 8n, Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}, hg, r2))))),
      ord.of(m, i, j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()), hp)))))))
