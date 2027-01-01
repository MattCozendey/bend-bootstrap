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
import ../../../shared/roles/proofs/read_bytes.bend as Rb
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

# The words behind the machine
# ----------------------------

# the word c + l of the slice, l where the links begin, is no word that a slide writes
def far(+J: Nat, +two: Nat, +c: Nat, +c1: Li.Le(1n, c), +c9: Li.Le(c, 99n), +ge: Li.Le(128n, Nat.double(J)), +lt: Li.Le(2n+Nat.double(J), Sl.Slice.links(two)), +f: Sst.Lim(two)) -> Sd.Not(U32.from_nat(J), U32.add(Gu.U(Sl.Slice.links(two)), Gu.U(c))):
  +l = Sl.Slice.links(two)
  %Sf.link(l, c) : Sd.Not(U32.from_nat(J), _)
  Sdf.off(J, Nat.add(c, l), Nm.fits.le(Nms.n32(), Nat.add(c, l), 99n+l, Li.le([c, l], [Li.Two{Li.E.v{0n}, Li.E.k{99n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (c9, Unit{}), {==}), f), Sdf.fits.two(Nat.double(J), l, ge, lt, f),
    Gm.ne.gt(Nat.add(c, l), Nat.double(J), Li.le([c, l, Nat.double(J)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (lt, Unit{}), {==})),
    Gm.ne.gt(Nat.add(c, l), 2n+Nat.double(J), Li.le([c, l, Nat.double(J)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{2n}}, Li.E.v{1n}}, Li.Two{Li.E.k{1n}, Li.E.v{0n}}], Li.E.a{Li.E.k{3n}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (lt, (c1, Unit{})), {==})))

def link.stays(+two: Nat, +c: Nat, +c1: Li.Le(39n, c), +c9: Li.Le(c, 99n), +f: Sst.Lim(two)) -> Sc.Stays(two, U32.add(Gu.U(Sl.Slice.links(two)), Gu.U(c))):
  +l = Sl.Slice.links(two)
  %Sf.link(l, c) : Sc.Stays(two, _)
  Sf.stays(two, Nat.add(c, l), Nm.fits.le(Nms.n32(), Nat.add(c, l), 99n+l, Li.le([c, l], [Li.Two{Li.E.v{0n}, Li.E.k{99n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{99n}, Li.E.v{1n}}, (c9, Unit{}), {==}), f),
    Li.le([c, l], [Li.Two{Li.E.k{39n}, Li.E.v{0n}}], Li.E.k{39n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (c1, Unit{}), {==}),
    Li.le([c, l], [Li.Two{Li.E.v{0n}, Li.E.k{99n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, (c9, Unit{}), {==}))

def none.of(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +a: {Me.Read(w, 0, U32.add(Gu.U(Sl.Slice.links(two)), 96)) == Me.Read(v, 0, U32.add(Gu.U(Sl.Slice.links(two)), 96)) : Ss.Mu()}, +b: {Me.Read(w, 0, U32.add(Gu.U(Sl.Slice.links(two)), 97)) == Me.Read(v, 0, U32.add(Gu.U(Sl.Slice.links(two)), 97)) : Ss.Mu()}, h: N.Scan.none(v, two)) -> N.Scan.none(w, two):
  (+x, +y) = h
  (Equal.trans(Ss.Mu(), Me.Read(w, 0, U32.add(Gu.U(Sl.Slice.links(two)), 96)), Me.Read(v, 0, U32.add(Gu.U(Sl.Slice.links(two)), 96)), Some{0}, a, x), Equal.trans(Ss.Mu(), Me.Read(w, 0, U32.add(Gu.U(Sl.Slice.links(two)), 97)), Me.Read(v, 0, U32.add(Gu.U(Sl.Slice.links(two)), 97)), Some{0}, b, y))

def none.host(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +f: Sst.Lim(two), +h: N.Scan.none(v, two), b: N.Break.puts(v, w, two)) -> N.Scan.none(w, two):
  ((_, (+low, (_, (_, (_, (+high, _)))))), _) = b
  none.of(two, v, w, Sc.kept.of(two, v, w, U32.add(Gu.U(Sl.Slice.links(two)), 96), low, high, link.stays(two, 96n, {==}, {==}, f)), Sc.kept.of(two, v, w, U32.add(Gu.U(Sl.Slice.links(two)), 97), low, high, link.stays(two, 97n, {==}, {==}, f)), h)

def mode.host(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +x: U32, +f: Sst.Lim(two), b: N.Break.puts(v, w, two), h: S.Link.is(v, two, 49, x)) -> S.Link.is(w, two, 49, x):
  ((_, (+low, (_, (_, (_, (+high, _)))))), _) = b
  Equal.trans(Ss.Mu(), Me.Read(w, 0, U32.add(Gu.U(Sl.Slice.links(two)), 49)), Me.Read(v, 0, U32.add(Gu.U(Sl.Slice.links(two)), 49)), Some{x}, Sc.kept.of(two, v, w, U32.add(Gu.U(Sl.Slice.links(two)), 49), low, high, link.stays(two, 49n, {==}, {==}, f)), h)

# Between two turns
# -----------------

# the state of the link with the words ws and the locals x and y
def At.state(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +ws: Ss.Ws(), +x: Nat, +y: Nat, +v: Mm.Buffers) -> Data:
  Bf.State(n, top, [Nt.Wd.adr{x}, Nt.Wd.adr{y}], cs, bank, most, pg, Nt.State{ws, gs, pg, max, Nil{}}, v)

def Mid(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers) -> Data:
  Gc.And({z == 0n : Nat}, Gc.And(N.Scan.none(v, Nat.double(top)), Hp.Ex(Sd.Row, s => Gc.And({Sd.Row.c(s) == k : Nat}, Gc.And(Sd.At(n, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), v, s), At.state(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, Sd.Row.ws(s), Sd.Row.i(s), Sd.Row.j(s), v))))))

# the register is there already
def set.on(+n: Lr.Nums, +top: Nat, +tw: U32, +ws: Ss.Ws(), +gs: Ss.Ws(), +g2: Ss.Ws(), +pg: Nat, +max: Nat, +vs: Ss.Ws(), +cs: List<&2, Fr.Saved>, +bank: Bool, +v: Mm.Buffers, +most: U32, e: {g2 == gs : Ss.Ws()}, h: Ic.StateInv(n, top, tw, ws, gs, pg, max, vs, cs, bank, v, most)) -> Ic.StateInv(n, top, tw, ws, g2, pg, max, vs, cs, bank, v, most):
  %Equal.sym(Ss.Ws(), g2, gs, e) : Ic.StateInv(n, top, tw, ws, _, pg, max, vs, cs, bank, v, most)
  h

def set.off(+n: Lr.Nums, +top: Nat, +tw: U32, +ws: Ss.Ws(), +gs: Ss.Ws(), +g2: Ss.Ws(), +pg: Nat, +max: Nat, +vs: Ss.Ws(), +cs: List<&2, Fr.Saved>, +bank: Bool, +v: Mm.Buffers, +most: U32, e: {g2 == gs : Ss.Ws()}, h: Ic.StateInv(n, top, tw, ws, g2, pg, max, vs, cs, bank, v, most)) -> Ic.StateInv(n, top, tw, ws, gs, pg, max, vs, cs, bank, v, most):
  %e : Ic.StateInv(n, top, tw, ws, _, pg, max, vs, cs, bank, v, most)
  h

# what the law has on the heap and the frame
def Facts(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat) -> Data:
  Gc.And(Ssl.Fx.fine(Ssl.Fx{n, top, U32.from_nat(Nat.double(top)), gs, pg, max, cs, bank, most}), Gc.And(Heap(gs, m, i, j, pg), {Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}) == gs : Ss.Ws()}))

# one place, with the pages that there are now
def Here(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +p2: Nat, +s: Sd.Row, +v: Mm.Buffers) -> Data:
  Gc.And(Li.Le(pg, p2), Ssl.Link(Ssl.Fx{n, top, U32.from_nat(Nat.double(top)), gs, p2, max, cs, bank, most}, Gl(gs, m, i, j), s, v))

def here.of(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +s: Sd.Row, +v: Mm.Buffers, +e: {Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}) == gs : Ss.Ws()}, h: At.state(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, Sd.Row.ws(s), Sd.Row.i(s), Sd.Row.j(s), v)) -> Hp.Ex(Nat, p2 => Here(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, p2, s, v)):
  (+p2, (+le, +st)) = h
  (p2, (le, set.on(n, top, U32.from_nat(Nat.double(top)), Sd.Row.ws(s), gs, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}), p2, max, [Nt.Wd.adr{Sd.Row.i(s)}, Nt.Wd.adr{Sd.Row.j(s)}], cs, bank, v, most, e, st)))

# There is a turn
# ---------------

def Lie(+top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool) -> Data:
  Gc.And(Li.Le(128n, Nat.double(Ss.Slot(cs, top, bank))), Gc.And(Li.Le(2n+Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top))), Sst.Lim(Nat.double(top))))

def lie.of(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +s: Sd.Row, +v: Mm.Buffers, +fc: Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), h: Hp.Ex(Nat, p2 => Here(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, p2, s, v))) -> Lie(top, cs, bank):
  (+p2, (_, +li)) = h
  Ssl.fit.at(Ssl.Fx{n, top, U32.from_nat(Nat.double(top)), gs, p2, max, cs, bank, most}, Gl(gs, m, i, j), s, v, K.p2.fst(Ssl.Fx.fine(Ssl.Fx{n, top, U32.from_nat(Nat.double(top)), gs, pg, max, cs, bank, most}), Gc.And(Heap(gs, m, i, j, pg), {Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}) == gs : Ss.Ws()}), fc), li)

def lie(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +s: Sd.Row, +v: Mm.Buffers, +fc: Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +h: At.state(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, Sd.Row.ws(s), Sd.Row.i(s), Sd.Row.j(s), v)) -> Lie(top, cs, bank):
  lie.of(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, s, v, fc, here.of(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, s, v, K.p2.snd(Heap(gs, m, i, j, pg), {Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}) == gs : Ss.Ws()}, K.p2.snd(Ssl.Fx.fine(Ssl.Fx{n, top, U32.from_nat(Nat.double(top)), gs, pg, max, cs, bank, most}), Gc.And(Heap(gs, m, i, j, pg), {Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}) == gs : Ss.Ws()}), fc)), h))

def fit.of(+top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, h: Lie(top, cs, bank)) -> Sd.Fit(Nat.double(top), U32.from_nat(Ss.Slot(cs, top, bank))):
  (+a, (+b, +c)) = h
  Sdf.fit(Nat.double(top), Ss.Slot(cs, top, bank), a, b, c)

def goes(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +fc: Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +k: Nat, +z: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), h: Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k, z, v)) -> Sc.Went(Nat.double(top), vs, v):
  (_, (_, (+s, (_, (+a, +st))))) = h
  Sd.goes(n, Nat.double(top), Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), v, s, vs, fit.of(top, cs, bank, lie(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, s, v, fc, st)), a, fr)

# What the host does
# ------------------

def Host.keeps(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pg: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Type:
  @+ws: List<&2, Nt.Wd> -> @+t: Nt.State -> Bf.State(n, top, ws, cs, bank, most, pg, t, v) -> Bf.State(n, top, ws, cs, bank, most, pg, t, w)

def lie.lim(+top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, h: Lie(top, cs, bank)) -> Sst.Lim(Nat.double(top)):
  (_, (_, c)) = h
  c

def hosts(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +fc: Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +k: Nat, +z: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: N.Break.puts(v, w, Nat.double(top)), +gr: Sc.Grown(v, w), keep: Host.keeps(n, top, cs, bank, most, pg, v, w), h: Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k, z, v)) -> Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k, z, w):
  (+ez, (+no, (+s, (+ek, (+a, +st))))) = h
  +l = lie(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, s, v, fc, st)
  (ez, (none.host(Nat.double(top), v, w, lie.lim(top, cs, bank, l), no, b), (s, (ek, (Sd.host(n, Nat.double(top), Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), v, w, s, fit.of(top, cs, bank, l), a, b, gr),
    keep([Nt.Wd.adr{Sd.Row.i(s)}, Nt.Wd.adr{Sd.Row.j(s)}])(Nt.State{Sd.Row.ws(s), gs, pg, max, Nil{}})(st))))))

# What a turn leaves
# ------------------

# the entry of the function
def En(+gs: Ss.Ws(), +m: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat) -> Bm.Entry:
  Bm.Entry{[Nt.Wd.adr{Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), i)}, Nt.Wd.adr{Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), j)}], Nt.State{Bm.Down(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), Nat.sub(i, j), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), m, i, j), gs, pg, max, Nil{}}}

def last.of(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +p2: Nat, +u: Mm.Buffers, +e: {Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}) == gs : Ss.Ws()}, +sum: {Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), i) == Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())) : Nat}, h: Ssl.Last(Ssl.Fx{n, top, U32.from_nat(Nat.double(top)), gs, p2, max, cs, bank, most}, Gl(gs, m, i, j), u)) -> Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), Bm.Down(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), Nat.sub(i, j), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), m, i, j), gs, p2, max, [Nt.Wd.adr{Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), i)}, Nt.Wd.adr{Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), j)}], cs, bank, u, most):
  %Equal.sym(Ss.Ws(), Bm.Down(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), Nat.sub(i, j), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), m, i, j), Sls.Down(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), Nat.sub(i, j), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), m, i, j), down.same(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), Nat.sub(i, j), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), m, i, j)) : Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), _, gs, p2, max, [Nt.Wd.adr{Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), i)}, Nt.Wd.adr{Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), j)}], cs, bank, u, most)
  set.off(n, top, U32.from_nat(Nat.double(top)), Sls.Down(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), Nat.sub(i, j), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), m, i, j), gs, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}), p2, max, [Nt.Wd.adr{Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), i)}, Nt.Wd.adr{Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), j)}], cs, bank, u, most, e,
    (%Equal.sym(Nat, Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), i), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), sum) : Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), Sls.Down(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), Nat.sub(i, j), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), m, i, j), Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}), p2, max, [Nt.Wd.adr{_}, Nt.Wd.adr{Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), j)}], cs, bank, u, most); h))

def over.calm(+n: Lr.Nums, +g: Sd.Goal, +d: S.Cpu, +u: Mm.Buffers, h: Sd.Over(n, g, d, u)) -> S.Control.is(u, 0, 0):
  (_, (_, (c, _))) = h
  c

def after(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +e: {Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}) == gs : Ss.Ws()}, +sum: {Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), i) == Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())) : Nat}, +k: Nat, +z: Nat, +s: Sd.Row, +p2: Nat, +d: S.Cpu, +u: Mm.Buffers, +le: Li.Le(pg, p2), +ek: {Sd.Row.c(s) == k : Nat}, +no: N.Scan.none(u, Nat.double(top)), h: Ssl.Went(Ssl.Fx{n, top, U32.from_nat(Nat.double(top)), gs, p2, max, cs, bank, most}, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), s, d, u)) -> Bf.After(k1 => z1 => v1 => Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k1, z1, v1), n, top, pc, cs, bank, acc, most, pg, En(gs, m, pg, max, i, j), k, z, d, u):
  match h:
    case Inl{Tuple{+ed, Tuple{+s2, Tuple{Tuple{+a2, +l}, +li}}}}:
      Inl{(ed, (Sd.Row.c(s2), (0n, (Inl{(%ek : Li.Le(1n+Sd.Row.c(s2), _); l)}, ({==}, (no, (s2, ({==}, (a2, (p2, (le, set.off(n, top, U32.from_nat(Nat.double(top)), Sd.Row.ws(s2), gs, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}), p2, max, [Nt.Wd.adr{Sd.Row.i(s2)}, Nt.Wd.adr{Sd.Row.j(s2)}], cs, bank, u, most, e, li))))))))))))}
    case Inr{Tuple{+ed, Tuple{+ov, +la}}}:
      Inr{(ed, (over.calm(n, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), u, ov), (no, (p2, (le, last.of(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, p2, u, e, sum, la))))))}

# The words that stay
# -------------------

def nat.fits(+x: U32) -> {Nm.fits(Nms.n32(), U32.to_nat(x)) == True{} : Bool}:
  Rb.to.fits(x)

def off.frame(+J: Nat, +o: U32, +fs: Sf.Fits(Sdf.Two(Nat.double(J))), h: Sp.Off(o, J, 2n+J)) -> Sd.Not(U32.from_nat(J), o):
  match h:
    case Inl{+a}:
      %Equal.sym(U32, o, Gu.U(U32.to_nat(o)), Nu.of(o)) : Sd.Not(U32.from_nat(J), _)
      Sdf.off(J, U32.to_nat(o), nat.fits(o), fs, Gm.ne.lt(U32.to_nat(o), Nat.double(J), a), Gm.ne.lt(U32.to_nat(o), 2n+Nat.double(J), K.le.trans(1n+U32.to_nat(o), Nat.double(J), 2n+Nat.double(J), a, K.le.right(2n, Nat.double(J)))))
    case Inr{+b}:
      %Equal.sym(U32, o, Gu.U(U32.to_nat(o)), Nu.of(o)) : Sd.Not(U32.from_nat(J), _)
      Sdf.off(J, U32.to_nat(o), nat.fits(o), fs, Gm.ne.gt(U32.to_nat(o), Nat.double(J), K.le.trans(1n+Nat.double(J), 4n+Nat.double(J), U32.to_nat(o), K.le.right(3n, 1n+Nat.double(J)), b)), Gm.ne.gt(U32.to_nat(o), 2n+Nat.double(J), K.le.trans(3n+Nat.double(J), 4n+Nat.double(J), U32.to_nat(o), K.le.right(1n, 3n+Nat.double(J)), b)))

def off.cells(+o: U32, +j: Nat, +hi: Nat, +last: Nat, +l: Li.Le(last, hi), h: Sp.Off(o, j, hi)) -> Sp.Off(o, j, last):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{+b}:
      Inr{K.le.trans(Nat.double(last), Nat.double(hi), U32.to_nat(o), K.double.le(last, hi, l), b)}

def last.le(+c: Nat, +i: Nat, +j: Nat, +t: Nat, +ji: Li.Le(j, i), +sum: {Nat.add(c, i) == t : Nat}, +back: {Nat.add(Nat.sub(t, j), j) == t : Nat}) -> Li.Le(Nat.add(c, j), Nat.add(Nat.sub(t, j), j)):
  %Equal.sym(Nat, Nat.add(Nat.sub(t, j), j), t, back) : Li.Le(Nat.add(c, j), _)
  %sum : Li.Le(Nat.add(c, j), _)
  Li.le([c, i, j], [Li.Two{Li.E.v{2n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (ji, Unit{}), {==})

def keeps.zero(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +v: Mm.Buffers, +s: Sd.Row, +d: S.Cpu, +u: Mm.Buffers, +o: U32, +fs: Sf.Fits(Sdf.Two(Nat.double(Ss.Slot(cs, top, bank)))), tu: Sd.Turned(n, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), s, v, d, u), out: Bf.Off.control(Nat.double(top), Ss.Slot(cs, top, bank), 2n, o)) -> {Me.Read(u, 0, o) == Me.Read(v, 0, o) : Ss.Mu()}:
  (a, _) = out
  Ssl.el(n, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), s, v, d, u, 0, o, {==}, off.frame(Ss.Slot(cs, top, bank), o, fs, a), tu)

def keeps.one(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +v: Mm.Buffers, +s: Sd.Row, +d: S.Cpu, +u: Mm.Buffers, +o: U32, +l: Li.Le(Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), j), Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), j), j)), tu: Sd.Turned(n, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), s, v, d, u), out: Bf.Off.all([Gc.Spot{j, Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), j)}], o)) -> {Me.Read(u, 1, o) == Me.Read(v, 1, o) : Ss.Mu()}:
  (_, f) = tu
  (a, _) = out
  f(1, o, Inr{off.cells(o, j, Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), j), j), Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), j), l, a)}, {==})

def Out(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +b: U32, +o: U32) -> Data:
  Bf.Off.any(b, Bm.Fn.writes(Nt.Fn.rt{12n}, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Nt.State{m, gs, pg, max, Nil{}}), Nat.double(top), Ss.Slot(cs, top, bank), 2n, o)

def ctl.no(+b: U32, +x: Bool, +e: {U32.is_eq(b, 0) == False{} : Bool}) -> {Bool.and(U32.is_eq(b, 0), x) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(b, 0), False{}, e) : {Bool.and(_, x) == False{} : Bool}
  {==}

def keeps.if(x: Bool, y: Bool, +n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +v: Mm.Buffers, +s: Sd.Row, +d: S.Cpu, +u: Mm.Buffers, +b: U32, +o: U32, +fs: Sf.Fits(Sdf.Two(Nat.double(Ss.Slot(cs, top, bank)))), +l: Li.Le(Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), j), Nat.add(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), j), j)), tu: Sd.Turned(n, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), s, v, d, u), out: Out(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, b, o), +ex: {U32.is_eq(b, 0) == x : Bool}, +ey: {U32.is_eq(b, 1) == y : Bool}) -> {Me.Read(u, b, o) == Me.Read(v, b, o) : Ss.Mu()}:
  match x y:
    case True{} _:
      +e = {Q.eq.of(b, 0, ex) : {b == 0 : U32}}
      %Equal.sym(U32, b, 0, e) : {Me.Read(u, _, o) == Me.Read(v, _, o) : Ss.Mu()}
      keeps.zero(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, v, s, d, u, o, fs, tu, (%e : Out(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, _, o); out))
    case False{} True{}:
      +e = {Q.eq.of(b, 1, ey) : {b == 1 : U32}}
      %Equal.sym(U32, b, 1, e) : {Me.Read(u, _, o) == Me.Read(v, _, o) : Ss.Mu()}
      keeps.one(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, v, s, d, u, o, l, tu, (%e : Out(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, _, o); out))
    case False{} False{}:
      Ssl.el(n, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), s, v, d, u, b, o, ey, ctl.no(b, Ts.Among(Sd.Writes(U32.from_nat(Ss.Slot(cs, top, bank))), o), ex), tu)

# One turn
# --------

def Got(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, +d: S.Cpu, +u: Mm.Buffers) -> Type:
  Bf.After(k1 => z1 => v1 => Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k1, z1, v1), n, top, pc, cs, bank, acc, most, pg, En(gs, m, pg, max, i, j), k, z, d, u) & Bf.Keeps(Bm.Fn.writes(Nt.Fn.rt{12n}, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Nt.State{m, gs, pg, max, Nil{}}), Nat.double(top), Ss.Slot(cs, top, bank), 2n, v, u) & Bf.Sizes(v, u)

def turn.at(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fine: Ssl.Fx.fine(Ssl.Fx{n, top, U32.from_nat(Nat.double(top)), gs, pg, max, cs, bank, most}), +e: {Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}) == gs : Ss.Ws()}, +ji: Li.Le(j, i), +j2: Li.Le(2n, j), +it: Li.Le(i, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))), +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +b: N.Bulk(Nat.double(top), vs, v, ws, u), +c: S.Vars.cpu(ws, d), +no: N.Scan.none(v, Nat.double(top)), +s: Sd.Row, +ek: {Sd.Row.c(s) == k : Nat}, +a: Sd.At(n, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), v, s), +lh: Lie(top, cs, bank), h: Hp.Ex(Nat, p2 => Here(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, p2, s, v))) -> Got(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k, z, v, d, u):
  (+p2, (+le, +li)) = h
  +ge = K.p2.fst(Li.Le(128n, Nat.double(Ss.Slot(cs, top, bank))), Gc.And(Li.Le(2n+Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top))), Sst.Lim(Nat.double(top))), lh)
  +r = K.p2.snd(Li.Le(128n, Nat.double(Ss.Slot(cs, top, bank))), Gc.And(Li.Le(2n+Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top))), Sst.Lim(Nat.double(top))), lh)
  +lt = K.p2.fst(Li.Le(2n+Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top))), Sst.Lim(Nat.double(top)), r)
  +lm = K.p2.snd(Li.Le(2n+Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top))), Sst.Lim(Nat.double(top)), r)
  +fit = fit.of(top, cs, bank, lh)
  +fs = Sdf.fits.two(Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top)), ge, lt, lm)
  +sum = Gst.gap(i, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), it)
  +nu = none.of(Nat.double(top), v, u, Ssl.el(n, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), s, v, d, u, 0, U32.add(Gu.U(Sl.Slice.links(Nat.double(top))), 96), {==}, far(Ss.Slot(cs, top, bank), Nat.double(top), 96n, {==}, {==}, ge, lt, lm), Sd.turn(n, Nat.double(top), Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), v, s, vs, ws, u, d, fit, a, fr, b, c)), Ssl.el(n, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), s, v, d, u, 0, U32.add(Gu.U(Sl.Slice.links(Nat.double(top))), 97), {==}, far(Ss.Slot(cs, top, bank), Nat.double(top), 97n, {==}, {==}, ge, lt, lm), Sd.turn(n, Nat.double(top), Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), v, s, vs, ws, u, d, fit, a, fr, b, c)), no)
  (after(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, sum, k, z, s, p2, d, u, le, ek, nu, Ssl.bulk(Ssl.Fx{n, top, U32.from_nat(Nat.double(top)), gs, p2, max, cs, bank, most}, Gl(gs, m, i, j), pc, U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, v, s, vs, ws, u, d, a, fr, b, c, fine, j2, li)),
    (+q => +o => out => keeps.if(U32.is_eq(q, 0), U32.is_eq(q, 1), n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, v, s, d, u, q, o, fs, last.le(Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), i, j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), ji, sum, Gst.gap(j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), K.le.trans(j, i, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), ji, it))), Sd.turn(n, Nat.double(top), Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), v, s, vs, ws, u, d, fit, a, fr, b, c), out, {==}, {==}),
      (Sst.size(Nat.double(top), vs, v, ws, u, 0, b), Sst.size(Nat.double(top), vs, v, ws, u, 1, b))))

def heap.two(+gs: Ss.Ws(), +m: Ss.Ws(), +i: Nat, +j: Nat, +pg: Nat, h: Heap(gs, m, i, j, pg)) -> Gc.And(Li.Le(2n, j), Li.Le(j, i)):
  (a, _) = h
  a

def heap.top(+gs: Ss.Ws(), +m: Ss.Ws(), +i: Nat, +j: Nat, +pg: Nat, h: Heap(gs, m, i, j, pg)) -> Li.Le(i, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))):
  (_, ((a, _), _)) = h
  a

def turn(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +b: N.Bulk(Nat.double(top), vs, v, ws, u), +c: S.Vars.cpu(ws, d), fc: Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), h: Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k, z, v)) -> Got(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k, z, v, d, u):
  (+fine, (+hp, +e)) = fc
  (_, (+no, (+s, (+ek, (+a, +st))))) = h
  +j2 = heap.two(gs, m, i, j, pg, hp)
  turn.at(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k, z, v, vs, ws, u, d, fine, e, K.p2.snd(Li.Le(2n, j), Li.Le(j, i), j2), K.p2.fst(Li.Le(2n, j), Li.Le(j, i), j2), heap.top(gs, m, i, j, pg, hp), fr, b, c, no, s, ek, a, lie(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, s, v, (fine, (hp, e)), st), here.of(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, s, v, e, st))

# LAW
# ---

def Law(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +v: Mm.Buffers) -> Type:
  Sigma<&1, &1, Bf.Mids(), M => Sigma<&1, &1, Nat, +k => Sigma<&1, &1, Nat, +z => M(k)(z)(v) & Bf.Goes(M, top, Bf.Cpu(pc, top, cs, bank, acc)) & Bf.Turns(M, Nt.Fn.rt{12n}, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Nt.State{m, gs, pg, max, Nil{}}, n, top, pc, cs, bank, acc, most, pg, En(gs, m, pg, max, i, j)) & Bf.Hosts(M, n, top, cs, bank, most, pg)>>>

def law.facts(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +v: Mm.Buffers, +fc: Facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j), +a: Sd.At(n, Gl(gs, m, i, j), Bf.Cpu(pc, top, cs, bank, acc), v, Sd.Row{Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), i, j, m}), +no: N.Scan.none(v, Nat.double(top)), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], cs, bank, v, most)) -> Law(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, v):
  (k1 => z1 => v1 => Mid(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k1, z1, v1), (Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), (0n, (({==}, (no, (Sd.Row{Nat.sub(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), i), i, j, m}, ({==}, (a, (pg, (K.le.refl(pg), st))))))),
    (+k => +z => +v1 => +vs => at => +from => goes(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, fc, k, z, v1, vs, from, at),
      (+k => +z => +v1 => +vs => +ws => +u => +d => at => +from => +b => +c => turn(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, k, z, v1, vs, ws, u, d, from, b, c, fc, at),
        +k => +z => +v1 => +w => at => +b => +gr => keep => hosts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, fc, k, z, v1, w, b, gr, keep, at)))))))

def law.heap(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +v: Mm.Buffers, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 1), +no: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], cs, bank, v, most), +hp: Heap(gs, m, i, j, pg)) -> Law(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, v):
  +rs = heap.regs(gs, m, i, j, pg, hp)
  law.facts(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, v, ((t1, deep), (hp, K.p2.snd({List.get(&2, Nt.Wd, gs, Nt.Reg.top()) == Some{Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}} : Maybe<&2, Nt.Wd>}, {Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}) == gs : Ss.Ws()}, K.p2.snd(Reg(gs, Nt.Reg.to()), Reg(gs, Nt.Reg.top()), rs)))), start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, v, hp, mk, calm, rs, st), no, st)

# the premises that speak of the words, and the end
def Rest(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +v: Mm.Buffers, +us: Ss.Ws()) -> Type:
  @state: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most) ->
      Sigma<&1, &1, Bf.Mids(), M => Sigma<&1, &1, Nat, +k => Sigma<&1, &1, Nat, +z => M(k)(z)(v) & Bf.Goes(M, top, Bf.Cpu(pc, top, cs, bank, acc)) & Bf.Turns(M, Nt.Fn.rt{12n}, us, Nt.State{m, gs, pg, max, Nil{}}, n, top, pc, cs, bank, acc, most, pg, e) & Bf.Hosts(M, n, top, cs, bank, most, pg)>>>

def rest.pick(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +i: Nat, +j: Nat, +e: Bm.Entry, +v: Mm.Buffers, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 1), +no: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), h: Gc.And({Bm.Slide.right(m, i, j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())) == True{} : Bool}, {En(gs, m, pg, max, i, j) == e : Bm.Entry})) -> Rest(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, v, [Nt.Wd.adr{i}, Nt.Wd.adr{j}]):
  (+ok, +ee) = h
  %ee : Rest(n, top, cs, bank, most, pc, acc, m, gs, pg, max, _, v, [Nt.Wd.adr{i}, Nt.Wd.adr{j}])
  +st => law.heap(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, v, t1, deep, mk, no, calm, st, right.of(m, i, j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()), ok))

def rest.of(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +v: Mm.Buffers, +us: Ss.Ws(), +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 1), +no: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), h: Shape(us, Nt.State{m, gs, pg, max, Nil{}}, e)) -> Rest(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, v, us):
  (+i, (+j, (+eu, +ea))) = h
  %Equal.sym(Ss.Ws(), us, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], eu) : Rest(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, v, _)
  rest.pick(n, top, cs, bank, most, pc, acc, m, gs, pg, max, i, j, e, v, t1, deep, mk, no, calm, pick.some(Bm.Slide.right(m, i, j, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), En(gs, m, pg, max, i, j), e, ea))

# LAW: Slide.law of lanes_bulk_fn.bend
def slide() -> Bf.Slide.law():
  +n => +top => +cs => +bank => +most => +pc => +acc => +us => +m => +gs => +pg => +max => +e => +v => +t1 => +deep => wide => bulk => +mark => slice => +none => +calm => state => +right =>
    rest.of(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, v, us, t1, deep, mark, none, calm, shape(us, Nt.State{m, gs, pg, max, Nil{}}, e, right))(state)
