# The first lane parks its place: the registers
# =============================================
#
# Park.regs of ../group.bend: eight variables go to the parked place, from its word 32 on, or come back. LEMMAS: out, in. A list says each variable and its value.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ./park_pass.bend as Pp
import ./passes_code.bend as P
import ./park_kept.bend as Pt
import ./park_turn.bend as Tu
import ./park_twin.bend as Tw
import ./park_rows.bend as Pr

def Vals() -> Data:
  List<&2, U32>

# the variables and their values, in the order of the words
def Eight(+e: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32) -> Le.Sets():
  [Le.Known{G.Ent(), e}, Le.Known{G.Fc(), f}, Le.Known{G.Ripe(), rp}, Le.Known{G.Ready(), rd}, Le.Known{Ma.Fp(), fp}, Le.Known{Ma.Alt(), al}, Le.Known{Ma.Acc(), ac}, Le.Known{Ma.Pc(), pc}]

# the parked place says these values, from its word j on
def Says(xs: Le.Sets(), +two: Nat, +a: Nat, +j: Nat, +v: Mm.Buffers) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Le.Known{_, x}, rest}:
      K.P2({Me.Read(v, 1, Gr.U(Nat.add(Pr.Note1(two, a), j))) == Some{x} : Maybe<&2, U32>}, Says(rest, two, a, 1n+j, v))

# The code
# --------

def One(out: Bool, +i: U32, +j: Nat) -> Sh.Code:
  match out:
    case True{}:
      Ma.Put(1, G.Park.at(Gr.U(j)), G.V(i), Ma.End())
    case False{}:
      Ma.Let(i, Sh.Exp.at{1, G.Park.at(Gr.U(j))}, Ma.End())

def Some.regs(xs: Le.Sets(), +out: Bool, +j: Nat) -> Sh.Code:
  match xs:
    case Nil{}:
      Ma.End()
    case Con{Le.Known{i, _}, Nil{}}:
      One(out, i, j)
    case Con{Le.Known{i, _}, Con{y, rest}}:
      Sh.Code.if{Sh.Exp.k{1}, One(out, i, j), Ma.End(), Some.regs(Con{y, rest}, out, 1n+j)}

def eight.out(+e: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32) -> {Some.regs(Eight(e, f, rp, rd, fp, al, ac, pc), True{}, 32n) == G.Park.regs(~(i => v => Ma.Put(1, G.Park.at(i), G.V(v), Ma.End()))) : Sh.Code}:
  {==}

def eight.in(+e: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32) -> {Some.regs(Eight(e, f, rp, rd, fp, al, ac, pc), False{}, 32n) == G.Park.regs(~(i => v => Ma.Let(v, Sh.Exp.at{1, G.Park.at(i)}, Ma.End()))) : Sh.Code}:
  {==}

# one, and then the others, also when there are none
def regs.cons(+i: U32, +x: U32, rest: Le.Sets(), +out: Bool, +j: Nat, +n: U32, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +u: Mm.Buffers, h: {Me.Code.run(One(out, i, j), n, 0, 0, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}) ->
  {Me.Code.run(Some.regs(Con{Le.Known{i, x}, rest}, out, j), n, 0, 0, vs, v) == Me.Code.run(Some.regs(rest, out, 1n+j), n, 0, 0, ws, u) : Maybe<&2, Me.St>}:
  match rest:
    case Nil{}:
      h
    case Con{+y, +more}:
      Le.seq(One(out, i, j), Some.regs(Con{y, more}, out, 1n+j), n, vs, v, ws, u, h)

# Out
# ---

def Outs(xs: Le.Sets(), +two: Nat, +a: Nat, +j: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  match xs:
    case Nil{}:
      v
    case Con{Le.Known{_, x}, rest}:
      Outs(rest, two, a, 1n+j, St.Do(v, 1, Gr.U(Nat.add(Pr.Note1(two, a), j)), x))

# there is room for m words behind the frames
def Place(+two: Nat, +a: Nat, +m: Nat, +v: Mm.Buffers) -> Data:
  Pw.Room(v, 1, Nat.add(Pr.Note1(two, a), m))

def place.in(+two: Nat, +a: Nat, +m: Nat, +v: Mm.Buffers, h: Place(two, a, m, v), +j: Nat, +lt: Li.Le(1n+j, m)) -> W.In(v, 1, Gr.U(Nat.add(Pr.Note1(two, a), j))):
  Pw.room.in(v, 1, Nat.add(Pr.Note1(two, a), m), h, Nat.add(Pr.Note1(two, a), j), Tw.inner(m, Pr.Note1(two, a), j, lt))

# a write to the other buffer, or behind j
def base.do(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +i: U32, +x: U32, h: Pr.Base(vs, v, two, a, b), +hi: W.In(v, 1, i)) -> Pr.Base(vs, St.Do(v, 1, i, x), two, a, b):
  (hv, (hp, hb)) = h
  +y = Gr.U(Nat.add(Sl.Slice.links(two), 119n))
  +u = St.Do(v, 1, i, x)
  (hv, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, y), Me.Read(v, 0, y), Some{Gr.U(Nat.mul(8n, a))}, Pp.stays(v, 1, i, x, 0, y, hi, {==}), hp),
    Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(54n)), Me.Read(v, 0, Gr.U(54n)), Some{Gr.U(Nat.mul(8n, b))}, Pp.stays(v, 1, i, x, 0, Gr.U(54n), hi, {==}), hb)))

def fits.of(+two: Nat, +a: Nat, +m: Nat, +v: Mm.Buffers, h: Place(two, a, m, v), +j: Nat, +lt: Li.Le(1n+j, m)) -> Pc.Fits(Nat.add(Pr.Note1(two, a), j)):
  Tw.fits.at(m, Pr.Note1(two, a), j, Tw.room.fits(v, 1, Nat.add(Pr.Note1(two, a), m), h), lt)

# how many words from j on, up to m
def Fill(xs: Le.Sets(), +j: Nat, +m: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{_, rest}:
      K.P2(Li.Le(1n+j, m), Fill(rest, 1n+j, m))

# the words before j stay
def outs.stays(xs: Le.Sets(), +two: Nat, +a: Nat, +j: Nat, +m: Nat, +v: Mm.Buffers, +h: Place(two, a, m, v), +c: U32, +y: Nat, +fy: Pc.Fits(y), g: Fill(xs, j, m), +o: Tw.Off(m, Tw.Track{1, 0n, 1, Pr.Note1(two, a)}, j, c, y)) -> {Me.Read(Outs(xs, two, a, j, v), c, Gr.U(y)) == Me.Read(v, c, Gr.U(y)) : Maybe<&2, U32>}:
  match xs g:
    case Nil{} _:
      {==}
    case Con{Le.Known{_, +x}, +rest} Tuple{+lt, gs}:
      +i = Nat.add(Pr.Note1(two, a), j)
      +t = {Tw.Track{1, 0n, 1, Pr.Note1(two, a)} : Tw.Track}
      +hi = place.in(two, a, m, v, h, j, lt)
      +u = St.Do(v, 1, Gr.U(i), x)
      Equal.trans(Maybe<&2, U32>, Me.Read(Outs(rest, two, a, 1n+j, u), c, Gr.U(y)), Me.Read(u, c, Gr.U(y)), Me.Read(v, c, Gr.U(y)),
        outs.stays(rest, two, a, 1n+j, m, u, Pw.room.do(v, 1, Gr.U(i), x, 1, Nat.add(Pr.Note1(two, a), m), h, hi), c, y, fy, gs, Tw.off.next(m, t, j, c, y, o)),
        Pp.stays(v, 1, Gr.U(i), x, c, Gr.U(y), hi, Tw.off.same(m, t, j, c, y, Tw.room.fits(v, 1, Nat.add(Pr.Note1(two, a), m), h), fy, lt, o)))

def do.got(+v: Mm.Buffers, +c: U32, +j: U32, +x: U32, hi: W.In(v, c, j)) -> {Me.Read(St.Do(v, c, j, x), c, j) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(St.Do(v, c, j, x), c, j), Bool.pick(Maybe<&2, U32>, St.Same(c, j, c, j), Some{x}, Me.Read(v, c, j)), St.get.do(v, c, j, x, c, j, hi)) : {_ == Some{x} : Maybe<&2, U32>}
  %Equal.sym(Bool, St.Same(c, j, c, j), True{}, K.and.i(U32.is_eq(c, c), U32.is_eq(j, j), Wo.same(c), Wo.same(j))) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.Read(v, c, j)) == Some{x} : Maybe<&2, U32>}
  {==}

# LEMMA: the parked place says the values
def says(xs: Le.Sets(), +two: Nat, +a: Nat, +j: Nat, +m: Nat, +v: Mm.Buffers, +h: Place(two, a, m, v), g: Fill(xs, j, m)) -> Says(xs, two, a, j, Outs(xs, two, a, j, v)):
  match xs g:
    case Nil{} _:
      Unit{}
    case Con{Le.Known{_, +x}, +rest} Tuple{+lt, +gs}:
      +i = Nat.add(Pr.Note1(two, a), j)
      +hi = place.in(two, a, m, v, h, j, lt)
      +u = St.Do(v, 1, Gr.U(i), x)
      +hu = Pw.room.do(v, 1, Gr.U(i), x, 1, Nat.add(Pr.Note1(two, a), m), h, hi)
      (Equal.trans(Maybe<&2, U32>, Me.Read(Outs(rest, two, a, 1n+j, u), 1, Gr.U(i)), Me.Read(u, 1, Gr.U(i)), Some{x},
        outs.stays(rest, two, a, 1n+j, m, u, hu, 1, i, fits.of(two, a, m, v, h, j, lt), gs, Tw.own.off(m, Tw.Track{1, 0n, 1, Pr.Note1(two, a)}, j)), do.got(v, 1, Gr.U(i), x, hi)),
        says(rest, two, a, 1n+j, m, u, hu, gs))

# LEMMA: the code writes them
def out(xs: Le.Sets(), +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +b: Nat, +j: Nat, +m: Nat, +v: Mm.Buffers, k: Le.Has.all(xs, vs), +f: Pc.Fits(Nat.mul(8n, a)), +hv: Pr.Base(vs, v, two, a, b), +h: Place(two, a, m, v), g: Fill(xs, j, m)) ->
  {Me.Code.run(Some.regs(xs, True{}, j), n, 0, 0, vs, v) == Some{Me.St{vs, Outs(xs, two, a, j, v)}} : Maybe<&2, Me.St>}:
  match xs k g:
    case Nil{} _ _:
      {==}
    case Con{Le.Known{+i, +x}, +rest} Tuple{+kx, ks} Tuple{+lt, gs}:
      +p = Gr.U(Nat.add(Pr.Note1(two, a), j))
      +hi = place.in(two, a, m, v, h, j, lt)
      +u = St.Do(v, 1, p, x)
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Some.regs(Con{Le.Known{i, x}, rest}, True{}, j), n, 0, 0, vs, v), Me.Code.run(Some.regs(rest, True{}, 1n+j), n, 0, 0, vs, u), Some{Me.St{vs, Outs(rest, two, a, 1n+j, u)}},
        regs.cons(i, x, rest, True{}, j, n, vs, v, vs, u, Tu.put.of(1, G.Park.at(Gr.U(j)), G.V(i), Ma.End(), n, vs, v, p, x, Pr.note.at(vs, v, n, two, a, b, hv, f, j), kx, hi)),
        out(rest, vs, n, two, a, b, 1n+j, m, u, ks, f, base.do(vs, v, two, a, b, p, x, hv, hi), Pw.room.do(v, 1, p, x, 1, Nat.add(Pr.Note1(two, a), m), h, hi), gs))

# In
# --

def Ins(xs: Le.Sets(), +vs: Vals()) -> Vals():
  match xs:
    case Nil{}:
      vs
    case Con{Le.Known{+i, +x}, rest}:
      Ins(rest, Me.With(U32, vs, i, 0, x))

# none of the variables is i
def None.is(xs: Le.Sets(), +i: U32) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Le.Known{y, _}, rest}:
      K.P2({U32.is_eq(y, i) == False{} : Bool}, None.is(rest, i))

def ins.stays(xs: Le.Sets(), +vs: Vals(), +i: U32, +x: U32, o: None.is(xs, i), h: Ps.Held(vs, i, x)) -> Ps.Held(Ins(xs, vs), i, x):
  match xs o:
    case Nil{} _:
      h
    case Con{Le.Known{+y, +z}, +rest} Tuple{ne, os}:
      ins.stays(rest, Me.With(U32, vs, y, 0, z), i, x, os, Ps.held.other(vs, y, i, x, z, ne, h))

# the variables are there, each one once
def Slots(xs: Le.Sets(), +vs: Vals()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Le.Known{+y, _}, +rest}:
      K.P2(K.P2(Le.There(vs, y), None.is(rest, y)), Slots(rest, vs))

def slots.with(xs: Le.Sets(), +vs: Vals(), +i: U32, +x: U32, h: Slots(xs, vs)) -> Slots(xs, Me.With(U32, vs, i, 0, x)):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Le.Known{+y, _}, +rest} Tuple{Tuple{t, o}, hs}:
      ((Le.there.with(vs, i, x, y, t), o), slots.with(rest, vs, i, x, hs))

# LEMMA: they have the values
def has(xs: Le.Sets(), +vs: Vals(), h: Slots(xs, vs)) -> Le.Has.all(xs, Ins(xs, vs)):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Le.Known{+y, +x}, +rest} Tuple{Tuple{t, o}, hs}:
      (ins.stays(rest, Me.With(U32, vs, y, 0, x), y, x, o, Le.with.same(vs, y, 0, x, t)), has(rest, Me.With(U32, vs, y, 0, x), slots.with(rest, vs, y, x, hs)))

def base.with(+vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +i: U32, +x: U32, h: Pr.Base(vs, v, two, a, b), n1: {U32.is_eq(i, Ma.Two()) == False{} : Bool}, n2: {U32.is_eq(i, G.Rel()) == False{} : Bool}) -> Pr.Base(Me.With(U32, vs, i, 0, x), v, two, a, b):
  ((ht, hr), hw) = h
  ((Ps.held.other(vs, i, Ma.Two(), Gr.U(two), x, n1, ht), Ps.held.other(vs, i, G.Rel(), Gr.U(Sl.Slice.links(two)), x, n2, hr)), hw)

# LEMMA: the code sets them
def in(xs: Le.Sets(), +vs: Vals(), +n: U32, +two: Nat, +a: Nat, +b: Nat, +j: Nat, +v: Mm.Buffers, k: Says(xs, two, a, j, v), +f: Pc.Fits(Nat.mul(8n, a)), +hv: Pr.Base(vs, v, two, a, b), n1: None.is(xs, Ma.Two()), n2: None.is(xs, G.Rel())) ->
  {Me.Code.run(Some.regs(xs, False{}, j), n, 0, 0, vs, v) == Some{Me.St{Ins(xs, vs), v}} : Maybe<&2, Me.St>}:
  match xs k n1 n2:
    case Nil{} _ _ _:
      {==}
    case Con{Le.Known{+i, +x}, +rest} Tuple{+kx, ks} Tuple{+o1, os1} Tuple{+o2, os2}:
      +ws = Me.With(U32, vs, i, 0, x)
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Some.regs(Con{Le.Known{i, x}, rest}, False{}, j), n, 0, 0, vs, v), Me.Code.run(Some.regs(rest, False{}, 1n+j), n, 0, 0, ws, v), Some{Me.St{Ins(rest, ws), v}},
        regs.cons(i, x, rest, False{}, j, n, vs, v, ws, v, Tu.set.of(i, Sh.Exp.at{1, G.Park.at(Gr.U(j))}, Ma.End(), n, vs, v, x, Pr.word(G.Park.at(Gr.U(j)), n, vs, v, 1, Gr.U(Nat.add(Pr.Note1(two, a), j)), x, Pr.note.at(vs, v, n, two, a, b, hv, f, j), kx))),
        in(rest, ws, n, two, a, b, 1n+j, v, ks, f, base.with(vs, v, two, a, b, i, x, hv, o1, o2), os1, os2))

def base.ins(+xs: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, h: Pr.Base(vs, v, two, a, b), n1: None.is(xs, Ma.Two()), n2: None.is(xs, G.Rel())) -> Pr.Base(Ins(xs, vs), v, two, a, b):
  ((ht, hr), hw) = h
  ((ins.stays(xs, vs, Ma.Two(), Gr.U(two), n1, ht), ins.stays(xs, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), n2, hr)), hw)

def base.outs(xs: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +j: Nat, +m: Nat, h: Pr.Base(vs, v, two, a, b), +p: Place(two, a, m, v), g: Fill(xs, j, m)) -> Pr.Base(vs, Outs(xs, two, a, j, v), two, a, b):
  match xs g:
    case Nil{} _:
      h
    case Con{Le.Known{_, +x}, +rest} Tuple{+lt, gs}:
      +i = Gr.U(Nat.add(Pr.Note1(two, a), j))
      +hi = place.in(two, a, m, v, p, j, lt)
      base.outs(rest, vs, St.Do(v, 1, i, x), two, a, b, 1n+j, m, base.do(vs, v, two, a, b, i, x, h, hi), Pw.room.do(v, 1, i, x, 1, Nat.add(Pr.Note1(two, a), m), p, hi), gs)
