# The steps of Machine/proofs/bulk_spec.bend are Rt.slide
# =======================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Code/impl.bend as Cd
import ../../../../Compiler/Runtime/proofs/lane_slide.bend as Ls
import ./rel.bend as Re
import ./head.bend as Hd
import ./state.bend as St
import ./refs.bend as Rf
import ./cells.bend as Ce
import ./slide_spec.bend as Ss
import ./slide_word.bend as Sw
import ./slide_cells.bend as Sc

def Sized(+m: Mm.Buffers, +q: Nat) -> Data:
  {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}

def Pages(+q: Nat) -> Data:
  {N.fits(Nms.n16(), q) == True{} : Bool}

def fit.in(+a: Nat, +q: Nat, +fq: Pages(q), h: Li.Le(a, Q.times2(13n, q))) -> Sw.Fit(a):
  Dou.fits.times2(3n, Nms.n29(), a, N.fits.le(Nms.n29(), a, Q.times2(13n, q), h, Dou.fits.times2(13n, Nms.n16(), q, fq)))

# One step
# --------

# the step reads the halves of the word i, and writes those of the word after the round to j
def One(+n: Re.Nums, +q: Nat, +ws: Sc.Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat) -> Type:
  Sigma<&1, &1, Mm.Buffers, +m2 => B.Both({B.Slide.step(B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)) == Some{B.Slide{m2, Cd.Low8(1n+i), Cd.Low8(1n+j)}} : Maybe<&2, B.Slide>},
    B.Both(K.P2(Ss.Cells(n, Nt.Wds.set(ws, j, Ls.Shift.word(Nat.sub(i, j), to, top, Nt.Mem.get(ws, i))), m2), Sized(m2, q)), Ss.Else(m, m2, j, 1n)))>

def cell.get(+m: Mm.Buffers, +i: Nat, +lo: U32, +hi: U32, +f: Sw.Fit(i), h: W.Holds(m, 1, St.At(i), lo, hi)) -> {B.Cell.get(m, Cd.Low8(i)) == Some{B.Two{lo, hi}} : Maybe<&2, B.Two>}:
  (a, b) = h
  %Equal.sym(U32, O.Right(Cd.Low8(i), 2n), St.At(i), Rf.low8.right2(i, f)) : {B.Two.of(Me.Read(m, 1, _), Me.Read(m, 1, U32.add(_, 1))) == Some{B.Two{lo, hi}} : Maybe<&2, B.Two>}
  %Equal.sym(Maybe<&2, U32>, Me.Read(m, 1, St.At(i)), Some{lo}, a) : {B.Two.of(_, Me.Read(m, 1, U32.add(St.At(i), 1))) == Some{B.Two{lo, hi}} : Maybe<&2, B.Two>}
  %Equal.sym(Maybe<&2, U32>, Me.Read(m, 1, U32.add(St.At(i), 1)), Some{hi}, b) : {B.Two.of(Some{lo}, _) == Some{B.Two{lo, hi}} : Maybe<&2, B.Two>}
  {==}

def next(+i: Nat) -> {U32.add(Cd.Low8(i), 8) == Cd.Low8(1n+i) : U32}:
  Ce.low8.add(i, 1n)

def step.eq(+m: Mm.Buffers, +m2: Mm.Buffers, +i: Nat, +j: Nat, +to: U32, +top: U32, +lo: U32, +hi: U32, +t: B.Two, +g: {B.Cell.get(m, Cd.Low8(i)) == Some{B.Two{lo, hi}} : Maybe<&2, B.Two>},
  +e: {B.Slide.moved(B.Two{lo, hi}, to, top, Cd.Low8(i), Cd.Low8(j)) == t : B.Two}, +p: {B.Cell.set(m, Cd.Low8(j), t) == Some{m2} : Sc.Mb()}) ->
  {B.Slide.step(B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, to, top) == Some{B.Slide{m2, Cd.Low8(1n+i), Cd.Low8(1n+j)}} : Maybe<&2, B.Slide>}:
  %next(i) : {B.Slide.step(B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, to, top) == Some{B.Slide{m2, _, Cd.Low8(1n+j)}} : Maybe<&2, B.Slide>}
  %next(j) : {B.Slide.step(B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, to, top) == Some{B.Slide{m2, U32.add(Cd.Low8(i), 8), _}} : Maybe<&2, B.Slide>}
  %Equal.sym(Maybe<&2, B.Two>, B.Cell.get(m, Cd.Low8(i)), Some{B.Two{lo, hi}}, g) :
    {Maybe.bind(&2, B.Two, B.Slide, _, +w => Maybe.map(&2, Mm.Buffers, B.Slide, n => B.Slide{n, U32.add(Cd.Low8(i), 8), U32.add(Cd.Low8(j), 8)}, B.Cell.set(m, Cd.Low8(j), B.Slide.moved(w, to, top, Cd.Low8(i), Cd.Low8(j))))) ==
      Some{B.Slide{m2, U32.add(Cd.Low8(i), 8), U32.add(Cd.Low8(j), 8)}} : Maybe<&2, B.Slide>}
  %Equal.sym(B.Two, B.Slide.moved(B.Two{lo, hi}, to, top, Cd.Low8(i), Cd.Low8(j)), t, e) :
    {Maybe.map(&2, Mm.Buffers, B.Slide, n => B.Slide{n, U32.add(Cd.Low8(i), 8), U32.add(Cd.Low8(j), 8)}, B.Cell.set(m, Cd.Low8(j), _)) == Some{B.Slide{m2, U32.add(Cd.Low8(i), 8), U32.add(Cd.Low8(j), 8)}} : Maybe<&2, B.Slide>}
  %Equal.sym(Sc.Mb(), B.Cell.set(m, Cd.Low8(j), t), Some{m2}, p) :
    {Maybe.map(&2, Mm.Buffers, B.Slide, n => B.Slide{n, U32.add(Cd.Low8(i), 8), U32.add(Cd.Low8(j), 8)}, _) == Some{B.Slide{m2, U32.add(Cd.Low8(i), 8), U32.add(Cd.Low8(j), 8)}} : Maybe<&2, B.Slide>}
  {==}

def one.put(+n: Re.Nums, +q: Nat, +ws: Sc.Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +lo: U32, +hi: U32, +l: U32, +h: U32, +cells: Ss.Cells(n, ws, m), +sz: Sized(m, q), +fq: Pages(q), +hl: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +lj: Li.Le(1n+j, Q.times2(13n, q)), +g: {B.Cell.get(m, Cd.Low8(i)) == Some{B.Two{lo, hi}} : Maybe<&2, B.Two>},
  +e: {B.Slide.moved(B.Two{lo, hi}, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j)) == B.Two{l, h} : B.Two}, +hw: Re.Seen(n, Ls.Shift.word(Nat.sub(i, j), to, top, Nt.Mem.get(ws, i)), l, h), c: W.Can.two(m, 1, St.At(j), l, h)) -> One(n, q, ws, m, i, j, to, top):
  (+m2, +p) = c
  +v = Ls.Shift.word(Nat.sub(i, j), to, top, Nt.Mem.get(ws, i))
  +jl = K.le.trans(j, 1n+j, Q.times2(13n, q), K.le.succ(j, j, K.le.refl(j)), lj)
  +f29 = N.fits.le(Nms.n29(), j, Q.times2(13n, q), jl, Dou.fits.times2(13n, Nms.n16(), q, fq))
  +sz2 = {Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 1, St.At(j), l, h, m2, 1, p), sz) : Sized(m2, q)}
  (m2, (step.eq(m, m2, i, j, Cd.Low8(to), Cd.Low8(top), lo, hi, B.Two{l, h}, g, e,
      (%Equal.sym(U32, O.Right(Cd.Low8(j), 2n), St.At(j), Rf.low8.right2(j, fit.in(j, q, fq, jl))) : {T.Puts(m, 1, _, l, h) == Some{m2} : Sc.Mb()}; p)),
    ((Rf.words.put.set(ws, j, m, 1, q, l, h, m2, n, v, 0n, (%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : W.Put(m, 1, St.At(_), l, h, m2); p), sz2, fq,
        (%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : Li.Le(1n+_, Q.times2(13n, q)); lj),
        (%Equal.sym(Nat, Nat.add(Nv.Wds.length(ws), 0n), Nv.Wds.length(ws), K.add.zero(Nv.Wds.length(ws))) : {N.fits(Nms.n31(), _) == True{} : Bool}; hl), Hd.seen.is(n, v, l, h, hw), cells), sz2),
      Sc.else.one(m, m2, j, l, h, N.fits.more(Nms.n29(), 2n, j, f29), p))))

def one.two(+n: Re.Nums, +q: Nat, +ws: Sc.Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +lo: U32, +hi: U32, t: B.Two, +cells: Ss.Cells(n, ws, m), +sz: Sized(m, q), +fq: Pages(q), +hl: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +lj: Li.Le(1n+j, Q.times2(13n, q)), +g: {B.Cell.get(m, Cd.Low8(i)) == Some{B.Two{lo, hi}} : Maybe<&2, B.Two>},
  e: {B.Slide.moved(B.Two{lo, hi}, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j)) == t : B.Two}, hw: Sw.Halves(n, Ls.Shift.word(Nat.sub(i, j), to, top, Nt.Mem.get(ws, i)), t)) -> One(n, q, ws, m, i, j, to, top):
  match t:
    case B.Two{+l, +h}:
      one.put(n, q, ws, m, i, j, to, top, lo, hi, l, h, cells, sz, fq, hl, lj, g, e, hw, Rf.buf.can(m, 1, q, j, l, h, sz, fq, lj))

def one.has(+n: Re.Nums, +q: Nat, +ws: Sc.Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +b: Bool, +cells: Ss.Cells(n, ws, m), +sz: Sized(m, q), +fq: Pages(q), +lq: Li.Le(top, Q.times2(13n, q)), +hl: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +li: Li.Le(1n+i, top), +ji: Li.Le(j, i), +most: Li.Le(Nat.sub(i, j), to), +low: Li.Le(to, top), +run: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, i), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>},
  has: St.Has(n, Nt.Mem.get(ws, i), m, 1, i)) -> One(n, q, ws, m, i, j, to, top):
  (+lo, has1) = has
  (+hi, has2) = has1
  (his, holds) = has2
  +lt = K.le.trans(1n+i, top, Q.times2(13n, q), li, lq)
  +fi = fit.in(i, q, fq, K.le.trans(i, 1n+i, Q.times2(13n, q), K.le.succ(i, i, K.le.refl(i)), lt))
  one.two(n, q, ws, m, i, j, to, top, lo, hi, B.Slide.moved(B.Two{lo, hi}, Cd.Low8(to), Cd.Low8(top), Cd.Low8(i), Cd.Low8(j)), cells, sz, fq, hl, K.le.trans(1n+j, 1n+i, Q.times2(13n, q), ji, lt),
    cell.get(m, i, lo, hi, fi, holds), {==},
    Sw.moved.is(n, Nt.Mem.get(ws, i), lo, hi, b, i, j, to, top, his, run, ji, most, fit.in(to, q, fq, K.le.trans(to, top, Q.times2(13n, q), low, lq)), fit.in(top, q, fq, lq)))

def one.of(+n: Re.Nums, +q: Nat, +ws: Sc.Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +cells: Ss.Cells(n, ws, m), +sz: Sized(m, q), +fq: Pages(q), +lq: Li.Le(top, Q.times2(13n, q)), +hl: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +li: Li.Le(1n+i, top), +ji: Li.Le(j, i), +most: Li.Le(Nat.sub(i, j), to), +low: Li.Le(to, top), a: Sigma<&2, &2, Bool, b => {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, i), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}>,
  has: St.Has(n, Nt.Mem.get(ws, i), m, 1, i)) -> One(n, q, ws, m, i, j, to, top):
  (+b, +run) = a
  one.has(n, q, ws, m, i, j, to, top, b, cells, sz, fq, lq, hl, li, ji, most, low, run, has)

# Many steps
# ----------

def End(+n: Re.Nums, +k: Nat, +d: Nat, +ws: Sc.Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat) -> Type:
  Sigma<&1, &1, Mm.Buffers, +m2 => B.Both({B.Slide.steps(k, B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)) == Some{B.Slide{m2, Cd.Low8(Nat.add(d, i)), Cd.Low8(Nat.add(d, j))}} : Maybe<&2, B.Slide>},
    B.Both(Ss.Cells(n, Ss.Down(d, Nat.sub(i, j), to, top, ws, i, j), m2), Ss.Else(m, m2, j, d)))>

def else.none(+m: Mm.Buffers, +j: Nat) -> Ss.Else(m, m, j, 0n):
  +b => +o => +u => {==}

def none(+n: Re.Nums, +k: Nat, +ws: Sc.Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +e: {B.Slide.steps(k, B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)) == Some{B.Slide{m, Cd.Low8(i), Cd.Low8(j)}} : Maybe<&2, B.Slide>}, +cells: Ss.Cells(n, ws, m)) ->
  End(n, k, 0n, ws, m, i, j, to, top):
  (m, (e, (cells, else.none(m, j))))

def lt.no(a: Nat, b: Nat, h: Li.Le(b, a)) -> {Nat.is_lt(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+p:
      K.ff({Nat.is_lt(0n, 1n+p) == False{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      lt.no(p, q, h)

def last(+p: Nat, +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +fi: Sw.Fit(i), +fp: Sw.Fit(top), +le: Li.Le(top, i)) ->
  {B.Slide.steps(1n+p, B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)) == Some{B.Slide{m, Cd.Low8(i), Cd.Low8(j)}} : Maybe<&2, B.Slide>}:
  %Equal.sym(Bool, U32.is_lt(Cd.Low8(i), Cd.Low8(top)), False{}, Equal.trans(Bool, U32.is_lt(Cd.Low8(i), Cd.Low8(top)), Nat.is_lt(i, top), False{}, Sw.low8.lt(i, top, fi, fp), lt.no(i, top, le))) :
    {Bool.pick(Maybe<&2, B.Slide>, _, Maybe.bind(&2, B.Slide, B.Slide, B.Slide.step(B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)), +r => B.Slide.steps(p, r, Cd.Low8(to), Cd.Low8(top))), Some{B.Slide{m, Cd.Low8(i), Cd.Low8(j)}}) ==
      Some{B.Slide{m, Cd.Low8(i), Cd.Low8(j)}} : Maybe<&2, B.Slide>}
  {==}

def more(+p: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +r: B.Slide, +fi: Sw.Fit(i), +fp: Sw.Fit(top), +lt: Li.Le(1n+i, top),
  +e: {B.Slide.step(B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)) == Some{B.Slide{m1, Cd.Low8(1n+i), Cd.Low8(1n+j)}} : Maybe<&2, B.Slide>},
  +g: {B.Slide.steps(p, B.Slide{m1, Cd.Low8(1n+i), Cd.Low8(1n+j)}, Cd.Low8(to), Cd.Low8(top)) == Some{r} : Maybe<&2, B.Slide>}) ->
  {B.Slide.steps(1n+p, B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)) == Some{r} : Maybe<&2, B.Slide>}:
  %Equal.sym(Bool, U32.is_lt(Cd.Low8(i), Cd.Low8(top)), True{}, Equal.trans(Bool, U32.is_lt(Cd.Low8(i), Cd.Low8(top)), Nat.is_lt(i, top), True{}, Sw.low8.lt(i, top, fi, fp), K.le.lt(i, top, lt))) :
    {Bool.pick(Maybe<&2, B.Slide>, _, Maybe.bind(&2, B.Slide, B.Slide, B.Slide.step(B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)), +r0 => B.Slide.steps(p, r0, Cd.Low8(to), Cd.Low8(top))), Some{B.Slide{m, Cd.Low8(i), Cd.Low8(j)}}) == Some{r} : Maybe<&2, B.Slide>}
  %Equal.sym(Maybe<&2, B.Slide>, B.Slide.step(B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)), Some{B.Slide{m1, Cd.Low8(1n+i), Cd.Low8(1n+j)}}, e) :
    {Maybe.bind(&2, B.Slide, B.Slide, _, +r0 => B.Slide.steps(p, r0, Cd.Low8(to), Cd.Low8(top))) == Some{r} : Maybe<&2, B.Slide>}
  g

def join(+n: Re.Nums, +p: Nat, +d: Nat, +ws: Sc.Ws(), +m: Mm.Buffers, +m1: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +fi: Sw.Fit(i), +fp: Sw.Fit(top), +lt: Li.Le(1n+i, top),
  +e: {B.Slide.step(B.Slide{m, Cd.Low8(i), Cd.Low8(j)}, Cd.Low8(to), Cd.Low8(top)) == Some{B.Slide{m1, Cd.Low8(1n+i), Cd.Low8(1n+j)}} : Maybe<&2, B.Slide>}, f: Ss.Else(m, m1, j, 1n),
  h: End(n, p, d, Nt.Wds.set(ws, j, Ls.Shift.word(Nat.sub(i, j), to, top, Nt.Mem.get(ws, i))), m1, 1n+i, 1n+j, to, top)) -> End(n, 1n+p, 1n+d, ws, m, i, j, to, top):
  (+m2, h1) = h
  (+g, h2) = h1
  (cells, els) = h2
  +g2 = {(%K.add.succ(d, i) : {B.Slide.steps(p, B.Slide{m1, Cd.Low8(1n+i), Cd.Low8(1n+j)}, Cd.Low8(to), Cd.Low8(top)) == Some{B.Slide{m2, Cd.Low8(_), Cd.Low8(1n+Nat.add(d, j))}} : Maybe<&2, B.Slide>};
    %K.add.succ(d, j) : {B.Slide.steps(p, B.Slide{m1, Cd.Low8(1n+i), Cd.Low8(1n+j)}, Cd.Low8(to), Cd.Low8(top)) == Some{B.Slide{m2, Cd.Low8(Nat.add(d, 1n+i)), Cd.Low8(_)}} : Maybe<&2, B.Slide>}; g) :
    {B.Slide.steps(p, B.Slide{m1, Cd.Low8(1n+i), Cd.Low8(1n+j)}, Cd.Low8(to), Cd.Low8(top)) == Some{B.Slide{m2, Cd.Low8(1n+Nat.add(d, i)), Cd.Low8(1n+Nat.add(d, j))}} : Maybe<&2, B.Slide>}}
  (m2, (more(p, m, m1, i, j, to, top, B.Slide{m2, Cd.Low8(1n+Nat.add(d, i)), Cd.Low8(1n+Nat.add(d, j))}, fi, fp, lt, e, g2), (cells, Sc.else.more(m, m1, m2, j, d, f, els))))

def go(+n: Re.Nums, +p: Nat, +d: Nat, +q: Nat, +ws: Sc.Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +fi: Sw.Fit(i), +fp: Sw.Fit(top), +lt: Li.Le(1n+i, top), o: One(n, q, ws, m, i, j, to, top),
  rest: @+m1: Mm.Buffers -> @+c: Ss.Cells(n, Nt.Wds.set(ws, j, Ls.Shift.word(Nat.sub(i, j), to, top, Nt.Mem.get(ws, i))), m1) -> @+z: Sized(m1, q) -> End(n, p, d, Nt.Wds.set(ws, j, Ls.Shift.word(Nat.sub(i, j), to, top, Nt.Mem.get(ws, i))), m1, 1n+i, 1n+j, to, top)) ->
  End(n, 1n+p, 1n+d, ws, m, i, j, to, top):
  (+m1, o1) = o
  (+e, o2) = o1
  (o3, f) = o2
  (+cells2, +sz2) = o3
  join(n, p, d, ws, m, m1, i, j, to, top, fi, fp, lt, e, f, rest(m1, cells2, sz2))

def steps(k: Nat, c: Nat, +n: Re.Nums, +q: Nat, +ws: Sc.Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +cells: Ss.Cells(n, ws, m), +sz: Sized(m, q), +fq: Pages(q), +lq: Li.Le(top, Q.times2(13n, q)), +hl: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +left: {Nat.add(c, i) == top : Nat}, +ji: Li.Le(j, i), +most: Li.Le(Nat.sub(i, j), to), +low: Li.Le(to, top), +asks: Ss.Asks(c, ws, i)) -> End(n, k, Nat.min(k, c), ws, m, i, j, to, top):
  match k c:
    case 0n _:
      none(n, 0n, ws, m, i, j, to, top, {==}, cells)
    case 1n+(+p) 0n:
      +ti = {(%Equal.sym(Nat, i, top, left) : Li.Le(top, _); K.le.refl(top)) : Li.Le(top, i)}
      +fp = fit.in(top, q, fq, lq)
      none(n, 1n+p, ws, m, i, j, to, top, last(p, m, i, j, to, top, (%Equal.sym(Nat, i, top, left) : Sw.Fit(_); fp), fp, ti), cells)
    case 1n+(+p) 1n+(+r):
      +lt = {(%left : Li.Le(1n+i, _); K.le.right(r, i)) : Li.Le(1n+i, top)}
      +a1 = K.p2.fst(Sigma<&2, &2, Bool, b => {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, i), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}>, Ss.Asks(r, ws, 1n+i), asks)
      +a2 = K.p2.snd(Sigma<&2, &2, Bool, b => {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(ws, i), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}>, Ss.Asks(r, ws, 1n+i), asks)
      +lt2 = K.le.trans(1n+i, top, Q.times2(13n, q), lt, lq)
      +il = K.le.trans(i, 1n+i, Q.times2(13n, q), K.le.succ(i, i, K.le.refl(i)), lt2)
      +v = Ls.Shift.word(Nat.sub(i, j), to, top, Nt.Mem.get(ws, i))
      go(n, p, Nat.min(p, r), q, ws, m, i, j, to, top, fit.in(i, q, fq, il), fit.in(top, q, fq, lq), lt,
        one.of(n, q, ws, m, i, j, to, top, cells, sz, fq, lq, hl, lt, ji, most, low, a1, Ce.mem.get.has(ws, i, n, m, q, sz, fq, lt2, cells)),
        +m1 => +cells2 => +sz2 => steps(p, r, n, q, Nt.Wds.set(ws, j, v), m1, 1n+i, 1n+j, to, top, cells2, sz2, fq, lq, Ce.wds.set.fits31(ws, j, v, q, fq, K.le.trans(1n+j, 1n+i, Q.times2(13n, q), ji, lt2), hl),
          Equal.trans(Nat, Nat.add(r, 1n+i), 1n+Nat.add(r, i), top, K.add.succ(r, i), left), ji, most, low, Sc.asks.move(r, ws, j, v, 1n+i, ji, a2)))

def means.room(+n: Re.Nums, +k: Nat, +c: Nat, +q: Nat, +ws: Sc.Ws(), +m: Mm.Buffers, +i: Nat, +j: Nat, +to: Nat, +top: Nat, +cells: Ss.Cells(n, ws, m), room: Ss.Room(m, q, top, ws),
  +left: {Nat.add(c, i) == top : Nat}, +ji: Li.Le(j, i), +most: Li.Le(Nat.sub(i, j), to), +low: Li.Le(to, top), +asks: Ss.Asks(c, ws, i)) -> End(n, k, Nat.min(k, c), ws, m, i, j, to, top):
  (+sz, room1) = room
  (+fq, room2) = room1
  (+lq, +hl) = room2
  steps(k, c, n, q, ws, m, i, j, to, top, cells, sz, fq, lq, hl, left, ji, most, low, asks)

def means() -> Ss.Slide.means():
  +n => +k => +c => +q => +ws => +m => +i => +j => +to => +top => cells => room => left => down => most => low => asks =>
    means.room(n, k, c, q, ws, m, i, j, to, top, cells, room, left, down, most, low, asks)
