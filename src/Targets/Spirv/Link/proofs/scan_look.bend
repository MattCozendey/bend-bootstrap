# The steps of Machine/proofs/bulk_spec.bend are Rt.scan: one look
# ================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Runtime/proofs/gc_move.bend as Mv
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../../../Compiler/Runtime/proofs/scan_code.bend as Co
import ../../../shared/word.bend as Wo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./state.bend as St
import ./refs.bend as Rf
import ./tests.bend as Te
import ./cells.bend as Ce
import ./slide_spec.bend as Ss
import ./slide_word.bend as Sw
import ./slide_cells.bend as Sc
import ./slide_means.bend as Sm
import ./scan_spec.bend as Sp
import ./scan_word.bend as Wr

def Mb() -> Data:
  Maybe<&2, Mm.Buffers>

# What changes
# ------------

def far.none(+m: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat) -> Sp.Else(m, m, lo, hi, base, end):
  +b => +o => out => {==}

def far.more(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, f: Sp.Else(m, m1, lo, hi, base, end), g: Sp.Else(m1, m2, lo, hi, base, end)) -> Sp.Else(m, m2, lo, hi, base, end):
  +b => +o => +out => Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, o), Me.Read(m1, b, o), Me.Read(m, b, o), g(b, o, out), f(b, o, out))

def off.way(+b: U32, +o: U32, +lo: Nat, +hi: Nat, +a: Nat, +d: Nat, +la: Li.Le(lo, a), +ha: Li.Le(Nat.add(d, a), hi), h: Sp.Off(o, lo, hi)) -> Sc.Way(b, o, Nat.double(a), Nat.double(Nat.add(d, a))):
  match h:
    case Inl{e}:
      Inr{Inl{K.le.trans(1n+U32.to_nat(o), Nat.double(lo), Nat.double(a), e, Sc.double.le(lo, a, la))}}
    case Inr{e}:
      Inr{Inr{K.le.trans(Nat.double(Nat.add(d, a)), Nat.double(hi), U32.to_nat(o), Sc.double.le(Nat.add(d, a), hi, ha), e)}}

def way.old(+b: U32, +o: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +a: Nat, +d: Nat, +la: Li.Le(lo, a), +ha: Li.Le(Nat.add(d, a), hi), h: Either<&2, &2, {U32.is_eq(b, 1) == False{} : Bool}, K.P2(Sp.Off(o, lo, hi), Sp.Off(o, base, end))>) ->
  Sc.Way(b, o, Nat.double(a), Nat.double(Nat.add(d, a))):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{(x, _)}:
      off.way(b, o, lo, hi, a, d, la, ha, x)

def way.new(+b: U32, +o: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +a: Nat, +d: Nat, +la: Li.Le(base, a), +ha: Li.Le(Nat.add(d, a), end), h: Either<&2, &2, {U32.is_eq(b, 1) == False{} : Bool}, K.P2(Sp.Off(o, lo, hi), Sp.Off(o, base, end))>) ->
  Sc.Way(b, o, Nat.double(a), Nat.double(Nat.add(d, a))):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{(_, x)}:
      off.way(b, o, base, end, a, d, la, ha, x)

def far.old(+m: Mm.Buffers, +m2: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +a: Nat, +d: Nat, +la: Li.Le(lo, a), +ha: Li.Le(Nat.add(d, a), hi), f: Ss.Else(m, m2, a, d)) -> Sp.Else(m, m2, lo, hi, base, end):
  +b => +o => h => f(b, o, Sc.out(b, o, a, d, way.old(b, o, lo, hi, base, end, a, d, la, ha, h)))

def far.new(+m: Mm.Buffers, +m2: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +a: Nat, +d: Nat, +la: Li.Le(base, a), +ha: Li.Le(Nat.add(d, a), end), f: Ss.Else(m, m2, a, d)) -> Sp.Else(m, m2, lo, hi, base, end):
  +b => +o => h => f(b, o, Sc.out(b, o, a, d, way.new(b, o, lo, hi, base, end, a, d, la, ha, h)))

# A store, and the copy of a cell
# -------------------------------

# the step r succeeds, and leaves the words ws; d words from a on are new
def Left(+n: Re.Nums, +q: Nat, +m: Mm.Buffers, +r: Mb(), +ws: S.Ws(), +a: Nat, +d: Nat) -> Type:
  Sigma<&1, &1, Mm.Buffers, +m2 => B.Both({r == Some{m2} : Mb()}, B.Both(Sp.Good(n, q, ws, m2), Ss.Else(m, m2, a, d)))>

def put.of(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +v: Nt.Wd, +l: U32, +h: U32, good: Sp.Good(n, q, ws, m), +la: Li.Le(1n+a, Q.times2(13n, q)), +hv: Re.Is(n, v, l, h), c: W.Can.two(m, 1, St.At(a), l, h)) -> Left(n, q, m, B.Cell.set(m, Cd.Low8(a), B.Two{l, h}), Nt.Wds.set(ws, a, v), a, 1n):
  (+cells, good1) = good
  (+sz, +hl) = good1
  (+m2, +p) = c
  +al = K.le.trans(a, 1n+a, Q.times2(13n, q), K.le.succ(a, a, K.le.refl(a)), la)
  +f29 = N.fits.le(Nms.n29(), a, Q.times2(13n, q), al, Dou.fits.times2(13n, Nms.n16(), q, fq))
  +sz2 = {Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 1, St.At(a), l, h, m2, 1, p), sz) : Sm.Sized(m2, q)}
  (m2, ((%Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), Rf.low8.right2(a, Sm.fit.in(a, q, fq, al))) : {T.Puts(m, 1, _, l, h) == Some{m2} : Mb()}; p),
    ((Rf.words.put.set(ws, a, m, 1, q, l, h, m2, n, v, 0n, (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : W.Put(m, 1, St.At(_), l, h, m2); p), sz2, fq,
        (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : Li.Le(1n+_, Q.times2(13n, q)); la),
        (%Equal.sym(Nat, Nat.add(Nv.Wds.length(ws), 0n), Nv.Wds.length(ws), K.add.zero(Nv.Wds.length(ws))) : {N.fits(Nms.n31(), _) == True{} : Bool}; hl), hv, cells), (sz2, Ce.wds.set.fits31(ws, a, v, q, fq, la, hl))),
      Sc.else.one(m, m2, a, l, h, N.fits.more(Nms.n29(), 2n, a, f29), p))))

def size.of(+n: Re.Nums, +q: Nat, +ws: S.Ws(), +m: Mm.Buffers, good: Sp.Good(n, q, ws, m)) -> Sm.Sized(m, q):
  (_, good1) = good
  (sz, _) = good1
  sz

def put(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +v: Nt.Wd, +l: U32, +h: U32, +good: Sp.Good(n, q, ws, m), +la: Li.Le(1n+a, Q.times2(13n, q)), +hv: Re.Is(n, v, l, h)) -> Left(n, q, m, B.Cell.set(m, Cd.Low8(a), B.Two{l, h}), Nt.Wds.set(ws, a, v), a, 1n):
  put.of(n, q, fq, ws, m, a, v, l, h, good, la, hv, Rf.buf.can(m, 1, q, a, l, h, size.of(n, q, ws, m, good), fq, la))

def has(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +a: Nat, +good: Sp.Good(n, q, ws, m), +la: Li.Le(1n+a, Q.times2(13n, q))) -> St.Has(n, Nt.Mem.get(ws, a), m, 1, a):
  Ce.mem.get.has(ws, a, n, m, q, size.of(n, q, ws, m, good), fq, la, K.p2.fst(Ss.Cells(n, ws, m), K.P2(Sm.Sized(m, q), {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool}), good))

def copy.eq(+p: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +b: Nat, +c: Nat, +lo: U32, +hi: U32, +r: Mb(), +g: {B.Cell.get(m, Cd.Low8(b)) == Some{B.Two{lo, hi}} : Maybe<&2, B.Two>}, +s: {B.Cell.set(m, Cd.Low8(c), B.Two{lo, hi}) == Some{m1} : Mb()},
  +e: {B.Copy(p, m1, Cd.Low8(1n+b), Cd.Low8(1n+c)) == r : Mb()}) -> {B.Copy(1n+p, m, Cd.Low8(b), Cd.Low8(c)) == r : Mb()}:
  %Equal.sym(Maybe<&2, B.Two>, B.Cell.get(m, Cd.Low8(b)), Some{B.Two{lo, hi}}, g) : {Maybe.bind(&2, B.Two, Mm.Buffers, _, w => Maybe.bind(&2, Mm.Buffers, Mm.Buffers, B.Cell.set(m, Cd.Low8(c), w), +z => B.Copy(p, z, U32.add(Cd.Low8(b), 8), U32.add(Cd.Low8(c), 8)))) == r : Mb()}
  %Equal.sym(Mb(), B.Cell.set(m, Cd.Low8(c), B.Two{lo, hi}), Some{m1}, s) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, +z => B.Copy(p, z, U32.add(Cd.Low8(b), 8), U32.add(Cd.Low8(c), 8))) == r : Mb()}
  %Equal.sym(U32, U32.add(Cd.Low8(b), 8), Cd.Low8(1n+b), Sm.next(b)) : {B.Copy(p, m1, _, U32.add(Cd.Low8(c), 8)) == r : Mb()}
  %Equal.sym(U32, U32.add(Cd.Low8(c), 8), Cd.Low8(1n+c), Sm.next(c)) : {B.Copy(p, m1, Cd.Low8(1n+b), _) == r : Mb()}
  e

def copy.last(+n: Re.Nums, +q: Nat, +p: Nat, +ws: S.Ws(), +m: Mm.Buffers, +m1: Mm.Buffers, +b: Nat, +c: Nat, +lo: U32, +hi: U32, +g: {B.Cell.get(m, Cd.Low8(b)) == Some{B.Two{lo, hi}} : Maybe<&2, B.Two>}, +s: {B.Cell.set(m, Cd.Low8(c), B.Two{lo, hi}) == Some{m1} : Mb()}, +le: Li.Le(1n+Nat.add(p, b), c), f: Ss.Else(m, m1, c, 1n),
  h: Left(n, q, m1, B.Copy(p, m1, Cd.Low8(1n+b), Cd.Low8(1n+c)), Cp.Copied(p, Nt.Wds.set(ws, c, Nt.Mem.get(ws, b)), 1n+b, 1n+c), 1n+c, p)) -> Left(n, q, m, B.Copy(1n+p, m, Cd.Low8(b), Cd.Low8(c)), Cp.Copied(1n+p, ws, b, c), c, 1n+p):
  (+m2, h1) = h
  (+e, h2) = h1
  (good, els) = h2
  (m2, (copy.eq(p, m, m1, b, c, lo, hi, Some{m2}, g, s, e), ((%Cp.step(p, ws, b, c, le) : Sp.Good(n, q, _, m2); good), Sc.else.more(m, m1, m2, c, p, f, els))))

def copy.first(+n: Re.Nums, +q: Nat, +p: Nat, +ws: S.Ws(), +m: Mm.Buffers, +b: Nat, +c: Nat, +lo: U32, +hi: U32, +g: {B.Cell.get(m, Cd.Low8(b)) == Some{B.Two{lo, hi}} : Maybe<&2, B.Two>}, +le: Li.Le(1n+Nat.add(p, b), c),
  h: Left(n, q, m, B.Cell.set(m, Cd.Low8(c), B.Two{lo, hi}), Nt.Wds.set(ws, c, Nt.Mem.get(ws, b)), c, 1n),
  rest: @+m1: Mm.Buffers -> @+gd: Sp.Good(n, q, Nt.Wds.set(ws, c, Nt.Mem.get(ws, b)), m1) -> Left(n, q, m1, B.Copy(p, m1, Cd.Low8(1n+b), Cd.Low8(1n+c)), Cp.Copied(p, Nt.Wds.set(ws, c, Nt.Mem.get(ws, b)), 1n+b, 1n+c), 1n+c, p)) ->
  Left(n, q, m, B.Copy(1n+p, m, Cd.Low8(b), Cd.Low8(c)), Cp.Copied(1n+p, ws, b, c), c, 1n+p):
  (+m1, h1) = h
  (+s, h2) = h1
  (+good, f) = h2
  copy.last(n, q, p, ws, m, m1, b, c, lo, hi, g, s, le, f, rest(m1, good))

def copy.has(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +p: Nat, +ws: S.Ws(), +m: Mm.Buffers, +b: Nat, +c: Nat, +good: Sp.Good(n, q, ws, m), +le: Li.Le(1n+Nat.add(p, b), c), +lc: Li.Le(1n+c, Q.times2(13n, q)), +fb: Sw.Fit(b), h: St.Has(n, Nt.Mem.get(ws, b), m, 1, b),
  rest: @+m1: Mm.Buffers -> @+gd: Sp.Good(n, q, Nt.Wds.set(ws, c, Nt.Mem.get(ws, b)), m1) -> Left(n, q, m1, B.Copy(p, m1, Cd.Low8(1n+b), Cd.Low8(1n+c)), Cp.Copied(p, Nt.Wds.set(ws, c, Nt.Mem.get(ws, b)), 1n+b, 1n+c), 1n+c, p)) ->
  Left(n, q, m, B.Copy(1n+p, m, Cd.Low8(b), Cd.Low8(c)), Cp.Copied(1n+p, ws, b, c), c, 1n+p):
  (+lo, h1) = h
  (+hi, h2) = h1
  (hv, holds) = h2
  copy.first(n, q, p, ws, m, b, c, lo, hi, Sm.cell.get(m, b, lo, hi, fb, holds), le, put(n, q, fq, ws, m, c, Nt.Mem.get(ws, b), lo, hi, good, lc, hv), rest)

# k words of the cell at b go to c, behind it
def copy(k: Nat, +n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +m: Mm.Buffers, +b: Nat, +c: Nat, +good: Sp.Good(n, q, ws, m), +le: Li.Le(Nat.add(k, b), c), +hc: Li.Le(Nat.add(k, c), Q.times2(13n, q))) -> Left(n, q, m, B.Copy(k, m, Cd.Low8(b), Cd.Low8(c)), Cp.Copied(k, ws, b, c), c, k):
  match k:
    case 0n:
      (m, ({==}, (good, Sm.else.none(m, c))))
    case 1n+(+p):
      +lc = K.le.trans(1n+c, 1n+Nat.add(p, c), Q.times2(13n, q), K.le.right(p, c), hc)
      +bc = K.le.trans(1n+b, 1n+Nat.add(p, b), c, K.le.right(p, b), le)
      +lb = K.le.trans(1n+b, c, Q.times2(13n, q), bc, K.le.trans(c, 1n+c, Q.times2(13n, q), K.le.succ(c, c, K.le.refl(c)), lc))
      copy.has(n, q, fq, p, ws, m, b, c, good, le, lc, Sm.fit.in(b, q, fq, K.le.trans(b, 1n+b, Q.times2(13n, q), K.le.succ(b, b, K.le.refl(b)), lb)), has(n, q, fq, ws, m, b, good, lb),
        +m1 => +gd => copy(p, n, q, fq, Nt.Wds.set(ws, c, Nt.Mem.get(ws, b)), m1, 1n+b, 1n+c, gd, (%Equal.sym(Nat, Nat.add(p, 1n+b), 1n+Nat.add(p, b), K.add.succ(p, b)) : Li.Le(_, 1n+c); K.le.succ(1n+Nat.add(p, b), c, le)),
          (%Equal.sym(Nat, Nat.add(p, 1n+c), 1n+Nat.add(p, c), K.add.succ(p, c)) : Li.Le(_, Q.times2(13n, q)); hc)))

# What the shader computes
# ------------------------

def see.eq(+m: Mm.Buffers, +a: U32, +from: U32, +to: U32, +top: U32, +x: U32, +w: B.Two, +z: Bool, +r: Maybe<&2, B.Scan>, +g: {B.Cell.get(m, a) == Some{w} : Maybe<&2, B.Two>}, +i: {B.Two.within(w, from, to) == z : Bool},
  +e: {Bool.pick(Maybe<&2, B.Scan>, z, Maybe.bind(&2, B.Two, B.Scan, B.Cell.get(m, B.Two.low(w)), +f => B.Scan.move(m, a, w, f, top, x)), Some{B.Scan{m, top, x, False{}}}) == r : Maybe<&2, B.Scan>}) -> {B.Scan.see(m, a, from, to, top, x) == r : Maybe<&2, B.Scan>}:
  %Equal.sym(Maybe<&2, B.Two>, B.Cell.get(m, a), Some{w}, g) :
    {Maybe.bind(&2, B.Two, B.Scan, _, +w0 => Bool.pick(Maybe<&2, B.Scan>, B.Two.within(w0, from, to), Maybe.bind(&2, B.Two, B.Scan, B.Cell.get(m, B.Two.low(w0)), +f => B.Scan.move(m, a, w0, f, top, x)), Some{B.Scan{m, top, x, False{}}})) == r : Maybe<&2, B.Scan>}
  %Equal.sym(Bool, B.Two.within(w, from, to), z, i) : {Bool.pick(Maybe<&2, B.Scan>, _, Maybe.bind(&2, B.Two, B.Scan, B.Cell.get(m, B.Two.low(w)), +f => B.Scan.move(m, a, w, f, top, x)), Some{B.Scan{m, top, x, False{}}}) == r : Maybe<&2, B.Scan>}
  e

def cell.eq(+m: Mm.Buffers, +a: U32, +top: U32, +x: U32, +l: U32, +h: U32, +f: B.Two, +r: Maybe<&2, B.Scan>, +g: {B.Cell.get(m, l) == Some{f} : Maybe<&2, B.Two>}, +e: {B.Scan.move(m, a, B.Two{l, h}, f, top, x) == r : Maybe<&2, B.Scan>}) ->
  {Maybe.bind(&2, B.Two, B.Scan, B.Cell.get(m, l), +f0 => B.Scan.move(m, a, B.Two{l, h}, f0, top, x)) == r : Maybe<&2, B.Scan>}:
  %Equal.sym(Maybe<&2, B.Two>, B.Cell.get(m, l), Some{f}, g) : {Maybe.bind(&2, B.Two, B.Scan, _, +f0 => B.Scan.move(m, a, B.Two{l, h}, f0, top, x)) == r : Maybe<&2, B.Scan>}
  e

def old.eq(+m: Mm.Buffers, +m2: Mm.Buffers, +a: U32, +top: U32, +x: U32, +l: U32, +h: U32, +fl: U32, +fh: U32, +i: {B.Two.is_fwd(B.Two{fl, fh}) == True{} : Bool}, +p: {B.Cell.set(m, a, B.Two{fl, h}) == Some{m2} : Mb()}) ->
  {B.Scan.move(m, a, B.Two{l, h}, B.Two{fl, fh}, top, x) == Some{B.Scan{m2, top, x, False{}}} : Maybe<&2, B.Scan>}:
  %Equal.sym(Bool, B.Two.is_fwd(B.Two{fl, fh}), True{}, i) :
    {Bool.pick(Maybe<&2, B.Scan>, _, Maybe.map(&2, Mm.Buffers, B.Scan, r => B.Scan{r, top, x, False{}}, B.Cell.set(m, a, B.Two{fl, h})),
      Maybe.bind(&2, Mm.Buffers, B.Scan, B.Copy(U32.to_nat(B.Two.size(B.Two{l, h}, B.Two{fl, fh})), m, l, top), +c0 => Maybe.bind(&2, Mm.Buffers, B.Scan, B.Cell.set(c0, l, B.Two{top, Wo.High(Wo.Kind.fwd(), 0)}),
        +d0 => Maybe.map(&2, Mm.Buffers, B.Scan, r => B.Scan{r, U32.add(top, O.Left(B.Two.size(B.Two{l, h}, B.Two{fl, fh}), 3n)), x, True{}}, B.Cell.set(d0, a, B.Two{top, h}))))) == Some{B.Scan{m2, top, x, False{}}} : Maybe<&2, B.Scan>}
  %Equal.sym(Mb(), B.Cell.set(m, a, B.Two{fl, h}), Some{m2}, p) : {Maybe.map(&2, Mm.Buffers, B.Scan, r => B.Scan{r, top, x, False{}}, _) == Some{B.Scan{m2, top, x, False{}}} : Maybe<&2, B.Scan>}
  {==}

def new.eq(+m: Mm.Buffers, +c: Mm.Buffers, +d: Mm.Buffers, +m2: Mm.Buffers, +a: U32, +top: U32, +x: U32, +l: U32, +h: U32, +fl: U32, +fh: U32, +k: Nat, +i: {B.Two.is_fwd(B.Two{fl, fh}) == False{} : Bool}, +z: {B.Two.size(B.Two{l, h}, B.Two{fl, fh}) == U32.from_nat(k) : U32}, +tn: {U32.to_nat(U32.from_nat(k)) == k : Nat},
  +p: {B.Copy(k, m, l, top) == Some{c} : Mb()}, +s: {B.Cell.set(c, l, B.Two{top, Wo.High(Wo.Kind.fwd(), 0)}) == Some{d} : Mb()}, +t: {B.Cell.set(d, a, B.Two{top, h}) == Some{m2} : Mb()}) ->
  {B.Scan.move(m, a, B.Two{l, h}, B.Two{fl, fh}, top, x) == Some{B.Scan{m2, U32.add(top, O.Left(U32.from_nat(k), 3n)), x, True{}}} : Maybe<&2, B.Scan>}:
  +r = {Some{B.Scan{m2, U32.add(top, O.Left(U32.from_nat(k), 3n)), x, True{}}} : Maybe<&2, B.Scan>}
  %Equal.sym(U32, B.Two.size(B.Two{l, h}, B.Two{fl, fh}), U32.from_nat(k), z) : {Bool.pick(Maybe<&2, B.Scan>, B.Two.is_fwd(B.Two{fl, fh}), Maybe.map(&2, Mm.Buffers, B.Scan, r => B.Scan{r, top, x, False{}}, B.Cell.set(m, a, B.Two{fl, h})),
      Maybe.bind(&2, Mm.Buffers, B.Scan, B.Copy(U32.to_nat(_), m, l, top), +c0 => Maybe.bind(&2, Mm.Buffers, B.Scan, B.Cell.set(c0, l, B.Two{top, Wo.High(Wo.Kind.fwd(), 0)}),
        +d0 => Maybe.map(&2, Mm.Buffers, B.Scan, r => B.Scan{r, U32.add(top, O.Left(_, 3n)), x, True{}}, B.Cell.set(d0, a, B.Two{top, h}))))) == r : Maybe<&2, B.Scan>}
  %Equal.sym(Bool, B.Two.is_fwd(B.Two{fl, fh}), False{}, i) : {Bool.pick(Maybe<&2, B.Scan>, _, Maybe.map(&2, Mm.Buffers, B.Scan, r => B.Scan{r, top, x, False{}}, B.Cell.set(m, a, B.Two{fl, h})),
      Maybe.bind(&2, Mm.Buffers, B.Scan, B.Copy(U32.to_nat(U32.from_nat(k)), m, l, top), +c0 => Maybe.bind(&2, Mm.Buffers, B.Scan, B.Cell.set(c0, l, B.Two{top, Wo.High(Wo.Kind.fwd(), 0)}),
        +d0 => Maybe.map(&2, Mm.Buffers, B.Scan, r => B.Scan{r, U32.add(top, O.Left(U32.from_nat(k), 3n)), x, True{}}, B.Cell.set(d0, a, B.Two{top, h}))))) == r : Maybe<&2, B.Scan>}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, tn) : {Maybe.bind(&2, Mm.Buffers, B.Scan, B.Copy(_, m, l, top), +c0 => Maybe.bind(&2, Mm.Buffers, B.Scan, B.Cell.set(c0, l, B.Two{top, Wo.High(Wo.Kind.fwd(), 0)}),
        +d0 => Maybe.map(&2, Mm.Buffers, B.Scan, r0 => B.Scan{r0, U32.add(top, O.Left(U32.from_nat(k), 3n)), x, True{}}, B.Cell.set(d0, a, B.Two{top, h})))) == r : Maybe<&2, B.Scan>}
  %Equal.sym(Mb(), B.Copy(k, m, l, top), Some{c}, p) : {Maybe.bind(&2, Mm.Buffers, B.Scan, _, +c0 => Maybe.bind(&2, Mm.Buffers, B.Scan, B.Cell.set(c0, l, B.Two{top, Wo.High(Wo.Kind.fwd(), 0)}),
        +d0 => Maybe.map(&2, Mm.Buffers, B.Scan, r0 => B.Scan{r0, U32.add(top, O.Left(U32.from_nat(k), 3n)), x, True{}}, B.Cell.set(d0, a, B.Two{top, h})))) == r : Maybe<&2, B.Scan>}
  %Equal.sym(Mb(), B.Cell.set(c, l, B.Two{top, Wo.High(Wo.Kind.fwd(), 0)}), Some{d}, s) : {Maybe.bind(&2, Mm.Buffers, B.Scan, _,
        +d0 => Maybe.map(&2, Mm.Buffers, B.Scan, r0 => B.Scan{r0, U32.add(top, O.Left(U32.from_nat(k), 3n)), x, True{}}, B.Cell.set(d0, a, B.Two{top, h}))) == r : Maybe<&2, B.Scan>}
  %Equal.sym(Mb(), B.Cell.set(d, a, B.Two{top, h}), Some{m2}, t) : {Maybe.map(&2, Mm.Buffers, B.Scan, r0 => B.Scan{r0, U32.add(top, O.Left(U32.from_nat(k), 3n)), x, True{}}, _) == r : Maybe<&2, B.Scan>}
  {==}
