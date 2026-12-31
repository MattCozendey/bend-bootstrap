# The first word of a frame
# =========================
#
# LEMMA first: the lane can read the first word of a frame that its task names, the number of its function. As `flags` of ./lanes_frame.bend for the second word.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/exp.bend as Ex
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr

def there(ws: H.Mem(), k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +i: Nat, +c: Nat, h: Lw.Words(ws, n, ms, v, 1, i), e: {Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(ws, k)) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}) ->
  Gc.And(J.Read.some(v, 1, Ls.At(Nat.add(k, i))), Gc.Le(1n+k, Nv.Wds.length(ws))):
  match ws k h:
    case Nil{} 0n _:
      K.none.some(Nt.Wd, Gc.And(J.Read.some(v, 1, Ls.At(i)), Gc.Le(1n, 0n)), Nt.Wd.num{c}, e)
    case Nil{} 1n++j _:
      K.none.some(Nt.Wd, Gc.And(J.Read.some(v, 1, Ls.At(1n+Nat.add(j, i))), Gc.Le(2n+j, 0n)), Nt.Wd.num{c}, e)
    case Con{_, +rest} 0n Tuple{Tuple{+lo, Tuple{_, Tuple{_, Tuple{r, _}}}}, _}:
      ((lo, r), K.le.of_zero(Nv.Wds.length(rest)))
    case Con{_, +rest} 1n++j Tuple{_, more}:
      %K.add.succ(j, i) : Gc.And(J.Read.some(v, 1, Ls.At(_)), Gc.Le(1n+j, Nv.Wds.length(rest)))
      there(rest, j, n, ms, v, 1n+i, c, more, e)

def First(+v: Mm.Buffers, +l: U32) -> Data:
  J.Read.some(v, 1, U32.shrn(l, 2n))

def at(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +l: U32, +a: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +ws: Lw.Words(m, n, ms, v, 1, 0n), +el: {l == Cd.Low8(a) : U32}, t: Gc.And(J.Read.some(v, 1, Ls.At(Nat.add(a, 0n))), Gc.Le(1n+a, Nv.Wds.length(m)))) -> First(v, l):
  (+x, +le) = t
  +p = Q.times2(13n, q)
  +f29 = D.fits.times2(13n, Nu.n16(), q, fq)
  +f = {D.fits.times2(3n, Nu.n29(), a, N.fits.le(Nu.n29(), a, p, K.le.trans(a, Nv.Wds.length(m), p, Wa.before(a, Nv.Wds.length(m), le), Wa.long(m, n, ms, v, q, fq, pg, ws)), f29)) : {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}}
  %Equal.sym(U32, l, Cd.Low8(a), el) : J.Read.some(v, 1, U32.shrn(_, 2n))
  %T.shr.is(Cd.Low8(a)) : J.Read.some(v, 1, _)
  %Equal.sym(U32, O.Right(Cd.Low8(a), 2n), Ls.At(a), Rf.low8.right2(a, f)) : J.Read.some(v, 1, _)
  %K.add.zero(a) : J.Read.some(v, 1, Ls.At(_))
  x

def of(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +ws: Lw.Words(m, n, ms, v, 1, 0n), +w: Nt.Wd, g: Fr.Header(m, w), r: Lr.Is(n, w, l, h)) -> First(v, l):
  (+a, (+o, (+c, (+e, z)))) = g
  at(m, n, ms, v, q, l, a, fq, pg, ws, Fr.low(n, a, o, l, h, (%e : Lr.Is(n, _, l, h); r)), there(m, a, n, ms, v, 0n, c, ws, z))

# LEMMA
def first(+n: Lr.Nums, +ms: Lw.Marks(), c: S.Cells, +s: S.Space, f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), w: J.Frame.word(n, c, s, f, fs, l, h), ws: Lw.Words(S.Cells.mem(c), n, ms, v, 1, 0n)) -> First(v, l):
  match c f w ws:
    case S.Cells{+m, +shown, _, _} Fl.Frame{+g, +vs} Tuple{+x, Tuple{r, hs}} ws0:
      of(m, n, ms, v, q, l, h, fq, pg, ws0, x, Fr.header(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), g}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}}, m, S.Space.lay(s), shown, x, hs), r)
