# The relation of words has no fork
# =================================
#
# A DEFECT OF THE TEXT S (./lanes_state.bend), not a law to keep. ../../Link/proofs/rel.bend says that the high half of the header of a frame is High.hdr(m), whose first
# bit is 0. The module writes the flags of the forks there (../group.bend, Words.flags). So a state that holds a frame, as S says it, has no fork: the last law here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../shared/word.bend as Wo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/exp.bend as Ex
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr

def Hdr(+w: Nt.Wd) -> Data:
  Hp.Ex(Nat, m => Hp.Ex(Nt.Fn, g => {w == Nt.Wd.hdr{m, g} : Nt.Wd}))

# only a header says how many words a frame has
def hdr(+c: Nat, w: Nt.Wd, h: {Nt.Op.size.of(Nt.Cell.frame{}, w) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}) -> Hdr(w):
  Nv.wd.at.f(13n, Data, w,
    u => {Nt.Op.size.of(Nt.Cell.frame{}, u) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}, _ => {None{} == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>},
    u => R => R -> Hdr(u),
    +u => e => K.none.some(Nt.Wd, Hdr(u), Nt.Wd.num{c}, e),
    {==},
    +m => +g => _ => (m, (g, {==})))(h)

def even(x: U32) -> {Uw.Bit(U32.or(U32.shl(x), 0)) == False{} : Bool}:
  match x:
    case U32{WCon{+a, +w}}:
      {==}

def zero.of(+n: Lr.Nums, +lo: U32, +hi: U32, +m: Nat, +g: Nt.Fn, r: Lr.Is(n, Nt.Wd.hdr{m, g}, lo, hi)) -> {Uw.Bit(hi) == False{} : Bool}:
  (_, (_, e)) = r
  %Equal.sym(U32, hi, Wo.High.hdr(m), Equal.trans(U32, hi, Lr.Number(n, Cd.Word32.k{Wo.High.hdr(m)}), Wo.High.hdr(m), e, Ex.number.k(n, Wo.High.hdr(m)))) : {Uw.Bit(_) == False{} : Bool}
  even(U32.shln(Wo.Kind.hdr(m), 6n))

def zero(+n: Lr.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, k: Hdr(w), r: Lr.Is(n, w, lo, hi)) -> {Uw.Bit(hi) == False{} : Bool}:
  (+m, (+g, +e)) = k
  zero.of(n, lo, hi, m, g, (%e : Lr.Is(n, _, lo, hi); r))

# the high half of the header, and that it is no fork
def No(+v: Mm.Buffers, +a: Nat) -> Data:
  Hp.Ex(U32, x => Gc.And({Me.Read(v, 1, U32.add(Ls.At(a), 1)) == Some{x} : Maybe<&2, U32>}, {Uw.Bit(x) == False{} : Bool}))

def there(ws: H.Mem(), k: Nat, +n: Lr.Nums, +v: Mm.Buffers, +i: Nat, +c: Nat, h: Ls.Words(ws, n, v, 1, i), e: {Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(ws, k)) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}) -> No(v, Nat.add(k, i)):
  match ws k h:
    case Nil{} 0n _:
      K.none.some(Nt.Wd, No(v, i), Nt.Wd.num{c}, e)
    case Nil{} 1n++j _:
      K.none.some(Nt.Wd, No(v, 1n+Nat.add(j, i)), Nt.Wd.num{c}, e)
    case Con{+w, +rest} 0n Tuple{Tuple{+lo, Tuple{+hi, Tuple{r, Tuple{_, x}}}}, _}:
      (hi, (x, zero(n, w, lo, hi, hdr(c, w, e), r)))
    case Con{_, +rest} 1n++j Tuple{_, more}:
      %K.add.succ(j, i) : No(v, _)
      there(rest, j, n, v, 1n+i, c, more, e)

def none.at(+v: Mm.Buffers, +l: U32, +g: U32, +a: Nat, el: {U32.shrn(l, 2n) == Ls.At(a) : U32}, +h: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, x: No(v, a)) -> {Uw.Bit(g) == False{} : Bool}:
  (+y, (+r, +z)) = x
  %K.some.inj(U32, y, g, Equal.trans(Maybe<&2, U32>, Some{y}, Me.Read(v, 1, U32.add(Ls.At(a), 1)), Some{g}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 1, U32.add(Ls.At(a), 1)), Some{y}, r), (%el : {Me.Read(v, 1, U32.add(_, 1)) == Some{g} : Maybe<&2, U32>}; h))) : {Uw.Bit(_) == False{} : Bool}
  z

def none.of(+m: H.Mem(), +n: Lr.Nums, +v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +g: U32, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +ws: Ls.Words(m, n, v, 1, 0n), +e: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}, +w: Nt.Wd, k: Fr.Header(m, w), r: Lr.Is(n, w, l, h)) -> {Uw.Bit(g) == False{} : Bool}:
  (+a, (+o, (+c, (+ew, +z)))) = k
  +el = Fr.low(n, a, o, l, h, (%ew : Lr.Is(n, _, l, h); r))
  +p = Q.times2(13n, q)
  +le = K.p2.snd(J.Read.some(v, 1, U32.add(Ls.At(Nat.add(a, 0n)), 1)), Gc.Le(1n+a, Nv.Wds.length(m)), Fr.there(m, a, n, v, 0n, c, ws, z))
  +f = {D.fits.times2(3n, Nu.n29(), a, N.fits.le(Nu.n29(), a, p, K.le.trans(a, Nv.Wds.length(m), p, Wa.before(a, Nv.Wds.length(m), le), Wa.long(m, n, v, q, fq, pg, ws)), D.fits.times2(13n, Nu.n16(), q, fq))) : {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}}
  none.at(v, l, g, a, (%Equal.sym(U32, l, Cd.Low8(a), el) : {U32.shrn(_, 2n) == Ls.At(a) : U32}; %T.shr.is(Cd.Low8(a)) : {_ == Ls.At(a) : U32}; Rf.low8.right2(a, f)), e, (%K.add.zero(a) : No(v, _); there(m, a, n, v, 0n, c, ws, z)))

# a frame that a lane holds has the flags g: it is no fork
def no.fork(+n: Lr.Nums, c: S.Cells, +s: S.Space, f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +v: Mm.Buffers, +q: Nat, +g: U32, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), w: J.Frame.word(n, c, s, f, fs, l, h), ws: Ls.Words(S.Cells.mem(c), n, v, 1, 0n),
  +e: {Me.Read(v, 1, U32.add(U32.shrn(l, 2n), 1)) == Some{g} : Maybe<&2, U32>}) -> {Uw.Bit(g) == False{} : Bool}:
  match c f w ws:
    case S.Cells{+m, +shown, _, _} Fl.Frame{+u, +vs} Tuple{+x, Tuple{r, hs}} ws0:
      none.of(m, n, v, q, l, h, g, fq, pg, ws0, e, x, Fr.header(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), u}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}}, m, S.Space.lay(s), shown, x, hs), r)
