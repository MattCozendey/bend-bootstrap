# The header of a frame that a lane holds
# =======================================
#
# A pointer to frames leads to a word that the buffer of the cells has. No array stands for a frame.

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

def Tree.is_frame(z: Gc.Tree) -> Bool:
  match z:
    case Gc.Tree.cell{Nt.Cell.frame{}, _, _}:
      True{}
    case _:
      False{}

def els.no(+t: As.Sh, k: Nat, +s: Nat, +es: List<&2, As.Row()>) -> {Tree.is_frame(As.Els.tree(t, k, s, es)) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      {==}

def arr.no(-G: Data, +ds: List<&2, As.Blk>, +a: Nat, +s: Nat, +k: Nat, +xs: Gc.Tree, h: As.Arr(ds, a, s, k, Gc.Tree.cell{Nt.Cell.frame{}, False{}, xs})) -> G:
  (+t, (+es, (_, (_, (_, e))))) = h
  K.ft(G, Equal.trans(Bool, True{}, Tree.is_frame(As.Els.tree(t, k, s, es)), False{}, Equal.cong(Gc.Tree, Bool, z => Tree.is_frame(z), Gc.Tree.cell{Nt.Cell.frame{}, False{}, xs}, As.Els.tree(t, k, s, es), e), els.no(t, k, s, es)))

# w points to a frame at the address a, whose first word says how many there are
def Header(+m: H.Mem(), +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Bool, o => Hp.Ex(Nat, c => Gc.And({w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o} : Nt.Wd}, {Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}))))

def header.points(+xs: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +w: Nt.Wd, h: H.Points(Nt.Cell.frame{}, False{}, xs, m, new, old, shown, w)) -> Header(m, w):
  (+a, (+o, (e, (z, _)))) = h
  (a, (o, (Gc.Tree.count(xs), (e, z))))

def header.cell(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +w: Nt.Wd, et: {Nt.Cell.frame{} == t : Nt.Cell}, ed: {False{} == d : Bool}, h: S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, shown, Gc.At.word{w})) -> Header(m, w):
  header.points(xs, m, new, old, shown, w, H.points(Nt.Cell.frame{}, False{}, xs, m, new, old, shown, w, (%Equal.sym(Nt.Cell, Nt.Cell.frame{}, t, et) : S.Holds.at(Gc.Tree.cell{_, False{}, xs}, m, new, old, shown, Gc.At.word{w}); %Equal.sym(Bool, False{}, d, ed) : S.Holds.at(Gc.Tree.cell{t, _, xs}, m, new, old, shown, Gc.At.word{w}); h)))

def header.rep(y: Gc.Tree, +ds: List<&2, As.Blk>, +xs: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +w: Nt.Wd, r: As.Rep(ds, Gc.Tree.cell{Nt.Cell.frame{}, False{}, xs}, y), h: S.Holds.at(y, m, new, old, shown, Gc.At.word{w})) -> Header(m, w):
  match y r h:
    case Gc.Tree.cell{+u, +e, +ys} Tuple{a, Tuple{b, _}} q:
      header.cell(u, e, ys, m, new, old, shown, w, a, b, q)
    case Gc.Tree.leaf{+v} r0 _:
      Ah.rep.cell.leaf(ds, Nt.Cell.frame{}, False{}, xs, _ => Header(m, w), v, r0, +a => +s => +k => +u => r1 => arr.no(Header(m, w), ds, a, s, k, xs, r1))
    case Gc.Tree.nil{} r0 _:
      Empty.absurd(Header(m, w), r0)
    case Gc.Tree.con{_, _} r0 _:
      Empty.absurd(Header(m, w), r0)

def header(+xs: Gc.Tree, +m: H.Mem(), y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, h: S.Holds(m, y, shown, Gc.Tree.cell{Nt.Cell.frame{}, False{}, xs}, w)) -> Header(m, w):
  match y h:
    case S.Lay{+new, +old} Inl{p}:
      header.cell(Nt.Cell.frame{}, False{}, xs, m, new, old, shown, w, {==}, {==}, p)
    case S.Lay{+new, +old} Inr{Tuple{+ds, Tuple{_, Tuple{+x, Tuple{r, p}}}}}:
      header.rep(x, ds, xs, m, new, old, shown, w, r, p)

# the word of a header is one of the memory
def there(ws: H.Mem(), k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +i: Nat, +c: Nat, h: Lw.Words(ws, n, ms, v, 1, i), e: {Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(ws, k)) == Some{Nt.Wd.num{c}} : Maybe<&2, Nt.Wd>}) ->
  Gc.And(J.Read.some(v, 1, U32.add(Ls.At(Nat.add(k, i)), 1)), Gc.Le(1n+k, Nv.Wds.length(ws))):
  match ws k h:
    case Nil{} 0n _:
      K.none.some(Nt.Wd, Gc.And(J.Read.some(v, 1, U32.add(Ls.At(i), 1)), Gc.Le(1n, 0n)), Nt.Wd.num{c}, e)
    case Nil{} 1n++j _:
      K.none.some(Nt.Wd, Gc.And(J.Read.some(v, 1, U32.add(Ls.At(1n+Nat.add(j, i)), 1)), Gc.Le(2n+j, 0n)), Nt.Wd.num{c}, e)
    case Con{_, +rest} 0n Tuple{Tuple{_, Tuple{+hi, Tuple{_, Tuple{_, r}}}}, _}:
      ((hi, r), K.le.of_zero(Nv.Wds.length(rest)))
    case Con{_, +rest} 1n++j Tuple{_, more}:
      %K.add.succ(j, i) : Gc.And(J.Read.some(v, 1, U32.add(Ls.At(_), 1)), Gc.Le(1n+j, Nv.Wds.length(rest)))
      there(rest, j, n, ms, v, 1n+i, c, more, e)

# a pointer is no header, so it has no marks
def Holds.of(c: S.Cells, +s: S.Space, +f: Fl.Frame, +fs: S.Frames(), +w: Nt.Wd) -> Data:
  match c:
    case S.Cells{+m, +shown, _, _}:
      S.Holds(m, S.Space.lay(s), shown, Re.Frames.tree(Con{f, fs}), w)

def pointer(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +w: Nt.Wd, +l: U32, +h: U32, g: Header(m, w), r: Lr.Is(n, w, l, h)) -> Lw.Is(n, ms, w, l, h):
  (+a, (+o, (_, (+e, _)))) = g
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o}, e) : Lw.Is(n, ms, _, l, h)
  Lw.pointer(n, ms, a, o, l, h, (%e : Lr.Is(n, _, l, h); r))

# LEMMA
def held(c: S.Cells, +s: S.Space, f: Fl.Frame, +fs: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +w: Nt.Wd, +l: U32, +h: U32, r: Lr.Is(n, w, l, h), x: Holds.of(c, s, f, fs, w)) -> Lw.Is(n, ms, w, l, h):
  match c f x:
    case S.Cells{+m, +shown, _, _} Fl.Frame{+g, +vs} hs:
      pointer(n, ms, m, w, l, h, header(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), g}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}}, m, S.Space.lay(s), shown, w, hs), r)

# The flags
# ---------

# the lane can read the flags of the frame that l points to
def Flags.read(+v: Mm.Buffers, +l: U32) -> Data:
  J.Read.some(v, 1, U32.add(U32.shrn(l, 2n), 1))

def low(+n: Lr.Nums, +a: Nat, +o: Bool, +l: U32, +h: U32, r: Lr.Is(n, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o}, l, h)) -> {l == Cd.Low8(a) : U32}:
  (_, (e, _)) = r
  Equal.trans(U32, l, Lr.Number(n, Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), e, Ex.number.k(n, Cd.Low8(a)))

def flags.at(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +l: U32, +a: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +ws: Lw.Words(m, n, ms, v, 1, 0n), +el: {l == Cd.Low8(a) : U32}, t: Gc.And(J.Read.some(v, 1, U32.add(Ls.At(Nat.add(a, 0n)), 1)), Gc.Le(1n+a, Nv.Wds.length(m)))) -> Flags.read(v, l):
  (+x, +le) = t
  +p = Q.times2(13n, q)
  +f29 = D.fits.times2(13n, Nu.n16(), q, fq)
  +f = {D.fits.times2(3n, Nu.n29(), a, N.fits.le(Nu.n29(), a, p, K.le.trans(a, Nv.Wds.length(m), p, Wa.before(a, Nv.Wds.length(m), le), Wa.long(m, n, ms, v, q, fq, pg, ws)), f29)) : {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}}
  %Equal.sym(U32, l, Cd.Low8(a), el) : J.Read.some(v, 1, U32.add(U32.shrn(_, 2n), 1))
  %T.shr.is(Cd.Low8(a)) : J.Read.some(v, 1, U32.add(_, 1))
  %Equal.sym(U32, O.Right(Cd.Low8(a), 2n), Ls.At(a), Rf.low8.right2(a, f)) : J.Read.some(v, 1, U32.add(_, 1))
  %K.add.zero(a) : J.Read.some(v, 1, U32.add(Ls.At(_), 1))
  x

def flags.of(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +ws: Lw.Words(m, n, ms, v, 1, 0n), +w: Nt.Wd, g: Header(m, w), r: Lr.Is(n, w, l, h)) -> Flags.read(v, l):
  (+a, (+o, (+c, (+e, z)))) = g
  flags.at(m, n, ms, v, q, l, a, fq, pg, ws, low(n, a, o, l, h, (%e : Lr.Is(n, _, l, h); r)), there(m, a, n, ms, v, 0n, c, ws, z))

# LEMMA
def flags(+n: Lr.Nums, +ms: Lw.Marks(), c: S.Cells, +s: S.Space, f: Fl.Frame, +fs: S.Frames(), +l: U32, +h: U32, +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), w: J.Frame.word(n, c, s, f, fs, l, h), ws: Lw.Words(S.Cells.mem(c), n, ms, v, 1, 0n)) -> Flags.read(v, l):
  match c f w ws:
    case S.Cells{+m, +shown, _, _} Fl.Frame{+g, +vs} Tuple{+x, Tuple{r, hs}} ws0:
      flags.of(m, n, ms, v, q, l, h, fq, pg, ws0, x, header(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), g}}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}}, m, S.Space.lay(s), shown, x, hs), r)
