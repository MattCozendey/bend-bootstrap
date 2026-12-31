# Where the function of a held frame starts
# =========================================
#
# The low half of the first word of a frame is the place of its function, and the machine finds it by the pointer.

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
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/turn.bend as Tu
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr

# The first word of a cell
# ------------------------

def First(ys: Gc.Tree) -> Maybe<&2, Nt.Wd>:
  match ys:
    case Gc.Tree.con{Gc.Tree.leaf{v}, _}:
      Some{v}
    case _:
      None{}

# an array stands for no word
def first.leaf(y: Gc.Tree, +rest: Gc.Tree, +ds: List<&2, As.Blk>, +w: Nt.Wd, r: As.Rep(ds, Gc.Tree.leaf{w}, y)) -> {First(Gc.Tree.con{y, rest}) == Some{w} : Maybe<&2, Nt.Wd>}:
  match y r:
    case Gc.Tree.leaf{+v} e:
      Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, x => Some{x}, v, w, Equal.sym(Nt.Wd, w, v, e))
    case Gc.Tree.nil{} e:
      Empty.absurd({First(Gc.Tree.con{Gc.Tree.nil{}, rest}) == Some{w} : Maybe<&2, Nt.Wd>}, e)
    case Gc.Tree.con{+a, +b} e:
      Empty.absurd({First(Gc.Tree.con{Gc.Tree.con{a, b}, rest}) == Some{w} : Maybe<&2, Nt.Wd>}, e)
    case Gc.Tree.cell{+a, +b, +c} e:
      Empty.absurd({First(Gc.Tree.con{Gc.Tree.cell{a, b, c}, rest}) == Some{w} : Maybe<&2, Nt.Wd>}, e)

def first.rep(ys: Gc.Tree, +xs: Gc.Tree, +ds: List<&2, As.Blk>, +w: Nt.Wd, r: As.Rep(ds, Gc.Tree.con{Gc.Tree.leaf{w}, xs}, ys)) -> {First(ys) == Some{w} : Maybe<&2, Nt.Wd>}:
  match ys r:
    case Gc.Tree.con{+y, +rest} Tuple{a, _}:
      first.leaf(y, rest, ds, w, a)
    case Gc.Tree.nil{} e:
      Empty.absurd({None{} == Some{w} : Maybe<&2, Nt.Wd>}, e)
    case Gc.Tree.leaf{_} e:
      Empty.absurd({None{} == Some{w} : Maybe<&2, Nt.Wd>}, e)
    case Gc.Tree.cell{_, _, _} e:
      Empty.absurd({None{} == Some{w} : Maybe<&2, Nt.Wd>}, e)

def At(+m: H.Mem(), +a: Nat, +w: Nt.Wd) -> Data:
  {Nt.Mem.get(m, a) == w : Nt.Wd}

def same(+m: H.Mem(), +a: Nat, +v: Nt.Wd, +w: Nt.Wd, e: {Some{v} == Some{w} : Maybe<&2, Nt.Wd>}, h: {v == Nt.Mem.get(m, a) : Nt.Wd}) -> At(m, a, w):
  %K.some.inj(Nt.Wd, v, w, e) : At(m, a, _)
  Equal.sym(Nt.Wd, v, Nt.Mem.get(m, a), h)

def list(ys: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +a: Nat, +w: Nt.Wd, e: {First(ys) == Some{w} : Maybe<&2, Nt.Wd>}, h: S.Holds.at(ys, m, new, old, shown, Gc.At.list{a})) -> At(m, a, w):
  match ys h:
    case Gc.Tree.con{Gc.Tree.leaf{+v}, _} Tuple{Tuple{g, _}, _}:
      same(m, a, v, w, e, g)
    case Gc.Tree.con{Gc.Tree.nil{}, _} _:
      K.none.some(Nt.Wd, At(m, a, w), w, e)
    case Gc.Tree.con{Gc.Tree.con{_, _}, _} _:
      K.none.some(Nt.Wd, At(m, a, w), w, e)
    case Gc.Tree.con{Gc.Tree.cell{_, _, _}, _} _:
      K.none.some(Nt.Wd, At(m, a, w), w, e)
    case Gc.Tree.nil{} _:
      K.none.some(Nt.Wd, At(m, a, w), w, e)
    case Gc.Tree.leaf{_} _:
      K.none.some(Nt.Wd, At(m, a, w), w, e)
    case Gc.Tree.cell{_, _, _} _:
      K.none.some(Nt.Wd, At(m, a, w), w, e)

def leaves(ys: Gc.Tree, +m: H.Mem(), +a: Nat, +w: Nt.Wd, e: {First(ys) == Some{w} : Maybe<&2, Nt.Wd>}, h: Gc.Holds.leaves(ys, m, a)) -> At(m, a, w):
  match ys h:
    case Gc.Tree.con{Gc.Tree.leaf{+v}, _} Tuple{g, _}:
      same(m, a, v, w, e, g)
    case Gc.Tree.con{Gc.Tree.nil{}, _} _:
      K.none.some(Nt.Wd, At(m, a, w), w, e)
    case Gc.Tree.con{Gc.Tree.con{_, _}, _} _:
      K.none.some(Nt.Wd, At(m, a, w), w, e)
    case Gc.Tree.con{Gc.Tree.cell{_, _, _}, _} _:
      K.none.some(Nt.Wd, At(m, a, w), w, e)
    case Gc.Tree.nil{} _:
      K.none.some(Nt.Wd, At(m, a, w), w, e)
    case Gc.Tree.leaf{_} _:
      K.none.some(Nt.Wd, At(m, a, w), w, e)
    case Gc.Tree.cell{_, _, _} _:
      K.none.some(Nt.Wd, At(m, a, w), w, e)

def spot(+ys: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +a: Nat, +w: Nt.Wd, +e: {First(ys) == Some{w} : Maybe<&2, Nt.Wd>}, h: H.Where(Nt.Cell.frame{}, ys, m, new, old, shown, a)) -> At(m, a, w):
  match h:
    case Inl{Tuple{_, x}}:
      list(ys, m, new, old, shown, a, w, e, x)
    case Inr{Inl{Tuple{_, x}}}:
      list(ys, m, Nil{}, Gc.Spots.gen(old, a), shown, a, w, e, x)
    case Inr{Inr{Inl{Tuple{_, Tuple{_, x}}}}}:
      list(ys, m, Nil{}, Nil{}, shown, a, w, e, x)
    case Inr{Inr{Inr{Tuple{_, Tuple{_, Tuple{_, x}}}}}}:
      leaves(ys, m, a, w, e, x)

# The frame
# ---------

# the word w points to a cell that starts with the header g
def Starts(+m: H.Mem(), +w: Nt.Wd, +g: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Bool, o => Gc.And({w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o} : Nt.Wd}, At(m, a, g))))

def starts.points(+ys: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +w: Nt.Wd, +g: Nt.Wd, e: {First(ys) == Some{g} : Maybe<&2, Nt.Wd>}, h: H.Points(Nt.Cell.frame{}, False{}, ys, m, new, old, shown, w)) -> Starts(m, w, g):
  (+a, (+o, (q, (_, (_, x))))) = h
  (a, (o, (q, spot(ys, m, new, old, shown, a, g, e, x))))

def starts.cell(+t: Nt.Cell, +d: Bool, +ys: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +w: Nt.Wd, +g: Nt.Wd, et: {Nt.Cell.frame{} == t : Nt.Cell}, ed: {False{} == d : Bool}, e: {First(ys) == Some{g} : Maybe<&2, Nt.Wd>}, h: S.Holds.at(Gc.Tree.cell{t, d, ys}, m, new, old, shown, Gc.At.word{w})) -> Starts(m, w, g):
  starts.points(ys, m, new, old, shown, w, g, e, H.points(Nt.Cell.frame{}, False{}, ys, m, new, old, shown, w, (%Equal.sym(Nt.Cell, Nt.Cell.frame{}, t, et) : S.Holds.at(Gc.Tree.cell{_, False{}, ys}, m, new, old, shown, Gc.At.word{w}); %Equal.sym(Bool, False{}, d, ed) : S.Holds.at(Gc.Tree.cell{t, _, ys}, m, new, old, shown, Gc.At.word{w}); h)))

def starts.rep(y: Gc.Tree, +ds: List<&2, As.Blk>, +xs: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +w: Nt.Wd, +g: Nt.Wd, r: As.Rep(ds, Gc.Tree.cell{Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{g}, xs}}, y), h: S.Holds.at(y, m, new, old, shown, Gc.At.word{w})) -> Starts(m, w, g):
  match y r h:
    case Gc.Tree.cell{+u, +e, +ys} Tuple{a, Tuple{b, c}} q:
      starts.cell(u, e, ys, m, new, old, shown, w, g, a, b, first.rep(ys, xs, ds, g, c), q)
    case Gc.Tree.leaf{+v} r0 _:
      Ah.rep.cell.leaf(ds, Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{g}, xs}, _ => Starts(m, w, g), v, r0, +a => +s => +k => +u => r1 => Fr.arr.no(Starts(m, w, g), ds, a, s, k, Gc.Tree.con{Gc.Tree.leaf{g}, xs}, r1))
    case Gc.Tree.nil{} r0 _:
      Empty.absurd(Starts(m, w, g), r0)
    case Gc.Tree.con{_, _} r0 _:
      Empty.absurd(Starts(m, w, g), r0)

def starts(+xs: Gc.Tree, +m: H.Mem(), y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, +g: Nt.Wd, h: S.Holds(m, y, shown, Gc.Tree.cell{Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{g}, xs}}, w)) -> Starts(m, w, g):
  match y h:
    case S.Lay{+new, +old} Inl{p}:
      starts.cell(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{g}, xs}, m, new, old, shown, w, g, {==}, {==}, {==}, p)
    case S.Lay{+new, +old} Inr{Tuple{+ds, Tuple{_, Tuple{+x, Tuple{r, p}}}}}:
      starts.rep(x, ds, xs, m, new, old, shown, w, g, r, p)

# The place
# ---------

def number.of(+n: Lr.Nums, +ms: Lw.Marks(), +c: Nat, +f: Nt.Fn, +lo: U32, +hi: U32, h: Lw.Is(n, ms, Nt.Wd.hdr{c, f}, lo, hi)) -> {lo == Lr.Number(n, Cd.Word32.fn{f}) : U32}:
  (_, (_, (e, _))) = h
  Equal.trans(U32, lo, Lr.Number(Lw.Marked(n, ms), Cd.Word32.fn{f}), Lr.Number(n, Cd.Word32.fn{f}), e, Lw.number(n, ms, Cd.Word32.fn{f}))

# the memory has the header at the word k: the low half of it is the number of the function
def low(ws: H.Mem(), k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +i: Nat, +c: Nat, +f: Nt.Fn, h: Lw.Words(ws, n, ms, v, 1, i), +e: At(ws, k, Nt.Wd.hdr{c, f})) -> {Me.Read(v, 1, Ls.At(Nat.add(k, i))) == Some{Lr.Number(n, Cd.Word32.fn{f})} : Maybe<&2, U32>}:
  match ws k h:
    case Nil{} 0n _:
      K.none.some(Nt.Wd, {Me.Read(v, 1, Ls.At(i)) == Some{Lr.Number(n, Cd.Word32.fn{f})} : Maybe<&2, U32>}, Nt.Wd.num{c}, Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, x => Nt.Op.size.of(Nt.Cell.frame{}, x), Nt.Wd.raw{Nil{}}, Nt.Wd.hdr{c, f}, e))
    case Nil{} 1n++j _:
      K.none.some(Nt.Wd, {Me.Read(v, 1, Ls.At(1n+Nat.add(j, i))) == Some{Lr.Number(n, Cd.Word32.fn{f})} : Maybe<&2, U32>}, Nt.Wd.num{c}, Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, x => Nt.Op.size.of(Nt.Cell.frame{}, x), Nt.Wd.raw{Nil{}}, Nt.Wd.hdr{c, f}, e))
    case Con{+w, +rest} 0n Tuple{Tuple{+lo, Tuple{+hi, Tuple{r, Tuple{x, _}}}}, _}:
      %number.of(n, ms, c, f, lo, hi, (%e : Lw.Is(n, ms, _, lo, hi); r)) : {Me.Read(v, 1, Ls.At(i)) == Some{_} : Maybe<&2, U32>}
      x
    case Con{_, +rest} 1n++j Tuple{_, more}:
      %K.add.succ(j, i) : {Me.Read(v, 1, Ls.At(_)) == Some{Lr.Number(n, Cd.Word32.fn{f})} : Maybe<&2, U32>}
      low(rest, j, n, ms, v, 1n+i, c, f, more, e)

# the address a of a header is one of a word that the buffer has, so it fits
def fits(ws: H.Mem(), k: Nat, +c: Nat, +f: Nt.Fn, +e: At(ws, k, Nt.Wd.hdr{c, f})) -> Gc.Le(1n+k, Nv.Wds.length(ws)):
  match ws k:
    case Nil{} 0n:
      K.none.some(Nt.Wd, Gc.Le(1n, 0n), Nt.Wd.num{c}, Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, x => Nt.Op.size.of(Nt.Cell.frame{}, x), Nt.Wd.raw{Nil{}}, Nt.Wd.hdr{c, f}, e))
    case Nil{} 1n++j:
      K.none.some(Nt.Wd, Gc.Le(2n+j, 0n), Nt.Wd.num{c}, Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, x => Nt.Op.size.of(Nt.Cell.frame{}, x), Nt.Wd.raw{Nil{}}, Nt.Wd.hdr{c, f}, e))
    case Con{_, +rest} 0n:
      K.le.of_zero(Nv.Wds.length(rest))
    case Con{_, +rest} 1n++j:
      fits(rest, j, c, f, e)

def read.of(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +ws: Lw.Words(m, n, ms, v, 1, 0n), +w: Nt.Wd, +c: Nat, +f: Nt.Fn, g: Starts(m, w, Nt.Wd.hdr{c, f}), r: Lr.Is(n, w, l, h)) -> {Me.Read(v, 1, U32.shrn(l, 2n)) == Some{Lr.Number(n, Cd.Word32.fn{f})} : Maybe<&2, U32>}:
  (+a, (+o, (+e, +z))) = g
  +el = Fr.low(n, a, o, l, h, (%e : Lr.Is(n, _, l, h); r))
  +p = Q.times2(13n, q)
  +t = {D.fits.times2(3n, Nu.n29(), a, N.fits.le(Nu.n29(), a, p, K.le.trans(a, Nv.Wds.length(m), p, Wa.before(a, Nv.Wds.length(m), fits(m, a, c, f, z)), Wa.long(m, n, ms, v, q, fq, pg, ws)), D.fits.times2(13n, Nu.n16(), q, fq))) : {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}}
  %Equal.sym(U32, l, Cd.Low8(a), el) : {Me.Read(v, 1, U32.shrn(_, 2n)) == Some{Lr.Number(n, Cd.Word32.fn{f})} : Maybe<&2, U32>}
  %T.shr.is(Cd.Low8(a)) : {Me.Read(v, 1, _) == Some{Lr.Number(n, Cd.Word32.fn{f})} : Maybe<&2, U32>}
  %Equal.sym(U32, O.Right(Cd.Low8(a), 2n), Ls.At(a), Rf.low8.right2(a, t)) : {Me.Read(v, 1, _) == Some{Lr.Number(n, Cd.Word32.fn{f})} : Maybe<&2, U32>}
  %K.add.zero(a) : {Me.Read(v, 1, Ls.At(_)) == Some{Lr.Number(n, Cd.Word32.fn{f})} : Maybe<&2, U32>}
  low(m, a, n, ms, v, 0n, c, f, ws, z)

# LEMMA: the machine reads at the pointer to a frame of the function f where f starts
def read(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +l: U32, +h: U32, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +ws: Lw.Words(m, n, ms, v, 1, 0n), +w: Nt.Wd, +y: S.Lay, +shown: H.Spots(), +f: Nt.Fn, +vs: Fl.Val, +fs: S.Frames(), +at: U32,
  x: S.Holds(m, y, shown, Re.Frames.tree(Con{Fl.Frame{f, vs}, fs}), w), r: Lr.Is(n, w, l, h), p: Lr.Place.at(n, f, at)) -> {Me.Read(v, 1, U32.shrn(l, 2n)) == Some{at} : Maybe<&2, U32>}:
  %Tu.fn.number.eq(n, f, at, p) : {Me.Read(v, 1, U32.shrn(l, 2n)) == Some{_} : Maybe<&2, U32>}
  read.of(m, n, ms, v, q, l, h, fq, pg, ws, w, 2n+Fl.Val.length(vs), f, starts(Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}, m, y, shown, w, Nt.Wd.hdr{2n+Fl.Val.length(vs), f}, x), r)
