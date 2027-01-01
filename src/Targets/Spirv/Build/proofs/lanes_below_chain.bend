import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/learn_step.bend as Lt
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_watch.bend as Wa
import ./lanes_copies.bend as Co
import ./lanes_chain.bend as Ch
import ./lanes_stack.bend as Sa
import ./lanes_place.bend as Pl
import ./lanes_steps.bend as T
import ./lanes_below.bend as Be

# The stack of a lane as the walk of Beside reads it
# ==================================================
#
# As Follows of ./lanes_stack.bend, and for each frame the word with the flags: it is the high half of the header of this frame (Lw.Is). LEMMA chain: a word that holds the frames fs begins such a chain. LEMMA length: how long it is
# is known from its first address alone, for the words of the buffer say all the rest.


# the numbers and marks of the program, the memory with its cells, and the buffer
type Env is Data:
  Env{n: Lr.Nums, ms: Lw.Marks(), m: H.Mem(), new: H.Spots(), old: H.Spots(), shown: H.Spots(), v: Mm.Buffers}

def Is(e: Env, +w: Nt.Wd, +l: U32, +h: U32) -> Data:
  match e:
    case Env{+n, +ms, _, _, _, _, _}:
      Lw.Is(n, ms, w, l, h)

def Word.of(e: Env, +i: Nat) -> Nt.Wd:
  match e:
    case Env{_, _, +m, _, _, _, _}:
      Nt.Mem.get(m, i)

def Held(e: Env, +fs: S.Frames(), +w: Nt.Wd) -> Data:
  match e:
    case Env{_, _, +m, +new, +old, +shown, _}:
      S.Holds(m, S.Lay{new, old}, shown, Re.Frames.tree(fs), w)

def Read(e: Env, +i: U32, +x: U32) -> Data:
  match e:
    case Env{_, _, _, _, _, _, +v}:
      {Me.Read(v, 1, i) == Some{x} : Maybe<&2, U32>}

def Head(f: Fl.Frame) -> Nt.Wd:
  match f:
    case Fl.Frame{g, vs}:
      Nt.Wd.hdr{2n+Fl.Val.length(vs), g}

# the words of the frame at l: f, with its flags, and l1, k1, the pointer to the frame below it
def Words(+e: Env, +g: Fl.Frame, +l: U32, +f: U32, +l1: U32, +k1: U32) -> Data:
  Gc.And(Hp.Ex(U32, lo => Is(e, Head(g), lo, f)), Gc.And(Read(e, Be.Spot(l, 1), f), Gc.And(Read(e, Be.Spot(l, 2), l1), Gc.And(Read(e, U32.add(Be.Spot(l, 2), 1), k1), Sa.Points(k1)))))

def Chain(fs: S.Frames(), +e: Env, +w: Nt.Wd, +l: U32, +h: U32) -> Data:
  match fs:
    case Nil{}:
      Gc.And(Is(e, w, l, h), {l == 16 : U32})
    case Con{+g, +rest}:
      Gc.And(Gc.And(Is(e, w, l, h), Gc.And(Held(e, Con{g, rest}, w), {U32.is_eq(l, 16) == False{} : Bool})),
        Hp.Ex(Nat, a => Hp.Ex(U32, f => Hp.Ex(U32, l1 => Hp.Ex(U32, k1 => Gc.And(Words(e, g, l, f, l1, k1), Chain(rest, e, Word.of(e, 1n+a), l1, k1)))))))

# The words of one frame
# ----------------------

def spot(+a: Nat, +i: Nat, +l: U32, +el: {l == Lt.Byte(a) : U32}, +f: Pc.Fits(Nat.mul(8n, a))) -> {Be.Spot(l, Gr.U(i)) == Lt.At(a, i) : U32}:
  %Equal.sym(U32, l, Lt.Byte(a), el) : {U32.add(U32.shrn(_, 2n), Gr.U(i)) == Lt.At(a, i) : U32}
  Equal.trans(U32, U32.add(U32.shrn(Lt.Byte(a), 2n), Gr.U(i)), U32.add(Gr.U(Pw.Note0(a)), Gr.U(i)), Lt.At(a, i),
    Equal.cong(U32, U32, z => U32.add(z, Gr.U(i)), U32.shrn(Lt.Byte(a), 2n), Gr.U(Pw.Note0(a)),
      K.some.inj(U32, U32.shrn(Lt.Byte(a), 2n), Gr.U(Pw.Note0(a)), Equal.trans(Maybe<&2, U32>, Some{U32.shrn(Lt.Byte(a), 2n)}, Me.Bin.eval(Sh.Bin.shr{}, Lt.Byte(a), 2), Some{Gr.U(Pw.Note0(a))}, Equal.sym(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shr{}, Lt.Byte(a), 2), Some{U32.shrn(Lt.Byte(a), 2n)}, T.shr(Lt.Byte(a))), Pw.quarter(a, f)))),
    Gr.add.nat(Pw.Note0(a), i))

def spot.last(+a: Nat, +l: U32, +el: {l == Lt.Byte(a) : U32}, +f: Pc.Fits(Nat.mul(8n, a))) -> {U32.add(Be.Spot(l, 2), 1) == Lt.At(a, 3n) : U32}:
  %Equal.sym(U32, Be.Spot(l, 2), Lt.At(a, 2n), spot(a, 2n, l, el, f)) : {U32.add(_, 1) == Lt.At(a, 3n) : U32}
  %Sa.at.next(a) : {U32.add(_, 1) == Lt.At(a, 3n) : U32}
  Sa.at.last(a)

def ptr.at(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      a
    case _:
      0n

# the header is at the same address
def header(+m: H.Mem(), +w: Nt.Wd, +g: Nt.Wd, +a: Nat, +o: Bool, +e: {w == Ch.Frame.ptr(a, o) : Nt.Wd}, h: Pl.Starts(m, w, g)) -> {Nt.Mem.get(m, a) == g : Nt.Wd}:
  (+b, (+u, (+q, +x))) = h
  +ab = {Equal.trans(Nat, b, ptr.at(w), a, Equal.sym(Nat, ptr.at(w), b, Equal.cong(Nt.Wd, Nat, z => ptr.at(z), w, Ch.Frame.ptr(b, u), q)), Equal.cong(Nt.Wd, Nat, z => ptr.at(z), w, Ch.Frame.ptr(a, o), e)) : {b == a : Nat}}
  (%ab : {Nt.Mem.get(m, _) == g : Nt.Wd}; x)

def starts(g: Fl.Frame, rest: S.Frames(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, h: S.Holds(m, y, shown, Re.Frames.tree(Con{g, rest}), w)) -> Pl.Starts(m, w, Head(g)):
  match g rest h:
    case Fl.Frame{+f, +vs} Nil{} h0:
      Pl.starts(Gc.Tree.con{Re.Frames.tree(Nil{}), Re.Val.tree(vs, True{})}, m, y, shown, w, Nt.Wd.hdr{2n+Fl.Val.length(vs), f}, h0)
    case Fl.Frame{+f, +vs} Con{+k, +more} h0:
      Pl.starts(Gc.Tree.con{Re.Frames.tree(Con{k, more}), Re.Val.tree(vs, True{})}, m, y, shown, w, Nt.Wd.hdr{2n+Fl.Val.length(vs), f}, h0)

# The chain
# ---------

def read.at(+v: Mm.Buffers, +i: U32, +j: U32, +x: U32, +e: {i == j : U32}, h: {Me.Read(v, 1, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(v, 1, i) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(U32, i, j, e) : {Me.Read(v, 1, _) == Some{x} : Maybe<&2, U32>}
  h

def bottom(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +v: Mm.Buffers, +w: Nt.Wd, +l: U32, +h: U32, g: Ch.Ground(w), +r: Lw.Is(n, ms, w, l, h)) -> Chain(Nil{}, Env{n, ms, m, new, old, shown, v}, w, l, h):
  (+o, +e) = g
  (r, K.p2.fst({l == Lt.Byte(2n) : U32}, Sa.Points(h), Sa.halves(Lw.Marked(n, ms), w, 2n, o, l, h, e, r)))

def points(+n: Lr.Nums, +w: Nt.Wd, +l: U32, +h: U32, p: Sa.Pointer(w), +r: Lr.Is(n, w, l, h)) -> Sa.Points(h):
  (+a, (+o, +e)) = p
  K.p2.snd({l == Lt.Byte(a) : U32}, Sa.Points(h), Sa.halves(n, w, a, o, l, h, e, r))

def Below(+fs: S.Frames(), +e: Env, +a: Nat) -> Type:
  @+l1: U32 -> @+k1: U32 -> Is(e, Word.of(e, 1n+a), l1, k1) -> Chain(fs, e, Word.of(e, 1n+a), l1, k1)

def link(+g: Fl.Frame, +rest: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +v: Mm.Buffers, +w: Nt.Wd, +l: U32, +h: U32, +a: Nat, +o: Bool,
  +hh: S.Holds(m, S.Lay{new, old}, shown, Re.Frames.tree(Con{g, rest}), w), +hr: Lw.Is(n, ms, w, l, h), +e: {w == Ch.Frame.ptr(a, o) : Nt.Wd}, +h4: Gc.Le(4n, a), +f8: Pc.Fits(Nat.mul(8n, a)), +pt: Sa.Pointer(Nt.Mem.get(m, 1n+a)), +hd: {Nt.Mem.get(m, a) == Head(g) : Nt.Wd},
  x: Lw.Has(n, ms, Nt.Mem.get(m, a), v, 1, a), y: Lw.Has(n, ms, Nt.Mem.get(m, 1n+a), v, 1, 1n+a), ih: Below(rest, Env{n, ms, m, new, old, shown, v}, a)) -> Chain(Con{g, rest}, Env{n, ms, m, new, old, shown, v}, w, l, h):
  (+lo, (+f, (+hf, (_, +rf)))) = x
  (+l1, (+k1, (+hw, (+rl, +rk)))) = y
  +el = {K.p2.fst({l == Lt.Byte(a) : U32}, Sa.Points(h), Sa.halves(Lw.Marked(n, ms), w, a, o, l, h, e, hr)) : {l == Lt.Byte(a) : U32}}
  ((hr, (hh, (%Equal.sym(U32, l, Lt.Byte(a), el) : {U32.is_eq(_, 16) == False{} : Bool}; Sa.byte.not(a, h4, f8)))), (a, (f, (l1, (k1, (((lo, (%hd : Lw.Is(n, ms, _, lo, f); hf)),
    (read.at(v, Be.Spot(l, 1), Lt.At(a, 1n), f, spot(a, 1n, l, el, f8), (%Sa.at.zero(a) : {Me.Read(v, 1, _) == Some{f} : Maybe<&2, U32>}; rf)),
      (read.at(v, Be.Spot(l, 2), Lt.At(a, 2n), l1, spot(a, 2n, l, el, f8), (%Sa.at.next(a) : {Me.Read(v, 1, _) == Some{l1} : Maybe<&2, U32>}; rl)),
        (read.at(v, U32.add(Be.Spot(l, 2), 1), Lt.At(a, 3n), k1, spot.last(a, l, el, f8), (%Sa.at.last(a) : {Me.Read(v, 1, _) == Some{k1} : Maybe<&2, U32>}; rk)),
          points(Lw.Marked(n, ms), Nt.Mem.get(m, 1n+a), l1, k1, pt, hw))))), ih(l1)(k1)(hw)))))))

def chain.next(+g: Fl.Frame, +rest: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +b: Nat, +v: Mm.Buffers, +w: Nt.Wd, +l: U32, +h: U32, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +op: Sa.Open(b, S.Lay{new, old}, shown), +ws: Lw.Words(m, n, ms, v, 1, 0n), +hr: Lw.Is(n, ms, w, l, h),
  +hh: S.Holds(m, S.Lay{new, old}, shown, Re.Frames.tree(Con{g, rest}), w), x: Ch.Next(Re.Frames.tree(rest), m, S.Lay{new, old}, shown, w), ih: @+a: Nat -> S.Holds(m, S.Lay{new, old}, shown, Re.Frames.tree(rest), Nt.Mem.get(m, 1n+a)) -> Below(rest, Env{n, ms, m, new, old, shown, v}, a)) ->
  Chain(Con{g, rest}, Env{n, ms, m, new, old, shown, v}, w, l, h):
  (+a, (+o, (+k, (+e, ((_, +h2), (+pl, +hx)))))) = x
  +pt = {Sa.pointer(rest, m, new, old, shown, Nt.Mem.get(m, 1n+a), hx) : Sa.Pointer(Nt.Mem.get(m, 1n+a))}
  +li = {Sa.inside(m, 1n+a, pt) : Gc.Le(2n+a, Nv.Wds.length(m))}
  +le = {K.le.trans(2n+a, Nv.Wds.length(m), Q.times2(13n, q), li, Wa.long(m, n, ms, v, q, fq, pg, ws)) : Gc.Le(2n+a, Q.times2(13n, q))}
  link(g, rest, n, ms, m, new, old, shown, v, w, l, h, a, o, hh, hr, e, Sa.free.low(b, a, k, h2, Sa.placed.free(b, new, old, shown, a, k, op, pl)), K.p2.fst(Pc.Fits(Nat.mul(8n, a)), Pc.Fits(Nat.add(Pw.Note0(a), 4n)), Sa.fits.of(a, q, fq, le)), pt, header(m, w, Head(g), a, o, e, starts(g, rest, m, S.Lay{new, old}, shown, w, hh)),
    Co.word.at(m, n, ms, v, q, a, fq, pg, Wa.before(1n+a, Q.times2(13n, q), le), ws), Co.word.at(m, n, ms, v, q, 1n+a, fq, pg, le, ws), ih(a)(hx))

# LEMMA
def chain(fs: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +b: Nat, +v: Mm.Buffers, +w: Nt.Wd, +l: U32, +h: U32, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +op: Sa.Open(b, S.Lay{new, old}, shown), +ws: Lw.Words(m, n, ms, v, 1, 0n), +hr: Lw.Is(n, ms, w, l, h),
  +hh: S.Holds(m, S.Lay{new, old}, shown, Re.Frames.tree(fs), w)) -> Chain(fs, Env{n, ms, m, new, old, shown, v}, w, l, h):
  match fs hh:
    case Nil{} +x:
      bottom(n, ms, m, new, old, shown, v, w, l, h, Ch.ground(m, S.Lay{new, old}, shown, w, x), hr)
    case Con{+g, +rest} +x:
      chain.next(g, rest, n, ms, m, new, old, shown, b, v, w, l, h, q, fq, pg, op, ws, hr, x, Ch.next(g, rest, m, S.Lay{new, old}, shown, w, x), +a => +hx => +l1 => +k1 => +r1 => chain(rest, n, ms, m, new, old, shown, b, v, Nt.Mem.get(m, 1n+a), l1, k1, q, fq, pg, op, ws, r1, hx))

# How long it is
# --------------

def read.one(e: Env, +i: U32, +x: U32, +y: U32, a: Read(e, i, x), b: Read(e, i, y)) -> {x == y : U32}:
  match e:
    case Env{_, _, _, _, _, _, +v}:
      K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(v, 1, i), Some{y}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 1, i), Some{x}, a), b))

def not.low(-X: Data, +l: U32, +e: {l == 16 : U32}, h: {U32.is_eq(l, 16) == False{} : Bool}) -> X:
  K.ft(X, (%e : {U32.is_eq(_, 16) == False{} : Bool}; h))

def Long(+as: S.Frames(), +bs: S.Frames()) -> Data:
  {List.length(&2, Fl.Frame, as) == List.length(&2, Fl.Frame, bs) : Nat}

# LEMMA: two chains that begin at the same address have as many frames
def length(as: S.Frames(), bs: S.Frames(), +e: Env, +w: Nt.Wd, +z: Nt.Wd, +l: U32, +h: U32, +k: U32, a: Chain(as, e, w, l, h), b: Chain(bs, e, z, l, k)) -> Long(as, bs):
  match as bs a b:
    case Nil{} Nil{} _ _:
      {==}
    case Nil{} Con{+g, +rest} Tuple{_, el} Tuple{Tuple{_, Tuple{_, no}}, _}:
      not.low(Long(Nil{}, Con{g, rest}), l, el, no)
    case Con{+g, +rest} Nil{} Tuple{Tuple{_, Tuple{_, no}}, _} Tuple{_, el}:
      not.low(Long(Con{g, rest}, Nil{}), l, el, no)
    case Con{_, +rs} Con{_, +qs} Tuple{_, Tuple{+p, Tuple{_, Tuple{+l1, Tuple{+k1, Tuple{Tuple{_, Tuple{_, Tuple{ra, _}}}, +ca}}}}}} Tuple{_, Tuple{+q, Tuple{_, Tuple{+l2, Tuple{+k2, Tuple{Tuple{_, Tuple{_, Tuple{rb, _}}}, +cb}}}}}}:
      +el = {read.one(e, Be.Spot(l, 2), l2, l1, rb, ra) : {l2 == l1 : U32}}
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Fl.Frame, rs), List.length(&2, Fl.Frame, qs), length(rs, qs, e, Word.of(e, 1n+p), Word.of(e, 1n+q), l1, k1, k2, ca, (%el : Chain(qs, e, Word.of(e, 1n+q), _, k2); cb)))
