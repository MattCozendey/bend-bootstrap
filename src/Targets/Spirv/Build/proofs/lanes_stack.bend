# The stack of a lane in the words of the buffer
# ==============================================
#
# The walk of the first lane (../../Machine/proofs/learn_pass.bend) reads words: Ls.Stack says what it finds. lanes_chain.bend says what a word that holds frames points to. LEMMA stack: so the word that holds the frames fs
# begins a stack gs, whose frames are those of fs, one after another (Follows).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/park_kept.bend as Pt
import ../../Machine/proofs/learn_step.bend as Lt
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/exp.bend as Ex
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_watch.bend as Wa
import ./lanes_copies.bend as Co
import ./lanes_frame.bend as Fr
import ./lanes_chain.bend as Ch

# A pointer to a frame
# --------------------

def eight(+a: Nat) -> {Q.times2(3n, a) == Nat.mul(8n, a) : Nat}:
  +e = {Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}} : Li.E}
  %Li.ev.ex(e, [a]) : {_ == Nat.mul(8n, a) : Nat}
  Li.lineq([a], Li.E.ex(e), Li.Ex.mul{8n, Li.Ex.v{0n}}, {==})

def low.byte(+a: Nat) -> {Cd.Low8(a) == Lt.Byte(a) : U32}:
  Equal.trans(U32, Cd.Low8(a), U32.from_nat(Q.times2(3n, a)), Lt.Byte(a), Q.u32.shl(3n, a),
    Equal.trans(U32, U32.from_nat(Q.times2(3n, a)), Gr.U(Q.times2(3n, a)), Lt.Byte(a), N.u32.from(Q.times2(3n, a)), Equal.cong(Nat, U32, z => Gr.U(z), Q.times2(3n, a), Nat.mul(8n, a), eight(a))))

def Points(+h: U32) -> Data:
  {Me.Bin.eval(Sh.Bin.shr{}, h, 7) == Some{12} : Maybe<&2, U32>}

def high.kind(+n: Lr.Nums, +a: Nat, o: Bool, +l: U32, +h: U32, r: Lr.Is(n, Ch.Frame.ptr(a, o), l, h)) -> Points(h):
  match n o r:
    case Lr.Nums{+ps, +ls, +ms} True{} Tuple{_, Tuple{_, e}}:
      %Equal.sym(U32, h, Lr.Hi(Lr.Nums{ps, ls, ms}, Cd.Wd.ref(Ch.Frame.ptr(a, True{}))), e) : Points(_)
      {==}
    case Lr.Nums{+ps, +ls, +ms} False{} Tuple{_, Tuple{_, e}}:
      %Equal.sym(U32, h, Lr.Hi(Lr.Nums{ps, ls, ms}, Cd.Wd.ref(Ch.Frame.ptr(a, False{}))), e) : Points(_)
      {==}

def halves(+n: Lr.Nums, +w: Nt.Wd, +a: Nat, +o: Bool, +l: U32, +h: U32, +e: {w == Ch.Frame.ptr(a, o) : Nt.Wd}, +r: Lr.Is(n, w, l, h)) -> K.P2({l == Lt.Byte(a) : U32}, Points(h)):
  +r1 = {(%e : Lr.Is(n, _, l, h); r) : Lr.Is(n, Ch.Frame.ptr(a, o), l, h)}
  (Equal.trans(U32, l, Cd.Low8(a), Lt.Byte(a), Fr.low(n, a, o, l, h, r1), low.byte(a)), high.kind(n, a, o, l, h, r1))

# not the bottom frame
def byte.not(+a: Nat, +h4: Gc.Le(4n, a), +f: Pc.Fits(Nat.mul(8n, a))) -> {U32.is_eq(Lt.Byte(a), 16) == False{} : Bool}:
  +le = {Li.lin([a], [Li.Hy{8n, Li.Ex.k{4n}, Li.Ex.v{0n}}], Li.Ex.k{17n}, Li.Ex.mul{8n, Li.Ex.v{0n}}, {==}, (h4, {==})) : Li.Le(17n, Nat.mul(8n, a))}
  Pp.other.word(Nat.mul(8n, a), 16n, f, {==}, Pt.eq.flip(16n, Nat.mul(8n, a), Pp.lt.ne(16n, Nat.mul(8n, a), le)))

# The places
# ----------

# the words of the lane's list of watched frames, and those of the runtime, are in no cell
def Clear.of(+b: Nat) -> H.Spots():
  [S.Low.words(), Gc.Spot{b, 960n}]

def Free(+b: Nat, +a: Nat, +n: Nat) -> Data:
  Hp.Spots.apart(Clear.of(b), a, n)

def free.has(ps: H.Spots(), +a: Nat, +n: Nat, +ls: H.Spots(), g: A.Apart(ps, ls), h: Gc.Spots.has(ps, a, n)) -> Hp.Spots.apart(ls, a, n):
  match ps g h:
    case Nil{} _ x:
      Empty.absurd(Hp.Spots.apart(ls, a, n), x)
    case Con{Gc.Spot{+b, +m}, _} Tuple{x, _} Inl{(e, f)}:
      %e : Hp.Spots.apart(ls, _, n)
      %f : Hp.Spots.apart(ls, b, _)
      x
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, more} Inr{r}:
      free.has(rest, a, n, ls, more, r)

# no cell of y, and no shown one, is there
def Open(+b: Nat, y: S.Lay, +shown: H.Spots()) -> Data:
  Gc.And(A.Apart(A.Lay.new(y), Clear.of(b)), Gc.And(A.Apart(A.Lay.old(y), Clear.of(b)), A.Apart(shown, Clear.of(b))))

def placed.free(+b: Nat, +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +a: Nat, +n: Nat, g: Open(b, S.Lay{new, old}, shown), h: Ch.Placed(new, old, shown, a, n)) -> Free(b, a, n):
  match g h:
    case Tuple{x, _} Inl{p}:
      free.has(new, a, n, Clear.of(b), x, p)
    case Tuple{_, Tuple{x, _}} Inr{Inl{p}}:
      free.has(old, a, n, Clear.of(b), x, p)
    case Tuple{_, Tuple{_, x}} Inr{Inr{p}}:
      free.has(shown, a, n, Clear.of(b), x, p)

# the first word of the entries, in halves
def Slots(+b: Nat) -> Nat:
  Nat.mul(2n, 1n+b)

def free.low(+b: Nat, +a: Nat, +n: Nat, +h2: Gc.Le(2n, n), g: Free(b, a, n)) -> Gc.Le(4n, a):
  match g:
    case Tuple{Inl{x}, _}:
      K.ff(Gc.Le(4n, a), (Li.lin([a, n], [Li.Hy{1n, Li.Ex.k{2n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}], Li.Ex.k{2n}, Li.Ex.k{1n}, {==}, (h2, (x, {==})))))
    case Tuple{Inr{x}, _}:
      x

def free.watch(+b: Nat, +a: Nat, +n: Nat, +h2: Gc.Le(2n, n), g: Free(b, a, n)) -> Either<&2, &2, Li.Le(Nat.add(Pw.Note0(a), 4n), Slots(b)), Li.Le(Nat.add(Slots(b), 48n), Pw.Note0(a))>:
  match g:
    case Tuple{_, Tuple{Inl{x}, _}}:
      Inl{Li.lin([a, b, n], [Li.Hy{2n, Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Hy{2n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{4n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (h2, (x, {==})))}
    case Tuple{_, Tuple{Inr{x}, _}}:
      Inr{Li.lin([a, b], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{1n}}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.k{48n}}, Li.Ex.mul{2n, Li.Ex.v{0n}}, {==}, (x, {==}))}

# A frame in the buffer
# ---------------------

def bit.of(b: Bool) -> {Bool.to_u32(b) == Me.Bit(b) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def two.more(+a: Nat, +i: Nat) -> {1n+Nat.add(i, Nat.double(a)) == Nat.add(Pw.Note0(a), 1n+i) : Nat}:
  +e = {Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.d{Li.E.v{0n}}}} : Li.E}
  %Li.ev.ex(e, [a, i]) : {_ == Nat.add(Pw.Note0(a), 1n+i) : Nat}
  Li.lineq([a, i], Li.E.ex(e), Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==})

def at.zero(+a: Nat) -> {U32.add(Ls.At(a), 1) == Lt.At(a, 1n) : U32}:
  %Equal.sym(U32, Ls.At(a), Gr.U(Nat.double(a)), Ls.at.u(a)) : {U32.add(_, 1) == Lt.At(a, 1n) : U32}
  Equal.trans(U32, U32.add(Gr.U(Nat.double(a)), 1), Gr.U(1n+Nat.double(a)), Lt.At(a, 1n), Gr.eq([a], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}}, {==}), Equal.cong(Nat, U32, z => Gr.U(z), 1n+Nat.double(a), Nat.add(Pw.Note0(a), 1n), two.more(a, 0n)))

def at.next(+a: Nat) -> {Ls.At(1n+a) == Lt.At(a, 2n) : U32}:
  Equal.trans(U32, Ls.At(1n+a), Gr.U(Nat.double(1n+a)), Lt.At(a, 2n), Ls.at.u(1n+a), Equal.cong(Nat, U32, z => Gr.U(z), Nat.double(1n+a), Nat.add(Pw.Note0(a), 2n), two.more(a, 1n)))

def at.last(+a: Nat) -> {U32.add(Ls.At(1n+a), 1) == Lt.At(a, 3n) : U32}:
  %Equal.sym(U32, Ls.At(1n+a), Gr.U(Nat.double(1n+a)), Ls.at.u(1n+a)) : {U32.add(_, 1) == Lt.At(a, 3n) : U32}
  Equal.trans(U32, U32.add(Gr.U(Nat.double(1n+a)), 1), Gr.U(1n+Nat.add(2n, Nat.double(a))), Lt.At(a, 3n), Gr.eq([a], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}}}, {==}), Equal.cong(Nat, U32, z => Gr.U(z), 1n+Nat.add(2n, Nat.double(a)), Nat.add(Pw.Note0(a), 3n), two.more(a, 2n)))

# the frame at a, with the halves l, k of its second word
def Reading(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +a: Nat, +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Bool, b => Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, k => K.P2(Lw.Is(n, ms, Nt.Mem.get(m, 1n+a), l, k), Lt.Reads(a, b, l, k, v))>>>

def reading(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +a: Nat, +v: Mm.Buffers, x: Lw.Has(n, ms, Nt.Mem.get(m, a), v, 1, a), y: Lw.Has(n, ms, Nt.Mem.get(m, 1n+a), v, 1, 1n+a)) -> Reading(n, ms, m, a, v):
  (_, (+f, (_, (_, +rf)))) = x
  (+l, (+k, (hw, (rl, rk)))) = y
  (Uw.Bit(f), (l, (k, (hw, ((f, ((%at.zero(a) : {Me.Read(v, 1, _) == Some{f} : Maybe<&2, U32>}; rf), Equal.trans(U32, U32.and(f, 1), Bool.to_u32(Uw.Bit(f)), Me.Bit(Uw.Bit(f)), Uw.and.one(f), bit.of(Uw.Bit(f))))),
    ((%at.next(a) : {Me.Read(v, 1, _) == Some{l} : Maybe<&2, U32>}; rl), (%at.last(a) : {Me.Read(v, 1, _) == Some{k} : Maybe<&2, U32>}; rk)))))))

def Is.ptr(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      True{}
    case _:
      False{}

# a word that is not blank is one of the memory
def in.memory(m: H.Mem(), k: Nat, +a: Nat, +o: Bool, h: {Nt.Mem.get(m, k) == Ch.Frame.ptr(a, o) : Nt.Wd}) -> Gc.Le(1n+k, Nv.Wds.length(m)):
  match m k:
    case Nil{} _:
      K.ff(Gc.Le(1n+k, 0n), Equal.cong(Nt.Wd, Bool, z => Is.ptr(z), Nt.Mem.get(Nil{}, k), Ch.Frame.ptr(a, o), h))
    case Con{_, +rest} 0n:
      K.le.of_zero(Nv.Wds.length(rest))
    case Con{_, +rest} 1n+(+j):
      in.memory(rest, j, a, o, h)

# The stack
# ---------

# the word w points to the frame at p, which is in the memory, behind the words of the runtime
def Link(+p: Nat, +m: H.Mem(), +w: Nt.Wd) -> Data:
  K.P2(Hp.Ex(Bool, o => {w == Ch.Frame.ptr(p, o) : Nt.Wd}), K.P2(Gc.Le(4n, p), Gc.Le(1n+p, Nv.Wds.length(m))))

# the frames gs of the buffer are the frames fs, which the word w holds
def Follows(fs: S.Frames(), gs: Lt.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd) -> Data:
  match fs gs:
    case Nil{} Nil{}:
      Ch.Ground(w)
    case Con{+f, +rest} Con{Lt.Frame{+p, +h, _}, hs}:
      K.P2(K.P2(S.Holds(m, y, shown, Re.Frames.tree(Con{f, rest}), w), Link(p, m, w)), K.P2(Lw.Is(n, ms, w, Lt.Byte(p), h), Follows(rest, hs, n, ms, m, y, shown, Nt.Mem.get(m, 1n+p))))
    case _ _:
      Empty

def Stacked(+fs: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +b: Nat, +v: Mm.Buffers, +w: Nt.Wd, +l: U32, +h: U32) -> Data:
  Sigma<&2, &2, Lt.Frames(), gs => K.P2(Follows(fs, gs, n, ms, m, y, shown, w), Lt.Stack(gs, l, h, Slots(b), v))>

# the bottom frame ends the walk
def bottom(+n: Lr.Nums, +w: Nt.Wd, +l: U32, +h: U32, +b: Nat, +v: Mm.Buffers, g: Ch.Ground(w), r: Lr.Is(n, w, l, h)) -> Lt.Stack(Nil{}, l, h, Slots(b), v):
  (+o, +e) = g
  +x = {halves(n, w, 2n, o, l, h, e, r) : K.P2({l == Lt.Byte(2n) : U32}, Points(h))}
  +el = {K.p2.fst({l == Lt.Byte(2n) : U32}, Points(h), x) : {l == 16 : U32}}
  (12, (K.p2.snd({l == Lt.Byte(2n) : U32}, Points(h), x), (%Equal.sym(U32, l, 16, el) : {U32.and(Me.Bit(U32.is_eq(12, 12)), Me.Bit(U32.is_ne(_, 16))) == 0 : U32}; {==})))

def Pointer(+w: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Bool, o => {w == Ch.Frame.ptr(a, o) : Nt.Wd}))

def pointer.next(+z: Gc.Tree, +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +w: Nt.Wd, h: Ch.Next(z, m, S.Lay{new, old}, shown, w)) -> Pointer(w):
  (a, (o, (_, (e, _)))) = h
  (a, (o, e))

def pointer.low(+w: Nt.Wd, h: Ch.Ground(w)) -> Pointer(w):
  (o, e) = h
  (2n, (o, e))

def pointer(fs: S.Frames(), +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +w: Nt.Wd, h: S.Holds(m, S.Lay{new, old}, shown, Re.Frames.tree(fs), w)) -> Pointer(w):
  match fs h:
    case Nil{} x:
      pointer.low(w, Ch.ground(m, S.Lay{new, old}, shown, w, x))
    case Con{+f, +rest} x:
      pointer.next(Re.Frames.tree(rest), m, new, old, shown, w, Ch.next(f, rest, m, S.Lay{new, old}, shown, w, x))

def inside(+m: H.Mem(), +k: Nat, h: Pointer(Nt.Mem.get(m, k))) -> Gc.Le(1n+k, Nv.Wds.length(m)):
  (+a, (+o, e)) = h
  in.memory(m, k, a, o, e)

def four(+a: Nat, +f: Pc.Fits(Nat.double(2n+a))) -> Pc.Fits(Nat.add(Pw.Note0(a), 4n)):
  +e = {Li.E.d{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}} : Li.E}
  +q = {(%Li.ev.ex(e, [a]) : {_ == Nat.add(Pw.Note0(a), 4n) : Nat}; Li.lineq([a], Li.E.ex(e), Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.k{4n}}, {==})) : {Nat.double(2n+a) == Nat.add(Pw.Note0(a), 4n) : Nat}}
  %q : Pc.Fits(_)
  f

# the frame at a is in the buffer
def fits.of(+a: Nat, +q: Nat, +fq: Wa.Fits16(q), +le: Gc.Le(2n+a, Q.times2(13n, q))) -> K.P2(Pc.Fits(Nat.mul(8n, a)), Pc.Fits(Nat.add(Pw.Note0(a), 4n))):
  +f29 = {N.fits.le(Nu.n29(), 2n+a, Q.times2(13n, q), le, D.fits.times2(13n, Nu.n16(), q, fq)) : {N.fits(Nu.n29(), 2n+a) == True{} : Bool}}
  +fa = {N.fits.le(Nu.n29(), a, 2n+a, K.le.right(2n, a), f29) : {N.fits(Nu.n29(), a) == True{} : Bool}}
  ((%eight(a) : Pc.Fits(_); D.fits.times2(3n, Nu.n29(), a, fa)),
    four(a, N.fits.more(Nu.n30(), 2n, Q.times2(1n, 2n+a), D.fits.times2(1n, Nu.n29(), 2n+a, f29))))

# one frame, and the stack below it
def push(+f: Fl.Frame, +rest: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +b: Nat, +v: Mm.Buffers, +w: Nt.Wd, +l: U32, +h: U32, +a: Nat, +o: Bool, +k: Nat, +q: Nat, +fq: Wa.Fits16(q), +hh: S.Holds(m, y, shown, Re.Frames.tree(Con{f, rest}), w), +hr: Lw.Is(n, ms, w, l, h), +e: {w == Ch.Frame.ptr(a, o) : Nt.Wd}, +h2: Gc.Le(2n, k), +g: Free(b, a, k), +le: Gc.Le(2n+a, Q.times2(13n, q)), +lm: Gc.Le(1n+a, Nv.Wds.length(m)),
  +rd: Bool, +l1: U32, +h1: U32, +hrd: Lt.Reads(a, rd, l1, h1, v), s: Stacked(rest, n, ms, m, y, shown, b, v, Nt.Mem.get(m, 1n+a), l1, h1)) -> Stacked(Con{f, rest}, n, ms, m, y, shown, b, v, w, l, h):
  (+gs, (fo, st)) = s
  +x = {halves(Lw.Marked(n, ms), w, a, o, l, h, e, hr) : K.P2({l == Lt.Byte(a) : U32}, Points(h))}
  +el = {K.p2.fst({l == Lt.Byte(a) : U32}, Points(h), x) : {l == Lt.Byte(a) : U32}}
  +ft = {fits.of(a, q, fq, le) : K.P2(Pc.Fits(Nat.mul(8n, a)), Pc.Fits(Nat.add(Pw.Note0(a), 4n)))}
  +f8 = {K.p2.fst(Pc.Fits(Nat.mul(8n, a)), Pc.Fits(Nat.add(Pw.Note0(a), 4n)), ft) : Pc.Fits(Nat.mul(8n, a))}
  (Con{Lt.Frame{a, h, rd}, gs}, (((hh, ((o, e), (free.low(b, a, k, h2, g), lm))), ((%el : Lw.Is(n, ms, w, _, h); hr), fo)), (((el, {==}), (K.p2.snd({l == Lt.Byte(a) : U32}, Points(h), x), (%Equal.sym(U32, l, Lt.Byte(a), el) : {U32.is_eq(_, 16) == False{} : Bool}; byte.not(a, free.low(b, a, k, h2, g), f8)))), ((ft, free.watch(b, a, k, h2, g)), (l1, (h1, (hrd, st)))))))

def stack.read(+f: Fl.Frame, +rest: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +b: Nat, +v: Mm.Buffers, +w: Nt.Wd, +l: U32, +h: U32, +a: Nat, +o: Bool, +k: Nat, +q: Nat, +fq: Wa.Fits16(q), +hh: S.Holds(m, y, shown, Re.Frames.tree(Con{f, rest}), w), +hr: Lw.Is(n, ms, w, l, h), +e: {w == Ch.Frame.ptr(a, o) : Nt.Wd}, +h2: Gc.Le(2n, k), +g: Free(b, a, k), +le: Gc.Le(2n+a, Q.times2(13n, q)), +lm: Gc.Le(1n+a, Nv.Wds.length(m)), r: Reading(n, ms, m, a, v),
  ih: @+l1: U32 -> @+h1: U32 -> Lw.Is(n, ms, Nt.Mem.get(m, 1n+a), l1, h1) -> Stacked(rest, n, ms, m, y, shown, b, v, Nt.Mem.get(m, 1n+a), l1, h1)) -> Stacked(Con{f, rest}, n, ms, m, y, shown, b, v, w, l, h):
  (+rd, (+l1, (+h1, (hr1, +hrd)))) = r
  push(f, rest, n, ms, m, y, shown, b, v, w, l, h, a, o, k, q, fq, hh, hr, e, h2, g, le, lm, rd, l1, h1, hrd, ih(l1)(h1)(hr1))

def stack.next(+f: Fl.Frame, +rest: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +b: Nat, +v: Mm.Buffers, +w: Nt.Wd, +l: U32, +h: U32, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +g: Open(b, S.Lay{new, old}, shown), +ws: Lw.Words(m, n, ms, v, 1, 0n), +hr: Lw.Is(n, ms, w, l, h), +hh: S.Holds(m, S.Lay{new, old}, shown, Re.Frames.tree(Con{f, rest}), w), x: Ch.Next(Re.Frames.tree(rest), m, S.Lay{new, old}, shown, w),
  ih: @+a: Nat -> S.Holds(m, S.Lay{new, old}, shown, Re.Frames.tree(rest), Nt.Mem.get(m, 1n+a)) -> @+l1: U32 -> @+h1: U32 -> Lw.Is(n, ms, Nt.Mem.get(m, 1n+a), l1, h1) -> Stacked(rest, n, ms, m, S.Lay{new, old}, shown, b, v, Nt.Mem.get(m, 1n+a), l1, h1)) -> Stacked(Con{f, rest}, n, ms, m, S.Lay{new, old}, shown, b, v, w, l, h):
  (+a, (+o, (+k, (+e, ((_, +h2), (+pl, +hx)))))) = x
  +li = {inside(m, 1n+a, pointer(rest, m, new, old, shown, Nt.Mem.get(m, 1n+a), hx)) : Gc.Le(2n+a, Nv.Wds.length(m))}
  +le = {K.le.trans(2n+a, Nv.Wds.length(m), Q.times2(13n, q), li, Wa.long(m, n, ms, v, q, fq, pg, ws)) : Gc.Le(2n+a, Q.times2(13n, q))}
  stack.read(f, rest, n, ms, m, S.Lay{new, old}, shown, b, v, w, l, h, a, o, k, q, fq, hh, hr, e, h2, placed.free(b, new, old, shown, a, k, g, pl), le, Wa.before(1n+a, Nv.Wds.length(m), li),
    reading(n, ms, m, a, v, Co.word.at(m, n, ms, v, q, a, fq, pg, Wa.before(1n+a, Q.times2(13n, q), le), ws), Co.word.at(m, n, ms, v, q, 1n+a, fq, pg, le, ws)), ih(a)(hx))

# LEMMA
def stack(fs: S.Frames(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +b: Nat, +v: Mm.Buffers, +w: Nt.Wd, +l: U32, +h: U32, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +g: Open(b, S.Lay{new, old}, shown), +ws: Lw.Words(m, n, ms, v, 1, 0n), +hr: Lw.Is(n, ms, w, l, h), +hh: S.Holds(m, S.Lay{new, old}, shown, Re.Frames.tree(fs), w)) ->
  Stacked(fs, n, ms, m, S.Lay{new, old}, shown, b, v, w, l, h):
  match fs hh:
    case Nil{} +x:
      (Nil{}, (Ch.ground(m, S.Lay{new, old}, shown, w, x), bottom(Lw.Marked(n, ms), w, l, h, b, v, Ch.ground(m, S.Lay{new, old}, shown, w, x), hr)))
    case Con{+f, +rest} +x:
      stack.next(f, rest, n, ms, m, new, old, shown, b, v, w, l, h, q, fq, pg, g, ws, hr, x, Ch.next(f, rest, m, S.Lay{new, old}, shown, w, x),
        +a => hx => +l1 => +h1 => hr1 => stack(rest, n, ms, m, new, old, shown, b, v, Nt.Mem.get(m, 1n+a), l1, h1, q, fq, pg, g, ws, hr1, hx))
