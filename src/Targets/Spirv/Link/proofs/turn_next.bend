# A turn of the lane machine in Rt.scan
# =====================================
#
# The function starts with a marked instruction (../../Machine/proofs/marked_turn.bend). Here is what a lane keeps from one turn of the machine to the
# next while it is there, and what it has when it leaves: the words of the end, and no flag of the scan that a later one would find.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/u32_group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/words.bend as Mw
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./tests.bend as Te
import ./cells.bend as Ce
import ./slide_spec.bend as Ss
import ./slide_means.bend as Sm
import ./slide_cells.bend as Sc
import ./scan_spec.bend as Sp
import ./scan_look.bend as Lo
import ./turn_spec.bend as Ts
import ./turn_vars.bend as Tv
import ./turn_mem.bend as Tm
import ./turn_ctl.bend as Tc
import ./turn_copy.bend as Ty
import ../../Machine/proofs/floats/common.bend as Fc

import ./turn_rest.bend as Tr
import ./state.bend as St
import ./refs.bend as Rf
import ./slide_word.bend as Sw
import ./scan_word.bend as Wv
import ./scan_cases.bend as Ca
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as Ta
import ../../../shared/word.bend as Wo
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_move.bend as Mv
import ../../../../Compiler/Runtime/proofs/scan_code.bend as Co

import ./turn_words.bend as Tw

import ./turn_move.bend as Tq
import ./scan_means.bend as Se
import ./turn_find.bend as Tf
import ./turn_bulk.bend as Tb
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/puts.bend as Pu
import ./turn_row.bend as Rw
import ../../Model/shared/shared/tree.bend as Tree

def Kept.x(s: Ts.Kept) -> Nat:
  match s:
    case Ts.Kept{_, _, x, _, _, _, _}:
      x

# the word i of control is there
def There(+m: Mm.Buffers, +i: U32) -> Data:
  Sigma<&2, &2, U32, +x => {Me.Read(m, 0, i) == Some{x} : Maybe<&2, U32>}>

# the machine reads the local 2 and the high half of the local 0 too, but does nothing with them
def Reads(+m: Mm.Buffers, +fp: U32) -> Data:
  K.P2(There(m, B.Local(fp, 2)), K.P2(There(m, U32.add(B.Local(fp, 2), 1)), There(m, U32.add(B.Local(fp, 0), 1))))

# and a turn writes none of these
def Apart(+fp: U32, +rel: U32) -> Data:
  K.P2({Ts.Among(Ts.Writes(fp, rel), B.Local(fp, 2)) == False{} : Bool}, K.P2({Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 2), 1)) == False{} : Bool}, {Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 0), 1)) == False{} : Bool}))

def Vars(+vs: Tv.Vs(), +fp: U32, +rel: U32, +pc: U32, +left: U32, +run: U32) -> Data:
  K.P2(K.P2(K.P2(B.V(vs, Ma.Pc(), pc), B.V(vs, Ma.Fp(), fp)), K.P2(B.V(vs, Ma.Left(), left), K.P2(B.V(vs, Gr.On(), 1), Mt.Quiet(vs)))), K.P2(K.P2(B.V(vs, Gr.Rel(), rel), B.V(vs, Ma.Run(), run)), {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool}))

# the lane is at the marked instruction, and at most k steps are left up to the end e. left and run: the turns that are left in the dispatch, and whether
# the lane runs
def Here(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +vs: Tv.Vs(), +m: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat) -> Data:
  K.P2(K.P2(Vars(vs, fp, rel, pc, left, run), K.P2(Mt.Marked(m, pc, 2), Reads(m, fp))),
    K.P2(K.P2(Sp.Good(n, q, Ts.Kept.words(s), m), Ts.Control(m, fp, rel, lo, hi, s)), K.P2(K.P2(Ts.Rest(lo, hi, base, s), Sp.Inv(Ts.Kept.pass(s), base, end)), Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e))))

# what is left gets less
def Shorter(+k: Nat, +k2: Nat, +s: Ts.Kept, +s2: Ts.Kept) -> Data:
  Either<&2, &2, Li.Le(1n+k2, k), K.P2(Li.Le(k2, k), Li.Le(1n+Ts.Kept.left(s2), Ts.Kept.left(s)))>

# the scan is over: the lane is at the first instruction of the function, which finds no word more. The slice says 0 for the next scan
def Done(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +ws: Tv.Vs(), +m: Mm.Buffers) -> Data:
  K.P2(K.P2(B.V(ws, Ma.Pc(), U32.add(pc, 4)), Sp.Good(n, q, S.Pass.words(e), m)), K.P2(K.P2(Ts.Holds(m, 24, Cd.Low8(S.Pass.up(e))), Ts.Holds(m, B.Local(fp, 0), Cd.Low8(Tb.Pass.x(e)))), K.P2(Ts.Holds(m, Ts.Follow(rel), 0), Ts.Holds(m, Ts.Many(rel), 0))))

def Next(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +vs: Tv.Vs(), +m: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, +ws: Tv.Vs(), +m2: Mm.Buffers, +s2: Ts.Kept, +k2: Nat) -> Type:
  B.Both(K.P2(Tv.Does(Gr.Group.turn(), vs, m, ws, m2), K.P2({Bs.Mask(Mt.Changed(), ws) == Bs.Mask(Mt.Changed(), vs) : Tv.Vs()}, K.P2(B.V(ws, Ma.Left(), Mt.Left.next(left)), K.P2(B.V(ws, Ma.Run(), Mt.Run.next(run, left)), {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>})))),
    B.Both(Either<&2, &2, K.P2(Here(n, q, fp, rel, pc, lo, hi, base, end, e, ws, m2, Mt.Left.next(left), Mt.Run.next(run, left), s2, k2), Shorter(k, k2, s, s2)), Done(n, q, fp, rel, pc, lo, hi, base, end, e, ws, m2)>, Ts.Else(m, m2, fp, rel, lo, hi, base, end)))

def Nexts(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +vs: Tv.Vs(), +m: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat) -> Type:
  Sigma<&1, &1, Tv.Vs(), +ws => Sigma<&1, &1, Mm.Buffers, +m2 => Sigma<&1, &1, Ts.Kept, +s2 => Sigma<&1, &1, Nat, +k2 => Next(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, ws, m2, s2, k2)>>>>

# LAW: a turn of the lane machine in a scan
def Scan.next() -> Type:
  @+n: Re.Nums -> @+q: Nat -> @+fp: U32 -> @+rel: U32 -> @+pc: U32 -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat -> @+e: S.Pass -> @+vs: Tv.Vs() -> @+m: Mm.Buffers -> @+left: U32 -> @+run: U32 -> @+s: Ts.Kept -> @+k: Nat ->
  @fq: {N.fits(Nms.n16(), q) == True{} : Bool} -> @room: Li.Le(end, Q.times2(13n, q)) -> @ord: Li.Le(lo, hi) -> @high: Li.Le(hi, base) -> @low: Li.Le(base, end) -> @differ: {Ts.Differ(Con{20, Con{22, Ts.Writes(fp, rel)}}) == True{} : Bool} -> @apart: Apart(fp, rel) ->
  @here: Here(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k) -> Nexts(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k)

# The start of a scan
# -------------------

# LAW: with 0 in the two words of the slice, the registers and the local are those of a scan from x on
def begin(+m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, +ws: S.Ws(), +top: Nat, +x: Nat, +h20: Ts.Holds(m, 20, Cd.Low8(lo)), +h22: Ts.Holds(m, 22, Cd.Low8(hi)), +h24: Ts.Holds(m, 24, Cd.Low8(top)), +hx: Ts.Holds(m, B.Local(fp, 0), Cd.Low8(x)),
  +hf: Ts.Holds(m, Ts.Follow(rel), 0), +hm: Ts.Holds(m, Ts.Many(rel), 0), +ha: There(m, Ts.From(rel)), +hb: There(m, Ts.Into(rel))) -> Ts.Control(m, fp, rel, lo, hi, Ts.Kept{ws, top, x, False{}, 0n, 0n, 0n}):
  (+y, +gy) = ha
  (+z, +gz) = hb
  ((h20, h22), ((h24, hx), ((hf, hm), (y, (z, ((gy, gz), Unit{}))))))

# Words that no turn writes
# -------------------------

def there.keep(+m: Mm.Buffers, +m2: Mm.Buffers, +fp: U32, +rel: U32, +i: U32, +e: {Me.Read(m2, 0, i) == Me.Read(m, 0, i) : Maybe<&2, U32>}, h: There(m, i)) -> There(m2, i):
  (+x, +g) = h
  (x, Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, i), Me.Read(m, 0, i), Some{x}, e, g))

def code.keep(+m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +x: U32, +e: {Me.Read(m2, 3, i) == Me.Read(m, 3, i) : Maybe<&2, U32>}, +g: {Me.Read(m, 3, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(m2, 3, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, i), Me.Read(m, 3, i), Some{x}, e, g)

# the words that a turn has to find, after the turn too
def Still(+m: Mm.Buffers, +m2: Mm.Buffers, +fp: U32, +pc: U32) -> Data:
  K.P2(K.P2(K.P2({Me.Read(m2, 3, pc) == Me.Read(m, 3, pc) : Maybe<&2, U32>}, {Me.Read(m2, 3, U32.add(pc, 1)) == Me.Read(m, 3, U32.add(pc, 1)) : Maybe<&2, U32>}), K.P2({Me.Read(m2, 3, U32.add(pc, 2)) == Me.Read(m, 3, U32.add(pc, 2)) : Maybe<&2, U32>}, {Me.Read(m2, 3, U32.add(pc, 3)) == Me.Read(m, 3, U32.add(pc, 3)) : Maybe<&2, U32>})),
    K.P2({Me.Read(m2, 0, B.Local(fp, 2)) == Me.Read(m, 0, B.Local(fp, 2)) : Maybe<&2, U32>}, K.P2({Me.Read(m2, 0, U32.add(B.Local(fp, 2), 1)) == Me.Read(m, 0, U32.add(B.Local(fp, 2), 1)) : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(B.Local(fp, 0), 1)) == Me.Read(m, 0, U32.add(B.Local(fp, 0), 1)) : Maybe<&2, U32>})))

def marked.keep(+m: Mm.Buffers, +m2: Mm.Buffers, +fp: U32, +pc: U32, h: Mt.Marked(m, pc, 2), g: Still(m, m2, fp, pc)) -> Mt.Marked(m2, pc, 2):
  match h g:
    case Tuple{Tuple{+a, +b}, Tuple{+c, +d}} Tuple{Tuple{Tuple{+e, +f}, Tuple{+i, +j}}, _}:
      ((code.keep(m, m2, pc, 189, e, a), code.keep(m, m2, U32.add(pc, 1), 2, f, b)), (code.keep(m, m2, U32.add(pc, 2), 0, i, c), code.keep(m, m2, U32.add(pc, 3), 4, j, d)))

def reads.keep(+m: Mm.Buffers, +m2: Mm.Buffers, +fp: U32, +rel: U32, +pc: U32, h: Reads(m, fp), g: Still(m, m2, fp, pc)) -> Reads(m2, fp):
  match h g:
    case Tuple{+a, Tuple{+b, +c}} Tuple{_, Tuple{+d, Tuple{+e, +f}}}:
      (there.keep(m, m2, fp, rel, B.Local(fp, 2), d, a), (there.keep(m, m2, fp, rel, U32.add(B.Local(fp, 2), 1), e, b), there.keep(m, m2, fp, rel, U32.add(B.Local(fp, 0), 1), f, c)))

# One turn
# --------

# the next instruction is not this one
def moves(+pc: U32, +h: {U32.add(pc, 4) == pc : U32}) -> {True{} == False{} : Bool}:
  Equal.cong(U32, Bool, z => U32.is_eq(z, 4), 4, 0, G.cancel(4, 0, pc, Equal.trans(U32, U32.add(4, pc), U32.add(pc, 4), U32.add(0, pc), G.comm(4, pc), Equal.trans(U32, U32.add(pc, 4), pc, U32.add(0, pc), h, Equal.sym(U32, U32.add(0, pc), pc, G.zero.l(pc))))))

def one.next(+us: Tv.Vs(), +a: U32, +b: U32, +g: B.V(us, Ma.Next(), a), +h: B.V(us, Ma.Next(), b)) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, Me.At(U32, us, Ma.Next(), 0), Some{b}, Equal.sym(Maybe<&2, U32>, Me.At(U32, us, Ma.Next(), 0), Some{a}, g), h))

def shorter(+us: Tv.Vs(), +pc: U32, +k: Nat, +k2: Nat, +s: Ts.Kept, +s2: Ts.Kept, +v: B.V(us, Ma.Next(), pc), h: Rw.Less(us, pc, k, k2, s, s2)) -> Shorter(k, k2, s, s2):
  match h:
    case Inl{+a}:
      Inl{a}
    case Inr{(+a, Inl{+b})}:
      Inr{(a, b)}
    case Inr{(_, Inr{+w})}:
      K.ft(Shorter(k, k2, s, s2), moves(pc, one.next(us, U32.add(pc, 4), pc, w, v)))

# the last turn leaves no flag
def flag.none(s: Ts.Kept, +e: S.Pass, +w: {S.Pass.more(e) == False{} : Bool}, +p: {Ts.Kept.pass(s) == e : S.Pass}) -> {Tq.Kept.last(s) == False{} : Bool}:
  match s:
    case Ts.Kept{+ws, +top, +x, +last, +k, +a, +c}:
      K.p2.fst({last == False{} : Bool}, {Nat.is_lt(x, top) == False{} : Bool}, Mt.or.no(last, Nat.is_lt(x, top), (%Equal.sym(S.Pass, Ts.Kept.pass(Ts.Kept{ws, top, x, last, k, a, c}), e, p) : {S.Pass.more(_) == False{} : Bool}; w)))

def over.at(+ws: S.Ws(), +top: Nat, +x: Nat, +a: Nat, +c: Nat, +n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +us: Tv.Vs(), +m2: Mm.Buffers, +v: B.V(us, Ma.Pc(), U32.add(pc, 4)), +p: {S.Pass{ws, top, x, False{}} == e : S.Pass}, +good: Sp.Good(n, q, ws, m2), h: Ts.Control(m2, fp, rel, lo, hi, Ts.Kept{ws, top, x, False{}, 0n, a, c})) -> Done(n, q, fp, rel, pc, lo, hi, base, end, e, us, m2):
  match h:
    case Tuple{_, Tuple{Tuple{+h24, +hx}, Tuple{Tuple{+hf, +hm}, _}}}:
      %p : Done(n, q, fp, rel, pc, lo, hi, base, end, _, us, m2)
      ((v, good), ((h24, hx), (hf, hm)))

def over(s: Ts.Kept, +n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +us: Tv.Vs(), +m2: Mm.Buffers, +v: B.V(us, Ma.Pc(), U32.add(pc, 4)), +w: {S.Pass.more(e) == False{} : Bool}, +z: {Ts.Kept.left(s) == 0n : Nat}, +p: {Ts.Kept.pass(s) == e : S.Pass}, +good: Sp.Good(n, q, Ts.Kept.words(s), m2), +h: Ts.Control(m2, fp, rel, lo, hi, s)) -> Done(n, q, fp, rel, pc, lo, hi, base, end, e, us, m2):
  match s:
    case Ts.Kept{+ws, +top, +x, +last, +k, +a, +c}:
      +f = {flag.none(Ts.Kept{ws, top, x, last, k, a, c}, e, w, p) : {last == False{} : Bool}}
      +h1 = {(%z : Ts.Control(m2, fp, rel, lo, hi, Ts.Kept{ws, top, x, last, _, a, c}); h) : Ts.Control(m2, fp, rel, lo, hi, Ts.Kept{ws, top, x, last, 0n, a, c})}
      +h2 = {(%f : Ts.Control(m2, fp, rel, lo, hi, Ts.Kept{ws, top, x, _, 0n, a, c}); h1) : Ts.Control(m2, fp, rel, lo, hi, Ts.Kept{ws, top, x, False{}, 0n, a, c})}
      +p1 = {(%z : {Ts.Kept.pass(Ts.Kept{ws, top, x, last, _, a, c}) == e : S.Pass}; p) : {S.Pass{ws, top, x, last} == e : S.Pass}}
      over.at(ws, top, x, a, c, n, q, fp, rel, pc, lo, hi, base, end, e, us, m2, v, (%f : {S.Pass{ws, top, x, _} == e : S.Pass}; p1), good, h2)

def next.where(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +vs: Tv.Vs(), +m: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +ord: Li.Le(lo, hi), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +differ: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +apart: Apart(fp, rel), +hp: B.V(vs, Ma.Pc(), pc), +hf: B.V(vs, Ma.Fp(), fp), +hl: B.V(vs, Ma.Left(), left), +ho: B.V(vs, Gr.On(), 1), +hg: Mt.Quiet(vs), +hr: B.V(vs, Gr.Rel(), rel), +hn: B.V(vs, Ma.Run(), run), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool}, +code: Mt.Marked(m, pc, 2), +reads: Reads(m, fp), +ends: Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e), +s2: Ts.Kept, +k2: Nat, +ws: Tv.Vs(), +m2: Mm.Buffers, +nx: U32, +vp: B.V(ws, Ma.Pc(), nx), +mask: {Bs.Mask(Mt.Changed(), ws) == Bs.Mask(Mt.Changed(), vs) : Tv.Vs()}, +vl: B.V(ws, Ma.Left(), Mt.Left.next(left)), +vr: B.V(ws, Ma.Run(), Mt.Run.next(run, left)), +good: Sp.Good(n, q, Ts.Kept.words(s2), m2), +ctl: Ts.Control(m2, fp, rel, lo, hi, s2), +rst: Ts.Rest(lo, hi, base, s2), +inv: Sp.Inv(Ts.Kept.pass(s2), base, end), +en: Rw.Ends(k2, Ts.Kept.pass(s2), lo, hi, end, e), +st: Still(m, m2, fp, pc), h: Either<&2, &2, K.P2({nx == pc : U32}, Shorter(k, k2, s, s2)), K.P2({nx == U32.add(pc, 4) : U32}, K.P2({Ts.Kept.left(s2) == 0n : Nat}, {Ts.Kept.pass(s2) == e : S.Pass}))>) ->
  Either<&2, &2, K.P2(Here(n, q, fp, rel, pc, lo, hi, base, end, e, ws, m2, Mt.Left.next(left), Mt.Run.next(run, left), s2, k2), Shorter(k, k2, s, s2)), Done(n, q, fp, rel, pc, lo, hi, base, end, e, ws, m2)>:
  match h:
    case Inl{(+a, +b)}:
      +v1 = {(%a : B.V(ws, Ma.Pc(), _); vp) : B.V(ws, Ma.Pc(), pc)}
      Inl{((((((v1, Mt.fixed(Mt.Changed(), vs, ws, Ma.Fp(), fp, {==}, mask, hf)), (vl, (Mt.fixed(Mt.Changed(), vs, ws, Gr.On(), 1, {==}, mask, ho), (Mt.fixed(Mt.Changed(), vs, ws, Gr.Goes(), 0, {==}, mask, K.p2.fst(B.V(vs, Gr.Goes(), 0), B.V(vs, Gr.Again(), 0), hg)), Mt.fixed(Mt.Changed(), vs, ws, Gr.Again(), 0, {==}, mask, K.p2.snd(B.V(vs, Gr.Goes(), 0), B.V(vs, Gr.Again(), 0), hg)))))), ((Mt.fixed(Mt.Changed(), vs, ws, Gr.Rel(), rel, {==}, mask, hr), vr), Mt.same.size(Mt.Changed(), vs, ws, mask, size))),
        (marked.keep(m, m2, fp, pc, code, st), reads.keep(m, m2, fp, rel, pc, reads, st))), ((good, ctl), ((rst, inv), en))), b)}
    case Inr{(+a, (+z, +p))}:
      Inr{over(s2, n, q, fp, rel, pc, lo, hi, base, end, e, ws, m2, (%a : B.V(ws, Ma.Pc(), _); vp), K.p2.fst({S.Pass.more(e) == False{} : Bool}, S.Fine(k2, Ts.Kept.pass(s2), lo, hi, end), K.p2.snd({S.Pass.steps(k2, Ts.Kept.pass(s2), lo, hi) == e : S.Pass}, K.P2({S.Pass.more(e) == False{} : Bool}, S.Fine(k2, Ts.Kept.pass(s2), lo, hi, end)), en)), z, p, good, ctl)}

# nx: the next instruction
def next.of(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +vs: Tv.Vs(), +m: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +ord: Li.Le(lo, hi), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +differ: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +apart: Apart(fp, rel), +hp: B.V(vs, Ma.Pc(), pc), +hf: B.V(vs, Ma.Fp(), fp), +hl: B.V(vs, Ma.Left(), left), +ho: B.V(vs, Gr.On(), 1), +hg: Mt.Quiet(vs), +hr: B.V(vs, Gr.Rel(), rel), +hn: B.V(vs, Ma.Run(), run), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool}, +code: Mt.Marked(m, pc, 2), +reads: Reads(m, fp), +ends: Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e), +x0: U32, +x1: U32, +y1: U32, +us: Tv.Vs(), +m2: Mm.Buffers, +ar: {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}, +s2: Ts.Kept, +k2: Nat, +same: {B.Scan.rest(us) == B.Scan.rest(Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1)) : Tv.Vs()}, +good: Sp.Good(n, q, Ts.Kept.words(s2), m2), +ctl: Ts.Control(m2, fp, rel, lo, hi, s2), +rst: Ts.Rest(lo, hi, base, s2), +inv: Sp.Inv(Ts.Kept.pass(s2), base, end), +en: Rw.Ends(k2, Ts.Kept.pass(s2), lo, hi, end, e), +less: Rw.Less(us, pc, k, k2, s, s2), +st: Still(m, m2, fp, pc), els: Ts.Else(m, m2, fp, rel, lo, hi, base, end), +nx: U32, +wh: Either<&2, &2, K.P2({nx == pc : U32}, Shorter(k, k2, s, s2)), K.P2({nx == U32.add(pc, 4) : U32}, K.P2({Ts.Kept.left(s2) == 0n : Nat}, {Ts.Kept.pass(s2) == e : S.Pass}))>, h: K.P2(Mt.Does(Gr.Group.turn(), vs, m, Mt.Ended(us, nx, left), m2), K.P2(B.V(Mt.Ended(us, nx, left), Ma.Pc(), nx), {Bs.Mask(Mt.Changed(), Mt.Ended(us, nx, left)) == Bs.Mask(Mt.Changed(), vs) : Tv.Vs()}))) -> Nexts(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k):
  (+does, h1) = h
  (+vp, +mask) = h1
  +ws = {Mt.Ended(us, nx, left) : Tv.Vs()}
  (ws, (m2, (s2, (k2, ((does, (mask, (Mt.ended.left(U32.is_ne(left, 0), us, nx, left, Mt.fixed([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), us, Ma.Left(), left, {==}, same, Mt.before.fixed(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1, Ma.Left(), left, {==}, hl))), (Mt.ended.run(U32.is_ne(left, 0), us, nx, left, run, Mt.fixed([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), us, Ma.Run(), run, {==}, same, Mt.before.fixed(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1, Ma.Run(), run, {==}, hn))), ar)))), (next.where(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, s2, k2, ws, m2, nx, vp, mask, Mt.ended.left(U32.is_ne(left, 0), us, nx, left, Mt.fixed([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), us, Ma.Left(), left, {==}, same, Mt.before.fixed(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1, Ma.Left(), left, {==}, hl))), Mt.ended.run(U32.is_ne(left, 0), us, nx, left, run, Mt.fixed([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), us, Ma.Run(), run, {==}, same, Mt.before.fixed(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1, Ma.Run(), run, {==}, hn))), good, ctl, rst, inv, en, st, wh), els))))))

def next.goes(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +vs: Tv.Vs(), +m: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +ord: Li.Le(lo, hi), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +differ: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +apart: Apart(fp, rel), +hp: B.V(vs, Ma.Pc(), pc), +hf: B.V(vs, Ma.Fp(), fp), +hl: B.V(vs, Ma.Left(), left), +ho: B.V(vs, Gr.On(), 1), +hg: Mt.Quiet(vs), +hr: B.V(vs, Gr.Rel(), rel), +hn: B.V(vs, Ma.Run(), run), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool}, +code: Mt.Marked(m, pc, 2), +reads: Reads(m, fp), +ends: Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e), +x0: U32, +x1: U32, +y1: U32, +us: Tv.Vs(), +m2: Mm.Buffers, +ar: {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}, +s2: Ts.Kept, +k2: Nat, +same: {B.Scan.rest(us) == B.Scan.rest(Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1)) : Tv.Vs()}, +good: Sp.Good(n, q, Ts.Kept.words(s2), m2), +ctl: Ts.Control(m2, fp, rel, lo, hi, s2), +rst: Ts.Rest(lo, hi, base, s2), +inv: Sp.Inv(Ts.Kept.pass(s2), base, end), +en: Rw.Ends(k2, Ts.Kept.pass(s2), lo, hi, end, e), +less: Rw.Less(us, pc, k, k2, s, s2), +st: Still(m, m2, fp, pc), els: Ts.Else(m, m2, fp, rel, lo, hi, base, end), +first: Mt.Read.two(m, fp, 2, x0, x1), +second: Mt.Read.two(m, fp, 0, Cd.Low8(Kept.x(s)), y1), +bulk: Mt.Does(Gr.Bulk(), Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, us, m2), h: Rw.Leaves(us, pc, s2, e)) -> Nexts(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k):
  match h:
    case Inl{+v}:
      next.of(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, x0, x1, y1, us, m2, ar, s2, k2, same, good, ctl, rst, inv, en, less, st, els, pc, Inl{({==}, shorter(us, pc, k, k2, s, s2, v, less))}, Mt.turn()(vs, m, pc, fp, left, 2, x0, x1, Cd.Low8(Kept.x(s)), y1, us, m2, pc, ((hp, hf), (hl, (ho, hg))), size, code, first, second, bulk, v, same))
    case Inr{(+v, +z)}:
      next.of(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, x0, x1, y1, us, m2, ar, s2, k2, same, good, ctl, rst, inv, en, less, st, els, U32.add(pc, 4), Inr{({==}, z)}, Mt.turn()(vs, m, pc, fp, left, 2, x0, x1, Cd.Low8(Kept.x(s)), y1, us, m2, U32.add(pc, 4), ((hp, hf), (hl, (ho, hg))), size, code, first, second, bulk, v, same))

def local.of(s: Ts.Kept, +m: Mm.Buffers, +fp: U32, +rel: U32, +lo: Nat, +hi: Nat, h: Ts.Control(m, fp, rel, lo, hi, s)) -> Ts.Holds(m, B.Local(fp, 0), Cd.Low8(Kept.x(s))):
  match s h:
    case Ts.Kept{_, _, _, _, _, _, _} Tuple{_, Tuple{Tuple{_, +g}, _}}:
      g

def row.is(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +vs: Tv.Vs(), +m: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +ord: Li.Le(lo, hi), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +differ: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +apart: Apart(fp, rel), +hp: B.V(vs, Ma.Pc(), pc), +hf: B.V(vs, Ma.Fp(), fp), +hl: B.V(vs, Ma.Left(), left), +ho: B.V(vs, Gr.On(), 1), +hg: Mt.Quiet(vs), +hr: B.V(vs, Gr.Rel(), rel), +hn: B.V(vs, Ma.Run(), run), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool}, +code: Mt.Marked(m, pc, 2), +reads: Reads(m, fp), +ends: Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e), +good0: Sp.Good(n, q, Ts.Kept.words(s), m), +ctl0: Ts.Control(m, fp, rel, lo, hi, s), +rst0: Ts.Rest(lo, hi, base, s), +inv0: Sp.Inv(Ts.Kept.pass(s), base, end), +x0: U32, +x1: U32, +y1: U32) -> Sigma<&1, &1, Tv.Vs(), +us => Sigma<&1, &1, Mm.Buffers, +m2 => Sigma<&1, &1, Nat, +k2 => Sigma<&1, &1, Ts.Kept, +s2 => Rw.Rowed(n, q, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, k2, s2)>>>>:
  Rw.row()(n, q, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, fp, rel, pc, lo, hi, base, end, s, k, e, (Mt.before.fixed(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1, Ma.Fp(), fp, {==}, hf), (Mt.before.fixed(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1, Gr.Rel(), rel, {==}, hr), Mt.before.fixed(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1, Ma.Pc(), pc, {==}, hp))), Mt.same.size([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), Mt.before.mask(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), size), differ, good0, fq, room, ord, hb, be, ctl0, rst0, inv0, ends)

def Buf(o: R.End()) -> Mm.Buffers:
  match o:
    case Some{Me.St{_, m}}:
      m
    case None{}:
      Mm.Buffers{Tree.Tree.none{}}

# each word that the turn does not write
def word.of(+n: Re.Nums, +q: Nat, +v0: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +k: Nat, +e: S.Pass, +us: Tv.Vs(), +m2: Mm.Buffers, +does: Tv.Does(Gr.Scan.bulk(), v0, m, us, m2), +b: U32, +i: U32, +ne: {U32.is_eq(b, 1) == False{} : Bool}, +a: {Bool.and(U32.is_eq(b, 0), Ts.Among(Ts.Writes(fp, rel), i)) == False{} : Bool},
  h: Sigma<&1, &1, Tv.Vs(), +us => Sigma<&1, &1, Mm.Buffers, +m2 => Sigma<&1, &1, Nat, +k2 => Sigma<&1, &1, Ts.Kept, +s2 => Rw.Rowed(n, q, v0, m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, k2, s2)>>>>) -> {Me.Read(m2, b, i) == Me.Read(m, b, i) : Maybe<&2, U32>}:
  (+u3, h1) = h
  (+m3, h2) = h1
  (+k3, h3) = h2
  (+s3, h4) = h3
  (+d3, h5) = h4
  (_, els) = h5
  +eq = Equal.cong(R.End(), Mm.Buffers, z => Buf(z), Some{Me.St{u3, m3}}, Some{Me.St{us, m2}}, Equal.trans(R.End(), Some{Me.St{u3, m3}}, R.Run(Gr.Scan.bulk(), 0, 0, v0, m), Some{Me.St{us, m2}}, Equal.sym(R.End(), R.Run(Gr.Scan.bulk(), 0, 0, v0, m), Some{Me.St{u3, m3}}, d3), does))
  %eq : {Me.Read(_, b, i) == Me.Read(m, b, i) : Maybe<&2, U32>}
  els(b, i, Inl{ne}, a)

def still(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +vs: Tv.Vs(), +m: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +ord: Li.Le(lo, hi), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +differ: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +apart: Apart(fp, rel), +hp: B.V(vs, Ma.Pc(), pc), +hf: B.V(vs, Ma.Fp(), fp), +hl: B.V(vs, Ma.Left(), left), +ho: B.V(vs, Gr.On(), 1), +hg: Mt.Quiet(vs), +hr: B.V(vs, Gr.Rel(), rel), +hn: B.V(vs, Ma.Run(), run), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool}, +code: Mt.Marked(m, pc, 2), +reads: Reads(m, fp), +ends: Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e), +good0: Sp.Good(n, q, Ts.Kept.words(s), m), +ctl0: Ts.Control(m, fp, rel, lo, hi, s), +rst0: Ts.Rest(lo, hi, base, s), +inv0: Sp.Inv(Ts.Kept.pass(s), base, end), +x0: U32, +x1: U32, +y1: U32, +us: Tv.Vs(), +m2: Mm.Buffers, +does: Tv.Does(Gr.Scan.bulk(), Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, us, m2), +a2: {Ts.Among(Ts.Writes(fp, rel), B.Local(fp, 2)) == False{} : Bool}, +a3: {Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 2), 1)) == False{} : Bool}, +a4: {Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 0), 1)) == False{} : Bool}) -> Still(m, m2, fp, pc):
  (((word.of(n, q, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, does, 3, pc, {==}, {==}, row.is(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, good0, ctl0, rst0, inv0, x0, x1, y1)), word.of(n, q, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, does, 3, U32.add(pc, 1), {==}, {==}, row.is(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, good0, ctl0, rst0, inv0, x0, x1, y1))), (word.of(n, q, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, does, 3, U32.add(pc, 2), {==}, {==}, row.is(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, good0, ctl0, rst0, inv0, x0, x1, y1)), word.of(n, q, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, does, 3, U32.add(pc, 3), {==}, {==}, row.is(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, good0, ctl0, rst0, inv0, x0, x1, y1)))),
    (word.of(n, q, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, does, 0, B.Local(fp, 2), {==}, a2, row.is(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, good0, ctl0, rst0, inv0, x0, x1, y1)), (word.of(n, q, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, does, 0, U32.add(B.Local(fp, 2), 1), {==}, a3, row.is(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, good0, ctl0, rst0, inv0, x0, x1, y1)), word.of(n, q, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, does, 0, U32.add(B.Local(fp, 0), 1), {==}, a4, row.is(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, good0, ctl0, rst0, inv0, x0, x1, y1)))))

def next.row(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +vs: Tv.Vs(), +m: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +ord: Li.Le(lo, hi), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +differ: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +apart: Apart(fp, rel), +hp: B.V(vs, Ma.Pc(), pc), +hf: B.V(vs, Ma.Fp(), fp), +hl: B.V(vs, Ma.Left(), left), +ho: B.V(vs, Gr.On(), 1), +hg: Mt.Quiet(vs), +hr: B.V(vs, Gr.Rel(), rel), +hn: B.V(vs, Ma.Run(), run), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool}, +code: Mt.Marked(m, pc, 2), +reads: Reads(m, fp), +ends: Rw.Ends(k, Ts.Kept.pass(s), lo, hi, end, e), +good0: Sp.Good(n, q, Ts.Kept.words(s), m), +ctl0: Ts.Control(m, fp, rel, lo, hi, s), +rst0: Ts.Rest(lo, hi, base, s), +inv0: Sp.Inv(Ts.Kept.pass(s), base, end), +x0: U32, +x1: U32, +y1: U32, +r0: {Me.Read(m, 0, B.Local(fp, 2)) == Some{x0} : Maybe<&2, U32>}, +r1: {Me.Read(m, 0, U32.add(B.Local(fp, 2), 1)) == Some{x1} : Maybe<&2, U32>}, +r2: {Me.Read(m, 0, U32.add(B.Local(fp, 0), 1)) == Some{y1} : Maybe<&2, U32>}, h: Sigma<&1, &1, Tv.Vs(), +us => Sigma<&1, &1, Mm.Buffers, +m2 => Sigma<&1, &1, Nat, +k2 => Sigma<&1, &1, Ts.Kept, +s2 => Rw.Rowed(n, q, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, k2, s2)>>>>) -> Nexts(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k):
  (+us, h1) = h
  (+m2, h2) = h1
  (+k2, h3) = h2
  (+s2, h4) = h3
  (+does, h5) = h4
  (h6, els) = h5
  (h7, h8) = h6
  (+good, +ctl) = h7
  (h9, h10) = h8
  (+rst, +inv) = h9
  (+en, h11) = h10
  (+goes, h12) = h11
  (+less, +same) = h12
  +pa = Mt.before.pa(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1, Bs.var.at(U32.to_nat(Ma.PA()), vs, Ma.PA(), {==}, {==}, size))
  +scans = {Mt.yes(Ma.Eq(Ma.V(Ma.PA()), Ma.K(2)), Gr.Scan.bulk(), Gr.Go.early(), Ma.End(), Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, 1, us, m2, us, m2, R.bin(Sh.Bin.eq{}, Ma.V(Ma.PA()), Ma.K(2), Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, 2, 2, 1, pa, {==}, {==}), {==}, does, {==}) : Mt.Does(Sh.Code.if{Ma.Eq(Ma.V(Ma.PA()), Ma.K(2)), Gr.Scan.bulk(), Gr.Go.early(), Ma.End()}, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, us, m2)}
  +bulk = {Mt.no(Ma.Eq(Ma.V(Ma.PA()), Ma.K(1)), Gr.Slide.bulk(), Sh.Code.if{Ma.Eq(Ma.V(Ma.PA()), Ma.K(2)), Gr.Scan.bulk(), Gr.Go.early(), Ma.End()}, Ma.End(), Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, 0, us, m2, us, m2, R.bin(Sh.Bin.eq{}, Ma.V(Ma.PA()), Ma.K(1), Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, 2, 1, 0, pa, {==}, {==}), {==}, scans, {==}) : Mt.Does(Gr.Bulk(), Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, us, m2)}
  next.goes(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, x0, x1, y1, us, m2, Pu.keeps(Gr.Scan.bulk(), 2, 0, 0, Mt.Before(vs, pc, fp, 2, x0, x1, Cd.Low8(Kept.x(s)), y1), m, us, m2, {==}, does), s2, k2, same, good, ctl, rst, inv, en, less,
    still(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, good0, ctl0, rst0, inv0, x0, x1, y1, us, m2, does, K.p2.fst({Ts.Among(Ts.Writes(fp, rel), B.Local(fp, 2)) == False{} : Bool}, K.P2({Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 2), 1)) == False{} : Bool}, {Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 0), 1)) == False{} : Bool}), apart), K.p2.fst({Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 2), 1)) == False{} : Bool}, {Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 0), 1)) == False{} : Bool}, K.p2.snd({Ts.Among(Ts.Writes(fp, rel), B.Local(fp, 2)) == False{} : Bool}, K.P2({Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 2), 1)) == False{} : Bool}, {Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 0), 1)) == False{} : Bool}), apart)), K.p2.snd({Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 2), 1)) == False{} : Bool}, {Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 0), 1)) == False{} : Bool}, K.p2.snd({Ts.Among(Ts.Writes(fp, rel), B.Local(fp, 2)) == False{} : Bool}, K.P2({Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 2), 1)) == False{} : Bool}, {Ts.Among(Ts.Writes(fp, rel), U32.add(B.Local(fp, 0), 1)) == False{} : Bool}), apart))),
    els, (r0, r1), (local.of(s, m, fp, rel, lo, hi, ctl0), r2), bulk, goes)

def next.here(+n: Re.Nums, +q: Nat, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +e: S.Pass, +vs: Tv.Vs(), +m: Mm.Buffers, +left: U32, +run: U32, +s: Ts.Kept, +k: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), +ord: Li.Le(lo, hi), +hb: Li.Le(hi, base), +be: Li.Le(base, end), +differ: {Ts.Differ(Tc.Places(fp, rel)) == True{} : Bool}, +apart: Apart(fp, rel), h: Here(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k)) -> Nexts(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k):
  match h:
    case Tuple{Tuple{Tuple{Tuple{Tuple{+hp, +hf}, Tuple{+hl, Tuple{+ho, +hg}}}, Tuple{Tuple{+hr, +hn}, +size}}, Tuple{+code, Tuple{Tuple{+x0, +r0}, Tuple{Tuple{+x1, +r1}, Tuple{+y1, +r2}}}}}, Tuple{Tuple{+good0, +ctl0}, Tuple{Tuple{+rst0, +inv0}, +ends}}}:
      +reads = {((x0, r0), ((x1, r1), (y1, r2))) : Reads(m, fp)}
      next.row(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, good0, ctl0, rst0, inv0, x0, x1, y1, r0, r1, r2, row.is(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, hp, hf, hl, ho, hg, hr, hn, size, code, reads, ends, good0, ctl0, rst0, inv0, x0, x1, y1))

def next() -> Scan.next():
  +n => +q => +fp => +rel => +pc => +lo => +hi => +base => +end => +e => +vs => +m => +left => +run => +s => +k => +fq => +room => +ord => +hb => +be => +differ => +apart => here =>
    next.here(n, q, fp, rel, pc, lo, hi, base, end, e, vs, m, left, run, s, k, fq, room, ord, hb, be, differ, apart, here)
