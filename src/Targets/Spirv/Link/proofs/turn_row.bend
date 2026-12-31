# The turns of a scan, up to its end
# ==================================
#
# A turn (./turn_spec.bend) starts where the one before ended. So the premise of its steps is said for all steps that are left, and the end of the
# scan is the same one for each turn.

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

# after at most k steps the scan from s is over, at e, and no word on the way stops it
def Ends(+k: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +e: S.Pass) -> Data:
  K.P2({S.Pass.steps(k, s, lo, hi) == e : S.Pass}, K.P2({S.Pass.more(e) == False{} : Bool}, S.Fine(k, s, lo, hi, end)))

# the turns that are left are bounded: each one takes from k, or k stays and it takes from the words that are still to copy, or the scan is over
def Less(+ws: Tv.Vs(), +pc: U32, +k: Nat, +k2: Nat, +s: Ts.Kept, +s2: Ts.Kept) -> Data:
  Either<&2, &2, Li.Le(1n+k2, k), K.P2(Li.Le(k2, k), Either<&2, &2, Li.Le(1n+Ts.Kept.left(s2), Ts.Kept.left(s)), B.V(ws, Ma.Next(), U32.add(pc, 4))>)>

# the turn stays at its instruction, or goes on when nothing is left to copy and the words are those of the end
def Leaves(+ws: Tv.Vs(), +pc: U32, +s2: Ts.Kept, +e: S.Pass) -> Data:
  Either<&2, &2, B.V(ws, Ma.Next(), pc), K.P2(B.V(ws, Ma.Next(), U32.add(pc, 4)), K.P2({Ts.Kept.left(s2) == 0n : Nat}, {Ts.Kept.pass(s2) == e : S.Pass}))>

def Rowed(+n: Re.Nums, +q: Nat, +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +k: Nat, +e: S.Pass, +us: Tv.Vs(), +m2: Mm.Buffers, +k2: Nat, +s2: Ts.Kept) -> Type:
  B.Both(Tv.Does(Gr.Scan.bulk(), vs, m, us, m2),
    B.Both(K.P2(K.P2(Sp.Good(n, q, Ts.Kept.words(s2), m2), Ts.Control(m2, fp, rel, lo, hi, s2)), K.P2(K.P2(Ts.Rest(lo, hi, base, s2), Sp.Inv(Ts.Kept.pass(s2), base, end)),
      K.P2(Ends(k2, Ts.Kept.pass(s2), lo, hi, end, e), K.P2(Leaves(us, pc, s2, e), K.P2(Less(us, pc, k, k2, s, s2), {B.Scan.rest(us) == B.Scan.rest(vs) : Tv.Vs()}))))), Ts.Else(m, m2, fp, rel, lo, hi, base, end)))

# LAW: a turn, with all steps that are left. e: the end of the scan
def Row() -> Type:
  @+n: Re.Nums -> @+q: Nat -> @+vs: Tv.Vs() -> @+m: Mm.Buffers -> @+fp: U32 -> @+rel: U32 -> @+pc: U32 -> @+lo: Nat -> @+hi: Nat -> @+base: Nat -> @+end: Nat -> @+s: Ts.Kept -> @+k: Nat -> @+e: S.Pass ->
  @vars: K.P2(B.V(vs, Ma.Fp(), fp), K.P2(B.V(vs, Gr.Rel(), rel), B.V(vs, Ma.Pc(), pc))) -> @size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool} -> @differ: {Ts.Differ(Con{20, Con{22, Ts.Writes(fp, rel)}}) == True{} : Bool} ->
  @good: Sp.Good(n, q, Ts.Kept.words(s), m) -> @fq: {N.fits(Nms.n16(), q) == True{} : Bool} -> @room: Li.Le(end, Q.times2(13n, q)) -> @ord: Li.Le(lo, hi) -> @high: Li.Le(hi, base) -> @low: Li.Le(base, end) ->
  @control: Ts.Control(m, fp, rel, lo, hi, s) -> @rest: Ts.Rest(lo, hi, base, s) -> @inv: Sp.Inv(Ts.Kept.pass(s), base, end) -> @ends: Ends(k, Ts.Kept.pass(s), lo, hi, end, e) ->
    Sigma<&1, &1, Tv.Vs(), +us => Sigma<&1, &1, Mm.Buffers, +m2 => Sigma<&1, &1, Nat, +k2 => Sigma<&1, &1, Ts.Kept, +s2 => Rowed(n, q, vs, m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, k2, s2)>>>>

# Steps that are left
# -------------------

def ft(-P: Type, +b: Bool, +h: {b == True{} : Bool}, +g: {b == False{} : Bool}) -> P:
  K.ff(P, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, g), h))

# more steps than are left
def fine.if(b: Bool, +s: S.Pass, +k: Nat, +lo: Nat, +hi: Nat, +end: Nat, +e: {S.Pass.more(s) == b : Bool}, go: @+h: {S.Pass.more(s) == True{} : Bool} -> K.P2(S.Pass.fine(s, lo, hi, end), S.Fine(k, S.Pass.step(s, lo, hi), lo, hi, end))) -> S.If(b, K.P2(S.Pass.fine(s, lo, hi, end), S.Fine(k, S.Pass.step(s, lo, hi), lo, hi, end))):
  match b:
    case True{}:
      go(e)
    case False{}:
      Unit{}

def ends.none(+s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +e: S.Pass, +w: {S.Pass.more(s) == True{} : Bool}, h: Ends(0n, s, lo, hi, end, e)) -> Empty:
  (+a, h1) = h
  (+b, _) = h1
  ft(Empty, S.Pass.more(s), w, (%Equal.sym(S.Pass, s, e, a) : {S.Pass.more(_) == False{} : Bool}; b))

# one step takes one from k
def ends.one(+p: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +e: S.Pass, +w: {S.Pass.more(s) == True{} : Bool}, h: Ends(1n+p, s, lo, hi, end, e)) -> K.P2(S.Pass.fine(s, lo, hi, end), Ends(p, S.Pass.step(s, lo, hi), lo, hi, end, e)):
  (+a, h1) = h
  (+b, +f) = h1
  +g = {(%w : S.If(_, K.P2(S.Pass.fine(s, lo, hi, end), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end))); f) : K.P2(S.Pass.fine(s, lo, hi, end), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end))}
  (K.p2.fst(S.Pass.fine(s, lo, hi, end), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end), g),
    ((%w : {Bool.pick(S.Pass, _, S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi), s) == e : S.Pass}; a), (b, K.p2.snd(S.Pass.fine(s, lo, hi, end), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end), g))))

def fine.any(k: Nat, j: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +e: S.Pass, +h: Ends(k, s, lo, hi, end, e)) -> S.Fine(j, s, lo, hi, end):
  match k j:
    case _ 0n:
      Unit{}
    case 0n 1n+(+i):
      fine.if(S.Pass.more(s), s, i, lo, hi, end, {==}, +w => Empty.absurd(K.P2(S.Pass.fine(s, lo, hi, end), S.Fine(i, S.Pass.step(s, lo, hi), lo, hi, end)), ends.none(s, lo, hi, end, e, w, h)))
    case 1n+(+p) 1n+(+i):
      fine.if(S.Pass.more(s), s, i, lo, hi, end, {==}, +w => (K.p2.fst(S.Pass.fine(s, lo, hi, end), Ends(p, S.Pass.step(s, lo, hi), lo, hi, end, e), ends.one(p, s, lo, hi, end, e, w, h)),
        fine.any(p, i, S.Pass.step(s, lo, hi), lo, hi, end, e, K.p2.snd(S.Pass.fine(s, lo, hi, end), Ends(p, S.Pass.step(s, lo, hi), lo, hi, end, e), ends.one(p, s, lo, hi, end, e, w, h)))))

# d steps on, some steps are left; fewer, when one was done
def After(+k: Nat, +d: Nat, +s: S.Pass, +t: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +e: S.Pass) -> Data:
  Sigma<&2, &2, Nat, +k2 => K.P2(Ends(k2, t, lo, hi, end, e), K.P2(Li.Le(k2, k), Either<&2, &2, Li.Le(1n+k2, k), Either<&2, &2, {d == 0n : Nat}, {S.Pass.more(s) == False{} : Bool}>>))>

def after.next(+p: Nat, +d: Nat, +s: S.Pass, +s1: S.Pass, +t: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +e: S.Pass, h: After(p, d, s1, t, lo, hi, end, e)) -> After(1n+p, 1n+d, s, t, lo, hi, end, e):
  (+k2, h1) = h
  (+a, h2) = h1
  (+b, _) = h2
  (k2, (a, (K.le.trans(k2, p, 1n+p, b, L.le.up(1n, p)), Inl{b})))

def after.if(b: Bool, +k: Nat, +d: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +e: S.Pass, +w: {S.Pass.more(s) == b : Bool}, +h: Ends(k, s, lo, hi, end, e), go: @+w: {S.Pass.more(s) == True{} : Bool} -> After(k, 1n+d, s, S.Pass.steps(d, S.Pass.step(s, lo, hi), lo, hi), lo, hi, end, e)) ->
  After(k, 1n+d, s, Bool.pick(S.Pass, b, S.Pass.steps(d, S.Pass.step(s, lo, hi), lo, hi), s), lo, hi, end, e):
  match b:
    case True{}:
      go(w)
    case False{}:
      (k, (h, (K.le.refl(k), Inr{Inr{w}})))

def after(k: Nat, d: Nat, +s: S.Pass, +lo: Nat, +hi: Nat, +end: Nat, +e: S.Pass, +h: Ends(k, s, lo, hi, end, e)) -> After(k, d, s, S.Pass.steps(d, s, lo, hi), lo, hi, end, e):
  match k d:
    case +j 0n:
      (j, (h, (K.le.refl(j), Inr{Inl{{==}}})))
    case 0n 1n+(+c):
      after.if(S.Pass.more(s), 0n, c, s, lo, hi, end, e, {==}, h, +w => Empty.absurd(After(0n, 1n+c, s, S.Pass.steps(c, S.Pass.step(s, lo, hi), lo, hi), lo, hi, end, e), ends.none(s, lo, hi, end, e, w, h)))
    case 1n+(+p) 1n+(+c):
      after.if(S.Pass.more(s), 1n+p, c, s, lo, hi, end, e, {==}, h, +w => after.next(p, c, s, S.Pass.step(s, lo, hi), S.Pass.steps(c, S.Pass.step(s, lo, hi), lo, hi), lo, hi, end, e,
        after(p, c, S.Pass.step(s, lo, hi), lo, hi, end, e, K.p2.snd(S.Pass.fine(s, lo, hi, end), Ends(p, S.Pass.step(s, lo, hi), lo, hi, end, e), ends.one(p, s, lo, hi, end, e, w, h)))))

# A turn
# ------

def less(+us: Tv.Vs(), +pc: U32, +k: Nat, +k2: Nat, d: Nat, +s: Ts.Kept, +s2: Ts.Kept, +le: Li.Le(k2, k), h: Either<&2, &2, Li.Le(1n+k2, k), Either<&2, &2, {d == 0n : Nat}, {S.Pass.more(Ts.Kept.pass(s)) == False{} : Bool}>>, w: Ts.Works(us, pc, d, s, s2)) -> Less(us, pc, k, k2, s, s2):
  match h w:
    case Inl{+a} _:
      Inl{a}
    case Inr{Inl{+z}} Inl{(+o, _)}:
      K.ff(Less(us, pc, k, k2, s, s2), (%z : Li.Le(1n, _); o))
    case Inr{Inr{+z}} Inl{(_, +o)}:
      ft(Less(us, pc, k, k2, s, s2), S.Pass.more(Ts.Kept.pass(s)), o, z)
    case Inr{_} Inr{Inl{+a}}:
      Inr{(le, Inl{a})}
    case Inr{_} Inr{Inr{(_, +v)}}:
      Inr{(le, Inr{v})}

def leaves(+us: Tv.Vs(), +pc: U32, +s2: Ts.Kept, +k2: Nat, +lo: Nat, +hi: Nat, +end: Nat, +e: S.Pass, h: Ends(k2, Ts.Kept.pass(s2), lo, hi, end, e), g: Ts.Goes(us, pc, s2)) -> Leaves(us, pc, s2, e):
  match h g:
    case _ Inl{+v}:
      Inl{v}
    case Tuple{+st, _} Inr{(+v, (+l, +o))}:
      Inr{(v, (l, Equal.trans(S.Pass, Ts.Kept.pass(s2), S.Pass.steps(k2, Ts.Kept.pass(s2), lo, hi), e, Equal.sym(S.Pass, S.Pass.steps(k2, Ts.Kept.pass(s2), lo, hi), Ts.Kept.pass(s2), Tb.steps.over(k2, Ts.Kept.pass(s2), lo, hi, o)), st)))}

def row.of(+n: Re.Nums, +q: Nat, +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +k: Nat, +e: S.Pass, +ends: Ends(k, Ts.Kept.pass(s), lo, hi, end, e), +us: Tv.Vs(), +m2: Mm.Buffers, +d: Nat, +s2: Ts.Kept, +does: Tv.Does(Gr.Scan.bulk(), vs, m, us, m2),
  +a: K.P2(Sp.Good(n, q, Ts.Kept.words(s2), m2), Ts.Control(m2, fp, rel, lo, hi, s2)), +b: K.P2(Ts.Rest(lo, hi, base, s2), Sp.Inv(Ts.Kept.pass(s2), base, end)), +goes: Ts.Goes(us, pc, s2), +works: Ts.Works(us, pc, d, s, s2), +rest: {B.Scan.rest(us) == B.Scan.rest(vs) : Tv.Vs()},
  els: Ts.Else(m, m2, fp, rel, lo, hi, base, end), h: After(k, d, Ts.Kept.pass(s), Ts.Kept.pass(s2), lo, hi, end, e)) -> Sigma<&1, &1, Tv.Vs(), +us => Sigma<&1, &1, Mm.Buffers, +m2 => Sigma<&1, &1, Nat, +k2 => Sigma<&1, &1, Ts.Kept, +s2 => Rowed(n, q, vs, m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, k2, s2)>>>>:
  (+k2, h1) = h
  (+en, h2) = h1
  (+le, +o) = h2
  (us, (m2, (k2, (s2, (does, ((a, (b, (en, (leaves(us, pc, s2, k2, lo, hi, end, e, en, goes), (less(us, pc, k, k2, d, s, s2, le, o, works), rest))))), els))))))

def row.end(+n: Re.Nums, +q: Nat, +vs: Tv.Vs(), +m: Mm.Buffers, +fp: U32, +rel: U32, +pc: U32, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +s: Ts.Kept, +k: Nat, +e: S.Pass, +ends: Ends(k, Ts.Kept.pass(s), lo, hi, end, e), h: Tb.Out(n, q, vs, fp, rel, pc, lo, hi, base, end, s, Gr.Scan.bulk(), vs, m)) -> Sigma<&1, &1, Tv.Vs(), +us => Sigma<&1, &1, Mm.Buffers, +m2 => Sigma<&1, &1, Nat, +k2 => Sigma<&1, &1, Ts.Kept, +s2 => Rowed(n, q, vs, m, fp, rel, pc, lo, hi, base, end, s, k, e, us, m2, k2, s2)>>>>:
  (+us, h1) = h
  (+m2, h2) = h1
  (+d, h3) = h2
  (+s2, h4) = h3
  (+does, h5) = h4
  (+st, h6) = h5
  (h7, els) = h6
  (+a, h8) = h7
  (+b, h9) = h8
  (+goes, h10) = h9
  (+works, +rest) = h10
  row.of(n, q, vs, m, fp, rel, pc, lo, hi, base, end, s, k, e, ends, us, m2, d, s2, does, a, b, goes, works, rest, els, (%st : After(k, d, Ts.Kept.pass(s), _, lo, hi, end, e); after(k, d, Ts.Kept.pass(s), lo, hi, end, e, ends)))

def row() -> Row():
  +n => +q => +vs => +m => +fp => +rel => +pc => +lo => +hi => +base => +end => +s => +k => +e => +vars => +size => +differ => +good => +fq => +room => +ord => +high => +low => +control => +rest => +inv => +ends =>
    row.end(n, q, vs, m, fp, rel, pc, lo, hi, base, end, s, k, e, ends, Tb.turn()(n, q, vs, m, fp, rel, pc, lo, hi, base, end, s, vars, size, differ, good, fq, room, ord, high, low, control, rest, inv, fine.any(k, 4n, Ts.Kept.pass(s), lo, hi, end, e, ends)))
