# The steps of Machine/proofs/bulk_spec.bend are Rt.scan: many steps
# ==================================================================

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

import ./scan_look.bend as Lo

import ./scan_cases.bend as Ca

# Where a look leaves the old space
# ---------------------------------

def inv.at(+ws: S.Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +bx: Li.Le(base, x), +xt: Li.Le(x, top), fine: S.Word.fine(Nt.Mem.get(ws, a), ws, top, lo, hi, end)) ->
  Sp.Inv(S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), base, end):
  match fine:
    case Inl{+no}:
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), S.Pass{ws, top, x, False{}}, Co.at.plain(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi, no)) : Sp.Inv(_, base, end)
      ((bx, xt), (te, Unit{}))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inl{(_, +out)})))))}:
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), S.Pass{ws, top, x, False{}}, (%Equal.sym(Nt.Wd, Nt.Mem.get(ws, a), Nt.Wd.ptr{t, d, b, o}, ew) : {S.Pass.at(_, ws, a, top, x, lo, hi) == S.Pass{ws, top, x, False{}} : S.Pass}; Co.at.past(t, d, b, o, ws, a, top, x, lo, hi, out))) : Sp.Inv(_, base, end)
      ((bx, xt), (te, Unit{}))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+lb, +hb), Inl{(+c, (+ef, _))})})))))}:
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), S.Pass{Nt.Wds.set(ws, a, Nt.Wd.ptr{t, d, c, o}), top, x, False{}}, Co.at.old(Nt.Mem.get(ws, a), t, d, b, o, c, ws, a, top, x, lo, hi, ew, lb, hb, ef)) : Sp.Inv(_, base, end)
      ((bx, xt), (te, Unit{}))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+lb, +hb), Inr{(+k, ((+ef, +ez), (_, (_, (_, +le)))))})})))))}:
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}), Nat.add(k, top), x, True{}}, Co.at.new(Nt.Mem.get(ws, a), t, d, b, o, k, ws, a, top, x, lo, hi, ew, lb, hb, ef, ez)) : Sp.Inv(_, base, end)
      ((bx, K.le.trans(x, top, Nat.add(k, top), xt, K.le.right(k, top))), (le, K.le.trans(1n+base, 1n+a, Nat.add(k, top), la, K.le.trans(1n+a, top, Nat.add(k, top), lt, K.le.right(k, top)))))

# One step
# --------

# r: what the shader does; t: where Rt.scan is then
def Gone(+n: Re.Nums, +q: Nat, +m: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +r: Maybe<&2, B.Scan>, +t: S.Pass) -> Type:
  Sigma<&1, &1, Mm.Buffers, +m2 => B.Both({r == Some{Sp.Half(t, m2)} : Maybe<&2, B.Scan>}, B.Both(K.P2(Sp.Good(n, q, S.Pass.words(t), m2), Sp.Inv(t, base, end)), Sp.Else(m, m2, lo, hi, base, end)))>

def gone(+n: Re.Nums, +q: Nat, +m: Mm.Buffers, +a: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +top: Nat, +x: Nat, +t: S.Pass, +r: Maybe<&2, B.Scan>, +inv: Sp.Inv(t, base, end), +e: {r == B.Scan.see(m, Cd.Low8(a), Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(top), Cd.Low8(x)) : Maybe<&2, B.Scan>}, h: Ca.Seen(n, q, m, a, lo, hi, base, end, top, x, t)) -> Gone(n, q, m, lo, hi, base, end, r, t):
  (+m2, h1) = h
  (+g, h2) = h1
  (good, els) = h2
  (m2, (Equal.trans(Maybe<&2, B.Scan>, r, B.Scan.see(m, Cd.Low8(a), Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(top), Cd.Low8(x)), Some{Sp.Half(t, m2)}, e, g), ((good, inv), els)))

def back(+y: Nat) -> {U32.sub(Cd.Low8(1n+y), 8) == Cd.Low8(y) : U32}:
  Equal.trans(U32, U32.sub(Cd.Low8(1n+y), 8), Cd.Low8(Nat.sub(1n+y, 1n)), Cd.Low8(y), Sw.low8.sub(1n+y, 1n, K.le.of_zero(y)), Equal.cong(Nat, U32, z => Cd.Low8(z), Nat.sub(y, 0n), y, K.sub.zero(y)))

def step.last(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), top: Nat, +x: Nat, +m: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +ord: Li.Le(lo, hi), +good: Sp.Good(n, q, ws, m), +bx: Li.Le(base, x), +xt: Li.Le(x, top), +te: Li.Le(top, end), +bt: Li.Le(1n+base, top), +fine: S.Word.fine(Nt.Mem.get(ws, S.Before(top)), ws, top, lo, hi, end)) ->
  Gone(n, q, m, lo, hi, base, end, B.Scan.step(B.Scan{m, Cd.Low8(top), Cd.Low8(x), True{}}, Cd.Low8(lo), Cd.Low8(hi)), S.Pass.step(S.Pass{ws, top, x, True{}}, lo, hi)):
  match top:
    case 0n:
      K.ff(Gone(n, q, m, lo, hi, base, end, B.Scan.step(B.Scan{m, Cd.Low8(0n), Cd.Low8(x), True{}}, Cd.Low8(lo), Cd.Low8(hi)), S.Pass.step(S.Pass{ws, 0n, x, True{}}, lo, hi)), bt)
    case 1n+(+y):
      gone(n, q, m, y, lo, hi, base, end, 1n+y, x, S.Pass.step(S.Pass{ws, 1n+y, x, True{}}, lo, hi), B.Scan.step(B.Scan{m, Cd.Low8(1n+y), Cd.Low8(x), True{}}, Cd.Low8(lo), Cd.Low8(hi)),
        inv.at(ws, y, 1n+y, x, lo, hi, base, end, bt, K.le.refl(1n+y), te, bx, xt, fine),
        (%back(y) : {B.Scan.step(B.Scan{m, Cd.Low8(1n+y), Cd.Low8(x), True{}}, Cd.Low8(lo), Cd.Low8(hi)) == B.Scan.see(m, _, Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(1n+y), Cd.Low8(x)) : Maybe<&2, B.Scan>}; {==}),
        Ca.look(n, q, fq, ws, m, y, 1n+y, x, lo, hi, base, end, good, room, high, bt, K.le.refl(1n+y), te, ord, fine))

def step.next(+n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +ws: S.Ws(), +top: Nat, +x: Nat, +m: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +ord: Li.Le(lo, hi), +good: Sp.Good(n, q, ws, m), +bx: Li.Le(base, x), +lt: Li.Le(1n+x, top), +te: Li.Le(top, end), +fine: S.Word.fine(Nt.Mem.get(ws, x), ws, top, lo, hi, end)) ->
  Gone(n, q, m, lo, hi, base, end, B.Scan.step(B.Scan{m, Cd.Low8(top), Cd.Low8(x), False{}}, Cd.Low8(lo), Cd.Low8(hi)), S.Pass.step(S.Pass{ws, top, x, False{}}, lo, hi)):
  gone(n, q, m, x, lo, hi, base, end, top, 1n+x, S.Pass.step(S.Pass{ws, top, x, False{}}, lo, hi), B.Scan.step(B.Scan{m, Cd.Low8(top), Cd.Low8(x), False{}}, Cd.Low8(lo), Cd.Low8(hi)),
    inv.at(ws, x, top, 1n+x, lo, hi, base, end, bx, lt, te, K.le.succ(base, x, bx), lt, fine),
    (%Sm.next(x) : {B.Scan.step(B.Scan{m, Cd.Low8(top), Cd.Low8(x), False{}}, Cd.Low8(lo), Cd.Low8(hi)) == B.Scan.see(m, Cd.Low8(x), Cd.Low8(lo), Cd.Low8(hi), Cd.Low8(top), _) : Maybe<&2, B.Scan>}; {==}),
    Ca.look(n, q, fq, ws, m, x, top, 1n+x, lo, hi, base, end, good, room, high, bx, lt, te, ord, fine))

def step(s: S.Pass, +n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +m: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +ord: Li.Le(lo, hi), +good: Sp.Good(n, q, S.Pass.words(s), m), +inv: Sp.Inv(s, base, end), +more: {S.Pass.more(s) == True{} : Bool}, +fine: S.Pass.fine(s, lo, hi, end)) ->
  Gone(n, q, m, lo, hi, base, end, B.Scan.step(Sp.Half(s, m), Cd.Low8(lo), Cd.Low8(hi)), S.Pass.step(s, lo, hi)):
  match s inv:
    case S.Pass{+ws, +top, +x, True{}} Tuple{Tuple{+bx, +xt}, Tuple{+te, +bt}}:
      step.last(n, q, fq, ws, top, x, m, lo, hi, base, end, room, high, ord, good, bx, xt, te, bt, fine)
    case S.Pass{+ws, +top, +x, False{}} Tuple{Tuple{+bx, +xt}, Tuple{+te, _}}:
      step.next(n, q, fq, ws, top, x, m, lo, hi, base, end, room, high, ord, good, bx, K.lt.le(x, top, more), te, fine)

# Many steps
# ----------

def more.same(s: S.Pass, +m: Mm.Buffers, +q: Nat, +fq: Sm.Pages(q), +base: Nat, +end: Nat, +room: Li.Le(end, Q.times2(13n, q)), inv: Sp.Inv(s, base, end)) -> {B.Scan.more(Sp.Half(s, m)) == S.Pass.more(s) : Bool}:
  match s inv:
    case S.Pass{_, +top, +x, +last} Tuple{Tuple{_, +xt}, Tuple{+te, _}}:
      +tq = K.le.trans(top, end, Q.times2(13n, q), te, room)
      Equal.cong(Bool, Bool, z => Bool.or(last, z), U32.is_lt(Cd.Low8(x), Cd.Low8(top)), Nat.is_lt(x, top), Sw.low8.lt(x, top, Sm.fit.in(x, q, fq, K.le.trans(x, top, Q.times2(13n, q), xt, tq)), Sm.fit.in(top, q, fq, tq)))

def steps.eq(z: Bool, +p: Nat, +h: B.Scan, +from: U32, +to: U32, +r: Maybe<&2, B.Scan>, +e: {B.Scan.more(h) == z : Bool}, +g: {Bool.pick(Maybe<&2, B.Scan>, z, Maybe.bind(&2, B.Scan, B.Scan, B.Scan.step(h, from, to), +c => B.Scan.steps(p, c, from, to)), Some{h}) == r : Maybe<&2, B.Scan>}) ->
  {B.Scan.steps(1n+p, h, from, to) == r : Maybe<&2, B.Scan>}:
  %Equal.sym(Bool, B.Scan.more(h), z, e) : {Bool.pick(Maybe<&2, B.Scan>, _, Maybe.bind(&2, B.Scan, B.Scan, B.Scan.step(h, from, to), +c => B.Scan.steps(p, c, from, to)), Some{h}) == r : Maybe<&2, B.Scan>}
  g

def Goes(+n: Re.Nums, +q: Nat, +k: Nat, +s: S.Pass, +m: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat) -> Type:
  Gone(n, q, m, lo, hi, base, end, B.Scan.steps(k, Sp.Half(s, m), Cd.Low8(lo), Cd.Low8(hi)), S.Pass.steps(k, s, lo, hi))

def then.last(+n: Re.Nums, +q: Nat, +p: Nat, +s: S.Pass, +t: S.Pass, +e: S.Pass, +m: Mm.Buffers, +m1: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +g: {B.Scan.step(Sp.Half(s, m), Cd.Low8(lo), Cd.Low8(hi)) == Some{Sp.Half(t, m1)} : Maybe<&2, B.Scan>}, +w: {B.Scan.more(Sp.Half(s, m)) == True{} : Bool}, f: Sp.Else(m, m1, lo, hi, base, end),
  h: Gone(n, q, m1, lo, hi, base, end, B.Scan.steps(p, Sp.Half(t, m1), Cd.Low8(lo), Cd.Low8(hi)), e)) -> Gone(n, q, m, lo, hi, base, end, B.Scan.steps(1n+p, Sp.Half(s, m), Cd.Low8(lo), Cd.Low8(hi)), e):
  (+m2, h1) = h
  (+v, h2) = h1
  (both, els) = h2
  (m2, (steps.eq(True{}, p, Sp.Half(s, m), Cd.Low8(lo), Cd.Low8(hi), Some{Sp.Half(e, m2)}, w,
      (%Equal.sym(Maybe<&2, B.Scan>, B.Scan.step(Sp.Half(s, m), Cd.Low8(lo), Cd.Low8(hi)), Some{Sp.Half(t, m1)}, g) : {Maybe.bind(&2, B.Scan, B.Scan, _, +c => B.Scan.steps(p, c, Cd.Low8(lo), Cd.Low8(hi))) == Some{Sp.Half(e, m2)} : Maybe<&2, B.Scan>}; v)),
    (both, Lo.far.more(m, m1, m2, lo, hi, base, end, f, els))))

def then(+n: Re.Nums, +q: Nat, +p: Nat, +s: S.Pass, +t: S.Pass, +e: S.Pass, +m: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +w: {B.Scan.more(Sp.Half(s, m)) == True{} : Bool}, h: Gone(n, q, m, lo, hi, base, end, B.Scan.step(Sp.Half(s, m), Cd.Low8(lo), Cd.Low8(hi)), t),
  rest: @+m1: Mm.Buffers -> @+good: Sp.Good(n, q, S.Pass.words(t), m1) -> @+inv: Sp.Inv(t, base, end) -> Gone(n, q, m1, lo, hi, base, end, B.Scan.steps(p, Sp.Half(t, m1), Cd.Low8(lo), Cd.Low8(hi)), e)) -> Gone(n, q, m, lo, hi, base, end, B.Scan.steps(1n+p, Sp.Half(s, m), Cd.Low8(lo), Cd.Low8(hi)), e):
  (+m1, h1) = h
  (+g, h2) = h1
  (both, f) = h2
  (+good, +inv) = both
  then.last(n, q, p, s, t, e, m, m1, lo, hi, base, end, g, w, f, rest(m1, good, inv))

def steps.if(z: Bool, +n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +p: Nat, +s: S.Pass, +m: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +ord: Li.Le(lo, hi), +good: Sp.Good(n, q, S.Pass.words(s), m), +inv: Sp.Inv(s, base, end), +e: {S.Pass.more(s) == z : Bool}, +fine: S.If(z, K.P2(S.Pass.fine(s, lo, hi, end), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end))),
  rest: @+m1: Mm.Buffers -> @+g1: Sp.Good(n, q, S.Pass.words(S.Pass.step(s, lo, hi)), m1) -> @+i1: Sp.Inv(S.Pass.step(s, lo, hi), base, end) -> @+f1: S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end) -> Goes(n, q, p, S.Pass.step(s, lo, hi), m1, lo, hi, base, end)) ->
  Gone(n, q, m, lo, hi, base, end, B.Scan.steps(1n+p, Sp.Half(s, m), Cd.Low8(lo), Cd.Low8(hi)), Bool.pick(S.Pass, z, S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi), s)):
  match z:
    case True{}:
      +w = Equal.trans(Bool, B.Scan.more(Sp.Half(s, m)), S.Pass.more(s), True{}, more.same(s, m, q, fq, base, end, room, inv), e)
      +f0 = K.p2.fst(S.Pass.fine(s, lo, hi, end), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end), fine)
      +f1 = K.p2.snd(S.Pass.fine(s, lo, hi, end), S.Fine(p, S.Pass.step(s, lo, hi), lo, hi, end), fine)
      then(n, q, p, s, S.Pass.step(s, lo, hi), S.Pass.steps(p, S.Pass.step(s, lo, hi), lo, hi), m, lo, hi, base, end, w, step(s, n, q, fq, m, lo, hi, base, end, room, high, ord, good, inv, e, f0), +m1 => +g1 => +i1 => rest(m1, g1, i1, f1))
    case False{}:
      (m, (steps.eq(False{}, p, Sp.Half(s, m), Cd.Low8(lo), Cd.Low8(hi), Some{Sp.Half(s, m)}, Equal.trans(Bool, B.Scan.more(Sp.Half(s, m)), S.Pass.more(s), False{}, more.same(s, m, q, fq, base, end, room, inv), e), {==}), ((good, inv), Lo.far.none(m, lo, hi, base, end))))

def steps(k: Nat, +n: Re.Nums, +q: Nat, +fq: Sm.Pages(q), +s: S.Pass, +m: Mm.Buffers, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +room: Li.Le(end, Q.times2(13n, q)), +high: Li.Le(hi, end), +ord: Li.Le(lo, hi), +good: Sp.Good(n, q, S.Pass.words(s), m), +inv: Sp.Inv(s, base, end), +fine: S.Fine(k, s, lo, hi, end)) -> Goes(n, q, k, s, m, lo, hi, base, end):
  match k:
    case 0n:
      (m, ({==}, ((good, inv), Lo.far.none(m, lo, hi, base, end))))
    case 1n+(+p):
      steps.if(S.Pass.more(s), n, q, fq, p, s, m, lo, hi, base, end, room, high, ord, good, inv, {==}, fine, +m1 => +g1 => +i1 => +f1 => steps(p, n, q, fq, S.Pass.step(s, lo, hi), m1, lo, hi, base, end, room, high, ord, g1, i1, f1))

def means() -> Sp.Scan.means():
  +n => +k => +q => +s => +m => +lo => +hi => +base => +end => good => fq => room => high => ord => inv => fine =>
    steps(k, n, q, fq, s, m, lo, hi, base, end, room, high, ord, good, inv, fine)
