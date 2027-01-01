# The rule behind the noted forks leaves the watched words
# ========================================================
#
# Clean: where the watched words of a place are. LEMMA clean: the space of a lane says it. LEMMA notes: the words that Notes.put writes are watched words; so a turn whose touches the rule of ./lanes_kept_behind.bend allows touches none of them.

import Base
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/half.bend as Ha
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm0
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_alive.bend as Al
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/low_seen.bend as Lw9
import ../../../../Compiler/Runtime/proofs/own_seen.bend as Os9
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/touch.bend as Tc
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/together.bend as T
import ../../Model/shared/memory.bend as Mm
import ./lanes_block.bend as Bl
import ./lanes_home_cells.bend as Hc
import ./lanes_inside_stood.bend as Sd
import ./kept_here.bend as Hk
import ./lanes_jump_rest.bend as Jr
import ./lanes_kept_behind.bend as Kb
import ./lanes_now.bend as N
import ./lanes_own_notes.bend as On
import ./lanes_own_rule.bend as Os
import ./lanes_own_view.bend as O
import ./lanes_state.bend as S
import ./seen_law/behind.bend as Bh

def Spots() -> Data:
  List<&2, Gc.Spot>

def Clean(p: Bl.Where) -> Data:
  match p:
    case Bl.Where{_, _, +ks, +w, _, _}:
      Gc.And(Gc.Le(4n, w), Gc.And(Hp.Spots.apart(ks, w, 960n), {Nm0.fits(Nms.n31(), Nat.add(960n, w)) == True{} : Bool}))

# From the space
# --------------

def few.most(+max: Nat, +h: Gc.Le(max, U32.to_nat(Gc.Pages.most()))) -> {Nm0.fits(Nms.n18(), max) == True{} : Bool}:
  Nm0.fits.le(Nms.n18(), max, U32.to_nat(Gc.Pages.most()), h, {==})

def few(g: Hp.Eng, +a: Nat, +end: Nat, +ee: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, e: En.Engine(g), +h: Gc.Le(a, end)) -> {Nm0.fits(Nms.n31(), a) == True{} : Bool}:
  match g ee e:
    case Hp.Eng{+pages, +max, _} +ee Tuple{+le, +most}:
      Nm0.fits.le(Nms.n31(), a, Q.times2(13n, max), K.le.trans(a, end, Q.times2(13n, max), h, (%Equal.sym(Nat, end, Nat.mul(pages, Nt.Page.words()), ee) : Gc.Le(_, Q.times2(13n, max)); Hc.pages.le(pages, max, le))), D.fits.times2(13n, Nms.n18(), max, few.most(max, most)))

# LEMMA
def clean(x: Ss.Fix, p: Bl.Where, h: Ss.Here, +zs: Gc.Tree, t: Bl.Lane.tight(x, p, h, zs)) -> Clean(p):
  match x p h t:
    case Ss.Fix{+y, _, _, _, _} Bl.Where{+q, _, +ks, +w, _, _} Ss.Here{_, +r, +g, +new, +old} Tuple{Tuple{_, Tuple{_, Tuple{Tuple{+four, Tuple{+wq, Tuple{+bf, _}}}, Tuple{_, Tuple{+ap, _}}}}}, Tuple{Tuple{_, Tuple{_, Tuple{+fit, Tuple{+ee, Tuple{+en, _}}}}}, _}}:
      (four, (ap, few(g, Nat.add(960n, w), Gc.Regs.end(r), ee, en, K.le.trans(Nat.add(960n, w), Lm.Start(q), Gc.Regs.end(r), wq, Sd.reach(y, q, r, new, old, bf, fit)))))

# What the rule says of a watched word
# ------------------------------------

def or.yes(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({b == True{} : Bool}, h)

def within(+w: Nat, +d: Nat, +x: Nat, +e: {Nat.add(4n, d) == w : Nat}, +hi: Gc.Le(1n+x, Nat.add(960n, w))) -> Gc.Le(1n+x, Nat.add(3n+Nat.add(960n, d), 1n)):
  K.le.trans(1n+x, Nat.add(960n, w), Nat.add(3n+Nat.add(960n, d), 1n), hi, (%e : Gc.Le(Nat.add(960n, _), Nat.add(3n+Nat.add(960n, d), 1n));
    Li.lin([d], [], Li.Ex.add{Li.Ex.k{960n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{0n}}}, Li.Ex.k{1n}}, {==}, {==})))

def off(+w: Nat, +x: Nat, +r: Ck.Spans(), +four: Gc.Le(4n, w), +lo: Gc.Le(w, x), +hi: Gc.Le(1n+x, Nat.add(960n, w))) -> {Ck.In(Con{Ck.Span{1n, 3n+Nat.add(960n, Nat.sub(w, 4n))}, r}, x) == True{} : Bool}:
  +n = {3n+Nat.add(960n, Nat.sub(w, 4n)) : Nat}
  or.yes(Nat.is_le(1n, x) && Nat.is_lt(x, Nat.add(n, 1n)), Ck.In(r, x), K.and.i(Nat.is_le(1n, x), Nat.is_lt(x, Nat.add(n, 1n)), K.le.trans(1n, 4n, x, {==}, K.le.trans(4n, w, x, four, lo)),
    K.le.lt(x, Nat.add(n, 1n), within(w, Nat.sub(w, 4n), x, K.le.sub(4n, w, four), hi))))

def unseen(+ks: Spots(), +w: Nat, +x: Nat, +four: Gc.Le(4n, w), ap: Hp.Spots.apart(ks, w, 960n), +lo: Gc.Le(w, x), +hi: Gc.Le(1n+x, Nat.add(960n, w))) -> {Ck.In(Con{Ck.Span{Nat.add(960n, w), 1n}, Os9.Spans.of(Os9.Shown(ks))}, x) == False{} : Bool}:
  Lw9.out.of(Con{Gc.Spot{Nat.add(960n, w), 1n}, Os9.Shown(ks)}, x, (Inl{hi}, (Inr{K.le.trans(4n, w, x, four, lo)}, Al.apart.sub(ks, w, 960n, x, 1n, ap, lo, hi))))

def and.no(a: Bool) -> {(a && False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def load.no(+z: Bool, +a: Bool, +o: Bool, +s: Bool, +eo: {o == True{} : Bool}, +es: {s == False{} : Bool}) -> {((z && (a && Bool.not(o))) || s) == False{} : Bool}:
  %Equal.sym(Bool, o, True{}, eo) : {((z && (a && Bool.not(_))) || s) == False{} : Bool}
  %Equal.sym(Bool, a && False{}, False{}, and.no(a)) : {((z && _) || s) == False{} : Bool}
  %Equal.sym(Bool, z && False{}, False{}, and.no(z)) : {(_ || s) == False{} : Bool}
  es

def store.no(+z: Bool, +o: Bool, +s: Bool, +eo: {o == True{} : Bool}) -> {(z && (Bool.not(o) && s)) == False{} : Bool}:
  %Equal.sym(Bool, o, True{}, eo) : {(z && (Bool.not(_) && s)) == False{} : Bool}
  and.no(z)

# the word x is watched by the lane at p
def In(p: Bl.Where, +x: Nat) -> Data:
  Gc.And(Gc.Le(Os.Where.list(p), x), Gc.Le(1n+x, Nat.add(960n, Os.Where.list(p))))

# a rule as that of ./lanes_kept_behind.bend, with any places that it shuts
def Own(+w: Nat, +ks: Spots(), +js: Spots(), +pg: Nat, +n: Nat) -> Gv9.Wide:
  Bh.Behind(Gv9.Wide{Lw9.Low{Nat.sub(w, 4n), js, Nat.add(959n, w)}, Os9.Spans.of(Os9.Shown(ks)), pg, n})

def Rest(+w: Nat, +ks: Spots(), +js: Spots(), +pg: Nat, +n: Nat) -> Ck.Spans():
  Con{Ck.Span{Gv9.Hi(Own(w, ks, js, pg, n)), n}, Os9.Spans.of(js)}

def ok.of(+w: Nat, +ks: Spots(), +js: Spots(), +pg: Nat, +n: Nat, +a: Nat, +four: Gc.Le(4n, w), +ap: Hp.Spots.apart(ks, w, 960n), +lo: Gc.Le(w, a), +hi: Gc.Le(1n+a, Nat.add(960n, w))) -> {Ck.Ok(Gv9.rule(Own(w, ks, js, pg, n)), a) == False{} : Bool}:
  load.no(Nat.is_le(0n, a), Nat.is_le(1n, a), Ck.In(Gv9.Off(Own(w, ks, js, pg, n)), a), Ck.In(Con{Ck.Span{Nat.add(960n, w), 1n}, Os9.Spans.of(Os9.Shown(ks))}, a), off(w, a, Rest(w, ks, js, pg, n), four, lo, hi), unseen(ks, w, a, four, ap, lo, hi))

def put.of(+w: Nat, +ks: Spots(), +js: Spots(), +pg: Nat, +n: Nat, +a: Nat, +four: Gc.Le(4n, w), +lo: Gc.Le(w, a), +hi: Gc.Le(1n+a, Nat.add(960n, w))) -> {Ck.Put.ok(Gv9.rule(Own(w, ks, js, pg, n)), a) == False{} : Bool}:
  store.no(Nat.is_le(0n, a), Ck.In(Gv9.Off(Own(w, ks, js, pg, n)), a), True{}, off(w, a, Rest(w, ks, js, pg, n), four, lo, hi))

def Js(+y: Rt.Layout, +q: R.Places, +w: Nat, +ks: Spots()) -> Spots():
  Kp.app(Hk.First(q, w), Hk.Shut(y, q, ks))

def ok.no(+n9: Nat, x: Ss.Fix, p: Bl.Where, +a: Nat, c: Clean(p), h: In(p, a)) -> {Ck.Ok(Kb.Rule(n9, x, p), a) == False{} : Bool}:
  match x p c h:
    case Ss.Fix{+y, _, +max, _, _} Bl.Where{+q, _, +ks, +w, _, _} Tuple{+four, Tuple{+ap, _}} Tuple{+lo, +hi}:
      ok.of(w, ks, Js(y, q, w, ks), max, 1n+n9, a, four, ap, lo, hi)

def put.no(+n9: Nat, x: Ss.Fix, p: Bl.Where, +a: Nat, c: Clean(p), h: In(p, a)) -> {Ck.Put.ok(Kb.Rule(n9, x, p), a) == False{} : Bool}:
  match x p c h:
    case Ss.Fix{+y, _, +max, _, _} Bl.Where{+q, _, +ks, +w, _, _} Tuple{+four, _} Tuple{+lo, +hi}:
      put.of(w, ks, Js(y, q, w, ks), max, 1n+n9, a, four, lo, hi)

# No touch is at a half of it
# ---------------------------

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def at.if(+f: Bool, +i: U32, +j: U32, b1: Bool, b2: Bool, +e2: {U32.is_eq(j, i) == b2 : Bool}, no: {U32.is_eq(j, i) == True{} : Bool} -> {f == False{} : Bool}, h: Yes(Bool.not(b1) || f)) -> {(b1 && b2) == False{} : Bool}:
  match b1 b2 e2 h:
    case False{} _ _ _:
      {==}
    case True{} False{} _ _:
      {==}
    case True{} True{} +e2 +h:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, f, False{}, Equal.sym(Bool, f, True{}, h), no(e2)))

def same.word(+i: U32, +j: U32, +a: Nat, +wi: {Mo.Word.of(i) == a : Nat}, e: {U32.is_eq(j, i) == True{} : Bool}) -> {a == Mo.Word.of(j) : Nat}:
  %Equal.sym(U32, j, i, U32p.u32.eq(j, i, e)) : {a == Mo.Word.of(_) : Nat}
  Equal.sym(Nat, Mo.Word.of(i), a, wi)

def one(+zo: Ck.Rule, t: T.Touch, +i: U32, +a: Nat, +wi: {Mo.Word.of(i) == a : Nat}, +ok: {Ck.Ok(zo, a) == False{} : Bool}, +put: {Ck.Put.ok(zo, a) == False{} : Bool}, h: Yes(Mo.Touch.may(zo, t)), rest: T.Touches(), r: Nc.Free(rest, 1, i)) -> Nc.Free(Con{t, rest}, 1, i):
  match t h:
    case T.Touch{False{}, +b, +j} h:
      (at.if(Ck.Ok(zo, Mo.Word.of(j)), i, j, U32.is_eq(b, 1), U32.is_eq(j, i), {==}, e => (%same.word(i, j, a, wi, e) : {Ck.Ok(zo, _) == False{} : Bool}; ok), h), r)
    case T.Touch{True{}, +b, +j} h:
      (at.if(Ck.Put.ok(zo, Mo.Word.of(j)), i, j, U32.is_eq(b, 1), U32.is_eq(j, i), {==}, e => (%same.word(i, j, a, wi, e) : {Ck.Put.ok(zo, _) == False{} : Bool}; put), h), r)

def half(ts: T.Touches(), +zo: Ck.Rule, +i: U32, +a: Nat, +wi: {Mo.Word.of(i) == a : Nat}, +ok: {Ck.Ok(zo, a) == False{} : Bool}, +put: {Ck.Put.ok(zo, a) == False{} : Bool}, +h: Yes(Mo.Touches.may(zo, ts))) -> Nc.Free(ts, 1, i):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      one(zo, t, i, a, wi, ok, put, K.and.l(Mo.Touch.may(zo, t), Mo.Touches.may(zo, rest), h), rest, half(rest, zo, i, a, wi, ok, put, K.and.r(Mo.Touch.may(zo, t), Mo.Touches.may(zo, rest), h)))

def fit.of(p: Bl.Where, c: Clean(p)) -> {Nm0.fits(Nms.n31(), Nat.add(960n, Os.Where.list(p))) == True{} : Bool}:
  match p c:
    case Bl.Where{_, _, _, _, _, _} Tuple{_, Tuple{_, +f}}:
      f

# both halves of the watched word a
def word(+n9: Nat, +x: Ss.Fix, +p: Bl.Where, +ts: T.Touches(), +a: Nat, +c: Clean(p), +h: Yes(Mo.Touches.may(Kb.Rule(n9, x, p), ts)), +k: In(p, a)) -> Gc.And(Nc.Free(ts, 1, U32.add(Ls.At(a), 0)), Nc.Free(ts, 1, U32.add(Ls.At(a), 1))):
  +lw = Os.Where.list(p)
  +f = {Nm0.fits.le(Nms.n31(), a, Nat.add(960n, lw), K.le.trans(a, 1n+a, Nat.add(960n, lw), K.le.right(1n, a), K.p2.snd(Gc.Le(lw, a), Gc.Le(1n+a, Nat.add(960n, lw)), k)), fit.of(p, c)) : {Nm0.fits(Nms.n31(), a) == True{} : Bool}}
  +ok = {ok.no(n9, x, p, a, c, k) : {Ck.Ok(Kb.Rule(n9, x, p), a) == False{} : Bool}}
  +put = {put.no(n9, x, p, a, c, k) : {Ck.Put.ok(Kb.Rule(n9, x, p), a) == False{} : Bool}}
  (half(ts, Kb.Rule(n9, x, p), U32.add(Ls.At(a), 0), a, (%Equal.sym(U32, U32.add(Ls.At(a), 0), Ls.At(a), Ha.u32.add.zero(Ls.At(a))) : {Mo.Word.of(_) == a : Nat}; Tc.lo(a, f)), ok, put, h),
    half(ts, Kb.Rule(n9, x, p), U32.add(Ls.At(a), 1), a, Tc.hi(a, f), ok, put, h))

# The words of the notes
# ----------------------

def halves(ys: N.Halfs(), +n9: Nat, +x: Ss.Fix, +p: Bl.Where, +ts: T.Touches(), +a: Nat, +last: O.Ps(), +c: Clean(p), +h: Yes(Mo.Touches.may(Kb.Rule(n9, x, p), ts)), +lo: Gc.Le(Os.Where.list(p), a), +hi: Gc.Le(Nat.add(List.length(&2, N.Half, ys), a), Nat.add(960n, Os.Where.list(p))), g: O.Frees(last, ts)) -> O.Frees(List.append(&2, Nc.Note, On.Halves(ys, a), last), ts):
  match ys hi:
    case Nil{} _:
      g
    case Con{N.Half{_, _}, +rest} +hi:
      +lw = Os.Where.list(p)
      +n = List.length(&2, N.Half, rest)
      +w = {word(n9, x, p, ts, a, c, h, (lo, K.le.trans(1n+a, 1n+Nat.add(n, a), Nat.add(960n, lw), K.le.right(n, a), hi))) : Gc.And(Nc.Free(ts, 1, U32.add(Ls.At(a), 0)), Nc.Free(ts, 1, U32.add(Ls.At(a), 1)))}
      (K.p2.fst(Nc.Free(ts, 1, U32.add(Ls.At(a), 0)), Nc.Free(ts, 1, U32.add(Ls.At(a), 1)), w), (K.p2.snd(Nc.Free(ts, 1, U32.add(Ls.At(a), 0)), Nc.Free(ts, 1, U32.add(Ls.At(a), 1)), w),
        halves(rest, n9, x, p, ts, 1n+a, last, c, h, K.le.trans(lw, a, 1n+a, lo, K.le.right(1n, a)), (%Equal.sym(Nat, Nat.add(n, 1n+a), 1n+Nat.add(n, a), K.add.succ(n, a)) : Gc.Le(_, Nat.add(960n, lw)); hi), g)))

# the first word of the list and the word n of the frames, from the base of the space
def spot.first(+w: Nat) -> {Nat.sub(Nat.add(w, 960n), 959n) == 1n+w : Nat}:
  %Equal.sym(Nat, Nat.add(w, 960n), Nat.add(959n, 1n+w), Equal.trans(Nat, Nat.add(w, 960n), Nat.add(960n, w), Nat.add(959n, 1n+w), K.add.comm(w, 960n), Equal.sym(Nat, Nat.add(959n, 1n+w), Nat.add(960n, w), K.add.succ(959n, w)))) : {Nat.sub(_, 959n) == 1n+w : Nat}
  K.sub.add(959n, 1n+w)

def spot.count(+w: Nat) -> {Nat.sub(Nat.add(1n+w, 0n), 1n) == w : Nat}:
  Equal.trans(Nat, Nat.sub(Nat.add(w, 0n), 0n), Nat.add(w, 0n), w, K.sub.zero(Nat.add(w, 0n)), K.add.zero(w))

def Few(+ys: N.Halfs(), +n: Nat) -> Data:
  Gc.Le(Nat.add(n, List.length(&2, N.Half, ys)), 24n)

def notes.at(ys: N.Halfs(), +n9: Nat, +x: Ss.Fix, +p: Bl.Where, +ts: T.Touches(), +n: Nat, s: S.Space, +c: Clean(p), +h: Yes(Mo.Touches.may(Kb.Rule(n9, x, p), ts)), +few: Few(ys, n), +e: {Nat.add(Os.Where.list(p), S.Watch.words()) == Jr.Base(s) : Nat}) -> O.Frees(On.Notes(ys, n, s), ts):
  match ys s few e:
    case Nil{} _ _ _:
      Unit{}
    case Con{+y, +rest} S.Space{+s1, +l1, +base, +o1, +r1, +lay} +few +e:
      +lw = Os.Where.list(p)
      +k = {(%e : {Nat.sub(_, 959n) == 1n+lw : Nat}; spot.first(lw)) : {Nat.sub(base, 959n) == 1n+lw : Nat}}
      +len = List.length(&2, N.Half, rest)
      +g = {(%Equal.sym(Nat, Nat.sub(base, 959n), 1n+lw, k) : Gc.And(Nc.Free(ts, 1, U32.add(Ls.At(Nat.sub(Nat.add(_, 0n), 1n)), 0)), Nc.Free(ts, 1, U32.add(Ls.At(Nat.sub(Nat.add(_, 0n), 1n)), 1)));
        (%Equal.sym(Nat, Nat.sub(Nat.add(1n+lw, 0n), 1n), lw, spot.count(lw)) : Gc.And(Nc.Free(ts, 1, U32.add(Ls.At(_), 0)), Nc.Free(ts, 1, U32.add(Ls.At(_), 1)));
          word(n9, x, p, ts, lw, c, h, (K.le.refl(lw), K.le.right(959n, 1n+lw))))) :
        Gc.And(Nc.Free(ts, 1, U32.add(Ls.At(Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)), 0)), Nc.Free(ts, 1, U32.add(Ls.At(Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)), 1)))}
      halves(Con{y, rest}, n9, x, p, ts, Nat.add(Nat.sub(base, 959n), n), [On.Cell(Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n), 0, Gr.U(Nat.add(n, 1n+len)))], c, h,
        (%Equal.sym(Nat, Nat.sub(base, 959n), 1n+lw, k) : Gc.Le(lw, Nat.add(_, n)); Li.lin([lw, n], [], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, {==}, {==})),
        (%Equal.sym(Nat, Nat.sub(base, 959n), 1n+lw, k) : Gc.Le(Nat.add(1n+len, Nat.add(_, n)), Nat.add(960n, lw));
          Li.lin([lw, n, len], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.k{24n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{0n}}, {==}, (few, {==}))),
        (K.p2.fst(Nc.Free(ts, 1, U32.add(Ls.At(Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)), 0)), Nc.Free(ts, 1, U32.add(Ls.At(Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)), 1)), g), Unit{}))
