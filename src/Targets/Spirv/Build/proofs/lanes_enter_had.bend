# A lane that has its piece takes an offer: the pass whole, from the clauses of the state
# =====================================================================================
#
# As ./lanes_enter_state.bend, for a lane that worked before in this epoch. Its two words that count are numbers, but the state does not say which:
# so the memory of the lane has the ones that are in the buffer.
# b: where its watched frames start

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_enter.bend as E
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/turn.bend as Tu
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_again.bend as Ag
import ./lanes_topped.bend as Td2
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_control.bend as Ec1
import ./lanes_enter_places.bend as Pl
import ./lanes_enter_begin.bend as Eb
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_counted.bend as Ec
import ./lanes_enter_memory.bend as Em
import ./lanes_enter_pass.bend as Ep
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_numbers.bend as En
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Machine/impl.bend as Ma
import ./lanes_steps.bend as T
import ./lanes_clean.bend as Cl
import ./lanes_pieces.bend as P
import ./lanes_atop.bend as At
import ./lanes_note_law.bend as Nl
import ./lanes_enter_top.bend as Et
import ./lanes_enter_law.bend as Lx
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T1
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_over_text.bend as Ov
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/enter_ends.bend as Ee
import ./lanes_areas.bend as Ar
import ./lanes_enter_drops.bend as Dr
import ./lanes_left_law.bend as Ll
import ./lanes_decide_enter.bend as De
import ./lanes_enter_join.bend as Ej
import ./lanes_enter_kept.bend as Ek
import ./lanes_enter_outcome.bend as Oc
import ./lanes_enter_quiet.bend as Qu
import ./lanes_enter_ready.bend as Rd
import ./lanes_enter_starts.bend as Es
import ./lanes_enter_twice.bend as Tw
import ./lanes_links.bend as Ln
import ./lanes_takes_on.bend as To
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_due_places.bend as Dp
import ./lanes_enter_whole.bend as Ew
import ./lanes_enter_step.bend as Es2
import ./lanes_first.bend as Fi
import ./lanes_gather.bend as Ga
import ./lanes_sees.bend as Se
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_enter_state.bend as Es3
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/proofs/view.bend as Nv

def Xs() -> Data:
  List<&2, U32>

# A memory with two words of the buffer
# -------------------------------------

def set.words(ws: H.Mem(), k: Nat, +i: Nat, +w: Nt.Wd, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, le: Gc.Le(1n+k, Nv.Wds.length(ws)), h: Lw.Words(ws, n, ms, v, 1, i), +g: Lw.Has(n, ms, w, v, 1, Nat.add(k, i))) -> Lw.Words(Nt.Wds.set(ws, k, w), n, ms, v, 1, i):
  match ws k h:
    case Nil{} 0n _:
      K.ff(Lw.Words(Nt.Wds.set(Nil{}, 0n, w), n, ms, v, 1, i), le)
    case Nil{} 1n+(+p) _:
      K.ff(Lw.Words(Nt.Wds.set(Nil{}, 1n+p, w), n, ms, v, 1, i), le)
    case Con{+x, +rest} 0n Tuple{_, r}:
      (g, r)
    case Con{+x, +rest} 1n+(+p) Tuple{a, r}:
      (a, set.words(rest, p, 1n+i, w, n, ms, v, le, r, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : Lw.Has(n, ms, w, v, 1, _); g)))

def set.long(ws: H.Mem(), k: Nat, l: Nat, +w: Nt.Wd, h: Gc.Le(l, Nv.Wds.length(ws))) -> Gc.Le(l, Nv.Wds.length(Nt.Wds.set(ws, k, w))):
  match ws k l:
    case _ _ 0n:
      K.le.of_zero(Nv.Wds.length(Nt.Wds.set(ws, k, w)))
    case Nil{} _ 1n+(+c):
      K.ff(Gc.Le(1n+c, Nv.Wds.length(Nt.Wds.set(Nil{}, k, w))), h)
    case Con{+x, +rest} 0n 1n+(+c):
      h
    case Con{+x, +rest} 1n+(+p) 1n+(+c):
      set.long(rest, p, c, w, h)

def long(k: Nat, +a: Nat, +m: H.Mem(), +ps: H.Spots()) -> Gc.Le(k, Nv.Wds.length(Ga.Words(k, a, m, ps))):
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      long(p, 1n+a, m, ps)

# a and x: the two numbers
def two.words(+mm: H.Mem(), +b: Nat, +a: Nat, +x: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +le: Gc.Le(960n+b, Nv.Wds.length(mm)), +h: Lw.Words(mm, n, ms, v, 1, 0n), +ha: Lw.Has(n, ms, Nt.Wd.num{a}, v, 1, b), +hx: Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, 959n+b)) -> Lw.Words(Td2.Mem(mm, b, a, x), n, ms, v, 1, 0n):
  +m1 = Nt.Wds.set(mm, b, Nt.Wd.num{a})
  set.words(m1, Td2.Late(b), 0n, Nt.Wd.num{x}, n, ms, v, set.long(mm, b, 960n+b, Nt.Wd.num{a}, le),
    set.words(mm, b, 0n, Nt.Wd.num{a}, n, ms, v, K.le.trans(1n+b, 960n+b, Nv.Wds.length(mm), K.le.right(959n, 1n+b), le), h, (%Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : Lw.Has(n, ms, Nt.Wd.num{a}, v, 1, _); ha)),
    (%Equal.sym(Nat, Nat.add(Td2.Late(b), 0n), Td2.Late(b), K.add.zero(Td2.Late(b))) : Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, _); hx))

# The places of the lane
# ----------------------

# its room, whose watched frames start at b
def Had(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay) -> S.Space:
  Eb0.Space.of(start, lim, 960n+b, old, hp, li, from, to, tp, lm, end, next, la)

def within.pick(b: Bool, +rest: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s0: S.Space, +s: S.Space, +t: Nat, e: Ap.Next(rest, l, s0, s, b), +a: Ap.Within(S.Space.spans(y, s0), 0n, t), ih: Ap.Of(rest, l, s) -> Ap.Within(S.Space.spans(y, s), 0n, t)) -> Ap.Within(S.Space.spans(y, s), 0n, t):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : Ap.Within(S.Space.spans(y, _), 0n, t)
      a
    case False{}:
      ih(e)

def within.left(ps: H.Spots(), +qs: H.Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(Ap.app(ps, qs), lo, hi)) -> Ap.Within(ps, lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, +rest} Tuple{a, r}:
      (a, within.left(rest, qs, lo, hi, r))

def within.of(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, +t: Nat, e: Ap.Of(ss, l, s), +h: Ap.Within(S.Spaces.spans(ss, y), 0n, t)) -> Ap.Within(S.Space.spans(y, s), 0n, t):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Ap.Within(S.Space.spans(y, s), 0n, t), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      within.pick(Nat.is_eq(k, l), rest, y, l, s0, s, t, e, within.left(S.Space.spans(y, s0), S.Spaces.spans(rest, y), 0n, t, h), e0 => within.of(rest, y, l, s, t, e0, Dp.within.right(S.Space.spans(y, s0), S.Spaces.spans(rest, y), 0n, t, h)))

# a place from the word 4 on is none of the first words
def within.four(ps: H.Spots(), +hi: Nat, h: Ap.Within(ps, 0n, hi), g: N.Places.real(ps)) -> Ap.Within(ps, 2n, hi):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{_, x}, r} Tuple{f, q}:
      ((K.le.trans(2n, 4n, a, {==}, f), x), within.four(rest, hi, r, q))

def bottom.apart(ps: H.Spots(), g: N.Places.real(ps)) -> Hp.Spots.apart(ps, Rt.Bottom.frame(), 2n):
  match ps g:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{f, q}:
      (Inl{f}, bottom.apart(rest, q))

# LEMMA: the shown cells are in the memory of q pages, behind the bottom frame
def shown.in(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +q: Nat, st: Dp.Stands(Tune.layout(), m, shown, notes, ss, q)) -> Ap.Within(shown, 2n, Dp.Total(q)):
  (((_, (+re, _))), (+w, _)) = st
  +y = Tune.layout()
  +rs = Ap.app(notes, S.Spaces.spans(ss, y))
  within.four(shown, Dp.Total(q), within.left(shown, rs, 0n, Dp.Total(q), w), K.p2.fst(N.Places.real(shown), N.Places.real(rs), Ar.real.app(shown, rs, re)))

# what is known of the places of the room: they are in the memory, in this order, and nothing starts before the word 4
def Lies(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +end: Nat, +t: Nat) -> Data:
  Gc.And(Gc.And(Gc.Le(4n, b), Gc.And(Gc.Le(4n, start), Gc.Le(960n+b, t))), Gc.And(Gc.And(Gc.Le(960n+b, start), Gc.Le(start, Nat.add(64n, lim))), Gc.And(Gc.Le(Nat.add(64n, lim), old), Gc.Le(end, t))))

def lies.of(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay, +t: Nat, +l: Nat, +ne: Gc.Le(start, Nat.add(64n, lim)),
  w: Ap.Within(S.Space.spans(Tune.layout(), Had(start, lim, b, old, hp, li, from, to, tp, lm, end, next, la)), 0n, t), r: N.Places.real(S.Space.spans(Tune.layout(), Had(start, lim, b, old, hp, li, from, to, tp, lm, end, next, la))), od: N.Spaces.order([S.Lane{l, Had(start, lim, b, old, hp, li, from, to, tp, lm, end, next, la)}], Tune.layout())) -> Lies(start, lim, b, old, end, t):
  ((_, +w1), (_, ((_, +w3), _))) = w
  (+r1, (+r2, _)) = r
  ((+o1, +o2), _) = od
  +e = {K.sub.add(960n, b) : {Nat.sub(960n+b, 960n) == b : Nat}}
  (((%e : Gc.Le(4n, _); r1), (r2, (%e : Gc.Le(Nat.add(960n, _), t); w1))), ((o1, ne), (o2, K.le.trans(end, Nat.add(Nat.sub(end, old), old), t, Ap.end.up(old, end), w3))))

# The words that count
# --------------------

def watch.first(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay) -> {S.Space.watch(Had(start, lim, b, old, hp, li, from, to, tp, lm, end, next, la), 0n) == 1n+b : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(960n+b, 959n), 0n), Nat.sub(960n+b, 959n), 1n+b, K.add.zero(Nat.sub(960n+b, 959n)), K.sub.add(959n, 1n+b))

def watch.last(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay) -> {S.Space.watch(Had(start, lim, b, old, hp, li, from, to, tp, lm, end, next, la), 958n) == 959n+b : Nat}:
  Equal.trans(Nat, Nat.add(Nat.sub(960n+b, 959n), 958n), Nat.add(1n+b, 958n), 959n+b, Equal.cong(Nat, Nat, z => Nat.add(z, 958n), Nat.sub(960n+b, 959n), 1n+b, K.sub.add(959n, 1n+b)), K.add.comm(1n+b, 958n))

# what the state says of them. n: with its marks
def Counts(+n: Lr.Nums, +v: Mm.Buffers, +s: S.Space, +a: Nat, +x: Nat) -> Data:
  Gc.And(Ls.Has(n, Nt.Wd.num{a}, v, 1, Nat.sub(S.Space.watch(s, 0n), 1n)), Ls.Has(n, Nt.Wd.num{x}, v, 1, S.Space.watch(s, 958n)))

def before(+w: Nat, +b: Nat, e: {w == 1n+b : Nat}) -> {Nat.sub(w, 1n) == b : Nat}:
  %Equal.sym(Nat, w, 1n+b, e) : {Nat.sub(_, 1n) == b : Nat}
  K.sub.add(0n, b)

def counts.at(+n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +s: S.Space, +a: Nat, +x: Nat, +b: Nat, +nm: {n == Lw.Marked(n, ms) : Lr.Nums}, +e0: {S.Space.watch(s, 0n) == 1n+b : Nat}, +e1: {S.Space.watch(s, 958n) == 959n+b : Nat}, h: Counts(n, v, s, a, x)) -> K.P2(Lw.Has(n, ms, Nt.Wd.num{a}, v, 1, b), Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, 959n+b)):
  (h0, h1) = h
  ((%nm : Ls.Has(_, Nt.Wd.num{a}, v, 1, b); (%before(S.Space.watch(s, 0n), b, e0) : Ls.Has(n, Nt.Wd.num{a}, v, 1, _); h0)), (%nm : Ls.Has(_, Nt.Wd.num{x}, v, 1, 959n+b); (%e1 : Ls.Has(n, Nt.Wd.num{x}, v, 1, _); h1)))

def numbers.of(+mm: H.Mem(), +s: S.Space, +a: Nat, +x: Nat, +b: Nat, +e0: {S.Space.watch(s, 0n) == 1n+b : Nat}, +e1: {S.Space.watch(s, 958n) == 959n+b : Nat}) -> Ec.Numbers(Td2.Mem(mm, b, a, x), s):
  +f = {Td2.found(mm, b, a, x) : Gc.And({Nt.Mem.get(Td2.Mem(mm, b, a, x), b) == Nt.Wd.num{a} : Nt.Wd}, {Nt.Mem.get(Td2.Mem(mm, b, a, x), 959n+b) == Nt.Wd.num{x} : Nt.Wd})}
  (a, (x, ((%Equal.sym(Nat, Nat.sub(S.Space.watch(s, 0n), 1n), b, before(S.Space.watch(s, 0n), b, e0)) : {Nt.Mem.get(Td2.Mem(mm, b, a, x), _) == Nt.Wd.num{a} : Nt.Wd}; K.p2.fst({Nt.Mem.get(Td2.Mem(mm, b, a, x), b) == Nt.Wd.num{a} : Nt.Wd}, {Nt.Mem.get(Td2.Mem(mm, b, a, x), 959n+b) == Nt.Wd.num{x} : Nt.Wd}, f)),
    (%Equal.sym(Nat, S.Space.watch(s, 958n), 959n+b, e1) : {Nt.Mem.get(Td2.Mem(mm, b, a, x), _) == Nt.Wd.num{x} : Nt.Wd}; K.p2.snd({Nt.Mem.get(Td2.Mem(mm, b, a, x), b) == Nt.Wd.num{a} : Nt.Wd}, {Nt.Mem.get(Td2.Mem(mm, b, a, x), 959n+b) == Nt.Wd.num{x} : Nt.Wd}, f)))))

# what the lane sees of the shown cells stays when its two words come in. ls: its places, the first one the watched frames
def holds.two(+mm: H.Mem(), +shown: H.Spots(), +b: Nat, +a: Nat, +x: Nat, +rest: H.Spots(), +z: Gc.Tree, +w: Nt.Wd, +hb: Gc.Le(64n, b), +ap: Ap.Apart(shown, Con{Gc.Spot{b, 960n}, rest}), +bo: Hp.Spots.apart(Con{Gc.Spot{b, 960n}, rest}, Rt.Bottom.frame(), 2n), h: S.Holds(mm, S.Lay{Nil{}, Nil{}}, shown, z, w)) -> S.Holds(Td2.Mem(mm, b, a, x), S.Lay{Nil{}, Nil{}}, shown, z, w):
  H.keep(mm, S.Lay{Nil{}, Nil{}}, shown, Td2.Mem(mm, b, a, x), S.Lay{Nil{}, Nil{}}, shown, z, w,
    Ap.keeps.of(mm, S.Lay{Nil{}, Nil{}}, shown, shown, Con{Gc.Spot{b, 960n}, rest}, (Unit{}, Unit{}), ap, bo, Kp.more.refl(shown), Td2.Puts(b, a, x), (Inl{(K.le.refl(b), K.le.right(959n, 1n+b))}, (Inl{(K.le.right(959n, b), K.le.refl(960n+b))}, Unit{}))),
    At.grows(mm, b, a, x, hb), h)

# The whole pass
# --------------

def placed.of(+two: Nat, +id: Nat, +start: Nat, +lim: Nat, +j: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +q: Nat, +sm: Sw.Small(two), +fq: Wa.Fits16(q), +hid: Gc.And(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), Dp.Total(q))), +ly: Lies(start, lim, j, old, end, Dp.Total(q)), +bd: Es3.Beside(id, j, 960n), +ot: Gc.Le(old, Dp.Total(q))) -> Ew.Placed(two, id, Ej.Emptied(start, lim, 960n+j, old, end, next)):
  ((+j4, (+s4, +jt)), ((+js, +sl), (+lo, +et))) = ly
  +t = Dp.Total(q)
  +hi6 = K.p2.snd(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), t), hid)
  +st = {K.le.trans(start, Nat.add(64n, lim), t, sl, K.le.trans(Nat.add(64n, lim), old, t, lo, ot)) : Gc.Le(start, t)}
  (Dp.address(start, q, fq, K.le.trans(1n, 4n, start, {==}, s4), st),
    (Dp.record.areas(two, id, q, fq, sm, hid), ((%Equal.sym(Nat, Nat.sub(960n+j, 960n), j, K.sub.add(960n, j)) : A.Areas.fine(Tw.Rs(two, _)); Dp.watch.areas(two, j, q, fq, sm, j4, jt)),
      ((Wa.fits31(4n+id, q, fq, K.le.trans(4n+id, 6n+id, t, K.le.right(2n, 4n+id), hi6)), Wa.fits31(5n+id, q, fq, K.le.trans(5n+id, 6n+id, t, K.le.right(1n, 5n+id), hi6))),
        (%Equal.sym(Nat, S.Space.watch(Ej.Emptied(start, lim, 960n+j, old, end, next), 0n), 1n+j, watch.first(start, lim, j, old, 0n, 0n, next, next, 0n, 0n, end, next, S.Lay{Nil{}, Nil{}})) : Gc.And(Wa.Fit31(_), Ek.Beside(id, _)); (Wa.fits31(1n+j, q, fq, K.le.trans(1n+j, 960n+j, t, K.le.right(959n, 1n+j), jt)), Dp.beside(id, j, 960n, 1n, {==}, bd)))))))

def Again(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +j: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +a: Nat, +x: Nat, +at: U32, +b: Bool, +q: Nat) -> Type:
  Sigma<U32, xw => S.Note.is(v, id, U32.add(9, Me.Bit(b)), xw) & Ew.Again.ends(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, S.Cells{Td2.Mem(Ga.Whole(q, m, Es3.Told(shown, notes)), j, a, x), shown, notes, ss}, start, lim, 960n+j, old, end, next, Nt.Mem.get(m, id), at, b, xw)>

# the places of the room behind its watched frames
def Rest(+start: Nat, +lim: Nat, +old: Nat, +end: Nat) -> H.Spots():
  [Gc.Spot{start, Nat.sub(Nat.add(64n, lim), start)}, Gc.Spot{old, Nat.sub(end, old)}]

# LEMMA. Its room is Had(..), and its piece ends where its old space does
def again.of(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +at: U32, +b: Bool, +lt: U32, +md: U32, +q: Nat,
  +start: Nat, +lim: Nat, +j: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay, +a: Nat, +x: Nat,
  +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+i, two, v), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pc: Es3.Pieces(i, p, k, c), +ln: Es3.Lane(two, top, v, e), +hd: S.Link.is(v, two, G.At.made(), U32.inc(e)),
  +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +st: Dp.Stands(Tune.layout(), m, shown, notes, ss, q), +td: Se.Spots.told(Es3.Told(shown, notes), n, ms, m, v), +hn: Gc.Spots.has(notes, id, 6n), +ho: S.Holds(m, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id)),
  +nm: {n == Lw.Marked(n, ms) : Lr.Nums}, +of: Ap.Of(ss, 1n+i, Had(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la)), +b64: Gc.Le(64n, j), +ix: Cc.Idle(n, v, start, lim, 960n+j, old, end, next), +ct: Counts(n, v, Had(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la), a, x),
  +f: Gc.Le(1n+old, end), +ee: {end == Nat.add(En.Words(c), En.Place(i, p, c)) : Nat}, +ly: Lies(start, lim, j, old, end, Dp.Total(q)), r: Es3.Reads(n, v, id, o, b, Nt.Mem.get(m, id), at)) -> Again(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, m, shown, notes, ss, start, lim, j, old, end, next, a, x, at, b, q):
  (+sp, (+ik, (+i63, +pm))) = pc
  (+tp0, (+sz, +hep)) = ln
  ((+j4, (+s4, +jt)), ((+js, +sl), (+lo, +et))) = ly
  (+l, (+h, (+xw, +rc))) = r
  +y = Tune.layout()
  +ps = Es3.Told(shown, notes)
  +mm = Ga.Whole(q, m, ps)
  +t = Dp.Total(q)
  +s = Had(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la)
  +w0 = {watch.first(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la) : {S.Space.watch(s, 0n) == 1n+j : Nat}}
  +w9 = {watch.last(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la) : {S.Space.watch(s, 958n) == 959n+j : Nat}}
  +sj = {K.sub.add(960n, j) : {Nat.sub(960n+j, 960n) == j : Nat}}
  +s0 = K.p2.fst(Ar.Stands(y, m, shown, notes, ss), Gc.And(Ap.Within(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, t), Gc.Le(Ar.Top(ss), t)), st)
  +fi = {K.p2.fst(S.Cells.fine(y, S.Cells{m, shown, notes, ss}), Gc.And(N.Places.real(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)))), Gc.And(N.Spaces.order(ss, y), Ar.Fits(Ar.Top(ss)))), s0) : S.Cells.fine(y, S.Cells{m, shown, notes, ss})}
  +kid = {Dp.note(y, m, shown, notes, ss, q, id, 6n, st, hn) : Gc.And(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), t))}
  +hid = K.p2.snd(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), t), kid)
  +bd = {(%sj : Es3.Beside(id, _, 960n); Ar.note.front(y, m, shown, notes, ss, s0, 1n+i, s, of, id, 6n, Ar.Watch(s), 960n, hn, Ar.watch.in(y, s))) : Es3.Beside(id, j, 960n)}
  +ap = {(%sj : Ap.Apart(shown, Con{Gc.Spot{_, 960n}, Rest(start, lim, old, end)}); Ap.spans.of(ss, y, 1n+i, s, shown, of, K.p2.snd(Ap.Apart(shown, notes), Ap.Apart(shown, S.Spaces.spans(ss, y)), Ar.shown.rest(y, m, shown, notes, ss, s0)))) : Ap.Apart(shown, Con{Gc.Spot{j, 960n}, Rest(start, lim, old, end)})}
  +t4 = {K.le.trans(4n, 6n+id, t, {==}, hid) : Gc.Le(4n, t)}
  +sh = {Ga.holds(q, m, ps, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id), t4, Inl{({==}, {==})}, Es2.more(shown, Ap.app(shown, notes), Se.Bottom(), Es2.left.of(shown, shown, notes, Es2.all.self(shown))), shown.in(m, shown, notes, ss, q, st), ho) : S.Holds(mm, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id))}
  +cn = {counts.at(n, ms, v, s, a, x, j, nm, w0, w9, ct) : K.P2(Lw.Has(n, ms, Nt.Wd.num{a}, v, 1, j), Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, 959n+j))}
  +ot = {K.le.trans(old, end, t, K.le.trans(old, 1n+old, end, K.le.right(1n, old), f), et) : Gc.Le(old, t)}
  +o4 = {K.le.trans(4n, start, old, s4, K.le.trans(start, Nat.add(64n, lim), old, sl, lo)) : Gc.Le(4n, old)}
  (xw, (Ew.word.of(n, v, id, o, b, l, h, Nt.Mem.get(m, id), at, xw, rc),
    Ew.again(i, n, ms, two, top, p, k, c, id, o, fs, vs0, us, v, bs, S.Cells{Td2.Mem(mm, j, a, x), shown, notes, ss}, start, lim, 960n+j, old, hp, li, from, to, tp, lm, end, next, la, e, l, h, Nt.Mem.get(m, id), at, b, xw, lt, md, sm, vw, Es3.not.first(i, i63), en,
      placed.of(two, id, start, lim, j, old, end, next, q, sm, fq, kid, ly, bd, ot), rc, Nu.fits.le(Nm.n32(), i, 63n, K.le.trans(i, 1n+i, 63n, K.le.right(1n, i), i63), {==}), sp, tp0, sz,
      (fi, (of, (%Equal.sym(Nat, S.Space.watch(s, 958n), 959n+j, w9) : J.Reaches(v, _); (q, (fq, (pg, jt)))))),
      two.words(mm, j, a, x, n, ms, v, K.le.trans(960n+j, t, Nv.Wds.length(mm), jt, long(t, 0n, m, ps)), Ga.whole(q, m, ps, n, ms, v, fq, pg, td), K.p2.fst(Lw.Has(n, ms, Nt.Wd.num{a}, v, 1, j), Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, 959n+j), cn), K.p2.snd(Lw.Has(n, ms, Nt.Wd.num{a}, v, 1, j), Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, 959n+j), cn)),
      numbers.of(mm, s, a, x, j, w0, w9), hd, hep, ix, js, sl, lo, f, ee, Es3.pages.of(i, p, k, c, ik, pm),
      holds.two(mm, shown, j, a, x, Rest(start, lim, old, end), Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id), b64, ap, (Inl{j4}, (Inl{s4}, (Inl{o4}, Unit{}))), sh))))
