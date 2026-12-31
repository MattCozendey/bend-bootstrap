# A lane and the heap of the lemmas of a block
# ============================================
#
# Side says what is known of a lane between two functions, with the engine g of its piece: as Lane.tight of lanes_block.bend, for a memory that is not counted. FACT into: such a lane is a heap of the copies in lane/
# (Own.lane of ../../../../Compiler/Runtime/proofs/own_heap.bend). FACT back: the heap at the end of a function is such a lane again, and the frames that the machine watches have the same trees.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Mm
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_heap.bend as Lh
import ../../../../Compiler/Runtime/proofs/lane_collected.bend as Lcd
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./lane/since.bend as NwQ
import ./lanes_apart.bend as Ap
import ./lane_far.bend as Fa

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# the words at w and at 959 + w, and the frames behind the first of them, which have the trees y
def Seen(+ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +new: Spots(), +old: Spots(), +y: Gc.Tree) -> Data:
  Gc.And(Gc.Le(Gc.Tree.count(y), 958n), Gc.And(Lq.Marks(m, w, Gc.Tree.count(y), x), Sh.Sees.list(y, m, new, old, ks, 1n+w)))

# the pages that a load sees
def Pages(far: Maybe<&2, Nat>, +g: Hp.Eng) -> Nat:
  Hp.Eng.pages(Fa.Eng(far, g))

# where memory is counted: the registers have the limit
def Limits(+lq: Gc.Lim, +y: Rt.Layout, +m: Words(), +r: Gc.Regs, +g: Hp.Eng) -> Data:
  Gc.Lim.fits(y, lq, Lm.St(m, r, g, Nil{}), r)

def drops.nil(+oks: List<&2, Bool>, +ans: List<&2, Bool>, e: {oks == Nil{} : List<&2, Bool>}, d: Ah.Drops(oks, ans)) -> {ans == Nil{} : List<&2, Bool>}:
  %e : Ah.Drops(_, ans)
  d

def limits.at(lq: Gc.Lim, +y: Rt.Layout, +m: Words(), r: Gc.Regs, +g: Hp.Eng, +n: Words(), +s: Gc.Regs, h: Hp.Eng, +a: Nat, at: {s == Hp.Regs.at(r, a) : Gc.Regs}, pm: {Hp.Eng.max(h) == Hp.Eng.max(g) : Nat}, dr: Ah.Drops(Hp.Eng.oks(g), Hp.Eng.oks(h)), l: Limits(lq, y, m, r, g)) -> Limits(lq, y, n, s, h):
  match lq r at h pm dr l:
    case Gc.Lim.none{} _ _ _ _ _ _:
      (Unit{}, Unit{})
    case Gc.Lim.most{+l1, +m1} Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} +e Hp.Eng{+pages, +max, +oks} +p +d Tuple{Tuple{+no, +nd}, +b}:
      %Equal.sym(Gc.Regs, s, Gc.Regs{a, lim, from, to, top, full, end, next}, e) : Limits(Gc.Lim.most{l1, m1}, y, n, _, Hp.Eng{pages, max, oks})
      ((drops.nil(Hp.Eng.oks(g), oks, no, d), (%Equal.sym(Nat, max, Hp.Eng.max(g), p) : Gc.Le(Gc.Need.words(y, l1, m1), Nat.mul(_, Nt.Page.words())); nd)), b)

def Side(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree) -> Data:
  Gc.And(Lc.Place(y, q, lq, ks, us, w, Lg.Most(g)), Gc.And(Ah.Stand(z => Seen(ks, w, x, m, new, old, z), m, zs), Gc.And(Lc.Fits(y, q, r, new, old),
    Gc.And(Gc.And({Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Gc.And(En.Engine(g), Gc.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)))),
      Gc.And(Gc.And(Fa.Ok(far, g), Ap.Within(ks, 32n, Nat.mul(Pages(far, g), Nt.Page.words()))), Gc.And({Hp.Eng.max(g) == max : Nat}, Gc.And(Ah.Flats(m, max), Gc.And(Gc.Regs.room(r, 0n), Limits(lq, y, m, r, g)))))))))

# The heap
# --------

def Own(+q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +m: Words(), +r: Gc.Regs, +ens: Nat, +pg: Nat, +dp: Nat, +wb: Nt.Wd) -> Ow.Own:
  Ow.Own.lane{q, ks, ens, r, m, us, [Gc.Spot{w, 960n}], pg, dp, wb}

def eng.max(far: Maybe<&2, Nat>, +g: Hp.Eng) -> {Hp.Eng.max(Fa.Eng(far, g)) == Hp.Eng.max(g) : Nat}:
  match far:
    case None{}:
      {==}
    case Some{_}:
      {==}

def under(ps: Spots(), +lo: Nat, +top: Nat, h: Ap.Within(ps, lo, top)) -> Lh.Under(ps, top):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{_, b}, more}:
      (b, under(rest, lo, top, more))

def at.self(r: Gc.Regs) -> {r == Hp.Regs.at(r, Gc.Regs.hp(r)) : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def engine.le(g: Hp.Eng, e: En.Engine(g)) -> Gc.Le(Hp.Eng.pages(g), Hp.Eng.max(g)):
  match g e:
    case Hp.Eng{_, _, _} Tuple{a, _}:
      a

# where the lane may write
def apart(+lq: Gc.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +us: Words(), +w: Nat, +most: Nat, place: Lc.Place(y, q, lq, ks, us, w, most)) -> Gc.And(Lh.Apart(y, q, ks, most), Sh.High(ks)):
  (_, (_, ((four, (+base, (+bo, _))), ((ck, hk), (_, far))))) = place
  +st = {K.le.trans(4n, Nat.add(Rl.Watch.back(), w), Lm.Start(q), K.le.trans(4n, w, Nat.add(Rl.Watch.back(), w), four, L.le.up(Rl.Watch.back(), w)), base) : Gc.Le(4n, Lm.Start(q))}
  ((st, (bo, (ck, far))), hk)

# the words of the numbers and of the frames are apart from the lane too
def apart.watch(+lq: Gc.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +us: Words(), +w: Nat, +most: Nat, +so: Gc.Le(Lm.Start(q), Lm.Old(q)), place: Lc.Place(y, q, lq, ks, us, w, most)) -> Gc.And(Lh.Apart(y, q, [Gc.Spot{w, 960n}], most), Sh.High([Gc.Spot{w, 960n}])):
  (_, (_, ((+four, (+base, (+bo, _))), _))) = place
  +st = {K.le.trans(4n, Nat.add(Rl.Watch.back(), w), Lm.Start(q), K.le.trans(4n, w, Nat.add(Rl.Watch.back(), w), four, L.le.up(Rl.Watch.back(), w)), base) : Gc.Le(4n, Lm.Start(q))}
  ((st, (bo, (Unit{}, (Inl{base}, (Inl{K.le.trans(Nat.add(960n, w), Lm.Start(q), Lm.Old(q), base, so)}, Unit{}))))), (four, Unit{}))

def stays.refl(+ps: Spots(), +m: Words()) -> Sh.Stays(ps, m, m):
  (Kp.same.refl(ps, m), {==})

# FACT: a lane is a heap of the copies
def into(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +dp: Nat, +wb: Nt.Wd, side: Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> SsQ.Here.live(Own(q, us, ks, w, m, r, Lg.Most(g), Pages(far, g), dp, wb), Ss.Fix{y, lq, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old}):
  (+place, (_, (+fit, ((+end, (+eng, _)), ((+fo, +wi), (+em, (+fl, _))))))) = side
  +e = Fa.Eng(far, g)
  +ens = Lg.Most(g)
  +bo = {Lcd.place.before(y, q, lq, ks, us, w, ens, place) : Rv.Before(y, q)}
  +so = {Lcd.start.old(y, q, r, new, old, bo, fit) : Gc.Le(Lm.Start(q), Lm.Old(q))}
  +ap = {apart(lq, y, q, ks, us, w, ens, place) : Gc.And(Lh.Apart(y, q, ks, ens), Sh.High(ks))}
  +le = {(%Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end) : Gc.Le(_, ens); Fa.mul.le(Hp.Eng.pages(g), Hp.Eng.max(g), Nt.Page.words(), engine.le(g, eng))) : Gc.Le(Gc.Regs.end(r), ens)}
  ((fit, (((L.fst(Lh.Apart(y, q, ks, ens), Sh.High(ks), ap), (le, Fa.end.le(far, g, Gc.Regs.end(r), end, fo))), ((under(ks, 32n, Nat.mul(Pages(far, g), Nt.Page.words()), wi), L.snd(Lh.Apart(y, q, ks, ens), Sh.High(ks), ap)),
      (Fa.reach(far, g, eng, fo), (at.self(r), Equal.trans(Nat, Hp.Eng.max(e), Hp.Eng.max(g), max, eng.max(far, g), em))))), (apart.watch(lq, y, q, ks, us, w, ens, so, place), {==}))),
    (fl, (stays.refl(ks, m), stays.refl([Gc.Spot{w, 960n}], m))))

# The end of a function
# ---------------------

# the engine of the piece, from that of the heap at the end
def Piece(far: Maybe<&2, Nat>, +g: Hp.Eng, +e: Hp.Eng) -> Hp.Eng:
  match far:
    case None{}:
      e
    case Some{_}:
      Hp.Eng{Hp.Eng.pages(g), Hp.Eng.max(e), Hp.Eng.oks(e)}

def eng.eta(+n: Nat, e: Hp.Eng, h: {Hp.Eng.pages(e) == n : Nat}) -> {Hp.Eng{n, Hp.Eng.max(e), Hp.Eng.oks(e)} == e : Hp.Eng}:
  match e h:
    case Hp.Eng{+p, +a, +o} h0:
      %h0 : {Hp.Eng{_, a, o} == Hp.Eng{p, a, o} : Hp.Eng}
      {==}

def piece.eq(far: Maybe<&2, Nat>, +g: Hp.Eng, +e: Hp.Eng, h: {Hp.Eng.pages(e) == Pages(far, g) : Nat}) -> {Fa.Eng(far, Piece(far, g, e)) == e : Hp.Eng}:
  match far:
    case None{}:
      {==}
    case Some{+n}:
      eng.eta(n, e, h)

def piece.pages(far: Maybe<&2, Nat>, +g: Hp.Eng, +e: Hp.Eng, h: {Hp.Eng.pages(e) == Pages(far, g) : Nat}) -> {Hp.Eng.pages(Piece(far, g, e)) == Hp.Eng.pages(g) : Nat}:
  match far:
    case None{}:
      h
    case Some{_}:
      {==}

def piece.max(far: Maybe<&2, Nat>, +g: Hp.Eng, +e: Hp.Eng) -> {Hp.Eng.max(Piece(far, g, e)) == Hp.Eng.max(e) : Nat}:
  match far:
    case None{}:
      {==}
    case Some{_}:
      {==}

def engine.like(g: Hp.Eng, h: Hp.Eng, p: {Hp.Eng.pages(h) == Hp.Eng.pages(g) : Nat}, a: {Hp.Eng.max(h) == Hp.Eng.max(g) : Nat}, e: En.Engine(g)) -> En.Engine(h):
  match g h p a e:
    case Hp.Eng{+p1, +a1, _} Hp.Eng{+p2, +a2, _} +e1 +e2 e0:
      %Equal.sym(Nat, p2, p1, e1) : En.Engine(Hp.Eng{_, a2, Nil{}})
      %Equal.sym(Nat, a2, a1, e2) : En.Engine(Hp.Eng{p1, _, Nil{}})
      e0

def ok.like(far: Maybe<&2, Nat>, +g: Hp.Eng, +h: Hp.Eng, +p: {Hp.Eng.pages(h) == Hp.Eng.pages(g) : Nat}, +a: {Hp.Eng.max(h) == Hp.Eng.max(g) : Nat}, o: Fa.Ok(far, g)) -> Fa.Ok(far, h):
  match far:
    case None{}:
      Unit{}
    case Some{+n}:
      (+e, (+l, +t)) = o
      (Equal.trans(Nat, Hp.Eng.pages(h), Hp.Eng.pages(g), Hp.Eng.max(h), p, Equal.trans(Nat, Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.max(h), e, Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), a))),
        ((%Equal.sym(Nat, Hp.Eng.pages(h), Hp.Eng.pages(g), p) : Gc.Le(_, n); l), t))

def pages.like(far: Maybe<&2, Nat>, +g: Hp.Eng, +h: Hp.Eng, p: {Hp.Eng.pages(h) == Hp.Eng.pages(g) : Nat}) -> {Pages(far, h) == Pages(far, g) : Nat}:
  match far:
    case None{}:
      p
    case Some{_}:
      {==}

# the registers but the first one stay
def end.at(r: Gc.Regs, +a: Nat) -> {Gc.Regs.end(Hp.Regs.at(r, a)) == Gc.Regs.end(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# a part of some words
def Words.same(+m: Words(), +n: Words(), +k: Nat, +a: Nat) -> Data:
  {Hp.Mem.words(k, n, a) == Hp.Mem.words(k, m, a) : Words()}

def drop(j: Nat, +k: Nat, +m: Words(), +n: Words(), +a: Nat, h: Words.same(m, n, Nat.add(j, k), a)) -> Words.same(m, n, k, Nat.add(j, a)):
  match j:
    case 0n:
      h
    case 1n+(+i):
      %K.add.succ(i, a) : Words.same(m, n, k, _)
      drop(i, k, m, n, 1n+a, Kp.words.rest(Nat.add(i, k), m, n, a, h))

def con.eq(-v: Nt.Wd, -w: Nt.Wd, -vs: Words(), -ws: Words(), e: {v == w : Nt.Wd}, f: {vs == ws : Words()}) -> {Con{v, vs} == Con{w, ws} : Words()}:
  %e : {Con{v, vs} == Con{_, ws} : Words()}
  %f : {Con{v, vs} == Con{v, _} : Words()}
  {==}

def first(k: Nat, l: Nat, +m: Words(), +n: Words(), +a: Nat, le: Gc.Le(k, l), h: Words.same(m, n, l, a)) -> Words.same(m, n, k, a):
  match k l le h:
    case 0n +l0 _ _:
      {==}
    case 1n+(+i) 0n e _:
      K.ff(Words.same(m, n, 1n+i, a), e)
    case 1n+(+i) 1n+(+j) e +h0:
      con.eq(Nt.Mem.get(n, a), Nt.Mem.get(m, a), Hp.Mem.words(i, n, 1n+a), Hp.Mem.words(i, m, 1n+a), Kp.words.first(1n+j, m, n, a, K.le.of_zero(j), h0), first(i, j, m, n, 1n+a, e, Kp.words.rest(j, m, n, a, h0)))

# the words at w and from 1 + w on
def seen.keep(+ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +new: Spots(), +old: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +kp: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +ws: Words.same(m, n, 960n, w), +y: Gc.Tree, h: Seen(ks, w, x, m, new, old, y)) -> Seen(ks, w, x, n, new2, old2, y):
  (+few, ((+m1, +m2), +sees)) = h
  +c = Gc.Tree.count(y)
  +r1 = {Kp.words.rest(959n, m, n, w, ws) : Words.same(m, n, 959n, 1n+w)}
  (few, ((Equal.trans(Nt.Wd, Nt.Mem.get(n, w), Nt.Mem.get(m, w), Nt.Wd.num{c}, Kp.words.first(960n, m, n, w, {==}, ws), m1),
      Equal.trans(Nt.Wd, Nt.Mem.get(n, Nat.add(959n, w)), Nt.Mem.get(m, Nat.add(959n, w)), Nt.Wd.num{x}, Kp.words.first(1n, m, n, Nat.add(959n, w), {==}, drop(959n, 1n, m, n, w, ws)), m2)),
    Lh.keep.at(y, m, new, old, ks, n, new2, old2, ks, kp, ss, Kp.more.refl(ks), Gc.At.list{1n+w}, first(c, 959n, m, n, 1n+w, K.le.succ(c, 958n, few), r1), sees)))

def asked.piece(far: Maybe<&2, Nat>, g: Hp.Eng, e3: Hp.Eng, a: Ah.Asked(Fa.Eng(far, g), e3)) -> Ah.Drops(Hp.Eng.oks(g), Hp.Eng.oks(Piece(far, g, e3))):
  match far g e3 a:
    case None{} Hp.Eng{_, _, _} Hp.Eng{_, _, _} Tuple{_, Tuple{_, d}}:
      d
    case Some{_} Hp.Eng{_, _, _} Hp.Eng{_, _, _} Tuple{_, Tuple{_, d}}:
      d

# FACT: the heap at the end of a function is a lane, and its watched frames have the same trees
def back(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +dp: Nat, +wb: Nt.Wd, side: Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +m3: Words(), +r3: Gc.Regs, +e3: Hp.Eng, +new3: Spots(), +old3: Spots(),
  live: SsQ.Here.live(Own(q, us, ks, w, m, r, Lg.Most(g), Pages(far, g), dp, wb), Ss.Fix{y, lq, max, st, ps}, Ss.Here{m3, r3, e3, new3, old3}), +room: Gc.Regs.room(r3, 0n), since: NwQ.Since(Own(q, us, ks, w, m, r, Lg.Most(g), Pages(far, g), dp, wb), Ss.Fix{y, lq, max, st, ps}, Ss.Here{m, r, Fa.Eng(far, g), new, old}, Ss.Here{m3, r3, e3, new3, old3})) ->
  Gc.And(Side(lq, y, max, q, us, ks, w, x, far, m3, r3, Piece(far, g, e3), new3, old3, zs), Sh.Stays(ks, m, m3)):
  (+place, (+seen, (_, ((+end, (+eng, +least)), ((+fo, +wi), (+em, (_, (_, +li)))))))) = side
  ((+fit3, ((_, (_, (_, (+at, +em3)))), (_, +pg))), (+fl3, (+sk, _))) = live
  (_, (((+kp, ((+ss, _), +gw)), ((+wm, _), _)), (+aq, _))) = since
  +h = Piece(far, g, e3)
  +pp = {piece.pages(far, g, e3, pg) : {Hp.Eng.pages(h) == Hp.Eng.pages(g) : Nat}}
  +pm = {Equal.trans(Nat, Hp.Eng.max(h), Hp.Eng.max(e3), max, piece.max(far, g, e3), em3) : {Hp.Eng.max(h) == max : Nat}}
  +pa = {Equal.trans(Nat, Hp.Eng.max(h), max, Hp.Eng.max(g), pm, Equal.sym(Nat, Hp.Eng.max(g), max, em)) : {Hp.Eng.max(h) == Hp.Eng.max(g) : Nat}}
  +ws = {wm : Words.same(m, m3, 960n, w)}
  +end3 = {Equal.trans(Nat, Gc.Regs.end(r3), Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Equal.trans(Nat, Gc.Regs.end(r3), Gc.Regs.end(Hp.Regs.at(r, Gc.Regs.hp(r3))), Gc.Regs.end(r), Equal.cong(Gc.Regs, Nat, z => Gc.Regs.end(z), r3, Hp.Regs.at(r, Gc.Regs.hp(r3)), at), end.at(r, Gc.Regs.hp(r3))), end) : {Gc.Regs.end(r3) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  (((%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), pa) : Lc.Place(y, q, lq, ks, us, w, Nat.mul(_, Nt.Page.words())); place),
    (Ah.stand.map(z => Seen(ks, w, x, m, new, old, z), z => Seen(ks, w, x, m3, new3, old3, z), m, m3, zs, gw, +z => s => seen.keep(ks, w, x, m, new, old, m3, new3, old3, kp, ss, ws, z, s), seen),
      (fit3, (((%Equal.sym(Nat, Hp.Eng.pages(h), Hp.Eng.pages(g), pp) : {Gc.Regs.end(r3) == Nat.mul(_, Nt.Page.words()) : Nat}; end3), (engine.like(g, h, pp, pa, eng), (%Equal.sym(Nat, Hp.Eng.pages(h), Hp.Eng.pages(g), pp) : Gc.Le(Rt.Layout.pages(y), _); least))),
        ((ok.like(far, g, h, pp, pa, fo), (%Equal.sym(Nat, Pages(far, h), Pages(far, g), pages.like(far, g, h, pp)) : Ap.Within(ks, 32n, Nat.mul(_, Nt.Page.words())); wi)), (pm, (fl3, (room, limits.at(lq, y, m, r, g, m3, r3, h, Gc.Regs.hp(r3), at, pa, asked.piece(far, g, e3, aq), li))))))))), sk)
