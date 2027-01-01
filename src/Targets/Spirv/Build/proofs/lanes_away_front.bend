# What there is when Work.start begins, for the first lane away
# =============================================================
#
# The pass is at De.Rest, the variables are those of ./lanes_away_middle.bend, and the boards are as before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_begin.bend as Ab
import ./lanes_away_board.bend as Bo
import ./lanes_away_half.bend as Ah
import ./lanes_away_kept.bend as Ak
import ./lanes_away_middle.bend as Am
import ./lanes_away_start.bend as As
import ./lanes_away_words.bend as Aw
import ./lanes_first.bend as Fi
import ./lanes_first_back.bend as Fb
import ./lanes_first_writes.bend as Fa
import ./lanes_home_kept.bend as Hk
import ./lanes_owner_has.bend as Ho
import ./lanes_owner_start.bend as Lo
import ./lanes_owner_work.bend as Ow
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

# The boards, at the start of the pass and behind Kept.code
# ---------------------------------------------------------

def slot.first(+two: Nat, b: Bool, +bs: Mm.Buffers, +us: Mm.Buffers, +x: U32, +sm: Sw.Small(two), +h: Aw.Wrote(two, bs, us), e: Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), x)) -> Bt.Slot.is(us, two, 0n, Bt.Place(b, 0n), x):
  match b:
    case True{}:
      Fb.to.slot(us, two, 114n, 114, x, {==}, Aw.link.on(two, bs, us, 114, x, sm, {==}, h, Fb.from.slot(bs, two, 114n, 114, x, {==}, e)))
    case False{}:
      Fb.to.slot(us, two, 109n, 109, x, {==}, Aw.link.on(two, bs, us, 109, x, sm, {==}, h, Fb.from.slot(bs, two, 109n, 109, x, {==}, e)))

def slot(+two: Nat, l: Nat, +b: Bool, +bs: Mm.Buffers, +us: Mm.Buffers, +x: U32, +sm: Sw.Small(two), +f: Fa.Fit(two), +h6: Gc.Le(1n+l, 64n), +h: Aw.Wrote(two, bs, us), e: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), x)) -> Bt.Slot.is(us, two, l, Bt.Place(b, 0n), x):
  match l:
    case 0n:
      slot.first(two, b, bs, us, x, sm, h, e)
    case 1n+(+k):
      +p = {Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n)) : Nat}
      Equal.trans(Maybe<&2, U32>, Me.Read(us, 0, Bo.Addr(two, 1n+k, p)), Me.Read(bs, 0, Bo.Addr(two, 1n+k, p)), Some{x}, Bo.other(two, 1n+k, p, bs, us, f, K.le.of_zero(k), h6, Fi.link.lt(Bt.Place(b, 0n), two, Bo.place(b)), h), e)

# LEMMA. What they show stays
def shown(xs: Xs(), +l: Nat, +two: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +us: Mm.Buffers, +sm: Sw.Small(two), +f: Fa.Fit(two), +w: Aw.Wrote(two, bs, us), +hl: Gc.Le(Nat.add(List.length(&2, U32, xs), l), 64n), h: Bt.Shown(xs, l, bs, two, b, e)) -> Bt.Shown(xs, l, us, two, b, e):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{+v, Tuple{+a, +c}}, +more}:
      ((v, (slot(two, l, b, bs, us, v, sm, f, K.le.trans(1n+l, 1n+Nat.add(List.length(&2, U32, rest), l), 64n, K.le.right(List.length(&2, U32, rest), l), hl), w, a), c)),
        shown(rest, 1n+l, two, b, e, bs, us, sm, f, w, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, rest), 1n+l), 1n+Nat.add(List.length(&2, U32, rest), l), K.add.succ(List.length(&2, U32, rest), l)) : Gc.Le(_, 64n); hl), more))

def fit(+two: Nat, +bs: Mm.Buffers, h: Hk.Long(two, bs)) -> Fa.Fit(two):
  match h:
    case Tuple{+n, Tuple{_, Tuple{_, +c}}}:
      Nu.fits.le(Nm.n32(), Nat.mul(64n, Sl.Slice.size(two)), U32.to_nat(n), K.le.trans(Nat.mul(64n, Sl.Slice.size(two)), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(n), K.le.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), c), Nt.to.fits(n))

# The front
# ---------

# what was known at the start of the pass. ea: whether frames are pushed in time. xs: what the boards show. ep: the epoch. w: the lane's own board in the bank that it reads
def Was(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +ea: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32) -> Data:
  Gc.And(Gc.And(Gc.And(Le.Enough(vs), L.Room(vs)), Gc.And(L.Has.all(Am.Stay(two, b, pk, k, 0, ea), vs), Gc.And(L.Has.all([L.Known{Ma.Run(), 1}, L.Known{G.Mode(), G.Mode.many()}, L.Known{G.Wish(), 0}, L.Known{G.Piece(), Pt.Piece.of(cl)}], vs), Bt.Vars.has(vs, G.Fc(), Gr.U(f))))),
    Gc.And(Gc.And(Sw.Small(two), Fa.Fit(two)), Gc.And(Gc.And(Gc.Le(List.length(&2, U32, xs), 64n), Gc.And(Bt.Board.read(vs, xs), Bt.Shown(xs, 0n, bs, two, b, ep))), Gc.And(Bt.Slot.is(bs, two, 0n, 47n, ep), Bt.Slot.is(bs, two, 0n, Bt.Place(b, 0n), w)))))

def Front(+two: Nat, +b: Bool, +pk: U32, +pc: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32, +e: Lo.End, +kk: Nat, +cs: Mm.Buffers, +q: Bool, +fr: U32, +ws: Xs()) -> Data:
  Gc.And(Gc.And({Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == T.Code(De.Rest(), 0, ws, cs) : Maybe<&2, Me.St>}, Gc.And(Gc.And({Am.Many(e) == True{} : Bool}, Am.Modes(e, q)), Ak.Near(e, kk, two, bs, cs))),
    Gc.And(Gc.And(Am.Ready(two, b, pk, k, 0, ea, rv, q, fr, pc, ws), Gc.And(Le.Enough(ws), Bt.Vars.has(ws, G.Fc(), Gr.U(f)))), Gc.And(Gc.And(Bt.Board.read(ws, xs), Bt.Shown(xs, 0n, cs, two, b, ep)), Gc.And(Bt.Slot.is(cs, two, 0n, 47n, ep), Bt.Slot.is(cs, two, 0n, Bt.Place(b, 0n), w)))))

def Fronts(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32) -> Data:
  Hp.Ex(Lo.End, e => Hp.Ex(Nat, kk => Hp.Ex(Mm.Buffers, cs => Hp.Ex(Bool, q => Hp.Ex(U32, fr => Hp.Ex(Xs(), ws => Front(two, b, pk, Pt.Piece.of(cl), k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws)))))))

def front.at(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32, +e: Lo.End, +kk: Nat, +cs: Mm.Buffers, +fr: U32, +en: {Am.Many(e) == True{} : Bool}, +run: {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == T.Code(De.Rest(), 0, Am.At(e, two, vs, k, fr, rv), cs) : Maybe<&2, Me.St>}, +n: Ak.Near(e, kk, two, bs, cs), c: Ow.Clear(e, two, b), m: Hp.Ex(Bool, q => Am.Modes(e, q)),
    h: Was(two, b, pk, cl, k, f, ea, vs, bs, xs, ep, w)) -> Fronts(two, b, pk, cl, k, f, ea, rv, vs, bs, xs, ep, w):
  match c m h:
    case Tuple{+c0, Tuple{+c1, +c2}} Tuple{+q, +kd} Tuple{Tuple{Tuple{+eh, +r}, Tuple{+st, Tuple{+la, +hf}}}, Tuple{Tuple{+sm, +ft}, Tuple{Tuple{+len, Tuple{+br, +sh}}, Tuple{+se, +so}}}}:
      +ws = Am.At(e, two, vs, k, fr, rv)
      (e, (kk, (cs, (q, (fr, (ws, ((run, ((en, kd), n)), ((Am.here(e, two, b, pk, k, 0, ea, rv, q, fr, Pt.Piece.of(cl), vs, r, en, kd, st, la), (Ah.enough(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, rv), Ah.enough(Am.Before(k, fr, rv), vs, eh)), Ah.offered(e, two, k, fr, rv, Gr.U(f), vs, r, hf))),
        ((Ah.read(e, two, k, fr, rv, xs, vs, r, br), Fa.shown(xs, 0n, kk, two, Lo.End.words(e), bs, cs, b, ep, sm, ft, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, xs), 0n), List.length(&2, U32, xs), K.add.zero(List.length(&2, U32, xs))) : Gc.Le(_, 64n); len), c0, Ow.place.near(b), Ow.place.has(b, two), c1, n, sh)),
          (Ow.slot(e, kk, two, bs, cs, b, sm, ft, n, 47n, {==}, {==}, c0, c2, ep, se), Ow.slot(e, kk, two, bs, cs, b, sm, ft, n, Bt.Place(b, 0n), Ow.place.near(b), Ow.place.has(b, two), c0, c1, w, so)))))))))))

# LEMMA
def front(+two: Nat, +wd: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +rd: U32, +ea: U32, +vs: Xs(), +bs: Mm.Buffers, +sn: List<&2, D.Seen>, +xs: Xs(), +ep: U32, +w: U32, +h: Was(two, b, pk, cl, k, f, ea, vs, bs, xs, ep, w), g: Ab.Begun(two, wd, b, pk, cl, k, f, rd, vs, bs, sn)) -> Fronts(two, b, pk, cl, k, f, ea, D.Readies(8n, 0n, sn, Gr.U(f), rd), vs, bs, xs, ep, w):
  match g:
    case Tuple{+v, Tuple{+fr, Tuple{+e, Tuple{+kk, Tuple{+cs, Tuple{+run, Tuple{Tuple{_, +n}, Tuple{_, +sy}}}}}}}}:
      +rv = D.Readies(8n, 0n, sn, Gr.U(f), rd)
      +en = {Am.many(e, 0, As.Met(vs, k, fr, sn, f, rd), two, bs, cs, Ho.V(vs, G.T2()), Ho.V(vs, G.U0()), Ho.V(vs, G.FL()), Ho.V(vs, G.FH()), sy) : {Am.Many(e) == True{} : Bool}}
      front.at(two, b, pk, cl, k, f, ea, rv, vs, bs, xs, ep, w, e, kk, cs, fr, en, run, n, Ow.clear(e, two, b), Am.modes(e, en), h)
