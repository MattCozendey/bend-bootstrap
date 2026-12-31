# The words before the cells of a lane
# ====================================
#
# Rt.strict puts fields into the words 8 to 23 (Rt.Strict.fields). No cell of one program is there, as the first place of the nursery is past them (Gc.Layout.fine). For a lane, its nursery and the cells that it sees must
# be past them too. Deep is an Own that says so. LEMMAs: low (hp is past them), put (a write there changes nothing that the lane holds).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_spec.bend as Sp
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_write.bend as Wr
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/lane_regs.bend as R
import ../../../Runtime/proofs/lane_room.bend as Lm
import ../../../Runtime/proofs/lane_reserve.bend as Rv
import ../../../Runtime/proofs/lane_collect.bend as Lc
import ../../../Runtime/proofs/lane_heap.bend as Lh
import ../../../Runtime/proofs/lane_own.bend as Lo
import ../../../Runtime/proofs/lane_shown.bend as Sh
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../strict_fields.bend as Sf
import ../turn_spec.bend as Ts
import ../../../Runtime/proofs/lane_marked.bend as Mk

def Spots() -> Data:
  List<&2, Sp.Spot>

# each spot starts past these words
def Past(ps: Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, _}, rest}:
      Sp.And(Sp.Le(Nu.n24(), a), Past(rest))

# when the frame that is known by its word is the bottom one, it is that of a turn
def Is.deep(o: Ow.Own) -> Data:
  match o:
    case Ow.Own.all{}:
      Unit
    case Ow.Own.lane{+q, +ks, _, _, _, _, +ts, _, +dp, +wb}:
      Sp.And(Sp.Le(Nu.n24(), Lm.Start(q)), Sp.And(Past(ks), Sp.And(Past(ts), Mk.If(Nat.is_eq(dp, 0n), Ts.Turn.frame(), wb))))

def Deep() -> Data:
  Hp.Ex(Ow.Own, o => Is.deep(o))

def own(d: Deep()) -> Ow.Own:
  (o, _) = d
  o

# hp
# --

def lane.old(+y: Rt.Layout, +p: R.Places, +low: Sp.Le(Nu.n24(), Lm.Start(p)), +be: Rv.Before(y, p), +s: Sp.Le(Lm.Start(p), Nat.add(Rt.Layout.spare(y), Lm.Lim(p)))) -> Sp.Le(Nu.n24(), Lm.Old(p)):
  K.le.trans(Nu.n24(), Lm.Start(p), Lm.Old(p), low, K.le.trans(Lm.Start(p), Nat.add(Rt.Layout.spare(y), Lm.Lim(p)), Lm.Old(p), s, be))

def lane.low(+y: Rt.Layout, +p: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), +low: Sp.Le(Nu.n24(), Lm.Start(p)), +be: Rv.Before(y, p), f: Lc.Fits(y, p, r, new, old)) -> Sp.Le(Nu.n24(), Sp.Regs.hp(r)):
  match r f:
    case Sp.Regs{+hp, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{fn, _}}}:
      K.le.trans(Nu.n24(), Lm.Start(p), hp, low, Wr.fit.le(new, Lm.Start(p), hp, fn))
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{s, Tuple{_, Tuple{_, Tuple{fo, _}}}}}}:
      K.le.trans(Nu.n24(), Lm.Old(p), hp, lane.old(y, p, low, be, s), Wr.old.le(from, to, old, Lm.Old(p), hp, fo))

# LEMMA low
def low.at(o: Ow.Own, d: Is.deep(o), +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Ow.Live(o, y, q, max, r, g, new, old)) -> Sp.Le(Nu.n24(), Sp.Regs.hp(r)):
  match o d live:
    case Ow.Own.all{} _ lv:
      Sf.hp.low(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, lv))
    case Ow.Own.lane{+p, _, _, _, _, _, _, _, _, _} Tuple{+low, _} Tuple{+f, Tuple{Tuple{Tuple{Tuple{_, Tuple{+be, _}}, _}, _}, _}}:
      lane.low(y, p, r, new, old, low, be, f)

def low(d: Deep(), +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), live: Ow.Live(own(d), y, q, max, r, g, new, old)) -> Sp.Le(Nu.n24(), Sp.Regs.hp(r)):
  match d live:
    case Tuple{+o, +h} +lv:
      low.at(o, h, y, fine, q, max, r, g, new, old, lv)

# A write
# -------

def past.apart(ps: Spots(), +b: Nat, +le: Sp.Le(1n+b, Nu.n24()), h: Past(ps)) -> Hp.Spots.apart(ps, b, 1n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, _}, rest} Tuple{l, t}:
      (Inl{K.le.trans(1n+b, Nu.n24(), a, le, l)}, past.apart(rest, b, le, t))

def lane.cells(+y: Rt.Layout, +p: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), +low: Sp.Le(Nu.n24(), Lm.Start(p)), +be: Rv.Before(y, p), +b: Nat, +le: Sp.Le(1n+b, Nu.n24()), f: Lc.Fits(y, p, r, new, old)) ->
  Sp.And(Hp.Spots.apart(new, b, 1n), Hp.Spots.apart(old, b, 1n)):
  match r f:
    case Sp.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{+fn, Tuple{m, Tuple{fo, _}}}}}:
      +s = K.le.trans(1n+b, Nu.n24(), Lm.Start(p), le, low)
      (Hp.apart.below(new, Lm.Start(p), hp, fn, b, 1n, s), Wr.old.below(from, to, old, Lm.Old(p), top, fo, b, 1n,
        K.le.trans(1n+b, Nu.n24(), Lm.Old(p), le, lane.old(y, p, low, be, K.le.trans(Lm.Start(p), hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(p)), Wr.fit.le(new, Lm.Start(p), hp, fn), m)))))
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{s, Tuple{_, Tuple{e, Tuple{fo, _}}}}}}:
      ((%Equal.sym(Spots(), new, Nil{}, e) : Hp.Spots.apart(_, b, 1n); Unit{} : Hp.Spots.apart(new, b, 1n)), Wr.old.below(from, to, old, Lm.Old(p), hp, fo, b, 1n, K.le.trans(1n+b, Nu.n24(), Lm.Old(p), le, lane.old(y, p, low, be, s))))

def put.all(+m: Ow.Words(), +new: Spots(), +old: Spots(), +v: Nt.Wd, +b: Nat, four: Sp.Le(4n, b), h: Sp.And(Hp.Spots.apart(new, b, 1n), Hp.Spots.apart(old, b, 1n))) -> Ah.Keeps(m, new, old, Nt.Mem.put([v], m, b), new, old):
  (n, o) = h
  Ah.put(m, new, old, [v], b, four, n, o)

def put.lane(+m: Ow.Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +v: Nt.Wd, +b: Nat, four: Sp.Le(4n, b), h: Sp.And(Hp.Spots.apart(new, b, 1n), Hp.Spots.apart(old, b, 1n)), s: Hp.Spots.apart(ks, b, 1n)) -> Lo.Keeps(m, new, old, ks, Nt.Mem.put([v], m, b), new, old):
  (n, o) = h
  Lo.put(m, new, old, ks, [v], b, four, n, o, s)

# the cells that the lane sees, and the other places
def both(-m: Ow.Words(), -new: Spots(), -old: Spots(), -ks: Spots(), -ts: Spots(), -n: Ow.Words(), h: Lo.Keeps(m, new, old, ks, n, new, old), g: Lo.Keeps(m, new, old, ts, n, new, old)) -> Sp.And(Lo.Keeps(m, new, old, ks, n, new, old), Sh.Stays(ts, m, n)):
  (_, (s, _)) = g
  (h, s)

def put.at(o: Ow.Own, d: Is.deep(o), +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Ow.Live(o, y, q, max, r, g, new, old), +m: Ow.Words(), +v: Nt.Wd, +b: Nat, +four: Sp.Le(4n, b), +le: Sp.Le(1n+b, Nu.n24())) ->
  Ow.Keeps(o, m, new, old, Nt.Mem.put([v], m, b), new, old):
  match o d live:
    case Ow.Own.all{} _ lv:
      put.all(m, new, old, v, b, four, Sf.cells.low(y, fine, r, new, old, b, le, Wr.live.fit(y, q, max, r, g, new, old, lv)))
    case Ow.Own.lane{+p, +ks, _, _, _, _, +ts, _, _, _} Tuple{+low, Tuple{+hk, Tuple{+ht, _}}} Tuple{+f, Tuple{Tuple{Tuple{Tuple{_, Tuple{+be, _}}, _}, _}, _}}:
      both(m, new, old, ks, ts, Nt.Mem.put([v], m, b), put.lane(m, new, old, ks, v, b, four, lane.cells(y, p, r, new, old, low, be, b, le, f), past.apart(ks, b, le, hk)), put.lane(m, new, old, ts, v, b, four, lane.cells(y, p, r, new, old, low, be, b, le, f), past.apart(ts, b, le, ht)))

# LEMMA put
def put(d: Deep(), +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), live: Ow.Live(own(d), y, q, max, r, g, new, old), +m: Ow.Words(), +v: Nt.Wd, +b: Nat, +four: Sp.Le(4n, b), +le: Sp.Le(1n+b, Nu.n24())) ->
  Ow.Keeps(own(d), m, new, old, Nt.Mem.put([v], m, b), new, old):
  match d live:
    case Tuple{+o, +h} +lv:
      put.at(o, h, y, fine, q, max, r, g, new, old, lv, m, v, b, four, le)

# LEMMA: arr_hold.bend, load.at
def load.at(+o: Ow.Own, xs: Sp.Tree, +m: Ow.Words(), +new: Spots(), +old: Spots(), +a: Nat, h: Ow.Holds.list(o, xs, m, new, old, a), i: Nat, +x: Sp.Tree, at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Ow.Holds(o, x, m, new, old, Nt.Mem.get(m, Nat.add(i, a))):
  match xs h i at:
    case Sp.Tree.con{+x1, +rest} Tuple{p, _} 0n e:
      %K.some.inj(Sp.Tree, x1, x, e) : Ow.Holds(o, _, m, new, old, Nt.Mem.get(m, a))
      p
    case Sp.Tree.con{+x1, +rest} Tuple{_, q} 1n+(+p) e:
      %K.add.succ(p, a) : Ow.Holds(o, x, m, new, old, Nt.Mem.get(m, _))
      load.at(o, rest, m, new, old, 1n+a, q, p, x, e)
    case Sp.Tree.nil{} _ +i0 e:
      Ah.item.not(Ow.Holds(o, x, m, new, old, Nt.Mem.get(m, Nat.add(i0, a))), x, e)
    case Sp.Tree.leaf{_} h0 +i _:
      Empty.absurd(Ow.Holds(o, x, m, new, old, Nt.Mem.get(m, Nat.add(i, a))), h0)
    case Sp.Tree.cell{_, _, _} h0 +i _:
      Empty.absurd(Ow.Holds(o, x, m, new, old, Nt.Mem.get(m, Nat.add(i, a))), h0)

# arr_hold.bend, Input.is, when there is memory
def Input.is(+o: Ow.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +x: Sp.Tree, +bs: List<&2, Word(8n)>, +a: Nat, e: Hp.Turned) -> Data:
  match e:
    case Hp.Turned.goes{ws, +m, +r, +g, +new, +old}:
      +b = List.length(&2, Word(8n), bs)
      Sp.And(Ow.Live(o, y, q, max, r, g, new, old), Sp.And(Ow.Holds(o, x, m, new, old, Sp.Regs.next(r)), Sp.And({ws == [Nt.Wd.adr{a}] : List<&2, Nt.Wd>},
        Sp.And({Hp.Mem.words(Nt.Byte.words(b), m, a) == Nt.Bytes.words(bs) : List<&2, Nt.Wd>}, Sp.And(Sp.Regs.room(r, Nat.add(b, b)), Sp.And(Sp.Le(Nat.add(Nt.Byte.words(b), a), Sp.Regs.hp(r)), Sp.And(Ow.Flats(o, m, max), Sp.Le(4n, a))))))))
    case Hp.Turned.full{_}:
      Empty
