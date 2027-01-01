# A run in the memory of a lane that stays in its places
# =====================================================
#
# These are the runs of ../../Native/impl.bend with one difference: a load has no word, and a store or a new cell is wrong, outside of the places of the lane. For a program (Own.all) every place is one of its own.
# So a run here that has a result is the same run there, and each word that it loads, stores or makes is in one of these places. They are said by the address alone:
#
#   LOADS (Ok)       the lane's own words, the shown cells ks, the bottom frame; never the word 0
#   STORES (Put.ok)  the lane's own words, and no shown cell; the word 0, where an end with no memory leaves the result of the turn
#
# The lane's own words (Mine) begin where its nursery does, and none is in the places ts: those are apart from the nursery with its spare words and from the old space (Kept of own_heap.bend). So ts can have
# the list of watched frames, the words of a checkpoint, and what lies between the nursery and the old space.
#
# LEMMAS load, store, cell, room: what own_heap.bend says of a load, a store and a new cell holds for these too.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Native/proofs/checked.bend as Ck
import ../../Native/proofs/checked_same.bend as Cs
import ../../Native/proofs/checked_more.bend as Mo
import ../../Native/proofs/leg.bend as Lg
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_locals.bend as Ll
import ./arr_hold.bend as Ah
import ./arr_spec.bend as A
import ./gc_write.bend as Wr
import ./gc_new.bend as Hn
import ./gc_sim.bend as Cm
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_reserve.bend as Rv
import ./lane_collect.bend as Lc
import ./lane_heap.bend as Lh
import ./lane_own.bend as Lo
import ./own_heap.bend as Ow
import ./lane_marked_own.bend as Mw
import ../../Select/impl.bend as Sl
import ./gc_lin.bend as L

def Words() -> Data:
  List<&2, Nt.Wd>

# The places
# ----------

def Spans.of(ps: Ow.Spots()) -> Ck.Spans():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Sp.Spot{a, n}, rest}:
      Con{Ck.Span{a, n}, Spans.of(rest)}

def In(+ps: Ow.Spots(), +x: Nat) -> Bool:
  Ck.In(Spans.of(ps), x)

# the bottom frame and the shown cells
def Shown(+ks: Ow.Spots()) -> Ow.Spots():
  Con{Sp.Spot{Rt.Bottom.frame(), 2n}, ks}

def Mine(+q: R.Places, +ts: Ow.Spots(), +x: Nat) -> Bool:
  Nat.is_le(Lm.Start(q), x) && Bool.not(In(ts, x))

# the words that the lane touches in no way, if it does not see them all the same: from the word 1 to its nursery, and ts. The word 0 is the result of a turn, and a turn with no memory left stores it
def Off(+q: R.Places, +ts: Ow.Spots()) -> Ck.Spans():
  Con{Ck.Span{1n, Nat.sub(Lm.Start(q), 1n)}, Spans.of(ts)}

# THE RULE OF A LANE. For a program everything is allowed
def rule(o: Ow.Own) -> Ck.Rule:
  match o:
    case Ow.Own.all{}:
      Ck.Rule.all()
    case Ow.Own.lane{+q, +ks, _, _, _, _, +ts, _, _, _}:
      Ck.Rule{0n, Spans.of(Shown(ks)), Off(q, ts), Spans.of(ks), None{}, True{}}

# the lane may load the word x
def Ok(+o: Ow.Own, +x: Nat) -> Bool:
  Ck.Ok(rule(o), x)

# the lane may store the word x
def Put.ok(+o: Ow.Own, +x: Nat) -> Bool:
  Ck.Put.ok(rule(o), x)

# n words from a on
def Puts.ok(+o: Ow.Own, +a: Nat, +n: Nat) -> Bool:
  Ck.Puts.ok(rule(o), a, n)

def Adr(+w: Nt.Wd, +i: Nat) -> Nat:
  Ck.Adr(w, i)

def State.next(+s: Nt.State) -> Nat:
  Ck.State.next(s)

# The runs of the rule
# --------------------

def State.exp(+own9: Ow.Own, s: Nt.State, e: Nt.Exp, ls: List<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Ck.State.exp(rule(own9), s, e, ls)

def State.exps(+own9: Ow.Own, s: Nt.State, es: List<&2, Nt.Exp>, ls: List<&2, Nt.Wd>) -> Maybe<&2, List<&2, Nt.Wd>>:
  Ck.State.exps(rule(own9), s, es, ls)

def State.test(+own9: Ow.Own, +s: Nt.State, o: Nt.Test, x: Nt.Exp, y: Nt.Exp, +ls: List<&2, Nt.Wd>) -> Maybe<&2, Bool>:
  Ck.State.test(rule(own9), s, o, x, y, ls)

def Exp.run(+own9: Ow.Own, e: Nt.Exp, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.run(rule(own9), e, ls, m, gs, pages)

def Exp.runs(+own9: Ow.Own, es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat) -> Maybe<&2, List<&2, Nt.Wd>>:
  Ck.Exp.runs(rule(own9), es, ls, m, gs, pages)

def Exp.load.run(+own9: Ow.Own, m: List<&2, Nt.Wd>, pages: Nat, w: Maybe<&2, Nt.Wd>, i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.load.run(rule(own9), m, pages, w, i)

def Exp.field.run(+own9: Ow.Own, m: List<&2, Nt.Wd>, pages: Nat, k: List<&2, Word(8n)>, w: Maybe<&2, Nt.Wd>, +i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.field.run(rule(own9), m, pages, k, w, i)

def Exp.field.if(+own9: Ow.Own, ok: Bool, m: List<&2, Nt.Wd>, pages: Nat, w: Nt.Wd, i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.field.if(rule(own9), ok, m, pages, w, i)

def Exp.byte.run(+own9: Ow.Own, m: List<&2, Nt.Wd>, pages: Nat, a: Maybe<&2, Nt.Wd>, x: Maybe<&2, Nt.Wd>) -> Maybe<&2, Nt.Wd>:
  Ck.Exp.byte.run(rule(own9), m, pages, a, x)

def Mem.load(+own9: Ow.Own, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat) -> Maybe<&2, Nt.Wd>:
  Ck.Mem.load(rule(own9), m, pages, w, i)

def Mem.byte(+own9: Ow.Own, m: List<&2, Nt.Wd>, pages: Nat, p: Nt.Place) -> Maybe<&2, Nt.Wd>:
  Ck.Mem.byte(rule(own9), m, pages, p)

def Ins.run(+own9: Ow.Own, n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Ck.Ins.run(rule(own9), n, c, ls, s, fs)

# a call of f, of the code b, also one that comes to a mark
def Go(+own9: Ow.Own, +p: Nat, +f: Nt.Fn, +b: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Ck.Call.run(rule(own9), f, ws, s, Nt.Ins.run(p, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(rule(own9), p, b, ws2, s0, fs))

def State.store(+own9: Ow.Own, +s: Nt.State, +a: Nat, +w: Nt.Wd) -> Maybe<&2, Nt.State>:
  Ck.State.store(rule(own9), s, a, w)

def State.put(+own9: Ow.Own, +s: Nt.State, p: Nt.Place, b: Word(8n)) -> Maybe<&2, Nt.State>:
  Ck.State.put(rule(own9), s, p, b)

def State.put.of(+own9: Ow.Own, w: Maybe<&2, Nt.Wd>, +s: Nt.State, +a: Nat) -> Maybe<&2, Nt.State>:
  Ck.State.put.of(rule(own9), w, s, a)

def State.cell(+own9: Ow.Own, +s: Nt.State, +t: Nt.Cell, +ws: Words()) -> Nt.Made:
  Ck.State.cell(rule(own9), s, t, ws)

# leg.bend, run
def Leg.run(+own9: Ow.Own, n: Nat, c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Cs.Run(rule(own9), n, c, ls, s, fs)

# FACT: a run in the places of the lane that is not wrong is the run
def leg.same(+own9: Ow.Own, +n: Nat, +c: Nt.Ins, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Cs.Sub(Leg.run(own9, n, c, ls, s, fs), Lg.run(n, c, ls, s, fs)):
  Cs.leg(rule(own9), n, c, ls, s, fs)

# arr_row.bend, State.at
def State.at(+own9: Ow.Own, s: Nt.State, +a: Nat) -> Maybe<&2, Nt.Wd>:
  match s:
    case Nt.State{+m, _, +pages, _, _}:
      Mem.load(own9, m, pages, Nt.Wd.adr{a}, 0n)

# A cell that the lane sees
# -------------------------

def or.l(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({(False{} || b) == True{} : Bool}, h)

def or.r(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.two(a: Bool, +b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {(a && b) == True{} : Bool}:
  match a:
    case True{}:
      g
    case False{}:
      K.ff({(False{} && b) == True{} : Bool}, h)

def from(+a: Nat, +i: Nat) -> Sp.Le(a, Nat.add(i, a)):
  L.lin([a, i], L.V{0n}, L.P{L.V{1n}, L.V{0n}}, [], Unit{}, {==})

def up(+a: Nat, +i: Nat, +k: Nat, lt: Sp.Le(i, k)) -> Sp.Le(Nat.add(i, a), Nat.add(k, a)):
  L.lin([a, i, k], L.P{L.V{1n}, L.V{0n}}, L.P{L.V{2n}, L.V{0n}}, [L.F{L.V{1n}, L.V{2n}}], (lt, Unit{}), {==})

def under(+a: Nat, +k: Nat, +i: Nat, lt: Sp.Le(1n+i, k)) -> {Nat.is_lt(Nat.add(i, a), Nat.add(k, a)) == True{} : Bool}:
  K.le.lt(Nat.add(i, a), Nat.add(k, a), up(a, 1n+i, k, lt))

def and.false(a: Bool) -> {(a && False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def and.fst(a: Bool, +b: Bool, h: {(a && b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def le.no(x: Nat, b: Nat, h: Sp.Le(1n+x, b)) -> {Nat.is_le(b, x) == False{} : Bool}:
  match x b h:
    case _ 0n h0:
      K.ff({Nat.is_le(0n, 0n) == False{} : Bool}, h0)
    case 0n 1n+_ _:
      {==}
    case 1n+p 1n+q h0:
      le.no(p, q, h0)

def lt.no(x: Nat, e: Nat, h: Sp.Le(e, x)) -> {Nat.is_lt(x, e) == False{} : Bool}:
  match x e h:
    case 0n 0n _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 0n 1n+_ h0:
      K.ff({Nat.is_lt(0n, 1n) == False{} : Bool}, h0)
    case 1n+p 1n+q h0:
      lt.no(p, q, h0)

def side(+a: Nat, +n: Nat, +i: Nat, +b: Nat, +k: Nat, +lt: Sp.Le(1n+i, n), h: Sp.Alt(Sp.Le(Nat.add(n, a), b), Sp.Le(Nat.add(k, b), a))) -> Sp.Alt(Sp.Le(1n+Nat.add(i, a), b), Sp.Le(Nat.add(k, b), Nat.add(i, a))):
  match h:
    case Inl{l}:
      Inl{K.le.trans(1n+Nat.add(i, a), Nat.add(n, a), b, up(a, 1n+i, n, lt), l)}
    case Inr{l}:
      Inr{K.le.trans(Nat.add(k, b), a, Nat.add(i, a), l, from(a, i))}

def fifth(-A: Data, -B: Data, -C: Data, -D: Data, -E: Data, h: Sp.And(A, Sp.And(B, Sp.And(C, Sp.And(D, E))))) -> E:
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (_, e) = h3
  e

def last(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ens: Nat, +r: Sp.Regs, +new: Ow.Spots(), +old: Ow.Spots(), +ap: Lh.Apart(y, q, ks, ens), +le: Sp.Le(Sp.Regs.end(r), ens), +f: Lc.Fits(y, q, r, new, old), +n: Nat, +room: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Hp.Spots.apart(ks, Sp.Regs.hp(r), n):
  fifth(Sp.Le(4n, Sp.Regs.hp(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Hp.Spots.apart(new, Sp.Regs.hp(r), n), Hp.Spots.apart(old, Sp.Regs.hp(r), n), Hp.Spots.apart(ks, Sp.Regs.hp(r), n), Lh.free(y, q, r, new, old, ks, ens, ap, le, f, n, room))

def at.hp(r: Sp.Regs, +a: Nat) -> {Sp.Regs.hp(Hp.Regs.at(r, a)) == a : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def at.most(+y: Rt.Layout, r: Sp.Regs, +a: Nat) -> {Hp.Regs.most(y, Hp.Regs.at(r, a)) == Hp.Regs.most(y, r) : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# the word i of the k words from a on is one of them
def inner(+a: Nat, +k: Nat, +i: Nat, +lt: Sp.Le(1n+i, k)) -> {(Nat.is_le(a, Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(k, a))) == True{} : Bool}:
  and.two(Nat.is_le(a, Nat.add(i, a)), Nat.is_lt(Nat.add(i, a), Nat.add(k, a)), from(a, i), under(a, k, i, lt))

def in.has(ps: Ow.Spots(), +a: Nat, +k: Nat, +i: Nat, +lt: Sp.Le(1n+i, k), h: Sp.Spots.has(ps, a, k)) -> {In(ps, Nat.add(i, a)) == True{} : Bool}:
  match ps h:
    case Nil{} z:
      Empty.absurd({In(Nil{}, Nat.add(i, a)) == True{} : Bool}, z)
    case Con{Sp.Spot{+b, +n}, +rest} Inl{Tuple{+eb, +en}}:
      %Equal.sym(Nat, b, a, eb) : {((Nat.is_le(_, Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(n, _))) || In(rest, Nat.add(i, a))) == True{} : Bool}
      %Equal.sym(Nat, n, k, en) : {((Nat.is_le(a, Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(_, a))) || In(rest, Nat.add(i, a))) == True{} : Bool}
      or.l(Nat.is_le(a, Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(k, a)), In(rest, Nat.add(i, a)), inner(a, k, i, lt))
    case Con{Sp.Spot{+b, +n}, +rest} Inr{g}:
      or.r(Nat.is_le(b, Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(n, b)), In(rest, Nat.add(i, a)), in.has(rest, a, k, i, lt, g))

def fit.from(ps: Ow.Spots(), +lo: Nat, +hi: Nat, h: Sp.Spots.fit(ps, lo, hi), +a: Nat, +k: Nat, g: Sp.Spots.has(ps, a, k)) -> Sp.Le(lo, a):
  match ps h g:
    case Nil{} _ z:
      Empty.absurd(Sp.Le(lo, a), z)
    case Con{Sp.Spot{+b, _}, +rest} Tuple{_, Tuple{_, f}} Inl{Tuple{+eb, _}}:
      %eb : Sp.Le(lo, _)
      Wr.fit.le(rest, lo, b, f)
    case Con{Sp.Spot{+b, _}, +rest} Tuple{_, Tuple{_, f}} Inr{g0}:
      fit.from(rest, lo, b, f, a, k, g0)

def not.true(b: Bool, h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      K.ft({Bool.not(True{}) == True{} : Bool}, h)
    case False{}:
      {==}

def or.no(a: Bool, +b: Bool, h: {a == False{} : Bool}, g: {b == False{} : Bool}) -> {(a || b) == False{} : Bool}:
  match a:
    case True{}:
      K.ft({(True{} || b) == False{} : Bool}, h)
    case False{}:
      g

# x is before b, or not before its end
def out(+b: Nat, +n: Nat, +x: Nat, h: Sp.Alt(Sp.Le(1n+x, b), Sp.Le(Nat.add(n, b), x))) -> {(Nat.is_le(b, x) && Nat.is_lt(x, Nat.add(n, b))) == False{} : Bool}:
  match h:
    case Inl{+l}:
      %Equal.sym(Bool, Nat.is_le(b, x), False{}, le.no(x, b, l)) : {(_ && Nat.is_lt(x, Nat.add(n, b))) == False{} : Bool}
      {==}
    case Inr{+l}:
      %Equal.sym(Bool, Nat.is_lt(x, Nat.add(n, b)), False{}, lt.no(x, Nat.add(n, b), l)) : {(Nat.is_le(b, x) && _) == False{} : Bool}
      and.false(Nat.is_le(b, x))

# a word of n words that are apart from ps
def apart.in(ps: Ow.Spots(), +a: Nat, +n: Nat, +i: Nat, +lt: Sp.Le(1n+i, n), h: Hp.Spots.apart(ps, a, n)) -> {In(ps, Nat.add(i, a)) == False{} : Bool}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{x, t}:
      or.no(Nat.is_le(b, Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(k, b)), In(rest, Nat.add(i, a)), out(b, k, Nat.add(i, a), side(a, n, i, b, k, lt, x)), apart.in(rest, a, n, i, lt, t))

def Free(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +a: Nat, +n: Nat) -> Data:
  Sp.And(Sp.Le(Lm.Start(q), a), Sp.And(Hp.Spots.apart(ts, a, n), Hp.Spots.apart(ks, a, n)))

def mine(+q: R.Places, +ts: Ow.Spots(), +a: Nat, +n: Nat, +i: Nat, +lt: Sp.Le(1n+i, n), s: Sp.Le(Lm.Start(q), a), h: Hp.Spots.apart(ts, a, n)) -> {Mine(q, ts, Nat.add(i, a)) == True{} : Bool}:
  and.two(Nat.is_le(Lm.Start(q), Nat.add(i, a)), Bool.not(In(ts, Nat.add(i, a))), K.le.trans(Lm.Start(q), a, Nat.add(i, a), s, from(a, i)), not.true(In(ts, Nat.add(i, a)), apart.in(ts, a, n, i, lt, h)))

def free.put(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +a: Nat, +n: Nat, +i: Nat, +lt: Sp.Le(1n+i, n), h: Free(q, ks, ts, a, n)) -> {(Nat.is_le(Lm.Start(q), Nat.add(i, a)) && (Bool.not(In(ts, Nat.add(i, a))) && Bool.not(In(ks, Nat.add(i, a))))) == True{} : Bool}:
  match h:
    case Tuple{s, Tuple{t, k}}:
      and.two(Nat.is_le(Lm.Start(q), Nat.add(i, a)), Bool.not(In(ts, Nat.add(i, a))) && Bool.not(In(ks, Nat.add(i, a))), K.le.trans(Lm.Start(q), a, Nat.add(i, a), s, from(a, i)),
        and.two(Bool.not(In(ts, Nat.add(i, a))), Bool.not(In(ks, Nat.add(i, a))), not.true(In(ts, Nat.add(i, a)), apart.in(ts, a, n, i, lt, t)), not.true(In(ks, Nat.add(i, a)), apart.in(ks, a, n, i, lt, k))))

# The words of a cell of the lane, and the free ones
# --------------------------------------------------

def start.old(+y: Rt.Layout, +q: R.Places, +be: Rv.Before(y, q), +s: Sp.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)))) -> Sp.Le(Lm.Start(q), Lm.Old(q)):
  K.le.trans(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), s, be)

# where the nursery begins is before where it ends
def start.lim(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, new: Ow.Spots(), +old: Ow.Spots(), fit: Lc.Fits(y, q, r, new, old)) -> Sp.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))):
  match r new fit:
    case Sp.Regs{+hp, _, _, _, _, _, _, _} +new0 Inl{Tuple{_, Tuple{fn, Tuple{le, _}}}}:
      K.le.trans(Lm.Start(q), hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Wr.fit.le(new0, Lm.Start(q), hp, fn), le)
    case Sp.Regs{_, _, _, _, _, _, _, _} _ Inr{Tuple{_, Tuple{s, _}}}:
      s

def new.at(+y: Rt.Layout, +q: R.Places, +ts: Ow.Spots(), +ens: Nat, r: Sp.Regs, new: Ow.Spots(), +old: Ow.Spots(), +far: Cm.Spots.far(ts, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ens), fit: Lc.Fits(y, q, r, new, old), +a: Nat, +k: Nat, has: Sp.Spots.has(new, a, k)) ->
  Sp.And(Sp.Le(Lm.Start(q), a), Hp.Spots.apart(ts, a, k)):
  match r new fit has:
    case Sp.Regs{+hp, +l, _, _, _, _, _, _} +new0 Inl{Tuple{_, Tuple{+fn, Tuple{+le, _}}}} +g:
      +s = {fit.from(new0, Lm.Start(q), hp, fn, a, k, g) : Sp.Le(Lm.Start(q), a)}
      (s, Lh.far.young(ts, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ens, a, k, s, K.le.trans(Nat.add(k, a), hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Wr.has.end(new0, Lm.Start(q), hp, a, k, fn, g), le), far))
    case Sp.Regs{+hp, +l, _, _, _, _, _, _} Nil{} Inr{_} z:
      Empty.absurd(Sp.And(Sp.Le(Lm.Start(q), a), Hp.Spots.apart(ts, a, k)), z)
    case Sp.Regs{+hp, +l, _, _, _, _, _, _} Con{+p, +rest} Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{e, _}}}}} _:
      K.ff(Sp.And(Sp.Le(Lm.Start(q), a), Hp.Spots.apart(ts, a, k)), Equal.cong(Ow.Spots(), Bool, ps => Hn.is_none(ps), Con{p, rest}, Nil{}, e))

def old.from(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Ow.Spots(), +old: Ow.Spots(), fit: Lc.Fits(y, q, r, new, old), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), has: Sp.Spots.has(old, a, k)) -> Sp.Le(Lm.Old(q), a):
  match r fit:
    case Sp.Regs{_, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{fo, _}}}}}:
      L.fst(Sp.Le(Lm.Old(q), a), Sp.Le(Nat.add(k, a), top), Wr.aged.has(old, Lm.Old(q), top, Sp.Wd.place(from), a, k, some, Wr.old.aged(from, to, old, Lm.Old(q), top, fo), has))
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{fo, _}}}}}}:
      L.fst(Sp.Le(Lm.Old(q), a), Sp.Le(Nat.add(k, a), hp), Wr.aged.has(old, Lm.Old(q), hp, Sp.Wd.place(from), a, k, some, Wr.old.aged(from, to, old, Lm.Old(q), hp, fo), has))

# the state of a lane: its places are apart from ks and from ts, and end before ens
def Lane(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +ens: Nat, +r: Sp.Regs, +new: Ow.Spots(), +old: Ow.Spots()) -> Data:
  Sp.And(Lc.Fits(y, q, r, new, old), Sp.And(Lh.Apart(y, q, ks, ens), Sp.And(Lh.Apart(y, q, ts, ens), Sp.Le(Sp.Regs.end(r), ens))))

def word.or(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +x: Nat, h: {Mine(q, ts, x) == True{} : Bool}) -> {(Mine(q, ts, x) || In(Shown(ks), x)) == True{} : Bool}:
  or.l(Mine(q, ts, x), In(Shown(ks), x), h)

def Seen(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +x: Nat) -> Data:
  {(Mine(q, ts, x) || In(Shown(ks), x)) == True{} : Bool}

def pair.mine(+q: R.Places, +ts: Ow.Spots(), +a: Nat, +n: Nat, +i: Nat, +lt: Sp.Le(1n+i, n), h: Sp.And(Sp.Le(Lm.Start(q), a), Hp.Spots.apart(ts, a, n))) -> {Mine(q, ts, Nat.add(i, a)) == True{} : Bool}:
  match h:
    case Tuple{s, t}:
      mine(q, ts, a, n, i, lt, s, t)

def spot.ok(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +ens: Nat, +r: Sp.Regs, +m: Words(), +new: Ow.Spots(), +old: Ow.Spots(), +ln: Lane(y, q, ks, ts, ens, r, new, old), +t: Nt.Cell, +xs: Sp.Tree, +a: Nat, +i: Nat, +lt: Sp.Le(1n+i, Sp.Tree.count(xs)), c: Sh.Cell.in(t, xs, m, new, old, ks, a)) ->
  Seen(q, ks, ts, Nat.add(i, a)):
  match ln c:
    case Tuple{+fit, Tuple{_, Tuple{Tuple{_, Tuple{+be, Tuple{_, +far}}}, +le}}} Tuple{_, Tuple{+some, Inl{Tuple{has, _}}}}:
      word.or(q, ks, ts, Nat.add(i, a), pair.mine(q, ts, a, Sp.Tree.count(xs), i, lt, new.at(y, q, ts, ens, r, new, old, far, fit, a, Sp.Tree.count(xs), has)))
    case Tuple{+fit, Tuple{_, Tuple{Tuple{_, Tuple{+be, Tuple{_, +far}}}, +le}}} Tuple{_, Tuple{+some, Inr{Inl{Tuple{+has, _}}}}}:
      +o = {old.from(y, q, r, new, old, fit, a, Sp.Tree.count(xs), some, has) : Sp.Le(Lm.Old(q), a)}
      word.or(q, ks, ts, Nat.add(i, a), mine(q, ts, a, Sp.Tree.count(xs), i, lt, K.le.trans(Lm.Start(q), Lm.Old(q), a, start.old(y, q, be, start.lim(y, q, r, new, old, fit)), o),
        Lh.far.aged(ts, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ens, a, Sp.Tree.count(xs), o, K.le.trans(Nat.add(Sp.Tree.count(xs), a), Sp.Regs.end(r), ens, Lh.old.end(y, q, r, new, old, fit, a, Sp.Tree.count(xs), some, has), le), far)))
    case _ Tuple{_, Tuple{_, Inr{Inr{Inl{Tuple{has, _}}}}}}:
      or.r(Mine(q, ts, Nat.add(i, a)), In(Shown(ks), Nat.add(i, a)), or.r(Nat.is_le(Rt.Bottom.frame(), Nat.add(i, a)) && Nat.is_lt(Nat.add(i, a), Nat.add(2n, Rt.Bottom.frame())), In(ks, Nat.add(i, a)), in.has(ks, a, Sp.Tree.count(xs), i, lt, has)))
    case _ Tuple{_, Tuple{_, Inr{Inr{Inr{Tuple{_, Tuple{+g, Tuple{+n, _}}}}}}}}:
      or.r(Mine(q, ts, Nat.add(i, a)), In(Shown(ks), Nat.add(i, a)),
        in.has(Shown(ks), a, Sp.Tree.count(xs), i, lt, Inl{(Equal.sym(Nat, a, Rt.Bottom.frame(), g), Equal.sym(Nat, Sp.Tree.count(xs), 2n, n))}))

def raw.ok(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +ens: Nat, +r: Sp.Regs, +m: Words(), +new: Ow.Spots(), +old: Ow.Spots(), +ln: Lane(y, q, ks, ts, ens, r, new, old), +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Sh.Cell.of(t, d, xs, m, new, old, ks, w),
  +i: Nat, +lt: Sp.Le(1n+i, Sp.Tree.count(xs))) -> Seen(q, ks, ts, Adr(w, i)):
  match h:
    case Tuple{+a, Tuple{+o, Tuple{+e, c}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Seen(q, ks, ts, Adr(_, i))
      spot.ok(y, q, ks, ts, ens, r, m, new, old, ln, t, xs, a, i, lt, c)

def cell.ok(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +ens: Nat, +r: Sp.Regs, +m: Words(), +new: Ow.Spots(), +old: Ow.Spots(), +ln: Lane(y, q, ks, ts, ens, r, new, old), +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Lo.Cell(t, d, xs, m, new, old, ks, w),
  +i: Nat, +lt: Sp.Le(1n+i, Sp.Tree.count(xs))) -> Seen(q, ks, ts, Adr(w, i)):
  match h:
    case Inl{p}:
      raw.ok(y, q, ks, ts, ens, r, m, new, old, ln, t, d, xs, w, Sh.cell.inv(t, d, xs, m, new, old, ks, w, p), i, lt)
    case Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{rep, p}}}}}:
      raw.ok(y, q, ks, ts, ens, r, m, new, old, ln, t, d, ys, w, Sh.cell.inv(t, d, ys, m, new, old, ks, w, p), i, (%Equal.sym(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), Ah.less.count(xs, ys, Ah.rep.less(ds, xs, ys, rep))) : Sp.Le(1n+i, _); lt))

def all.may(+x: Nat) -> {Ck.Ok(Ck.Rule.all(), x) == True{} : Bool}:
  or.l(Nat.is_le(0n, x) && True{}, False{}, and.two(Nat.is_le(0n, x), True{}, K.le.of_zero(x), {==}))

def all.put(+x: Nat) -> {Ck.Put.ok(Ck.Rule.all(), x) == True{} : Bool}:
  and.two(Nat.is_le(0n, x), True{}, K.le.of_zero(x), {==})

# without the word 0
def Strict(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots()) -> Ck.Rule:
  Ck.Rule{Lm.Start(q), Spans.of(Shown(ks)), Spans.of(ts), Spans.of(ks), None{}, True{}}

def less.back(+s: Nat, +h: Sp.Le(1n, s)) -> Sp.Le(Nat.add(Nat.sub(s, 1n), 1n), s):
  %K.add.comm(1n, Nat.sub(s, 1n)) : Sp.Le(_, s)
  %Equal.sym(Nat, 1n+Nat.sub(s, 1n), s, K.le.sub(1n, s, h)) : Sp.Le(_, s)
  K.le.refl(s)

def loose(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +s: Sp.Le(1n, Lm.Start(q))) -> Mo.More(Strict(q, ks, ts), Ck.Rule{0n, Spans.of(Shown(ks)), Off(q, ts), Spans.of(ks), None{}, True{}}):
  (K.le.of_zero(Lm.Start(q)), (Mo.within.refl(Spans.of(Shown(ks))), ((Inl{less.back(Lm.Start(q), s)}, Mo.cover.of(Spans.of(ts), Spans.of(ts), Lm.Start(q), Mo.within.refl(Spans.of(ts)))), (Mo.within.refl(Spans.of(ks)), ({==}, {==})))))

def start.one(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ens: Nat, h: Lh.Apart(y, q, ks, ens)) -> Sp.Le(1n, Lm.Start(q)):
  (s, _) = h
  K.le.trans(1n, 4n, Lm.Start(q), {==}, s)

def past0.in(z: Bool, +a: Bool, +n: Bool, +b: Bool, +e: {z == True{} : Bool}, h: {((a && n) || b) == True{} : Bool}) -> {((a && (z && n)) || b) == True{} : Bool}:
  match z e:
    case True{} _:
      h
    case False{} e0:
      K.ff({((a && (False{} && n)) || b) == True{} : Bool}, e0)

def past0.or(a: Bool, +z: Bool, +n: Bool, +b: Bool, g: {a == True{} : Bool} -> {z == True{} : Bool}, h: {((a && n) || b) == True{} : Bool}) -> {((a && (z && n)) || b) == True{} : Bool}:
  match a:
    case True{}:
      past0.in(z, True{}, n, b, g({==}), h)
    case False{}:
      h

# the rule without the word 0 asks no more of a load
def strict.ok(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +x: Nat, +s: Sp.Le(1n, Lm.Start(q)), h: {(Mine(q, ts, x) || In(Shown(ks), x)) == True{} : Bool}) -> {Ck.Ok(Strict(q, ks, ts), x) == True{} : Bool}:
  past0.or(Nat.is_le(Lm.Start(q), x), Nat.is_le(1n, x), Bool.not(In(ts, x)), In(Shown(ks), x), l => K.le.trans(1n, Lm.Start(q), x, s, l), h)

# LEMMA. The lane may load each word of a cell that it sees
def marked.off(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Ow.Spots(), +old: Ow.Spots(), +ks: Ow.Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, h: Mw.Cell(t, d, xs, m, new, old, ks, dp, wb, w)) -> Lo.Cell(t, d, xs, m, new, old, ks, w):
  match h:
    case Inl{Tuple{p, _}}:
      Inl{p}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+y, Tuple{r, Tuple{p, _}}}}}}:
      Inr{(ds, (dir, (y, (r, p))))}

def ok(o: Ow.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), live: Ow.Live(o, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Ow.Cell(o, t, d, xs, m, new, old, w),
  +i: Nat, +lt: Sp.Le(1n+i, Sp.Tree.count(xs))) -> {Ok(o, Adr(w, i)) == True{} : Bool}:
  match o live h:
    case Ow.Own.all{} _ _:
      all.may(Adr(w, i))
    case Ow.Own.lane{+p, +ks, +ens, _, _, _, +ts, _, +dp, +wb} Tuple{f, Tuple{Tuple{Tuple{+ak, Tuple{le, _}}, _}, Tuple{Tuple{at, _}, _}}} h0:
      Mo.ok(Strict(p, ks, ts), Ck.Rule{0n, Spans.of(Shown(ks)), Off(p, ts), Spans.of(ks), None{}, True{}}, Adr(w, i), loose(p, ks, ts, start.one(y, p, ks, ens, ak)), strict.ok(p, ks, ts, Adr(w, i), start.one(y, p, ks, ens, ak), cell.ok(y, p, ks, ts, ens, r, m, new, old, (f, (ak, (at, le))), t, d, xs, w, marked.off(t, d, xs, m, new, old, ks, dp, wb, w, h0), i, lt)))

# FACT: a load that the lane may do is a load
def plain.if(b: Bool, +x: Maybe<&2, Nt.Wd>, +v: Nt.Wd, e: {Bool.pick(Maybe<&2, Nt.Wd>, b, x, None{}) == Some{v} : Maybe<&2, Nt.Wd>}) -> {x == Some{v} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      e
    case False{}:
      K.none.some(Nt.Wd, {x == Some{v} : Maybe<&2, Nt.Wd>}, v, e)

def plain(+o: Ow.Own, +m: Words(), +pages: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, e: {Mem.load(o, m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}) -> {Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}:
  plain.if(Ok(o, Adr(w, i)), Nt.Mem.load(m, pages, w, i), v, e)

def load.with(+o: Ow.Own, +m: Words(), +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), +t: Nt.Cell, +w: Nt.Wd, +i: Nat, +x: Sp.Tree, +k: {Ok(o, Adr(w, i)) == True{} : Bool},
  h: Hp.Ex(Nt.Wd, v => Sp.And({Nt.Mem.load(m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Ow.Holds(o, x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))))) ->
  Hp.Ex(Nt.Wd, v => Sp.And({Mem.load(o, m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Ow.Holds(o, x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree})))):
  match h:
    case Tuple{+v, Tuple{e, p}}:
      (v, ((%Equal.sym(Bool, Ok(o, Adr(w, i)), True{}, k) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Mem.load(m, Hp.Eng.pages(g), w, i), None{}) == Some{v} : Maybe<&2, Nt.Wd>}; e), p))

# LEMMA
def load(+o: Ow.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), +live: Ow.Live(o, y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, +h: Ow.Cell(o, t, d, xs, m, new, old, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) ->
  Hp.Ex(Nt.Wd, v => Sp.And({Mem.load(o, m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Ow.Holds(o, x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree})))):
  load.with(o, m, g, new, old, t, w, i, x, ok(o, y, q, max, m, r, g, new, old, live, t, d, xs, w, h, i, Hn.at.lt(xs, i, x, at)), Ow.load(o, y, fine, q, max, m, r, g, new, old, live, t, d, xs, w, h, i, x, at))

# The free words
# --------------

def start.hp(+y: Rt.Layout, +q: R.Places, +be: Rv.Before(y, q), r: Sp.Regs, new: Ow.Spots(), +old: Ow.Spots(), fit: Lc.Fits(y, q, r, new, old)) -> Sp.Le(Lm.Start(q), Sp.Regs.hp(r)):
  match r new fit:
    case Sp.Regs{+hp, _, _, _, _, _, _, _} +new0 Inl{Tuple{_, Tuple{fn, _}}}:
      Wr.fit.le(new0, Lm.Start(q), hp, fn)
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} _ Inr{Tuple{_, Tuple{s, Tuple{_, Tuple{_, Tuple{fo, _}}}}}}:
      K.le.trans(Lm.Start(q), Lm.Old(q), hp, start.old(y, q, be, s), Wr.old.le(from, to, old, Lm.Old(q), hp, fo))

def lane.free(+y: Rt.Layout, +q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +ens: Nat, +r: Sp.Regs, +new: Ow.Spots(), +old: Ow.Spots(), ln: Lane(y, q, ks, ts, ens, r, new, old), +n: Nat, +room: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Free(q, ks, ts, Sp.Regs.hp(r), n):
  match ln:
    case Tuple{+f, Tuple{+ak, Tuple{+at, +le}}}:
      (start.hp(y, q, Ow.before.of(y, q, ts, ens, at), r, new, old, f), (last(y, q, ts, ens, r, new, old, at, le, f, n, room), last(y, q, ks, ens, r, new, old, ak, le, f, n, room)))

def all.free(+q: R.Places, +ks: Ow.Spots(), +ts: Ow.Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Words(), +us: Words(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +st: Sp.Le(1n, Lm.Start(q)), +a: Nat, n: Nat, +k: Nat, +le: Sp.Le(n, k), +h: Free(q, ks, ts, a, k)) -> {Puts.ok(Ow.Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, a, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      and.two(Put.ok(Ow.Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, Nat.add(p, a)), Puts.ok(Ow.Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, a, p),
        Mo.put(Strict(q, ks, ts), Ck.Rule{0n, Spans.of(Shown(ks)), Off(q, ts), Spans.of(ks), None{}, True{}}, Nat.add(p, a), loose(q, ks, ts, st), free.put(q, ks, ts, a, k, p, le, h)),
        all.free(q, ks, ts, ens, r0, m0, us, pg, dp, wb, st, a, p, k, K.le.trans(p, 1n+p, k, K.le.succ(p, p, K.le.refl(p)), le), h))

def all.puts(+a: Nat, n: Nat) -> {Puts.ok(Ow.Own.all{}, a, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      and.two(Ck.Put.ok(Ck.Rule.all(), Nat.add(p, a)), Puts.ok(Ow.Own.all{}, a, p), all.put(Nat.add(p, a)), all.puts(a, p))

# LEMMA. The lane may store each of the free words from hp on
def room(o: Ow.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), live: Ow.Live(o, y, q, max, r, g, new, old), +n: Nat, +room: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> {Puts.ok(o, Sp.Regs.hp(r), n) == True{} : Bool}:
  match o live:
    case Ow.Own.all{} _:
      all.puts(Sp.Regs.hp(r), n)
    case Ow.Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Tuple{f, Tuple{Tuple{Tuple{+ak, Tuple{le, _}}, _}, Tuple{Tuple{at, _}, _}}}:
      all.free(p, ks, ts, ens, r0, m0, us, pg, dp, wb, start.one(y, p, ks, ens, ak), Sp.Regs.hp(r), n, n, K.le.refl(n), lane.free(y, p, ks, ts, ens, r, new, old, (f, (ak, (at, le))), n, room))

def and.head(a: Bool, +b: Bool, +c: Bool, h: {(a && (b && c)) == True{} : Bool}) -> {(a && b) == True{} : Bool}:
  match a:
    case True{}:
      and.fst(b, c, h)
    case False{}:
      K.ff({(False{} && b) == True{} : Bool}, h)

# what the rule asks more of a load than of a store
def Past(o: Ow.Own, +x: Nat) -> Data:
  match o:
    case Ow.Own.all{}:
      Unit
    case Ow.Own.lane{_, _, _, _, _, _, _, _, _, _}:
      Sp.Le(1n, x)

def put.load(o: Ow.Own, +x: Nat, l: Past(o, x), h: {Put.ok(o, x) == True{} : Bool}) -> {Ok(o, x) == True{} : Bool}:
  match o l h:
    case Ow.Own.all{} _ _:
      all.may(x)
    case Ow.Own.lane{+q, +ks, _, _, _, _, +ts, _, _, _} +l0 g:
      past0.in(Nat.is_le(1n, x), Nat.is_le(0n, x), Bool.not(Ck.In(Off(q, ts), x)), In(Shown(ks), x), l0, or.l(Nat.is_le(0n, x) && Bool.not(Ck.In(Off(q, ts), x)), In(Shown(ks), x), and.head(Nat.is_le(0n, x), Bool.not(Ck.In(Off(q, ts), x)), Bool.not(In(ks, x)), g)))

def past.hp(o: Ow.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), live: Ow.Live(o, y, q, max, r, g, new, old), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a)) -> Past(o, a):
  match o live:
    case Ow.Own.all{} _:
      Unit{}
    case Ow.Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Tuple{+f, Tuple{Tuple{Tuple{+ak, _}, _}, Tuple{Tuple{+at, _}, _}}}:
      K.le.trans(1n, Lm.Start(p), a, start.one(y, p, ks, ens, ak), K.le.trans(Lm.Start(p), Sp.Regs.hp(r), a, start.hp(y, p, Ow.before.of(y, p, ts, ens, at), r, new, old, f), past))

# LEMMA. One free word: from hp on, and before the end of the spare words
def word(+o: Ow.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), +live: Ow.Live(o, y, q, max, r, g, new, old), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +up: Sp.Le(1n+a, Hp.Regs.most(y, r))) -> {Put.ok(o, a) == True{} : Bool}:
  +le = K.le.trans(a, 1n+a, Hp.Regs.most(y, r), K.le.succ(a, a, K.le.refl(a)), up)
  +e = at.hp(r, a)
  +h = room(o, y, q, max, Hp.Regs.at(r, a), g, new, old, Ow.up(o, y, fine, q, max, r, g, new, old, live, a, past, le), 1n, (%Equal.sym(Nat, Sp.Regs.hp(Hp.Regs.at(r, a)), a, e) : Sp.Le(1n+_, Hp.Regs.most(y, Hp.Regs.at(r, a))); %Equal.sym(Nat, Hp.Regs.most(y, Hp.Regs.at(r, a)), Hp.Regs.most(y, r), at.most(y, r, a)) : Sp.Le(1n+a, _); up))
  and.fst(Put.ok(o, a), True{}, (%e : {Puts.ok(o, _, 1n) == True{} : Bool}; h))

def high.no(ps: Ow.Spots(), h: Sh.High(ps)) -> {In(ps, 0n) == False{} : Bool}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+a, +n}, +rest} Tuple{+f, r}:
      or.no(Nat.is_le(a, 0n) && Nat.is_lt(0n, Nat.add(n, a)), In(rest, 0n), out(a, n, 0n, Inl{K.le.trans(1n, 4n, a, {==}, f)}), high.no(rest, r))

# LEMMA. An end with no memory may store the word 0
def zero(o: Ow.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), live: Ow.Live(o, y, q, max, r, g, new, old)) -> {Put.ok(o, 0n) == True{} : Bool}:
  match o live:
    case Ow.Own.all{} _:
      all.put(0n)
    case Ow.Own.lane{+p, +ks, +ens, _, _, _, +ts, _, _, _} Tuple{_, Tuple{Tuple{_, Tuple{Tuple{_, hk}, _}}, Tuple{Tuple{_, ht}, _}}}:
      and.two(Bool.not(In(ts, 0n)), Bool.not(In(ks, 0n)), not.true(In(ts, 0n), high.no(ts, ht)), not.true(In(ks, 0n), high.no(ks, hk)))

# LEMMA: own_heap.bend, store. For a word that the lane may store
def store(+o: Ow.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, -new: Ow.Spots(), -old: Ow.Spots(), -live: Ow.Live(o, y, q, max, r, g, new, old), +a: Nat, +w: Nt.Wd, +le: Sp.Lt(a, Ow.Top(g)), +no: {Nat.is_eq(a, Nt.Flat.at()) == False{} : Bool}, +k: {Put.ok(o, a) == True{} : Bool}) ->
  {State.store(o, Ow.state(o, m, r, g), a, w) == Some{Ow.state(o, Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Put.ok(o, a), True{}, k) : {Bool.pick(Maybe<&2, Nt.State>, _, Nt.State.store(Ow.state(o, m, r, g), a, w), None{}) == Some{Ow.state(o, Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}
  Ow.store(o, y, q, max, m, r, g, new, old, live, a, w, le, no)

# own_heap.bend, Cell.made
def Cell.made(+o: Ow.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree) -> Data:
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +sm = Ow.small(o, y, r)
  +new2 = Hp.New.add(sm, Sp.Spot{a, n}, new)
  +old2 = Hp.Old.add(sm, Sp.Spot{a, n}, old)
  +m2 = Nt.Mem.put(ws, m, a)
  +r2 = Hp.Regs.at(r, Nat.add(n, a))
  +d = Nt.Cell.is_data(t, ws)
  Sp.And({State.cell(o, Ow.state(o, m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, a, True{}}, Ow.state(o, m2, r2, g)} : Nt.Made},
    Sp.And(Ow.Live(o, y, q, max, r2, g, new2, old2), Sp.And(Ow.Keeps(o, m, new, old, m2, new2, old2),
      Ow.Holds(o, Sp.Tree.cell{t, d, xs}, m2, new2, old2, Nt.Wd.ptr{t, d, a, True{}}))))

# this rule allows a frame wherever a cell may be
def fork.ok(o: Ow.Own, t: Nt.Cell, +a: Nat) -> {Ck.Fork.ok(rule(o), t, a) == True{} : Bool}:
  match o t:
    case Ow.Own.all{} _:
      {==}
    case Ow.Own.lane{_, _, _, _, _, _, _, _, _, _} _:
      {==}

def cell.test(+o: Ow.Own, +t: Nt.Cell, +a: Nat, +n: Nat, k: {Puts.ok(o, a, n) == True{} : Bool}) -> {Ck.Cell.ok(rule(o), t, a, n) == True{} : Bool}:
  and.two(Ck.Fork.ok(rule(o), t, a), Puts.ok(o, a, n), fork.ok(o, t, a), k)

def made.with(+o: Ow.Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, +k: {Puts.ok(o, State.next(Ow.state(o, m, r, g)), Nv.Wds.length(ws)) == True{} : Bool},
  h: Ow.Cell.made(o, y, q, max, m, r, g, new, old, t, ws, xs)) -> Cell.made(o, y, q, max, m, r, g, new, old, t, ws, xs):
  (+e, z) = h
  +a = Sp.Regs.hp(r)
  ((%Equal.sym(Bool, Ck.Cell.ok(rule(o), t, State.next(Ow.state(o, m, r, g)), Nv.Wds.length(ws)), True{}, cell.test(o, t, State.next(Ow.state(o, m, r, g)), Nv.Wds.length(ws), k)) : {Bool.pick(Nt.Made, _, Nt.State.cell(Ow.state(o, m, r, g), t, ws), Nt.Made.wrong{}) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), a, True{}}, Ow.state(o, Nt.Mem.put(ws, m, a), Hp.Regs.at(r, Nat.add(Nv.Wds.length(ws), a)), g)} : Nt.Made}; e), z)

def next.hp(+o: Ow.Own, +m: Words(), r: Sp.Regs, +g: Hp.Eng) -> {State.next(Ow.state(o, m, r, g)) == Sp.Regs.hp(r) : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# LEMMA: own_heap.bend, cell
def cell(+o: Ow.Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Ow.Spots(), +old: Ow.Spots(), +live: Ow.Live(o, y, q, max, r, g, new, old), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree,
  h: Ow.Holds.all(o, xs, m, new, old, ws), +fr: Ow.Fresh(o, t, xs), +shape: Hp.Cell.shape(t, ws), +room0: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(o, y, q, max, m, r, g, new, old, t, ws, xs):
  made.with(o, y, q, max, m, r, g, new, old, t, ws, xs, (%Equal.sym(Nat, State.next(Ow.state(o, m, r, g)), Sp.Regs.hp(r), next.hp(o, m, r, g)) : {Puts.ok(o, _, Nv.Wds.length(ws)) == True{} : Bool}; room(o, y, q, max, r, g, new, old, live, Nv.Wds.length(ws), room0)),
    Ow.cell(o, y, fine, q, max, m, r, g, new, old, live, t, ws, xs, h, fr, shape, room0))

# Facts of these checks
# ---------------------

def and.snd(a: Bool, +b: Bool, h: {(a && b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == True{} : Bool}, h)

def less.one(i: Nat, p: Nat, h: Sp.Le(1n+i, 1n+p), ne: {Nat.is_eq(i, p) == False{} : Bool}) -> Sp.Le(1n+i, p):
  match i p h ne:
    case 0n 0n _ ne:
      K.ft(Sp.Le(1n, 0n), ne)
    case 0n 1n+r _ _:
      K.le.of_zero(r)
    case 1n+s 0n h _:
      K.ff(Sp.Le(2n+s, 0n), h)
    case 1n+s 1n+r h ne:
      less.one(s, r, h, ne)

def puts.if(s: Bool, +o: Ow.Own, +a: Nat, +p: Nat, +i: Nat, +e: {Nat.is_eq(i, p) == s : Bool}, +lt: Sp.Le(1n+i, 1n+p), +h: {(Put.ok(o, Nat.add(p, a)) && Puts.ok(o, a, p)) == True{} : Bool}, next: Sp.Le(1n+i, p) -> {Put.ok(o, Nat.add(i, a)) == True{} : Bool}) -> {Put.ok(o, Nat.add(i, a)) == True{} : Bool}:
  match s:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : {Put.ok(o, Nat.add(_, a)) == True{} : Bool}
      and.fst(Put.ok(o, Nat.add(p, a)), Puts.ok(o, a, p), h)
    case False{}:
      next(less.one(i, p, lt, e))

# LEMMA. Each of n words that may be stored
def puts.at(+o: Ow.Own, +a: Nat, n: Nat, +i: Nat, +lt: Sp.Le(1n+i, n), +h: {Puts.ok(o, a, n) == True{} : Bool}) -> {Put.ok(o, Nat.add(i, a)) == True{} : Bool}:
  match n:
    case 0n:
      K.ff({Put.ok(o, Nat.add(i, a)) == True{} : Bool}, lt)
    case 1n++p:
      puts.if(Nat.is_eq(i, p), o, a, p, i, {==}, lt, h, k => puts.at(o, a, p, i, k, and.snd(Put.ok(o, Nat.add(p, a)), Puts.ok(o, a, p), h)))

# LEMMA. So the first ones of them
def puts.less(+o: Ow.Own, +a: Nat, n: Nat, +k: Nat, +le: Sp.Le(n, k), +h: {Puts.ok(o, a, k) == True{} : Bool}) -> {Puts.ok(o, a, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      and.two(Put.ok(o, Nat.add(p, a)), Puts.ok(o, a, p), puts.at(o, a, k, p, le, h), puts.less(o, a, p, k, K.le.trans(p, 1n+p, k, K.le.succ(p, p, K.le.refl(p)), le), h))

# FACT: a store and a cell that may be made are those of Native
def store.of(+o: Ow.Own, +s: Nt.State, +a: Nat, +w: Nt.Wd, +r: Maybe<&2, Nt.State>, k: {Put.ok(o, a) == True{} : Bool}, e: {Nt.State.store(s, a, w) == r : Maybe<&2, Nt.State>}) -> {State.store(o, s, a, w) == r : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Put.ok(o, a), True{}, k) : {Bool.pick(Maybe<&2, Nt.State>, _, Nt.State.store(s, a, w), None{}) == r : Maybe<&2, Nt.State>}
  e

def cell.of(+o: Ow.Own, +s: Nt.State, +t: Nt.Cell, +ws: Words(), +r: Nt.Made, k: {Puts.ok(o, State.next(s), Nv.Wds.length(ws)) == True{} : Bool}, e: {Nt.State.cell(s, t, ws) == r : Nt.Made}) -> {State.cell(o, s, t, ws) == r : Nt.Made}:
  %Equal.sym(Bool, Ck.Cell.ok(rule(o), t, State.next(s), Nv.Wds.length(ws)), True{}, cell.test(o, t, State.next(s), Nv.Wds.length(ws), k)) : {Bool.pick(Nt.Made, _, Nt.State.cell(s, t, ws), Nt.Made.wrong{}) == r : Nt.Made}
  e

def Made.is(r: Nt.Made) -> Bool:
  match r:
    case Nt.Made{_, _}:
      True{}
    case Nt.Made.wrong{}:
      False{}

def cell.plain.if(b: Bool, +x: Nt.Made, +w: Nt.Wd, +u: Nt.State, e: {Bool.pick(Nt.Made, b, x, Nt.Made.wrong{}) == Nt.Made{w, u} : Nt.Made}) -> {x == Nt.Made{w, u} : Nt.Made}:
  match b:
    case True{}:
      e
    case False{}:
      K.ff({x == Nt.Made{w, u} : Nt.Made}, Equal.cong(Nt.Made, Bool, r => Made.is(r), Nt.Made.wrong{}, Nt.Made{w, u}, e))

def cell.plain(+o: Ow.Own, +s: Nt.State, +t: Nt.Cell, +ws: Words(), +w: Nt.Wd, +u: Nt.State, e: {State.cell(o, s, t, ws) == Nt.Made{w, u} : Nt.Made}) -> {Nt.State.cell(s, t, ws) == Nt.Made{w, u} : Nt.Made}:
  cell.plain.if(Ck.Cell.ok(rule(o), t, State.next(s), Nv.Wds.length(ws)), Nt.State.cell(s, t, ws), w, u, e)

# LEMMA: own_heap.bend, locs.run
def locs.run(+o: Ow.Own, vs: Words(), +i: Nat, +es: List<&2, Nt.Exp>, +vs2: Words(), +ls: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, h: Ll.Gets(ls, i, vs), +e: {State.exps(o, Ow.state(o, m, r, g), es, ls) == Some{vs2} : Maybe<&2, Words()>}) ->
  {State.exps(o, Ow.state(o, m, r, g), Sl.Exp.locs(Nv.Wds.length(vs), i, es), ls) == Some{Ll.app(vs, vs2)} : Maybe<&2, Words()>}:
  match vs h:
    case Nil{} _:
      e
    case Con{+w, +rest} Tuple{a, t}:
      Ll.cons.to(Nt.Wds.get(ls, i), State.exps(o, Ow.state(o, m, r, g), Sl.Exp.locs(Nv.Wds.length(rest), 1n+i, es), ls), w, Ll.app(rest, vs2), a, locs.run(o, rest, 1n+i, es, vs2, ls, m, r, g, t, e))
