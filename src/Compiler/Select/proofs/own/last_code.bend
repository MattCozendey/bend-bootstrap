# The code of Rt.done in a lane
# =============================
#
# Rt.done puts the bytes past the cells. In a lane the end of the room for cells is a place of the lane (Compiler/Runtime/lanes.bend, Ins.at), and here it is the number of this place (Compiler/Runtime/proofs/lane_regs.bend,
# Ins.put). LEMMAs: exp, where the bytes go; past, that Rt.strict has its words before them; keep.live, the heap with another word in Reg.next.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Session/impl.bend as Sn
import ../../../Native/impl.bend as Nt
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../../../../Shared/shared.bend as Sd
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_alloc.bend as Gk
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../Runtime/proofs/gc_write.bend as Wr
import ../../../Runtime/proofs/gc_free.bend as Gf
import ../../../Runtime/proofs/lane_regs.bend as R
import ../../../Runtime/proofs/lane_room.bend as Lm
import ../../../Runtime/proofs/lane_reserve.bend as Rv
import ../../../Runtime/proofs/lane_collect.bend as Lc
import ../../../Runtime/proofs/lane_heap.bend as Lh
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../sim_spec.bend as Ss
import ../done_ends.bend as De
import ../done_read.bend as Dr
import ../done_ask.bend as Da
import ../done_cases.bend as Dc
import ../rel.bend as Re
import ./last.bend as Ls
import ./last_ask.bend as Lk

# as Rt.Exp.free
def Exp.free(+l: Ls.Lane(), +y: Rt.Layout) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.eq{}, Rt.Reg(Nt.Reg.lim()), Rt.A(Lm.Lim(Ls.q(l))), Rt.Reg(Nt.Reg.top()), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.N(Rt.Layout.spare(y)))}

def Out.code(+l: Ls.Lane(), +y: Rt.Layout, +e: Nt.Exp, +s: Nt.Wd) -> Nt.Ins:
  Rt.Go(Rt.Rt.output(), [e, Exp.free(l, y), Rt.N(0n), Rt.W(s)])

def Ask.code(+l: Ls.Lane(), +y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Out.code(l, y, Rt.L(3n), Nt.Status.more())}}}

def Open.code(+l: Ls.Lane(), +y: Rt.Layout) -> Nt.Ins:
  Rt.If.ctor(Sn.Session.name.do(), 2n, Rt.L(2n), Ask.code(l, y), Out.code(l, y, Rt.L(0n), Nt.Status.ok()))

def Done.code(+l: Ls.Lane(), +y: Rt.Layout) -> Nt.Ins:
  Rt.Ctor(Rt.L(0n), Open.code(l, y))

def Free.at(+l: Ls.Lane(), x: Ss.Fix, h: Ss.Here) -> Nat:
  match x h:
    case Ss.Fix{+y, _, _, _, _} Ss.Here{_, +r, _, _, _}:
      Ls.Free(l, r, y)

# The address
# -----------

def exp.run(+l: Ls.Lane(), +y: Rt.Layout, +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>, h: {Nt.Nat.fits(Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r))) == True{} : Bool}) ->
  {Nt.State.exp(Ow.state(Ls.own(l), m, r, g), Exp.free(l, y), ls) == Some{Nt.Wd.adr{Ls.Free(l, r, y)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{+hp, +lim, _, _, +top, _, _, _}:
      +s = Nat.add(Rt.Layout.spare(y), hp)
      +p = Lm.Lim(Ls.q(l))
      %Equal.sym(Bool, Nt.Nat.fits(s), True{}, h) :
        {Nt.Exp.if.run(Some{Nat.is_eq(lim, p)}, Some{Nt.Wd.adr{top}}, Nt.Op.fit(_, Nt.Wd.adr{s})) == Some{Nt.Wd.adr{Bool.pick(Nat, Nat.is_eq(lim, p), top, s)}} : Maybe<&2, Nt.Wd>}
      Gf.pick.run(Nat.is_eq(lim, p), top, s)

# LEMMA exp
def exp(+l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(l, y, q, max, r, g, new, old), +ls: List<&2, Nt.Wd>) ->
  {Nt.State.exp(Ow.state(Ls.own(l), m, r, g), Exp.free(l, y), ls) == Some{Nt.Wd.adr{Ls.Free(l, r, y)}} : Maybe<&2, Nt.Wd>}:
  exp.run(l, y, m, r, g, ls, Ls.near.live(l, y, q, max, r, g, new, old, live, Nat.add(Rt.Layout.spare(y), Gc.Regs.hp(r)),
    Gf.free.sum(Rt.Layout.spare(y), Gc.Regs.hp(r), Hp.Regs.lim(r), Gc.Regs.end(r), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), U32.to_nat(Gc.Ask.most()), Ow.lane.most(y, Ls.q(l), r, new, old, Ls.lane.fits(l, y, q, max, r, g, new, old, live)),
      (%Equal.sym(Nat, Gc.Regs.end(r), Ow.Top(g), Ls.end.is(l, y, q, max, r, g, new, old, live)) : Gc.Le(Hp.Regs.most(y, r), _); L.snd(Gc.Le(4n, Ow.Top(g)), Gc.Le(Hp.Regs.most(y, r), Ow.Top(g)), Ow.top.of(Ls.at(l, r, Hp.Eng.pages(g)), y, fine, q, max, r, g, new, old, Ls.block(l, y, q, max, r, g, new, old, live)))),
      Ls.end.cap(l, y, q, max, r, g, new, old, live))))

def past.fits(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +p: R.Places, r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +be: Rv.Before(y, p), f: Lc.Fits(y, p, r, new, old), +room: Gc.Regs.room(r, 0n)) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Ls.Free.of(p, r, y)):
  match r f:
    case Gc.Regs{+hp, +lim, +from, +to, +top, _, _, _} Inl{Tuple{+e, Tuple{_, Tuple{_, Tuple{fo, _}}}}}:
      +sp = Rt.Layout.spare(y)
      %Equal.sym(Nat, Bool.pick(Nat, Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(sp, hp)), top, Ls.pick.yes(Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(sp, hp), Lh.small.yes(p, lim, e))) : Gc.Le(Nat.add(Fl.Split.room(), hp), _)
      De.nursery.sum(Fl.Split.room(), hp, lim, sp, Lm.Old(p), top, De.spare.room(y, fine), room, (%Equal.sym(Nat, lim, Lm.Lim(p), e) : Gc.Le(Nat.add(sp, _), Lm.Old(p)); be), Wr.old.le(from, to, old, Lm.Old(p), top, fo))
    case Gc.Regs{+hp, +lim, _, _, +top, _, _, _} Inr{Tuple{no, _}}:
      +sp = Rt.Layout.spare(y)
      %Equal.sym(Nat, Bool.pick(Nat, Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(sp, hp)), Nat.add(sp, hp), Ls.pick.no(Nat.is_eq(lim, Lm.Lim(p)), top, Nat.add(sp, hp), no)) : Gc.Le(Nat.add(Fl.Split.room(), hp), _)
      L.le.both(Fl.Split.room(), sp, hp, hp, De.spare.room(y, fine), K.le.refl(hp))

# LEMMA past
def past(+l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(l, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, 0n)) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Ls.Free(l, r, y)):
  past.fits(y, fine, Ls.q(l), r, new, old, Ls.lane.before(l, y, q, max, r, g, new, old, live), Ls.lane.fits(l, y, q, max, r, g, new, old, live), room)

# Reg.next
# --------

def keep.state(+l: Ls.Lane(), +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd) -> {Nt.State.set(Ow.state(Ls.own(l), m, r, g), Nt.Reg.next(), w) == Ow.state(Ls.own(l), m, Hp.Regs.keep(r, w), g) : Nt.State}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# LEMMA keep.live
def keep.live(+l: Ls.Lane(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Ls.Live(l, y, q, max, r, g, new, old), +w: Nt.Wd) -> Ls.Live(l, y, q, max, Hp.Regs.keep(r, w), g, new, old):
  match r live:
    case Gc.Regs{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7} Tuple{Tuple{f, Tuple{Tuple{a, Tuple{b, Tuple{c, Tuple{_, d}}}}, o}}, Tuple{e1, Tuple{e2, Tuple{e3, Tuple{e4, Tuple{e5, +e6}}}}}}:
      ((f, ((a, (b, (c, ({==}, d)))), o)), (e1, (e2, (e3, (e4, (e5, Gk.bounds.keep(y, q, Gc.Regs{a0, a1, a2, a3, a4, a5, a6, a7}, w, e6)))))))

# The request
# -----------

# LEMMA turn: ../done_ends.bend, ask.turn, in two parts: a small book cannot say it in one
def turn.bytes(+v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}) -> {Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}:
  Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Fs.Val.bytes(v), Dr.List.of(Dr.Read(v)), None{}, Dr.bytes.read(v), (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Dr.List.of(_) == None{} : Maybe<&2, List<&2, Word(8n)>>}; Dc.do.bytes(k, f0, f1, ek)))

def turn.ask(+v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}) -> {Fs.Val.ask(Fs.Val.live(v)) == Fs.Ask.if(True{}, Fs.Val.bytes(f0), f1) : Fs.Turn}:
  Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Da.Ask.of(Dr.Read(v)), Fs.Ask.if(True{}, Fs.Val.bytes(f0), f1), Lk.ask.read(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)), (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Da.Ask.of(_) == Fs.Ask.if(True{}, Fs.Val.bytes(f0), f1) : Fs.Turn}; Dc.do.ask(k, f0, f1, ek)))

def turn(+v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}) -> Gc.And({Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {Fs.Val.ask(Fs.Val.live(v)) == Fs.Ask.if(True{}, Fs.Val.bytes(f0), f1) : Fs.Turn}):
  (turn.bytes(v, good, k, f0, f1, ec, ek), turn.ask(v, good, k, f0, f1, ec, ek))
