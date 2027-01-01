# A lane alone: its first turn, and its sessions
# ==============================================
#
# As run_start.bend and run_proof.bend of ../../../../Compiler/Select/proofs. FACT start: the lane waits for the first turn, with no cell. The registers from 16 on are those of lane_called.bend.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../Compiler/Select/proofs/own/own_done_spec.bend as DsN
import ./alone_spec.bend as As
import ./alone_ends.bend as Ae
import ./alone_last.bend as La
import ./lane_funs.bend as Lf
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ./alone_input.bend as Ai
import ./alone_turns.bend as Tw
import ./alone_session.bend as Se
import ../../../../Compiler/Runtime/proofs/lane_real.bend as Rr
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ./lane_called.bend as Lcd
import ../../../../Compiler/Select/proofs/run_answers.bend as An
import ../../../../Compiler/Select/proofs/run_goes.bend as Rg
import ../../../../Compiler/Select/proofs/spec.bend as Sp
import ./alone_opens.bend as Aop
import ../../../../Compiler/Runtime/proofs/gc_start.bend as Gs
import ../../../../Compiler/Runtime/proofs/gc_major.bend as Mj

def Words() -> Data:
  List<&2, Nt.Wd>

# its registers from 16 on
def Us(+y: Rt.Layout) -> Words():
  Lcd.Us(Rt.Layout.start(y), Rt.Layout.lim(y), Rt.Layout.start(y), Rt.Layout.old(y))

# the frames are before the nursery, w is where they begin
def Under(+y: Rt.Layout, +w: Nat) -> Data:
  Gc.And(Gc.Le(Nu.n24(), w), {Nat.add(Rl.Watch.back(), w) == Rt.Layout.start(y) : Nat})

def Eng(+y: Rt.Layout, +max: Nat, +oks: List<&2, Bool>) -> Hp.Eng:
  Hp.Eng{Rt.Layout.pages(y), max, oks}

def alone(q: Gc.Lim, +y: Rt.Layout) -> Lm.Alone(q, y, R.Places.of(y)):
  match q:
    case Gc.Lim.none{}:
      Unit{}
    case Gc.Lim.most{_, _}:
      {==}

def before(+y: Rt.Layout, +fine: Gc.Layout.fine(y)) -> Rv.Before(y, R.Places.of(y)):
  L.le.eq(Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Rt.Layout.old(y), Wr.lim.eq(y, fine))

def place(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +w: Nat, +un: Under(y, w), +most: Nat) -> Lc.Place(y, R.Places.of(y), q, Nil{}, Us(y), w, most):
  (+low, +e) = un
  ((({==}, ({==}, {==})), ({==}, ((%Equal.sym(Nat, Nat.add(Rl.Watch.back(), w), Rt.Layout.start(y), e) : {Nt.Wds.get(Us(y), 11n) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}; {==}), {==}))),
    (alone(q, y), ((K.le.trans(4n, Nu.n24(), w, {==}, low), (L.le.eq(Nat.add(Rl.Watch.back(), w), Rt.Layout.start(y), e), (before(y, fine), Rr.nursery(y, fine)))), ((Unit{}, Unit{}), (Unit{}, Unit{})))))

def old.end(+y: Rt.Layout, fine: Gc.Layout.fine(y)) -> Gc.Le(Rt.Layout.old(y), Nat.mul(Rt.Layout.pages(y), Nt.Page.words())):
  (_, (_, (_, (h, _)))) = fine
  h

def lim.start(+y: Rt.Layout, +fine: Gc.Layout.fine(y)) -> Gc.Le(Rt.Layout.start(y), Rt.Layout.lim(y)):
  L.lin([Rt.Layout.start(y), Rt.Layout.nursery(y), Rt.Layout.spare(y), Rt.Layout.lim(y)], L.V{0n}, L.V{3n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{2n}, L.V{1n}}],
    (L.le.eq(Rt.Layout.old(y), Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Equal.sym(Nat, Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Rt.Layout.old(y), Wr.lim.eq(y, fine))), (Mj.fine.spare(y, fine), Unit{})), {==})

def fits(+y: Rt.Layout, +fine: Gc.Layout.fine(y)) -> Lc.Fits(y, R.Places.of(y), Gc.Start.regs(y), Nil{}, Nil{}):
  +o = Rt.Layout.old(y)
  +s = Rt.Layout.start(y)
  +ls = {K.le.trans(s, Rt.Layout.lim(y), Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), lim.start(y, fine), L.le.up(Rt.Layout.spare(y), Rt.Layout.lim(y))) : Gc.Le(s, Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)))}
  Inl{({==}, (K.le.refl(s), (ls, (({==}, ({==}, ({==}, K.le.refl(o)))), old.end(y, fine)))))}

def side(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +oks: List<&2, Bool>, +w: Nat, +un: Under(y, w), +m: Words(), +mk: Lq.Marks(m, w, 0n, 0n), +fl: Ah.Flats(m, max), +few: Gc.Le(Rt.Layout.pages(y), max), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +fit: Gc.Lim.fits(y, q, Gc.Start.state(y, max, oks), Gc.Start.regs(y))) ->
  Aop.Side(y, q, max, R.Places.of(y), Us(y), w, m, Gc.Start.regs(y), Eng(y, max, oks), Nil{}, Nil{}):
  Aop.side.in(y, q, max, R.Places.of(y), Us(y), w, m, Gc.Start.regs(y), Eng(y, max, oks), Nil{}, Nil{}, 0n, place(y, fine, q, w, un, 0n), mk, fits(y, fine), {==}, (few, most), K.le.refl(Rt.Layout.pages(y)), {==}, fl, lim.start(y, fine), fit)

def none.next(+y: Rt.Layout, +max: Nat, +oks: List<&2, Bool>, +w: Nat, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(R.Places.of(y))), +m: Words()) ->
  DsN.Here.next(Ls.deep(Ae.Lane(R.Places.of(y), w, m, Eng(y, max, oks), low, at)), Ss.Here{m, Gc.Start.regs(y), Eng(y, max, oks), Nil{}, Nil{}}, Op.Next.tree(None{})):
  Inl{(({==}, {==}), Unit{})}

def start.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +oks: List<&2, Bool>, +w: Nat, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(R.Places.of(y))), +un: Under(y, w), +m: Words(), +mk: Lq.Marks(m, w, 0n, 0n), +sd: Aop.Side(y, q, max, R.Places.of(y), Us(y), w, m, Gc.Start.regs(y), Eng(y, max, oks), Nil{}, Nil{})) ->
  Ai.Ready(As.Lone{Ss.Fix{y, q, max, st, ps}, R.Places.of(y), Us(y), w}, Ss.Here{m, Gc.Start.regs(y), Eng(y, max, oks), Nil{}, Nil{}}, None{}):
  ((m, (Eng(y, max, oks), (low, (at, ((place(y, fine, q, w, un, Lg.Most(Eng(y, max, oks))), mk), (La.live(q, y, max, R.Places.of(y), Us(y), Nil{}, w, 0n, m, Gc.Start.regs(y), Eng(y, max, oks), Nil{}, Nil{}, Gc.Tree.nil{}, low, at, Unit{}, sd), none.next(y, max, oks, w, low, at, m))))))), {==})

# FACT start: the lane at the first turn waits for it
def start(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +oks: List<&2, Bool>, +w: Nat, +un: Under(y, w), +m: Words(), +mk: Lq.Marks(m, w, 0n, 0n), +fl: Ah.Flats(m, max), +few: Gc.Le(Rt.Layout.pages(y), max), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +grants: Gc.Lim.grants(y, q, max, oks)) ->
  Ai.Ready(As.Lone{Ss.Fix{y, q, max, st, ps}, R.Places.of(y), Us(y), w}, Ss.Here{m, Gc.Start.regs(y), Eng(y, max, oks), Nil{}, Nil{}}, None{}):
  start.of(y, fine, q, max, st, ps, oks, w, L.fst(Gc.Le(Nu.n24(), w), {Nat.add(Rl.Watch.back(), w) == Rt.Layout.start(y) : Nat}, un), L.le.eq(Nat.add(Rl.Watch.back(), w), Rt.Layout.start(y), L.snd(Gc.Le(Nu.n24(), w), {Nat.add(Rl.Watch.back(), w) == Rt.Layout.start(y) : Nat}, un)), un, m, mk,
    side(y, fine, q, max, oks, w, un, m, mk, fl, few, most, (grants, Gs.bounds(y, q))))

# The sessions
# ------------

# the state of the lane before the first turn
def State(+m: Words(), +y: Rt.Layout, +max: Nat, +oks: List<&2, Bool>) -> Nt.State:
  Lm.St(m, Gc.Start.regs(y), Eng(y, max, oks), Us(y))

# FACT says: what the session of the program pr says, Flow says too
def says(+pr: Nt.Program, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +w: Nat, +un: Under(y, w), +m: Words(), +mk: Lq.Marks(m, w, 0n, 0n), +fl: Ah.Flats(m, max), +fy: Gc.Layout.fine(y), +fine: Ae.Fine(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, R.Places.of(y), Us(y), w}), +pe: Tw.Prog.is(pr, y, st, ps), +few: Gc.Le(Rt.Layout.pages(y), max), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +oks: List<&2, Bool>) ->
  An.Says(Lf.Blocks(st, ps), rs, None{}, i, Nt.Program.turns(rs, Nt.Program.turn(n, pr, i, State(m, y, max, oks)), n, pr)):
  Se.says(pr, rs, y, max, st, ps, R.Places.of(y), Us(y), w, fine, pe, n, None{}, i, Ss.Here{m, Gc.Start.regs(y), Eng(y, max, oks), Nil{}, Nil{}}, start(y, fy, Gc.Lim.none{}, max, st, ps, oks, w, un, m, mk, fl, few, most, Unit{}))

# FACT goes: when Flow says something within 1 + j steps for each turn, the session of pr says the same. v: the words that a turn may have where memory is counted
def goes(+pr: Nt.Program, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +w: Nat, +un: Under(y, w), +m: Words(), +mk: Lq.Marks(m, w, 0n, 0n), +fl: Ah.Flats(m, max), +fy: Gc.Layout.fine(y), +fine: Ae.Fine(As.Lone{Ss.Fix{y, q, max, st, ps}, R.Places.of(y), Us(y), w}), +pe: Tw.Prog.is(pr, y, st, ps), +few: Gc.Le(Rt.Layout.pages(y), max), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +oks: List<&2, Bool>, +grants: Gc.Lim.grants(y, q, max, oks),
  +v: Nat, +lim: Rg.Lim.room(Ss.Fix{y, q, max, st, ps}, v), +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +j: Nat, +known: An.Known(q, v, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Lf.Blocks(st, ps), None{}, i), v), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Lf.Blocks(st, ps), None{}, i), 1n+j, Lf.Blocks(st, ps)), v), +said: {Sp.End.is_said(Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Lf.Blocks(st, ps), None{}, i), 1n+j, Lf.Blocks(st, ps))) == True{} : Bool}) ->
  An.Goes(q, Fs.Flow.turns(rs, Fs.Flow.turn(1n+j, Lf.Blocks(st, ps), None{}, i), 1n+j, Lf.Blocks(st, ps)), Nt.Program.turns(rs, Nt.Program.turn(n, pr, i, State(m, y, max, oks)), n, pr), n, Nat.add(An.Turn.bound(Ss.Fix{y, q, max, st, ps}, None{}, i, 1n+j), An.Turns.bound(rs, Fs.Flow.turn(1n+j, Lf.Blocks(st, ps), None{}, i), Ss.Fix{y, q, max, st, ps}, 1n+j))):
  Se.goes(pr, rs, y, q, max, st, ps, R.Places.of(y), Us(y), w, fine, pe, v, lim, n, None{}, i, j, Ss.Here{m, Gc.Start.regs(y), Eng(y, max, oks), Nil{}, Nil{}}, start(y, fy, q, max, st, ps, oks, w, un, m, mk, fl, few, most, grants), known, ww, wr, said)
