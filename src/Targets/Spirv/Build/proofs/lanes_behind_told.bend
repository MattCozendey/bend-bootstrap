# What the meaning of the state says of the own task, as data
# ===========================================================
#
# LEMMA told: N.Means is still there, and beside it stand facts that a proof can use more than once: no work stands twice, the frames of the own offer are below the call, and the open offers of the task wait as W.Task.new asks it (./lanes_went.bend), when the call is
# not the own one

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_tasks_entries.bend as E
import ./lanes_on_view.bend as V
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_sees.bend as Se
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_rest.bend as Re
import ./lanes_went.bend as We
import ./lanes_steps.bend as Ts
import ./lanes_known_on.bend as Ko
import ./lanes_saves_on.bend as So
import ./lanes_quits_saves.bend as Qs
import ./lanes_lane_vars.bend as Lv
import ./lanes_turn_last.bend as Lg
import ./lanes_inside_law.bend as I
import ./lanes_inside_count.bend as Co
import ./lanes_inside_on.bend as On
import ./lanes_inside_view.bend as Iv
import ./lanes_inside_busy.bend as Bu
import ./lanes_bulk.bend as Bk
import ./lanes_inside_step.bend as St
import ./lanes_inside_kept.bend as Ky
import ./lanes_inside_same.bend as Sm
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_ran.bend as Rn
import ./lanes_inside_turned.bend as Td
import ./lanes_inside_moves.bend as Mv
import ./lanes_inside_after.bend as Af
import ./lanes_inside_run.bend as Ru
import ./lanes_inside_plain.bend as Pl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nl
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/group.bend as Gp
import ../../Machine/proofs/writes.bend as W
import ../../tuning.bend as Tn
import ./lane_named.bend as Nn
import ./lanes_apart.bend as Ap
import ./lanes_here_flat.bend as Hf
import ./lanes_here_slice.bend as Sl
import ./lanes_here_state.bend as He
import ./lanes_holds.bend as H
import ./lanes_next_frames.bend as Nf
import ./lanes_next_joined.bend as Jo
import ./lanes_next_memory.bend as Nm
import ./lanes_next_watched.bend as Nw
import ./lanes_stands_now.bend as No
import ./lanes_stands_piece.bend as Pi
import ./lanes_stands_watch.bend as Wt
import ./lanes_turns.bend as Tu
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw
import ./lanes_here_piece.bend as Hp2
import ./lanes_here_thin.bend as Ht
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L0
import ./lanes_behind_here.bend as Be
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_off.bend as Of
import ./lanes_reads.bend as Rd
import ./lanes_start_saved.bend as Sd
import ./lanes_inside_save.bend as Is
import ./lanes_lane_call.bend as Lc
import ./lanes_end_proof.bend as En
import ../../../../Compiler/Native/calls.bend as Nc9
import ../../../../Compiler/Native/proofs/left.bend as Lf
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ./lanes_went.bend as We9
import ./lanes_opens.bend as Op
import ./lanes_costs.bend as Co9
import ./lanes_jump_fine.bend as Jf

def Es() -> Data:
  List<&2, S.Entry>

def Told(+bs: S.Blocks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es()) -> Data:
  Gc.And(Jf.Owned(own, S.Point.call{c}), Gc.And(Gc.Alt({S.Call.is_own(own, c) == True{} : Bool}, We9.Entries.open(es, bs, S.Point.call{c}, We9.Own.frames(own))), Gc.Le(S.Own.depth(own), N.Entries.deep(es, S.Own.depth(own)))))

# The offers
# ----------

def glue.up(-A: Type, -E: Type, -B: Type, -D: Data, a: A, e: E, x: B & D) -> (A & (E & B)) & D:
  (b, d) = x
  ((a, (e, b)), d)

def up(+n: Nat) -> Gc.Le(n, 1n+n):
  K.le.succ(n, n, K.le.refl(n))

def first(+bl: S.Blocks(), +f: Fl.Frame, +b: Nc9.Beside, +p: S.Point, +fs: Op.Fs(), +gs: Op.Fs(), +l: Lf.Le(Lf.Len(gs), Lf.Len(fs)), +g: Op.Ends(S.Point.stay(p), gs), h: S.Offer.fine(bl, S.Offer{f, b}) & S.On(S.Point.stay(p), Con{f, fs})) ->
  (S.Offer.fine(bl, S.Offer{f, b}) & S.On(S.Point.stay(p), Con{f, fs})) & Op.Open(bl, f, b, p, fs, gs):
  (+o, st) = h
  (+us, +e) = st
  ((o, (us, e)), Op.open.at(bl, f, b, p, fs, gs, l, o, (us, e), g))

def glue.on(-A: Type, -E: Type, -B: Type, -C: Data, -D: Data, a: A, e: E & C, x: B & D) -> (A & (E & B)) & Gc.And(C, D):
  (k, c) = e
  (b, d) = x
  ((a, (k, b)), (c, d))

def entries(es: Es(), +bl: S.Blocks(), +s: Fl.Step, +p: S.Point, +n: Nat, +gs: Op.Fs(), +l: Lf.Le(Lf.Len(gs), n), +g: Op.Ends(S.Point.stay(p), gs), h: S.Entries.fine(es, bl, s, p, n)) -> S.Entries.fine(es, bl, s, p, n) & We9.Entries.open(es, bl, p, gs):
  match es:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{S.Entry{+id, S.Offer{+f, +b}, S.Phase.open{}, +fs}, +rest}:
      (+a, (x, r)) = h
      +m = {K.le.trans(Lf.Len(gs), n, Lf.Len(fs), l, a) : Lf.Le(Lf.Len(gs), Lf.Len(fs))}
      glue.on({Nat.is_le(n, Lf.Len(fs)) == True{} : Bool}, S.Entry.fine(bl, s, p, S.Entry{id, S.Offer{f, b}, S.Phase.open{}, fs}), S.Entries.fine(rest, bl, s, p, 1n+Lf.Len(fs)), Op.Open(bl, f, b, p, fs, gs), We9.Entries.open(rest, bl, p, gs), a,
        first(bl, f, b, p, fs, gs, m, g, x), entries(rest, bl, s, p, 1n+Lf.Len(fs), gs, K.le.trans(Lf.Len(gs), Lf.Len(fs), 1n+Lf.Len(fs), m, up(Lf.Len(fs))), g, r))
    case Con{S.Entry{+id, +o, S.Phase.given{}, +fs}, +rest}:
      (+a, (x, r)) = h
      glue.up({Nat.is_le(n, Lf.Len(fs)) == True{} : Bool}, S.Entry.fine(bl, s, p, S.Entry{id, o, S.Phase.given{}, fs}), S.Entries.fine(rest, bl, s, p, 1n+Lf.Len(fs)), We9.Entries.open(rest, bl, p, gs), a, x,
        entries(rest, bl, s, p, 1n+Lf.Len(fs), gs, K.le.trans(Lf.Len(gs), n, 1n+Lf.Len(fs), l, K.le.trans(n, Lf.Len(fs), 1n+Lf.Len(fs), a, up(Lf.Len(fs)))), g, r))
    case Con{S.Entry{+id, +o, S.Phase.self{+q}, +fs}, +rest}:
      (+a, (x, r)) = h
      glue.up({Nat.is_le(n, Lf.Len(fs)) == True{} : Bool}, S.Entry.fine(bl, s, p, S.Entry{id, o, S.Phase.self{q}, fs}), S.Entries.fine(rest, bl, s, p, Lf.Len(Nc9.Beside.frames(q, fs))), We9.Entries.open(rest, bl, p, gs), a, x,
        entries(rest, bl, s, p, Lf.Len(Nc9.Beside.frames(q, fs)), gs, K.le.trans(Lf.Len(gs), n, Lf.Len(Nc9.Beside.frames(q, fs)), l, K.le.trans(n, Lf.Len(fs), Lf.Len(Nc9.Beside.frames(q, fs)), a, Op.deep.self(q, fs))), g, r))
    case Con{S.Entry.closed{+f, +fs}, +rest}:
      (+a, (x, r)) = h
      glue.up({Nat.is_le(n, Lf.Len(fs)) == True{} : Bool}, S.Entry.fine(bl, s, p, S.Entry.closed{f, fs}), S.Entries.fine(rest, bl, s, p, 1n+Lf.Len(fs)), We9.Entries.open(rest, bl, p, gs), a, x,
        entries(rest, bl, s, p, 1n+Lf.Len(fs), gs, K.le.trans(Lf.Len(gs), n, 1n+Lf.Len(fs), l, K.le.trans(n, Lf.Len(fs), 1n+Lf.Len(fs), a, up(Lf.Len(fs)))), g, r))

# The own task
# ------------

def above.some(+id: Nat, +o: S.Offer, +fs: Op.Fs(), +p: S.Point, k: Jf.Owned(Some{S.Own{id, o, fs}}, p), b: We9.Point.begun(Some{S.Own{id, o, fs}}, p)) -> Op.Ends(S.Point.stay(p), We9.Own.frames(Some{S.Own{id, o, fs}})):
  match k:
    case Inl{e}:
      Co9.new.begun(o, Op.Ends(S.Point.stay(p), Nc9.Beside.frames(S.Offer.beside(o), fs)), id, fs, p, b, e)
    case Inr{Tuple{+us, +e}}:
      (us, e)

def above(own: Maybe<&2, S.Own>, +p: S.Point, k: Jf.Owned(own, p), b: We9.Point.begun(own, p)) -> Op.Ends(S.Point.stay(p), We9.Own.frames(own)):
  match own:
    case None{}:
      (S.Point.stay(p), Op.nil.on(S.Point.stay(p)))
    case Some{S.Own{+id, +o, +fs}}:
      above.some(id, o, fs, p, k, b)

def right(-A: Type, -B: Data, -C: Data, x: A & B) -> A & Gc.Alt(C, B):
  (a, b) = x
  (a, Inr{b})

def offers(b: Bool, +own: Maybe<&2, S.Own>, +bl: S.Blocks(), +s: Fl.Step, +c: Ss.Call, +es: Es(), +e: {S.Call.is_own(own, c) == b : Bool}, +k: Jf.Owned(own, S.Point.call{c}), h: S.Entries.fine(es, bl, s, S.Point.call{c}, S.Own.depth(own))) ->
  S.Entries.fine(es, bl, s, S.Point.call{c}, S.Own.depth(own)) & Gc.Alt({S.Call.is_own(own, c) == True{} : Bool}, We9.Entries.open(es, bl, S.Point.call{c}, We9.Own.frames(own))):
  match b:
    case True{}:
      (h, Inl{e})
    case False{}:
      right(S.Entries.fine(es, bl, s, S.Point.call{c}, S.Own.depth(own)), We9.Entries.open(es, bl, S.Point.call{c}, We9.Own.frames(own)), {S.Call.is_own(own, c) == True{} : Bool},
        entries(es, bl, s, S.Point.call{c}, S.Own.depth(own), We9.Own.frames(own), Op.own.deep(own), above(own, S.Point.call{c}, k, e), h))

# the last entry is not below the own offer
def more(-A: Type, -C: Type, +n: Nat, +u: Nat, +d: Nat, +e: Nat, +a: Gc.Le(n, u), +i: Gc.Le(u, d), b: A, x: C & Gc.Le(d, e)) -> (Gc.Le(n, u) & (A & C)) & Gc.Le(n, e):
  (c, +g) = x
  ((a, (b, c)), K.le.trans(n, d, e, K.le.trans(n, u, d, a, i), g))

def deeps(es: Es(), +n: Nat, +bs: S.Blocks(), +s: Fl.Step, +p: S.Point, h: S.Entries.fine(es, bs, s, p, n)) -> S.Entries.fine(es, bs, s, p, n) & Gc.Le(n, N.Entries.deep(es, n)):
  match es:
    case Nil{}:
      (Unit{}, K.le.refl(n))
    case Con{+e, +rest}:
      (+a, (b, c)) = h
      more(S.Entry.fine(bs, s, p, e), S.Entries.fine(rest, bs, s, p, S.Entry.depth(e)), n, E.Len(S.Entry.under(e)), S.Entry.depth(e), N.Entries.deep(rest, S.Entry.depth(e)), a, E.le.pred(E.Len(S.Entry.under(e)), S.Entry.depth(e), E.under.depth(e)), b, deeps(rest, S.Entry.depth(e), bs, s, p, c))

def both.of(-A: Type, -B: Data, -C: Data, +b: B, x: A & C) -> A & Gc.And(B, C):
  (a, c) = x
  (a, (b, c))

def both(-A: Type, -B: Data, -C: Data, x: A & B, f: (A -> A & C)) -> A & Gc.And(B, C):
  (a, +b) = x
  both.of(A, B, C, b, f(a))

def task.both(-A: Type, -B: Type, -C: Type, -K: Data, -D: Data, a: A, b: B, k: K, x: C & D) -> (A & (B & C)) & Gc.And(K, D):
  (c, d) = x
  ((a, (b, c)), (k, d))

def task.of(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), x: S.Task.comes(bs, s, own, S.Point.call{c}) & Jf.Owned(own, S.Point.call{c}), b: S.Point.suits(bs, S.Point.call{c}, S.Hand.runs{l}), d: S.Entries.fine(es, bs, S.Task.start(bs, s, own), S.Point.call{c}, S.Own.depth(own))) ->
  S.Task.fine(bs, s, Nc.Runs(l, own, c, es)) & Told(bs, own, c, es):
  (a, +k) = x
  task.both(S.Task.comes(bs, s, own, S.Point.call{c}), S.Point.suits(bs, S.Point.call{c}, S.Hand.runs{l}), S.Entries.fine(es, bs, S.Task.start(bs, s, own), S.Point.call{c}, S.Own.depth(own)), Jf.Owned(own, S.Point.call{c}),
    Gc.And(Gc.Alt({S.Call.is_own(own, c) == True{} : Bool}, We9.Entries.open(es, bs, S.Point.call{c}, We9.Own.frames(own))), Gc.Le(S.Own.depth(own), N.Entries.deep(es, S.Own.depth(own)))), a, b, k,
    both(S.Entries.fine(es, bs, S.Task.start(bs, s, own), S.Point.call{c}, S.Own.depth(own)), Gc.Alt({S.Call.is_own(own, c) == True{} : Bool}, We9.Entries.open(es, bs, S.Point.call{c}, We9.Own.frames(own))), Gc.Le(S.Own.depth(own), N.Entries.deep(es, S.Own.depth(own))),
      offers(S.Call.is_own(own, c), own, bs, S.Task.start(bs, s, own), c, es, {==}, k, d), f => deeps(es, S.Own.depth(own), bs, S.Task.start(bs, s, own), S.Point.call{c}, f)))

def task(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), h: S.Task.fine(bs, s, Nc.Runs(l, own, c, es))) -> S.Task.fine(bs, s, Nc.Runs(l, own, c, es)) & Told(bs, own, c, es):
  (a, (b, d)) = h
  task.of(bs, s, own, l, c, es, Jf.owned(own, bs, s, S.Point.call{c}, a), b, d)

# All tasks
# ---------

def head(-A: Type, -B: Type, -D: Data, x: A & D, b: B) -> (A & B) & D:
  (a, d) = x
  ((a, b), d)

def tail(-A: Type, -B: Type, -D: Data, a: A, x: B & D) -> (A & B) & D:
  (b, d) = x
  ((a, b), d)

def at(xs: St.Ts(), +ys: St.Ts(), +bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), h: S.Tasks.fine(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), bs, s)) -> S.Tasks.fine(Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), bs, s) & Told(bs, own, c, es):
  match xs:
    case Nil{}:
      (a, b) = h
      head(S.Task.fine(bs, s, Nc.Runs(l, own, c, es)), S.Tasks.fine(ys, bs, s), Told(bs, own, c, es), task(bs, s, own, l, c, es, a), b)
    case Con{+x, +rest}:
      (a, b) = h
      tail(S.Task.fine(bs, s, x), S.Tasks.fine(Tl.Tasks.at(rest, Nc.Runs(l, own, c, es), ys), bs, s), Told(bs, own, c, es), a, at(rest, ys, bs, s, own, l, c, es, b))

def all(+bs: S.Blocks(), +s: Fl.Step, +ts: St.Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), h: S.Tasks.fine(ts, bs, s) & Told(bs, own, c, es), r: S.Said.fine(ss, bs) & S.All.once(S.All{ts, ss, ck}) & S.Named.agree(S.Tasks.named(ts, S.Saids.named(ss))) & S.Check.comes(bs, s, ck), o: N.All.real(S.All{ts, ss, ck}, bs, s)) ->
  (S.All.fine(bs, s, S.All{ts, ss, ck}) & N.All.real(S.All{ts, ss, ck}, bs, s)) & Gc.And(S.All.once(S.All{ts, ss, ck}), Told(bs, own, c, es)):
  (a, t) = h
  (x, (+y, z)) = r
  (((a, (x, (y, z))), o), (y, t))

# LEMMA
def told(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +xs: St.Ts(), +ys: St.Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), me: N.Means(N.Turn{g, q, s, r, e, wd}, Nc.With(xs, Nc.Runs(l, own, c, es), ys, ss, ck))) ->
  N.Means(N.Turn{g, q, s, r, e, wd}, Nc.With(xs, Nc.Runs(l, own, c, es), ys, ss, ck)) & Gc.And(S.All.once(Nc.With(xs, Nc.Runs(l, own, c, es), ys, ss, ck)), Told(N.Prog.blocks(g), own, c, es)):
  ((t, u), o) = me
  all(N.Prog.blocks(g), s, Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), ss, ck, own, c, es, at(xs, ys, N.Prog.blocks(g), s, own, l, c, es, t), u, o)
