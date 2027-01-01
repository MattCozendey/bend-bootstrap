# A turn that skips an entry without a value, with the memory of the state
# =======================================================================
#
#   skips   Back.first of lanes_jumps.bend, whose run lanes_skips.bend gives: the lane forgets the entry, and N.Memory.now holds after it
#   twice   after it, the same turn may pop one entry more: two such steps are one for the memory

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Link/proofs/rel.bend as Lr
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu
import ./lanes_goes.bend as Go
import ./lanes_goes_runs.bend as Gr
import ./lanes_skips.bend as Sk

# what the run does from Start(vs), it does from vs
def skips.of(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +g: N.Prog, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +b: U32, +q: Ss.Fix, +bs: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>,
  +e: {Me.Code.run(J.Back.first(), 0, 0, 0, vs, v) == Me.Code.run(G.Seq(G.Pop(), G.Top.late()), 0, 0, 0, Sk.Start(vs), v) : R.End()}, h: Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, S.Entry>, as => Sigma<List<&2, S.Noted>, ys => Sigma<List<&2, Nt.Wd>, m2 =>
      J.Runs(G.Seq(G.Pop(), G.Top.late()), Sk.Start(vs), v, ws, u) & J.Popped(es, xs, as, ys) & J.Tracks(own, as, ys, False{}, False{}, ws, u, n, ms, N.Prog.two(g), S.Cells{m2, shown, notes, ss}, s) & N.Room.now(m2, s, J.Count(own, as, ys)) & J.Writes(v, u, Nil{}, List.append(&2, U32, J.Dropped(es, b), J.Top.words(s))) &
        Gr.Saves(g, q, m, shown, notes, ss, bs, mo, ck, m2)>>>>>) ->
    Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, S.Entry>, as => Sigma<List<&2, S.Noted>, ys => Sigma<List<&2, Nt.Wd>, m2 =>
      J.Runs(J.Back.first(), vs, v, ws, u) & J.Popped(es, xs, as, ys) & J.Tracks(own, as, ys, False{}, False{}, ws, u, n, ms, N.Prog.two(g), S.Cells{m2, shown, notes, ss}, s) & N.Room.now(m2, s, J.Count(own, as, ys)) & J.Writes(v, u, Nil{}, List.append(&2, U32, J.Dropped(es, b), J.Top.words(s))) &
        Gr.Saves(g, q, m, shown, notes, ss, bs, mo, ck, m2)>>>>>:
  match h:
    case (+ws, (+u, (+as, (+ys, (+m2, (r, k)))))):
      (ws, (u, (as, (ys, (m2, (Equal.trans(R.End(), Me.Code.run(J.Back.first(), 0, 0, 0, vs, v), Me.Code.run(G.Seq(G.Pop(), G.Top.late()), 0, 0, 0, Sk.Start(vs), v), Some{Me.St{ws, u}}, e, r), k))))))

# LEMMA: the run that forgets the entry
def skips(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +g: N.Prog, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +b: U32, +l: Nat, +q: Ss.Fix, +bs: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>,
  +fine: Gc.Layout.fine(N.Prog.layout(g)), +ey: {N.Prog.layout(g) == Tune.layout() : Rt.Layout}, +sd: J.Stands(l, S.Cells{m, shown, notes, ss}, s, v), +kp: J.Kept(es, notes, v), h: Sk.First(own, es, xs, vs, v, n, ms, N.Prog.two(g), S.Cells{m, shown, notes, ss}, s, b)) ->
    Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, S.Entry>, as => Sigma<List<&2, S.Noted>, ys => Sigma<List<&2, Nt.Wd>, m2 =>
      J.Runs(J.Back.first(), vs, v, ws, u) & J.Popped(es, xs, as, ys) & J.Tracks(own, as, ys, False{}, False{}, ws, u, n, ms, N.Prog.two(g), S.Cells{m2, shown, notes, ss}, s) & N.Room.now(m2, s, J.Count(own, as, ys)) & J.Writes(v, u, Nil{}, List.append(&2, U32, J.Dropped(es, b), J.Top.words(s))) &
        Gr.Saves(g, q, m, shown, notes, ss, bs, mo, ck, m2)>>>>>:
  (+e, p) = h
  skips.of(own, es, xs, vs, v, n, ms, g, m, shown, notes, ss, s, b, q, bs, mo, ck, e, Gr.pops(G.Seq(G.Pop(), G.Top.late()), own, es, xs, Sk.Start(vs), v, n, ms, g, m, shown, notes, ss, s, b, l, q, bs, mo, ck, fine, ey, sd, kp, p))

# Two steps
# ---------

def links.refl(js: List<&2, U32>, +v: Mm.Buffers, +two: Nat) -> E.Links.same(js, v, v, two):
  match js:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      ({==}, links.refl(rest, v, two))

def both.refl(n: Nat, +v: Mm.Buffers, +b: U32, +i: Nat) -> S.Words.both(n, v, b, i, v, b, i):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      ({==}, both.refl(p, v, b, i))

def ends.refl(+v: Mm.Buffers) -> E.Ends.up(v, v):
  +e => a => i => (e, (a, (i, K.le.refl(e))))

def untouched.refl(+y: Rt.Layout, +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers) -> Tu.Untouched(y, notes, ss, v, v):
  +d => _ => _ => both.refl(Nat.double(E.Below(y, d)), v, 1, Nat.double(Rt.Layout.old(y)))

def quiet.refl(+y: Rt.Layout, +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers) -> Tu.Quiet(y, notes, ss, v, v):
  (untouched.refl(y, notes, ss, v), ends.refl(v))

# LEMMA: the first step leaves the memory m1, and the second one, from there, leaves m2
def twice(+g: N.Prog, +q: Ss.Fix, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +m1: H.Mem(), +m2: H.Mem(), p: Tu.Spares(ck, N.Prog.layout(g), m, m1), r: Tu.Spares(ck, N.Prog.layout(g), m1, m2), a: Gr.Saves(g, q, m, shown, notes, ss, bs, mo, ck, m1), c: Gr.Saves(g, q, m1, shown, notes, ss, bs, mo, ck, m2)) -> Gr.Saves(g, q, m, shown, notes, ss, bs, mo, ck, m2):
  +bs2 => +notes2 => +hn => _ => li => qu => h =>
    c(bs2)(notes2)(hn)(r)(li)(qu)(a(bs)(notes)(Go.had.refl(notes))(p)(links.refl(Tu.Marks(), bs, N.Prog.two(g)))(quiet.refl(N.Prog.layout(g), notes, ss, bs))(h))
