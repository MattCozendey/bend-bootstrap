# After Pieces.make the checkpoint is held
# ========================================
#
# The law of lanes_make.bend gives the state of the lanes. From it: the checkpoint is held (Held of lanes_ground.bend), and no place that a lane may write is in it (Clear). So the steps of the turns that follow keep it.
#
#   now.held    of any state with a checkpoint
#   made.held   of the state after Pieces.make, with a checkpoint before it or without

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_make.bend as Mk
import ./lanes_ground.bend as E

def Held(+g: N.Prog, +q: Ss.Fix, cs: S.Cells, +v: Mm.Buffers, +c: Ss.Call) -> Data:
  match cs:
    case S.Cells{+m, _, +notes, +ss}:
      Hp.Ex(Nat, b => Gc.And(E.Held(g, q, m, v, c, b), E.Clear(N.Prog.layout(g), b, notes, ss)))

def now.held(+g: N.Prog, +q: Ss.Fix, cs: S.Cells, +v: Mm.Buffers, +mo: U32, +c: Ss.Call, h: N.Check.now(g, q, cs, v, mo, Some{c})) -> Held(g, q, cs, v, c):
  match cs h:
    case S.Cells{+m, +shown, +notes, +ss} Tuple{+b, Tuple{a, Tuple{Tuple{Tuple{_, ap}, _}, _}}}:
      (b, (E.held(g, q, m, shown, notes, ss, v, c, b, a), ap))

def made.held(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +p: U32, +k: U32, +cl: U32, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: Mk.Pieces.now(g, q, c, p, k, cl, cs, s, v)) -> Held(g, q, cs, v, c):
  match h:
    case (_, (_, ((ck, _), _))):
      now.held(g, q, cs, v, G.Mode.many(), c, ck)

# LEMMA: the run of Pieces.make ends so
def Done(+g: N.Prog, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +cl: U32, +le: U32, +ep: U32, +w: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +base: Nat, +top: Nat, +olds: H.Spots(), +next: Nt.Wd, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32) -> Type:
  Sigma<&2, &2, List<&2, U32>, ws => Sigma<&2, &2, Mm.Buffers, v => Sigma<&2, &2, Nat, e2 => Gc.And({Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs) == Some{Me.St{ws, v}} : Maybe<&2, Me.St>},
    Held(g, q, Mk.Cells.next(N.Prog.layout(g), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), v, Mk.Check.next(ck, c)))>>>

def done.held(+g: N.Prog, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +cl: U32, +le: U32, +ep: U32, +w: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +base: Nat, +top: Nat, +olds: H.Spots(), +next: Nt.Wd, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32,
  h: Mk.Makes.done(g, q, ck, c, cl, le, ep, w, m, shown, notes, base, top, olds, next, vs, bs, n)) -> Done(g, q, ck, c, cl, le, ep, w, m, shown, notes, base, top, olds, next, vs, bs, n):
  match h:
    case (+ws, (+v, (+e2, (run, st)))):
      (ws, (v, (e2, (run, made.held(g, q, Mk.Check.next(ck, c), Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mk.Cells.next(N.Prog.layout(g), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), Mk.Behind(N.Prog.layout(g), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), v, st)))))
