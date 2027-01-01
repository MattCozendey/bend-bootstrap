# The first lane says what it owes: the records of a task
# ===========================================================
#
# As ./lanes_rest_task.bend, when the turn writes only halves that no task reads, whatever they say: the word may be 2, and a task may want its record.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_notes.bend as No2
import ./lanes_said_notes.bend as No2s
import ./lanes_rest_task.bend as Old
import ./lanes_said_off.bend as Pf

def record(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +a: Nat, +f: Fl.Frame, +fs: S.Frames(), +h: Old.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +iz: S.Yes(S.Nats.has(ids, a)), g0: S.Record.at(S.Cells{m, shown, ns, ss}, a, f, fs)) -> S.Record.at(S.Cells{k, shown2, ns2, ss2}, a, f, fs):
  match g0:
    case Tuple{+j, t}:
      +wo = Old.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h)
      (Old.note(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, a, h, j), No2.tree(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, Rl.Frames.tree(Con{f, fs}), a, wo, No2s.frame(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, ids, a, wo, iz, hs, j), t))

def records(es: Old.Es(), +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +h: Old.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), iz: Old.In(S.Entries.ids(es), ids), g0: S.Records.at(es, S.Cells{m, shown, ns, ss})) -> S.Records.at(es, S.Cells{k, shown2, ns2, ss2}):
  match es iz g0:
    case Nil{} _ _:
      Unit{}
    case Con{S.Entry.closed{_, _}, rest} iz g0:
      records(rest, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, h, iz, g0)
    case Con{S.Entry{+id, +o, _, +fs}, rest} Tuple{a, r} Tuple{b, c}:
      (record(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, id, S.Offer.frame(o), fs, h, a, b), records(rest, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, h, r, c))
