# roles: THE ROW OF A HELPER, with no premise
# ============================================
#
# work_row.bend takes the laws on Fun.submit and Fun.cancel one time for each command. They are laws of queue_laws.bend.

import Base
import ../../../Pair/role.bend as Pr
import ./field_spec.bend as Fs
import ./queue_spec.bend as Q
import ./queue_laws.bend as Ql
import ./work_row_spec.bend as W
import ./help_rows.bend as Hr
import ./work_row.bend as Wr
import ../worker.bend as Wk
import ./slots_table.bend as T
import ./talk_held.bend as H
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../slots.bend as Ss

def past.of(p: Q.Place, +e: Nat, h: W.Place.past(p, e)) -> Q.Place.past(p, e):
  match p h:
    case Q.Place{_, _, _, _, _, _, _, _, _} Tuple{_, le}: le

def submitted.of(+p: Q.Place, +u: Pr.Talk, +run: List<&2, H.Call>, +k: U32, +m: T.Mem(), +e: Nat, +j: Nat, +r: Nt.Res, h: Q.Submitted(p, u, run, k, m, e, j, r)) -> W.Submitted(p, u, run, m, e, j, r):
  match h:
    case Inl{Tuple{_, e}}: Inl{e}
    case Inr{x}: Inr{x}

def canceled.of(+p: Q.Place, +u: Pr.Talk, +run: List<&2, H.Call>, +m: T.Mem(), +e: Nat, +j: Nat, +r: Nt.Res, h: Q.Canceled(p, u, run, m, e, j, r)) -> W.Canceled(p, u, run, m, e, j, r):
  match h:
    case Inl{Tuple{+n, Tuple{+qs, Tuple{e, Tuple{k, more}}}}}: (n, (qs, (Inl{(e, k)}, more)))
    case Inr{Tuple{+n, Tuple{+qs, Tuple{e, Tuple{k, more}}}}}: (n, (qs, (Inr{(e, k)}, more)))

def submits() -> W.Submits():
  +p => +fine => +t => +run => +qs => +m => +knows => +k => +o => +u => +cl => +said => +w => +held => +e => +j => +past => +q => +steps =>
    submitted.of(p, u, run, k, m, e, j, Q.Place.run(p, q, b => Wk.Code.submit(b), [Fs.Wd.u32(k), w], m), Ql.helper.submit(p, fine, t, run, qs, m, knows, k, o, u, cl, said, w, held, e, j, past.of(p, e, past), q, steps))

def cancels() -> W.Cancels():
  +p => +fine => +t => +run => +qs => +m => +knows => +k => +u => +cl => +said => +e => +j => +past => +q => +steps =>
    canceled.of(p, u, run, m, e, j, Q.Place.run(p, q, b => Wk.Code.cancel(b), [Fs.Wd.u32(k)], m), Ql.helper.cancel(p, fine, t, run, qs, m, knows, k, u, cl, said, e, j, past.of(p, e, past), q, steps))

def laws(ys: List<&2, Pr.Say<Fs.Bytes()>>) -> Hr.Laws(ys):
  match ys:
    case Nil{}: Unit{}
    case Con{_, +rest}: ((submits(), cancels()), laws(rest))

# THE ROW OF A HELPER
def row.is_right() -> W.Row.is_right():
  Wr.row.is_right(+ys => laws(ys))
