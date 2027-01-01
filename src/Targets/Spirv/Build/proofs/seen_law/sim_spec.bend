# sim_spec.bend, for runs that keep the rule Wd of ../kept_here.bend. Made by handover/inside/kept_law.py

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Me0
import ../seen_far/plain_gc_spec.bend as Gc0
import ../../../../../Compiler/Native/impl.bend as Nt

# no mark may be where the run begins
def Go.run(+own9: Gv9.Wide, +n: Nat, o: Me0.Go, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match o:
    case Me0.Go.jump{f}:
      Gc0.Fn.at(own9, n, f, ws, s, fs)
    case Me0.Go.goto{w}:
      Gc0.Wd.run(own9, n, w, ws, s, fs)
