import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../claims.bend as Cl
import ../swaps.bend as Sw
import ../../Program/impl.bend as Pg
import ./quans.bend as QN
import ./run_live.bend as RL

# What a program gives, with swapped calls
# ========================================

# A list of bytes is plain
# ------------------------

# Terms with no swapped call
# --------------------------

# Programs
# --------

# main at any live quantity runs as main at 1
def start_nrm(+q: Bk.Quan, +i: List<&2, Word(8n)>, h: {Ev.Quan.live(q) == True{} : Bool}) -> {QN.nrm(Sw.Main.at(q, i)) == QN.nrm(Pg.Program.start(i)) : Bk.Term}:
  QN.apps(q, Bk.Term.Ref{Pg.Program.name.main()}, Pg.Program.bytes(i), h)

def start_live(q: Bk.Quan, +i: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, h: {Ev.Quan.live(q) == True{} : Bool}, l: {Cl.Term.is_live(ds, Pg.Program.start(i)) == True{} : Bool}) -> {Cl.Term.is_live(ds, Sw.Main.at(q, i)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({Cl.Term.is_live(ds, Sw.Main.at(q, i)) == True{} : Bool}, h)
    case Bk.Quan.Q1{}:
      l
    case Bk.Quan.Q2{}:
      RL.good.live(ds, Sw.Main.at(q, i), RL.live.good(ds, Pg.Program.start(i), l))
