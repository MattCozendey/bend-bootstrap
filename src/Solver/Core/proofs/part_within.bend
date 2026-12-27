import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/part_fill.bend as Pf
import ../../spec.bend as D
import ../solver_laws.bend as Lw
import ./sealed.bend as Se

# What a part runs, it runs in the book with the other defs filled
# ===============================================================
#
# A term that names only defs of the names ks, in a book whose defs of ks name only defs of ks, steps in the same way
# when the other defs are filled (part_fill.bend): a step unfolds only defs that the term names, and what it steps to
# names only defs of ks again.

# the defs of the names ks name only defs of ks
def Closed(ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  {Lw.Defs.within(D.Defs.keep(ds, ks), ks) == True{} : Bool}

# t names only defs of ks
def In(t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>) -> Data:
  {Lw.Term.within(t, ks) == True{} : Bool}

# A step
# ------

def step_within(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MP.Step<ds, t, u>, ht: In(t, ks)) -> In(u, ks):
  ?TODO

def step_filled(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MP.Step<ds, t, u>, ht: In(t, ks)) -> MP.Step<Pf.filled(ds, ks), t, u>:
  ?TODO

# Runs and conversions
# --------------------

def run_within(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MF.Run<ds, t, u>, ht: In(t, ks)) -> In(u, ks):
  ?TODO

def run_filled(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MF.Run<ds, t, u>, ht: In(t, ks)) -> MF.Run<Pf.filled(ds, ks), t, u>:
  ?TODO

def conv_filled(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -a: Bk.Term, -b: Bk.Term, c: TD.ConvD<ds, a, b>, ha: In(a, ks), hb: In(b, ks)) -> TD.ConvD<Pf.filled(ds, ks), a, b>:
  ?TODO

# The same in the sealed book (sealed.bend): an opaque def of ks is its own name there
# ----------------------------------------------------------------------------------

def closed_sealed(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks)) -> Closed(Se.Sealed(ds), ks):
  ?TODO

def run_sealed_within(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MF.Run<Se.Sealed(ds), t, u>, ht: In(t, ks)) -> In(u, ks):
  ?TODO

def run_sealed_filled(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -t: Bk.Term, -u: Bk.Term, p: MF.Run<Se.Sealed(ds), t, u>, ht: In(t, ks)) -> MF.Run<Se.Sealed(Pf.filled(ds, ks)), t, u>:
  ?TODO

def conv_sealed_filled(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, hw: Closed(ds, ks), -a: Bk.Term, -b: Bk.Term, c: TD.ConvD<Se.Sealed(ds), a, b>, ha: In(a, ks), hb: In(b, ks)) -> TD.ConvD<Se.Sealed(Pf.filled(ds, ks)), a, b>:
  ?TODO
