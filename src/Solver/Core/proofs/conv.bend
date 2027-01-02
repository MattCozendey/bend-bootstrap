import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ../check.bend as Ch
import ../live.bend as L
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./array.bend as Ar
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./eval.bend as El
import ./conv_ask.bend as Ca
import ./conv_run.bend as Cr
import ./conv_fit.bend as Cf

# The laws of conversion and fitting
# ==================================
#
# l is a level that no free variable of the terms has. A free variable is a Ref that no def has: so what
# converts with one converts with an index in its place, and under a binder. What an evaluation gave has no such
# variable only while there are steps.

