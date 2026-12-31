# The parts of the link, for the two roles of the coordinator
# ===========================================================
#
# All that link/pair_step.bend needs of the link, each from its proof.

import Base
import ../instances.bend as I
import ../link.bend as L
import ./top_take.bend as Tk
import ./link/pair_calm.bend as Ca
import ./link/pair_p_hear.bend as Hr
import ./link/pair_p_small.bend as Sm
import ./link/pair_parts.bend as Pp
import ./link/pair_p_launch.bend as La
import ./link/pair_say.bend as Sa
import ./link/told_calm.bend as Tc
import ./link/told_pair.bend as Tp

# after a take the end of a role is the same
def died() -> Pp.Died(Unit{}):
  +e => +t => +l => +h => +a => +b => +w => +r => +hl => k =>
    %Sm.died.taken(l, w) : Pp.Good(e, t, _, h, a, b)
    Sm.fell.of(e, t, l, h, a, b, w, r, Sm.lead(e, w, hl), k)

# LAW
def parts() -> Tk.Parts():
  (Hr.hear(), (Ca.Hear.calm(Unit{}), (Sm.act(), (Ca.Act.calm(Unit{}), (Sm.wakes(), (Ca.Wake.calm(Unit{}), (died(), (Ca.Died.calm(Unit{}), (Sm.fell(), (Ca.Taken.calm(Unit{}),
    (Tp.proven(~I.X, ~I.read), (Tp.proven(~I.X, ~I.read), (Tc.proven(Unit{}), (Sm.give(), (Ca.Give.calm(Unit{}), (Sm.clean(), (Ca.Clean.calm(Unit{}), (La.proven(Unit{}), (Ca.Launch.full(Unit{}), (Sa.Say(Unit{}), Ca.Say.full(Unit{})))))))))))))))))))))
