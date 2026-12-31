# The edit and client laws of SPIR-V
# ==================================
#
# ./edit_laws.bend gives them from three facts of the linker (../Link/proofs/border_laws.bend), which are proven there:
#   S6  a step fits exactly when the fresh program does,
#   S7  after turns that all fit, a host has the fresh program, moved,
#   S8  when a program does not fit, a host gets the plain one, or the status program.

import Base
import ../Link/proofs/border_laws.bend as Bw
import ../Link/proofs/turns_fit.bend as Tf
import ../Link/proofs/turns_moved.bend as Tm
import ../Link/proofs/plain_status.bend as Ps
import ../spec.bend as Sp
import ./edit_laws.bend as El

def s6() -> Bw.S6():
  +o => +t => +us => +fe => +h => +a => +f => Tf.turns.fit(o, t, us, fe, h, a, f)

def s7() -> Bw.S7():
  +o => +t => +us => +fe => +h => +r => +f => Tm.turns.moved(o, t, us, fe, h, r, f)

def s8() -> Bw.S8():
  +o => +ds => +kn => +h => Ps.plain.host(o, ds, kn, h)

def Sp.incremental_equals_fresh():
  El.incremental(s6(), s7(), s8())

def Sp.incremental_is_right():
  El.incremental.right(s6(), s7(), s8())

def Sp.a_client_has_the_fresh_module():
  El.client.fresh(s6(), s7(), s8())

def Sp.a_client_has_a_right_module():
  El.client.right(s6(), s7(), s8())

def Sp.the_server_tells_the_log():
  El.tells(s6())
