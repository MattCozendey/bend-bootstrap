# The state "off" stays when the cells stay
# ==========================================
#
# LAW Still.law of ./lanes_inside_off.bend from Off.law of ./lanes_rest_off.bend: nothing is recorded, told or given away.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_off.bend as Ro
import ./lanes_rest_off_but.bend as Bu
import ./lanes_room_state.bend as Rs
import ./lanes_decide_rests.bend as Dr
import ./lanes_inside_off.bend as Of

def grew(+j: Nat, +g: N.Prog, +q: Ss.Fix, +cs: S.Cells) -> Bu.Grew(j, g, q, Nil{}, cs, cs):
  (Some{Ss.Call.done{Fl.Val.rfl{}}}, ((Ss.Call.done{Fl.Val.rfl{}}, {==}), (Rs.cover.app(Re.Own.spans(N.Cells.lanes(cs), 1n+j, N.Prog.layout(g)), Nil{}), (Rs.cover.app(Re.Own.room(N.Cells.lanes(cs), 1n+j, N.Prog.layout(g)), Nil{}), Unit{}))))

# LAW
def still() -> Of.Still.law():
  +nr => +g => +q => +s => +r => +e => +wd => +j => +cs => +u => +w => +a => +w0 => +p => +k => +c => +hw => +h0 => +hr => +st => +ids => on => h =>
    Ro.off()(nr)(g)(q)(s)(r)(e)(wd)(j)(Nil{})(Nil{})(Nil{})(cs)(cs)(u)(w)(a)(w0)(p)(k)(c)(hw)(h0)(hr)(st)(Unit{})(Inl{({==}, ({==}, {==}))})((Unit{}, ((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{})))))(ids)(ids)(Dr.told(g, cs, w))(grew(j, g, q, cs))(Inl{{==}})(Inl{{==}})(on)(h)
