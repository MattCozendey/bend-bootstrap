# Build: every function has the right origin
# ==========================================
#
# The module of a book is that of the program of its walk (walk_book.bend). Read back, it has
# the functions of this program (walk_module.bend), and each home of it has the object that
# the compiler makes of its def.

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/bytes.bend as By
import ../../shared/wasm/num.bend as Nw
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../impl.bend as Bd
import ../spec.bend as Sp
import ../program.bend as Bp
import ./kit.bend as K
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ./walk_ends.bend as E
import ./walk_ok.bend as O
import ./walk_book.bend as Wb
import ./walk_prog.bend as Wp
import ./walk_module.bend as Mo
import ./walk_same.bend as Sa
import ./walk_sound.bend as So

# Programs, read back
# -------------------

# what the laws of the numbers say of the size, for any functions ss
def small.of(+ss: List<&2, Nu.Slot>, h: {Nw.fits(27n, List.length(&2, Nu.Slot, ss)) == True{} : Bool} & {Nw.fits(32n, Nat.add(5n, Nu.Slots.size(ss))) == True{} : Bool} &
  {Nw.fits(32n, Nat.add(11n, List.length(&2, Word(8n), By.Uleb.nat(Nu.Slots.count(ss), Nu.Slots.names(ss, 0))))) == True{} : Bool} & {U32.is_lt(Nu.Slots.top(ss, 0), 32768) == True{} : Bool}) -> Mo.Small(ss):
  (a, (b, (c, d))) = h
  (a, (b, (c, d)))

def functions.of(+l: Lk.Linked, +rt: Ob.Obj, +ps: List<&2, Nu.Part>) -> {Sp.Slots.functions(Nu.Linked.slots(l), rt, ps, l) == Sp.Linked.functions(l, rt, ps) : List<&2, Sp.Function>}:
  {==}

# each function of the program of the homes ps is one of them, or of rt
def Known(+rt: Ob.Obj, +ps: List<&2, Nu.Part>) -> Data:
  So.Slots.known(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Con{Nu.Part{Nt.Home.rt{}, rt}, ps})

def linked.read(+rt: Ob.Obj, +ps: List<&2, Nu.Part>, +new: {Nu.Parts.are_new(ps, [Nu.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +fits: {Lk.Linked.fits(Nu.Parts.linked(rt, ps)) == True{} : Bool},
  known: So.Slots.known(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Con{Nu.Part{Nt.Home.rt{}, rt}, ps}), sized: So.Parts.sized(Con{Nu.Part{Nt.Home.rt{}, rt}, ps})) ->
  {Sp.Module.functions(Lk.Linked.bytes(Nu.Parts.linked(rt, ps))) == Some{Sp.Linked.functions(Nu.Parts.linked(rt, ps), rt, ps)} : Maybe<&2, List<&2, Sp.Function>>}:
  %functions.of(Nu.Parts.linked(rt, ps), rt, ps) : {Sp.Module.functions(Lk.Linked.bytes(Nu.Parts.linked(rt, ps))) == Some{_} : Maybe<&2, List<&2, Sp.Function>>}
  %Equal.sym(List<&2, Word(8n)>, Lk.Linked.bytes(Nu.Parts.linked(rt, ps)), Nu.Slots.module(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, Nu.Parts.linked(rt, ps)), Nu.the_module_is_its_functions(rt, ps, new, fits)) :
    {Sp.Module.functions(_) == Some{Sp.Slots.functions(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, Nu.Parts.linked(rt, ps))} : Maybe<&2, List<&2, Sp.Function>>}
  Mo.slots.read(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), rt, ps, Nu.Parts.linked(rt, ps), So.slots.sized(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Con{Nu.Part{Nt.Home.rt{}, rt}, ps}, known, sized),
    small.of(Nu.Linked.slots(Nu.Parts.linked(rt, ps)), Nu.a_module_that_fits_is_small(rt, ps, new, fits)))
