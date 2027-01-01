# The engine: the linker after any turns
# ======================================
#
#   A  one_module                a program has one module, whatever the turns were
#   B  the_host_has_the_module   what a turn does not send is as it was
#      the_plain_program         the program of a book without the optimizer
#
# They follow from what a program is after any turns:
#
#   F  the_turns_*               its homes, objects, labels, pages and numbers

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/num_func.bend as F
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Targets/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../impl.bend as En
import ../core.bend as Co
import ../spec.bend as Sp
import ./sets.bend as St
import ./moves.bend as Mv
import ./ops.bend as Op
import ./turns.bend as Tn
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/turns.bend as Tu
import ./laws.bend as La

# A. One module for a program
# ---------------------------

# LAW: after any turns the module is that of the homes and the runtime alone. None{} when it
# is too large
law one_module:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  for right: Tn.Right(ts)
  for fair: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts))
  {Lk.Linked.module(Tn.Turns.linked(Con{t, ts})) == Lk.Linked.module(Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}))) : Maybe<&2, La.Bytes()>}

# B. The host has it
# ------------------

# LAW: after any turns the pieces of the host are the module, whatever it had before (ps)
law the_host_has_the_module:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  for right: Tn.Right(Con{t, ts})
  for +ps: List<&2, Lk.Piece>
  {Sp.Host.join(Tn.Turns.pieces(Con{t, ts}, ps)) == Lk.Linked.bytes(Tn.Turns.linked(Con{t, ts})) : La.Bytes()}

# The plain program
# -----------------

# the program of the engine st without the optimizer is this step from nothing
def Plain(+st: En.Engine, +n: Op.Seed<Ob.Obj>, +ds: List<&2, Bk.Def>, +es: List<&2, Be.Edit<Ob.Obj>>) -> Data:
  K.P2({Bui.Book.step(En.Engine.runtime(st), En.Engine.defs(st), Bd.Known.plain(En.Engine.known(st))) == Lk.Linked.step(Lk.Linked.empty(), La.Start(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), 0n, ds), es) : Lk.Step}, K.P2(Tu.Fair(Ob.Obj, es, Nil{}), {G.Reg.edits(Ob.Obj, es, Nil{}) == La.Fresh.homes(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Bui.Obj.homes, ~Bui.Obj.homes, ~Lk.Runtime.with, Op.Seed.runtime(Ob.Obj, n), 0n, ds) : G.Reg(Ob.Obj)}))

# LAW: without the optimizer an engine makes the program of a fresh compile too
law the_plain_program:
  for +n: Op.Seed<Ob.Obj>
  for +h: Op.Ops(Ob.Obj, Lk.Linked)
  for +ds: List<&2, Bk.Def>
  for same: Op.Same(Ob.Obj, Lk.Linked, ds, h)
  Sigma<&2, &2, List<&2, Be.Edit<Ob.Obj>>, es => Plain(Op.run(~Tune.limits(), ~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Ob.Obj.of, ~Bui.Obj.homes, ~En.Link.none, h, n), n, ds, es)>

# F. After any turns
# ------------------
#
# The turn t comes after turns ts that are right. Its own program can be too large

def Comes(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> Data:
  K.P2(Tn.Right(ts), Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)))

# the program l has fewer than 2^27 functions
def Few(+l: Lk.Linked) -> Data:
  {N.fits(27n, Lk.Linked.count(l)) == True{} : Bool}

# the program of these homes from nothing
def Alone(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> Lk.Linked:
  Nb.Parts.linked(Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}))

# LAW: the homes are in their order
law the_turns_order:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  for comes: Comes(t, ts)
  G.Is(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}))

# LAW: each of them is there once, and none is the runtime
law the_turns_new:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  for comes: Comes(t, ts)
  {Nb.Parts.are_new(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), [Pt.Part{Nt.Home.rt{}, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t)}]) == True{} : Bool}

# LAW: from nothing they make the same homes
law the_turns_homes:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  for comes: Comes(t, ts)
  {Sa.Homes.of(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})) == Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}) : G.Reg(Ob.Obj)}

# LAW: the program has the runtime of the last turn
law the_turns_runtime:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  {Lk.Linked.runtime(Tn.Turns.linked(Con{t, ts})) == Tn.Turn.runtime(Ob.Obj, Ob.Obj, t) : Ob.Obj}

# LAW: it has the object of each home
law the_turns_objects:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  for comes: Comes(t, ts)
  for +h: Nt.Home
  for side: {Tu.Home.is_def(h) == True{} : Bool}
  {Me.Its(Lk.Linked.members(Tn.Turns.linked(Con{t, ts})), h) == G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h) : Maybe<&2, Ob.Obj>}

# LAW: it has as many functions as they have
law the_turns_count:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  for comes: Comes(t, ts)
  {Lk.Linked.count(Tn.Turns.linked(Con{t, ts})) == Sa.Count(Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})) : Nat}

# LAW: the labels with the bits c are those of the homes and the runtime
law the_turns_labels:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  for comes: Comes(t, ts)
  for +c: U32
  {Lb.Labels.at(Lk.Linked.labels(Tn.Turns.linked(Con{t, ts})), c) == Lb.Labels.at(Lk.Linked.labels(Alone(t, ts)), c) : List<&2, Lb.Use>}

# LAW: and so are those that are not the first with their bits
law the_turns_others:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  for comes: Comes(t, ts)
  {Lb.Labels.others(Lk.Linked.labels(Tn.Turns.linked(Con{t, ts}))) == Lb.Labels.others(Lk.Linked.labels(Alone(t, ts))) : List<&2, List<&2, Word(8n)>>}

# LAW: the pages are those of the homes
law the_turns_pages:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  for comes: Comes(t, ts)
  for few: Few(Tn.Turns.linked(Con{t, ts}))
  Sa.Paged(Lk.Pages.depth(), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts}))

# LAW: each function has the number of its slot; 0 when the program does not have it
law the_turns_numbers:
  for +t: Tn.Turn(Ob.Obj, Ob.Obj)
  for +ts: Tn.Turns(Ob.Obj, Ob.Obj)
  for comes: Comes(t, ts)
  for few: Few(Tn.Turns.linked(Con{t, ts}))
  for +h: Nt.Home
  for side: {Tu.Home.is_def(h) == True{} : Bool}
  for +u: Nat
  for low: {N.fits(32n, u) == True{} : Bool}
  for +b: Ob.Body
  {Nb.Num.fn(Tn.Turns.linked(Con{t, ts}), h, u) == Sa.Where(Tn.Turns.linked(Con{t, ts}), F.Fn(h, u, b)) : U32}
