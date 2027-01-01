# The turn of the first lane, for the kinds plain and arrays
# ==========================================================
#
# These kinds change no mark (Mute of ./lanes_inside_mute.bend). When the turn of the machine ends on the slice, touches only what it may, and the word at its place is no goto_one with the mark (Did), then the turn of the lane ends too, and its plain turn is one of Plain of ./lanes_turn_head.bend: LEMMA act, Act of ./lanes_near_turning.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_must.bend as Mr
import ./lanes_lane.bend as L
import ./lanes_known_on.bend as Ko
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_turned.bend as Td
import ./lanes_inside_kind.bend as Ki
import ./lanes_turn_head.bend as Hd
import ./lanes_near_wide.bend as Wi
import ./lanes_near_turning.bend as Tu

def Vs() -> Data:
  List<&2, U32>

# What is asked of the turn of the machine
# ----------------------------------------

def There(+v: Mm.Buffers, +pc: U32) -> Data:
  Hp.Ex(U32, kw => Gc.And({Me.Read(v, 3, pc) == Some{kw} : Maybe<&2, U32>}, {U32.is_eq(U32.and(kw, 255), 194) == False{} : Bool}))

def Goes(+two: Nat, +vm: Vs(), +more: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And(Gt.Runs(Ma.Turn(), 0, 0, vm, v, ws, u), Ah.Looks(vm, more, v)), Mr.May(Gr.U(two), T.Code.touches(Ma.Turn(), 0, 0, 0, vm, v)))))

def Did(+two: Nat, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +pc: U32) -> Data:
  Gc.And(Goes(two, vm, more, v), There(v, pc))

# The turn of the lane
# --------------------

def Run(+vs: Vs(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Me.St, s => {Me.Code.run(G.Group.turn(), 0, 0, 0, vs, v) == Some{s} : Maybe<&2, Me.St>}>

def run.at(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +wd: U32, +me: U32, m: Gt.Mid, +full: Gt.Full(vm), own: Td.Mine(more, wd, me), mid: Gt.Mid.is(vm, v, m), q: Gt.Mid.quiet(m, more), +r: Gt.Runs(Ma.Turn(), 0, 0, vm, v, ws, u)) -> Run(Gt.Lane.vars(vm, more), v):
  match m own mid:
    case Gt.Mid{+k, +xs, +y, +ys, +z} Tuple{Tuple{Tuple{+g0, +a0}, _}, _} Tuple{+h, Tuple{+a, +c}}:
      (Me.St{Gt.Lane.vars(ws, Gt.Ops.more(Ma.Ops.all(), k, 0, more)), u}, Gt.turn.of(k, vm, more, v, xs, y, ys, z, ws, u, full, g0, a0, h, a, c, q, r))

def run(+l: Nat, +two: Nat, +wd: Nat, +q: L.Deed, +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, own: Ki.Own(l, two, wd, q, vm, more, bs, v), +mu: Mu.Mute(q), +r: Gt.Runs(Ma.Turn(), 0, 0, vm, v, ws, u), lo: Ah.Looks(vm, more, v)) -> Run(Gt.Lane.vars(vm, more), v):
  match own lo:
    case Tuple{Tuple{Tuple{Tuple{+se, +ln}, Tuple{+full, +mi}}, +dq}, _} Tuple{+m, Tuple{+mid, Tuple{+fr, +s}}}:
      +mu2 = {(%Equal.sym(L.Deed, L.Deed.of(Gr.U(l), Me.St{Gt.Lane.vars(vm, more), bs}), q, dq) : Mu.Mute(_); mu) : Mu.Mute(L.Deed.of(Gr.U(l), Me.St{Gt.Lane.vars(vm, more), bs}))}
      run.at(vm, more, v, ws, u, Gr.U(wd), Gr.U(l), m, full, mi, mid, Td.quiet(m, more, s, Mu.mute(Gr.U(l), vm, more, v, bs, Ko.Start(l, two), Ko.Size(two), Gr.U(wd), m, se, ln, full, K.p2.fst(Mu.Owns(more, Gr.U(wd)), Gt.Own(more, G.Me(), Gr.U(l)), mi), mid, fr, mu2)), r)

# The plain turn
# --------------

def plain(+n: U32, +two: Nat, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +full: Gt.Full(vm), +r: Gt.Runs(Ma.Turn(), 0, 0, vm, v, ws, u), +my: Mr.May(Gr.U(two), T.Code.touches(Ma.Turn(), 0, 0, 0, vm, v))) -> Hd.Plain(Ma.Turn(), n, two, Gt.Lane.vars(vm, more), v, Me.St{Gt.Lane.vars(ws, more), u}):
  Inr{(Gt.wide.run(Ma.Turn(), 0, 0, vm, more, v, ws, u, {==}, full, r), (%Wi.code(Ma.Turn(), 0, 0, vm, more, v, Gt.First(), ws, u, {==}, full, r) : Mr.May(Gr.U(two), _); my))}

def full.of(+l: Nat, +two: Nat, +wd: Nat, +q: L.Deed, +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, h: Ki.Own(l, two, wd, q, vm, more, bs, v)) -> Gt.Full(vm):
  match h:
    case Tuple{_, Tuple{+f, _}}:
      f

# LEMMA
def act(+l: Nat, +two: Nat, +wd: Nat, +q: L.Deed, +vm: Vs(), +more: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +pc: U32, +own: Ki.Own(l, two, wd, q, vm, more, bs, v), +mu: Mu.Mute(q), d: Did(two, vm, more, v, pc)) -> Tu.Act(two, Gt.Lane.vars(vm, more), v, pc):
  match own d:
    case +own Tuple{Tuple{+ws, Tuple{+u, Tuple{Tuple{+r, +lo}, +my}}}, Tuple{+kw, Tuple{+rd, +n}}}:
      (run(l, two, wd, q, vm, more, bs, v, ws, u, own, mu, r, lo), (Me.St{Gt.Lane.vars(ws, more), u}, (kw, (rd, (n, plain(U32.and(U32.and(kw, 255), 127), two, vm, more, v, ws, u, full.of(l, two, wd, q, vm, more, bs, v, own), r, my))))))
