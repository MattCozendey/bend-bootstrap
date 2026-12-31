# lanes: after the way back the lane still has its variables
# ==========================================================
#
# Known of lanes_lane.bend, after the pass in which the first lane goes back (lanes_home_pass.bend): the variables that no code changes are what the first code made them, and those that are words of the slice too follow the new words.
# The mode is off and no place is parked: Back.go of ../../Machine/group.bend sets the variable and the word.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/back_flat_text.bend as Hf
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/marks.bend as Mx
import ../../Machine/proofs/stores.bend as Sx
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/writes.bend as Wr
import ./lanes_home_kept.bend as Hk
import ./lanes_home_turn.bend as H2
import ./lanes_home_turn_proof.bend as Hq
import ./lanes_lane.bend as La
import ./lanes_lets.bend as Le
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_steps.bend as Ls

def Rs(+two: Nat) -> A.Areas():
  H2.Areas(Ln.Halves(two), two)

def Vs() -> Data:
  List<&2, U32>

# the variables after the turn
def Vars(+flat: Bool, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +z: U32, +le: U32) -> Vs():
  H2.Vars(flat, Ln.Halves(two), two, z, Hk.link(bs, two, U32.add(G.At.back(), 1)), le, vs)

# The buffers after the turn, before the lane saves its words
# -----------------------------------------------------------

def Tops(+bs: Mm.Buffers, +two: Nat) -> V.Cells():
  H2.All(H2.Saves.top(Hk.Saves.of(bs, two)), H2.Words.back(Hk.Olds.of(bs, two)))

def Mid(+bs: Mm.Buffers, +two: Nat, +cs: Mm.Buffers, +i: U32, +j: U32) -> Data:
  Gc.And(C.Kept(bs, cs, i, j), Gc.And(V.All(Tops(bs, two), Rs(two), 0, cs), {Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}))

def mid.of(+flat: Bool, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +i: U32, +j: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds), h: Hp.Ex(Mm.Buffers, c2 => Hp.Ex(Mm.Buffers, d2 => H2.After(flat, vs, bs, Ln.Halves(two), two, 0, n, z, Hk.Olds.of(bs, two), Hk.Saves.of(bs, two), le, i, j, c2, d2)))) -> Mid(bs, two, cs, i, j):
  match r h:
    case Tuple{+r1, +r2} Tuple{+c2, Tuple{+d2, Tuple{+q1, Tuple{+q2, Tuple{+al, Tuple{_, Tuple{Tuple{+k1, _}, Tuple{_, Tuple{+b3, _}}}}}}}}}:
      %Hq.one(T.Code(H2.Turn.code(), n, vs, bs), Vars(flat, vs, bs, two, z, le), c2, cs, q1, r1) : Mid(bs, two, _, i, j)
      (k1, (al, b3))

# LEMMA mid. i, j: a word that the turn does not write
def mid(+flat: Bool, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +i: U32, +j: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +nz: {Sx.Not(Hf.Zeros(), i, j) == True{} : Bool}, +mi: R.Miss(H2.All(Hk.Saves.of(bs, two), H2.Words(Hk.Olds.of(bs, two))), Rs(two), 0, i, j), +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds)) -> Mid(bs, two, cs, i, j):
  mid.of(flat, vs, bs, two, n, tb, k, z, le, i, j, cs, ds, r, Hk.turn(flat, vs, bs, two, n, tb, k, z, le, i, j, Hq.arrays.at(flat, bs, 5, 0, i, j, nz, Hk.ready.arrays(flat, vs, bs, two, n, tb, k, z, le, h)), mi, h))

def mid.kept(+bs: Mm.Buffers, +two: Nat, +cs: Mm.Buffers, +i: U32, +j: U32, h: Mid(bs, two, cs, i, j)) -> {Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}:
  match h:
    case (k, _):
      K.p2.fst({Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}, {Wr.Size(cs, i) == Wr.Size(bs, i) : Maybe<&2, U32>}, k)

def mid.all(+bs: Mm.Buffers, +two: Nat, +cs: Mm.Buffers, +i: U32, +j: U32, h: Mid(bs, two, cs, i, j)) -> V.All(Tops(bs, two), Rs(two), 0, cs):
  match h:
    case (_, (a, _)):
      a

def mid.code(+bs: Mm.Buffers, +two: Nat, +cs: Mm.Buffers, +i: U32, +j: U32, h: Mid(bs, two, cs, i, j)) -> {Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}:
  match h:
    case (_, (_, b)):
      b

# the word q behind the machine
def Addr(+two: Nat, +q: U32) -> U32:
  A.Addr(Rs(two), 0, 1n, q)

def mid.link(+flat: Bool, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +q: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +g: {Hq.Clear(H2.All(Hk.Saves.of(bs, two), H2.Words(Hk.Olds.of(bs, two))), Rs(two), 1n, q) == True{} : Bool}, +hq: {A.Has(Rs(two), 1n, q) == True{} : Bool}, +nz: {Sx.Not(Hf.Zeros(), 0, Addr(two, q)) == True{} : Bool}, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds)) -> {Me.Read(cs, 0, Addr(two, q)) == Me.Read(bs, 0, Addr(two, q)) : Maybe<&2, U32>}:
  mid.kept(bs, two, cs, 0, Addr(two, q), mid(flat, vs, bs, two, n, tb, k, z, le, 0, Addr(two, q), cs, ds, nz, Hq.missed(H2.All(Hk.Saves.of(bs, two), H2.Words(Hk.Olds.of(bs, two))), Rs(two), 0, 1n, q, Hk.ready.fine(flat, vs, bs, two, n, tb, k, z, le, h), hq, g), h, r))

# the word 2 of control: how many turns a dispatch has
def mid.turns(+flat: Bool, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +h: Hk.Ready(flat, vs, bs, two, n, tb, k, z, le), r: Hk.Runs(flat, vs, bs, two, n, tb, k, z, le, cs, ds)) -> {Me.Read(cs, 0, 2) == Me.Read(bs, 0, 2) : Maybe<&2, U32>}:
  mid.kept(bs, two, cs, 0, 2, mid(flat, vs, bs, two, n, tb, k, z, le, 0, 2, cs, ds, {==}, Hq.missed(H2.All(Hk.Saves.of(bs, two), H2.Words(Hk.Olds.of(bs, two))), Rs(two), 0, 0n, 2, Hk.ready.fine(flat, vs, bs, two, n, tb, k, z, le, h), {==}, {==}), h, r))

# a word that the turn wrote
def mid.got(+bs: Mm.Buffers, +two: Nat, +cs: Mm.Buffers, +q: U32, +v: A.Val, +f: {V.Find(Tops(bs, two), 1n, q) == Some{v} : Maybe<&2, A.Val>}, al: V.All(Tops(bs, two), Rs(two), 0, cs)) -> {Me.Read(cs, 0, Addr(two, q)) == Some{A.Real(v, Rs(two))} : Maybe<&2, U32>}:
  K.p2.fst({Me.Read(cs, 0, Addr(two, q)) == Some{A.Real(v, Rs(two))} : Maybe<&2, U32>}, {A.Has(Rs(two), 1n, q) == True{} : Bool}, V.find(Tops(bs, two), 1n, q, v, Rs(two), 0, cs, al, f))

# The variables that stay
# -----------------------

def Keep() -> List<&2, U32>:
  [G.Me(), G.Base(), G.Turns(), Ma.Two(), G.Rel(), G.On(), G.Bank(), G.Vars(), G.Piece()]

def Carried(+vs0: Vs(), +ws: Vs()) -> Data:
  To.Kept(Keep(), vs0, ws)

# LEMMA. From before the head of the turn to after it
def carried(+vs0: Vs(), +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, hf: {T.Code(La.Fetch.code(), 0, vs0, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}, r1: {T.Code(H2.Turn.code(), 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Carried(vs0, ws):
  To.kept(G.Group.slice(H2.Turn.code()), 0, 0, 0, Keep(), vs0, vs, bs, Me.St{ws, cs}, r1, {==}, To.kept(G.Group.slice(La.Fetch.code()), 0, 0, 0, Keep(), vs0, vs0, bs, Me.St{vs, bs}, hf, {==}, To.kept.all(Keep(), vs0)))

def len(+vs0: Vs(), +vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, hf: {T.Code(La.Fetch.code(), 0, vs0, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}, r1: {T.Code(H2.Turn.code(), 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {List.length(&2, U32, ws) == List.length(&2, U32, vs0) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), List.length(&2, U32, vs0), (%r1 : Ls.Same(vs, _); Ls.same(G.Group.slice(H2.Turn.code()), 0, 0, 0, vs, bs)), (%hf : Ls.Same(vs0, _); Ls.same(G.Group.slice(La.Fetch.code()), 0, 0, 0, vs0, bs)))

# The words of the slice, as the lane reads them
# ----------------------------------------------

def At(+q: U32) -> Sh.Exp:
  G.Group.index(0, Ma.Add(G.V(G.Rel()), Ma.K(q)))

def Said(+q: U32) -> Sh.Exp:
  Sh.Exp.at{0, At(q)}

def at(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +q: U32, +hb: {Le.Var(vs, G.Base()) == Some{0} : Maybe<&2, U32>}, +hr: {Le.Var(vs, G.Rel()) == Some{U32.add(A.First(Rs(two), 1n), 0)} : Maybe<&2, U32>}) -> {Le.Val(At(q), 0, vs, bs) == Some{Addr(two, q)} : Maybe<&2, U32>}:
  +f = {A.First(Rs(two), 1n) : U32}
  %Equal.sym(Maybe<&2, U32>, Le.Var(vs, G.Base()), Some{0}, hb) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Le.Var(vs, G.Rel()), +c => Maybe.bind(&2, U32, U32, Some{q}, b => Me.Bin.eval(Sh.Bin.add{}, c, b))), b => Me.Bin.eval(Sh.Bin.add{}, a, b))) == Some{Addr(two, q)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Le.Var(vs, G.Rel()), Some{U32.add(f, 0)}, hr) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Some{q}, b => Me.Bin.eval(Sh.Bin.add{}, c, b))), b => Me.Bin.eval(Sh.Bin.add{}, 0, b)) == Some{Addr(two, q)} : Maybe<&2, U32>}
  %Equal.sym(U32, U32.add(f, 0), f, Gr.zero(f)) : {Some{U32.add(0, U32.add(_, q))} == Some{Addr(two, q)} : Maybe<&2, U32>}
  {==}

def word(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +q: U32, +x: U32, +hb: {Le.Var(vs, G.Base()) == Some{0} : Maybe<&2, U32>}, +hr: {Le.Var(vs, G.Rel()) == Some{U32.add(A.First(Rs(two), 1n), 0)} : Maybe<&2, U32>}, h: {Me.Read(bs, 0, Addr(two, q)) == Some{x} : Maybe<&2, U32>}) -> {Le.Val(Said(q), 0, vs, bs) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Le.Val(At(q), 0, vs, bs), Some{Addr(two, q)}, at(two, vs, bs, q, hb, hr)) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, 0, j)) == Some{x} : Maybe<&2, U32>}
  h

# what is the same of such a word in two states
def same(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +q: U32, +hb: {Le.Var(vs, G.Base()) == Some{0} : Maybe<&2, U32>}, +hr: {Le.Var(vs, G.Rel()) == Some{U32.add(A.First(Rs(two), 1n), 0)} : Maybe<&2, U32>}, +sb: {Le.Var(ws, G.Base()) == Le.Var(vs, G.Base()) : Maybe<&2, U32>}, +sr: {Le.Var(ws, G.Rel()) == Le.Var(vs, G.Rel()) : Maybe<&2, U32>}, h: {Me.Read(cs, 0, Addr(two, q)) == Me.Read(bs, 0, Addr(two, q)) : Maybe<&2, U32>}) ->
  Le.Agree(Said(q), 0, vs, bs, ws, cs):
  ((sb, (sr, Unit{})), (Addr(two, q), (at(two, vs, bs, q, hb, hr), h)))
