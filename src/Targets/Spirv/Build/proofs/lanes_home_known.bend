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

def said(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +q: U32, +x: U32, +hb: {Le.Var(vs, G.Base()) == Some{0} : Maybe<&2, U32>}, +hr: {Le.Var(vs, G.Rel()) == Some{U32.add(A.First(Rs(two), 1n), 0)} : Maybe<&2, U32>}, h: {Me.Read(bs, 0, Addr(two, q)) == Some{x} : Maybe<&2, U32>}) -> {Le.Val(Said(q), 0, vs, bs) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Le.Val(At(q), 0, vs, bs), Some{Addr(two, q)}, at(two, vs, bs, q, hb, hr)) : {Maybe.bind(&2, U32, U32, _, j => Me.Read(bs, 0, j)) == Some{x} : Maybe<&2, U32>}
  h

# what is the same of such a word in two states
def same(+two: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +q: U32, +hb: {Le.Var(vs, G.Base()) == Some{0} : Maybe<&2, U32>}, +hr: {Le.Var(vs, G.Rel()) == Some{U32.add(A.First(Rs(two), 1n), 0)} : Maybe<&2, U32>}, +sb: {Le.Var(ws, G.Base()) == Le.Var(vs, G.Base()) : Maybe<&2, U32>}, +sr: {Le.Var(ws, G.Rel()) == Le.Var(vs, G.Rel()) : Maybe<&2, U32>}, h: {Me.Read(cs, 0, Addr(two, q)) == Me.Read(bs, 0, Addr(two, q)) : Maybe<&2, U32>}) ->
  Le.Agree(Said(q), 0, vs, bs, ws, cs):
  ((sb, (sr, Unit{})), (Addr(two, q), (at(two, vs, bs, q, hb, hr), h)))

# The variables after it
# ----------------------

def fixed.agrees(+vs0: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +rd2: {Me.Read(cs, 0, 2) == Me.Read(bs, 0, 2) : Maybe<&2, U32>}, +rd3: {Me.Read(cs, 3, 4) == Me.Read(bs, 3, 4) : Maybe<&2, U32>}, ca: Carried(vs0, ws)) -> Le.Agrees(La.Fixed.code(), 0, vs0, bs, ws, cs):
  match ca:
    case Tuple{+k0, Tuple{+k1, Tuple{+k2, Tuple{+k3, Tuple{+k4, Tuple{+k5, Tuple{+k6, Tuple{+k7, Tuple{+k8, _}}}}}}}}}:
      ((Unit{}, Equal.sym(Maybe<&2, U32>, Le.Var(vs0, G.Me()), Le.Var(ws, G.Me()), k0)), (((Unit{}, (Unit{}, ((Unit{}, (4, ({==}, rd3))), Unit{}))), Equal.sym(Maybe<&2, U32>, Le.Var(vs0, G.Base()), Le.Var(ws, G.Base()), k1)), (((Unit{}, (2, ({==}, rd2))), Equal.sym(Maybe<&2, U32>, Le.Var(vs0, G.Turns()), Le.Var(ws, G.Turns()), k2)), (((Unit{}, (4, ({==}, rd3))), Equal.sym(Maybe<&2, U32>, Le.Var(vs0, Ma.Two()), Le.Var(ws, Ma.Two()), k3)), (((Unit{}, (Equal.sym(Maybe<&2, U32>, Le.Var(vs0, Ma.Two()), Le.Var(ws, Ma.Two()), k3), Unit{})), Equal.sym(Maybe<&2, U32>, Le.Var(vs0, G.Rel()), Le.Var(ws, G.Rel()), k4)), ((Unit{}, Equal.sym(Maybe<&2, U32>, Le.Var(vs0, G.On()), Le.Var(ws, G.On()), k5)), Unit{}))))))

def code.word(+bs: Mm.Buffers, +cs: Mm.Buffers, h: {Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}) -> {Me.Read(cs, 3, 4) == Me.Read(bs, 3, 4) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, 4)), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), h)

# LEMMA fixed
def fixed(+vs0: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +r0: L.Room(vs0), +rd2: {Me.Read(cs, 0, 2) == Me.Read(bs, 0, 2) : Maybe<&2, U32>}, +rd3: {Me.Read(cs, 3, 4) == Me.Read(bs, 3, 4) : Maybe<&2, U32>}, ca: Carried(vs0, ws), h: {Me.Code.run(La.Fixed.code(), 0, 0, 0, vs0, bs) == Some{Me.St{vs0, bs}} : Maybe<&2, Me.St>}) -> {Me.Code.run(La.Fixed.code(), 0, 0, 0, ws, cs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}:
  Le.run(La.Fixed.code(), 0, ws, cs, {==}, Le.lets(La.Fixed.code(), 0, vs0, bs, ws, cs, fixed.agrees(vs0, ws, bs, cs, rd2, rd3, ca), Le.of(La.Fixed.code(), 0, vs0, bs, r0, {==}, h)))

# the two variables that Back.go sets
def zeros(flat: Bool, b: Bool, +o0: H2.Olds, +two: Nat, +z: U32, +le: U32, +ps: V.Cells()) -> Gc.And({V.Sx(Ma.V(G.Mode()), H2.Sets.left(b, le, H2.Sets.top(z, H2.Sets.go(flat, two, z, H2.Olds.fn(o0)))), H2.Facts(flat, 0, two, le), ps, Rs(two)) == Some{A.Num{G.Mode.off()}} : Maybe<&2, A.Val>}, {V.Sx(Ma.V(G.Aside()), H2.Sets.left(b, le, H2.Sets.top(z, H2.Sets.go(flat, two, z, H2.Olds.fn(o0)))), H2.Facts(flat, 0, two, le), ps, Rs(two)) == Some{A.Num{0}} : Maybe<&2, A.Val>}):
  match flat b:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      ({==}, {==})

def set.of(+flat: Bool, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +e: Sh.Exp, +v: A.Val, h: Hk.Ready(flat, vs, bs, two, 0, tb, k, z, le), +al: V.All(Tops(bs, two), Rs(two), 0, cs), f: {V.Sx(e, H2.Sets.left(U32.is_ne(le, 0), le, H2.Sets.top(z, H2.Sets.go(flat, two, z, H2.Olds.fn(Hk.Olds.of(bs, two))))), H2.Facts(flat, 0, two, le), Tops(bs, two), Rs(two)) == Some{v} : Maybe<&2, A.Val>}) -> {V.Num(e, 0, Vars(flat, vs, bs, two, z, le), cs) == Some{A.Real(v, Rs(two))} : Maybe<&2, U32>}:
  match h:
    case (_, (_, (+t, (+lg, (+r, (+hf, _)))))):
      +b = {U32.is_ne(le, 0) : Bool}
      +o0 = {Hk.Olds.of(bs, two) : H2.Olds}
      R.value(e, 0, H2.Sets(flat, two, z, H2.Olds.fn(o0), le), vs, H2.Facts(flat, 0, two, le), Tops(bs, two), cs, Rs(two), 0, v, r, Hk.fine(two, bs, t, lg), (hf, (Hq.ok.left(flat, b, o0, Ln.Halves(two), two, z, le), (Hq.base.left(flat, b, o0, vs, Ln.Halves(two), two, 0, z, le, Hq.facts.base(flat, vs, Ln.Halves(two), two, 0, le, hf)), al))), f)

def Two.vars(+ws: Vs()) -> Data:
  Gc.And({Le.Var(ws, G.Mode()) == Some{G.Mode.off()} : Maybe<&2, U32>}, {Le.Var(ws, G.Aside()) == Some{0} : Maybe<&2, U32>})

def two.of(+flat: Bool, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +h: Hk.Ready(flat, vs, bs, two, 0, tb, k, z, le), +al: V.All(Tops(bs, two), Rs(two), 0, cs), f: Gc.And({V.Sx(Ma.V(G.Mode()), H2.Sets.left(U32.is_ne(le, 0), le, H2.Sets.top(z, H2.Sets.go(flat, two, z, H2.Olds.fn(Hk.Olds.of(bs, two))))), H2.Facts(flat, 0, two, le), Tops(bs, two), Rs(two)) == Some{A.Num{G.Mode.off()}} : Maybe<&2, A.Val>}, {V.Sx(Ma.V(G.Aside()), H2.Sets.left(U32.is_ne(le, 0), le, H2.Sets.top(z, H2.Sets.go(flat, two, z, H2.Olds.fn(Hk.Olds.of(bs, two))))), H2.Facts(flat, 0, two, le), Tops(bs, two), Rs(two)) == Some{A.Num{0}} : Maybe<&2, A.Val>})) -> Two.vars(Vars(flat, vs, bs, two, z, le)):
  match f:
    case (a, b):
      (set.of(flat, vs, bs, two, tb, k, z, le, cs, Ma.V(G.Mode()), A.Num{G.Mode.off()}, h, al, a), set.of(flat, vs, bs, two, tb, k, z, le, cs, Ma.V(G.Aside()), A.Num{0}, h, al, b))

# LEMMA words
def words.of(+vs0: Vs(), +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +hb: {Le.Var(vs0, G.Base()) == Some{0} : Maybe<&2, U32>}, +hr: {Le.Var(vs0, G.Rel()) == Some{U32.add(A.First(Rs(two), 1n), 0)} : Maybe<&2, U32>}, +p: {Me.Read(cs, 0, Addr(two, G.At.parity())) == Me.Read(bs, 0, Addr(two, G.At.parity())) : Maybe<&2, U32>}, +c: {Me.Read(cs, 0, Addr(two, G.At.class())) == Me.Read(bs, 0, Addr(two, G.At.class())) : Maybe<&2, U32>}, +mo: {Me.Read(cs, 0, Addr(two, G.At.mode())) == Some{G.Mode.off()} : Maybe<&2, U32>}, +pk: {Me.Read(cs, 0, Addr(two, G.At.park())) == Some{0} : Maybe<&2, U32>}, tv: Two.vars(ws), ca: Carried(vs0, ws), h: Le.Lets(G.Group.slice(La.Words.code(0n)), 0, vs0, bs)) -> Le.Lets(G.Group.slice(La.Words.code(0n)), 0, ws, cs):
  match tv ca h:
    case Tuple{vm, va} Tuple{+k0, Tuple{+k1, Tuple{+k2, Tuple{+k3, Tuple{+k4, Tuple{+k5, Tuple{+k6, Tuple{+k7, Tuple{+k8, _}}}}}}}}} Tuple{h1, Tuple{_, Tuple{_, Tuple{h4, _}}}}:
      +sb = Equal.sym(Maybe<&2, U32>, Le.Var(vs0, G.Base()), Le.Var(ws, G.Base()), k1)
      +sr = Equal.sym(Maybe<&2, U32>, Le.Var(vs0, G.Rel()), Le.Var(ws, G.Rel()), k4)
      +yb = Equal.trans(Maybe<&2, U32>, Le.Var(ws, G.Base()), Le.Var(vs0, G.Base()), Some{0}, sb, hb)
      +yr = Equal.trans(Maybe<&2, U32>, Le.Var(ws, G.Rel()), Le.Var(vs0, G.Rel()), Some{U32.add(A.First(Rs(two), 1n), 0)}, sr, hr)
      (Le.one(G.Bank(), Said(G.At.parity()), 0, vs0, bs, ws, cs, same(two, vs0, bs, ws, cs, G.At.parity(), hb, hr, sb, sr, p), Equal.sym(Maybe<&2, U32>, Le.Var(vs0, G.Bank()), Le.Var(ws, G.Bank()), k6), h1), ((G.Mode.off(), (said(two, ws, cs, G.At.mode(), G.Mode.off(), yb, yr, mo), vm)), ((0, (said(two, ws, cs, G.At.park(), 0, yb, yr, pk), va)),
        (Le.one(G.Piece(), Ma.Shift(Sh.Bin.shr{}, Ma.K(G.Helper.pages()), Said(G.At.class())), 0, vs0, bs, ws, cs, (Unit{}, (same(two, vs0, bs, ws, cs, G.At.class(), hb, hr, sb, sr, c), Unit{})), Equal.sym(Maybe<&2, U32>, Le.Var(vs0, G.Piece()), Le.Var(ws, G.Piece()), k8), h4), Unit{}))))

# where the slice is, by the variables before the turn
def base.at(+vs0: Vs(), +vs: Vs(), +flat: Bool, +two: Nat, +le: U32, +hf: L.Has.all(V.Un(H2.Facts(flat, 0, two, le), Rs(two)), vs), ca: To.Kept(Keep(), vs0, vs)) -> Gc.And({Le.Var(vs0, G.Base()) == Some{0} : Maybe<&2, U32>}, {Le.Var(vs0, G.Rel()) == Some{U32.add(A.First(Rs(two), 1n), 0)} : Maybe<&2, U32>}):
  match ca:
    case Tuple{+k0, Tuple{+k1, Tuple{+k2, Tuple{+k3, Tuple{+k4, Tuple{+k5, Tuple{+k6, Tuple{+k7, Tuple{+k8, _}}}}}}}}}:
      (Equal.trans(Maybe<&2, U32>, Le.Var(vs0, G.Base()), Le.Var(vs, G.Base()), Some{0}, k1, Hq.facts.base(flat, vs, Ln.Halves(two), two, 0, le, hf)), Equal.trans(Maybe<&2, U32>, Le.Var(vs0, G.Rel()), Le.Var(vs, G.Rel()), Some{U32.add(A.First(Rs(two), 1n), 0)}, k4, V.known(H2.Facts(flat, 0, two, le), vs, G.Rel(), A.Wrd{1n, 0}, Rs(two), hf, {==})))

def ready.facts(+flat: Bool, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, h: Hk.Ready(flat, vs, bs, two, 0, tb, k, z, le)) -> L.Has.all(V.Un(H2.Facts(flat, 0, two, le), Rs(two)), vs):
  match h:
    case (_, (_, (_, (_, (_, (hf, _)))))):
      hf

# LEMMA words: the words of the slice after the turn
def words(+flat: Bool, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, +vs0: Vs(), +cs: Mm.Buffers, +ds: Mm.Buffers, +hf: {T.Code(La.Fetch.code(), 0, vs0, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}, +h: Hk.Ready(flat, vs, bs, two, 0, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, 0, tb, k, z, le, cs, ds), +al: V.All(Tops(bs, two), Rs(two), 0, cs), ca: Carried(vs0, Vars(flat, vs, bs, two, z, le)), w: Le.Lets(G.Group.slice(La.Words.code(0n)), 0, vs0, bs), x: Gc.And({Le.Var(vs0, G.Base()) == Some{0} : Maybe<&2, U32>}, {Le.Var(vs0, G.Rel()) == Some{U32.add(A.First(Rs(two), 1n), 0)} : Maybe<&2, U32>})) -> Le.Lets(G.Group.slice(La.Words.code(0n)), 0, Vars(flat, vs, bs, two, z, le), cs):
  match x:
    case (+hb, +hr):
      words.of(vs0, Vars(flat, vs, bs, two, z, le), bs, cs, two, hb, hr, mid.link(flat, vs, bs, two, 0, tb, k, z, le, G.At.parity(), cs, ds, {==}, {==}, {==}, h, r), mid.link(flat, vs, bs, two, 0, tb, k, z, le, G.At.class(), cs, ds, {==}, {==}, {==}, h, r), mid.got(bs, two, cs, G.At.mode(), A.Num{G.Mode.off()}, {==}, al), mid.got(bs, two, cs, G.At.park(), A.Num{0}, {==}, al), two.of(flat, vs, bs, two, tb, k, z, le, cs, h, al, zeros(flat, U32.is_ne(le, 0), Hk.Olds.of(bs, two), two, z, le, Tops(bs, two))), ca, w)

def others.of(+vs0: Vs(), +ws: Vs(), +x: U32, +y: U32, ca: Carried(vs0, ws), h: {Le.Var(vs0, G.Bank()) == Some{x} : Maybe<&2, U32>}, g: {Le.Var(vs0, G.Vars()) == Some{y} : Maybe<&2, U32>}) -> Gc.And({Le.Var(ws, G.Bank()) == Some{x} : Maybe<&2, U32>}, {Le.Var(ws, G.Vars()) == Some{y} : Maybe<&2, U32>}):
  match ca:
    case Tuple{+k0, Tuple{+k1, Tuple{+k2, Tuple{+k3, Tuple{+k4, Tuple{+k5, Tuple{+k6, Tuple{+k7, Tuple{+k8, _}}}}}}}}}:
      ((%k6 : {_ == Some{x} : Maybe<&2, U32>}; h), (%k7 : {_ == Some{y} : Maybe<&2, U32>}; g))

def known.put(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs0: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, f: La.Holds(La.Fixed.code(), 0, Me.St{ws, cs}), w: La.Stays(La.Words.code(0n), 0, Me.St{ws, cs}), l: {List.length(&2, U32, ws) == List.length(&2, U32, M.Vars(d)) : Nat}, o: Gc.And({Le.Var(ws, G.Bank()) == Some{N.Other(La.Turn.r(t))} : Maybe<&2, U32>}, {Le.Var(ws, G.Vars()) == Some{Gr.U(M.Turn.w(t))} : Maybe<&2, U32>})) -> La.Known(La.Here{t, d, 0n, w0, most, a, j, bs0}, Me.St{ws, cs}):
  match o:
    case (b, v):
      (f, (w, (b, (v, l))))

def known.at(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs0: Mm.Buffers, +flat: Bool, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, +vs0: Vs(), +cs: Mm.Buffers, +ds: Mm.Buffers, +r0: L.Room(vs0), +hf: {T.Code(La.Fetch.code(), 0, vs0, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}, +h: Hk.Ready(flat, vs, bs, two, 0, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, 0, tb, k, z, le, cs, ds), +r1: {T.Code(H2.Turn.code(), 0, vs, bs) == Some{Me.St{Vars(flat, vs, bs, two, z, le), cs}} : Maybe<&2, Me.St>}, +mt: Mid(bs, two, cs, 0, 2), +ca: Carried(vs0, Vars(flat, vs, bs, two, z, le)), k0: La.Known(La.Here{t, d, 0n, w0, most, a, j, bs0}, Me.St{vs0, bs})) -> La.Known(La.Here{t, d, 0n, w0, most, a, j, bs0}, Me.St{Vars(flat, vs, bs, two, z, le), cs}):
  match k0:
    case (fx, (wd, (bk, (va, ln)))):
      known.put(t, d, w0, most, a, j, bs0, Vars(flat, vs, bs, two, z, le), cs, fixed(vs0, Vars(flat, vs, bs, two, z, le), bs, cs, r0, mid.kept(bs, two, cs, 0, 2, mt), code.word(bs, cs, mid.code(bs, two, cs, 0, 2, mt)), ca, fx),
        Le.run(G.Group.slice(La.Words.code(0n)), 0, Vars(flat, vs, bs, two, z, le), cs, {==}, words(flat, vs, bs, two, tb, k, z, le, vs0, cs, ds, hf, h, r, mid.all(bs, two, cs, 0, 2, mt), ca, Le.of(G.Group.slice(La.Words.code(0n)), 0, vs0, bs, r0, {==}, wd), base.at(vs0, vs, flat, two, le, ready.facts(flat, vs, bs, two, tb, k, z, le, h), To.kept(G.Group.slice(La.Fetch.code()), 0, 0, 0, Keep(), vs0, vs0, bs, Me.St{vs, bs}, hf, {==}, To.kept.all(Keep(), vs0))))),
        Equal.trans(Nat, List.length(&2, U32, Vars(flat, vs, bs, two, z, le)), List.length(&2, U32, vs0), List.length(&2, U32, M.Vars(d)), len(vs0, vs, Vars(flat, vs, bs, two, z, le), bs, cs, hf, r1), ln), others.of(vs0, Vars(flat, vs, bs, two, z, le), N.Other(La.Turn.r(t)), Gr.U(M.Turn.w(t)), ca, bk, va))

def runs.turn(+flat: Bool, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, r: Hk.Runs(flat, vs, bs, two, 0, tb, k, z, le, cs, ds)) -> {T.Code(H2.Turn.code(), 0, vs, bs) == Some{Me.St{Vars(flat, vs, bs, two, z, le), cs}} : Maybe<&2, Me.St>}:
  match r:
    case (a, _):
      a

# LEMMA KNOWN. vs0: the variables before the pass, vs: after its head
def known(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs0: Mm.Buffers, +flat: Bool, +vs: Vs(), +bs: Mm.Buffers, +two: Nat, +tb: U32, +k: U32, +z: U32, +le: U32, +vs0: Vs(), +cs: Mm.Buffers, +ds: Mm.Buffers, +r0: L.Room(vs0), +hf: {T.Code(La.Fetch.code(), 0, vs0, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}, +h: Hk.Ready(flat, vs, bs, two, 0, tb, k, z, le), +r: Hk.Runs(flat, vs, bs, two, 0, tb, k, z, le, cs, ds), k0: La.Known(La.Here{t, d, 0n, w0, most, a, j, bs0}, Me.St{vs0, bs})) -> La.Known(La.Here{t, d, 0n, w0, most, a, j, bs0}, Me.St{Vars(flat, vs, bs, two, z, le), cs}):
  +r1 = runs.turn(flat, vs, bs, two, tb, k, z, le, cs, ds, r)
  known.at(t, d, w0, most, a, j, bs0, flat, vs, bs, two, tb, k, z, le, vs0, cs, ds, r0, hf, h, r, r1, mid(flat, vs, bs, two, 0, tb, k, z, le, 0, 2, cs, ds, {==}, Hq.missed(H2.All(Hk.Saves.of(bs, two), H2.Words(Hk.Olds.of(bs, two))), Rs(two), 0, 0n, 2, Hk.ready.fine(flat, vs, bs, two, 0, tb, k, z, le, h), {==}, {==}), h, r), carried(vs0, vs, Vars(flat, vs, bs, two, z, le), bs, cs, hf, r1), k0)
