# What a lane that works again knows, and that its turn begins
# ============================================================
#
# LEMMA now: Now(True) of ./lanes_left_law.bend, from the pass and the save of ./lanes_again_runs.bend and from the state behind the save. What the pass leaves in control is as it was, but for the link 17 (Passed of ./lanes_back_save.bend).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/numop.bend as Qz
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as Arz
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leave_end_text.bend as Et
import ../../Machine/proofs/left_goes.bend as Lg
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/operand.bend as Orx
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as Aa
import ./lanes_again_has.bend as Ah
import ./lanes_again_runs.bend as Ru
import ./lanes_back_save.bend as Sb
import ./lanes_first_knows.bend as Fk
import ./lanes_ghost.bend as Gh
import ./lanes_gives_now.bend as Gn
import ./lanes_gives_two.bend as Gt
import ./lanes_kept_back.bend as Kb
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_left_case.bend as Ca
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lf
import ./lanes_left_law.bend as Ll
import ./lanes_left_starts.bend as Lc
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_noted_left.bend as Nl
import ./lanes_now.bend as N
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rests_first.bend as Fr
import ./lanes_rests_known.bend as Kn
import ./lanes_run_lens.bend as Rl2
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wy
import ./lanes_waits_now.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_waits_rds.bend as Rd
import ./lanes_waits_save.bend as Wa

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def Not(b: Bool) -> Data:
  {b == False{} : Bool}

# A word of control behind the pass
# ---------------------------------

def one.not(+two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +j: U32, +ne: Not(U32.is_eq(j, Sb.L17(two, l))), h: Sb.One(two, l, u, c1, j)) -> {Me.Read(c1, 0, j) == Me.Read(u, 0, j) : Mu()}:
  match h:
    case Inl{+e}:
      K.ff({Me.Read(c1, 0, j) == Me.Read(u, 0, j) : Mu()}, Equal.trans(Bool, False{}, U32.is_eq(j, Sb.L17(two, l)), True{}, Equal.sym(Bool, U32.is_eq(j, Sb.L17(two, l)), False{}, ne), e))
    case Inr{+e}:
      e

def at.if(q: Bool, +p: Nat, +i: Nat, +two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +e: {Nat.is_eq(i, p) == q : Bool}, h: {Nat.is_lt(i, 1n+p) == True{} : Bool}, x: Sb.One(two, l, u, c1, Gr.U(p)), r: {Nat.is_lt(i, p) == True{} : Bool} -> Sb.One(two, l, u, c1, Gr.U(i))) -> Sb.One(two, l, u, c1, Gr.U(i)):
  match q:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : Sb.One(two, l, u, c1, Gr.U(_))
      x
    case False{}:
      r(K.lt.before(i, p, h, e))

def at(n: Nat, +two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}, w: Sb.All(n, two, l, u, c1)) -> Sb.One(two, l, u, c1, Gr.U(i)):
  match n w:
    case 0n _:
      K.lt.zero(Sb.One(two, l, u, c1, Gr.U(i)), i, h)
    case 1n+(+p) Tuple{x, rest}:
      at.if(Nat.is_eq(i, p), p, i, two, l, u, c1, {==}, h, x, g => at(p, two, l, u, c1, i, g, rest))

def word.if(q: Bool, +two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +j: U32, +ne: Not(U32.is_eq(j, Sb.L17(two, l))), +s: {W.Size(u, 0) == W.Size(c1, 0) : Mu()}, w: Sb.All(Sa.Long(u, 0), two, l, u, c1), +e: {U32.is_lt(j, Maybe.default(&2, U32, W.Size(u, 0), 0)) == q : Bool}) -> {Me.Read(c1, 0, j) == Me.Read(u, 0, j) : Mu()}:
  match q:
    case True{}:
      one.not(two, l, u, c1, j, ne, (%Arz.as.nat(j) : Sb.One(two, l, u, c1, _); at(Sa.Long(u, 0), two, l, u, c1, U32.to_nat(j), Qz.lt.nat(j, Maybe.default(&2, U32, W.Size(u, 0), 0), e), w)))
    case False{}:
      Equal.trans(Mu(), Me.Read(c1, 0, j), None{}, Me.Read(u, 0, j), Pl.read.over(Mm.Buffers.at(c1, 0), j, (%s : {U32.is_lt(j, Maybe.default(&2, U32, _, 0)) == False{} : Bool}; e)), Equal.sym(Mu(), Me.Read(u, 0, j), None{}, Pl.read.over(Mm.Buffers.at(u, 0), j, e)))

def word(+two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +j: U32, +ne: Not(U32.is_eq(j, Sb.L17(two, l))), h: Sb.Passed(two, l, u, c1)) -> {Me.Read(c1, 0, j) == Me.Read(u, 0, j) : Mu()}:
  match h:
    case Tuple{Tuple{+s, _}, Tuple{_, Tuple{_, +w}}}:
      word.if(U32.is_lt(j, Maybe.default(&2, U32, W.Size(u, 0), 0)), two, l, u, c1, j, ne, s, w, {==})

# a word of the first slice is not the link 17 of a later lane
def first.not(+two: Nat, +k: Nat, +p: Nat, +ro: Re.Room(two), +hl: Gc.Le(2n+k, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two))) -> Not(U32.is_eq(Gr.U(p), Sb.L17(two, 1n+k))):
  +q = Nat.add(Sl.Slice.links(two), 17n)
  +e = {Gn.miss.if(U32.is_eq(Gn.Adr(two, 0n, p), Gn.Adr(two, 1n+k, q)), two, 1n+k, 0n, p, {==}, hl, {==}, hp, ro, Gn.first.hit(two, k, p, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hp))) : Not(U32.is_eq(Gn.Adr(two, 0n, p), Gn.Adr(two, 1n+k, q)))}
  %Gr.nat(Sl.Slice.links(two), 17n) : Not(U32.is_eq(Gr.U(p), U32.add(Ko.Start(1n+k, two), _)))
  %Equal.sym(U32, Gr.U(Nat.add(0n, p)), Gn.Adr(two, 0n, p), Gr.nat(0n, p)) : Not(U32.is_eq(_, Gn.Adr(two, 1n+k, q)))
  e

# a word of the first slice is as in cs
def low(+two: Nat, +k: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +c1: Mm.Buffers, +p: Nat, +x: U32, +ro: Re.Room(two), +hl: Gc.Le(2n+k, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +pa: Sb.Passed(two, 1n+k, Ru.U(cs, d), c1), +h: {Me.Read(cs, 0, Gr.U(p)) == Some{x} : Mu()}) -> {Me.Read(c1, 0, Gr.U(p)) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(c1, 0, Gr.U(p)), Me.Read(Ru.U(cs, d), 0, Gr.U(p)), Some{x}, word(two, 1n+k, Ru.U(cs, d), c1, Gr.U(p), first.not(two, k, p, ro, hl, hp), pa), Ru.ctl(cs, d, Gr.U(p), x, h))

def first.link(+two: Nat, +k: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +c1: Mm.Buffers, +q: Nat, +x: U32, +ro: Re.Room(two), +hl: Gc.Le(2n+k, 64n), +hq: Gc.Le(1n+q, 128n), +pa: Sb.Passed(two, 1n+k, Ru.U(cs, d), c1), +h: S.Link.is(cs, two, Gr.U(q), x)) -> S.Link.is(c1, two, Gr.U(q), x):
  +z = Sl.Slice.links(two)
  %Gr.nat(z, q) : {Me.Read(c1, 0, _) == Some{x} : Mu()}
  low(two, k, cs, d, c1, Nat.add(z, q), x, ro, hl, Sl.link.word(two, q, hq), pa, (%Equal.sym(U32, Gr.U(Nat.add(z, q)), U32.add(Gr.U(z), Gr.U(q)), Gr.nat(z, q)) : {Me.Read(cs, 0, _) == Some{x} : Mu()}; h))

def pieces(b: Bool, +two: Nat, +k: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +c1: Mm.Buffers, +x: U32, +ro: Re.Room(two), +hl: Gc.Le(2n+k, 64n), +pa: Sb.Passed(two, 1n+k, Ru.U(cs, d), c1), +h: S.Link.is(cs, two, U32.add(G.At.pieces(), Me.Bit(b)), x)) -> S.Link.is(c1, two, U32.add(G.At.pieces(), Me.Bit(b)), x):
  match b:
    case True{}:
      first.link(two, k, cs, d, c1, 1n+U32.to_nat(G.At.pieces()), x, ro, hl, {==}, pa, h)
    case False{}:
      first.link(two, k, cs, d, c1, U32.to_nat(G.At.pieces()), x, ro, hl, {==}, pa, h)

# the cells, and what the host wrote
def cell(+two: Nat, +l: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +c1: Mm.Buffers, +j: U32, +x: U32, +o: Gh.Only(cs, Ru.U(cs, d)), +h: {Me.Read(cs, 1, j) == Some{x} : Mu()}, pa: Sb.Passed(two, l, Ru.U(cs, d), c1)) -> {Me.Read(c1, 1, j) == Some{x} : Mu()}:
  match pa:
    case Tuple{Tuple{_, Tuple{+a, _}}, _}:
      +u = Ru.U(cs, d)
      Equal.trans(Mu(), Me.Read(c1, 1, j), Me.Read(u, 1, j), Some{x}, Equal.sym(Mu(), Me.Read(u, 1, j), Me.Read(c1, 1, j), Gh.same(c1, u, 1, j, a)), Equal.trans(Mu(), Me.Read(u, 1, j), Me.Read(cs, 1, j), Some{x}, Equal.sym(Mu(), Me.Read(cs, 1, j), Me.Read(u, 1, j), Gh.read(cs, u, j, o)), h))

def host(+two: Nat, +l: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +c1: Mm.Buffers, +j: U32, +x: U32, +h: {Me.Read(cs, 3, j) == Some{x} : Mu()}, pa: Sb.Passed(two, l, Ru.U(cs, d), c1)) -> {Me.Read(c1, 3, j) == Some{x} : Mu()}:
  match pa:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, +a}}}, _}:
      +u = Ru.U(cs, d)
      Equal.trans(Mu(), Me.Read(c1, 3, j), Me.Read(u, 3, j), Some{x}, Equal.sym(Mu(), Me.Read(u, 3, j), Me.Read(c1, 3, j), Gh.same(c1, u, 3, j, a)), Equal.trans(Mu(), Me.Read(u, 3, j), Me.Read(cs, 3, j), Some{x}, Gh.same(cs, u, 3, j, W.with.other(cs, 1, d, 3, {==})), h))

# The slice behind the pass
# -------------------------

def V1(+two: Nat, +v: Mm.Buffers, +d: Mm.Buffer) -> Mm.Buffers:
  Sb.With(two, 1, Ru.U(v, d))

def sized(+two: Nat, +l: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +v: Mm.Buffers, +ro: Re.Room(two), +o: Gh.Only(cs, Ru.U(cs, d)), +vw: S.View.of(cs, l, two, v)) -> So.Sized(two, Ru.U(v, d)):
  Sv.sized(two, l, Ru.U(cs, d), Ru.U(v, d), Wa.fit(two, ro), Gh.view(two, l, cs, Ru.U(cs, d), v, d, W.with.same(cs, 1, d), o, vw))

def view(+two: Nat, +l: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +v: Mm.Buffers, +c1: Mm.Buffers, +ro: Re.Room(two), +o: Gh.Only(cs, Ru.U(cs, d)), +vw: S.View.of(cs, l, two, v), +pa: Sb.Passed(two, l, Ru.U(cs, d), c1)) -> S.View.of(c1, l, two, V1(two, v, d)):
  Sb.view(two, l, Ru.U(cs, d), c1, Ru.U(v, d), sized(two, l, cs, d, v, ro, o, vw), Gh.view(two, l, cs, Ru.U(cs, d), v, d, W.with.same(cs, 1, d), o, vw), pa)

def link(+two: Nat, +l: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +v: Mm.Buffers, +q: Nat, +x: U32, +ro: Re.Room(two), +o: Gh.Only(cs, Ru.U(cs, d)), +vw: S.View.of(cs, l, two, v), +hq: Gc.Le(1n+q, 128n), +h0: Not(Nat.is_eq(q, 17n)), h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(V1(two, v, d), two, Gr.U(q), x):
  Sb.link(two, 1, Ru.U(v, d), q, x, ro, Sb.in17(two, Ru.U(v, d), sized(two, l, cs, d, v, ro, o, vw)), hq, h0, Ru.ctl(v, d, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)), x, h))

def zero(+two: Nat, +l: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +v: Mm.Buffers, +ro: Re.Room(two), +o: Gh.Only(cs, Ru.U(cs, d)), +vw: S.View.of(cs, l, two, v), h: S.Control.is(v, 0, 0)) -> S.Control.is(V1(two, v, d), 0, 0):
  Sb.ctl(two, 1, Ru.U(v, d), 0n, 0, ro, Sb.in17(two, Ru.U(v, d), sized(two, l, cs, d, v, ro, o, vw)), {==}, {==}, Ru.ctl(v, d, 0, 0, h))

# a link of the slice, where it is in the memory
def raw(+two: Nat, +l: Nat, +c1: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +x: U32, +hq: Gc.Le(1n+q, 128n), +vw: S.View.of(c1, l, two, v), +h: S.Link.is(v, two, Gr.U(q), x)) -> {Me.Read(c1, 0, U32.add(Ko.Start(l, two), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)))) == Some{x} : Mu()}:
  +z = Sl.Slice.links(two)
  +p = {Nat.add(z, q) : Nat}
  %Gr.nat(z, q) : {Me.Read(c1, 0, U32.add(Ko.Start(l, two), _)) == Some{x} : Mu()}
  Equal.trans(Mu(), Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Me.Read(v, 0, Gr.U(p)), Some{x}, Equal.sym(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(c1, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Kb.in.view(v, c1, l, two, p, K.le.lt(p, Sl.Slice.size(two), Sl.link.word(two, q, hq)), vw)),
    (%Equal.sym(U32, Gr.U(Nat.add(z, q)), U32.add(Gr.U(z), Gr.U(q)), Gr.nat(z, q)) : {Me.Read(v, 0, _) == Some{x} : Mu()}; h))

def ctl.raw(+two: Nat, +l: Nat, +c1: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(c1, l, two, v), h: S.Control.is(v, 0, 0)) -> {Me.Read(c1, 0, U32.add(Ko.Start(l, two), 0)) == Some{0} : Mu()}:
  Equal.trans(Mu(), Me.Read(c1, 0, U32.add(Ko.Start(l, two), 0)), Me.Read(v, 0, 0), Some{0}, Equal.sym(Mu(), Me.Read(v, 0, 0), Me.Read(c1, 0, U32.add(Ko.Start(l, two), 0)), Kb.in.view(v, c1, l, two, 0n, Wa.in.size(two, 0n, {==}), vw)), h)

# The result is there
# -------------------

def spot(j: Nat, h: Gc.Le(1n+j, 8n)) -> Gc.Le(1n+Nat.add(64n, Nat.double(j)), 128n):
  match j h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n+(+q) h:
      K.ff(Gc.Le(1n+Nat.add(64n, Nat.double(8n+q)), 128n), h)

def I() -> Sh.Exp:
  Ma.Add(G.V(G.Rel()), G.Last(0))

def At1(+two: Nat, +j: Nat) -> U32:
  U32.add(Gr.U(Sl.Slice.links(two)), U32.add(62, U32.shln(U32.from_nat(1n+j), 1n)))

def left(j: Nat, h: Gc.Le(1n+j, 8n)) -> {Me.Bin.eval(Sh.Bin.shl{}, U32.from_nat(1n+j), 1) == Some{U32.shln(U32.from_nat(1n+j), 1n)} : Mu()}:
  match j h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n+(+q) h:
      K.ff({Me.Bin.eval(Sh.Bin.shl{}, U32.from_nat(9n+q), 1) == Some{U32.shln(U32.from_nat(9n+q), 1n)} : Mu()}, h)

def index(+two: Nat, +j: Nat, +n: U32, +ys: Xs(), +c1: Mm.Buffers, +h8: Gc.Le(1n+j, 8n), +hr: Bt.Vars.has(ys, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: Bt.Vars.has(ys, G.Ent(), U32.from_nat(1n+j))) -> {V.Num(I(), n, ys, c1) == Some{At1(two, j)} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, ys, G.Rel(), 0), Some{Gr.U(Sl.Slice.links(two))}, hr) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.At(U32, ys, G.Ent(), 0), +x => Me.Bin.eval(Sh.Bin.shl{}, x, 1)), b => Some{U32.add(62, b)}), b => Some{U32.add(a, b)})) == Some{At1(two, j)} : Mu()}
  %Equal.sym(Mu(), Me.At(U32, ys, G.Ent(), 0), Some{U32.from_nat(1n+j)}, he) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +x => Me.Bin.eval(Sh.Bin.shl{}, x, 1)), b => Some{U32.add(62, b)}), b => Some{U32.add(Gr.U(Sl.Slice.links(two)), b)}) == Some{At1(two, j)} : Mu()}
  %Equal.sym(Mu(), Me.Bin.eval(Sh.Bin.shl{}, U32.from_nat(1n+j), 1), Some{U32.shln(U32.from_nat(1n+j), 1n)}, left(j, h8)) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, b => Some{U32.add(62, b)}), b => Some{U32.add(Gr.U(Sl.Slice.links(two)), b)}) == Some{At1(two, j)} : Mu()}
  {==}

def heard.num(+two: Nat, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +z: U32, +n: U32, +ys: Xs(), +c1: Mm.Buffers, +h8: Gc.Le(1n+j, 8n), +hb: Bt.Vars.has(ys, G.Base(), Ko.Start(l, two)), +hr: Bt.Vars.has(ys, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: Bt.Vars.has(ys, G.Ent(), U32.from_nat(1n+j)), +hk: Bt.Vars.has(ys, G.Bank(), Me.Bit(b)), +hi: {Me.Read(c1, 0, U32.add(Ko.Start(l, two), At1(two, j))) == Some{S.Bytes(id)} : Mu()}, +ea: {Orx.Right(S.Bytes(id), 2n) == Ls.At(id) : U32}, +hn: S.Note.is(c1, id, U32.add(2, Me.Bit(b)), z)) -> {V.Num(La.Heard.exp(), n, ys, c1) == Some{z} : Mu()}:
  +e1 = {Equal.trans(Mu(), V.Num(Sh.Exp.at{0, I()}, n, ys, c1), Me.Read(c1, 0, U32.add(Ko.Start(l, two), At1(two, j))), Some{S.Bytes(id)}, St.word(I(), n, ys, c1, Ko.Start(l, two), At1(two, j), hb, index(two, j, n, ys, c1, h8, hr, he)), hi) : {V.Num(Sh.Exp.at{0, I()}, n, ys, c1) == Some{S.Bytes(id)} : Mu()}}
  %Equal.sym(Mu(), V.Num(Sh.Exp.at{0, I()}, n, ys, c1), Some{S.Bytes(id)}, e1) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +a => Me.Bin.eval(Sh.Bin.shr{}, a, 2)), +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.At(U32, ys, G.Bank(), 0), b => Some{U32.add(2, b)}), b => Some{U32.add(a, b)})), i => Me.Read(c1, 1, i)) == Some{z} : Mu()}
  %Equal.sym(Mu(), Me.At(U32, ys, G.Bank(), 0), Some{Me.Bit(b)}, hk) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, b => Some{U32.add(2, b)}), b => Some{U32.add(Orx.Right(S.Bytes(id), 2n), b)}), i => Me.Read(c1, 1, i)) == Some{z} : Mu()}
  %Equal.sym(U32, Orx.Right(S.Bytes(id), 2n), Ls.At(id), ea) : {Me.Read(c1, 1, U32.add(_, U32.add(2, Me.Bit(b)))) == Some{z} : Mu()}
  hn

def not.none(hd: Et.Heard, h: Lg.Now(hd)) -> S.Yes(U32.is_ne(Et.Heard.word(hd), 0)):
  match hd h:
    case Et.Heard.none{} h:
      Empty.absurd(S.Yes(U32.is_ne(0, 0)), h)
    case Et.Heard.value{} _:
      {==}
    case Et.Heard.never{} _:
      {==}

def heard(+hd: Et.Heard, +n: U32, +ys: Xs(), +c1: Mm.Buffers, +r: L.Room(ys), +nw: Lg.Now(hd), +h: {V.Num(La.Heard.exp(), n, ys, c1) == Some{Et.Heard.word(hd)} : Mu()}) -> S.Yes(La.Is(La.Heard.exp(), n, Me.St{ys, c1})):
  %Equal.sym(U32, La.Ask(La.Heard.exp(), n, Me.St{ys, c1}), Et.Heard.word(hd), Fk.ask(ys, c1, La.Heard.exp(), n, Et.Heard.word(hd), r, h)) : S.Yes(U32.is_ne(_, 0))
  not.none(hd, nw)

# The state for the first turn
# ----------------------------

def down(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +wc: Wy.Cells(), +u0: Mm.Buffers, +w: Mm.Buffers, x: Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), wc, u0, w)) -> Aa.After(False{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), wc, u0, w):
  match x:
    case Tuple{+b0, Tuple{+i0, Tuple{m, Tuple{Tuple{+op, Tuple{+fi, Tuple{+si, Tuple{Tuple{+ne, _}, +we}}}}, +ce}}}}:
      (b0, (i0, (m, ((op, (fi, (si, ((ne, Unit{}), Inl{we})))), ce))))

def busy(q: Bool, +zs: Xs(), +a: Bt.Vars.has(zs, Ma.Run(), 1), h: Bt.Vars.has(zs, Ma.Run(), Me.Bit(q))) -> {True{} == q : Bool}:
  match q h:
    case True{} _:
      {==}
    case False{} h:
      K.ft({True{} == False{} : Bool}, Equal.cong(U32, Bool, x => U32.is_eq(x, 1), 1, 0, K.some.inj(U32, 1, 0, Equal.trans(Mu(), Some{1}, Me.At(U32, zs, Ma.Run(), 0), Some{0}, Equal.sym(Mu(), Me.At(U32, zs, Ma.Run(), 0), Some{1}, a), h))))

# the variables of Ah.Vars, as ./lanes_waits_now.bend wants them
def placed(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +rd: U32, +v: Mm.Buffers, +vs: Xs(), +ys: Xs(), h: Ah.Vars(k, two, tn, b, p, j, rd, v, vs, ys)) -> Gc.And(Wn.Where(k, two, tn, b, p, vs, ys), Gc.And(Bt.Vars.has(ys, G.Ent(), U32.from_nat(1n+j)), Bt.Vars.has(ys, G.Rel(), Gr.U(Sl.Slice.links(two))))):
  match h:
    case Tuple{Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, Tuple{+a6, Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, Tuple{+b5, Tuple{_, Tuple{+en, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+va, _}}}}}}}}}}}}}}}}}}}}, _}:
      (((a1, (a2, (a3, (a4, (a5, (a6, Unit{})))))), ((b1, (b2, (b3, (b4, (b5, Unit{}))))), va)), (en, a5))

def Facts(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +ys: Xs(), +c1: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Lane.link(c1, N.Prog.two(g), 1n+k, G.At.epoch(), e), Gc.And(La.Sound(Gr.U(1n+k), Me.St{ys, c1}), Ll.Turned(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{ys, c1}))), Gc.And(La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{ys, c1}), La.Stays(La.Lo.code(1n+k), Gr.U(1n+k), Me.St{ys, c1})))

def seventeen(+two: Nat, +l: Nat, +cs: Mm.Buffers, +d: Mm.Buffer, +v: Mm.Buffers, +c1: Mm.Buffers, +ro: Re.Room(two), +o: Gh.Only(cs, Ru.U(cs, d)), +vw: S.View.of(cs, l, two, v), +pa: Sb.Passed(two, l, Ru.U(cs, d), c1)) -> N.Lane.link(c1, two, l, 17, 1):
  (V1(two, v, d), (view(two, l, cs, d, v, c1, ro, o, vw, pa), Sb.same.if(True{}, two, 1, Ru.U(v, d), Gt.Lk17(two), Sb.in17(two, Ru.U(v, d), sized(two, l, cs, d, v, ro, o, vw)), No.eq.same(Gt.Lk17(two)))))

def result(+two: Nat, +k: Nat, +j: Nat, +id: Nat, +b: Bool, +hd: Et.Heard, +cs: Mm.Buffers, +d: Mm.Buffer, +v: Mm.Buffers, +ys: Xs(), +c1: Mm.Buffers, +r: L.Room(ys), +ro: Re.Room(two), +o: Gh.Only(cs, Ru.U(cs, d)), +vw: S.View.of(cs, 1n+k, two, v), +pa: Sb.Passed(two, 1n+k, Ru.U(cs, d), c1), +h8: Gc.Le(1n+j, 8n), +hb: Bt.Vars.has(ys, G.Base(), Ko.Start(1n+k, two)), +hr: Bt.Vars.has(ys, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: Bt.Vars.has(ys, G.Ent(), U32.from_nat(1n+j)), +hk: Bt.Vars.has(ys, G.Bank(), Me.Bit(b)), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +ea: {Orx.Right(S.Bytes(id), 2n) == Ls.At(id) : U32}, +hn: S.Note.is(cs, id, U32.add(2, Me.Bit(b)), Et.Heard.word(hd)), +nw: Lg.Now(hd)) -> S.Yes(La.Is(La.Heard.exp(), Gr.U(1n+k), Me.St{ys, c1})):
  +q = {Nat.add(64n, Nat.double(j)) : Nat}
  +x = {raw(two, 1n+k, c1, V1(two, v, d), q, S.Bytes(id), spot(j, h8), view(two, 1n+k, cs, d, v, c1, ro, o, vw, pa), link(two, 1n+k, cs, d, v, q, S.Bytes(id), ro, o, vw, spot(j, h8), {==}, hi)) : {Me.Read(c1, 0, U32.add(Ko.Start(1n+k, two), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(q)))) == Some{S.Bytes(id)} : Mu()}}
  heard(hd, Gr.U(1n+k), ys, c1, r, nw, heard.num(two, 1n+k, j, id, b, Et.Heard.word(hd), Gr.U(1n+k), ys, c1, h8, hb, hr, he, hk, (%Lf.last(j, h8) : {Me.Read(c1, 0, U32.add(Ko.Start(1n+k, two), U32.add(Gr.U(Sl.Slice.links(two)), _))) == Some{S.Bytes(id)} : Mu()}; x), ea,
    cell(two, 1n+k, cs, d, c1, U32.add(Ls.At(id), U32.add(2, Me.Bit(b))), Et.Heard.word(hd), o, hn, pa)))

def facts(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +p: U32, +v: Mm.Buffers, +i: Nat, +id: Nat, +hd: Et.Heard, +ys: Xs(), +c1: Mm.Buffers, +dd: Mm.Buffer, +r: L.Room(ys), +ln: {List.length(&2, U32, ys) == List.length(&2, U32, vs) : Nat}, +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +ks: Ks.Same(bs, cs), +o: Gh.Only(cs, Ru.U(cs, dd)), +pa: Sb.Passed(N.Prog.two(g), 1n+k, Ru.U(cs, dd), c1), +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +hp: S.Link.is(cs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +h8: Gc.Le(1n+i, 8n),
  +hi: S.Link.is(v, N.Prog.two(g), Gr.U(Nat.add(64n, Nat.double(i))), S.Bytes(id)), +ea: {Orx.Right(S.Bytes(id), 2n) == Ls.At(id) : U32}, +hn: S.Note.is(cs, id, U32.add(2, Me.Bit(Bool.not(c))), Et.Heard.word(hd)), +nw: Lg.Now(hd), dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), kn: La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), wh: Gc.And(Wn.Where(k, N.Prog.two(g), tn, Bool.not(c), p, vs, ys), Gc.And(Bt.Vars.has(ys, G.Ent(), U32.from_nat(1n+i)), Bt.Vars.has(ys, G.Rel(), Gr.U(Sl.Slice.links(N.Prog.two(g))))))) -> Facts(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, ys, c1):
  match dc kn wh:
    case Tuple{Tuple{_, Tuple{+sl, +sm}}, Tuple{_, Tuple{_, Tuple{Tuple{+c2, +c4}, _}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{+hv, +hl}}}} Tuple{Tuple{+wa, Tuple{+wb, +wv}}, Tuple{+he, +hr}}:
      +two = N.Prog.two(g)
      +l = {1n+k : Nat}
      +kc = {Ks.flip(bs, cs, ks) : Ks.Same(cs, bs)}
      +v2 = {view(two, l, cs, dd, v, c1, ro, o, vw, pa) : S.View.of(c1, l, two, V1(two, v, dd))}
      +hb = {Wn.base(l, two, tn, ys, wa) : Bt.Vars.has(ys, G.Base(), Ko.Start(l, two))}
      +bk = {Wn.banked(k, Bool.not(c), p, ys, wb) : Bt.Vars.has(ys, G.Bank(), Me.Bit(Bool.not(c)))}
      (((V1(two, v, dd), (v2, link(two, l, cs, dd, v, 47n, e, ro, o, vw, {==}, {==}, Lc.of.lane(bs, cs, two, l, v, 47n, G.At.epoch(), e, sm, kc, {==}, {==}, vw, ep)))),
          (Wn.sound(Gr.U(l), Ko.Start(l, two), ys, c1, r, hb, ctl.raw(two, l, c1, V1(two, v, dd), v2, zero(two, l, cs, dd, v, ro, o, vw, s0))),
            (seventeen(two, l, cs, dd, v, c1, ro, o, vw, pa), result(two, k, i, id, Bool.not(c), hd, cs, dd, v, ys, c1, r, ro, o, vw, pa, h8, hb, hr, he, bk, hi, ea, hn, nw)))),
        Kn.known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), k, tn, Bool.not(c), p, ys, c1, {==}, sl, r, Ln.fine(two, sm), low(two, k, cs, dd, c1, 2n, tn, ro, l64, Fr.low(two, 2n, {==}), pa, Ks.read(cs, bs, 0, 2, tn, kc, c2)), host(two, l, cs, dd, c1, 4, Gr.U(two), Ks.read(cs, bs, 3, 4, Gr.U(two), kc, c4), pa),
          pieces(Bool.not(c), two, k, cs, dd, c1, p, ro, l64, pa, hp), wa, wb, Wn.bank(c, ys, bk), Wa.left(vs, ys, G.Vars(), Gr.U(wd), hv, wv), Equal.trans(Nat, List.length(&2, U32, ys), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(d)), ln, hl)))

# The end of the pass
# -------------------

def after(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +y: Me.St, +q1: Bool, +ys: Xs(), +c1: Mm.Buffers, +w: Mm.Buffers, +go: {Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{ys, c1}} : Ms()}, +run: {La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{y} : Ms()}, +r1: Bt.Vars.has(ys, Ma.Run(), 1), +va: La.Var(y, Ma.Run(), Me.Bit(q1)), +fc: Facts(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, ys, c1), +sv: {La.Does(La.Left.code(), Gr.U(1n+k), Me.St{ys, c1}) == Some{Me.St{ys, w}} : Ms()}, af: Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w)) -> Ll.Now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), y, Some{cl}, cs):
  +ey = {Wn.one.of(Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs), Me.St{ys, c1}, y, go, run) : {Me.St{ys, c1} == y : Me.St}}
  %ey : Ll.Now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), _, Some{cl}, cs)
  %busy(q1, ys, r1, (%Equal.sym(Me.St, Me.St{ys, c1}, y, ey) : La.Var(_, Ma.Run(), Me.Bit(q1)); va)) : Ll.Now(_, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{ys, c1}, Some{cl}, cs)
  (fc, (Me.St{ys, w}, (sv, down(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, Some{cl}, cs, w, af))))

# what is known: for facts
def both(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +ys: Xs(), +c1: Mm.Buffers, +dd: Mm.Buffer, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), h: Ru.Hears(N.Prog.two(g), id, Bool.not(c), cs, v, cl), x: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), en: Ru.Ended(g, k, tn, Bool.not(c), p, i, v, cl, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, dd)) -> Facts(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, ys, c1):
  match h x en:
    case Tuple{+lf, Tuple{+t, Tuple{+y, Tuple{+hd, Tuple{+x1, Tuple{+own, Tuple{Tuple{+hn, _}, Tuple{_, Tuple{+nw, _}}}}}}}}} Tuple{Tuple{Tuple{+ro, Tuple{+l64, Tuple{_, Tuple{+ep, Tuple{+kn, _}}}}}, _}, Tuple{+s0, Tuple{+ks, Tuple{+dc, Tuple{Tuple{+hp, _}, Tuple{_, Tuple{+vw, Tuple{Tuple{Tuple{+h8, _}, Tuple{_, Tuple{+hi, Tuple{+sp, _}}}}, Tuple{+re, Tuple{+wh, _}}}}}}}}}} Tuple{Tuple{+go, Tuple{_, Tuple{+pa, +on}}}, Tuple{+va, _}}:
      +two = {N.Prog.two(g) : Nat}
      +rw = {Rd.Results(two, i, v, v0, v1, v2, v3, v4, v5, v6, v7) : U32}
      facts(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, p, v, i, id, hd, ys, c1, dd, Ru.long(k, two, tn, Bool.not(c), p, i, rw, v, vs, ys, va), Rl2.lens(Pa.Pass(), Gr.U(1n+k), 0, vs, bs, ys, c1, go), ro, l64, ks, on, pa, vw, s0, hp, ep, h8, hi, Nl.record(N.Prog.layout(g), cl, cs, id, S.Record.words(), re, wh, sp, {==}), hn, nw, dc, kn, placed(k, two, tn, Bool.not(c), p, i, rw, v, vs, ys, va))

def runs(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +ys: Xs(), +c1: Mm.Buffers, +dd: Mm.Buffer, en: Ru.Ended(g, k, tn, Bool.not(c), p, i, v, cl, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, dd)) -> Gc.And({Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{ys, c1}} : Ms()}, Bt.Vars.has(ys, Ma.Run(), 1)):
  match en:
    case Tuple{Tuple{+go, _}, Tuple{+va, _}}:
      (go, Ah.run(k, N.Prog.two(g), tn, Bool.not(c), p, i, Rd.Results(N.Prog.two(g), i, v, v0, v1, v2, v3, v4, v5, v6, v7), v, vs, ys, va))

# LEMMA. w: the memory after the save
def now(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +ys: Xs(), +c1: Mm.Buffers, +dd: Mm.Buffer, +w9: Mm.Buffers, +ca: Ca.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), +h: Ru.Hears(N.Prog.two(g), id, Bool.not(c), cs, v, cl), +en: Ru.Ended(g, k, tn, Bool.not(c), p, i, v, cl, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, dd), +sv: {La.Does(La.Left.code(), Gr.U(1n+k), Me.St{ys, c1}) == Some{Me.St{ys, w9}} : Ms()}, af: Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w9)) -> Ca.Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  +x = {runs(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, dd, en) : Gc.And({Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{ys, c1}} : Ms()}, Bt.Vars.has(ys, Ma.Run(), 1))}
  +y => +run => +q1 => +va => after(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, y, q1, ys, c1, w9, K.p2.fst({Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{ys, c1}} : Ms()}, Bt.Vars.has(ys, Ma.Run(), 1), x), run, K.p2.snd({Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{ys, c1}} : Ms()}, Bt.Vars.has(ys, Ma.Run(), 1), x), va, both(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, dd, ca, h, ca, en), sv, af)
