# The pass of a lane that gives its work up
# =========================================
#
# As ./lanes_left_waited.bend, when the other lanes have heard that the lane left, and there is still no result. It writes two words: in the record, that it gave the work up in the bank of the next dispatch too, and in its slice that it is
# free (Two). It remembers none of what it waited for. LEMMA passes: the whole pass, with the memory after it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides.bend as Ds
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/leave_end.bend as Ld
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_rests.bend as Lr
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/work_start_text.bend as Wt
import ./lanes_decide_left.bend as Dl
import ./lanes_left_pass.bend as Lp
import ./lanes_left_quiet.bend as Lq
import ./lanes_left_waits.bend as Lw
import ./lanes_state.bend as S
import ./lanes_steps.bend as Ns
import ../../Machine/proofs/still.bend as St
import ./lanes_gives_put.bend as Pu

def Xs() -> Data:
  List<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

def Rs(+links: Nat, +o: Nat) -> A.Areas():
  Lt.Areas(links, o)

# the word of the record for the next bank
def Later(+b: Bool) -> U32:
  Bool.pick(U32, b, 6, 7)

def Zeros() -> V.Facts():
  [V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}]

# the variables that change behind the first part
def Sets() -> V.Facts():
  Con{V.Fact{Ma.Run(), A.Num{0}}, Zeros()}

# THE TWO WRITES. o: the record, s: the start of the slice
def Two(+links: Nat, +o: Nat, +s: U32, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, ds => Gc.And(R.Writes(bs, ds, Rs(links, o), s, 2n, Later(b), A.Num{1}), R.Writes(ds, cs, Rs(links, o), s, 1n, 17, A.Num{0})))

# The writes
# ----------

def Keep() -> Sh.Code:
  Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Join(), G.K(0), Ma.End()))))

def Hold() -> Sh.Code:
  G.Hold(G.K(17), G.K(0), Keep())

# the words after the two writes
def cells(n: Nat, +b: Bool, +y: U32, +z: U32, +rs: A.Areas(), +s: U32, +cs: Mm.Buffers, h1: L.Yes(Nat.is_le(1n, n)), h8: L.Yes(Nat.is_le(n, 8n)), h: V.All(V.Upd(Lt.Words(n, b, 4, 0, y, z, 1), 1n, 17, A.Num{0}), rs, s, cs)) -> V.All(Lt.Words(n, b, 0, 0, y, z, 1), rs, s, cs):
  match n h1 h8 h:
    case 0n h1 _ _:
      K.ff(V.All(Lt.Words(0n, b, 0, 0, y, z, 1), rs, s, cs), h1)
    case 1n _ _ h:
      h
    case 2n _ _ h:
      h
    case 3n _ _ h:
      h
    case 4n _ _ h:
      h
    case 5n _ _ h:
      h
    case 6n _ _ h:
      h
    case 7n _ _ h:
      h
    case 8n _ _ h:
      h
    case 9n+(+p) _ h8 _:
      K.ff(V.All(Lt.Words(9n+p, b, 0, 0, y, z, 1), rs, s, cs), h8)

def first(b: Bool, +l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +me: U32, +lf: U32, +y: U32, +t: U32, +i: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)), +su: R.Sure([V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 4, 0, y, lf, t), bs, Rs(links, o), s), +mi: R.Miss(Lt.Words(n, b, 4, 0, y, lf, t), Rs(links, o), s, i, j)) ->
  Hp.Ex(Mm.Buffers, ds => Gc.And(R.Writes(bs, ds, Rs(links, o), s, 2n, Later(b), A.Num{1}), Gc.And({R.Run(Ld.Frees(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, Rs(links, o)) == R.Run(Hold(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, ds, Rs(links, o)) : Out()}, R.Wrote(bs, ds, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 4, 0, y, lf, 1), Rs(links, o), s, i, j)))):
  match b su mi:
    case True{} +su +mi:
      Pu.put(1, Ma.Add(Ma.Shr(G.V(G.T()), 2), Ma.Add(G.K(6), G.Later())), G.K(1), Hold(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, True{}, n, me), Lt.Words(n, True{}, 4, 0, y, lf, t), bs, Rs(links, o), s, i, j, r, fi, su, mi, 2n, 6, A.Wrd{2n, 6}, A.Num{t}, A.Num{1}, {==}, {==}, {==}, {==})
    case False{} +su +mi:
      Pu.put(1, Ma.Add(Ma.Shr(G.V(G.T()), 2), Ma.Add(G.K(6), G.Later())), G.K(1), Hold(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, False{}, n, me), Lt.Words(n, False{}, 4, 0, y, lf, t), bs, Rs(links, o), s, i, j, r, fi, su, mi, 2n, 7, A.Wrd{2n, 7}, A.Num{t}, A.Num{1}, {==}, {==}, {==}, {==})

def second.put(+b: Bool, +l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +me: U32, +lf: U32, +y: U32, +i: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)), +su: R.Sure([V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 4, 0, y, lf, 1), bs, Rs(links, o), s), +mi: R.Miss(Lt.Words(n, b, 4, 0, y, lf, 1), Rs(links, o), s, i, j)) ->
  Hp.Ex(Mm.Buffers, ds => Pu.Put(Hold(), Keep(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 4, 0, y, lf, 1), bs, Rs(links, o), s, i, j, 1n, 17, A.Num{0}, ds)):
  Pu.put(0, Ma.Add(G.V(G.Rel()), G.K(17)), G.K(0), Keep(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 4, 0, y, lf, 1), bs, Rs(links, o), s, i, j, r, fi, su, mi, 1n, 17, A.Wrd{1n, 17}, A.Num{4}, A.Num{0}, {==}, {==}, {==}, {==})

# a variable gets 0
def zero(+x: U32, +d: Sh.Code, +l: U32, +us: V.Facts(), +vs: Xs(), +bs: Mm.Buffers, +rs: A.Areas()) -> {R.Run(Ma.Let(x, G.K(0), d), l, us, vs, bs, rs) == R.Run(d, l, Con{V.Fact{x, A.Num{0}}, us}, vs, bs, rs) : Out()}:
  St.set.by(x, G.K(0), d, l, us, vs, bs, rs, A.Num{0}, {==})

def keep(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +rs: A.Areas()) -> {R.Run(Keep(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, rs) == Some{Me.St{L.Puts(V.Un(Zeros(), rs), vs), bs}} : Out()}:
  +t = {V.Fact{G.T(), A.Ptr{2n, 0}} : V.Fact}
  +e = {V.Fact{G.Ent(), A.Num{0}} : V.Fact}
  +f = {V.Fact{G.Fc(), A.Num{0}} : V.Fact}
  +p = {V.Fact{G.Ripe(), A.Num{0}} : V.Fact}
  +d3 = {Ma.Let(G.Join(), G.K(0), Ma.End()) : Sh.Code}
  +d2 = {Ma.Let(G.Ripe(), G.K(0), d3) : Sh.Code}
  +d1 = {Ma.Let(G.Fc(), G.K(0), d2) : Sh.Code}
  Equal.trans(Out(), R.Run(Keep(), l, [t], vs, bs, rs), R.Run(d1, l, [e, t], vs, bs, rs), Some{Me.St{L.Puts(V.Un(Zeros(), rs), vs), bs}}, zero(G.Ent(), d1, l, [t], vs, bs, rs),
    Equal.trans(Out(), R.Run(d1, l, [e, t], vs, bs, rs), R.Run(d2, l, [f, e, t], vs, bs, rs), Some{Me.St{L.Puts(V.Un(Zeros(), rs), vs), bs}}, zero(G.Fc(), d2, l, [e, t], vs, bs, rs),
      Equal.trans(Out(), R.Run(d2, l, [f, e, t], vs, bs, rs), R.Run(d3, l, [p, f, e, t], vs, bs, rs), Some{Me.St{L.Puts(V.Un(Zeros(), rs), vs), bs}}, zero(G.Ripe(), d3, l, [f, e, t], vs, bs, rs),
        zero(G.Join(), Ma.End(), l, [p, f, e, t], vs, bs, rs))))

# WHAT THE WRITES LEAVE. The word j of the buffer i is none of them
def Freed(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +lf: U32, +y: U32, +i: U32, +j: U32, +cs: Mm.Buffers) -> Data:
  Gc.And(Two(links, o, s, b, bs, cs), Gc.And({R.Run(Ld.Frees(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, Rs(links, o)) == Some{Me.St{L.Puts(V.Un(Zeros(), Rs(links, o)), vs), cs}} : Out()}, Gc.And(V.All(Lt.Words(n, b, 0, 0, y, lf, 1), Rs(links, o), s, cs), {Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>})))

def freed.two(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +lf: U32, +y: U32, +i: U32, +j: U32, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +w1: R.Writes(bs, ds, Rs(links, o), s, 2n, Later(b), A.Num{1}), +e1: {R.Run(Ld.Frees(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, Rs(links, o)) == R.Run(Hold(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, ds, Rs(links, o)) : Out()}, +k1: {Me.Read(ds, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>},
  h: Hp.Ex(Mm.Buffers, cs => Pu.Put(Hold(), Keep(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 4, 0, y, lf, 1), ds, Rs(links, o), s, i, j, 1n, 17, A.Num{0}, cs))) -> Hp.Ex(Mm.Buffers, cs => Freed(l, vs, bs, links, o, s, n, b, me, lf, y, i, j, cs)):
  match h:
    case Tuple{+cs, Tuple{+w2, Tuple{+e2, Tuple{Tuple{_, Tuple{_, Tuple{_, +al}}}, Tuple{_, Tuple{+k2, _}}}}}}:
      +rs = {Rs(links, o) : A.Areas()}
      +us = {[V.Fact{G.T(), A.Ptr{2n, 0}}] : V.Facts()}
      (cs, ((ds, (w1, w2)), (Equal.trans(Out(), R.Run(Ld.Frees(), l, us, vs, bs, rs), R.Run(Hold(), l, us, vs, ds, rs), Some{Me.St{L.Puts(V.Un(Zeros(), rs), vs), cs}}, e1,
        Equal.trans(Out(), R.Run(Hold(), l, us, vs, ds, rs), R.Run(Keep(), l, us, vs, cs, rs), Some{Me.St{L.Puts(V.Un(Zeros(), rs), vs), cs}}, e2, keep(l, vs, cs, rs))),
        (cells(n, b, y, lf, rs, s, cs, h1, h8, al), Equal.trans(Maybe<&2, U32>, Me.Read(cs, i, j), Me.Read(ds, i, j), Me.Read(bs, i, j), k2, k1)))))

def freed.one(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +lf: U32, +y: U32, +t: U32, +i: U32, +j: U32, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)),
  h: Hp.Ex(Mm.Buffers, ds => Gc.And(R.Writes(bs, ds, Rs(links, o), s, 2n, Later(b), A.Num{1}), Gc.And({R.Run(Ld.Frees(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, Rs(links, o)) == R.Run(Hold(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, ds, Rs(links, o)) : Out()}, R.Wrote(bs, ds, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 4, 0, y, lf, 1), Rs(links, o), s, i, j))))) -> Hp.Ex(Mm.Buffers, cs => Freed(l, vs, bs, links, o, s, n, b, me, lf, y, i, j, cs)):
  match h:
    case Tuple{+ds, Tuple{+w1, Tuple{+e1, Tuple{+su, Tuple{+mi, Tuple{+k1, _}}}}}}:
      freed.two(l, vs, bs, ds, links, o, s, n, b, me, lf, y, i, j, h1, h8, w1, e1, k1, second.put(b, l, vs, ds, links, o, s, n, me, lf, y, i, j, r, fi, su, mi))

# LEMMA
def freed(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +lf: U32, +y: U32, +t: U32, +i: U32, +j: U32, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)), +su: R.Sure([V.Fact{G.T(), A.Ptr{2n, 0}}], vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 4, 0, y, lf, t), bs, Rs(links, o), s), +mi: R.Miss(Lt.Words(n, b, 4, 0, y, lf, t), Rs(links, o), s, i, j)) -> Hp.Ex(Mm.Buffers, cs => Freed(l, vs, bs, links, o, s, n, b, me, lf, y, i, j, cs)):
  freed.one(l, vs, bs, links, o, s, n, b, me, lf, y, t, i, j, h1, h8, r, fi, first(b, l, vs, bs, links, o, s, n, me, lf, y, t, i, j, r, fi, su, mi))

# Behind the writes
# -----------------

def sure(+vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +lf: Bool, +y: U32, +t: U32, +ha: L.Has.all(V.Un(Lr.None.facts(s, b, n, me), Rs(links, o)), vs), +al: V.All(Lt.Words(n, b, 0, 0, y, Me.Bit(lf), 1), Rs(links, o), s, bs)) ->
  R.Sure(Zeros(), vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 0, 0, y, Me.Bit(lf), 1), bs, Rs(links, o), s):
  (ha, ({==}, (V.known(Lr.None.facts(s, b, n, me), vs, G.Base(), A.Num{s}, Rs(links, o), ha, {==}), al)))

def Look() -> Sh.Exp:
  Ma.And(Ma.And(Ma.Ne(G.V(G.Aside()), G.K(0)), Ma.Eq(G.V(G.Fail()), G.K(0))), Ma.Join(Ma.Eq(G.V(Ma.Run()), G.K(0)), G.V(G.Wish())))

def Works() -> Sh.Code:
  Ma.Let(Ma.Run(), Ma.Eq(G.M(G.K(17)), G.K(1)), G.When(Look(), G.Park.look()))

def Drops() -> Sh.Code:
  G.When(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(9), G.V(G.Bank()))), G.Hold(G.K(17), G.K(5), Ma.Let(G.Fail(), G.K(1), Ma.End())))

def part.is() -> {Wt.Part() == G.Seq(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Drops()), Works()) : Sh.Code}:
  {==}

def looks(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +r: L.Room(vs), +ha: L.Has.all(V.Un(Lr.None.facts(s, b, n, me), Rs(links, o)), vs)) -> {V.Num(Look(), l, L.Puts(V.Un(Sets(), Rs(links, o)), vs), bs) == Some{0} : Maybe<&2, U32>}:
  +rs = Rs(links, o)
  +us = V.Un(Sets(), rs)
  +ws = L.Puts(us, vs)
  +a0 = {L.knows(us, vs, G.Aside(), 0, r, {==}, V.known(Lr.None.facts(s, b, n, me), vs, G.Aside(), A.Num{0}, rs, ha, {==})) : Bt.Vars.has(ws, G.Aside(), 0)}
  +f0 = {L.knows(us, vs, G.Fail(), 0, r, {==}, V.known(Lr.None.facts(s, b, n, me), vs, G.Fail(), A.Num{0}, rs, ha, {==})) : Bt.Vars.has(ws, G.Fail(), 0)}
  +w0 = {L.knows(us, vs, G.Wish(), 0, r, {==}, V.known(Lr.None.facts(s, b, n, me), vs, G.Wish(), A.Num{0}, rs, ha, {==})) : Bt.Vars.has(ws, G.Wish(), 0)}
  +r0 = {L.knows(us, vs, Ma.Run(), 0, r, {==}, {==}) : Bt.Vars.has(ws, Ma.Run(), 0)}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Aside(), 0), Some{0}, a0) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.ne{}, a, 0)), +x => Maybe.bind(&2, U32, U32, V.Num(Ma.Eq(G.V(G.Fail()), G.K(0)), l, ws, bs), y => Me.Bin.eval(Sh.Bin.and{}, x, y))), +x => Maybe.bind(&2, U32, U32, V.Num(Ma.Join(Ma.Eq(G.V(Ma.Run()), G.K(0)), G.V(G.Wish())), l, ws, bs), y => Me.Bin.eval(Sh.Bin.and{}, x, y))) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Fail(), 0), Some{0}, f0) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.eq{}, a, 0)), y => Me.Bin.eval(Sh.Bin.and{}, 0, y)), +x => Maybe.bind(&2, U32, U32, V.Num(Ma.Join(Ma.Eq(G.V(Ma.Run()), G.K(0)), G.V(G.Wish())), l, ws, bs), y => Me.Bin.eval(Sh.Bin.and{}, x, y))) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, Ma.Run(), 0), Some{0}, r0) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.eq{}, a, 0)), +x => Maybe.bind(&2, U32, U32, V.Num(G.V(G.Wish()), l, ws, bs), y => Me.Bin.eval(Sh.Bin.or{}, x, y))), y => Me.Bin.eval(Sh.Bin.and{}, 0, y)) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Wish(), 0), Some{0}, w0) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.or{}, 1, y)), y => Me.Bin.eval(Sh.Bin.and{}, 0, y)) == Some{0} : Maybe<&2, U32>}
  {==}

def works(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +lf: Bool, +y: U32, +t: U32, +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)), +ha: L.Has.all(V.Un(Lr.None.facts(s, b, n, me), Rs(links, o)), vs), +al: V.All(Lt.Words(n, b, 0, 0, y, Me.Bit(lf), 1), Rs(links, o), s, bs)) ->
  {T.Code(Works(), l, L.Puts(V.Un(Zeros(), Rs(links, o)), vs), bs) == Some{Me.St{L.Puts(V.Un(Sets(), Rs(links, o)), vs), bs}} : Out()}:
  +rs = Rs(links, o)
  +vz = L.Puts(V.Un(Zeros(), rs), vs)
  +ws = L.Puts(V.Un(Sets(), rs), vs)
  Equal.trans(Out(), T.Code(Works(), l, vz, bs), T.Code(G.When(Look(), G.Park.look()), l, ws, bs), Some{Me.St{ws, bs}},
    Ds.sets(Ma.Run(), Ma.Eq(G.M(G.K(17)), G.K(1)), G.When(Look(), G.Park.look()), l, vz, bs, 0, R.value(Ma.Eq(G.M(G.K(17)), G.K(1)), l, Zeros(), vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 0, 0, y, Me.Bit(lf), 1), bs, rs, s, A.Num{0}, r, fi, sure(vs, bs, links, o, s, n, b, me, lf, y, t, ha, al), {==})),
    Ws.when(Look(), G.Park.look(), l, ws, bs, 0, False{}, looks(l, vs, bs, links, o, s, n, b, me, r, ha), {==}))

def part(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +lf: Bool, +y: U32, +t: U32, +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)), +ha: L.Has.all(V.Un(Lr.None.facts(s, b, n, me), Rs(links, o)), vs), +al: V.All(Lt.Words(n, b, 0, 0, y, Me.Bit(lf), 1), Rs(links, o), s, bs)) ->
  {T.Code(Wt.Part(), l, L.Puts(V.Un(Zeros(), Rs(links, o)), vs), bs) == Some{Me.St{L.Puts(V.Un(Sets(), Rs(links, o)), vs), bs}} : Out()}:
  +rs = Rs(links, o)
  +vz = L.Puts(V.Un(Zeros(), rs), vs)
  +ws = L.Puts(V.Un(Sets(), rs), vs)
  %Equal.sym(Sh.Code, Wt.Part(), G.Seq(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Drops()), Works()), part.is()) : {T.Code(_, l, vz, bs) == Some{Me.St{ws, bs}} : Out()}
  Equal.trans(Out(), T.Goes(T.Code(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Drops()), l, vz, bs), Works(), l), T.Code(Works(), l, vz, bs), Some{Me.St{ws, bs}},
    Equal.cong(Out(), Out(), m => T.Goes(m, Works(), l), T.Code(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), Drops()), l, vz, bs), Some{Me.St{vz, bs}},
      Ws.when(Ma.Eq(G.M(G.K(17)), G.K(1)), Drops(), l, vz, bs, 0, False{}, R.value(Ma.Eq(G.M(G.K(17)), G.K(1)), l, Zeros(), vs, Lr.None.facts(s, b, n, me), Lt.Words(n, b, 0, 0, y, Me.Bit(lf), 1), bs, rs, s, A.Num{0}, r, fi, sure(vs, bs, links, o, s, n, b, me, lf, y, t, ha, al), {==}), {==})),
    works(l, vs, bs, links, o, s, n, b, me, lf, y, t, r, fi, ha, al))

# Leave.end, when nobody wants the result any more in both banks
def leave(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +q: {(Lt.Here(me, w) && lf) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Lt.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)),
  +ha: L.Has.all(V.Un(Lt.Facts(s, b, n, me), Rs(links, o)), vs), +al: V.All(Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t), Rs(links, o), s, bs), +go: {R.Run(Ld.Frees(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, Rs(links, o)) == Some{Me.St{L.Puts(V.Un(Zeros(), Rs(links, o)), vs), cs}} : Out()}) -> {T.Code(G.Leave.end(), l, vs, bs) == Some{Me.St{L.Puts(V.Un(Zeros(), Rs(links, o)), vs), cs}} : Out()}:
  Equal.trans(Out(), T.Code(G.Leave.end(), l, vs, bs), R.Run(Ld.Frees(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, Rs(links, o)), Some{Me.St{L.Puts(V.Un(Zeros(), Rs(links, o)), vs), cs}},
    (%q : {T.Code(G.Leave.end(), l, vs, bs) == R.Run(Ld.Act(Lt.Heard.none{}, _), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, Rs(links, o)) : Out()};
      Ld.all(vs, bs, links, o, s, l, n, b, Lt.Heard.none{}, me, w, lf, 4, y, t, h1, h8, hw, fi, r, ha, al)), go)

def tail(+fs: V.Facts(), +links: Nat, +o: Nat, +vs: Xs(), h: L.Has.all(V.Un(Con{V.Fact{G.Aside(), A.Num{0}}, Con{V.Fact{G.Fail(), A.Num{0}}, Con{V.Fact{G.Wish(), A.Num{0}}, fs}}}, Rs(links, o)), vs)) -> L.Has.all(V.Un(fs, Rs(links, o)), vs):
  (_, (_, (_, g))) = h
  g

def second(+l: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +hz: {Wt.Is.lent(me, 0) == True{} : Bool}, +q: {(Lt.Here(me, w) && lf) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Lt.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)),
  +ha: L.Has.all(V.Un(Lr.None.facts(s, b, n, me), Rs(links, o)), vs), +al: V.All(Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t), Rs(links, o), s, bs), +go: {R.Run(Ld.Frees(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, Rs(links, o)) == Some{Me.St{L.Puts(V.Un(Zeros(), Rs(links, o)), vs), cs}} : Out()}, +an: V.All(Lt.Words(n, b, 0, 0, y, Me.Bit(lf), 1), Rs(links, o), s, cs)) -> {T.Code(Wt.Second(), l, vs, bs) == Some{Me.St{L.Puts(V.Un(Sets(), Rs(links, o)), vs), cs}} : Out()}:
  +rs = Rs(links, o)
  +fs = Lr.None.facts(s, b, n, me)
  +ps = Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t)
  +vz = L.Puts(V.Un(Zeros(), rs), vs)
  +su = {(ha, ({==}, (V.known(fs, vs, G.Base(), A.Num{s}, rs, ha, {==}), al))) : R.Sure(Nil{}, vs, fs, ps, bs, rs, s)}
  Equal.trans(Out(), T.Code(Wt.Second(), l, vs, bs), T.Code(T.Then(G.Leave.end(), Wt.Part()), l, vs, bs), Some{Me.St{L.Puts(V.Un(Sets(), rs), vs), cs}},
    Ws.left.up(vs, bs, l, me, 0, V.known(fs, vs, G.Me(), A.Num{me}, rs, ha, {==}), V.known(fs, vs, G.Aside(), A.Num{0}, rs, ha, {==}), hz, R.value(Ma.Eq(G.M(G.K(17)), G.K(4)), l, Nil{}, vs, fs, ps, bs, rs, s, A.Num{1}, r, fi, su, {==})),
    Equal.trans(Out(), T.Code(T.Then(G.Leave.end(), Wt.Part()), l, vs, bs), T.Goes(T.Code(G.Leave.end(), l, vs, bs), Wt.Part(), l), Some{Me.St{L.Puts(V.Un(Sets(), rs), vs), cs}}, T.then(G.Leave.end(), Wt.Part(), l, vs, bs, {==}),
      Equal.trans(Out(), T.Goes(T.Code(G.Leave.end(), l, vs, bs), Wt.Part(), l), T.Code(Wt.Part(), l, vz, cs), Some{Me.St{L.Puts(V.Un(Sets(), rs), vs), cs}},
        Equal.cong(Out(), Out(), m => T.Goes(m, Wt.Part(), l), T.Code(G.Leave.end(), l, vs, bs), Some{Me.St{vz, cs}}, leave(l, vs, bs, cs, links, o, s, n, b, me, w, lf, y, t, q, h1, h8, hw, r, fi, tail(Lt.Facts(s, b, n, me), links, o, vs, ha), al, go)),
        part(l, vs, cs, links, o, s, n, b, me, lf, y, t, r, fi, ha, an))))

# From Work.start on. v0: before the first part. sa: the start of the room of the lane
def ends(+l: U32, +v0: Xs(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +o: Nat, +s: U32, +n: Nat, +b: Bool, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +sa: U32, +e: {T.Code(X.First(), l, v0, bs) == Some{Me.St{vs, bs}} : Out()}, +hz: {Wt.Is.lent(me, 0) == True{} : Bool}, +q: {(Lt.Here(me, w) && lf) == True{} : Bool}, +h1: L.Yes(Nat.is_le(1n, n)), +h8: L.Yes(Nat.is_le(n, 8n)), +hw: {V.Num(Lt.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>}, +r: L.Room(vs), +fi: A.Areas.fine(Rs(links, o)),
  +hs: Bt.Vars.has(vs, G.Stage(), 0), +ha: L.Has.all(V.Un(Lr.None.facts(s, b, n, me), Rs(links, o)), vs), +al: V.All(Lt.Words(n, b, 4, 0, y, Me.Bit(lf), t), Rs(links, o), s, bs), +re: {Me.Read(cs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, +go: {R.Run(Ld.Frees(), l, [V.Fact{G.T(), A.Ptr{2n, 0}}], vs, bs, Rs(links, o)) == Some{Me.St{L.Puts(V.Un(Zeros(), Rs(links, o)), vs), cs}} : Out()}, +an: V.All(Lt.Words(n, b, 0, 0, y, Me.Bit(lf), 1), Rs(links, o), s, cs)) -> {T.Code(Dt.Rest(), l, v0, bs) == Some{Me.St{L.Puts(V.Un(Sets(), Rs(links, o)), vs), cs}} : Out()}:
  +rs = Rs(links, o)
  +us = V.Un(Sets(), rs)
  +ws = L.Puts(us, vs)
  Equal.trans(Out(), T.Code(Dt.Rest(), l, v0, bs), T.Code(Dt.Last(), l, ws, cs), Some{Me.St{ws, cs}},
    Equal.cong(Out(), Out(), m => T.Goes(m, Dt.Last(), l), T.Code(G.Work.start(), l, v0, bs), Some{Me.St{ws, cs}},
      Equal.trans(Out(), T.Code(G.Work.start(), l, v0, bs), T.Code(Wt.Second(), l, vs, bs), Some{Me.St{ws, cs}}, Ws.goes.of(v0, bs, vs, bs, l, e), second(l, vs, bs, cs, links, o, s, n, b, me, w, lf, y, t, hz, q, h1, h8, hw, r, fi, ha, al, go, an))),
    Lr.over(l, ws, cs, s, sa, L.knows(us, vs, G.Stage(), 0, r, {==}, hs), L.knows(us, vs, Ma.Run(), 0, r, {==}, {==}), L.knows(us, vs, G.Base(), s, r, {==}, V.known(Lr.None.facts(s, b, n, me), vs, G.Base(), A.Num{s}, rs, ha, {==})), re))

# The pass
# --------

def Regs(+vs: Xs(), +rest: L.Sets()) -> L.Sets():
  Con{L.Known{Ma.Pc(), Ns.D(vs, Ma.Pc())}, Con{L.Known{Ma.Fp(), Ns.D(vs, Ma.Fp())}, Con{L.Known{Ma.Alt(), Ns.D(vs, Ma.Alt())}, Con{L.Known{Ma.Sp(), Ns.D(vs, Ma.Sp())}, Con{L.Known{Ma.Acc(), Ns.D(vs, Ma.Acc())}, Con{L.Known{G.Vars(), Ns.D(vs, G.Vars())}, rest}}}}}}

# what is known of the variables before Work.start goes on: ws. The run ends with ws, with Run and what the lane remembered 0
def Ends.at(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +kn: L.Sets(), +rs: A.Areas(), +ws: Xs()) -> Data:
  Gc.And(L.Has.all(Regs(vs, kn), ws), Gc.And(Gc.And(Le.Enough(vs), {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}), {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(Sets(), rs), ws), cs}} : Out()}))

def Ends(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Hp.Ex(Mm.Buffers, cs => Gc.And(Two(Y.Halves(two), o, Lw.At(l, two), b, bs, cs), Hp.Ex(Xs(), ws => Ends.at(Gr.U(l), vs, bs, cs, Lp.Then(two, l, tn, b, p, m, jo, se, rp, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), Lt.Areas(Y.Halves(two), o), ws))))

def drop(+vs: Xs(), +kn: L.Sets(), +ws: Xs(), h: L.Has.all(Regs(vs, kn), ws)) -> L.Has.all(kn, ws):
  (_, (_, (_, (_, (_, (_, g)))))) = h
  g

# what the pass gives from ws
def Rest(+l: U32, +links: Nat, +o: Nat, +s: U32, +b: Bool, +vz: Xs(), +ws: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, cs => Gc.And(Two(links, o, s, b, bs, cs), {T.Code(Dt.Rest(), l, vz, bs) == Some{Me.St{L.Puts(V.Un(Sets(), Rs(links, o)), ws), cs}} : Out()}))

def rested.of(+two: Nat, +l: Nat, +b: Bool, +m: Nat, +w: U32, +lf: Bool, +y: U32, +t: U32, +o: Nat, +sa: U32, +vz: Xs(), +ws: Xs(), +bs: Mm.Buffers, +e: {T.Code(X.First(), Gr.U(l), vz, bs) == Some{Me.St{ws, bs}} : Out()}, +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +q: {(Lt.Here(Gr.U(l), w) && lf) == True{} : Bool}, +fa: A.Areas.fine(Lt.Areas(Y.Halves(two), o)), +hw: {V.Num(Lt.Lanes(), Gr.U(l), ws, bs) == Some{w} : Maybe<&2, U32>}, +h1: L.Yes(Nat.is_le(1n, m)), +h8: L.Yes(Nat.is_le(m, 8n)),
  +al: V.All(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), Lw.At(l, two), bs), +re: {Me.Read(bs, 0, U32.add(Lw.At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, +rw: L.Room(ws), +st: Bt.Vars.has(ws, G.Stage(), 0), +ha: L.Has.all(V.Un(Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), ws),
  h: Hp.Ex(Mm.Buffers, cs => Freed(Gr.U(l), ws, bs, Y.Halves(two), o, Lw.At(l, two), m, b, Gr.U(l), Me.Bit(lf), y, 0, U32.add(Lw.At(l, two), G.Reg.start()), cs))) -> Rest(Gr.U(l), Y.Halves(two), o, Lw.At(l, two), b, vz, ws, bs):
  match h:
    case Tuple{+cs, Tuple{+tw, Tuple{+go, Tuple{+an, +kp}}}}:
      (cs, (tw, ends(Gr.U(l), vz, ws, bs, cs, Y.Halves(two), o, Lw.At(l, two), m, b, Gr.U(l), w, lf, y, t, sa, e, Lp.lent(Gr.U(l), ne), q, h1, h8, hw, rw, fa, st, ha, al,
        Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, U32.add(Lw.At(l, two), G.Reg.start())), Me.Read(bs, 0, U32.add(Lw.At(l, two), G.Reg.start())), Some{sa}, kp, re), go, an)))

def rested(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +o: Nat, +sa: U32, +vz: Xs(), +ws: Xs(), +bs: Mm.Buffers, +e: {T.Code(X.First(), Gr.U(l), vz, bs) == Some{Me.St{ws, bs}} : Out()}, +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +q: {(Lt.Here(Gr.U(l), w) && lf) == True{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(Lt.Areas(Y.Halves(two), o)), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +h1: L.Yes(Nat.is_le(1n, m)), +h8: L.Yes(Nat.is_le(m, 8n)),
  +al: V.All(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), Lw.At(l, two), bs), +re: {Me.Read(bs, 0, U32.add(Lw.At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, +rw: L.Room(ws), g: K.P2(Bt.Vars.has(ws, G.Stage(), 0), L.Has.all(V.Un(Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), ws))) -> Rest(Gr.U(l), Y.Halves(two), o, Lw.At(l, two), b, vz, ws, bs):
  match g:
    case Tuple{+st, Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, +more}}}}}}}:
      +fs = {Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)) : V.Facts()}
      +rs = {Lt.Areas(Y.Halves(two), o) : A.Areas()}
      +ha = {(a0, (a1, (a2, (a3, (a4, (a5, more)))))) : L.Has.all(V.Un(fs, rs), ws)}
      rested.of(two, l, b, m, w, lf, y, t, o, sa, vz, ws, bs, e, ne, q, fa, Lp.told(fs, ws, bs, two, l, b, w, fi, rw, a3, a4, a5, hw), h1, h8, al, re, rw, st, ha,
        freed(Gr.U(l), ws, bs, Y.Halves(two), o, Lw.At(l, two), m, b, Gr.U(l), Me.Bit(lf), y, t, 0, U32.add(Lw.At(l, two), G.Reg.start()), h1, h8, rw, fa, (ha, ({==}, (V.known(fs, ws, G.Base(), A.Num{Lw.At(l, two)}, rs, ha, {==}), al))), Lr.missed(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), rs, Lw.At(l, two), bs, fa, {==}, al, Lr.none.off(m, b, y, Me.Bit(lf), t))))

def pass.of(+two: Nat, +l: Nat, +b: Bool, +o: Nat, +kn: L.Sets(), +vs: Xs(), +vz: Xs(), +ws: Xs(), +bs: Mm.Buffers, +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Out()}, +hk: L.Has.all(Regs(vs, kn), ws), +en: Le.Enough(vs), +len: {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}, h: Rest(Gr.U(l), Y.Halves(two), o, Lw.At(l, two), b, vz, ws, bs)) -> Hp.Ex(Mm.Buffers, cs => Gc.And(Two(Y.Halves(two), o, Lw.At(l, two), b, bs, cs), Hp.Ex(Xs(), us => Ends.at(Gr.U(l), vs, bs, cs, kn, Lt.Areas(Y.Halves(two), o), us)))):
  match h:
    case Tuple{+cs, Tuple{+tw, +e}}:
      (cs, (tw, (ws, (hk, ((en, len), Equal.trans(Out(), Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Some{Me.St{L.Puts(V.Un(Sets(), Lt.Areas(Y.Halves(two), o)), ws), cs}}, one, e))))))

def after(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +o: Nat, +rv: U32, +q: {(Lt.Here(Gr.U(l), w) && lf) == True{} : Bool}, +vs: Xs(), +bs: Mm.Buffers, +sa: U32, +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs) : Out()}, +en: Le.Enough(vs), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(Lt.Areas(Y.Halves(two), o)),
  +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +h1: L.Yes(Nat.is_le(1n, m)), +h8: L.Yes(Nat.is_le(m, 8n)), +al: V.All(Lt.Words(m, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), o), Lw.At(l, two), bs), +re: {Me.Read(bs, 0, U32.add(Lw.At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>},
  k: Lq.Ends(Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs, Regs(vs, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o))), Gr.U(fc))) ->
    Hp.Ex(Mm.Buffers, cs => Gc.And(Two(Y.Halves(two), o, Lw.At(l, two), b, bs, cs), Hp.Ex(Xs(), ws => Ends.at(Gr.U(l), vs, bs, cs, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), Lt.Areas(Y.Halves(two), o), ws)))):
  match k:
    case Tuple{+ws, Tuple{+e, Tuple{+n, Tuple{+hf, +hk}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +fs = Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l))
      +rs = Lt.Areas(Y.Halves(two), o)
      +kn = Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, fs, rs)
      +ht = {drop(vs, kn, ws, hk) : L.Has.all(kn, ws)}
      +len = {Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vz), List.length(&2, U32, vs), n, Lp.length(us, vs)) : {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}}
      +rw = {Lp.many(vs, ws, en, len) : L.Room(ws)}
      pass.of(two, l, b, o, kn, vs, vz, ws, bs, one, hk, en, len, rested(two, l, tn, b, p, m, jo, se, rp, rv, w, lf, y, t, o, sa, vz, ws, bs, e, ne, q, fi, fa, hw, h1, h8, al, re, rw, Lw.drop(two, l, tn, b, p, m, jo, se, rp, rv, fs, rs, ws, ht)))

# nobody wants the result any more, and the other lanes have heard it
def Gives(i: Lp.Words) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      {(Lt.Here(Gr.U(l), w) && lf) == True{} : Bool}

# LEMMA. The pass, whole
def passes(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +hv: Bt.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), h: Lw.Found(i, vs, bs), wa: Gives(i)) -> Ends(i, vs, bs):
  match i h wa:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{Tuple{+en, Tuple{+sl, +ne}}, Tuple{+ha, Tuple{Tuple{+fi, +fa}, Tuple{+tl, Tuple{+bo, Tuple{+hw, Tuple{Tuple{+h1, +h8}, Tuple{+al, +re}}}}}}}} +q:
      +r = Le.room(vs, en)
      +kk = Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp)
      +rv = Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +kt = Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o))
      +kn = Regs(vs, kt)
      +one = Equal.trans(Out(), Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Dl.nine(Gr.U(l), vs, bs, r, Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha)),
        (%L.selfs(kk, vs, ha) : {Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, _, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Out()}; Dl.met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, vs, bs, Lp.nz(Gr.U(l), ne), fi, r, tl)))
      after(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, w, lf, y, t, o, rv, q, vs, bs, sa, one, en, ne, fi, fa, hw, h1, h8, al, re, Lp.quiet(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, bs, bw, e, xs, kn, r, sl, L.looks(kn, us, vs, r, {==}, (Ns.held(vs, Ma.Pc(), r, {==}), (Ns.held(vs, Ma.Fp(), r, {==}), (Ns.held(vs, Ma.Alt(), r, {==}), (Ns.held(vs, Ma.Sp(), r, {==}), (Ns.held(vs, Ma.Acc(), r, {==}), (hv,
        ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))), bo))
