import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/finish_text.bend as F
import ../../Machine/proofs/finish.bend as Fi
import ../../Link/proofs/state.bend as Ls
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln

# A lane has the value of its work
# ================================
#
# Finish of ../../Machine/group.bend, when the task that wants the value is not left. b: the bank that this dispatch reads. The record id gets the value, and says so in the other bank, which the next
# dispatch reads. The lane will say it in the bank b too, in its next dispatch: that is what N.Said.now of ./lanes_now.bend asks for.

# the value is at the start of the frame at alt
def Value.at(+v: Mm.Buffers, +alt: Nat, +kl: U32, +kh: U32) -> Data:
  Gc.And(S.Control.is(v, U32.add(Gr.U(Nat.double(alt)), 0), kl), S.Control.is(v, U32.add(Gr.U(Nat.double(alt)), 1), kh))

def Given(+cs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +id: Nat, +kl: U32, +kh: U32, +e: U32) -> Data:
  Gc.And(Gc.And(S.Note.is(cs, id, U32.add(2, Me.Bit(Bool.not(b))), 2), Gc.And(S.Note.is(cs, id, 4, kl), S.Note.is(cs, id, 5, kh))), Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u),
    Gc.And(S.Link.is(u, two, 17, 0), Gc.And(S.Link.is(u, two, G.At.epoch(), e), Gc.And(S.Link.is(u, two, G.At.echo(), U32.add(S.Bytes(id), U32.shln(U32.add(2, Me.Bit(b)), 2n))), S.Link.is(u, two, U32.inc(G.At.echo()), 2)))))))

# STATEMENT. The words 2 to 5 of the record are there, whatever they are
def Gives.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+n: U32 -> @+b: Bool -> @+id: Nat -> @+alt: Nat -> @+t0: U32 -> @+t1: U32 -> @+kl: U32 -> @+kh: U32 -> @+v: Mm.Buffers -> @+e: U32 -> Sw.Small(two) -> Ar.Areas.fine(F.Areas(Ln.Halves(two), id, alt)) -> L.Room(vs) -> L.Has.all(V.Un(F.Facts(Ln.Start(l, two), b), F.Areas(Ln.Halves(two), id, alt)), vs) -> S.View.of(bs, l, two, v) -> Li.Le(1n+l, N.Lanes.most()) -> S.Link.is(v, two, G.At.epoch(), e) -> S.Link.is(v, two, G.At.own(), S.Bytes(id)) -> Value.at(v, alt, kl, kh) -> S.Note.is(bs, id, 6, t0) -> S.Note.is(bs, id, 7, t1) -> {Bool.pick(U32, b, t1, t0) == 0 : U32} -> Hp.Ex(U32, x => S.Note.is(bs, id, 2, x)) -> Hp.Ex(U32, x => S.Note.is(bs, id, 3, x)) -> Hp.Ex(U32, x => S.Note.is(bs, id, 4, x)) -> Hp.Ex(U32, x => S.Note.is(bs, id, 5, x)) -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Finish()), n, 0, 0, vs, bs) == T.Code(F.Rest(), n, L.Puts(V.Un(Con{V.Fact{Ma.Run(), Ar.Num{0}}, Con{V.Fact{G.Taken(), Ar.Num{1}}, Con{V.Fact{G.Ent(), Ar.Num{0}}, F.Read(Ar.Num{kl}, Ar.Num{kh})}}}, F.Areas(Ln.Halves(two), id, alt)), vs), cs) : Maybe<&2, Me.St>}, Given(cs, two, l, b, id, kl, kh, e)))

# Its proof
# ---------

def note(+bs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +alt: Nat, +q: U32, +x: U32, h: S.Note.is(bs, id, q, x), +g: {Ar.Has(F.Areas(Ln.Halves(two), id, alt), 2n, q) == True{} : Bool}) -> V.Holds(2n, q, x, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), bs):
  ((%Ls.at.u(id) : {Me.Read(bs, 1, U32.add(_, q)) == Some{x} : Maybe<&2, U32>}; h), g)

def noted(+cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +alt: Nat, +q: U32, +x: U32, h: V.Holds(2n, q, x, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs)) -> S.Note.is(cs, id, q, x):
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {Me.Read(cs, 1, U32.add(_, q)) == Some{x} : Maybe<&2, U32>}
  K.p2.fst({Me.Read(cs, 1, U32.add(Gr.U(Nat.double(id)), q)) == Some{x} : Maybe<&2, U32>}, {Ar.Has(F.Areas(Ln.Halves(two), id, alt), 2n, q) == True{} : Bool}, h)

def word(+bs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +alt: Nat, +v: Mm.Buffers, +q: U32, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), h: S.Control.is(v, U32.add(Gr.U(Nat.double(alt)), q), x), +g: {Ar.Has(F.Areas(Ln.Halves(two), id, alt), 3n, q) == True{} : Bool}) -> V.Holds(3n, q, x, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), bs):
  (Sc.read.zero(v, bs, Ln.Start(l, two), Sl.Slice.size(two), U32.add(Gr.U(Nat.double(alt)), q), x, Ln.fits(two, sm), vw, h), g)

def given.at(b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +alt: Nat, +t0: U32, +t1: U32, +u0: U32, +u1: U32, +kl: U32, +kh: U32, +sm: Sw.Small(two), +e: U32, +he: V.Holds(1n, 47, e, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), bs), +kr: {Me.Read(cs, 0, Ar.Addr(F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), 1n, 47)) == Me.Read(bs, 0, Ar.Addr(F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), 1n, 47)) : Maybe<&2, U32>}, +al: V.All(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(b))}, 2, F.At0(b, u0, 2), F.At0(Bool.not(b), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs), s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>) -> Given(cs, two, l, b, id, kl, kh, e):
  match b al s:
    case True{} +al Tuple{+u, +vw}:
      ((noted(cs, two, l, id, alt, 2, 2, V.find(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(True{}))}, 2, F.At0(True{}, u0, 2), F.At0(Bool.not(True{}), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 2n, 2, Ar.Num{2}, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs, al, {==})), (noted(cs, two, l, id, alt, 4, kl, V.find(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(True{}))}, 2, F.At0(True{}, u0, 2), F.At0(Bool.not(True{}), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 2n, 4, Ar.Num{kl}, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs, al, {==})), noted(cs, two, l, id, alt, 5, kh, V.find(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(True{}))}, 2, F.At0(True{}, u0, 2), F.At0(Bool.not(True{}), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 2n, 5, Ar.Num{kh}, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs, al, {==})))), (u, (vw, (Ln.link([V.Cell{1n, 17, Ar.Num{0}}], cs, two, l, Ln.Halves(two), u, 17n, 0, Ln.halves(two), sm, vw, {==}, (V.find(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(True{}))}, 2, F.At0(True{}, u0, 2), F.At0(Bool.not(True{}), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 1n, 17, Ar.Num{0}, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), (Ln.link([V.Cell{1n, 47, Ar.Num{e}}], cs, two, l, Ln.Halves(two), u, 47n, e, Ln.halves(two), sm, vw, {==}, ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ar.Addr(F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), 1n, 47)), Me.Read(bs, 0, Ar.Addr(F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), 1n, 47)), Some{e}, kr, K.p2.fst({Me.Read(bs, 0, Ar.Addr(F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), 1n, 47)) == Some{e} : Maybe<&2, U32>}, {Ar.Has(F.Areas(Ln.Halves(two), id, alt), 1n, 47) == True{} : Bool}, he)), {==}), Unit{}), {==}), (Ln.link([V.Cell{1n, 104, Ar.Num{U32.add(S.Bytes(id), 12)}}], cs, two, l, Ln.Halves(two), u, 104n, U32.add(S.Bytes(id), 12), Ln.halves(two), sm, vw, {==}, (V.find(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(True{}))}, 2, F.At0(True{}, u0, 2), F.At0(Bool.not(True{}), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 1n, 104, Ar.Ptr{2n, 3}, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), Ln.link([V.Cell{1n, 105, Ar.Num{2}}], cs, two, l, Ln.Halves(two), u, 105n, 2, Ln.halves(two), sm, vw, {==}, (V.find(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(True{}))}, 2, F.At0(True{}, u0, 2), F.At0(Bool.not(True{}), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 1n, 105, Ar.Num{2}, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs, al, {==}), Unit{}), {==})))))))
    case False{} +al Tuple{+u, +vw}:
      ((noted(cs, two, l, id, alt, 3, 2, V.find(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(False{}))}, 2, F.At0(False{}, u0, 2), F.At0(Bool.not(False{}), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 2n, 3, Ar.Num{2}, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs, al, {==})), (noted(cs, two, l, id, alt, 4, kl, V.find(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(False{}))}, 2, F.At0(False{}, u0, 2), F.At0(Bool.not(False{}), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 2n, 4, Ar.Num{kl}, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs, al, {==})), noted(cs, two, l, id, alt, 5, kh, V.find(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(False{}))}, 2, F.At0(False{}, u0, 2), F.At0(Bool.not(False{}), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 2n, 5, Ar.Num{kh}, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs, al, {==})))), (u, (vw, (Ln.link([V.Cell{1n, 17, Ar.Num{0}}], cs, two, l, Ln.Halves(two), u, 17n, 0, Ln.halves(two), sm, vw, {==}, (V.find(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(False{}))}, 2, F.At0(False{}, u0, 2), F.At0(Bool.not(False{}), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 1n, 17, Ar.Num{0}, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), (Ln.link([V.Cell{1n, 47, Ar.Num{e}}], cs, two, l, Ln.Halves(two), u, 47n, e, Ln.halves(two), sm, vw, {==}, ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ar.Addr(F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), 1n, 47)), Me.Read(bs, 0, Ar.Addr(F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), 1n, 47)), Some{e}, kr, K.p2.fst({Me.Read(bs, 0, Ar.Addr(F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), 1n, 47)) == Some{e} : Maybe<&2, U32>}, {Ar.Has(F.Areas(Ln.Halves(two), id, alt), 1n, 47) == True{} : Bool}, he)), {==}), Unit{}), {==}), (Ln.link([V.Cell{1n, 104, Ar.Num{U32.add(S.Bytes(id), 8)}}], cs, two, l, Ln.Halves(two), u, 104n, U32.add(S.Bytes(id), 8), Ln.halves(two), sm, vw, {==}, (V.find(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(False{}))}, 2, F.At0(False{}, u0, 2), F.At0(Bool.not(False{}), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 1n, 104, Ar.Ptr{2n, 2}, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), Ln.link([V.Cell{1n, 105, Ar.Num{2}}], cs, two, l, Ln.Halves(two), u, 105n, 2, Ln.halves(two), sm, vw, {==}, (V.find(F.Words(0, Ar.Ptr{2n, U32.add(2, Me.Bit(False{}))}, 2, F.At0(False{}, u0, 2), F.At0(Bool.not(False{}), u1, 2), Ar.Num{kl}, Ar.Num{kh}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 1n, 105, Ar.Num{2}, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), cs, al, {==}), Unit{}), {==})))))))

def ended(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +b: Bool, +id: Nat, +alt: Nat, +t0: U32, +t1: U32, +kl: U32, +kh: U32, +v: Mm.Buffers, +e: U32, +u0: U32, +u1: U32, +sm: Sw.Small(two), +fi: Ar.Areas.fine(F.Areas(Ln.Halves(two), id, alt)), +r: L.Room(vs), +ha: L.Has.all(V.Un(F.Facts(Ln.Start(l, two), b), F.Areas(Ln.Halves(two), id, alt)), vs), +vw: S.View.of(bs, l, two, v), +hl: Li.Le(1n+l, N.Lanes.most()), +hp: S.Link.is(v, two, G.At.epoch(), e), +ho: S.Link.is(v, two, G.At.own(), S.Bytes(id)), +hv: Value.at(v, alt, kl, kh), +h6: S.Note.is(bs, id, 6, t0), +h7: S.Note.is(bs, id, 7, t1), +ht: {Bool.pick(U32, b, t1, t0) == 0 : U32}, q: T.Until(Me.Code.run(G.Group.slice(G.Finish()), n, 0, 0, vs, bs), F.Rest(), F.Given(u0, u1, t0, t1, Ar.Num{kl}, Ar.Num{kh}, b), n, vs, F.Facts(Ln.Start(l, two), b), bs, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), 0, Ar.Addr(F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), 1n, 47))) -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Finish()), n, 0, 0, vs, bs) == T.Code(F.Rest(), n, L.Puts(V.Un(Con{V.Fact{Ma.Run(), Ar.Num{0}}, Con{V.Fact{G.Taken(), Ar.Num{1}}, Con{V.Fact{G.Ent(), Ar.Num{0}}, F.Read(Ar.Num{kl}, Ar.Num{kh})}}}, F.Areas(Ln.Halves(two), id, alt)), vs), cs) : Maybe<&2, Me.St>}, Given(cs, two, l, b, id, kl, kh, e))):
  match q:
    case (+cs, (+run, ((_, (_, (_, +al))), (_, (+kr, +ks))))):
      (cs, (run, given.at(b, bs, cs, two, l, id, alt, t0, t1, u0, u1, kl, kh, sm, e, Ln.holds(bs, two, l, Ln.Halves(two), v, 47n, e, Ln.halves(two), sm, vw, hp, {==}), kr, al, Sw.view.move(l, two, v, bs, cs, sm, vw, ks))))

def gives.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +b: Bool, +id: Nat, +alt: Nat, +t0: U32, +t1: U32, +kl: U32, +kh: U32, +v: Mm.Buffers, +e: U32, +sm: Sw.Small(two), +fi: Ar.Areas.fine(F.Areas(Ln.Halves(two), id, alt)), +r: L.Room(vs), +ha: L.Has.all(V.Un(F.Facts(Ln.Start(l, two), b), F.Areas(Ln.Halves(two), id, alt)), vs), +vw: S.View.of(bs, l, two, v), +hl: Li.Le(1n+l, N.Lanes.most()), +hp: S.Link.is(v, two, G.At.epoch(), e), +ho: S.Link.is(v, two, G.At.own(), S.Bytes(id)), +hv: Value.at(v, alt, kl, kh), +h6: S.Note.is(bs, id, 6, t0), +h7: S.Note.is(bs, id, 7, t1), +ht: {Bool.pick(U32, b, t1, t0) == 0 : U32}, g2: Hp.Ex(U32, x => S.Note.is(bs, id, 2, x)), g3: Hp.Ex(U32, x => S.Note.is(bs, id, 3, x)), g4: Hp.Ex(U32, x => S.Note.is(bs, id, 4, x)), g5: Hp.Ex(U32, x => S.Note.is(bs, id, 5, x)), m17: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(17n), x)>, m104: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(104n), x)>, m105: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(105n), x)>) -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Finish()), n, 0, 0, vs, bs) == T.Code(F.Rest(), n, L.Puts(V.Un(Con{V.Fact{Ma.Run(), Ar.Num{0}}, Con{V.Fact{G.Taken(), Ar.Num{1}}, Con{V.Fact{G.Ent(), Ar.Num{0}}, F.Read(Ar.Num{kl}, Ar.Num{kh})}}}, F.Areas(Ln.Halves(two), id, alt)), vs), cs) : Maybe<&2, Me.St>}, Given(cs, two, l, b, id, kl, kh, e))):
  match hv g2 g3 g4 g5 m17 m104 m105:
    case Tuple{+v0, +v1} Tuple{+u0, +e2} Tuple{+u1, +e3} Tuple{+x, +e4} Tuple{+y, +e5} Tuple{+d, +f17} Tuple{+ec, +f104} Tuple{+ev, +f105}:
      ended(vs, bs, two, l, n, b, id, alt, t0, t1, kl, kh, v, e, u0, u1, sm, fi, r, ha, vw, hl, hp, ho, (v0, v1), h6, h7, ht, Fi.gives()(vs)(bs)(Ln.Halves(two))(id)(alt)(Ln.Start(l, two))(n)(b)(d)(Ar.Num{ec})(ev)(u0)(u1)(Ar.Num{x})(Ar.Num{y})(t0)(t1)(Ar.Num{kl})(Ar.Num{kh})(0)(Ar.Addr(F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), 1n, 47))(ht)(fi)(r)(ha)((Ln.holds(bs, two, l, Ln.Halves(two), v, 17n, d, Ln.halves(two), sm, vw, f17, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 102n, U32.add(S.Bytes(id), 0), Ln.halves(two), sm, vw, (%Equal.sym(U32, U32.add(S.Bytes(id), 0), S.Bytes(id), Gr.zero(S.Bytes(id))) : S.Link.is(v, two, G.At.own(), _); ho), {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 104n, ec, Ln.halves(two), sm, vw, f104, {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 105n, ev, Ln.halves(two), sm, vw, f105, {==}), (note(bs, two, l, id, alt, 2, u0, e2, {==}), (note(bs, two, l, id, alt, 3, u1, e3, {==}), (note(bs, two, l, id, alt, 4, x, e4, {==}), (note(bs, two, l, id, alt, 5, y, e5, {==}), (note(bs, two, l, id, alt, 6, t0, h6, {==}), (note(bs, two, l, id, alt, 7, t1, h7, {==}), (word(bs, two, l, id, alt, v, 0, kl, sm, vw, v0, {==}), (word(bs, two, l, id, alt, v, 1, kh, sm, vw, v1, {==}), Unit{})))))))))))))(Ln.misses(F.Words(d, Ar.Num{ec}, ev, u0, u1, Ar.Num{x}, Ar.Num{y}, t0, t1, Ar.Num{kl}, Ar.Num{kh}), 47, F.Areas(Ln.Halves(two), id, alt), Ln.Start(l, two), fi, {==}, {==}, {==})))

def gives() -> Gives.law():
  +vs => +bs => +two => +l => +n => +b => +id => +alt => +t0 => +t1 => +kl => +kh => +v => +e => +sm => +fi => +r => +ha => +vw => +hl => +hp => +ho => +hv => +h6 => +h7 => +ht => g2 => g3 => g4 => g5 =>
    gives.of(vs, bs, two, l, n, b, id, alt, t0, t1, kl, kh, v, e, sm, fi, r, ha, vw, hl, hp, ho, hv, h6, h7, ht, g2, g3, g4, g5, Ln.there(bs, two, l, v, 17n, {==}, sm, vw), Ln.there(bs, two, l, v, 104n, {==}, sm, vw), Ln.there(bs, two, l, v, 105n, {==}, sm, vw))

# So the value of the offer is said as N.Said.now asks: the next dispatch reads it in its bank, and in the other bank the word is there, or this lane still has to write it. o: the lanes that had their turn
def said.now(+cs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +id: Nat, +kl: U32, +kh: U32, +e: U32, +o: Nat, +hl: Li.Le(1n+l, N.Lanes.most()), q: N.Word.quiet(cs, id, U32.add(2, Me.Bit(b))), h: Given(cs, two, l, b, id, kl, kh, e)) -> Gc.And(N.Word.comes(cs, two, e, o, id, U32.add(2, Me.Bit(Bool.not(b))), 2), N.Word.comes(cs, two, e, 0n, id, U32.add(2, Me.Bit(b)), 2)):
  match h:
    case ((+n1, _), (+u, (+vw, (_, (+ep, (+ec, +ev)))))):
      (Inl{n1}, Inr{(q, (l, (Li.le.zero(l), (hl, ((u, (vw, ep)), ((u, (vw, ec)), (u, (vw, ev))))))))})
