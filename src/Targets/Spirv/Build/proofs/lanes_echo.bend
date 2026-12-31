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
import ../../Machine/proofs/echo_text.bend as E
import ../../Machine/proofs/echo.bend as Ec
import ../../Link/proofs/state.bend as Ls
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln

# A lane says a word of a record a second time
# ============================================
#
# Echo of ../../Machine/group.bend, in the words of the state. b: the bank that this dispatch reads. The lane l has still to write x into the word of the record id for the bank c. When this dispatch reads the bank c, it
# waits, and still has to. Else the record has the word, and the lane owes nothing.

def Owes(+v: Mm.Buffers, +two: Nat, +id: Nat, +c: Bool, +x: U32) -> Data:
  Gc.And(S.Link.is(v, two, G.At.echo(), U32.add(S.Bytes(id), U32.shln(U32.add(2, Me.Bit(c)), 2n))), S.Link.is(v, two, U32.inc(G.At.echo()), x))

def Wrote(+cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +c: Bool, +x: U32, +e: U32) -> Data:
  Gc.And(S.Note.is(cs, id, U32.add(2, Me.Bit(c)), x), Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), Gc.And(S.Link.is(u, two, G.At.epoch(), e), S.Link.is(u, two, G.At.echo(), 0)))))

def Waits(+cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +c: Bool, +x: U32, +e: U32) -> Data:
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), Gc.And(S.Link.is(u, two, G.At.epoch(), e), Owes(u, two, id, c, x))))

def Echoed(+c: Bool, +b: Bool, +cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +x: U32, +e: U32) -> Data:
  Bool.pick(Data, Bool.xor(c, b), Wrote(cs, two, l, id, c, x, e), Waits(cs, two, l, id, c, x, e))

# STATEMENT. The words 2 and 3 of the record are there, whatever they are
def Echo.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+n: U32 -> @+b: Bool -> @+c: Bool -> @+id: Nat -> @+x: U32 -> @+v: Mm.Buffers -> @+e: U32 -> Sw.Small(two) -> Ar.Areas.fine(E.Areas(Ln.Halves(two), id)) -> L.Room(vs) -> L.Has.all(V.Un(E.Facts(Ln.Start(l, two), b), E.Areas(Ln.Halves(two), id)), vs) -> S.View.of(bs, l, two, v) -> S.Link.is(v, two, G.At.epoch(), e) -> Owes(v, two, id, c, x) -> Hp.Ex(U32, y => S.Note.is(bs, id, 2, y)) -> Hp.Ex(U32, y => S.Note.is(bs, id, 3, y)) ->
    Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Echo()), n, 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, Echoed(c, b, cs, two, l, id, x, e)))

# Its proof
# ---------

def note(+bs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +q: U32, +x: U32, h: S.Note.is(bs, id, q, x), +g: {Ar.Has(E.Areas(Ln.Halves(two), id), 2n, q) == True{} : Bool}) -> V.Holds(2n, q, x, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), bs):
  ((%Ls.at.u(id) : {Me.Read(bs, 1, U32.add(_, q)) == Some{x} : Maybe<&2, U32>}; h), g)

def noted(+cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +q: U32, +x: U32, h: V.Holds(2n, q, x, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs)) -> S.Note.is(cs, id, q, x):
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {Me.Read(cs, 1, U32.add(_, q)) == Some{x} : Maybe<&2, U32>}
  K.p2.fst({Me.Read(cs, 1, U32.add(Gr.U(Nat.double(id)), q)) == Some{x} : Maybe<&2, U32>}, {Ar.Has(E.Areas(Ln.Halves(two), id), 2n, q) == True{} : Bool}, h)

def echoed.at(c: Bool, b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +x: U32, +e: U32, +u0: U32, +u1: U32, +sm: Sw.Small(two), +he: V.Holds(1n, 47, e, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), bs), +kr: {Me.Read(cs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)) == Me.Read(bs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)) : Maybe<&2, U32>},
  +al: V.All(R.State.ps(E.After(Some{c}, b, x, u0, u1)), E.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs), s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>) -> Echoed(c, b, cs, two, l, id, x, e):
  match c b al s:
    case False{} False{} +al Tuple{+u, +vw}:
      (u, (vw, (Ln.link([V.Cell{1n, 47, Ar.Num{e}}], cs, two, l, Ln.Halves(two), u, 47n, e, Ln.halves(two), sm, vw, {==}, ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)), Me.Read(bs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)), Some{e}, kr, K.p2.fst({Me.Read(bs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)) == Some{e} : Maybe<&2, U32>}, {Ar.Has(E.Areas(Ln.Halves(two), id), 1n, 47) == True{} : Bool}, he)), {==}), Unit{}), {==}), (Ln.link([V.Cell{1n, 104, Ar.Num{U32.add(S.Bytes(id), 8)}}], cs, two, l, Ln.Halves(two), u, 104n, U32.add(S.Bytes(id), 8), Ln.halves(two), sm, vw, {==}, (V.find(E.Words(Ar.Ptr{2n, 2}, x, u0, u1), 1n, 104, Ar.Ptr{2n, 2}, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), Ln.link([V.Cell{1n, 105, Ar.Num{x}}], cs, two, l, Ln.Halves(two), u, 105n, x, Ln.halves(two), sm, vw, {==}, (V.find(E.Words(Ar.Ptr{2n, 2}, x, u0, u1), 1n, 105, Ar.Num{x}, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==}), Unit{}), {==})))))
    case False{} True{} +al Tuple{+u, +vw}:
      (noted(cs, two, l, id, 2, x, V.find(E.Words(Ar.Num{0}, x, x, u1), 2n, 2, Ar.Num{x}, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==})), (u, (vw, (Ln.link([V.Cell{1n, 47, Ar.Num{e}}], cs, two, l, Ln.Halves(two), u, 47n, e, Ln.halves(two), sm, vw, {==}, ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)), Me.Read(bs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)), Some{e}, kr, K.p2.fst({Me.Read(bs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)) == Some{e} : Maybe<&2, U32>}, {Ar.Has(E.Areas(Ln.Halves(two), id), 1n, 47) == True{} : Bool}, he)), {==}), Unit{}), {==}), Ln.link([V.Cell{1n, 104, Ar.Num{0}}], cs, two, l, Ln.Halves(two), u, 104n, 0, Ln.halves(two), sm, vw, {==}, (V.find(E.Words(Ar.Num{0}, x, x, u1), 1n, 104, Ar.Num{0}, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==}), Unit{}), {==})))))
    case True{} False{} +al Tuple{+u, +vw}:
      (noted(cs, two, l, id, 3, x, V.find(E.Words(Ar.Num{0}, x, u0, x), 2n, 3, Ar.Num{x}, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==})), (u, (vw, (Ln.link([V.Cell{1n, 47, Ar.Num{e}}], cs, two, l, Ln.Halves(two), u, 47n, e, Ln.halves(two), sm, vw, {==}, ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)), Me.Read(bs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)), Some{e}, kr, K.p2.fst({Me.Read(bs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)) == Some{e} : Maybe<&2, U32>}, {Ar.Has(E.Areas(Ln.Halves(two), id), 1n, 47) == True{} : Bool}, he)), {==}), Unit{}), {==}), Ln.link([V.Cell{1n, 104, Ar.Num{0}}], cs, two, l, Ln.Halves(two), u, 104n, 0, Ln.halves(two), sm, vw, {==}, (V.find(E.Words(Ar.Num{0}, x, u0, x), 1n, 104, Ar.Num{0}, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==}), Unit{}), {==})))))
    case True{} True{} +al Tuple{+u, +vw}:
      (u, (vw, (Ln.link([V.Cell{1n, 47, Ar.Num{e}}], cs, two, l, Ln.Halves(two), u, 47n, e, Ln.halves(two), sm, vw, {==}, ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)), Me.Read(bs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)), Some{e}, kr, K.p2.fst({Me.Read(bs, 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47)) == Some{e} : Maybe<&2, U32>}, {Ar.Has(E.Areas(Ln.Halves(two), id), 1n, 47) == True{} : Bool}, he)), {==}), Unit{}), {==}), (Ln.link([V.Cell{1n, 104, Ar.Num{U32.add(S.Bytes(id), 12)}}], cs, two, l, Ln.Halves(two), u, 104n, U32.add(S.Bytes(id), 12), Ln.halves(two), sm, vw, {==}, (V.find(E.Words(Ar.Ptr{2n, 3}, x, u0, u1), 1n, 104, Ar.Ptr{2n, 3}, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==}), Unit{}), {==}), Ln.link([V.Cell{1n, 105, Ar.Num{x}}], cs, two, l, Ln.Halves(two), u, 105n, x, Ln.halves(two), sm, vw, {==}, (V.find(E.Words(Ar.Ptr{2n, 3}, x, u0, u1), 1n, 105, Ar.Num{x}, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), cs, al, {==}), Unit{}), {==})))))

def ended(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +b: Bool, +c: Bool, +id: Nat, +x: U32, +v: Mm.Buffers, +e: U32, +u0: U32, +u1: U32, +sm: Sw.Small(two), +fi: Ar.Areas.fine(E.Areas(Ln.Halves(two), id)), +r: L.Room(vs), +ha: L.Has.all(V.Un(E.Facts(Ln.Start(l, two), b), E.Areas(Ln.Halves(two), id)), vs), +vw: S.View.of(bs, l, two, v), +hp: S.Link.is(v, two, G.At.epoch(), e), +ho: Owes(v, two, id, c, x), q: R.Ends(Me.Code.run(G.Group.slice(G.Echo()), n, 0, 0, vs, bs), E.After(Some{c}, b, x, u0, u1), vs, E.Facts(Ln.Start(l, two), b), bs, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 0, Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47))) ->
  Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Echo()), n, 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, Echoed(c, b, cs, two, l, id, x, e))):
  match q:
    case (+cs, (+run, ((_, (_, (_, +al))), (_, (+kr, +ks))))):
      (cs, (run, echoed.at(c, b, bs, cs, two, l, id, x, e, u0, u1, sm, Ln.holds(bs, two, l, Ln.Halves(two), v, 47n, e, Ln.halves(two), sm, vw, hp, {==}), kr, al, Sw.view.move(l, two, v, bs, cs, sm, vw, ks))))

def owed(c: Bool, +v: Mm.Buffers, +two: Nat, +id: Nat, +y: U32, h: S.Link.is(v, two, G.At.echo(), U32.add(S.Bytes(id), U32.shln(U32.add(2, Me.Bit(c)), 2n)))) -> S.Link.is(v, two, G.At.echo(), Ar.Real(E.Owes(Some{c}), E.Areas(Ln.Halves(two), id))):
  match c h:
    case True{} h:
      h
    case False{} h:
      h

def echo.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +n: U32, +b: Bool, +c: Bool, +id: Nat, +x: U32, +v: Mm.Buffers, +e: U32, +sm: Sw.Small(two), +fi: Ar.Areas.fine(E.Areas(Ln.Halves(two), id)), +r: L.Room(vs), +ha: L.Has.all(V.Un(E.Facts(Ln.Start(l, two), b), E.Areas(Ln.Halves(two), id)), vs), +vw: S.View.of(bs, l, two, v), +hp: S.Link.is(v, two, G.At.epoch(), e), +ho: Owes(v, two, id, c, x), g2: Hp.Ex(U32, y => S.Note.is(bs, id, 2, y)), g3: Hp.Ex(U32, y => S.Note.is(bs, id, 3, y))) ->
  Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Echo()), n, 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}, Echoed(c, b, cs, two, l, id, x, e))):
  match ho g2 g3:
    case Tuple{+h0, +h1} Tuple{+u0, +e2} Tuple{+u1, +e3}:
      ended(vs, bs, two, l, n, b, c, id, x, v, e, u0, u1, sm, fi, r, ha, vw, hp, (h0, h1), Ec.proven()(vs)(bs)(Ln.Halves(two))(id)(Ln.Start(l, two))(n)(b)(Some{c})(x)(u0)(u1)(0)(Ar.Addr(E.Areas(Ln.Halves(two), id), Ln.Start(l, two), 1n, 47))(fi)(r)(ha)(
        (Ln.holds(bs, two, l, Ln.Halves(two), v, 104n, Ar.Real(E.Owes(Some{c}), E.Areas(Ln.Halves(two), id)), Ln.halves(two), sm, vw, owed(c, v, two, id, x, h0), {==}), (Ln.holds(bs, two, l, Ln.Halves(two), v, 105n, x, Ln.halves(two), sm, vw, h1, {==}), (note(bs, two, l, id, 2, u0, e2, {==}), (note(bs, two, l, id, 3, u1, e3, {==}), Unit{})))))(
        Ln.misses(E.Words(E.Owes(Some{c}), x, u0, u1), 47, E.Areas(Ln.Halves(two), id), Ln.Start(l, two), fi, {==}, {==}, {==})))

def echoes() -> Echo.law():
  +vs => +bs => +two => +l => +n => +b => +c => +id => +x => +v => +e => +sm => +fi => +r => +ha => +vw => +hp => +ho => g2 => g3 => echo.of(vs, bs, two, l, n, b, c, id, x, v, e, sm, fi, r, ha, vw, hp, ho, g2, g3)

# What N.Said.now asks of a word stays: the record has it, or this lane still has to write it. o: the lanes that had their turn
def comes(c: Bool, b: Bool, +cs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +x: U32, +e: U32, +o: Nat, +ol: Li.Le(o, l), +hl: Li.Le(1n+l, N.Lanes.most()), +q: N.Word.quiet(cs, id, U32.add(2, Me.Bit(c))), h: Echoed(c, b, cs, two, l, id, x, e)) -> N.Word.comes(cs, two, e, o, id, U32.add(2, Me.Bit(c)), x):
  match c b h:
    case False{} False{} Tuple{+u, Tuple{+vw, Tuple{+ep, Tuple{+ec, +ev}}}}:
      Inr{(q, (l, (ol, (hl, ((u, (vw, ep)), ((u, (vw, ec)), (u, (vw, ev))))))))}
    case False{} True{} Tuple{n, _}:
      Inl{n}
    case True{} False{} Tuple{n, _}:
      Inl{n}
    case True{} True{} Tuple{+u, Tuple{+vw, Tuple{+ep, Tuple{+ec, +ev}}}}:
      Inr{(q, (l, (ol, (hl, ((u, (vw, ep)), ((u, (vw, ec)), (u, (vw, ev))))))))}
