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
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/epoch_text.bend as Y
import ../../Machine/proofs/epoch.bend as Ep
import ./lanes_boards.bend as Bo
import ./lanes_links.bend as Ln

# A lane hears of a new epoch
# ===========================
#
# Epoch.see of ../../Machine/group.bend, said of the views of the state. e: the epoch that the first lane says in the bank b, which this dispatch reads. x: the epoch that the lane l knows.

# it has no work, nothing to say in the other bank, and room in its piece. made: whether it has a memory of this epoch is as before
def Forgot(+two: Nat, +u: Mm.Buffers, +e: U32, +made: U32) -> Data:
  Gc.And(S.Link.is(u, two, G.At.epoch(), e), Gc.And(S.Link.is(u, two, 17, 0), Gc.And(S.Link.is(u, two, G.At.echo(), 0), Gc.And(S.Link.is(u, two, G.At.full(), 0), S.Link.is(u, two, G.At.made(), made)))))

# STATEMENTS. In the same epoch no word of the memory changes
def Same.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+half: Nat -> @+n: U32 -> @+b: Bool -> @+e: U32 -> @+x: U32 -> @+v: Mm.Buffers -> Ln.Half(half, two) -> Sw.Small(two) -> Ar.Areas.fine(Ln.Areas(half)) -> L.Room(vs) -> L.Has.all(V.Un(Ln.Told.facts(Ln.Start(l, two), b), Ln.Areas(half)), vs) -> S.Link.is(bs, two, U32.add(G.At.epochs(), Me.Bit(b)), e) -> S.View.of(bs, l, two, v) -> S.Link.is(v, two, G.At.epoch(), x) -> {e == x : U32} -> {Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts([L.Known{G.T(), e}], vs), bs}} : Maybe<&2, Me.St>}

# in another one the lane forgets its work
def Forgets.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+half: Nat -> @+n: U32 -> @+b: Bool -> @+e: U32 -> @+x: U32 -> @+v: Mm.Buffers -> @+made: U32 -> Ln.Half(half, two) -> Sw.Small(two) -> Ar.Areas.fine(Ln.Areas(half)) -> L.Room(vs) -> L.Has.all(V.Un(Ln.Told.facts(Ln.Start(l, two), b), Ln.Areas(half)), vs) -> S.Link.is(bs, two, U32.add(G.At.epochs(), Me.Bit(b)), e) -> S.View.of(bs, l, two, v) -> S.Link.is(v, two, G.At.epoch(), x) -> S.Link.is(v, two, G.At.made(), made) -> {U32.is_eq(e, x) == False{} : Bool} -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(List.append(&2, V.Fact, Y.Nothing(), [V.Fact{G.T(), Ar.Num{e}}]), Ln.Areas(half)), vs), cs}} : Maybe<&2, Me.St>}, Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), Forgot(two, u, e, made)))))

# Their proofs
# ------------

def said(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +half: Nat, +n: U32, +b: Bool, +e: U32, +x: U32, +v: Mm.Buffers, +eh: Ln.Half(half, two), +sm: Sw.Small(two), +fi: Ar.Areas.fine(Ln.Areas(half)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Ln.Told.facts(Ln.Start(l, two), b), Ln.Areas(half)), vs), +he: S.Link.is(bs, two, U32.add(G.At.epochs(), Me.Bit(b)), e), +vw: S.View.of(bs, l, two, v), +hx: S.Link.is(v, two, G.At.epoch(), x)) -> {V.Num(Y.Said(), n, vs, bs) == Some{e} : Maybe<&2, U32>}:
  Ln.told(G.At.epochs(), vs, bs, two, half, Ln.Start(l, two), n, b, e, eh, fi, r, ha, he)

def facts(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +half: Nat, +n: U32, +b: Bool, +e: U32, +x: U32, +v: Mm.Buffers, +eh: Ln.Half(half, two), +sm: Sw.Small(two), +fi: Ar.Areas.fine(Ln.Areas(half)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Ln.Told.facts(Ln.Start(l, two), b), Ln.Areas(half)), vs), +he: S.Link.is(bs, two, U32.add(G.At.epochs(), Me.Bit(b)), e), +vw: S.View.of(bs, l, two, v), +hx: S.Link.is(v, two, G.At.epoch(), x)) -> L.Has.all(V.Un(Y.Facts(Ln.Start(l, two)), Ln.Areas(half)), vs):
  (V.known(Ln.Told.facts(Ln.Start(l, two), b), vs, G.Rel(), Ar.Wrd{1n, 0}, Ln.Areas(half), ha, {==}), (V.known(Ln.Told.facts(Ln.Start(l, two), b), vs, G.Base(), Ar.Num{Ln.Start(l, two)}, Ln.Areas(half), ha, {==}), Unit{}))

def ne.self(+x: U32) -> {U32.is_ne(x, x) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(x, x), True{}, No.eq.same(x)) : {Bool.not(_) == False{} : Bool}
  {==}

def same.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +half: Nat, +n: U32, +b: Bool, +e: U32, +x: U32, +v: Mm.Buffers, +eh: Ln.Half(half, two), +sm: Sw.Small(two), +fi: Ar.Areas.fine(Ln.Areas(half)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Ln.Told.facts(Ln.Start(l, two), b), Ln.Areas(half)), vs), +he: S.Link.is(bs, two, U32.add(G.At.epochs(), Me.Bit(b)), e), +vw: S.View.of(bs, l, two, v), +hx: S.Link.is(v, two, G.At.epoch(), x), +ex: {e == x : U32}) -> {Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts([L.Known{G.T(), e}], vs), bs}} : Maybe<&2, Me.St>}:
  +us = {[V.Fact{G.T(), Ar.Num{e}}] : V.Facts()}
  +ps = {[V.Cell{1n, G.At.epoch(), Ar.Num{x}}] : V.Cells()}
  +t = Ma.Ne(G.V(G.T()), G.M(G.K(G.At.epoch())))
  +g = facts(vs, bs, two, l, half, n, b, e, x, v, eh, sm, fi, r, ha, he, vw, hx)
  +su = {(g, ({==}, (V.known(Y.Facts(Ln.Start(l, two)), vs, G.Base(), Ar.Num{Ln.Start(l, two)}, Ln.Areas(half), g, {==}), (Ln.holds(bs, two, l, half, v, 47n, x, eh, sm, vw, hx, {==}), Unit{})))) : R.Sure(us, vs, Y.Facts(Ln.Start(l, two)), ps, bs, Ln.Areas(half), Ln.Start(l, two))}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs), R.Run(Ep.Test(), n, us, vs, bs, Ln.Areas(half)), Some{Me.St{L.Puts([L.Known{G.T(), e}], vs), bs}},
    St.set.by(G.T(), Y.Said(), Ep.Test(), n, Nil{}, vs, bs, Ln.Areas(half), Ar.Num{e}, said(vs, bs, two, l, half, n, b, e, x, v, eh, sm, fi, r, ha, he, vw, hx)),
    Equal.trans(Maybe<&2, Me.St>, R.Run(Ep.Test(), n, us, vs, bs, Ln.Areas(half)), R.Run(Bool.pick(Sh.Code, U32.is_ne(Me.Bit(U32.is_ne(e, x)), 0), Ep.Forgets(), Ma.End()), n, us, vs, bs, Ln.Areas(half)), Some{Me.St{L.Puts([L.Known{G.T(), e}], vs), bs}},
      T.ask(t, Ep.Forgets(), Ma.End(), n, us, vs, Y.Facts(Ln.Start(l, two)), ps, bs, Ln.Areas(half), Ln.Start(l, two), Ar.Num{Me.Bit(U32.is_ne(e, x))}, r, fi, su, {==}),
      (%Equal.sym(Bool, U32.is_ne(Me.Bit(U32.is_ne(e, x)), 0), U32.is_ne(e, x), T.bit(U32.is_ne(e, x))) : {R.Run(Bool.pick(Sh.Code, _, Ep.Forgets(), Ma.End()), n, us, vs, bs, Ln.Areas(half)) == Some{Me.St{L.Puts([L.Known{G.T(), e}], vs), bs}} : Maybe<&2, Me.St>};
       %ex : {R.Run(Bool.pick(Sh.Code, U32.is_ne(e, _), Ep.Forgets(), Ma.End()), n, us, vs, bs, Ln.Areas(half)) == Some{Me.St{L.Puts([L.Known{G.T(), e}], vs), bs}} : Maybe<&2, Me.St>};
       %Equal.sym(Bool, U32.is_ne(e, e), False{}, ne.self(e)) : {R.Run(Bool.pick(Sh.Code, _, Ep.Forgets(), Ma.End()), n, us, vs, bs, Ln.Areas(half)) == Some{Me.St{L.Puts([L.Known{G.T(), e}], vs), bs}} : Maybe<&2, Me.St>}; {==})))

def same() -> Same.law():
  +vs => +bs => +two => +l => +half => +n => +b => +e => +x => +v => +eh => +sm => +fi => +r => +ha => +he => +vw => +hx => +ex => same.of(vs, bs, two, l, half, n, b, e, x, v, eh, sm, fi, r, ha, he, vw, hx, ex)

def after(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +half: Nat, +e: U32, +made: U32, +eh: Ln.Half(half, two), +sm: Sw.Small(two), +al: V.All(Y.Words(0, e, 0, 0, 0, 0, 0, 0, 0), Ln.Areas(half), Ln.Start(l, two), cs), +hm: V.Holds(1n, 86, made, Ln.Areas(half), Ln.Start(l, two), bs), +kp: {Me.Read(cs, 0, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, 86)) == Me.Read(bs, 0, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, 86)) : Maybe<&2, U32>},
    s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>) -> Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), Forgot(two, u, e, made))):
  match s:
    case (+u, +vw):
      (u, (vw, (Ln.link(Y.Words(0, e, 0, 0, 0, 0, 0, 0, 0), cs, two, l, half, u, 47n, e, eh, sm, vw, {==}, al, {==}), (Ln.link(Y.Words(0, e, 0, 0, 0, 0, 0, 0, 0), cs, two, l, half, u, 17n, 0, eh, sm, vw, {==}, al, {==}), (Ln.link(Y.Words(0, e, 0, 0, 0, 0, 0, 0, 0), cs, two, l, half, u, 104n, 0, eh, sm, vw, {==}, al, {==}), (Ln.link(Y.Words(0, e, 0, 0, 0, 0, 0, 0, 0), cs, two, l, half, u, 87n, 0, eh, sm, vw, {==}, al, {==}),
        Ln.link([V.Cell{1n, 86, Ar.Num{made}}], cs, two, l, half, u, 86n, made, eh, sm, vw, {==}, ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, 86)), Me.Read(bs, 0, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, 86)), Some{made}, kp, K.p2.fst({Me.Read(bs, 0, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, 86)) == Some{made} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(half), 1n, 86) == True{} : Bool}, hm)), {==}), Unit{}), {==})))))))

def forgets.at(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +half: Nat, +n: U32, +b: Bool, +e: U32, +x: U32, +v: Mm.Buffers, +work: U32, +us: U32, +fu: U32, +aw: U32, +ec: U32, +fo: U32, +co: U32, +fl: U32, +made: U32, +eh: Ln.Half(half, two), +sm: Sw.Small(two), +fi: Ar.Areas.fine(Ln.Areas(half)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Ln.Told.facts(Ln.Start(l, two), b), Ln.Areas(half)), vs), +he: S.Link.is(bs, two, U32.add(G.At.epochs(), Me.Bit(b)), e), +vw: S.View.of(bs, l, two, v), +hx: S.Link.is(v, two, G.At.epoch(), x), +hm: S.Link.is(v, two, G.At.made(), made), q: R.Ends(Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs), Y.After(True{}, e, work, x, us, fu, aw, ec, fo, co, fl), vs, Y.Facts(Ln.Start(l, two)), bs, Ln.Areas(half), Ln.Start(l, two), 0, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, 86))) -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(List.append(&2, V.Fact, Y.Nothing(), [V.Fact{G.T(), Ar.Num{e}}]), Ln.Areas(half)), vs), cs}} : Maybe<&2, Me.St>}, Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), Forgot(two, u, e, made))))):
  match q:
    case (+cs, (+run, ((_, (_, (_, +al))), (_, (+kr, +ks))))):
      (cs, (run, after(bs, cs, two, l, half, e, made, eh, sm, al, Ln.holds(bs, two, l, half, v, 86n, made, eh, sm, vw, hm, {==}), kr, Sw.view.move(l, two, v, bs, cs, sm, vw, ks))))

def ends(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +half: Nat, +n: U32, +b: Bool, +e: U32, +x: U32, +v: Mm.Buffers, +work: U32, +us: U32, +fu: U32, +aw: U32, +ec: U32, +fo: U32, +co: U32, +fl: U32, +made: U32, +eh: Ln.Half(half, two), +sm: Sw.Small(two), +fi: Ar.Areas.fine(Ln.Areas(half)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Ln.Told.facts(Ln.Start(l, two), b), Ln.Areas(half)), vs), +he: S.Link.is(bs, two, U32.add(G.At.epochs(), Me.Bit(b)), e), +vw: S.View.of(bs, l, two, v), +hx: S.Link.is(v, two, G.At.epoch(), x), +hm: S.Link.is(v, two, G.At.made(), made), q: R.Ends(Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs), Y.After(U32.is_ne(e, x), e, work, x, us, fu, aw, ec, fo, co, fl), vs, Y.Facts(Ln.Start(l, two)), bs, Ln.Areas(half), Ln.Start(l, two), 0, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, 86)), +ne: {U32.is_eq(e, x) == False{} : Bool}) -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(List.append(&2, V.Fact, Y.Nothing(), [V.Fact{G.T(), Ar.Num{e}}]), Ln.Areas(half)), vs), cs}} : Maybe<&2, Me.St>}, Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), Forgot(two, u, e, made))))):
  +g = {(%ne : R.Ends(Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs), Y.After(Bool.not(_), e, work, x, us, fu, aw, ec, fo, co, fl), vs, Y.Facts(Ln.Start(l, two)), bs, Ln.Areas(half), Ln.Start(l, two), 0, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, 86)); q) : R.Ends(Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs), Y.After(True{}, e, work, x, us, fu, aw, ec, fo, co, fl), vs, Y.Facts(Ln.Start(l, two)), bs, Ln.Areas(half), Ln.Start(l, two), 0, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, 86))}
  forgets.at(vs, bs, two, l, half, n, b, e, x, v, work, us, fu, aw, ec, fo, co, fl, made, eh, sm, fi, r, ha, he, vw, hx, hm, g)

def forgets.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +half: Nat, +n: U32, +b: Bool, +e: U32, +x: U32, +v: Mm.Buffers, +made: U32, +eh: Ln.Half(half, two), +sm: Sw.Small(two), +fi: Ar.Areas.fine(Ln.Areas(half)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Ln.Told.facts(Ln.Start(l, two), b), Ln.Areas(half)), vs), +he: S.Link.is(bs, two, U32.add(G.At.epochs(), Me.Bit(b)), e), +vw: S.View.of(bs, l, two, v), +hx: S.Link.is(v, two, G.At.epoch(), x), +hm: S.Link.is(v, two, G.At.made(), made), +ne: {U32.is_eq(e, x) == False{} : Bool}, hwork: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(17n), x)>, hus: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(80n), x)>, hfu: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(81n), x)>, haw: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(84n), x)>, hec: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(104n), x)>, hfo: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(96n), x)>, hco: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(97n), x)>, hfl: Sigma<&2, &2, U32, x => S.Link.is(v, two, Gr.U(87n), x)>) -> Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Epoch.see()), n, 0, 0, vs, bs) == Some{Me.St{L.Puts(V.Un(List.append(&2, V.Fact, Y.Nothing(), [V.Fact{G.T(), Ar.Num{e}}]), Ln.Areas(half)), vs), cs}} : Maybe<&2, Me.St>}, Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, l, two, u), Forgot(two, u, e, made))))):
  match hwork hus hfu haw hec hfo hco hfl:
    case Tuple{+work, +gwork} Tuple{+us, +gus} Tuple{+fu, +gfu} Tuple{+aw, +gaw} Tuple{+ec, +gec} Tuple{+fo, +gfo} Tuple{+co, +gco} Tuple{+fl, +gfl}:
      ends(vs, bs, two, l, half, n, b, e, x, v, work, us, fu, aw, ec, fo, co, fl, made, eh, sm, fi, r, ha, he, vw, hx, hm,
        Ep.sees()(vs)(bs)(half)(Ln.Start(l, two))(n)(e)(work)(x)(us)(fu)(aw)(ec)(fo)(co)(fl)(0)(Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, 86))(said(vs, bs, two, l, half, n, b, e, x, v, eh, sm, fi, r, ha, he, vw, hx))(fi)(r)(facts(vs, bs, two, l, half, n, b, e, x, v, eh, sm, fi, r, ha, he, vw, hx))((Ln.holds(bs, two, l, half, v, 17n, work, eh, sm, vw, gwork, {==}), (Ln.holds(bs, two, l, half, v, 47n, x, eh, sm, vw, hx, {==}), (Ln.holds(bs, two, l, half, v, 80n, us, eh, sm, vw, gus, {==}), (Ln.holds(bs, two, l, half, v, 81n, fu, eh, sm, vw, gfu, {==}), (Ln.holds(bs, two, l, half, v, 84n, aw, eh, sm, vw, gaw, {==}), (Ln.holds(bs, two, l, half, v, 104n, ec, eh, sm, vw, gec, {==}), (Ln.holds(bs, two, l, half, v, 96n, fo, eh, sm, vw, gfo, {==}), (Ln.holds(bs, two, l, half, v, 97n, co, eh, sm, vw, gco, {==}), (Ln.holds(bs, two, l, half, v, 87n, fl, eh, sm, vw, gfl, {==}), Unit{}))))))))))(Ln.misses(Y.Words(work, x, us, fu, aw, ec, fo, co, fl), 86, Ln.Areas(half), Ln.Start(l, two), fi, {==}, {==}, {==})), ne)

def forgets() -> Forgets.law():
  +vs => +bs => +two => +l => +half => +n => +b => +e => +x => +v => +made => +eh => +sm => +fi => +r => +ha => +he => +vw => +hx => +hm => +ne =>
    forgets.of(vs, bs, two, l, half, n, b, e, x, v, made, eh, sm, fi, r, ha, he, vw, hx, hm, ne, Ln.there(bs, two, l, v, 17n, {==}, sm, vw), Ln.there(bs, two, l, v, 80n, {==}, sm, vw), Ln.there(bs, two, l, v, 81n, {==}, sm, vw), Ln.there(bs, two, l, v, 84n, {==}, sm, vw), Ln.there(bs, two, l, v, 104n, {==}, sm, vw), Ln.there(bs, two, l, v, 96n, {==}, sm, vw), Ln.there(bs, two, l, v, 97n, {==}, sm, vw), Ln.there(bs, two, l, v, 87n, {==}, sm, vw))

# The first lane begins an epoch
# ==============================

# STATEMENT. It counts the epoch, and goes on in the code c. The number of stops is one more: i is the word 12 of control
def Begins.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+half: Nat -> @+n: U32 -> @+c: Sh.Code -> @+e: U32 -> @+k: U32 -> Ln.Half(half, two) -> Ar.Areas.fine(Ln.Areas(half)) -> L.Room(vs) -> L.Has.all(V.Un(Y.Facts(0), Ln.Areas(half)), vs) ->
    S.Link.is(bs, two, G.At.epoch(), e) -> S.Control.is(bs, G.Host.stops(), k) ->
      Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Epoch.next(c)), n, 0, 0, vs, bs) == T.Code(c, n, L.Puts([L.Known{Ma.Run(), 0}], vs), cs) : Maybe<&2, Me.St>}, Gc.And(S.Link.is(cs, two, G.At.epoch(), U32.inc(e)), S.Control.is(cs, G.Host.stops(), U32.inc(k)))))

def one.more(+x: U32) -> {U32.inc(x) == U32.add(x, 1) : U32}:
  +n = U32.to_nat(x)
  %Ar.as.nat(x) : {U32.inc(_) == U32.add(_, 1) : U32}
  Equal.trans(U32, U32.inc(Gr.U(n)), Gr.U(1n+n), U32.add(Gr.U(n), 1), Bo.next(n), Equal.trans(U32, Gr.U(1n+n), U32.add(1, Gr.U(n)), U32.add(Gr.U(n), 1), Gr.nat(1n, n), Gr.comm(1, Gr.U(n))))

# a word of the first lane, as the areas have it
def root(+bs: Mm.Buffers, +two: Nat, +half: Nat, +q: U32, +x: U32, +eh: Ln.Half(half, two), +g: {Ar.Has(Ln.Areas(half), 1n, q) == True{} : Bool}, h: S.Link.is(bs, two, q, x)) -> V.Holds(1n, q, x, Ln.Areas(half), 0, bs):
  ((%Equal.sym(U32, U32.add(0, U32.add(Gr.U(Nat.double(half)), q)), U32.add(Gr.U(Nat.double(half)), q), Gr.zero.l(U32.add(Gr.U(Nat.double(half)), q))) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; %Equal.sym(Nat, Nat.double(half), Sl.Slice.links(two), eh) : {Me.Read(bs, 0, U32.add(Gr.U(_), q)) == Some{x} : Maybe<&2, U32>}; h), g)

def root.back(+cs: Mm.Buffers, +two: Nat, +half: Nat, +q: U32, +x: U32, +eh: Ln.Half(half, two), h: V.Holds(1n, q, x, Ln.Areas(half), 0, cs)) -> S.Link.is(cs, two, q, x):
  %eh : {Me.Read(cs, 0, U32.add(Gr.U(_), q)) == Some{x} : Maybe<&2, U32>}
  %Gr.zero.l(U32.add(Gr.U(Nat.double(half)), q)) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}
  K.p2.fst({Me.Read(cs, 0, U32.add(0, U32.add(Gr.U(Nat.double(half)), q))) == Some{x} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(half), 1n, q) == True{} : Bool}, h)

def begins.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +half: Nat, +n: U32, +c: Sh.Code, +e: U32, +k: U32, +eh: Ln.Half(half, two), q: T.Until(Me.Code.run(G.Group.slice(G.Epoch.next(c)), n, 0, 0, vs, bs), c, R.State{[V.Fact{Ma.Run(), Ar.Num{0}}], Y.Next.words(U32.add(e, 1), U32.add(k, 1))}, n, vs, Y.Facts(0), bs, Ln.Areas(half), 0, 2, 0)) ->
    Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(G.Group.slice(G.Epoch.next(c)), n, 0, 0, vs, bs) == T.Code(c, n, L.Puts([L.Known{Ma.Run(), 0}], vs), cs) : Maybe<&2, Me.St>}, Gc.And(S.Link.is(cs, two, G.At.epoch(), U32.inc(e)), S.Control.is(cs, G.Host.stops(), U32.inc(k))))):
  match q:
    case (+cs, (+run, ((_, (_, (_, ((+a, _), (+b, _))))), _))):
      (cs, (run, ((%Equal.sym(U32, U32.inc(e), U32.add(e, 1), one.more(e)) : S.Link.is(cs, two, G.At.epoch(), _); root.back(cs, two, half, G.At.epoch(), U32.add(e, 1), eh, b)), (%Equal.sym(U32, U32.inc(k), U32.add(k, 1), one.more(k)) : S.Control.is(cs, G.Host.stops(), _); a))))

def begins() -> Begins.law():
  +vs => +bs => +two => +half => +n => +c => +e => +k => +eh => +fi => +r => +ha => +he => +hk =>
    begins.of(vs, bs, two, half, n, c, e, k, eh, Ep.begins()(vs)(bs)(half)(0)(n)(c)(e)(k)(2)(0)(fi)(r)(ha)(((hk, {==}), (root(bs, two, half, G.At.epoch(), e, eh, {==}, he), Unit{})))(({==}, ({==}, Unit{}))))
