import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/pass_far.bend as Pf
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_lane.bend as L
import ./lanes_lane_ends.bend as En
import ./lanes_now.bend as N

# The end of a pass whose jump gave its values itself
# ===================================================
#
# A jump that takes a value (Deliver of ../../Machine/group.bend) writes it into the frame itself, and sets Many to 0. So the end of the pass writes no value at all. This is ./lanes_lane_ends.bend for this case: Ended asks None.given in
# place of the frame that the values go to. LEMMA words: the end leaves the buffer 0 alone. All else is as there


# The end writes nothing
# ----------------------

# the operation is none on floats, and there is no value to give
def None.given(+n: U32, +vs: En.Vs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Tw.Is(vs, Ma.Many.var(), 0), {Lv.Eval(Ma.Lt(Pe.Op(), G.K(71)), n, vs, bs) == Some{1} : Maybe<&2, U32>})

def given.none(+n: U32, +us: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +hm: Tw.Is(us, Ma.Many.var(), 0), h: Lv.Chose(G.V(Ma.Many.var()), Ma.Let(Ma.U(), Pe.At(), Pe.Both()), Ma.End(), Ma.End(), n, us, bs, ws, cs)) -> {bs == cs : Mm.Buffers}:
  match h:
    case (+x, (+vs, (+ds, (+v, (+arm, r))))):
      +e = {Tw.same(Lv.Eval(G.V(Ma.Many.var()), n, us, bs), x, 0, v, hm) : {x == 0 : U32}}
      +a2 = {(%e : {Lv.Arm(U32.is_ne(_, 0), Ma.Let(Ma.U(), Pe.At(), Pe.Both()), Ma.End(), n, us, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}; arm) : {Lv.Arm(U32.is_ne(0, 0), Ma.Let(Ma.U(), Pe.At(), Pe.Both()), Ma.End(), n, us, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}}
      Equal.trans(Mm.Buffers, bs, ds, cs, Lv.end.bs(us, bs, vs, ds, a2), Lv.end.bs(vs, ds, ws, cs, r))

def values.none(+n: U32, +us: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +hm: Tw.Is(us, Ma.Many.var(), 0), +hc: {Lv.Eval(Ma.Lt(Pe.Op(), G.K(71)), n, us, bs) == Some{1} : Maybe<&2, U32>}, h: Lv.Chose(Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given(), n, us, bs, ws, cs)) -> {bs == cs : Mm.Buffers}:
  match h:
    case (+x, (+vs, (+ds, (+v, (+arm, +r))))):
      +e = {Tw.same(Lv.Eval(Ma.Lt(Pe.Op(), G.K(71)), n, us, bs), x, 1, v, hc) : {x == 1 : U32}}
      +a2 = {(%e : {Lv.Arm(U32.is_ne(_, 0), Ma.End(), Pe.Floats(), n, us, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}; arm) : {Lv.Arm(U32.is_ne(1, 0), Ma.End(), Pe.Floats(), n, us, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}}
      Equal.trans(Mm.Buffers, bs, ds, cs, Lv.end.bs(us, bs, vs, ds, a2),
        given.none(n, vs, ds, ws, cs, Lv.after(Ma.End(), Lv.Fact.exp{G.V(Ma.Many.var()), n, bs, Some{0}}, n, us, bs, vs, ds, {==}, a2, hm), Lv.chose(G.V(Ma.Many.var()), Ma.Let(Ma.U(), Pe.At(), Pe.Both()), Ma.End(), Ma.End(), n, vs, ds, ws, cs, r)))

def behind.arm(o: Bool, +n: U32, +us: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +hm: Tw.Is(us, Ma.Many.var(), 0), +hc: {Lv.Eval(Ma.Lt(Pe.Op(), G.K(71)), n, us, bs) == Some{1} : Maybe<&2, U32>},
  h: {Lv.Arm(o, Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, n, us, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {bs == cs : Mm.Buffers}:
  match o:
    case True{}:
      Equal.sym(Mm.Buffers, cs, bs, Lv.after(Pe.Test(), Lv.Fact.all{bs}, n, us, bs, ws, cs, {==}, h, {==}))
    case False{}:
      values.none(n, us, bs, ws, cs, hm, hc, Lv.chose(Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given(), n, us, bs, ws, cs, h))

def behind.of(+n: U32, +us: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +hm: Tw.Is(us, Ma.Many.var(), 0), +hc: {Lv.Eval(Ma.Lt(Pe.Op(), G.K(71)), n, us, bs) == Some{1} : Maybe<&2, U32>},
  h: Lv.Chose(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, Pe.Step(), n, us, bs, ws, cs)) -> {bs == cs : Mm.Buffers}:
  match h:
    case (+x, (+vs, (+ds, (_, (arm, r))))):
      Equal.trans(Mm.Buffers, bs, ds, cs, behind.arm(U32.is_ne(x, 0), n, us, bs, vs, ds, hm, hc, arm), Equal.sym(Mm.Buffers, cs, ds, Lv.after(Pe.Step(), Lv.Fact.all{ds}, n, vs, ds, ws, cs, {==}, r, {==})))

def words.of(+n: U32, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +q: U32, k: None.given(n, vs, bs), p: Pe.Parts(n, vs, bs, ws, cs)) -> Pe.Same(bs, cs, q):
  match k p:
    case Tuple{+hm, +hc} Tuple{+us, Tuple{+ds, Tuple{+r1, +r2}}}:
      %behind.of(n, us, ds, ws, cs, Lv.after(Pe.Late(), Lv.Fact.exp{G.V(Ma.Many.var()), n, bs, Some{0}}, n, Me.With(U32, vs, G.Goes(), 0, 0), bs, us, ds, {==}, r1, Lv.eval.to(G.V(Ma.Many.var()), G.Goes(), 0, n, vs, bs, 0, {==}, hm)),
        Lv.after(Pe.Late(), Lv.Fact.exp{Ma.Lt(Pe.Op(), G.K(71)), n, bs, Some{1}}, n, Me.With(U32, vs, G.Goes(), 0, 0), bs, us, ds, {==}, r1, Lv.eval.to(Ma.Lt(Pe.Op(), G.K(71)), G.Goes(), 0, n, vs, bs, 1, {==}, hc)),
        Lv.chose(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, Pe.Step(), n, us, ds, ws, cs, r2)) : Pe.Same(bs, _, q)
      Pe.buf.read(bs, ds, 0, q, Lv.after(Pe.Late(), Lv.Fact.buf{0, Mm.Buffers.at(bs, 0)}, n, Me.With(U32, vs, G.Goes(), 0, 0), bs, us, ds, {==}, r1, {==}))

# LEMMA
def words(+n: U32, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +q: U32, k: None.given(n, vs, bs), r: Lv.Ran(Pe.End(), n, vs, bs, ws, cs)) -> Pe.Same(bs, cs, q):
  words.of(n, vs, bs, ws, cs, q, k, Pe.parts(n, vs, bs, ws, cs, r))

# What stays, as in ./lanes_lane_ends.bend
# ----------------------------------------

def Ended(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers) -> Data:
  Gc.And(Le.Room(vs), Gc.And(En.Sized(l, two, bs), Gc.And(En.Placed(l, two, b, vs), Gc.And(None.given(Gr.U(l), vs, bs), Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs)))))

def stays(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +q: Nat, h: Ended(l, two, b, vs, bs, ws, cs), +o: Pf.Out(q, two, En.At(l, two)), +lt: Gc.Le(q, Nat.mul(1n+l, Sl.Slice.size(two)))) -> Pe.Same(bs, cs, Gr.U(q)):
  match h:
    case (_, (_, (_, (+k, +r)))):
      words(Gr.U(l), vs, bs, ws, cs, Gr.U(q), k, r)

def placed.after(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, h: Ended(l, two, b, vs, bs, ws, cs)) -> En.Placed(l, two, b, ws):
  match h:
    case (_, (_, ((h1, (h2, (h3, lb))), (_, +r)))):
      +n = Gr.U(l)
      (Lv.after(Pe.End(), Lv.Fact.exp{G.V(G.Base()), Gr.U(l), bs, Some{Gr.U(En.At(l, two))}}, Gr.U(l), vs, bs, ws, cs, {==}, r, h1), (Lv.after(Pe.End(), Lv.Fact.exp{G.V(G.Rel()), Gr.U(l), bs, Some{Gr.U(Sl.Slice.links(two))}}, Gr.U(l), vs, bs, ws, cs, {==}, r, h2),
        (Lv.after(Pe.End(), Lv.Fact.exp{G.V(G.Bank()), Gr.U(l), bs, Some{Gr.U(b)}}, Gr.U(l), vs, bs, ws, cs, {==}, r, h3), lb)))

def link.same(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +j: Nat, +e: Sh.Exp, +h: Ended(l, two, b, vs, bs, ws, cs), +lt: Gc.Le(j, 128n), +e1: {Lv.Eval(e, Gr.U(l), ws, cs) == Some{Gr.U(j)} : Maybe<&2, U32>}, +e2: {Lv.Eval(e, Gr.U(l), ws, bs) == Some{Gr.U(j)} : Maybe<&2, U32>}, p: En.Placed(l, two, b, ws)) ->
    {Lv.Eval(Sh.Exp.at{0, Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), e))}, Gr.U(l), ws, cs) == Lv.Eval(Sh.Exp.at{0, Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), e))}, Gr.U(l), ws, bs) : Maybe<&2, U32>}:
  match p:
    case (+hb, (+hr, _)):
      Pf.read.at(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), e)), 0, Gr.U(l), ws, bs, cs, Gr.U(Nat.add(En.At(l, two), Nat.add(Sl.Slice.links(two), j))), Pf.link.at(Gr.U(l), two, En.At(l, two), j, ws, cs, hb, hr, e, e1), Pf.link.at(Gr.U(l), two, En.At(l, two), j, ws, bs, hb, hr, e, e2),
        stays(l, two, b, vs, bs, ws, cs, Nat.add(En.At(l, two), Nat.add(Sl.Slice.links(two), j)), h, Pf.out.own(two, En.At(l, two), j), Li.le([En.At(l, two), Sl.Slice.links(two), j], [Li.Two{Li.E.v{2n}, Li.E.k{128n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, (lt, Unit{}), {==})))

def m.same(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +j: Nat, +h: Ended(l, two, b, vs, bs, ws, cs), +lt: Gc.Le(j, 128n)) ->
    {Lv.Eval(Tw.X(G.M(G.K(Gr.U(j)))), Gr.U(l), ws, cs) == Lv.Eval(Tw.X(G.M(G.K(Gr.U(j)))), Gr.U(l), ws, bs) : Maybe<&2, U32>}:
  link.same(l, two, b, vs, bs, ws, cs, j, G.K(Gr.U(j)), h, lt, {==}, {==}, placed.after(l, two, b, vs, bs, ws, cs, h))

def told.same(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +c: Nat, +h: Ended(l, two, b, vs, bs, ws, cs), +lt: Gc.Le(2n+c, 128n), p: En.Placed(l, two, b, ws)) -> {Lv.Eval(En.Told(c), Gr.U(l), ws, cs) == Lv.Eval(En.Told(c), Gr.U(l), ws, bs) : Maybe<&2, U32>}:
  match p:
    case (+hb, (+hr, (+hk, +lb))):
      +lj : Gc.Le(1n+Nat.add(c, b), 128n) = Li.le([c, b], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{128n}}, Li.Two{Li.E.v{1n}, Li.E.k{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.k{128n}, (lt, (lb, Unit{})), {==})
      Pf.read.at(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(Gr.U(c)), G.V(G.Bank())), G.V(G.Base())))), 0, Gr.U(l), ws, bs, cs, Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, b))),
        Pf.first.at(Gr.U(l), two, En.At(l, two), c, b, ws, cs, hb, hr, hk), Pf.first.at(Gr.U(l), two, En.At(l, two), c, b, ws, bs, hb, hr, hk),
        stays(l, two, b, vs, bs, ws, cs, Nat.add(Sl.Slice.links(two), Nat.add(c, b)), h, Pf.out.first(l, two, Nat.add(c, b), lj), Li.le([En.At(l, two), Sl.Slice.links(two), Nat.add(c, b)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{128n}}], Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, (lj, Unit{}), {==})))

def buf.same(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +c: U32, +q: U32, h: Ended(l, two, b, vs, bs, ws, cs), +w: {Lv.Leaves(Pe.End(), Lv.Fact.buf{c, Mm.Buffers.at(bs, c)}) == True{} : Bool}) -> {Me.Read(cs, c, q) == Me.Read(bs, c, q) : Maybe<&2, U32>}:
  match h:
    case (_, (_, (_, (_, +r)))):
      Pe.buf.read(bs, cs, c, q, Lv.after(Pe.End(), Lv.Fact.buf{c, Mm.Buffers.at(bs, c)}, Gr.U(l), vs, bs, ws, cs, w, r, {==}))

def lane.link(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +j: Nat, +x: U32, +h: Ended(l, two, b, vs, bs, ws, cs), +lt: Gc.Le(1n+j, 128n), k: N.Lane.link(bs, two, l, Gr.U(j), x)) -> N.Lane.link(cs, two, l, Gr.U(j), x):
  match h k:
    case Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+f, +g}}}}, Tuple{_, Tuple{_, +r}}}} Tuple{+v, Tuple{+w, +e}}:
      En.link.view(l, two, bs, cs, j, x, (f, g), lt, Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Gr.U(Nat.add(En.At(l, two), Nat.add(Sl.Slice.links(two), j)))), Me.Read(bs, 0, Gr.U(Nat.add(En.At(l, two), Nat.add(Sl.Slice.links(two), j)))), Some{x},
        stays(l, two, b, vs, bs, ws, cs, Nat.add(En.At(l, two), Nat.add(Sl.Slice.links(two), j)), h, Pf.out.own(two, En.At(l, two), j), Li.le([En.At(l, two), Sl.Slice.links(two), j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{128n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, (lt, Unit{}), {==})),
        Sw.link.slot(bs, l, two, v, j, x, f, w, e)), Sw.view.move(l, two, v, bs, cs, (f, g), w, Lv.after(Pe.End(), Lv.Fact.size{0, W.Size(bs, 0)}, Gr.U(l), vs, bs, ws, cs, {==}, r, {==})))

def code.after(+c: Sh.Code, +l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, h: Ended(l, two, b, vs, bs, ws, cs), +w: {Pf.Plain(c) == True{} : Bool}, +v: {Lv.Leaves(Pe.End(), Lv.Fact.code{c, Gr.U(l), bs}) == True{} : Bool}, g: Pf.Reads(c, Gr.U(l), ws, bs, cs), s: Tw.Stays(c, Gr.U(l), vs, bs)) -> Tw.Stays(c, Gr.U(l), ws, cs):
  match h:
    case (+rm, (_, (_, (_, +r)))):
      Pf.row(c, Gr.U(l), ws, bs, cs, Pe.room(Pe.End(), Gr.U(l), vs, bs, ws, cs, rm, r), w, g, Lv.after(Pe.End(), Lv.Fact.code{c, Gr.U(l), bs}, Gr.U(l), vs, bs, ws, cs, v, r, s))

def fixed.after(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +h: Ended(l, two, b, vs, bs, ws, cs), s: Tw.Stays(L.Fixed.code(), Gr.U(l), vs, bs)) -> Tw.Stays(L.Fixed.code(), Gr.U(l), ws, cs):
  +e = buf.same(l, two, b, vs, bs, ws, cs, 3, 4, h, {==})
  code.after(L.Fixed.code(), l, two, b, vs, bs, ws, cs, h, {==}, {==},
    ({==}, (Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => En.Pitch(Gr.U(l), m), Me.Read(cs, 3, 4), Me.Read(bs, 3, 4), e),
      (stays(l, two, b, vs, bs, ws, cs, 2n, h, Inl{Li.le([En.At(l, two)], [], Li.E.k{3n}, Li.E.a{Li.E.v{0n}, Li.E.k{64n}}, Unit{}, {==})}, Li.le([En.At(l, two), Sl.Slice.links(two)], [], Li.E.k{2n}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, Unit{}, {==})),
        (e, ({==}, ({==}, Unit{})))))), s)

def words.after(l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +h: Ended(l, two, b, vs, bs, ws, cs), s: Tw.Stays(G.Group.slice(L.Words.code(l)), Gr.U(l), vs, bs)) -> Tw.Stays(G.Group.slice(L.Words.code(l)), Gr.U(l), ws, cs):
  match l:
    case 0n:
      code.after(G.Group.slice(L.Words.code(0n)), 0n, two, b, vs, bs, ws, cs, h, {==}, {==},
        (m.same(0n, two, b, vs, bs, ws, cs, 48n, h, {==}), (m.same(0n, two, b, vs, bs, ws, cs, 49n, h, {==}), (m.same(0n, two, b, vs, bs, ws, cs, 119n, h, {==}),
          (Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => En.Halved(m), Lv.Eval(Tw.X(G.M(G.K(100))), 0, ws, cs), Lv.Eval(Tw.X(G.M(G.K(100))), 0, ws, bs), m.same(0n, two, b, vs, bs, ws, cs, 100n, h, {==})), Unit{})))), s)
    case 1n+(+p):
      code.after(G.Group.slice(L.Words.code(1n+p)), 1n+p, two, b, vs, bs, ws, cs, h, {==}, {==},
        ({==}, ({==}, (Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => En.Halved(En.High(m)), Lv.Eval(En.Told(52n), Gr.U(1n+p), ws, cs), Lv.Eval(En.Told(52n), Gr.U(1n+p), ws, bs), told.same(1n+p, two, b, vs, bs, ws, cs, 52n, h, {==}, placed.after(1n+p, two, b, vs, bs, ws, cs, h))), Unit{}))), s)

def lo.after(l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +h: Ended(l, two, b, vs, bs, ws, cs), s: Tw.Stays(G.Group.slice(L.Lo.code(l)), Gr.U(l), vs, bs)) -> Tw.Stays(G.Group.slice(L.Lo.code(l)), Gr.U(l), ws, cs):
  match l:
    case 0n:
      {==}
    case 1n+(+p):
      code.after(G.Group.slice(L.Lo.code(1n+p)), 1n+p, two, b, vs, bs, ws, cs, h, {==}, {==},
        (Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => En.Low(ws, m), Lv.Eval(En.Told(52n), Gr.U(1n+p), ws, cs), Lv.Eval(En.Told(52n), Gr.U(1n+p), ws, bs), told.same(1n+p, two, b, vs, bs, ws, cs, 52n, h, {==}, placed.after(1n+p, two, b, vs, bs, ws, cs, h))), Unit{}), s)

def values.after(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +us: En.Vs(), +ds: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +e: Nat, +le: Gc.Le(e, 24n), +h: Ended(l, two, b, vs, bs, ws, cs), +ru: Le.Room(us), +hd: {Mm.Buffers.at(ds, 0) == Mm.Buffers.at(bs, 0) : Maybe<&2, Mm.Buffer>}, +he: Tw.Is(ws, G.Ent(), Gr.U(e)), +r: Lv.Ran(Pe.Behind(), Gr.U(l), us, ds, ws, cs), s: Tw.Stays(Tw.Top(), Gr.U(l), us, ds), p: En.Placed(l, two, b, ws)) ->
    Tw.Stays(Tw.Top(), Gr.U(l), ws, cs):
  match p:
    case (+hb, (+hr, _)):
      +i1 = Pe.same.to(ds, bs, cs, Gr.U(Nat.add(En.At(l, two), 54n)), Pe.buf.read(ds, bs, 0, Gr.U(Nat.add(En.At(l, two), 54n)), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 0), Mm.Buffers.at(bs, 0), hd)),
        stays(l, two, b, vs, bs, ws, cs, Nat.add(En.At(l, two), 54n), h, Pf.out.machine(two, En.At(l, two), 54n, {==}), Li.le([En.At(l, two), Sl.Slice.links(two)], [], Li.E.a{Li.E.v{0n}, Li.E.k{54n}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, Unit{}, {==})))
      +i2 = Pe.same.to(ds, bs, cs, Gr.U(Nat.add(En.At(l, two), Nat.add(Sl.Slice.links(two), En.Last(e)))), Pe.buf.read(ds, bs, 0, Gr.U(Nat.add(En.At(l, two), Nat.add(Sl.Slice.links(two), En.Last(e)))), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 0), Mm.Buffers.at(bs, 0), hd)),
        stays(l, two, b, vs, bs, ws, cs, Nat.add(En.At(l, two), Nat.add(Sl.Slice.links(two), En.Last(e))), h, Pf.out.own(two, En.At(l, two), En.Last(e)), Li.le([En.At(l, two), Sl.Slice.links(two), e], [Li.Two{Li.E.v{2n}, Li.E.k{24n}}, Li.Two{Li.E.v{2n}, Li.E.k{24n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{63n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{2n}, Li.E.k{0n}}}}}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, (le, (le, Unit{})), {==})))
      Tw.back(Gr.U(l), ws, cs, Pe.topped.move(Gr.U(l), ws, ds, cs, Lv.after(Pe.Behind(), Lv.Fact.buf{1, Mm.Buffers.at(ds, 1)}, Gr.U(l), us, ds, ws, cs, {==}, r, {==}), En.first.same(l, two, ws, ds, cs, hb, i1), En.phase.same(l, two, e, ws, ds, cs, hb, hr, he, i2),
        Tw.facts(Gr.U(l), ws, ds, ws, ds, Pe.room(Pe.Behind(), Gr.U(l), us, ds, ws, cs, ru, r), Lv.after(Pe.Behind(), Lv.Fact.code{Tw.Top(), Gr.U(l), ds}, Gr.U(l), us, ds, ws, cs, {==}, r, s))))

def top.of(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +e: Nat, +le: Gc.Le(e, 24n), +h: Ended(l, two, b, vs, bs, ws, cs), +he: Tw.Is(ws, G.Ent(), Gr.U(e)), +rm: Le.Room(vs), a: En.Settled(Gr.U(l), vs, bs), p: Pe.Parts(Gr.U(l), vs, bs, ws, cs)) -> Tw.Stays(Tw.Top(), Gr.U(l), ws, cs):
  match p:
    case (+us, (+ds, (+r1, +r2))):
      +r0 = Tw.room(vs, G.Goes(), 0, rm)
      values.after(l, two, b, vs, bs, us, ds, ws, cs, e, le, h, Pe.room(Pe.Late(), Gr.U(l), En.Bare(vs), bs, us, ds, r0, r1), Lv.after(Pe.Late(), Lv.Fact.buf{0, Mm.Buffers.at(bs, 0)}, Gr.U(l), En.Bare(vs), bs, us, ds, {==}, r1, {==}), he, r2,
        En.late.after(Gr.U(l), En.Bare(vs), bs, us, ds, r0, r1, En.settled.bare(Gr.U(l), vs, bs, a)), placed.after(l, two, b, vs, bs, ws, cs, h))

def var.after(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +i: U32, +x: U32, h: Ended(l, two, b, vs, bs, ws, cs), +w: {Lv.Leaves(Pe.End(), Lv.Fact.exp{G.V(i), Gr.U(l), bs, Some{x}}) == True{} : Bool}, v: Tw.Is(vs, i, x)) -> Tw.Is(ws, i, x):
  match h:
    case (_, (_, (_, (_, +r)))):
      Lv.after(Pe.End(), Lv.Fact.exp{G.V(i), Gr.U(l), bs, Some{x}}, Gr.U(l), vs, bs, ws, cs, w, r, v)

def top.after(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +e: Nat, +le: Gc.Le(e, 24n), +h: Ended(l, two, b, vs, bs, ws, cs), +he: Tw.Is(vs, G.Ent(), Gr.U(e)), a: En.Settled(Gr.U(l), vs, bs)) -> Tw.Stays(Tw.Top(), Gr.U(l), ws, cs):
  match h:
    case (+rm, (+z, (+p, (+f, +r)))):
      top.of(l, two, b, vs, bs, ws, cs, e, le, (rm, (z, (p, (f, r)))), var.after(l, two, b, vs, bs, ws, cs, G.Ent(), Gr.U(e), (rm, (z, (p, (f, r)))), {==}, he), rm, a, Pe.parts(Gr.U(l), vs, bs, ws, cs, r))

def phase.stays(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +e: Nat, +le: Gc.Le(e, 24n), +h: Ended(l, two, b, vs, bs, ws, cs), +rw: Le.Room(ws), +he: Tw.Is(ws, G.Ent(), Gr.U(e)), +a: Tw.Is(vs, G.Again(), 0), +s: Tw.Stays(G.Group.slice(L.Phase.code()), Gr.U(l), vs, bs), q: En.Placed(l, two, b, ws), p: Pe.Parts(Gr.U(l), vs, bs, ws, cs)) ->
    Tw.Stays(G.Group.slice(L.Phase.code()), Gr.U(l), ws, cs):
  match q p:
    case Tuple{+hb, Tuple{+hr, _}} Tuple{+us, Tuple{+ds, Tuple{+r1, +r2}}}:
      +o = En.late.none(Gr.U(l), En.Bare(vs), bs, us, ds, Lv.eval.to(G.V(G.Again()), G.Goes(), 0, Gr.U(l), vs, bs, 0, {==}, a), r1)
      +g = En.phase.same(l, two, e, ws, bs, cs, hb, hr, he, stays(l, two, b, vs, bs, ws, cs, Nat.add(En.At(l, two), Nat.add(Sl.Slice.links(two), En.Last(e))), h, Pf.out.own(two, En.At(l, two), En.Last(e)), Li.le([En.At(l, two), Sl.Slice.links(two), En.Last(e)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{128n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, (En.last.low(e, le), Unit{}), {==})))
      Pf.row(G.Group.slice(L.Phase.code()), Gr.U(l), ws, bs, cs, rw, {==}, (Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => En.Mixed(Lv.Eval(Tw.Last.ask(), Gr.U(l), ws, bs), m), Lv.Eval(Tw.Phase(), Gr.U(l), ws, cs), Lv.Eval(Tw.Phase(), Gr.U(l), ws, bs), g), Unit{}),
        Lv.after(Pe.Behind(), Lv.Fact.code{G.Group.slice(L.Phase.code()), Gr.U(l), bs}, Gr.U(l), us, ds, ws, cs, {==}, r2, (%Lv.end.vs(En.Bare(vs), bs, us, ds, o) : Tw.Stays(G.Group.slice(L.Phase.code()), Gr.U(l), _, bs); Lv.run.with(G.Group.slice(L.Phase.code()), G.Goes(), 0, {==})(Gr.U(l))(vs)(bs)(vs)(bs)(s))))

def machine.same(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +j: Nat, +h: Ended(l, two, b, vs, bs, ws, cs), +lt: Gc.Le(1n+j, 64n), p: En.Placed(l, two, b, ws)) ->
    {Lv.Eval(Sh.Exp.at{0, Ma.Add(G.V(G.Base()), G.K(Gr.U(j)))}, Gr.U(l), ws, cs) == Lv.Eval(Sh.Exp.at{0, Ma.Add(G.V(G.Base()), G.K(Gr.U(j)))}, Gr.U(l), ws, bs) : Maybe<&2, U32>}:
  match p:
    case (+hb, _):
      Pf.read.at(Ma.Add(G.V(G.Base()), G.K(Gr.U(j))), 0, Gr.U(l), ws, bs, cs, Gr.U(Nat.add(En.At(l, two), j)), Pf.machine.at(Gr.U(l), En.At(l, two), j, ws, cs, hb), Pf.machine.at(Gr.U(l), En.At(l, two), j, ws, bs, hb),
        stays(l, two, b, vs, bs, ws, cs, Nat.add(En.At(l, two), j), h, Pf.out.machine(two, En.At(l, two), j, lt), Li.le([En.At(l, two), Sl.Slice.links(two), j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{64n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{1n}}, Li.E.v{0n}}, (lt, Unit{}), {==})))

def status.same(+l: Nat, +two: Nat, +b: Nat, +vs: En.Vs(), +bs: Mm.Buffers, +ws: En.Vs(), +cs: Mm.Buffers, +h: Ended(l, two, b, vs, bs, ws, cs), +r: Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs)) -> {Lv.Eval(En.Status(), Gr.U(l), ws, cs) == Lv.Eval(En.Status(), Gr.U(l), vs, bs) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lv.Eval(En.Status(), Gr.U(l), ws, cs), Lv.Eval(En.Status(), Gr.U(l), ws, bs), Lv.Eval(En.Status(), Gr.U(l), vs, bs),
    machine.same(l, two, b, vs, bs, ws, cs, 0n, h, {==}, placed.after(l, two, b, vs, bs, ws, cs, h)),
    Lv.after(Pe.End(), Lv.Fact.exp{En.Status(), Gr.U(l), bs, Lv.Eval(En.Status(), Gr.U(l), vs, bs)}, Gr.U(l), vs, bs, ws, cs, {==}, r, {==}))
