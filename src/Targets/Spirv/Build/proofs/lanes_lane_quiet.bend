# After a jump to a function that is known, when nothing more has to be done
# ==========================================================================
#
# LEMMA quiet: from Called of ./lanes_lane_call.bend, when the first lane is not to stop the others and no lane is to offer its calls, the pass ends, and the lane works on, or it has no turns left and is done.
# LEMMA turn: a jump of any kind that ends in Called is a step of the lane (L.Goes), from the three laws of ./lanes_lane_call.bend for what may come after it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Ls
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/pass_far.bend as Pf
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_bridge.bend as Br
import ./lanes_lane.bend as L
import ./lanes_lane_proof.bend as Lp
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_ends.bend as En

def Vs() -> Data:
  List<&2, U32>

# The rest of the pass
# --------------------

# a question about the variables that is answered with no
def Asked(+e: Sh.Exp) -> Sh.Code:
  Ma.Let(G.T(), Tw.X(e), Ma.End())

def ask.is(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32, +rm: Le.Room(vs), +v: {Lv.Eval(Tw.X(e), n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> {L.Ask(e, n, Me.St{vs, bs}) == x : U32}:
  +r : Lv.Ran(Asked(e), n, vs, bs, Me.With(U32, vs, G.T(), 0, x), bs) = Lv.bind(U32, Me.St, Lv.Eval(Tw.X(e), n, vs, bs), y => Lv.Run(Ma.End(), n, Me.With(U32, vs, G.T(), 0, y), bs), x, Some{Me.St{Me.With(U32, vs, G.T(), 0, x), bs}}, v, {==})
  %Equal.sym(Maybe<&2, Me.St>, Lv.Run(Asked(e), n, vs, bs), Some{Me.St{Me.With(U32, vs, G.T(), 0, x), bs}}, r) : {L.Asked(_) == x : U32}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, G.T(), 0, x), G.T(), 0), Some{x}, Tw.there(vs, G.T(), x, rm, {==})) : {Maybe.default(&2, U32, _, 0) == x : U32}
  {==}

# as the code asks it
def Answer(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +q: Bool) -> Data:
  Hp.Ex(U32, x => Gc.And({Lv.Eval(Tw.X(e), n, vs, bs) == Some{x} : Maybe<&2, U32>}, {U32.is_ne(x, 0) == q : Bool}))

def answer.of(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +q: Bool, +rm: Le.Room(vs), h: {L.Is(e, n, Me.St{vs, bs}) == q : Bool}, v: Lv.Value(Lv.Eval(Tw.X(e), n, vs, bs))) -> Answer(e, n, vs, bs, q):
  match v:
    case (+x, +w):
      (x, (w, (%ask.is(e, n, vs, bs, x, rm, w) : {U32.is_ne(_, 0) == q : Bool}; h)))

def answer(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +q: Bool, +rm: Le.Room(vs), +hv: Lv.Value(Me.At(U32, vs, G.Vars(), 0)), +w: {Lv.Total(Tw.X(e), G.Vars()) == True{} : Bool}, h: {L.Is(e, n, Me.St{vs, bs}) == q : Bool}) -> Answer(e, n, vs, bs, q):
  answer.of(e, n, vs, bs, q, rm, h, Lv.value(Tw.X(e), G.Vars(), n, vs, bs, rm, hv, w))

def Halt() -> Sh.Code:
  G.Group.slice(G.Halt(G.V(G.KF())))

def Show() -> Sh.Code:
  G.Group.slice(Sh.Code.if{G.Bare(), G.Pieces.want(G.V(G.KF())), Sh.Code.if{G.Roomy(), G.Seq(G.Each(~(i => G.Record(i)), G.Entries(), 0), G.Seq(G.Show(), Ma.Let(G.Ripe(), G.V(G.Ent()), G.Tops()))), G.Short(), Ma.End()}, Ma.End()})

def More() -> Sh.Code:
  Sh.Code.if{Tw.X(G.Due()), Halt(), G.When(Tw.X(G.Soon()), Show()), Ma.End()}

def due.is() -> {G.Group.slice(Lc.Due.code()) == G.When(G.V(G.Goes()), More()) : Sh.Code}:
  {==}

# nothing comes
def more.none(+n: U32, +vs: Vs(), +bs: Mm.Buffers, a: Answer(G.Due(), n, vs, bs, False{}), b: Answer(G.Soon(), n, vs, bs, False{})) -> Tw.Stays(More(), n, vs, bs):
  match a b:
    case Tuple{+x, Tuple{+v, +q}} Tuple{+y, Tuple{+w, +o}}:
      Lv.bind(U32, Me.St, Lv.Eval(Tw.X(G.Due()), n, vs, bs), y => Me.St.then(Lv.Arm(U32.is_ne(y, 0), Halt(), G.When(Tw.X(G.Soon()), Show()), n, vs, bs), us => ds => Some{Me.St{us, ds}}), x, Some{Me.St{vs, bs}}, v,
        (%Equal.sym(Bool, U32.is_ne(x, 0), False{}, q) : {Me.St.then(Lv.Arm(_, Halt(), G.When(Tw.X(G.Soon()), Show()), n, vs, bs), us => ds => Some{Me.St{us, ds}}) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>};
          Lv.then(Lv.Run(G.When(Tw.X(G.Soon()), Show()), n, vs, bs), us => ds => Some{Me.St{us, ds}}, vs, bs, Some{Me.St{vs, bs}}, Tw.when.no(Tw.X(G.Soon()), Show(), n, vs, bs, y, w, o), {==})))

def due.arm(q: Bool, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +g: U32, +v: Tw.Is(vs, G.Goes(), g), +e: {U32.is_ne(g, 0) == q : Bool}, h: Tw.Stays(More(), n, vs, bs)) -> Tw.Stays(G.When(G.V(G.Goes()), More()), n, vs, bs):
  match q:
    case True{}:
      Tw.when.yes(G.V(G.Goes()), More(), n, vs, bs, vs, bs, g, v, e, h)
    case False{}:
      Tw.when.no(G.V(G.Goes()), More(), n, vs, bs, g, v, e)

def due.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, g: Lv.Value(Me.At(U32, vs, G.Goes(), 0)), h: Tw.Stays(More(), n, vs, bs)) -> Tw.Stays(G.When(G.V(G.Goes()), More()), n, vs, bs):
  match g:
    case (+g, +v):
      due.arm(U32.is_ne(g, 0), n, vs, bs, g, v, {==}, h)

def due.none(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +rm: Le.Room(vs), +hv: Lv.Value(Me.At(U32, vs, G.Vars(), 0)), +a: {L.Is(G.Due(), n, Me.St{vs, bs}) == False{} : Bool}, +b: {L.Is(G.Soon(), n, Me.St{vs, bs}) == False{} : Bool}) -> Tw.Stays(G.When(G.V(G.Goes()), More()), n, vs, bs):
  due.of(n, vs, bs, Lv.value.of(Me.At(U32, vs, G.Goes(), 0), Le.there(vs, G.Goes(), rm, {==})), more.none(n, vs, bs, answer(G.Due(), n, vs, bs, False{}, rm, hv, {==}, a), answer(G.Soon(), n, vs, bs, False{}, rm, hv, {==}, b)))

# What the lane knows at first
# ----------------------------

def enough(d: M.Disp, +vs: Vs(), h: {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(d)) : Nat}) -> Ls.Enough(vs):
  match d:
    case M.Disp{+n, +size, _}:
      %Equal.sym(Nat, List.length(&2, U32, vs), List.length(&2, U32, M.Vars(M.Disp{n, size, 0n})), h) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}
      {==}

# the bank that the lane reads is 0 or 1
def Bank(+r: U32) -> Data:
  Hp.Ex(Nat, b => Gc.And({N.Other(r) == Gr.U(b) : U32}, Gc.Le(b, 1n)))

def bank.bit(q: Bool) -> Bank(Me.Bit(q)):
  match q:
    case True{}:
      (0n, ({==}, {==}))
    case False{}:
      (1n, ({==}, {==}))

def bank(+r: U32, h: {U32.is_lt(r, 2) == True{} : Bool}) -> Bank(r):
  %Br.bit.of(r, h) : Bank(_)
  bank.bit(U32.is_eq(r, 1))

# 64 slices fit in the buffer
def many.fits(+two: Nat, +size: Nat, +fs: {Nu.fits(Nm.n30(), size) == True{} : Bool}, +le: Gc.Le(Nat.mul(64n, Sl.Slice.size(two)), size)) -> Gc.And(Pc.Fits(Nat.mul(64n, Sl.Slice.size(two))), Sw.Small(two)):
  +g = Nu.fits.le(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two)), size, le, fs)
  +one = Nu.fits.le(Nm.n30(), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), En.one.many(two), g)
  (Nu.fits.more(Nm.n30(), 2n, Nat.mul(64n, Sl.Slice.size(two)), g), (Nu.fits.more(Nm.n30(), 2n, Sl.Slice.size(two), one), one))

# the numbers of the lane, from the buffers when it has saved its words
def sized(+l: Nat, +two: Nat, +w: Nat, d: M.Disp, +bs: Mm.Buffers, +us: Mm.Buffers, +hl: Gc.Le(1n+l, w), +hw: Gc.Le(w, 64n), +e: {Mm.Buffers.at(us, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, f: M.Fits(d, two, w, us)) -> En.Sized(l, two, bs):
  match d f:
    case M.Disp{+n, +size, +k} Tuple{_, Tuple{_, Tuple{Tuple{_, +fs}, Tuple{+le, Tuple{+h3, _}}}}}:
      (K.le.trans(1n+l, w, 64n, hl, hw), (Equal.trans(Maybe<&2, U32>, Me.Read(bs, 3, 4), Me.Read(us, 3, 4), Some{Gr.U(two)}, Pe.buf.read(us, bs, 3, 4, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(us, 3), Mm.Buffers.at(bs, 3), e)), h3),
        many.fits(two, U32.to_nat(size), fs, K.le.trans(Nat.mul(64n, Sl.Slice.size(two)), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(size), Li.le([Nat.mul(64n, Sl.Slice.size(two))], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{64n}}, Unit{}, {==}), le))))

def frame.many(+n: U32, +two: Nat, +s: Nat, +vs: Vs(), +bs: Mm.Buffers, +i: Nat, +hb: Tw.Is(vs, G.Base(), Gr.U(s)), +v: {Lv.Eval(Pe.At(), n, vs, bs) == Some{Gr.U(i)} : Maybe<&2, U32>}, k: Gc.Alt(Gc.And(Tw.Is(vs, Ma.Many.var(), 1), Gc.Le(2n+i, Sl.Slice.links(two))), Gc.And(Tw.Is(vs, Ma.Many.var(), 2), Gc.Le(4n+i, Sl.Slice.links(two))))) ->
    Gc.Alt(Gc.And(Pe.Aims(n, vs, bs, Gr.U(s), Gr.U(i), 1), Gc.Le(2n+i, Sl.Slice.links(two))), Gc.And(Pe.Aims(n, vs, bs, Gr.U(s), Gr.U(i), 2), Gc.Le(4n+i, Sl.Slice.links(two)))):
  match k:
    case Inl{(m, h)}:
      Inl{((hb, (v, m)), h)}
    case Inr{(m, h)}:
      Inr{((hb, (v, m)), h)}

def frame.of(+n: U32, +two: Nat, +s: Nat, +vs: Vs(), +bs: Mm.Buffers, +hb: Tw.Is(vs, G.Base(), Gr.U(s)), h: Lc.Slot(two, Me.St{vs, bs})) -> Pf.Frame(n, two, s, vs, bs):
  match h:
    case (_, (+a, (+b, (+i, ((+ha, +hb2), (+e, (+lo, (+k, _)))))))):
      +v : {Lv.Eval(Pe.At(), n, vs, bs) == Some{Gr.U(i)} : Maybe<&2, U32>} = Lv.bind(U32, U32, Lv.Eval(Ma.Add(G.V(Ma.To()), G.V(Ma.PD())), n, vs, bs), +x => Me.Bin.eval(Sh.Bin.shl{}, x, 1), U32.add(a, b), Some{Gr.U(i)},
        Lv.bind(U32, U32, Me.At(U32, vs, Ma.To(), 0), +x => Maybe.bind(&2, U32, U32, Me.At(U32, vs, Ma.PD(), 0), y => Some{U32.add(x, y)}), a, Some{U32.add(a, b)}, ha, Lv.bind(U32, U32, Me.At(U32, vs, Ma.PD(), 0), y => Some{U32.add(a, y)}, b, Some{U32.add(a, b)}, hb2, {==})), e)
      (i, (lo, frame.many(n, two, s, vs, bs, i, hb, v, k)))

# What the lane knows after the pass
# ----------------------------------

def known.after(+h: L.Here, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs), +r: Lv.Ran(Pe.End(), L.Here.n(h), vs, bs, ws, cs), k: L.Known(h, Me.St{vs, bs})) -> L.Known(h, Me.St{ws, cs}):
  match k:
    case (f, (w, (hb, (hv, +hn)))):
      (En.fixed.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, f), (En.words.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, w), (En.var.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, G.Bank(), N.Other(L.Turn.r(L.Here.t(h))), e, {==}, hb),
        (En.var.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, G.Vars(), Gr.U(M.Turn.w(L.Here.t(h))), e, {==}, hv), Lv.after(Pe.End(), Lv.Fact.long{List.length(&2, U32, M.Vars(L.Here.d(h)))}, L.Here.n(h), vs, bs, ws, cs, {==}, r, hn)))))

def wants.offers(+two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(0n, two, b, vs, bs, ws, cs), a: Gc.Alt(Tw.Is(vs, G.Allowed(), 0), Tw.Is(vs, G.Mode(), G.Mode.many()))) -> Gc.Alt(Tw.Is(ws, G.Allowed(), 0), Tw.Is(ws, G.Mode(), G.Mode.many())):
  match a:
    case Inl{v}:
      Inl{En.var.after(0n, two, b, vs, bs, ws, cs, G.Allowed(), 0, e, {==}, v)}
    case Inr{v}:
      Inr{En.var.after(0n, two, b, vs, bs, ws, cs, G.Mode(), G.Mode.many(), e, {==}, v)}

def link.after(+two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +j: Nat, +x: U32, +e: En.Ended(0n, two, b, vs, bs, ws, cs), +lt: Gc.Le(j, 128n), h: S.Link.is(bs, two, Gr.U(j), x)) -> S.Link.is(cs, two, Gr.U(j), x):
  Equal.trans(Maybe<&2, U32>, S.Link(cs, two, Gr.U(j)), S.Link(bs, two, Gr.U(j)), Some{x}, (%Gr.nat(Sl.Slice.links(two), j) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>};
    En.stays(0n, two, b, vs, bs, ws, cs, Nat.add(Sl.Slice.links(two), j), e, Pf.out.own(two, 0n, j), Li.le([Sl.Slice.links(two), j], [Li.Two{Li.E.v{1n}, Li.E.k{128n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Li.E.k{0n}}, (lt, Unit{}), {==}))), h)

def wants.stop(+two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(0n, two, b, vs, bs, ws, cs), a: Gc.Alt(Gc.And(Tw.Is(vs, G.Wish(), 0), Tw.Is(vs, G.Early.var(), 0)), Hp.Ex(U32, a => Gc.And(S.Link.is(bs, two, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool})))) ->
    Gc.Alt(Gc.And(Tw.Is(ws, G.Wish(), 0), Tw.Is(ws, G.Early.var(), 0)), Hp.Ex(U32, a => Gc.And(S.Link.is(cs, two, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool}))):
  match a:
    case Inl{(v, w)}:
      Inl{(En.var.after(0n, two, b, vs, bs, ws, cs, G.Wish(), 0, e, {==}, v), En.var.after(0n, two, b, vs, bs, ws, cs, G.Early.var(), 0, e, {==}, w))}
    case Inr{(+x, (h, ne))}:
      Inr{(x, (link.after(two, b, vs, bs, ws, cs, 124n, x, e, {==}, h), ne))}

def wants.flat(+two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(0n, two, b, vs, bs, ws, cs), a: Gc.Alt({Me.Read(bs, 2, 0) == Some{0} : Maybe<&2, U32>}, Hp.Ex(U32, f => Gc.And(Tw.Is(vs, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool})))) ->
    Gc.Alt({Me.Read(cs, 2, 0) == Some{0} : Maybe<&2, U32>}, Hp.Ex(U32, f => Gc.And(Tw.Is(ws, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool}))):
  match a:
    case Inl{h}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(cs, 2, 0), Me.Read(bs, 2, 0), Some{0}, En.buf.same(0n, two, b, vs, bs, ws, cs, 2, 0, e, {==}), h)}
    case Inr{(+f, (v, ne))}:
      Inr{(f, (En.var.after(0n, two, b, vs, bs, ws, cs, G.Flat(), f, e, {==}, v), ne))}

def wants.wishing(+two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(0n, two, b, vs, bs, ws, cs), a: L.Wishing(Me.St{vs, bs})) -> L.Wishing(Me.St{ws, cs}):
  match a:
    case Inl{h}:
      Inl{En.var.after(0n, two, b, vs, bs, ws, cs, G.Mode(), G.Mode.many(), e, {==}, h)}
    case Inr{Inl{h}}:
      Inr{Inl{En.var.after(0n, two, b, vs, bs, ws, cs, G.Wish(), 0, e, {==}, h)}}
    case Inr{Inr{Tuple{h, k}}}:
      Inr{Inr{(En.var.after(0n, two, b, vs, bs, ws, cs, G.Wish(), 2, e, {==}, h), En.var.after(0n, two, b, vs, bs, ws, cs, G.Mode(), G.Mode.none(), e, {==}, k))}}

def wants.after(l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(l, two, b, vs, bs, ws, cs), w: L.Wants(l, two, Me.St{vs, bs})) -> L.Wants(l, two, Me.St{ws, cs}):
  match l w:
    case 0n Tuple{a, Tuple{c, Tuple{d, w}}}:
      (wants.offers(two, b, vs, bs, ws, cs, e, a), (wants.stop(two, b, vs, bs, ws, cs, e, c), (wants.flat(two, b, vs, bs, ws, cs, e, d), wants.wishing(two, b, vs, bs, ws, cs, e, w))))
    case 1n+(+p) Tuple{a, c}:
      (En.var.after(1n+p, two, b, vs, bs, ws, cs, G.Wish(), 0, e, {==}, a), En.var.after(1n+p, two, b, vs, bs, ws, cs, G.Flat(), 0, e, {==}, c))

def learns.after(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(l, two, b, vs, bs, ws, cs), +rm: Le.Room(vs), ag: Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0)), +p: Pe.Parts(Gr.U(l), vs, bs, ws, cs), w: L.Learns(Me.St{vs, bs})) -> L.Learns(Me.St{ws, cs}):
  match w:
    case Inl{a}:
      Inl{En.var.after(l, two, b, vs, bs, ws, cs, G.Late.var(), 0, e, {==}, a)}
    case Inr{Inl{a}}:
      Inr{Inl{En.var.after(l, two, b, vs, bs, ws, cs, G.Late.var(), 1, e, {==}, a)}}
    case Inr{Inr{((u, +v), (a, (+c, d)))}}:
      Inr{Inr{((En.var.after(l, two, b, vs, bs, ws, cs, G.Late.var(), 2, e, {==}, u), En.aged.of(Gr.U(l), vs, bs, ws, cs, rm, c, v, ag, p)), (En.var.after(l, two, b, vs, bs, ws, cs, G.Mode(), G.Mode.new(), e, {==}, a), (En.var.after(l, two, b, vs, bs, ws, cs, G.Ent(), 0, e, {==}, c), En.var.after(l, two, b, vs, bs, ws, cs, G.Join(), 0, e, {==}, d))))}}

# the first lane has nothing left to say
def alone.after(l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(l, two, b, vs, bs, ws, cs), w: L.Alone(l, two, bs)) -> L.Alone(l, two, cs):
  match l w:
    case 0n a:
      link.after(two, b, vs, bs, ws, cs, 104n, 0, e, {==}, a)
    case 1n+_ _:
      Unit{}

def busy.at(l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(l, two, b, vs, bs, ws, cs), w: L.Either.lane(l, Gc.Alt(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, 17, 1)), N.Lane.link(bs, two, l, 17, 1))) ->
  L.Either.lane(l, Gc.Alt(S.Link.is(cs, two, G.At.park(), 0), S.Link.is(cs, two, 17, 1)), N.Lane.link(cs, two, l, 17, 1)):
  match l w:
    case 0n Inl{a}:
      Inl{link.after(two, b, vs, bs, ws, cs, 119n, 0, e, {==}, a)}
    case 0n Inr{a}:
      Inr{link.after(two, b, vs, bs, ws, cs, 17n, 1, e, {==}, a)}
    case 1n+(+k) a:
      En.lane.link(1n+k, two, b, vs, bs, ws, cs, 17n, 1, e, {==}, a)

# the word 0 of the machine stays
def ask.by(m: Maybe<&2, U32>, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +e: Sh.Exp, +rm: Le.Room(vs), +h: {Lv.Eval(Tw.X(e), n, vs, bs) == m : Maybe<&2, U32>}) -> {L.Ask(e, n, Me.St{vs, bs}) == Maybe.default(&2, U32, m, 0) : U32}:
  match m:
    case None{}:
      %Equal.sym(Maybe<&2, U32>, Lv.Eval(Tw.X(e), n, vs, bs), None{}, h) : {L.Asked(Maybe.bind(&2, U32, Me.St, _, y => Lv.Run(Ma.End(), n, Me.With(U32, vs, G.T(), 0, y), bs))) == 0 : U32}
      {==}
    case Some{+x}:
      ask.is(e, n, vs, bs, x, rm, h)

def sound.after(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(l, two, b, vs, bs, ws, cs), +r: Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs), +rm: Le.Room(vs), +rw: Le.Room(ws), h: L.Sound(Gr.U(l), Me.St{vs, bs})) -> L.Sound(Gr.U(l), Me.St{ws, cs}):
  +m = Lv.Eval(En.Status(), Gr.U(l), vs, bs)
  +q = {Sh.Exp.at{0, G.K(0)} : Sh.Exp}
  +a = ask.by(Lv.Eval(En.Status(), Gr.U(l), vs, bs), Gr.U(l), vs, bs, Sh.Exp.at{0, G.K(0)}, rm, {==})
  +c = ask.by(Lv.Eval(En.Status(), Gr.U(l), vs, bs), Gr.U(l), ws, cs, Sh.Exp.at{0, G.K(0)}, rw, En.status.same(l, two, b, vs, bs, ws, cs, e, r))
  (%Equal.trans(U32, L.Ask(q, Gr.U(l), Me.St{vs, bs}), Maybe.default(&2, U32, m, 0), L.Ask(q, Gr.U(l), Me.St{ws, cs}), a, Equal.sym(U32, L.Ask(q, Gr.U(l), Me.St{ws, cs}), Maybe.default(&2, U32, m, 0), c)) : {U32.is_ne(_, 0) == False{} : Bool}; h)

# The frame that it watches
# -------------------------

def same.self(+y: Me.St, +i: U32, h: Lv.Value(Me.At(U32, C.St.vs(y), i, 0))) -> L.Same.var(y, y, i):
  match h:
    case (+a, +v):
      (a, (v, v))

def same.eq(+y: Me.St, +z: Me.St, +w: Me.St, +i: U32, e: {Me.At(U32, C.St.vs(w), i, 0) == Me.At(U32, C.St.vs(z), i, 0) : Maybe<&2, U32>}, h: L.Same.var(y, z, i)) -> L.Same.var(y, w, i):
  match h:
    case (+a, (v, u)):
      (a, (v, Equal.trans(Maybe<&2, U32>, Me.At(U32, C.St.vs(w), i, 0), Me.At(U32, C.St.vs(z), i, 0), Some{a}, e, u)))

def pass.one(+n: U32, +x: Me.St, +y: Me.St, +t: Lc.Runs.test(n, x), +r: {L.Run(Pa.Pass(), n, x) == Some{y} : Maybe<&2, Me.St>}) -> L.Passes(1n, n, x, y):
  (y, ((t, r), {==}))

def watches.now(+n: U32, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(ws), t: L.Stays(G.Top(), n, Me.St{ws, cs})) -> L.Watches(n, Me.St{ws, cs}):
  (0n, (Me.St{ws, cs}, ({==}, (t, (same.self(Me.St{ws, cs}, G.Ent(), Lv.value.of(Me.At(U32, ws, G.Ent(), 0), Le.there(ws, G.Ent(), rm, {==}))), (same.self(Me.St{ws, cs}, G.Fc(), Lv.value.of(Me.At(U32, ws, G.Fc(), 0), Le.there(ws, G.Fc(), rm, {==}))),
    (same.self(Me.St{ws, cs}, G.Watch(), Lv.value.of(Me.At(U32, ws, G.Watch(), 0), Le.there(ws, G.Watch(), rm, {==}))), same.self(Me.St{ws, cs}, G.Phase(), Lv.value.of(Me.At(U32, ws, G.Phase(), 0), Le.there(ws, G.Phase(), rm, {==}))))))))))

# the jump changed no entry, so they are those of some passes ago
def watches.then(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +a: Tw.Is(vs, G.Again(), 0), +p: Pe.Parts(n, vs, bs, ws, cs), +ry: {L.Does(c, n, Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, s: Lc.Since.then(c, n, Me.St{vs, bs})) -> L.Watches(n, Me.St{ws, cs}):
  match s:
    case (+j, (+y, (+x, (+ps, (+t, (e, (st, (f1, (f2, (f3, f4)))))))))):
      (Nat.add(j, 1n), (y, (Lp.append(j, 1n, n, y, x, Me.St{ws, cs}, ps, pass.one(n, x, Me.St{ws, cs}, t, Equal.trans(Maybe<&2, Me.St>, L.Run(Pa.Pass(), n, x), L.Does(c, n, Me.St{vs, bs}), Some{Me.St{ws, cs}}, e, ry))), (st,
        (same.eq(y, Me.St{vs, bs}, Me.St{ws, cs}, G.Ent(), En.same.of(n, vs, bs, ws, cs, G.Ent(), a, {==}, {==}, p), f1), (same.eq(y, Me.St{vs, bs}, Me.St{ws, cs}, G.Fc(), En.same.of(n, vs, bs, ws, cs, G.Fc(), a, {==}, {==}, p), f2),
          (same.eq(y, Me.St{vs, bs}, Me.St{ws, cs}, G.Watch(), En.same.of(n, vs, bs, ws, cs, G.Watch(), a, {==}, {==}, p), f3), same.eq(y, Me.St{vs, bs}, Me.St{ws, cs}, G.Phase(), En.same.of(n, vs, bs, ws, cs, G.Phase(), a, {==}, {==}, p), f4))))))))

def watches.after(+c: Sh.Code, +l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(l, two, b, vs, bs, ws, cs), +r: Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs), +rw: Le.Room(ws), +ry: {L.Does(c, Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, f: Lc.Few(Me.St{vs, bs}), k: Lc.Looks.by(c, Gr.U(l), Me.St{vs, bs})) -> L.Watches(Gr.U(l), Me.St{ws, cs}):
  match f k:
    case Tuple{+k0, Tuple{+he, +le}} Inl{a}:
      watches.now(Gr.U(l), ws, cs, rw, En.top.after(l, two, b, vs, bs, ws, cs, k0, le, e, he, Inl{a}))
    case Tuple{+k0, Tuple{+he, +le}} Inr{Tuple{+a, Inl{t}}}:
      watches.now(Gr.U(l), ws, cs, rw, En.top.after(l, two, b, vs, bs, ws, cs, k0, le, e, he, Inr{(a, t)}))
    case _ Inr{Tuple{+a, Inr{Tuple{s, _}}}}:
      watches.then(c, Gr.U(l), vs, bs, ws, cs, a, Pe.parts(Gr.U(l), vs, bs, ws, cs, r), ry, s)

def phase.now(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(l, two, b, vs, bs, ws, cs), +rw: Le.Room(ws), +ep: U32, +sm: Sw.Small(two), +ek: N.Lane.link(cs, two, l, G.At.epoch(), ep), +k0: Nat, +he: Tw.Is(vs, G.Ent(), Gr.U(k0)), +le: Gc.Le(k0, 24n), a: En.Settled(Gr.U(l), vs, bs)) -> L.Stays(L.Phase.code(), Gr.U(l), Me.St{ws, cs}):
  En.phase.now(Gr.U(l), ws, cs, rw, En.top.after(l, two, b, vs, bs, ws, cs, k0, le, e, he, a), En.phase.there(l, two, b, k0, ws, cs, G.At.epoch(), ep, sm, le, En.var.after(l, two, b, vs, bs, ws, cs, G.Ent(), Gr.U(k0), e, {==}, he), En.placed.after(l, two, b, vs, bs, ws, cs, e), ek))

# the phase is the word of the last entry
def phase.after(+c: Sh.Code, +l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +e: En.Ended(l, two, b, vs, bs, ws, cs), +r: Lv.Ran(Pe.End(), Gr.U(l), vs, bs, ws, cs), +rw: Le.Room(ws), +ep: U32, +sm: Sw.Small(two), +ek: N.Lane.link(cs, two, l, G.At.epoch(), ep), f: Lc.Few(Me.St{vs, bs}), k: Lc.Looks.by(c, Gr.U(l), Me.St{vs, bs})) -> L.Stays(L.Phase.code(), Gr.U(l), Me.St{ws, cs}):
  match f k:
    case Tuple{+k0, Tuple{+he, +le}} Inl{+a}:
      phase.now(l, two, b, vs, bs, ws, cs, e, rw, ep, sm, ek, k0, he, le, Inl{a})
    case Tuple{+k0, Tuple{+he, +le}} Inr{Tuple{+a, Inl{+t}}}:
      phase.now(l, two, b, vs, bs, ws, cs, e, rw, ep, sm, ek, k0, he, le, Inr{(a, t)})
    case Tuple{+k0, Tuple{+he, +le}} Inr{Tuple{+a, Inr{Tuple{_, Tuple{+p, _}}}}}:
      En.phase.stays(l, two, b, vs, bs, ws, cs, k0, le, e, rw, En.var.after(l, two, b, vs, bs, ws, cs, G.Ent(), Gr.U(k0), e, {==}, he), a, p, En.placed.after(l, two, b, vs, bs, ws, cs, e), Pe.parts(Gr.U(l), vs, bs, ws, cs, r))

def looks.again(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, k: Lc.Looks.by(c, n, Me.St{vs, bs})) -> Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0)):
  match k:
    case Inl{a}:
      Inl{a}
    case Inr{(a, _)}:
      Inr{a}

def frame.base(+n: U32, +l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, p: En.Placed(l, two, b, vs), sl: Lc.Slot(two, Me.St{vs, bs})) -> Pf.Frame(n, two, En.At(l, two), vs, bs):
  match p:
    case (+hb, _):
      frame.of(n, two, En.At(l, two), vs, bs, hb, sl)

# From the state when the lane has saved its words
# ------------------------------------------------

def banks.low(+bs: Mm.Buffers, +two: Nat, +r: U32, +o: Nat, +w: Nat, h: N.Banks.now(bs, two, r, o, w)) -> {U32.is_lt(r, 2) == True{} : Bool}:
  match h:
    case (a, _):
      a

def open.low(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: Gc.Alt(L.Open.on.far(i, t, l, w0, a, bs), Gc.Alt(L.Open.off.far(i, t, l, w0, a, bs), L.Open.stop.far(i, t, l, w0, a, bs)))) -> {U32.is_lt(L.Turn.r(t), 2) == True{} : Bool}:
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, k}}}}}}}}}:
      banks.low(bs, N.Prog.two(g), r, l, w, k)
    case N.Turn{+g, +q, +s, +r, +e, +w} Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{k, _}}}}}}}}}}}:
      banks.low(bs, N.Prog.two(g), r, l, w, k)
    case N.Turn{+g, +q, +s, +r, +e, +w} Inr{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, k}}}}}}}}}:
      banks.low(bs, N.Prog.two(g), r, l, w, k)

def loaded.wide(t: N.Turn, +bs: Mm.Buffers, h: N.Loaded(t, bs)) -> Gc.Le(M.Turn.w(t), 64n):
  match t h:
    case N.Turn{N.Prog{_, _, _, _, _, _}, _, _, _, _, _} Tuple{a, _}:
      a

def open.facts(+i: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, h: L.Open.far(i, t, l, w0, a, bs)) -> Gc.And({U32.is_lt(L.Turn.r(t), 2) == True{} : Bool}, Gc.Le(M.Turn.w(t), 64n)):
  match h:
    case ((a1, _), (_, (_, d))):
      (open.low(i, t, l, w0, a, bs, a1), loaded.wide(t, bs, d))

# the numbers of the lane, and that the pass ends. us: the buffers when it has saved its words
def ended.of(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +us: Mm.Buffers, +xs: Vs(), +bd: Lc.Bound(h), k: L.Known(h, Me.St{vs, bs}), sl: Lc.Slot(L.Here.two(h), Me.St{vs, bs}), +r: Lv.Ran(Pe.End(), L.Here.n(h), vs, bs, ws, cs), +rw: Lv.Ran(G.Group.slice(L.Save.code()), L.Here.n(h), ws, cs, xs, us),
    o: Gc.And({U32.is_lt(L.Turn.r(L.Here.t(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(L.Here.t(h)), 64n)), f: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), us), +bk: Bank(L.Turn.r(L.Here.t(h)))) -> Hp.Ex(Nat, b => En.Ended(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs)):
  match k o bk:
    case Tuple{+fx, Tuple{_, Tuple{+hb, Tuple{_, ln}}}} Tuple{_, +hw} Tuple{+b, Tuple{+eb, +lb}}:
      +rm = Ls.room(vs, enough(L.Here.d(h), vs, ln))
      +hb1 : Tw.Is(vs, G.Bank(), Gr.U(b)) = (%eb : Tw.Is(vs, G.Bank(), _); hb)
      +e3 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(us, 3), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), Lv.after(G.Group.slice(L.Save.code()), Lv.Fact.buf{3, Mm.Buffers.at(cs, 3)}, L.Here.n(h), ws, cs, xs, us, {==}, rw, {==}), Lv.after(Pe.End(), Lv.Fact.buf{3, Mm.Buffers.at(bs, 3)}, L.Here.n(h), vs, bs, ws, cs, {==}, r, {==}))
      +sz = sized(L.Here.l(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.d(h), bs, us, bd, hw, e3, f)
      +pl = En.placed(L.Here.l(h), L.Here.two(h), b, vs, bs, rm, hb1, lb, fx, sz)
      (b, (rm, (sz, (pl, (frame.base(L.Here.n(h), L.Here.l(h), L.Here.two(h), b, vs, bs, pl, sl), r)))))

# The lane works on
# -----------------

def Ready(+h: L.Here, +y: Me.St) -> Data:
  Gc.And(L.Var(y, G.Stage(), 0), Gc.And(L.Knows(h, y), Gc.And(Gc.And(L.Watches(L.Here.n(h), y), L.Busy(h, y)), En.Turns(C.St.vs(y)))))

def sized.small(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, e: En.Ended(l, two, b, vs, bs, ws, cs)) -> Sw.Small(two):
  match e:
    case (_, ((_, (_, (_, +g))), _)):
      g

def ready.of(+c: Sh.Code, +h: L.Here, +b: Nat, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), +r: Lv.Ran(Pe.End(), L.Here.n(h), vs, bs, ws, cs), +e: En.Ended(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs), v: Gc.And(Lc.Lane.vars(h, Me.St{vs, bs}), L.Busy(h, Me.St{vs, bs})), +k: Lc.Looks.by(c, L.Here.n(h), Me.St{vs, bs}), +f: Lc.Few(Me.St{vs, bs}),
    +ry: {L.Does(c, L.Here.n(h), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Ready(h, Me.St{ws, cs}):
  match v:
    case (((kn, lo), (wa, (st, (ru, (fa, (_, (le, (+ek, (sp, (so, al)))))))))), bu):
      +p = Pe.parts(L.Here.n(h), vs, bs, ws, cs, r)
      +rw = Pe.room(Pe.End(), L.Here.n(h), vs, bs, ws, cs, rm, r)
      +ey = En.lane.link(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, 47n, L.Turn.e(L.Here.t(h)), e, {==}, ek)
      (En.var.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, G.Stage(), 0, e, {==}, st), ((known.after(h, b, vs, bs, ws, cs, e, r, kn), (En.lo.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, lo), (wants.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, wa),
        (En.var.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, G.Fail(), 0, e, {==}, fa), (En.goes.of(L.Here.n(h), vs, bs, ws, cs, rm, p), (En.again.of(L.Here.n(h), vs, bs, ws, cs, rm, looks.again(c, L.Here.n(h), vs, bs, k), p), (learns.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, rm, looks.again(c, L.Here.n(h), vs, bs, k), p, le), (ey, (phase.after(c, L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, r, rw, L.Turn.e(L.Here.t(h)), sized.small(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e), ey, f, k), (sp, (sound.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, r, rm, rw, so), alone.after(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, al)))))))))))),
          ((watches.after(c, L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, r, Pe.room(Pe.End(), L.Here.n(h), vs, bs, ws, cs, rm, r), ry, f, k), busy.at(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs, e, bu)), En.run.of(L.Here.n(h), vs, bs, ws, cs, rm, ru, p))))

# what the lane saves here
def Saves(+h: L.Here, +y: Me.St) -> Type:
  Sigma<&2, &1, Me.St, w => {L.Does(L.Save.code(), L.Here.n(h), y) == Some{w} : Maybe<&2, Me.St>} & L.After.open(True{}, h, C.St.bs(w))>

def works.saved(+h: L.Here, +y: Me.St, +k: Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)), s: Saves(h, y)) -> L.Saved(False{}, h, y):
  match s:
    case (+w, (+e, (+b, (+i, (m, (o, (f, (z, ((c, _), g))))))))):
      (k, (w, (e, (b, (i, (m, (o, (f, (z, ((c, Unit{}), Inl{g}))))))))))

def goal(+h: L.Here, +y: Me.St, r: Ready(h, y), s: Saves(h, y)) -> L.Goal(h, y):
  match r:
    case (st, ((+k, (+lo, more)), (w, Inl{run}))):
      Inl{((st, (run, ((k, (lo, more)), w))), works.saved(h, y, (k, lo), s))}
    case (_, ((+k, (+lo, _)), (_, Inr{run}))):
      Inr{(run, ((k, lo), s))}

# LEMMA tail: the end of the pass, from the state z. c: what comes behind z in this pass, which is as much as this end
def Tail.on(+h: L.Here, +z: Me.St) -> Type:
  Sigma<&2, &1, Me.St, y => {L.Does(Lc.Quiet.code(), L.Here.n(h), z) == Some{y} : Maybe<&2, Me.St>} & L.Goal(h, y)>

def tail.of(+c: Sh.Code, +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: Le.Room(vs), +r: Lv.Ran(Pe.End(), L.Here.n(h), vs, bs, ws, cs), v: Gc.And(Lc.Lane.vars(h, Me.St{vs, bs}), L.Busy(h, Me.St{vs, bs})), +k: Lc.Looks.by(c, L.Here.n(h), Me.St{vs, bs}), f: Lc.Few(Me.St{vs, bs}), +ry: {L.Does(c, L.Here.n(h), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>},
    e: Hp.Ex(Nat, b => En.Ended(L.Here.l(h), L.Here.two(h), b, vs, bs, ws, cs)), s: Saves(h, Me.St{ws, cs})) -> Tail.on(h, Me.St{vs, bs}):
  match e:
    case (+b, +e):
      (Me.St{ws, cs}, (r, goal(h, Me.St{ws, cs}, ready.of(c, h, b, vs, bs, ws, cs, rm, r, e, v, k, f, ry), s)))

# the variables behind the jump: how many there are, and that the width is there
def vars.of(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, v: Gc.And(Lc.Lane.vars(h, Me.St{vs, bs}), L.Busy(h, Me.St{vs, bs}))) -> Gc.And(L.Known(h, Me.St{vs, bs}), Gc.And(Le.Room(vs), Lv.Value(Me.At(U32, vs, G.Vars(), 0)))):
  match v:
    case ((((+a, (+b, (+c, (+d, +n)))), _), _), _):
      ((a, (b, (c, (d, n)))), (Ls.room(vs, enough(L.Here.d(h), vs, n)), (Gr.U(M.Turn.w(L.Here.t(h))), d)))

def tail.join(+c: Sh.Code, +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +xs: Vs(), +us: Mm.Buffers, +bd: Lc.Bound(h), +ec: {L.Does(c, L.Here.n(h), Me.St{vs, bs}) == L.Does(Lc.Quiet.code(), L.Here.n(h), Me.St{vs, bs}) : Maybe<&2, Me.St>}, +v: Gc.And(Lc.Lane.vars(h, Me.St{vs, bs}), L.Busy(h, Me.St{vs, bs})), +k: Lc.Looks.by(c, L.Here.n(h), Me.St{vs, bs}), sl: Lc.Slot(L.Here.two(h), Me.St{vs, bs}), f: Lc.Few(Me.St{vs, bs}),
    +r: Lv.Ran(Pe.End(), L.Here.n(h), vs, bs, ws, cs), +rw: Lv.Ran(G.Group.slice(L.Save.code()), L.Here.n(h), ws, cs, xs, us), g: Gc.And(L.Known(h, Me.St{vs, bs}), Gc.And(Le.Room(vs), Lv.Value(Me.At(U32, vs, G.Vars(), 0)))),
    +o: Gc.And({U32.is_lt(L.Turn.r(L.Here.t(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(L.Here.t(h)), 64n)), fi: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), us), s: Saves(h, Me.St{ws, cs})) -> Tail.on(h, Me.St{vs, bs}):
  match g:
    case (+kn, (+rm, _)):
      tail.of(c, h, vs, bs, ws, cs, rm, r, v, k, f, Equal.trans(Maybe<&2, Me.St>, L.Does(c, L.Here.n(h), Me.St{vs, bs}), L.Does(Lc.Quiet.code(), L.Here.n(h), Me.St{vs, bs}), Some{Me.St{ws, cs}}, ec, r), ended.of(h, vs, bs, ws, cs, us, xs, bd, kn, sl, r, rw, o, fi, bank(L.Turn.r(L.Here.t(h)), K.p2.fst({U32.is_lt(L.Turn.r(L.Here.t(h)), 2) == True{} : Bool}, Gc.Le(M.Turn.w(L.Here.t(h)), 64n), o))), s)

def tail.go(+c: Sh.Code, +h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +bd: Lc.Bound(h), q: Lc.Called.by(c, h, Me.St{vs, bs}), +ec: {L.Does(c, L.Here.n(h), Me.St{vs, bs}) == L.Does(Lc.Quiet.code(), L.Here.n(h), Me.St{vs, bs}) : Maybe<&2, Me.St>}) -> Tail.on(h, Me.St{vs, bs}):
  match q:
    case ((+v, (+k, (sl, f))), (Me.St{+ws, +cs}, (+r, (Me.St{+xs, +us}, (+rw, (+b, (+i, (m, (_, ((+op, _), (+fi, (z, (sc, wn))))))))))))):
      tail.join(c, h, vs, bs, ws, cs, xs, us, bd, ec, v, k, sl, f, r, rw, vars.of(h, vs, bs, v), open.facts(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, us, op), fi, (Me.St{xs, us}, (rw, (b, (i, (m, (op, (fi, (z, (sc, wn))))))))))

def tail(+c: Sh.Code, +h: L.Here, z: Me.St, +bd: Lc.Bound(h), q: Lc.Called.by(c, h, z), +ec: {L.Does(c, L.Here.n(h), z) == L.Does(Lc.Quiet.code(), L.Here.n(h), z) : Maybe<&2, Me.St>}) -> Tail.on(h, z):
  match z:
    case Me.St{+vs, +bs}:
      tail.go(c, h, vs, bs, bd, q, ec)

# as a pass goes on from z
def Goes.on(+h: L.Here, +z: Me.St) -> Type:
  Sigma<&2, &1, Me.St, y => Lc.Rest(h, z, y) & L.Goal(h, y)>

def quiet.join(+h: L.Here, +z: Me.St, +e: {L.Does(Lc.After.code(), L.Here.n(h), z) == L.Does(Lc.Quiet.code(), L.Here.n(h), z) : Maybe<&2, Me.St>}, s: Tail.on(h, z)) -> Goes.on(h, z):
  match s:
    case (+y, (+r, g)):
      (y, (Equal.trans(Maybe<&2, Me.St>, L.Does(Lc.After.code(), L.Here.n(h), z), L.Does(Lc.Quiet.code(), L.Here.n(h), z), Some{y}, e, r), g))

# without a question that is answered with yes, the rest of the pass is its end
def rest.end(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +a: {L.Is(G.Due(), L.Here.n(h), Me.St{vs, bs}) == False{} : Bool}, +c: {L.Is(G.Soon(), L.Here.n(h), Me.St{vs, bs}) == False{} : Bool}, g: Gc.And(L.Known(h, Me.St{vs, bs}), Gc.And(Le.Room(vs), Lv.Value(Me.At(U32, vs, G.Vars(), 0))))) ->
    {L.Does(Lc.After.code(), L.Here.n(h), Me.St{vs, bs}) == L.Does(Lc.Quiet.code(), L.Here.n(h), Me.St{vs, bs}) : Maybe<&2, Me.St>}:
  match g:
    case (_, (+rm, +hv)):
      Lv.then(Lv.Run(G.When(G.V(G.Goes()), More()), L.Here.n(h), vs, bs), us => ds => Lv.Run(Pe.End(), L.Here.n(h), us, ds), vs, bs, L.Does(Lc.Quiet.code(), L.Here.n(h), Me.St{vs, bs}), due.none(L.Here.n(h), vs, bs, rm, hv, a, c), {==})

def quiet.go(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, +bd: Lc.Bound(h), +a: {L.Is(G.Due(), L.Here.n(h), Me.St{vs, bs}) == False{} : Bool}, +c: {L.Is(G.Soon(), L.Here.n(h), Me.St{vs, bs}) == False{} : Bool}, q: Lc.Called(h, Me.St{vs, bs})) -> Goes.on(h, Me.St{vs, bs}):
  match q:
    case ((+v, k), s):
      +e = rest.end(h, vs, bs, a, c, vars.of(h, vs, bs, v))
      quiet.join(h, Me.St{vs, bs}, e, tail.go(Lc.After.code(), h, vs, bs, bd, ((v, k), s), e))

# LEMMA quiet
def quiet(+h: L.Here, z: Me.St, +bd: Lc.Bound(h), q: Lc.Called(h, z), +a: {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool}, +c: {L.Is(G.Soon(), L.Here.n(h), z) == False{} : Bool}) -> Goes.on(h, z):
  match z:
    case Me.St{+vs, +bs}:
      quiet.go(h, vs, bs, bd, a, c, q)

# A jump, of any kind
# -------------------

# as Lc.Behind.law gives it, for one state
def Behind(+h: L.Here, +x: Me.St) -> Type:
  {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(Lc.After.code(), L.Here.n(h), Lc.Behind(L.Here.n(h), x)) : Maybe<&2, Me.St>} & Lc.Called(h, Lc.Behind(L.Here.n(h), x)) & M.Knows(L.Here.t(h))

def halted(+h: L.Here, +z: Me.St, g: Sigma<&2, &1, Me.St, y => Lc.Rest(h, z, y) & L.Over(h, y)>) -> Goes.on(h, z):
  match g:
    case (+y, (r, o)):
      (y, (r, Inr{o}))

def soon(p: Bool, q: Bool, +h: L.Here, +z: Me.St, +bd: Lc.Bound(h), c: Lc.Called(h, z), kn: M.Knows(L.Here.t(h)), +on: {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, +due: {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool}, +ep: {L.Is(G.Soon(), L.Here.n(h), z) == p : Bool}, +eq: {L.Is(G.Bare(), L.Here.n(h), z) == q : Bool}, wants: Lc.Wants.law(), shows: Lc.Shows.law()) -> Goes.on(h, z):
  match p q:
    case False{} _:
      quiet(h, z, bd, c, due, ep)
    case True{} True{}:
      wants(h)(z)(bd)(c)(on)(due)((%Equal.sym(Bool, L.Is(G.Soon(), L.Here.n(h), z), True{}, ep) : {_ && L.Is(G.Bare(), L.Here.n(h), z) == True{} : Bool}; eq))
    case True{} False{}:
      shows(h)(z)(bd)(c)(kn)(on)(due)(ep)(eq)

# LEMMA after: what comes behind the operation
def after(p: Bool, +h: L.Here, +z: Me.St, +bd: Lc.Bound(h), c: Lc.Called(h, z), kn: M.Knows(L.Here.t(h)), +on: {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, +ep: {L.Is(G.Due(), L.Here.n(h), z) == p : Bool}, halts: Lc.Halts.law(), wants: Lc.Wants.law(), shows: Lc.Shows.law()) -> Goes.on(h, z):
  match p:
    case True{}:
      halted(h, z, halts(h)(z)(bd)(c)(on)(ep))
    case False{}:
      soon(L.Is(G.Soon(), L.Here.n(h), z), L.Is(G.Bare(), L.Here.n(h), z), h, z, bd, c, kn, on, ep, {==}, {==}, wants, shows)

def turn.join(+h: L.Here, +x: Me.St, +z: Me.St, +run: L.Var(x, Ma.Run(), 1), +e: {L.Run(Pa.Pass(), L.Here.n(h), x) == L.Does(Lc.After.code(), L.Here.n(h), z) : Maybe<&2, Me.St>}, g: Goes.on(h, z)) -> L.Goes(h, x):
  match g:
    case (+y, (+r, o)):
      (0n, (y, (pass.one(L.Here.n(h), x, y, (1, (run, {==})), Equal.trans(Maybe<&2, Me.St>, L.Run(Pa.Pass(), L.Here.n(h), x), L.Does(Lc.After.code(), L.Here.n(h), z), Some{y}, e, r)), o)))

def turn.of(+h: L.Here, +x: Me.St, +bd: Lc.Bound(h), +run: L.Var(x, Ma.Run(), 1), +on: {Lc.Known.fn(L.Here.n(h), Lc.Behind(L.Here.n(h), x)) == True{} : Bool}, b: Behind(h, x), halts: Lc.Halts.law(), wants: Lc.Wants.law(), shows: Lc.Shows.law()) -> L.Goes(h, x):
  match b:
    case (+e, (c, kn)):
      turn.join(h, x, Lc.Behind(L.Here.n(h), x), run, e, after(L.Is(G.Due(), L.Here.n(h), Lc.Behind(L.Here.n(h), x)), h, Lc.Behind(L.Here.n(h), x), bd, c, kn, on, {==}, halts, wants, shows))

# what Lc.Comes says of the state behind the operation
def comes.known(+n: U32, +x: Me.St, h: {Lc.Comes(n, x) == True{} : Bool}) -> {Lc.Known.fn(n, Lc.Behind(n, x)) == True{} : Bool}:
  K.and.r(L.Is(G.V(G.Goes()), n, Lc.Jumped(n, x)) && L.Is(G.Safe(), n, Lc.Jumped(n, x)), Lc.Known.fn(n, Lc.Behind(n, x)), h)

def works.run(+h: L.Here, +x: Me.St, w: L.Works(h, x)) -> L.Works(h, x) & L.Var(x, Ma.Run(), 1):
  match w:
    case ((+a, (+r, c)), s):
      (((a, (r, c)), s), r)

# LEMMA turn, for one state: b is what the owner of the kind of jump shows
def turn(+h: L.Here, +x: Me.St, +bd: Lc.Bound(h), +run: L.Var(x, Ma.Run(), 1), +go: {Lc.Comes(L.Here.n(h), x) == True{} : Bool}, b: Behind(h, x), halts: Lc.Halts.law(), wants: Lc.Wants.law(), shows: Lc.Shows.law()) -> L.Goes(h, x):
  turn.of(h, x, bd, run, comes.known(L.Here.n(h), x, go), b, halts, wants, shows)

def jump.of(+h: L.Here, +x: Me.St, right: M.Right(L.Here.t(h)), +bd: Lc.Bound(h), +go: {Lc.Comes(L.Here.n(h), x) == True{} : Bool}, +no: {Lc.Collects(L.Here.n(h), x) == False{} : Bool}, w: L.Works(h, x) & L.Var(x, Ma.Run(), 1), behind: Lc.Behind.law(), halts: Lc.Halts.law(), wants: Lc.Wants.law(), shows: Lc.Shows.law()) -> L.Goes(h, x):
  match w:
    case (w, +run):
      turn(h, x, bd, run, go, behind(h)(x)(right)(bd)(w)(go)(no), halts, wants, shows)

# LEMMA: and for all
def jump(+h: L.Here, +x: Me.St, right: M.Right(L.Here.t(h)), +bd: Lc.Bound(h), +go: {Lc.Comes(L.Here.n(h), x) == True{} : Bool}, +no: {Lc.Collects(L.Here.n(h), x) == False{} : Bool}, w: L.Works(h, x), behind: Lc.Behind.law(), halts: Lc.Halts.law(), wants: Lc.Wants.law(), shows: Lc.Shows.law()) -> L.Goes(h, x):
  jump.of(h, x, right, bd, go, no, works.run(h, x, w), behind, halts, wants, shows)
