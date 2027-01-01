# What a lane knows after it wrote base or many
# =============================================
#
# The lane l goes from the memory bs to the memory ds: it wrote the link base or many (Ws of ./lanes_links_same.bend), with the same variables vs.
#
#   own, machine, first, raw   the other words of its slice, of the links of the first lane, and of control stay
#   vars                       LEMMA: Lane.vars of ./lanes_lane_call.bend
#   busy                       LEMMA: the lane is as busy as before

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/pass_far.bend as Pf
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/writes.bend as W
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_ends.bend as En
import ./lanes_lane_quiet.bend as Lq
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_still.bend as Q
import ./lanes_links_join.bend as Jn
import ./lanes_links_lens.bend as Ls
import ./lanes_links_same.bend as Sm
import ./lanes_links_sim.bend as R
import ./lanes_links_start.bend as Sr
import ./lanes_links_tasks.bend as Tt

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Ws(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +bs: Bs(), +ds: Bs()) -> Data:
  Sm.Ws(g, l, cs, li, bs, ds)

def moved(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +bs: Bs(), +ds: Bs(), k: Ws(g, l, cs, li, bs, ds)) -> Tt.Moved(N.Prog.two(g), l, bs, ds):
  Sm.second(Ls.Wrote(g, l, cs, li, bs, ds), Tt.Moved(N.Prog.two(g), l, bs, ds), k)

def wrote(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +bs: Bs(), +ds: Bs(), k: Ws(g, l, cs, li, bs, ds)) -> Ls.Wrote(g, l, cs, li, bs, ds):
  Sm.prior(Ls.Wrote(g, l, cs, li, bs, ds), Tt.Moved(N.Prog.two(g), l, bs, ds), k)

# The words
# ---------

def own(+l: Nat, +two: Nat, +bs: Bs(), +ds: Bs(), +q: Nat, +hq: Gc.Le(1n+q, 128n), +nl: {R.Is.link(q) == False{} : Bool}, h: Tt.Moved(two, l, bs, ds)) -> Pe.Same(bs, ds, Gr.U(Nat.add(En.At(l, two), Nat.add(Sl.Slice.links(two), q)))):
  +p = Nat.add(Sl.Slice.links(two), q)
  %Equal.sym(U32, Gr.U(Nat.add(En.At(l, two), p)), U32.add(Gr.U(En.At(l, two)), Gr.U(p)), Gr.nat(En.At(l, two), p)) : Pe.Same(bs, ds, _)
  Sr.raw(l, two, bs, ds, p, K.le.lt(p, Sl.Slice.size(two), Sl.link.word(two, q, hq)), R.link.loose(two, q, nl), h)

def machine(+l: Nat, +two: Nat, +bs: Bs(), +ds: Bs(), +p: Nat, +hp: Gc.Le(1n+p, 64n), h: Tt.Moved(two, l, bs, ds)) -> Pe.Same(bs, ds, Gr.U(Nat.add(En.At(l, two), p))):
  %Equal.sym(U32, Gr.U(Nat.add(En.At(l, two), p)), U32.add(Gr.U(En.At(l, two)), Gr.U(p)), Gr.nat(En.At(l, two), p)) : Pe.Same(bs, ds, _)
  Sr.low(l, two, bs, ds, p, K.le.trans(1n+p, 64n, 66n, hp, {==}), h)

def first(+l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +bs: Bs(), +ds: Bs(), +q: Nat, +hq: Gc.Le(1n+q, 128n), +nl: {R.Is.link(q) == False{} : Bool}, +k: Ws(g, l, cs, li, bs, ds)) -> Pe.Same(bs, ds, Gr.U(Nat.add(Sl.Slice.links(N.Prog.two(g)), q))):
  +z = Sl.Slice.links(N.Prog.two(g))
  %Equal.sym(U32, Gr.U(Nat.add(z, q)), U32.add(Gr.U(z), Gr.U(q)), Gr.nat(z, q)) : Pe.Same(bs, ds, _)
  Equal.sym(Mu(), S.Link(bs, N.Prog.two(g), Gr.U(q)), S.Link(ds, N.Prog.two(g), Gr.U(q)), Sm.link(l, g, cs, li, bs, ds, q, hq, nl, k))

def raw(+l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +bs: Bs(), +ds: Bs(), +p: Nat, +hp: Gc.Le(1n+p, 64n), +k: Ws(g, l, cs, li, bs, ds)) -> Pe.Same(bs, ds, Gr.U(p)):
  Equal.sym(Mu(), Me.Read(bs, 0, Gr.U(p)), Me.Read(ds, 0, Gr.U(p)), Sm.raw(l, g, cs, li, bs, ds, p, hp, k))

def program(+l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +bs: Bs(), +ds: Bs(), +q: U32, k: Ws(g, l, cs, li, bs, ds)) -> {Me.Read(ds, 3, q) == Me.Read(bs, 3, q) : Mu()}:
  Pe.buf.read(bs, ds, 3, q, Sm.code(g, l, cs, li, bs, ds, wrote(g, l, cs, li, bs, ds, k)))

def arrays.of(+bs: Bs(), +ds: Bs(), h: Sc.Shared.same(bs, ds)) -> {Me.Read(ds, 2, 0) == Me.Read(bs, 2, 0) : Mu()}:
  match h:
    case Tuple{_, Tuple{b, _}}:
      Pe.buf.read(bs, ds, 2, 0, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bs, 2), Mm.Buffers.at(ds, 2), b))

def arrays(+two: Nat, +l: Nat, +bs: Bs(), +ds: Bs(), mv: Tt.Moved(two, l, bs, ds)) -> {Me.Read(ds, 2, 0) == Me.Read(bs, 2, 0) : Mu()}:
  arrays.of(bs, ds, Sm.moved(two, l, bs, ds, mv))

# The values
# ----------

def link.exp(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Bs(), +ds: Bs(), +j: Nat, +lt: Gc.Le(1n+j, 128n), +nl: {R.Is.link(j) == False{} : Bool}, +mv: Tt.Moved(two, l, bs, ds), p: En.Placed(l, two, b, vs)) -> {Lv.Eval(Tw.X(G.M(G.K(Gr.U(j)))), Gr.U(l), vs, ds) == Lv.Eval(Tw.X(G.M(G.K(Gr.U(j)))), Gr.U(l), vs, bs) : Mu()}:
  match p:
    case (+hb, (+hr, _)):
      Pf.read.at(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), G.K(Gr.U(j)))), 0, Gr.U(l), vs, bs, ds, Gr.U(Nat.add(En.At(l, two), Nat.add(Sl.Slice.links(two), j))), Pf.link.at(Gr.U(l), two, En.At(l, two), j, vs, ds, hb, hr, G.K(Gr.U(j)), {==}), Pf.link.at(Gr.U(l), two, En.At(l, two), j, vs, bs, hb, hr, G.K(Gr.U(j)), {==}),
        own(l, two, bs, ds, j, lt, nl, mv))

def bank.low(b: Nat, h: Gc.Le(b, 1n)) -> Gc.Le(1n+Nat.add(52n, b), 128n):
  match b:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+_:
      K.ff(Gc.Le(1n+Nat.add(52n, b), 128n), h)

def bank.no(b: Nat, h: Gc.Le(b, 1n)) -> {R.Is.link(Nat.add(52n, b)) == False{} : Bool}:
  match b:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+c):
      K.ff({R.Is.link(Nat.add(52n, 2n+c)) == False{} : Bool}, h)

def pieces(+l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +b: Nat, +vs: Vs(), +bs: Bs(), +ds: Bs(), +k: Ws(g, l, cs, li, bs, ds), p: En.Placed(l, N.Prog.two(g), b, vs)) -> {Lv.Eval(En.Told(52n), Gr.U(l), vs, ds) == Lv.Eval(En.Told(52n), Gr.U(l), vs, bs) : Mu()}:
  match p:
    case (+hb, (+hr, (+hk, +lb))):
      +two = N.Prog.two(g)
      Pf.read.at(Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Sub(Ma.Add(G.K(Gr.U(52n)), G.V(G.Bank())), G.V(G.Base())))), 0, Gr.U(l), vs, bs, ds, Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(52n, b))),
        Pf.first.at(Gr.U(l), two, En.At(l, two), 52n, b, vs, ds, hb, hr, hk), Pf.first.at(Gr.U(l), two, En.At(l, two), 52n, b, vs, bs, hb, hr, hk), first(l, g, cs, li, bs, ds, Nat.add(52n, b), bank.low(b, lb), bank.no(b, lb), k))

# The codes that set nothing
# --------------------------

def fixed(+l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +vs: Vs(), +bs: Bs(), +ds: Bs(), +rm: Le.Room(vs), +k: Ws(g, l, cs, li, bs, ds), s: Tw.Stays(L.Fixed.code(), Gr.U(l), vs, bs)) -> Tw.Stays(L.Fixed.code(), Gr.U(l), vs, ds):
  +e = {program(l, g, cs, li, bs, ds, 4, k) : {Me.Read(ds, 3, 4) == Me.Read(bs, 3, 4) : Mu()}}
  Pf.row(L.Fixed.code(), Gr.U(l), vs, bs, ds, rm, {==}, ({==}, (Equal.cong(Mu(), Mu(), m => En.Pitch(Gr.U(l), m), Me.Read(ds, 3, 4), Me.Read(bs, 3, 4), e), (raw(l, g, cs, li, bs, ds, 2n, {==}, k), (e, ({==}, ({==}, Unit{})))))), s)

def words(l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +b: Nat, +vs: Vs(), +bs: Bs(), +ds: Bs(), +rm: Le.Room(vs), +k: Ws(g, l, cs, li, bs, ds), +p: En.Placed(l, N.Prog.two(g), b, vs), s: Tw.Stays(G.Group.slice(L.Words.code(l)), Gr.U(l), vs, bs)) -> Tw.Stays(G.Group.slice(L.Words.code(l)), Gr.U(l), vs, ds):
  match l:
    case 0n:
      +two = N.Prog.two(g)
      +mv = {moved(g, 0n, cs, li, bs, ds, k) : Tt.Moved(two, 0n, bs, ds)}
      Pf.row(G.Group.slice(L.Words.code(0n)), Gr.U(0n), vs, bs, ds, rm, {==}, (link.exp(0n, two, b, vs, bs, ds, 48n, {==}, {==}, mv, p), (link.exp(0n, two, b, vs, bs, ds, 49n, {==}, {==}, mv, p), (link.exp(0n, two, b, vs, bs, ds, 119n, {==}, {==}, mv, p),
        (Equal.cong(Mu(), Mu(), m => En.Halved(m), Lv.Eval(Tw.X(G.M(G.K(100))), 0, vs, ds), Lv.Eval(Tw.X(G.M(G.K(100))), 0, vs, bs), link.exp(0n, two, b, vs, bs, ds, 100n, {==}, {==}, mv, p)), Unit{})))), s)
    case 1n+(+i):
      Pf.row(G.Group.slice(L.Words.code(1n+i)), Gr.U(1n+i), vs, bs, ds, rm, {==}, ({==}, ({==}, (Equal.cong(Mu(), Mu(), m => En.Halved(En.High(m)), Lv.Eval(En.Told(52n), Gr.U(1n+i), vs, ds), Lv.Eval(En.Told(52n), Gr.U(1n+i), vs, bs), pieces(1n+i, g, cs, li, b, vs, bs, ds, k, p)), Unit{}))), s)

def lo(l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +b: Nat, +vs: Vs(), +bs: Bs(), +ds: Bs(), +rm: Le.Room(vs), +k: Ws(g, l, cs, li, bs, ds), +p: En.Placed(l, N.Prog.two(g), b, vs), s: Tw.Stays(G.Group.slice(L.Lo.code(l)), Gr.U(l), vs, bs)) -> Tw.Stays(G.Group.slice(L.Lo.code(l)), Gr.U(l), vs, ds):
  match l:
    case 0n:
      {==}
    case 1n+(+i):
      Pf.row(G.Group.slice(L.Lo.code(1n+i)), Gr.U(1n+i), vs, bs, ds, rm, {==}, (Equal.cong(Mu(), Mu(), m => En.Low(vs, m), Lv.Eval(En.Told(52n), Gr.U(1n+i), vs, ds), Lv.Eval(En.Told(52n), Gr.U(1n+i), vs, bs), pieces(1n+i, g, cs, li, b, vs, bs, ds, k, p)), Unit{}), s)

# The links that it knows
# -----------------------

def lane.of(+l: Nat, +two: Nat, +ds: Bs(), +v: Bs(), +q: Nat, +x: U32, +hq: Gc.Le(1n+q, 128n), +nl: {R.Is.link(q) == False{} : Bool}, +e: S.Link.is(v, two, Gr.U(q), x), h: Tt.Seen(two, l, v, ds)) -> N.Lane.link(ds, two, l, Gr.U(q), x):
  match h:
    case Tuple{+u, Tuple{+uo, +m}}:
      (u, (uo, R.link(two, v, u, q, x, m, hq, nl, e)))

def lane.link(+l: Nat, +two: Nat, +bs: Bs(), +ds: Bs(), +q: Nat, +x: U32, +hq: Gc.Le(1n+q, 128n), +nl: {R.Is.link(q) == False{} : Bool}, +mv: Tt.Moved(two, l, bs, ds), h: N.Lane.link(bs, two, l, Gr.U(q), x)) -> N.Lane.link(ds, two, l, Gr.U(q), x):
  match h:
    case Tuple{+v, Tuple{+vo, +e}}:
      lane.of(l, two, ds, v, q, x, hq, nl, e, Tt.any(two, l, bs, ds, v, vo, mv))

def zero.link(+two: Nat, +bs: Bs(), +ds: Bs(), +q: Nat, +x: U32, +hq: Gc.Le(1n+q, 128n), +nl: {R.Is.link(q) == False{} : Bool}, mv: Tt.Moved(two, 0n, bs, ds), h: S.Link.is(bs, two, Gr.U(q), x)) -> S.Link.is(ds, two, Gr.U(q), x):
  Equal.trans(Mu(), S.Link(ds, two, Gr.U(q)), S.Link(bs, two, Gr.U(q)), Some{x}, Sr.link(two, bs, ds, q, hq, nl, mv), h)

def stop(+two: Nat, +vs: Vs(), +bs: Bs(), +ds: Bs(), +mv: Tt.Moved(two, 0n, bs, ds), h: Gc.Alt(Gc.And(Tw.Is(vs, G.Wish(), 0), Tw.Is(vs, G.Early.var(), 0)), Hp.Ex(U32, a => Gc.And(S.Link.is(bs, two, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool})))) ->
    Gc.Alt(Gc.And(Tw.Is(vs, G.Wish(), 0), Tw.Is(vs, G.Early.var(), 0)), Hp.Ex(U32, a => Gc.And(S.Link.is(ds, two, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool}))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{+a, Tuple{+e, +ne}}}:
      Inr{(a, (zero.link(two, bs, ds, 124n, a, {==}, {==}, mv, e), ne))}

def flat(+two: Nat, +vs: Vs(), +bs: Bs(), +ds: Bs(), +e: {Me.Read(ds, 2, 0) == Me.Read(bs, 2, 0) : Mu()}, h: Gc.Alt({Me.Read(bs, 2, 0) == Some{0} : Mu()}, Hp.Ex(U32, f => Gc.And(Tw.Is(vs, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool})))) ->
    Gc.Alt({Me.Read(ds, 2, 0) == Some{0} : Mu()}, Hp.Ex(U32, f => Gc.And(Tw.Is(vs, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool}))):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Mu(), Me.Read(ds, 2, 0), Me.Read(bs, 2, 0), Some{0}, e, a)}
    case Inr{a}:
      Inr{a}

def wants(l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +vs: Vs(), +bs: Bs(), +ds: Bs(), +k: Ws(g, l, cs, li, bs, ds), h: L.Wants(l, N.Prog.two(g), Me.St{vs, bs})) -> L.Wants(l, N.Prog.two(g), Me.St{vs, ds}):
  match l h:
    case 0n Tuple{a, Tuple{b, Tuple{c, d}}}:
      +mv = {moved(g, 0n, cs, li, bs, ds, k) : Tt.Moved(N.Prog.two(g), 0n, bs, ds)}
      (a, (stop(N.Prog.two(g), vs, bs, ds, mv, b), (flat(N.Prog.two(g), vs, bs, ds, arrays(N.Prog.two(g), 0n, bs, ds, mv), c), d)))
    case 1n+_ h:
      h

def alone(l: Nat, +two: Nat, +bs: Bs(), +ds: Bs(), +mv: Tt.Moved(two, l, bs, ds), h: L.Alone(l, two, bs)) -> L.Alone(l, two, ds):
  match l mv h:
    case 0n +mv h:
      zero.link(two, bs, ds, 104n, 0, {==}, {==}, mv, h)
    case 1n+_ _ _:
      Unit{}

def status(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Bs(), +ds: Bs(), +mv: Tt.Moved(two, l, bs, ds), p: En.Placed(l, two, b, vs)) -> {Lv.Eval(En.Status(), Gr.U(l), vs, ds) == Lv.Eval(En.Status(), Gr.U(l), vs, bs) : Mu()}:
  match p:
    case (+hb, _):
      Pf.read.at(Ma.Add(G.V(G.Base()), G.K(Gr.U(0n))), 0, Gr.U(l), vs, bs, ds, Gr.U(Nat.add(En.At(l, two), 0n)), Pf.machine.at(Gr.U(l), En.At(l, two), 0n, vs, ds, hb), Pf.machine.at(Gr.U(l), En.At(l, two), 0n, vs, bs, hb), machine(l, two, bs, ds, 0n, {==}, mv))

def sound(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +bs: Bs(), +ds: Bs(), +rm: Le.Room(vs), +mv: Tt.Moved(two, l, bs, ds), +p: En.Placed(l, two, b, vs), h: L.Sound(Gr.U(l), Me.St{vs, bs})) -> L.Sound(Gr.U(l), Me.St{vs, ds}):
  +m = Lv.Eval(En.Status(), Gr.U(l), vs, bs)
  +q = {Sh.Exp.at{0, G.K(0)} : Sh.Exp}
  +a = Lq.ask.by(Lv.Eval(En.Status(), Gr.U(l), vs, bs), Gr.U(l), vs, bs, Sh.Exp.at{0, G.K(0)}, rm, {==})
  +c = Lq.ask.by(Lv.Eval(En.Status(), Gr.U(l), vs, bs), Gr.U(l), vs, ds, Sh.Exp.at{0, G.K(0)}, rm, status(l, two, b, vs, bs, ds, mv, p))
  (%Equal.trans(U32, L.Ask(q, Gr.U(l), Me.St{vs, bs}), Maybe.default(&2, U32, m, 0), L.Ask(q, Gr.U(l), Me.St{vs, ds}), a, Equal.sym(U32, L.Ask(q, Gr.U(l), Me.St{vs, ds}), Maybe.default(&2, U32, m, 0), c)) : {U32.is_ne(_, 0) == False{} : Bool}; h)

# LEMMA
def vars(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Bs(), +cs: S.Cells, +li: Bool, +b: Nat, +vs: Vs(), +bs: Bs(), +ds: Bs(), +rm: Le.Room(vs), +k: Ws(g, l, cs, li, bs, ds), +p: En.Placed(l, N.Prog.two(g), b, vs),
  v: Lc.Lane.vars(Jn.H(g, x, s, r0, e, wd, d, l, w0, most, a, j, us), Me.St{vs, bs})) -> Lc.Lane.vars(Jn.H(g, x, s, r0, e, wd, d, l, w0, most, a, j, us), Me.St{vs, ds}):
  match v:
    case (((fx, (wo, (hb, (hv, hn)))), ko), (wa, (st, (ru, (fa, (tk, (le, (ek, (sp, (so, al)))))))))):
      +two = N.Prog.two(g)
      +mv = {moved(g, l, cs, li, bs, ds, k) : Tt.Moved(two, l, bs, ds)}
      (((fixed(l, g, cs, li, vs, bs, ds, rm, k, fx), (words(l, g, cs, li, b, vs, bs, ds, rm, k, p, wo), (hb, (hv, hn)))), lo(l, g, cs, li, b, vs, bs, ds, rm, k, p, ko)),
        (wants(l, g, cs, li, vs, bs, ds, k, wa), (st, (ru, (fa, (tk, (le, (lane.link(l, two, bs, ds, 47n, e, {==}, {==}, mv, ek), (sp, (sound(l, two, b, vs, bs, ds, rm, mv, p, so), alone(l, two, bs, ds, mv, al)))))))))))

def busy.of(l: Nat, +two: Nat, +bs: Bs(), +ds: Bs(), +mv: Tt.Moved(two, l, bs, ds), h: L.Either.lane(l, Gc.Alt(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, 17, 1)), N.Lane.link(bs, two, l, 17, 1))) -> L.Either.lane(l, Gc.Alt(S.Link.is(ds, two, G.At.park(), 0), S.Link.is(ds, two, 17, 1)), N.Lane.link(ds, two, l, 17, 1)):
  match l mv h:
    case 0n +mv Inl{a}:
      Inl{zero.link(two, bs, ds, 119n, 0, {==}, {==}, mv, a)}
    case 0n +mv Inr{a}:
      Inr{zero.link(two, bs, ds, 17n, 1, {==}, {==}, mv, a)}
    case 1n+(+i) +mv a:
      lane.link(1n+i, two, bs, ds, 17n, 1, {==}, {==}, mv, a)

# LEMMA
def busy(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Bs(), +vs: Vs(), +bs: Bs(), +ds: Bs(), +mv: Tt.Moved(N.Prog.two(g), l, bs, ds), h: L.Busy(Jn.H(g, x, s, r0, e, wd, d, l, w0, most, a, j, us), Me.St{vs, bs})) ->
  L.Busy(Jn.H(g, x, s, r0, e, wd, d, l, w0, most, a, j, us), Me.St{vs, ds}):
  busy.of(l, N.Prog.two(g), bs, ds, mv, h)
