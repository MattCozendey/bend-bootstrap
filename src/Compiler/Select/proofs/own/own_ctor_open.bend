# ctor_open.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../rel.bend as Re
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ./sim_spec.bend as SsQ
import ../sim_val.bend as Sv
import ../ctor_open.bend as Me9
import ../../../Flow/proofs/view.bend as Fv
import ../sim_seen.bend as Sk
import ../../impl.bend as Sl
import ../sim_arm.bend as Sm
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_ops.bend as O
import ../rt_fields.bend as Rf
import ./sim_arm.bend as SmQ
import ../../../../Shared/shared.bend as Sd
import ./sim_heap.bend as ShQ
import ./own_strict_fields.bend as SfN
import ../done_spec.bend as Ds
import ../../../../Shared/proofs/nums.bend as Nu
import ./own_done_spec.bend as DsN
import ../../../Runtime/impl.bend as Rt
import ./own_sim_heap.bend as ShN
import ./rt_fields.bend as RfQ
import ./own_strict.bend as StN
import ../strict_fields.bend as Sf
import ../sim_run.bend as Sr
import ./rt_kit.bend as RkQ
import ../done_read.bend as Dr
import ./sim_val.bend as SvQ
import ../sim_pt.bend as Sp

def Made(+own9: Dp9.Deep(), u: Fl.Val, c: Ss.Here, +j: Nat) -> Data:
  match u c:
    case Fl.Val.ctor{_, +vs} Ss.Here{+m, _, +g, +new, +old}:
      Gc.And(Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), Gc.And(Ow.Holds.list(Dp9.own(own9), Re.Val.tree(vs, True{}), m, new, old, j), Gc.Le(Nat.add(Fl.Val.length(vs), j), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))))
    case Fl.Val.odd{_} _:
      Unit
    case _ _:
      Empty

def Opened(+own9: Dp9.Deep(), +c: Ss.Here, +u: Fl.Val, +w: Nt.Wd) -> Data:
  Gc.Alt(Hp.Ex(Sv.Ad, j => Gc.And({w == Sv.Val.word(u, j) : Nt.Wd}, Gc.And(Ss.T(Fl.Val.is_term(u)), Gc.And(Ss.T(Re.Val.is_good(u, Re.Place.value{})), SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(u), Sv.Val.word(u, j)))))),
    Hp.Ex(Nat, j => Gc.And({w == Sv.Val.cell(u, j, False{}) : Nt.Wd}, Made(own9, u, c, j))))

def made.exact(+own9: Dp9.Deep(), u: Fl.Val, +c: Ss.Here, +j: Nat, +k: List<&2, Word(8n)>, +n: Nat, m: Made(own9, u, c, j)) -> {Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(u, j, False{}), Nt.Wd.none{}) == Some{Me9.Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}:
  Fv.val.at.f2(4n, 8n, Data, u, z => Made(own9, z, c, j), _ => Empty,
    z => m0 => m0 -> {Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(z, j, False{}), Nt.Wd.none{}) == Some{Me9.Is.exact(Fl.Val.view(z), k, n)} : Maybe<&2, Bool>},
    z => no => Empty.absurd({Nt.Test.run(Nt.Test.exact{k, n}, Sv.Val.cell(z, j, False{}), Nt.Wd.none{}) == Some{Me9.Is.exact(Fl.Val.view(z), k, n)} : Maybe<&2, Bool>}, no), {==},
    k0 => vs0 => _ => Sv.test.exact(Fl.Val.ctor{k0, vs0}, k, n, j, False{}, {==}),
    _ => _ => {==})(m)

def open.exact(+own9: Dp9.Deep(), +u: Fl.Val, +c: Ss.Here, +w: Nt.Wd, +k: List<&2, Word(8n)>, +n: Nat, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, o: Opened(own9, c, u, w)) -> {Nt.Test.run(Nt.Test.exact{k, n}, w, Nt.Wd.none{}) == Some{Me9.Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}:
  match o:
    case Inl{Tuple{+j, Tuple{e, Tuple{term, _}}}}:
      %Equal.sym(Nt.Wd, w, Sv.Val.word(u, j), e) : {Nt.Test.run(Nt.Test.exact{k, n}, _, Nt.Wd.none{}) == Some{Me9.Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}
      %nn : {Nt.Test.run(Nt.Test.exact{k, n}, Sk.Seen(_, Sv.Val.word(u, j)), Nt.Wd.none{}) == Some{Me9.Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}
      Sk.test.exact(u, k, n, j, term)
    case Inr{Tuple{+j, Tuple{e, m}}}:
      %Equal.sym(Nt.Wd, w, Sv.Val.cell(u, j, False{}), e) : {Nt.Test.run(Nt.Test.exact{k, n}, _, Nt.Wd.none{}) == Some{Me9.Is.exact(Fl.Val.view(u), k, n)} : Maybe<&2, Bool>}
      made.exact(own9, u, c, j, k, n, m)

def made.load(+own9: Dp9.Deep(), c: Ss.Here, +vs: Fl.Val, +j: Nat, +t: Nt.Cell, +d: Bool, +ou: Bool, +i: Nat, +f: Fl.Val, +at: {Fl.Val.at(vs, i) == Some{f} : Maybe<&2, Fl.Val>}, m: Made(own9, Fl.Val.ctor{Rf.Unit.name(), vs}, c, j)) ->
  Hp.Ex(Nt.Wd, y => Gc.And({Sm.Field.of(c, Nt.Wd.ptr{t, d, j, ou}, i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(f), y))):
  match c m:
    case Ss.Here{+m0, +r, +g, +new, +old} Tuple{_, Tuple{+hl, le}}:
      +l = Fl.Val.length(vs)
      +end = Nat.mul(Hp.Eng.pages(g), Nt.Page.words())
      +lt = K.lt.le(i, l, Sm.at.lt(vs, i, f, at))
      (Nt.Mem.get(m0, Nat.add(i, j)), (O.load.ptr(m0, Hp.Eng.pages(g), end, t, d, j, ou, i, {==}, L.lin([i, l, j, end], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (lt, (le, Unit{})), {==})),
        Dp9.load.at(Dp9.own(own9), Re.Val.tree(vs, True{}), m0, new, old, j, hl, i, Re.Tree.of(f), Sm.tree.at(vs, i, f, at))))

def ctor.field(+own9: Dp9.Deep(), n: Nat, +c: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k0: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +i: Nat, +vs: Fl.Val, +f: Fl.Val, +j: Nat, +d: Bool, +en: {Fl.Val.length(vs) == n : Nat}, +g: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), e, ls) == Some{Sv.Tree.cell(Re.Ctor.tree(n, k0, d, Re.Val.tree(vs, True{})), j, False{})} : Maybe<&2, Nt.Wd>},
  +label: Ss.T(Sd.Name.is_eq(k0, k)), +at: {Fl.Val.at(vs, i) == Some{f} : Maybe<&2, Fl.Val>}, m: Made(own9, Fl.Val.ctor{Rf.Unit.name(), vs}, c, j)) -> SmQ.Field(Dp9.own(own9), c, ls, e, k, i, f):
  match n:
    case 0n:
      K.lt.zero(SmQ.Field(Dp9.own(own9), c, ls, e, k, i, f), i, (%en : Ss.T(Nat.is_lt(i, _)); Sm.at.lt(vs, i, f, at) : Ss.T(Nat.is_lt(i, 0n))))
    case 1n+(+p):
      +w = {Nt.Wd.ptr{Nt.Cell.ctor{k0, 1n+p}, d, j, False{}} : Nt.Wd}
      SmQ.field.give(Dp9.own(own9), c, ls, e, k, i, f, w, SmQ.field.run(Dp9.own(own9), c, ls, e, k, i, w, g, label, (%en : Ss.T(Nat.is_lt(i, _)); Sm.at.lt(vs, i, f, at) : Ss.T(Nat.is_lt(i, 1n+p)))), made.load(own9, c, vs, j, Nt.Cell.ctor{k0, 1n+p}, d, False{}, i, f, at, m))

def made.same(+own9: Dp9.Deep(), c: Ss.Here, -k: List<&2, Word(8n)>, -k2: List<&2, Word(8n)>, +vs: Fl.Val, -j: Nat, m: Made(own9, Fl.Val.ctor{k, vs}, c, j)) -> Made(own9, Fl.Val.ctor{k2, vs}, c, j):
  match c:
    case Ss.Here{_, _, _, _, _}:
      m

def made.field(+own9: Dp9.Deep(), u: Fl.Val, +c: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k: List<&2, Word(8n)>, +i: Nat, +f: Fl.Val, +j: Nat, +g: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), e, ls) == Some{Sv.Val.cell(u, j, False{})} : Maybe<&2, Nt.Wd>}, +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), k)), +at: {Fl.Val.at(Sm.Val.fields(u), i) == Some{f} : Maybe<&2, Fl.Val>},
  m: Made(own9, u, c, j)) -> SmQ.Field(Dp9.own(own9), c, ls, e, k, i, f):
  Fv.val.at.f2(4n, 8n, Data, u, z => Made(own9, z, c, j), _ => Empty,
    z => m0 => @+g0: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), e, ls) == Some{Sv.Val.cell(z, j, False{})} : Maybe<&2, Nt.Wd>} -> @+l0: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(z)), k)) -> @+a0: {Fl.Val.at(Sm.Val.fields(z), i) == Some{f} : Maybe<&2, Fl.Val>} -> m0 -> SmQ.Field(Dp9.own(own9), c, ls, e, k, i, f),
    _ => _ => _ => _ => no => Empty.absurd(SmQ.Field(Dp9.own(own9), c, ls, e, k, i, f), no), {==},
    k0 => vs0 => g0 => l0 => a0 => m0 => ctor.field(own9, Fl.Val.length(vs0), c, ls, e, k0, k, i, vs0, f, j, Fl.Val.is_data(Fl.Val.ctor{k0, vs0}), {==}, g0, l0, a0, made.same(own9, c, k0, Rf.Unit.name(), vs0, j, m0)),
    _ => _ => l0 => _ => _ => K.ff(SmQ.Field(Dp9.own(own9), c, ls, e, k, i, f), l0))(g, label, at, m)

def open.field(+own9: Dp9.Deep(), +u: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k: List<&2, Word(8n)>, +f: Fl.Val, +w: Nt.Wd, +g: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), k)),
  +at: {Fl.Val.at(Sm.Val.fields(u), i) == Some{f} : Maybe<&2, Fl.Val>}, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, o: Opened(own9, c, u, w)) -> SmQ.Field(Dp9.own(own9), c, ls, e, k, i, f):
  match o:
    case Inl{Tuple{+j, Tuple{+ew, Tuple{+term, Tuple{+good, holds}}}}}:
      SmQ.field.by(Dp9.own(own9), u, i, x, fine, c, live, ls, e, k, f, term, Sm.kind.none(u, k, Fl.Val.length(Sm.Val.fields(u)), label, {==}, Me9.named.kind(k, Fl.Val.length(Sm.Val.fields(u)), nn)), good, label, at, (j, ((%ew : {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), holds)))
    case Inr{Tuple{+j, Tuple{+ew, m}}}:
      made.field(own9, u, c, ls, e, k, i, f, j, (%ew : {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), label, at, m)

def end.low(+own9: Dp9.Deep(), x: Ss.Fix, fine: SsQ.Fix.fine(Dp9.own(own9), x), h: Ss.Here, live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h)) -> Gc.Le(Nu.n24(), Rf.End(h)):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +lv = ShQ.live.out(Dp9.own(own9), y, q, max, st, ps, m, r, g, new, old, live)
      %Ow.pages(g) : Gc.Le(Nu.n24(), _)
      SfN.end.low(own9, y, layout, q, max, r, g, new, old, lv, spare)

def made.of.ctor(+own9: Dp9.Deep(), +k0: List<&2, Word(8n)>, +vs: Fl.Val, h: Ss.Here, +m: List<&2, Nt.Wd>, +low: Gc.Le(Nu.n24(), Rf.End(h)), shape: Me9.Shape(Fl.Val.ctor{k0, vs}), fields: DsN.Here.fields(own9, h, Fl.Val.ctor{k0, vs}, m, Rt.Strict.fields())) -> Made(own9, Fl.Val.ctor{k0, vs}, Ds.Here.with(h, m), Rt.Strict.fields()):
  match h shape:
    case Ss.Here{+m0, +r, +g, +new, +old} Tuple{+good, few}:
      +end = Nat.mul(Hp.Eng.pages(g), Nt.Page.words())
      (good, (fields, L.lin([Fl.Val.length(vs), end], L.P{L.V{0n}, L.C{8n}}, L.V{1n}, [L.F{L.V{0n}, L.C{15n}}, L.F{L.C{Nu.n24()}, L.V{1n}}], (few, (low, Unit{})), {==})))

def made.of(+own9: Dp9.Deep(), u: Fl.Val, h: Ss.Here, +m: List<&2, Nt.Wd>, +low: Gc.Le(Nu.n24(), Rf.End(h)), shape: Me9.Shape(u), fields: DsN.Here.fields(own9, h, u, m, Rt.Strict.fields())) -> Made(own9, u, Ds.Here.with(h, m), Rt.Strict.fields()):
  Fv.val.at.f2(4n, 8n, Data, u, z => Me9.Shape(z), _ => Empty,
    z => sh => sh -> DsN.Here.fields(own9, h, z, m, Rt.Strict.fields()) -> Made(own9, z, Ds.Here.with(h, m), Rt.Strict.fields()),
    z => no => _ => Empty.absurd(Made(own9, z, Ds.Here.with(h, m), Rt.Strict.fields()), no), {==},
    k0 => vs => sh => fl => made.of.ctor(own9, k0, vs, h, m, low, sh, fl),
    _ => _ => _ => Unit{})(shape, fields)

def with.self(+own9: Dp9.Deep(), x: Ss.Fix, h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +a: Nat, +k: Nat) -> Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ds.Here.with(h, m) == h : Ss.Here}, DsN.Here.keeps(own9, h, m, a, k))):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      (m, ({==}, (Ow.keeps.refl(Dp9.own(own9), m, new, old), ({==}, ShN.flats.top(own9, x, m, r, g, new, old, live)))))

def Goes(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +u: Fl.Val, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(1n+Ss.Helper.steps(x), n, r), Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nt.Wd, w => Gc.And({r == RfQ.Runs(Dp9.own(own9), x, n, d, Nt.Wds.snoc(ls, w), Ds.Here.with(h, m)) : Nt.Res}, Gc.And(DsN.Here.keeps(own9, h, m, a, k), Opened(own9, Ds.Here.with(h, m), u, w))))))

def own.goes(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +w: Nt.Wd, +r: Nt.Res, +e: {r == RfQ.Runs(Dp9.own(own9), x, n, d, Nt.Wds.snoc(ls, w), h) : Nt.Res}, +o: Opened(own9, h, v, w), s: Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ds.Here.with(h, m) == h : Ss.Here}, DsN.Here.keeps(own9, h, m, a, k)))) ->
  Goes(own9, x, h, a, k, n, d, ls, v, r):
  (+m, (+eh, keeps)) = s
  Inr{(m, (w, ((%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : {r == RfQ.Runs(Dp9.own(own9), x, n, d, Nt.Wds.snoc(ls, w), _) : Nt.Res}; e : {r == RfQ.Runs(Dp9.own(own9), x, n, d, Nt.Wds.snoc(ls, w), Ds.Here.with(h, m)) : Nt.Res}),
    (keeps, (%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : Opened(own9, _, v, w); o : Opened(own9, Ds.Here.with(h, m), v, w))))))}

def strict.goes(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +r1: Nt.Res, s: StN.Says(own9, Sf.Given{h, a, k}, Ds.Val.strict(v), Ss.Helper.steps(x), n, r1)) ->
  Goes(own9, x, h, a, k, 1n+n, d, ls, Ds.Val.strict(v), Me9.Next(x, 1n+n, d, ls, r1)):
  match s:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Goes(own9, x, h, a, k, 1n+n, d, ls, Ds.Val.strict(v), Me9.Next(x, 1n+n, d, ls, _))
      Inl{({==}, lt)}
    case Inr{Tuple{+m, Tuple{+e, Tuple{+keeps, fields}}}}:
      +u = Ds.Val.strict(v)
      +w = Sv.Val.cell(u, Rt.Strict.fields(), False{})
      +shape = Me9.strict.shape(v, good)
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m))}, e) : Goes(own9, x, h, a, k, 1n+n, d, ls, u, Me9.Next(x, 1n+n, d, ls, _))
      Inr{(m, (w, (Sr.need.some(w, SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m)), w => s2 => Nt.Ins.run(1n+n, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)), Me9.made.some(u, Rt.Strict.fields(), shape)),
        (keeps, Inr{(Rt.Strict.fields(), ({==}, made.of(own9, u, h, m, end.low(own9, x, fine, h, live, spare), shape, fields)))}))))}

def ctor.none(+own9: Dp9.Deep(), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}, +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +test: {Nt.State.test(SsQ.Here.state(Dp9.own(own9), h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls) == Some{False{}} : Maybe<&2, Bool>}) -> Goes(own9, x, h, a, k, n, d, ls, Ds.Val.strict(v), RfQ.Runs(Dp9.own(own9), x, n, Rt.Ctor(e, d), ls, h)):
  match n:
    case 0n:
      Inl{(Sr.res.fix(Nt.State.test(SsQ.Here.state(Dp9.own(own9), h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls), False{}, Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), e, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x)), u => Nt.Res.more{}, test), {==})}
    case 1n+(+p):
      +r1 = StN.Strict(own9, x, p, w, h)
      +one = Sr.run.fix.call(p, Nt.Test.is_ctor{}, e, Sl.Exp.any(), e, Rt.Rt.strict(), [e], d, ls, SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x), [w], r1, test, RkQ.exps.con(Dp9.own(own9), h, e, Nil{}, ls, w, Nil{}, ev, RkQ.exps.nil(Dp9.own(own9), h, ls)), {==})
      %Equal.sym(Nt.Res, RfQ.Runs(Dp9.own(own9), x, 1n+p, Rt.Ctor(e, d), ls, h), Me9.Next(x, 1n+p, d, ls, r1), one) : Goes(own9, x, h, a, k, 1n+p, d, ls, Ds.Val.strict(v), _)
      strict.goes(own9, x, fine, h, live, spare, a, k, p, d, ls, v, good, r1, StN.strict.apart(own9, x, fine, h, live, spare, v, term, good, other, w, holds, a, k, past, p))

def ctor.if(+own9: Dp9.Deep(), b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == b : Bool}, +j: Sv.Ad, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), Sv.Val.word(v, j)), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), e, ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +test: {Nt.State.test(SsQ.Here.state(Dp9.own(own9), h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}) -> Goes(own9, x, h, a, k, n, d, ls, Bool.pick(Fl.Val, b, v, Ds.Val.strict(v)), RfQ.Runs(Dp9.own(own9), x, n, Rt.Ctor(e, d), ls, h)):
  match b:
    case True{}:
      +w = Sv.Val.word(v, j)
      own.goes(own9, x, h, a, k, n, d, ls, v, w, RfQ.Runs(Dp9.own(own9), x, n, Rt.Ctor(e, d), ls, h), Sr.run.fix.has(n, Nt.Test.is_ctor{}, e, Sl.Exp.any(), e, Rt.Rt.strict(), [e], d, ls, SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x), w, test, ev), Inl{(j, ({==}, (term, (good, holds))))}, with.self(own9, x, h, live, a, k))
    case False{}:
      ctor.none(own9, n, x, fine, h, live, spare, v, term, good, other, Sv.Val.word(v, j), holds, a, k, past, e, d, ls, ev, test)

def open.word(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, o: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd})) -> Goes(own9, x, h, a, k, n, d, ls, Dr.Val.read(v), RfQ.Runs(Dp9.own(own9), x, n, Rt.Ctor(e, d), ls, h)):
  (+j, ew1) = o
  +ew = {ew1 : {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd}}
  +b = Maybe.is_some(&2, Fl.View, Fl.Val.view(v))
  +hj = {(%ew : SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), _); holds) : SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), Sv.Val.word(v, j))}
  +ej = {(%ew : {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; ev) : {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), e, ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}}
  +same = Equal.trans(Bool, Sv.Is.ctor(v), Rf.Is.some(Fl.Val.view(v)), b, Rf.ctor.view(v, term), Equal.sym(Bool, b, Rf.Is.some(Fl.Val.view(v)), Me9.some.is(Fl.Val.view(v))))
  ctor.if(own9, b, x, fine, h, live, spare, v, term, good, {==}, j, hj, a, k, past, n, e, d, ls, ej,
    RkQ.test.one(Dp9.own(own9), h, Nt.Test.is_ctor{}, e, ls, Sv.Val.word(v, j), b, ej, Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, j), Nt.Wd.none{}), Some{Sv.Is.ctor(v)}, Some{b}, Sv.test.is_ctor(v, j, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sv.Is.ctor(v), b, same))))

def open.run(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> Goes(own9, x, h, a, k, n, d, ls, Dr.Val.read(v), RfQ.Runs(Dp9.own(own9), x, n, Rt.Ctor(e, d), ls, h)):
  open.word(own9, x, fine, h, live, spare, v, term, good, w, holds, a, k, past, n, e, d, ls, ev, SvQ.tree.word(Dp9.own(own9), Re.Tree.of(v), h, w, Sp.tree.value(v), holds))
