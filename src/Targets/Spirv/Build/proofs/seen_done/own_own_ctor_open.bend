# own_ctor_open.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../../../../../Compiler/Select/proofs/own/own_ctor_open.bend as Me0
import ../seen/plain_sim_arm.bend as Sm0
import ./plain_gc_ops.bend as O0
import ../../../../../Compiler/Select/proofs/own/deep.bend as Dp9
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/rt_fields.bend as Rf
import ../../../../../Compiler/Select/proofs/sim_arm.bend as Sm
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../seen/own_sim_arm.bend as SmQ0
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Compiler/Select/proofs/ctor_open.bend as Me9
import ../../../../../Compiler/Select/impl.bend as Sl
import ../seen/own_rt_fields.bend as RfQ0
import ../../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../../Compiler/Select/proofs/own/own_done_spec.bend as DsN
import ./plain_ctor_open.bend as Me90
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/strict_fields.bend as Sf
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/own/own_strict.bend as StN
import ./own_own_strict.bend as StN0
import ../seen/plain_sim_run.bend as Sr0
import ../seen/own_rt_kit.bend as RkQ0
import ../../../../../Compiler/Select/proofs/done_read.bend as Dr
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ

def made.load(+own9: Dp9.Deep(), c: Ss.Here, +vs: Fl.Val, +j: Nat, +t: Nt.Cell, +d: Bool, +ou: Bool, +i: Nat, +f: Fl.Val, +at: {Fl.Val.at(vs, i) == Some{f} : Maybe<&2, Fl.Val>}, m: Me0.Made(own9, Fl.Val.ctor{Rf.Unit.name(), vs}, c, j)) ->
  Hp.Ex(Nt.Wd, y => Gc.And({Sm0.Field.of(Dp9.own(own9), c, Nt.Wd.ptr{t, d, j, ou}, i) == Some{y} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(f), y))):
  match c m:
    case Ss.Here{+m0, +r, +g, +new, +old} Tuple{_, Tuple{+hl, le}}:
      +l = Fl.Val.length(vs)
      +end = Nat.mul(Hp.Eng.pages(g), Nt.Page.words())
      +lt = K.lt.le(i, l, Sm.at.lt(vs, i, f, at))
      (Nt.Mem.get(m0, Nat.add(i, j)), (O0.load.ptr(Dp9.own(own9), m0, Hp.Eng.pages(g), end, t, d, j, ou, i, {==}, L.lin([i, l, j, end], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (lt, (le, Unit{})), {==})),
        Dp9.load.at(Dp9.own(own9), Re.Val.tree(vs, True{}), m0, new, old, j, hl, i, Re.Tree.of(f), Sm.tree.at(vs, i, f, at))))

def ctor.field(+own9: Dp9.Deep(), n: Nat, +c: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k0: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +i: Nat, +vs: Fl.Val, +f: Fl.Val, +j: Nat, +d: Bool, +en: {Fl.Val.length(vs) == n : Nat}, +g: {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), c), e, ls) == Some{Sv.Tree.cell(Re.Ctor.tree(n, k0, d, Re.Val.tree(vs, True{})), j, False{})} : Maybe<&2, Nt.Wd>},
  +label: Ss.T(Sd.Name.is_eq(k0, k)), +at: {Fl.Val.at(vs, i) == Some{f} : Maybe<&2, Fl.Val>}, m: Me0.Made(own9, Fl.Val.ctor{Rf.Unit.name(), vs}, c, j)) -> SmQ0.Field(Dp9.own(own9), c, ls, e, k, i, f):
  match n:
    case 0n:
      K.lt.zero(SmQ0.Field(Dp9.own(own9), c, ls, e, k, i, f), i, (%en : Ss.T(Nat.is_lt(i, _)); Sm.at.lt(vs, i, f, at) : Ss.T(Nat.is_lt(i, 0n))))
    case 1n+(+p):
      +w = {Nt.Wd.ptr{Nt.Cell.ctor{k0, 1n+p}, d, j, False{}} : Nt.Wd}
      SmQ0.field.give(Dp9.own(own9), c, ls, e, k, i, f, w, SmQ0.field.run(Dp9.own(own9), c, ls, e, k, i, w, g, label, (%en : Ss.T(Nat.is_lt(i, _)); Sm.at.lt(vs, i, f, at) : Ss.T(Nat.is_lt(i, 1n+p)))), made.load(own9, c, vs, j, Nt.Cell.ctor{k0, 1n+p}, d, False{}, i, f, at, m))

def made.field(+own9: Dp9.Deep(), u: Fl.Val, +c: Ss.Here, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k: List<&2, Word(8n)>, +i: Nat, +f: Fl.Val, +j: Nat, +g: {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), c), e, ls) == Some{Sv.Val.cell(u, j, False{})} : Maybe<&2, Nt.Wd>}, +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), k)), +at: {Fl.Val.at(Sm.Val.fields(u), i) == Some{f} : Maybe<&2, Fl.Val>},
  m: Me0.Made(own9, u, c, j)) -> SmQ0.Field(Dp9.own(own9), c, ls, e, k, i, f):
  Fv.val.at.f2(4n, 8n, Data, u, z => Me0.Made(own9, z, c, j), _ => Empty,
    z => m0 => @+g0: {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), c), e, ls) == Some{Sv.Val.cell(z, j, False{})} : Maybe<&2, Nt.Wd>} -> @+l0: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(z)), k)) -> @+a0: {Fl.Val.at(Sm.Val.fields(z), i) == Some{f} : Maybe<&2, Fl.Val>} -> m0 -> SmQ0.Field(Dp9.own(own9), c, ls, e, k, i, f),
    _ => _ => _ => _ => no => Empty.absurd(SmQ0.Field(Dp9.own(own9), c, ls, e, k, i, f), no), {==},
    k0 => vs0 => g0 => l0 => a0 => m0 => ctor.field(own9, Fl.Val.length(vs0), c, ls, e, k0, k, i, vs0, f, j, Fl.Val.is_data(Fl.Val.ctor{k0, vs0}), {==}, g0, l0, a0, Me0.made.same(own9, c, k0, Rf.Unit.name(), vs0, j, m0)),
    _ => _ => l0 => _ => _ => K.ff(SmQ0.Field(Dp9.own(own9), c, ls, e, k, i, f), l0))(g, label, at, m)

def open.field(+own9: Dp9.Deep(), +u: Fl.Val, +i: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +k: List<&2, Word(8n)>, +f: Fl.Val, +w: Nt.Wd, +g: {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), k)),
  +at: {Fl.Val.at(Sm.Val.fields(u), i) == Some{f} : Maybe<&2, Fl.Val>}, +nn: {Sl.Tree.named(k) == Sl.Tree.none{} : Sl.Tree}, o: Me0.Opened(own9, c, u, w)) -> SmQ0.Field(Dp9.own(own9), c, ls, e, k, i, f):
  match o:
    case Inl{Tuple{+j, Tuple{+ew, Tuple{+term, Tuple{+good, holds}}}}}:
      SmQ0.field.by(Dp9.own(own9), u, i, x, fine, c, live, ls, e, k, f, term, Sm.kind.none(u, k, Fl.Val.length(Sm.Val.fields(u)), label, {==}, Me9.named.kind(k, Fl.Val.length(Sm.Val.fields(u)), nn)), good, label, at, (j, ((%ew : {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), c), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), holds)))
    case Inr{Tuple{+j, Tuple{+ew, m}}}:
      made.field(own9, u, c, ls, e, k, i, f, j, (%ew : {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), c), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; g), label, at, m)

def Goes(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +u: Fl.Val, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(1n+Ss.Helper.steps(x), n, r), Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(Nt.Wd, w => Gc.And({r == RfQ0.Runs(Dp9.own(own9), x, n, d, Nt.Wds.snoc(ls, w), Ds.Here.with(h, m)) : Nt.Res}, Gc.And(DsN.Here.keeps(own9, h, m, a, k), Me0.Opened(own9, Ds.Here.with(h, m), u, w))))))

def own.goes(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +w: Nt.Wd, +r: Nt.Res, +e: {r == RfQ0.Runs(Dp9.own(own9), x, n, d, Nt.Wds.snoc(ls, w), h) : Nt.Res}, +o: Me0.Opened(own9, h, v, w), s: Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ds.Here.with(h, m) == h : Ss.Here}, DsN.Here.keeps(own9, h, m, a, k)))) ->
  Goes(own9, x, h, a, k, n, d, ls, v, r):
  (+m, (+eh, keeps)) = s
  Inr{(m, (w, ((%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : {r == RfQ0.Runs(Dp9.own(own9), x, n, d, Nt.Wds.snoc(ls, w), _) : Nt.Res}; e : {r == RfQ0.Runs(Dp9.own(own9), x, n, d, Nt.Wds.snoc(ls, w), Ds.Here.with(h, m)) : Nt.Res}),
    (keeps, (%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : Me0.Opened(own9, _, v, w); o : Me0.Opened(own9, Ds.Here.with(h, m), v, w))))))}

def strict.goes(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +r1: Nt.Res, s: StN.Says(own9, Sf.Given{h, a, k}, Ds.Val.strict(v), Ss.Helper.steps(x), n, r1)) ->
  Goes(own9, x, h, a, k, 1n+n, d, ls, Ds.Val.strict(v), Me90.Next(Dp9.own(own9), x, 1n+n, d, ls, r1)):
  match s:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Goes(own9, x, h, a, k, 1n+n, d, ls, Ds.Val.strict(v), Me90.Next(Dp9.own(own9), x, 1n+n, d, ls, _))
      Inl{({==}, lt)}
    case Inr{Tuple{+m, Tuple{+e, Tuple{+keeps, fields}}}}:
      +u = Ds.Val.strict(v)
      +w = Sv.Val.cell(u, Rt.Strict.fields(), False{})
      +shape = Me9.strict.shape(v, good)
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m))}, e) : Goes(own9, x, h, a, k, 1n+n, d, ls, u, Me90.Next(Dp9.own(own9), x, 1n+n, d, ls, _))
      Inr{(m, (w, (Sr.need.some(w, SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m)), w => s2 => Gv9.Ins.run(Dp9.own(own9), 1n+n, d, Nt.Wds.snoc(ls, w), s2, Ss.Fix.fs(x)), Me9.made.some(u, Rt.Strict.fields(), shape)),
        (keeps, Inr{(Rt.Strict.fields(), ({==}, Me0.made.of(own9, u, h, m, Me0.end.low(own9, x, fine, h, live, spare), shape, fields)))}))))}

def ctor.none(+own9: Dp9.Deep(), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}, +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +test: {Gv9.State.test(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls) == Some{False{}} : Maybe<&2, Bool>}) -> Goes(own9, x, h, a, k, n, d, ls, Ds.Val.strict(v), RfQ0.Runs(Dp9.own(own9), x, n, Rt.Ctor(e, d), ls, h)):
  match n:
    case 0n:
      Inl{(Sr.res.fix(Gv9.State.test(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls), False{}, Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), h), e, ls), w => Gv9.Ins.run(Dp9.own(own9), 0n, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x)), u => Nt.Res.more{}, test), {==})}
    case 1n+(+p):
      +r1 = StN0.Strict(own9, x, p, w, h)
      +one = Sr0.run.fix.call(Dp9.own(own9), p, Nt.Test.is_ctor{}, e, Sl.Exp.any(), e, Rt.Rt.strict(), [e], d, ls, SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x), [w], r1, test, RkQ0.exps.con(Dp9.own(own9), h, e, Nil{}, ls, w, Nil{}, ev, RkQ0.exps.nil(Dp9.own(own9), h, ls)), {==})
      %Equal.sym(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, 1n+p, Rt.Ctor(e, d), ls, h), Me90.Next(Dp9.own(own9), x, 1n+p, d, ls, r1), one) : Goes(own9, x, h, a, k, 1n+p, d, ls, Ds.Val.strict(v), _)
      strict.goes(own9, x, fine, h, live, spare, a, k, p, d, ls, v, good, r1, StN0.strict.apart(own9, x, fine, h, live, spare, v, term, good, other, w, holds, a, k, past, p))

def ctor.if(+own9: Dp9.Deep(), b: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == b : Bool}, +j: Sv.Ad, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), Sv.Val.word(v, j)), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), h), e, ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +test: {Gv9.State.test(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), h), Nt.Test.is_ctor{}, e, Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}) -> Goes(own9, x, h, a, k, n, d, ls, Bool.pick(Fl.Val, b, v, Ds.Val.strict(v)), RfQ0.Runs(Dp9.own(own9), x, n, Rt.Ctor(e, d), ls, h)):
  match b:
    case True{}:
      +w = Sv.Val.word(v, j)
      own.goes(own9, x, h, a, k, n, d, ls, v, w, RfQ0.Runs(Dp9.own(own9), x, n, Rt.Ctor(e, d), ls, h), Sr0.run.fix.has(Dp9.own(own9), n, Nt.Test.is_ctor{}, e, Sl.Exp.any(), e, Rt.Rt.strict(), [e], d, ls, SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x), w, test, ev), Inl{(j, ({==}, (term, (good, holds))))}, Me0.with.self(own9, x, h, live, a, k))
    case False{}:
      ctor.none(own9, n, x, fine, h, live, spare, v, term, good, other, Sv.Val.word(v, j), holds, a, k, past, e, d, ls, ev, test)

def open.word(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, o: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd})) -> Goes(own9, x, h, a, k, n, d, ls, Dr.Val.read(v), RfQ0.Runs(Dp9.own(own9), x, n, Rt.Ctor(e, d), ls, h)):
  (+j, ew1) = o
  +ew = {ew1 : {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd}}
  +b = Maybe.is_some(&2, Fl.View, Fl.Val.view(v))
  +hj = {(%ew : SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), _); holds) : SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), Sv.Val.word(v, j))}
  +ej = {(%ew : {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), h), e, ls) == Some{_} : Maybe<&2, Nt.Wd>}; ev) : {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), h), e, ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}}
  +same = Equal.trans(Bool, Sv.Is.ctor(v), Rf.Is.some(Fl.Val.view(v)), b, Rf.ctor.view(v, term), Equal.sym(Bool, b, Rf.Is.some(Fl.Val.view(v)), Me9.some.is(Fl.Val.view(v))))
  ctor.if(own9, b, x, fine, h, live, spare, v, term, good, {==}, j, hj, a, k, past, n, e, d, ls, ej,
    RkQ0.test.one(Dp9.own(own9), h, Nt.Test.is_ctor{}, e, ls, Sv.Val.word(v, j), b, ej, Equal.trans(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, j), Nt.Wd.none{}), Some{Sv.Is.ctor(v)}, Some{b}, Sv.test.is_ctor(v, j, Nt.Wd.none{}, term), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sv.Is.ctor(v), b, same))))

def open.run(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> Goes(own9, x, h, a, k, n, d, ls, Dr.Val.read(v), RfQ0.Runs(Dp9.own(own9), x, n, Rt.Ctor(e, d), ls, h)):
  open.word(own9, x, fine, h, live, spare, v, term, good, w, holds, a, k, past, n, e, d, ls, ev, SvQ.tree.word(Dp9.own(own9), Re.Tree.of(v), h, w, Sp.tree.value(v), holds))
