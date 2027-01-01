# own_strict.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../seen/own_sim_spec.bend as SsQ0
import ../../../../../Compiler/Select/proofs/own/deep.bend as Dp9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../seen/own_rt_fields.bend as RfQ0
import ../seen/plain_rt_kit.bend as Rk0
import ../../../../../Compiler/Select/proofs/strict.bend as Me9
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../seen/plain_sim_run.bend as Sr0
import ../seen/own_rt_kit.bend as RkQ0
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/rt_fields.bend as Rf
import ../../../../../Book/impl.bend as Bk
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/own/own_strict.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Select/proofs/strict_fields.bend as Sf
import ../../../../../Compiler/Select/proofs/own/own_strict_fields.bend as SfN
import ./plain_strict.bend as Me90
import ../../../../../Compiler/Flow/impl.bend as Fl
import ./own_own_strict_fields.bend as SfN0
import ../../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/rt_norm.bend as Rn
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/own/rt_fields.bend as RfQ
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ
import ../seen/own_rt_norm.bend as RnQ0
import ../seen/own_sim_heap.bend as ShQ0
import ../../../../../Compiler/Select/proofs/own/own_done_spec.bend as DsN
import ./own_own_done_spec.bend as DsN0

def Strict(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Here) -> Nt.Res:
  SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.strict(), [w], c)

def strict.start(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Here) -> {Strict(own9, x, n, w, c) == RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c) : Nt.Res}:
  Rk0.free.run(Dp9.own(own9), n, Nt.Fn.rt{Rt.Rt.strict()}, 1n, Me9.Strict.code(), [w], SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Me9.strict.found(x), {==}, {==})

def loc.if(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +i: Nat, +e: Nt.Ins, +f: Nt.Ins, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +c: Ss.Here, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {RfQ0.Runs(Dp9.own(own9), x, n, Rt.If1(o, Rt.L(i), e, f), ls, c) == RfQ0.Runs(Dp9.own(own9), x, n, Sr.Pick(b, e, f), ls, c) : Nt.Res}:
  Sr0.run.if(Dp9.own(own9), n, b, o, Rt.L(i), Sl.Exp.any(), e, f, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ0.test.one(Dp9.own(own9), c, o, Rt.L(i), ls, w, b, RkQ0.exp.loc(Dp9.own(own9), c, i, ls, w, g), t))

def no.run(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> {RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.no(), ls, c) == Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  Sr0.run.ret(Dp9.own(own9), n, Nt.Exp.imm{Nt.Wd.odd{Rf.Unit.name()}}, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nt.Wd.odd{Rf.Unit.name()}, RkQ0.exp.imm(Dp9.own(own9), c, Nt.Wd.odd{Rf.Unit.name()}, ls))

def none.run(+own9: Dp9.Deep(), b: Bool, +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Here, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t2: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Strict(own9, x, n, w, c) == Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  match b:
    case True{}:
      +e = {Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}
      Equal.trans(Nt.Res, Strict(own9, x, n, w, c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c), e, strict.start(own9, x, n, w, c),
        Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.two(), [w], c), e, loc.if(own9, x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, 0n, Me9.Strict.lab(), Me9.Strict.two(), [w], w, c, {==}, t1),
          Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.two(), [w], c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.live(), [w], c), e, loc.if(own9, x, n, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, 0n, Me9.Strict.live(), Me9.Strict.no(), [w], w, c, {==}, t2),
            Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.live(), [w], c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.no(), [w], c), e,
              Sr0.run.if(Dp9.own(own9), n, False{}, Nt.Test.eq{}, Rt.N(1n), Rt.N(0n), Me9.Strict.lab(), Me9.Strict.no(), [w], SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ0.test.two(Dp9.own(own9), c, Nt.Test.eq{}, Rt.N(1n), Rt.N(0n), [w], Nt.Wd.num{1n}, Nt.Wd.num{0n}, Some{False{}}, RkQ0.exp.imm(Dp9.own(own9), c, Nt.Wd.num{1n}, [w]), RkQ0.exp.imm(Dp9.own(own9), c, Nt.Wd.num{0n}, [w]), {==})),
              no.run(own9, x, n, [w], c)))))
    case False{}:
      +e = {Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}
      Equal.trans(Nt.Res, Strict(own9, x, n, w, c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c), e, strict.start(own9, x, n, w, c),
        Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.two(), [w], c), e, loc.if(own9, x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, 0n, Me9.Strict.lab(), Me9.Strict.two(), [w], w, c, {==}, t1),
          Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.two(), [w], c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.no(), [w], c), e, loc.if(own9, x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, 0n, Me9.Strict.live(), Me9.Strict.no(), [w], w, c, {==}, t2), no.run(own9, x, n, [w], c))))

def pair.run(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Here, +v: Nt.Wd, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, ld: {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), c), Nt.Exp.load{Rt.L(0n), 0n}, [w]) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Strict(own9, x, n, w, c) == RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], c) : Nt.Res}:
  Equal.trans(Nt.Res, Strict(own9, x, n, w, c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], c), strict.start(own9, x, n, w, c),
    Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.lab(), [w], c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], c), loc.if(own9, x, n, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, 0n, Me9.Strict.lab(), Me9.Strict.two(), [w], w, c, {==}, t1),
      Sr0.run.let(Dp9.own(own9), n, Nt.Exp.load{Rt.L(0n), 0n}, Me9.Strict.rest(), [w], SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), v, ld)))

def hp.back(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +m: List<&2, Nt.Wd>, +e: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, has: {Nt.Wds.get(ls, 2n) == Some{Nt.Wd.adr{Sf.Here.top(h)}} : Maybe<&2, Nt.Wd>}) ->
  {RfQ0.Runs(Dp9.own(own9), x, n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), d}, ls, Sf.At(h, m, e)) == RfQ0.Runs(Dp9.own(own9), x, n, d, ls, Sf.At(h, m, Sf.Here.top(h))) : Nt.Res}:
  +c = Sf.At(h, m, e)
  +hp = Sf.Here.top(h)
  %Me0.set.back(own9, h, m, e) : {RfQ0.Runs(Dp9.own(own9), x, n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), d}, ls, Sf.At(h, m, e)) == Gv9.Ins.run(Dp9.own(own9), n, d, ls, _, Ss.Fix.fs(x)) : Nt.Res}
  Rk0.run.set(Dp9.own(own9), n, Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), d, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nt.Wd.adr{hp},
    RkQ0.exp.op(Dp9.own(own9), c, Nt.Op.plus{}, Rt.L(2n), Rt.N(0n), ls, Nt.Wd.adr{hp}, Nt.Wd.num{0n}, Some{Nt.Wd.adr{hp}}, RkQ0.exp.loc(Dp9.own(own9), c, 2n, ls, Nt.Wd.adr{hp}, has), RkQ0.exp.imm(Dp9.own(own9), c, Nt.Wd.num{0n}, ls), O.plus(hp, 0n, Me0.hp.fits(own9, x, fine, h, live0))))

def after.says(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +c: Maybe<&2, Fl.Val>, +r1: Nt.Res, p: SfN.Packed(own9, x, h, k, c, Rf.Bound(x, 15n), n, r1)) -> Me0.Says(own9, h, Fl.Norm.of(k, c), 1n+Rf.Bound(x, 15n), 1n+n, Me90.After(Dp9.own(own9), x, 1n+n, Me9.Locals(t, k, h), r1)):
  match p:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Me0.Says(own9, h, Fl.Norm.of(k, c), 1n+Rf.Bound(x, 15n), 1n+n, Me90.After(Dp9.own(own9), x, 1n+n, Me9.Locals(t, k, h), _))
      Inl{({==}, lt)}
    case Inr{Tuple{+m, Tuple{+e2, Tuple{+e, says}}}}:
      +w = Rf.Pack.of(c, k, Sf.Place())
      +ls = {[t, Nt.Wd.lab{k}, Nt.Wd.adr{Sf.Here.top(h)}, w] : List<&2, Nt.Wd>}
      +c2 = Sf.At(h, m, Sf.Here.top(h))
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), Sf.At(h, m, e2))}, e) : Me0.Says(own9, h, Fl.Norm.of(k, c), 1n+Rf.Bound(x, 15n), 1n+n, Me90.After(Dp9.own(own9), x, 1n+n, Me9.Locals(t, k, h), _))
      Inr{Me0.pack.gives(own9, x, h, c, k, m, e2, RfQ0.Runs(Dp9.own(own9), x, 1n+n, Me9.Strict.last(), ls, Sf.At(h, m, e2)),
        Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, 1n+n, Me9.Strict.last(), ls, Sf.At(h, m, e2)), RfQ0.Runs(Dp9.own(own9), x, 1n+n, Nt.Ins.ret{Rt.L(3n)}, ls, c2), Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), c2)}, hp.back(own9, x, fine, h, live0, 1n+n, m, e2, Nt.Ins.ret{Rt.L(3n)}, ls, {==}),
          Sr0.run.ret(Dp9.own(own9), 1n+n, Rt.L(3n), ls, SsQ.Here.state(Dp9.own(own9), c2), Ss.Fix.fs(x), w, RkQ0.exp.loc(Dp9.own(own9), c2, 3n, ls, w, {==}))), says)}

def call.exps(+own9: Dp9.Deep(), +c: Ss.Here, +t: Nt.Wd, +k: List<&2, Word(8n)>, +h: Sf.Given, +t2: Nt.Wd, el: {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), c), Nt.Exp.load{Rt.L(0n), 1n}, Me9.Locals(t, k, h)) == Some{t2} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.State.exps(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), c), Me9.Strict.words(), Me9.Locals(t, k, h)) == Some{Sf.Args(t2, Sf.Place(), 0n, k, True{})} : Maybe<&2, List<&2, Nt.Wd>>}:
  +ls = Me9.Locals(t, k, h)
  +a = {Nt.Wd.adr{Sf.Place()} : Nt.Wd}
  +e6 = RkQ0.exps.con(Dp9.own(own9), c, Rt.N(1n), Nil{}, ls, Nt.Wd.num{1n}, Nil{}, RkQ0.exp.imm(Dp9.own(own9), c, Nt.Wd.num{1n}, ls), RkQ0.exps.nil(Dp9.own(own9), c, ls))
  +e5 = RkQ0.exps.con(Dp9.own(own9), c, Rt.N(1n), [Rt.N(1n)], ls, Nt.Wd.num{1n}, [Nt.Wd.num{1n}], RkQ0.exp.imm(Dp9.own(own9), c, Nt.Wd.num{1n}, ls), e6)
  +e4 = RkQ0.exps.con(Dp9.own(own9), c, Rt.L(1n), [Rt.N(1n), Rt.N(1n)], ls, Nt.Wd.lab{k}, [Nt.Wd.num{1n}, Nt.Wd.num{1n}], RkQ0.exp.loc(Dp9.own(own9), c, 1n, ls, Nt.Wd.lab{k}, {==}), e5)
  +e3 = RkQ0.exps.con(Dp9.own(own9), c, Rt.N(0n), [Rt.L(1n), Rt.N(1n), Rt.N(1n)], ls, Nt.Wd.num{0n}, [Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{1n}], RkQ0.exp.imm(Dp9.own(own9), c, Nt.Wd.num{0n}, ls), e4)
  +e2 = RkQ0.exps.con(Dp9.own(own9), c, Rt.A(Sf.Place()), [Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(1n)], ls, a, [Nt.Wd.num{0n}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{1n}], RkQ0.exp.imm(Dp9.own(own9), c, a, ls), e3)
  RkQ0.exps.con(Dp9.own(own9), c, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.A(Sf.Place()), Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(1n)], ls, t2, [a, Nt.Wd.num{0n}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{1n}], el, e2)

def call.says(+own9: Dp9.Deep(), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +c: Ss.Here, +k: List<&2, Word(8n)>, +t: Nt.Wd, +t2: Nt.Wd, +z: Maybe<&2, Fl.Val>, +el: {Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), c), Nt.Exp.load{Rt.L(0n), 1n}, Me9.Locals(t, k, h)) == Some{t2} : Maybe<&2, Nt.Wd>},
  p: @+q: Nat -> SfN.Packed(own9, x, h, k, z, Rf.Bound(x, 15n), q, SfN0.Fields(own9, x, q, t2, Sf.Place(), 0n, k, True{}, c))) -> Me0.Says(own9, h, Fl.Norm.of(k, z), 1n+Rf.Bound(x, 15n), n, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.call(), Me9.Locals(t, k, h), c)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+q):
      +r1 = SfN0.Fields(own9, x, q, t2, Sf.Place(), 0n, k, True{}, c)
      Me0.says.eq(own9, h, Fl.Norm.of(k, z), 1n+Rf.Bound(x, 15n), 1n+q, RfQ0.Runs(Dp9.own(own9), x, 1n+q, Me9.Strict.call(), Me9.Locals(t, k, h), c), Me90.After(Dp9.own(own9), x, 1n+q, Me9.Locals(t, k, h), r1),
        Sr0.run.call(Dp9.own(own9), q, Rt.Rt.fields(), Me9.Strict.words(), Me9.Strict.last(), Me9.Locals(t, k, h), SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Sf.Args(t2, Sf.Place(), 0n, k, True{}), r1, call.exps(own9, c, t, k, h, t2, el), {==}), after.says(own9, x, fine, h, live0, q, k, t, z, r1, p(q)))

def fields.start(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +k: List<&2, Word(8n)>, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +j: Sv.Ad, +hj: SsQ.Here.holds(Dp9.own(own9), Me9.Self(h), Re.Tree.of(b0), Sv.Val.word(b0, j))) ->
  SfN.Packed(own9, x, h, k, Ds.Strict.fields(15n, b0), Rf.Bound(x, 15n), n, SfN0.Fields(own9, x, n, Sv.Val.word(b0, j), Sf.Place(), 0n, k, True{}, Me9.Self(h))):
  match h:
    case Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +i}:
      +h1 = {Sf.Given{Ss.Here{m0, r, g, new, old}, a, i} : Sf.Given}
      +fl = {(Me0.self.live(own9, x, h1, live0), ((Ow.keeps.refl(Dp9.own(own9), m0, new, old), {==}), Unit{})) : SfN.Filled(own9, x, h1, m0, Gc.Regs.hp(r), Fl.Val.nil{})}
      %Rn.total.nil(Ds.Strict.fields(15n, b0)) : SfN.Packed(own9, x, h1, k, _, Rf.Bound(x, 15n), n, SfN0.Fields(own9, x, n, Sv.Val.word(b0, j), Sf.Place(), 0n, k, True{}, Me9.Self(h1)))
      SfN0.fields.at(own9, 15n, b0, j, n, x, fine, h1, live0, Me0.top.low(own9, x, fine, h1, live0), k, m0, Fl.Val.nil{}, {==}, fl, {==}, tb, gb, hj)

def rest.says(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})),
  o: Hp.Ex(Nt.Wd, y1 => Gc.And({Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), Me9.Self(h)), Nt.Exp.load{Rt.L(0n), 1n}, Me9.Locals(t, k, h)) == Some{y1} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(Dp9.own(own9), Me9.Self(h), Re.Tree.of(b0), y1)))) -> Me0.Says(own9, h, Fl.Norm.of(k, Ds.Strict.fields(15n, b0)), 1n+Rf.Bound(x, 15n), n, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.call(), Me9.Locals(t, k, h), Me9.Self(h))):
  (+t2, (el, +h2)) = o
  call.says(own9, n, x, fine, h, live0, Me9.Self(h), k, t, t2, Ds.Strict.fields(15n, b0), el, +q => RfQ.by.word(Dp9.own(own9), b0, t2, Me9.Self(h), w => SfN.Packed(own9, x, h, k, Ds.Strict.fields(15n, b0), Rf.Bound(x, 15n), q, SfN0.Fields(own9, x, q, w, Sf.Place(), 0n, k, True{}, Me9.Self(h))), SvQ.tree.word(Dp9.own(own9), Re.Tree.of(b0), Me9.Self(h), t2, Sp.tree.value(b0), h2), h2,
    +j => +hj => fields.start(own9, x, fine, h, live0, q, k, b0, tb, gb, j, hj)))

def open.run(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd) -> {RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.open(), [t, Nt.Wd.lab{k}], Me9.heap(h)) == RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.call(), Me9.Locals(t, k, h), Me9.Self(h)) : Nt.Res}:
  match h:
    case Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +i}:
      +h1 = {Sf.Given{Ss.Here{m0, r, g, new, old}, a, i} : Sf.Given}
      +set = {Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), Me9.Strict.call()} : Nt.Ins}
      Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.open(), [t, Nt.Wd.lab{k}], Me9.heap(h1)), RfQ0.Runs(Dp9.own(own9), x, n, set, Me9.Locals(t, k, h1), Me9.heap(h1)), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.call(), Me9.Locals(t, k, h1), Me9.Self(h1)),
        Sr0.run.let(Dp9.own(own9), n, Rt.Reg(Nt.Reg.hp()), set, [t, Nt.Wd.lab{k}], Ow.state(Dp9.own(own9), m0, r, g), Ss.Fix.fs(x), Nt.Wd.adr{Gc.Regs.hp(r)}, RnQ0.reg.hp(Dp9.own(own9), m0, r, g, [t, Nt.Wd.lab{k}])),
        (%Me9.self.eq(h1) : {RfQ0.Runs(Dp9.own(own9), x, n, set, Me9.Locals(t, k, h1), _) == RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.call(), Me9.Locals(t, k, h1), Me9.Self(h1)) : Nt.Res}; hp.back(own9, x, fine, h1, live0, n, m0, Gc.Regs.hp(r), Me9.Strict.call(), Me9.Locals(t, k, h1), {==})))

def lab.says(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})),
  +hw: SsQ.Here.holds(Dp9.own(own9), Me9.heap(h), Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b0}), t)) -> Me0.Says(own9, h, Fl.Norm.of(k, Ds.Strict.fields(15n, b0)), 1n+Rf.Bound(x, 15n), n, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.open(), [t, Nt.Wd.lab{k}], Me9.heap(h))):
  +ls = Me9.Locals(t, k, h)
  Me0.says.eq(own9, h, Fl.Norm.of(k, Ds.Strict.fields(15n, b0)), 1n+Rf.Bound(x, 15n), n, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.open(), [t, Nt.Wd.lab{k}], Me9.heap(h)), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.call(), ls, Me9.Self(h)), open.run(own9, x, fine, h, live0, n, k, t),
    rest.says(own9, x, fine, h, live0, n, k, t, b0, tb, gb,
      ShQ0.load(Dp9.own(own9), x, fine, Me9.Self(h), Me0.self.live(own9, x, h, live0), Nt.Cell.pair{Bk.Quan.Q1{}}, {==}, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b0}), Re.Pair.trees(Re.Tree.of(Fl.Val.lab{k}), Re.Tree.of(b0)), t, Me0.self.holds(own9, h, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b0}), t, hw), 1n, Re.Tree.of(b0), {==}, Sp.tree.value(b0), Rt.L(0n), ls, RkQ0.exp.loc(Dp9.own(own9), Me9.Self(h), 0n, ls, t, {==}))))

def first.no(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +w: Nt.Wd, +v: Nt.Wd, no: {Nt.Test.run(Nt.Test.is_lab{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Me0.Says(own9, h, Fl.Val.odd{Rf.Unit.name()}, 1n+Rf.Bound(x, 15n), n, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], Me9.heap(h))):
  +c = Me9.heap(h)
  Me0.odd.says(own9, x, h, live0, 1n+Rf.Bound(x, 15n), n, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], c), Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.no(), [w, v], c), Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, SsQ.Here.state(Dp9.own(own9), c)},
    loc.if(own9, x, n, False{}, Nt.Test.is_lab{}, 1n, Me9.Strict.open(), Me9.Strict.no(), [w, v], v, c, {==}, no), no.run(own9, x, n, [w, v], c)))

def first.says(+own9: Dp9.Deep(), a0: Fl.Val, +i: Sv.Ad, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +t: Nt.Wd, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +hw: SsQ.Here.holds(Dp9.own(own9), Me9.heap(h), Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), t)) ->
  Me0.Says(own9, h, Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), 1n+Rf.Bound(x, 15n), n, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [t, Sv.Val.word(a0, i)], Me9.heap(h))):
  match a0:
    case Fl.Val.lab{+k}:
      +ls = {[t, Nt.Wd.lab{k}] : List<&2, Nt.Wd>}
      Me0.says.eq(own9, h, Fl.Norm.of(k, Ds.Strict.fields(15n, b0)), 1n+Rf.Bound(x, 15n), n, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), ls, Me9.heap(h)), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.open(), ls, Me9.heap(h)), loc.if(own9, x, n, True{}, Nt.Test.is_lab{}, 1n, Me9.Strict.open(), Me9.Strict.no(), ls, Nt.Wd.lab{k}, Me9.heap(h), {==}, {==}),
        lab.says(own9, x, fine, h, live0, n, k, t, b0, tb, gb, hw))
    case Fl.Val.rfl{}:
      first.no(own9, x, h, live0, n, t, Sv.Val.word(Fl.Val.rfl{}, i), Sv.test.label(Fl.Val.rfl{}, i, Nt.Wd.none{}, ta))
    case Fl.Val.opq{}:
      first.no(own9, x, h, live0, n, t, Sv.Val.word(Fl.Val.opq{}, i), Sv.test.label(Fl.Val.opq{}, i, Nt.Wd.none{}, ta))
    case Fl.Val.tup{+q2, +c1, +c2}:
      first.no(own9, x, h, live0, n, t, Sv.Val.word(Fl.Val.tup{q2, c1, c2}, i), Sv.test.label(Fl.Val.tup{q2, c1, c2}, i, Nt.Wd.none{}, ta))
    case Fl.Val.ctor{+k0, +vs0}:
      first.no(own9, x, h, live0, n, t, Sv.Val.word(Fl.Val.ctor{k0, vs0}, i), Sv.test.label(Fl.Val.ctor{k0, vs0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.nat{+n0}:
      first.no(own9, x, h, live0, n, t, Sv.Val.word(Fl.Val.nat{n0}, i), Sv.test.label(Fl.Val.nat{n0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.u32{+u0}:
      first.no(own9, x, h, live0, n, t, Sv.Val.word(Fl.Val.u32{u0}, i), Sv.test.label(Fl.Val.u32{u0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.word{+n0, +w0}:
      first.no(own9, x, h, live0, n, t, Sv.Val.word(Fl.Val.word{n0, w0}, i), Sv.test.label(Fl.Val.word{n0, w0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.odd{+k0}:
      first.no(own9, x, h, live0, n, t, Sv.Val.word(Fl.Val.odd{k0}, i), Sv.test.label(Fl.Val.odd{k0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.fun{+f0, +vs0}:
      first.no(own9, x, h, live0, n, t, Sv.Val.word(Fl.Val.fun{f0, vs0}, i), Sv.test.label(Fl.Val.fun{f0, vs0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.exp{+f0, +vs0}:
      first.no(own9, x, h, live0, n, t, Sv.Val.word(Fl.Val.exp{f0, vs0}, i), Sv.test.label(Fl.Val.exp{f0, vs0}, i, Nt.Wd.none{}, ta))
    case Fl.Val.nil{}:
      first.no(own9, x, h, live0, n, t, Sv.Val.word(Fl.Val.nil{}, i), Sv.test.label(Fl.Val.nil{}, i, Nt.Wd.none{}, ta))
    case Fl.Val.con{+c1, +c2}:
      first.no(own9, x, h, live0, n, t, Sv.Val.word(Fl.Val.con{c1, c2}, i), Sv.test.label(Fl.Val.con{c1, c2}, i, Nt.Wd.none{}, ta))

def tup.says(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +j: Sv.Ad, +a0: Fl.Val, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +hw: SsQ.Here.holds(Dp9.own(own9), Me9.heap(h), Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j)),
  o: Hp.Ex(Nt.Wd, v => Gc.And({Gv9.State.exp(Dp9.own(own9), SsQ.Here.state(Dp9.own(own9), Me9.heap(h)), Nt.Exp.load{Rt.L(0n), 0n}, [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j)]) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(Dp9.own(own9), Me9.heap(h), Re.Tree.of(a0), v)))) ->
  Me0.Says(own9, h, Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), Ss.Helper.steps(x), n, Strict(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j), Me9.heap(h))):
  (+v, (ld, +hv)) = o
  +w = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j)
  +z = Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0})
  +c = Me9.heap(h)
  Me0.steps.most(own9, x, h, z, n, Strict(own9, x, n, w, c), Me0.says.eq(own9, h, z, 1n+Rf.Bound(x, 15n), n, Strict(own9, x, n, w, c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], c), pair.run(own9, x, n, w, c, v, {==}, ld),
    RfQ.by.word(Dp9.own(own9), a0, v, c, u => Me0.Says(own9, h, z, 1n+Rf.Bound(x, 15n), n, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, u], c)), SvQ.tree.word(Dp9.own(own9), Re.Tree.of(a0), c, v, Sp.tree.value(a0), hv), hv, +i => +hi => first.says(own9, a0, i, x, fine, h, live0, n, w, b0, ta, tb, gb, hw))))

def none.says(+own9: Dp9.Deep(), +b: Bool, +x: Ss.Fix, +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +w: Nt.Wd, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t2: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  Me0.Says(own9, h, Fl.Val.odd{Rf.Unit.name()}, Ss.Helper.steps(x), n, Strict(own9, x, n, w, Me9.heap(h))):
  Me0.odd.says(own9, x, h, live0, Ss.Helper.steps(x), n, Strict(own9, x, n, w, Me9.heap(h)), none.run(own9, b, x, n, w, Me9.heap(h), t1, t2))

def value.says(+own9: Dp9.Deep(), v: Fl.Val, +j: Sv.Ad, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +hw: SsQ.Here.holds(Dp9.own(own9), Me9.heap(h), Re.Tree.of(v), Sv.Val.word(v, j))) ->
  Me0.Says(own9, h, Ds.Val.strict(v), Ss.Helper.steps(x), n, Strict(own9, x, n, Sv.Val.word(v, j), Me9.heap(h))):
  match v:
    case Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
      +w = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j)
      tup.says(own9, x, fine, h, live0, n, j, a0, b0, Rf.tup.a(a0, b0, good), Rf.tup.b(a0, b0, good), Rf.tup.gb(a0, b0, good), hw,
        ShQ0.load(Dp9.own(own9), x, fine, Me9.heap(h), Me0.ok.live(own9, x, h, live0), Nt.Cell.pair{Bk.Quan.Q1{}}, {==}, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), Re.Pair.trees(Re.Tree.of(a0), Re.Tree.of(b0)), w, hw, 0n, Re.Tree.of(a0), {==}, Sp.tree.value(a0), Rt.L(0n), [w], RkQ0.exp.loc(Dp9.own(own9), Me9.heap(h), 0n, [w], w, {==})))
    case Fl.Val.tup{Bk.Quan.Q2{}, +a0, +b0}:
      none.says(own9, True{}, x, h, live0, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, a0, b0}, j), {==}, {==})
    case Fl.Val.tup{Bk.Quan.Q0{}, +a0, +b0}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, a0, b0}, j), {==}, {==})
    case Fl.Val.lab{+k0}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.lab{k0}, j), {==}, {==})
    case Fl.Val.rfl{}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.rfl{}, j), Rf.quan.no(Fl.Val.rfl{}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.rfl{}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.opq{}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.opq{}, j), Rf.quan.no(Fl.Val.opq{}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.opq{}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.ctor{+k0, +vs0}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.ctor{k0, vs0}, j), Rf.quan.no(Fl.Val.ctor{k0, vs0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.ctor{k0, vs0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.nat{+n0}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.nat{n0}, j), Rf.quan.no(Fl.Val.nat{n0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.nat{n0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.u32{+u0}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.u32{u0}, j), Rf.quan.no(Fl.Val.u32{u0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.u32{u0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.word{+n0, +w0}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.word{n0, w0}, j), Rf.quan.no(Fl.Val.word{n0, w0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.word{n0, w0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.odd{+k0}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.odd{k0}, j), Rf.quan.no(Fl.Val.odd{k0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.odd{k0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.fun{+f0, +vs0}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.fun{f0, vs0}, j), Rf.quan.no(Fl.Val.fun{f0, vs0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.fun{f0, vs0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.exp{+f0, +vs0}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.exp{f0, vs0}, j), Rf.quan.no(Fl.Val.exp{f0, vs0}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.exp{f0, vs0}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.nil{}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.nil{}, j), Rf.quan.no(Fl.Val.nil{}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.nil{}, Bk.Quan.Q2{}, j, term, {==}))
    case Fl.Val.con{+c1, +c2}:
      none.says(own9, False{}, x, h, live0, n, Sv.Val.word(Fl.Val.con{c1, c2}, j), Rf.quan.no(Fl.Val.con{c1, c2}, Bk.Quan.Q1{}, j, term, {==}), Rf.quan.no(Fl.Val.con{c1, c2}, Bk.Quan.Q2{}, j, term, {==}))

def strict.apart(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}, +w: Nt.Wd,
  +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat) ->
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.strict(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.strict(), [w], h) == Nt.Res.ret{Sv.Val.cell(Ds.Val.strict(v), Rt.Strict.fields(), False{}), SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m))} : Nt.Res},
      Gc.And(DsN.Here.keeps(own9, h, m, a, k), DsN.Here.fields(own9, h, Ds.Val.strict(v), m, Rt.Strict.fields()))))):
  RfQ.by.word(Dp9.own(own9), v, w, h, w0 => Me0.Says(own9, Sf.Given{h, a, k}, Ds.Val.strict(v), Ss.Helper.steps(x), n, Strict(own9, x, n, w0, h)), SvQ.tree.word(Dp9.own(own9), Re.Tree.of(v), h, w, Sp.tree.value(v), holds), holds,
    +j => +hj => value.says(own9, v, j, x, fine, Sf.Given{h, a, k}, (live, (spare, past)), n, term, good, hj))

def DsN0.strict(own9, x, fine, h, live, spare, v, term, good, other, w, holds, a, past, k, n):
  strict.apart(own9, x, fine, h, live, spare, v, term, good, other, w, holds, a, k, Ds.past.apart(h, a, k, past), n)
