# strict.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ./rt_fields.bend as RfQ
import ../strict.bend as Me9
import ../rt_kit.bend as Rk
import ./rt_kit.bend as RkQ
import ../../impl.bend as Sl
import ../sim_run.bend as Sr
import ../rt_fields.bend as Rf
import ../../../../Book/impl.bend as Bk
import ./own_done_spec.bend as DsN
import ../done_spec.bend as Ds
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../strict_fields.bend as Sf
import ../sim_val.bend as Sv
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Flow/impl.bend as Fl
import ./own_sim_heap.bend as ShN
import ./own_strict_fields.bend as SfN
import ./sim_heap.bend as ShQ
import ../../../Runtime/proofs/gc_fits.bend as Ft
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_ops.bend as O
import ../rt_norm.bend as Rn
import ../../../../Shared/proofs/nums.bend as Nu
import ../rel.bend as Re
import ./sim_val.bend as SvQ
import ../sim_pt.bend as Sp
import ./rt_norm.bend as RnQ
import ../../../Runtime/proofs/gc_layout.bend as Y

def Strict(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Here) -> Nt.Res:
  SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.strict(), [w], c)

def strict.start(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Here) -> {Strict(own9, x, n, w, c) == RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.strict()}, 1n, Me9.Strict.code(), [w], SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Me9.strict.found(x), {==})

def loc.if(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +i: Nat, +e: Nt.Ins, +f: Nt.Ins, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +c: Ss.Here, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {RfQ.Runs(Dp9.own(own9), x, n, Rt.If1(o, Rt.L(i), e, f), ls, c) == RfQ.Runs(Dp9.own(own9), x, n, Sr.Pick(b, e, f), ls, c) : Nt.Res}:
  Sr.run.if(n, b, o, Rt.L(i), Sl.Exp.any(), e, f, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ.test.one(Dp9.own(own9), c, o, Rt.L(i), ls, w, b, RkQ.exp.loc(Dp9.own(own9), c, i, ls, w, g), t))

def no.run(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> {RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.no(), ls, c) == Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.odd{Rf.Unit.name()}}, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nt.Wd.odd{Rf.Unit.name()}, RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.odd{Rf.Unit.name()}, ls))

def none.run(+own9: Dp9.Deep(), b: Bool, +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Here, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t2: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Strict(own9, x, n, w, c) == Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  match b:
    case True{}:
      +e = {Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}
      Equal.trans(Nt.Res, Strict(own9, x, n, w, c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c), e, strict.start(own9, x, n, w, c),
        Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.two(), [w], c), e, loc.if(own9, x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, 0n, Me9.Strict.lab(), Me9.Strict.two(), [w], w, c, {==}, t1),
          Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.two(), [w], c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.live(), [w], c), e, loc.if(own9, x, n, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, 0n, Me9.Strict.live(), Me9.Strict.no(), [w], w, c, {==}, t2),
            Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.live(), [w], c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.no(), [w], c), e,
              Sr.run.if(n, False{}, Nt.Test.eq{}, Rt.N(1n), Rt.N(0n), Me9.Strict.lab(), Me9.Strict.no(), [w], SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ.test.two(Dp9.own(own9), c, Nt.Test.eq{}, Rt.N(1n), Rt.N(0n), [w], Nt.Wd.num{1n}, Nt.Wd.num{0n}, Some{False{}}, RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.num{1n}, [w]), RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.num{0n}, [w]), {==})),
              no.run(own9, x, n, [w], c)))))
    case False{}:
      +e = {Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}
      Equal.trans(Nt.Res, Strict(own9, x, n, w, c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c), e, strict.start(own9, x, n, w, c),
        Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.two(), [w], c), e, loc.if(own9, x, n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, 0n, Me9.Strict.lab(), Me9.Strict.two(), [w], w, c, {==}, t1),
          Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.two(), [w], c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.no(), [w], c), e, loc.if(own9, x, n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, 0n, Me9.Strict.live(), Me9.Strict.no(), [w], w, c, {==}, t2), no.run(own9, x, n, [w], c))))

def pair.run(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +c: Ss.Here, +v: Nt.Wd, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, ld: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), Nt.Exp.load{Rt.L(0n), 0n}, [w]) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Strict(own9, x, n, w, c) == RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], c) : Nt.Res}:
  Equal.trans(Nt.Res, Strict(own9, x, n, w, c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], c), strict.start(own9, x, n, w, c),
    Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.code(), [w], c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.lab(), [w], c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], c), loc.if(own9, x, n, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, 0n, Me9.Strict.lab(), Me9.Strict.two(), [w], w, c, {==}, t1),
      Sr.run.let(n, Nt.Exp.load{Rt.L(0n), 0n}, Me9.Strict.rest(), [w], SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), v, ld)))

def Gives(+own9: Dp9.Deep(), h: Sf.Given, +z: Fl.Val, +r: Nt.Res) -> Data:
  match h:
    case Sf.Given{+h0, +a, +k}:
      Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({r == Nt.Res.ret{Sv.Val.cell(z, Rt.Strict.fields(), False{}), SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h0, m))} : Nt.Res}, Gc.And(DsN.Here.keeps(own9, h0, m, a, k), DsN.Here.fields(own9, h0, z, m, Rt.Strict.fields()))))

def odd.gives(+own9: Dp9.Deep(), x: Ss.Fix, h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +a: Nat, +k: Nat, +r: Nt.Res, e: {r == Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, SsQ.Here.state(Dp9.own(own9), h)} : Nt.Res}) -> Gives(own9, Sf.Given{h, a, k}, Fl.Val.odd{Rf.Unit.name()}, r):
  match h:
    case Ss.Here{+m0, +r0, +g, +new, +old}:
      (m0, (e, ((Ow.keeps.refl(Dp9.own(own9), m0, new, old), ({==}, ShN.flats.top(own9, x, m0, r0, g, new, old, live))), Unit{})))

def hp.fits(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), h: Sf.Given, live0: SfN.Ok(own9, x, h)) -> {Nt.Nat.fits(Sf.Here.top(h)) == True{} : Bool}:
  match x fine h live0:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, _, _} Tuple{+lv, Tuple{+spare, _}}:
      +live = ShQ.live.out(Dp9.own(own9), y, q, max, st, ps, m0, r, g, new, old, lv)
      +hp = Gc.Regs.hp(r)
      +end = Ow.Top(g)
      Ft.below(hp, end, Ow.cap.of(g, end, Ow.engine(Dp9.own(own9), y, q, max, r, g, new, old, live), Ow.pages(g)),
        K.le.trans(hp, Hp.Regs.most(y, r), end, Sf.past.of(hp, Hp.Regs.most(y, r), spare), L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ow.top.of(Dp9.own(own9), y, layout, q, max, r, g, new, old, live))))

def set.back(+own9: Dp9.Deep(), h: Sf.Given, +m: List<&2, Nt.Wd>, +e: Nat) -> {Nt.State.set(SsQ.Here.state(Dp9.own(own9), Sf.At(h, m, e)), Nt.Reg.hp(), Nt.Wd.adr{Sf.Here.top(h)}) == SsQ.Here.state(Dp9.own(own9), Sf.At(h, m, Sf.Here.top(h))) : Nt.State}:
  match h:
    case Sf.Given{Ss.Here{_, +r, +g, _, _}, _, _}:
      %Rk.at.twice(r, e, Gc.Regs.hp(r)) : {Nt.State.set(Ow.state(Dp9.own(own9), m, Hp.Regs.at(r, e), g), Nt.Reg.hp(), Nt.Wd.adr{Gc.Regs.hp(r)}) == Ow.state(Dp9.own(own9), m, _, g) : Nt.State}
      Ow.set.hp(Dp9.own(own9), m, Hp.Regs.at(r, e), g, Gc.Regs.hp(r))

def hp.back(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +m: List<&2, Nt.Wd>, +e: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, has: {Nt.Wds.get(ls, 2n) == Some{Nt.Wd.adr{Sf.Here.top(h)}} : Maybe<&2, Nt.Wd>}) ->
  {RfQ.Runs(Dp9.own(own9), x, n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), d}, ls, Sf.At(h, m, e)) == RfQ.Runs(Dp9.own(own9), x, n, d, ls, Sf.At(h, m, Sf.Here.top(h))) : Nt.Res}:
  +c = Sf.At(h, m, e)
  +hp = Sf.Here.top(h)
  %set.back(own9, h, m, e) : {RfQ.Runs(Dp9.own(own9), x, n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), d}, ls, Sf.At(h, m, e)) == Nt.Ins.run(n, d, ls, _, Ss.Fix.fs(x)) : Nt.Res}
  Rk.run.set(n, Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), d, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nt.Wd.adr{hp},
    RkQ.exp.op(Dp9.own(own9), c, Nt.Op.plus{}, Rt.L(2n), Rt.N(0n), ls, Nt.Wd.adr{hp}, Nt.Wd.num{0n}, Some{Nt.Wd.adr{hp}}, RkQ.exp.loc(Dp9.own(own9), c, 2n, ls, Nt.Wd.adr{hp}, has), RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.num{0n}, ls), O.plus(hp, 0n, hp.fits(own9, x, fine, h, live0))))

def ret.back(+own9: Dp9.Deep(), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +c: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>) ->
  {Nt.Res.ret{Rf.Pack.of(c, k, Sf.Place()), Ow.state(Dp9.own(own9), m, Hp.Regs.at(r, Gc.Regs.hp(r)), g)} == Nt.Res.ret{Sv.Val.cell(Fl.Norm.of(k, c), Rt.Strict.fields(), False{}), Ow.state(Dp9.own(own9), m, r, g)} : Nt.Res}:
  %Me9.pack.of(c, k, Sf.Place()) : {Nt.Res.ret{Rf.Pack.of(c, k, Sf.Place()), Ow.state(Dp9.own(own9), m, Hp.Regs.at(r, Gc.Regs.hp(r)), g)} == Nt.Res.ret{_, Ow.state(Dp9.own(own9), m, r, g)} : Nt.Res}
  %Rn.at.self(r) : {Nt.Res.ret{Rf.Pack.of(c, k, Sf.Place()), Ow.state(Dp9.own(own9), m, Hp.Regs.at(r, Gc.Regs.hp(r)), g)} == Nt.Res.ret{Rf.Pack.of(c, k, Sf.Place()), Ow.state(Dp9.own(own9), m, _, g)} : Nt.Res}
  {==}

def pack.gives(+own9: Dp9.Deep(), x: Ss.Fix, h: Sf.Given, c: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, -e: Nat, +r1: Nt.Res, eq: {r1 == Nt.Res.ret{Rf.Pack.of(c, k, Sf.Place()), SsQ.Here.state(Dp9.own(own9), Sf.At(h, m, Sf.Here.top(h)))} : Nt.Res}, says: SfN.Pack.says(own9, x, h, c, m, e)) -> Gives(own9, h, Fl.Norm.of(k, c), r1):
  match h c says:
    case Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +j} Some{+vs} Tuple{Tuple{lv, Tuple{Tuple{keep, same}, hl}}, _}:
      (m, (Equal.trans(Nt.Res, r1, Nt.Res.ret{Rf.Pack.of(Some{vs}, k, Sf.Place()), Ow.state(Dp9.own(own9), m, Hp.Regs.at(r, Gc.Regs.hp(r)), g)}, Nt.Res.ret{Sv.Val.cell(Fl.Norm.of(k, Some{vs}), Rt.Strict.fields(), False{}), Ow.state(Dp9.own(own9), m, r, g)}, eq, ret.back(own9, m, r, g, Some{vs}, k)), ((keep, (same, ShN.flats.top(own9, x, m, Hp.Regs.at(r, e), g, new, old, lv))), hl)))
    case Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +j} None{} Tuple{lv, Tuple{Tuple{keep, same}, _}}:
      (m, (Equal.trans(Nt.Res, r1, Nt.Res.ret{Rf.Pack.of(None{}, k, Sf.Place()), Ow.state(Dp9.own(own9), m, Hp.Regs.at(r, Gc.Regs.hp(r)), g)}, Nt.Res.ret{Sv.Val.cell(Fl.Norm.of(k, None{}), Rt.Strict.fields(), False{}), Ow.state(Dp9.own(own9), m, r, g)}, eq, ret.back(own9, m, r, g, None{}, k)), ((keep, (same, ShN.flats.top(own9, x, m, Hp.Regs.at(r, e), g, new, old, lv))), Unit{})))

def Says(+own9: Dp9.Deep(), +h: Sf.Given, +z: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Gives(own9, h, z, r))

def says.eq(+own9: Dp9.Deep(), -h: Sf.Given, -z: Fl.Val, -b: Nat, -n: Nat, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Says(own9, h, z, b, n, q)) -> Says(own9, h, z, b, n, r):
  %Equal.sym(Nt.Res, r, q, e) : Says(own9, h, z, b, n, _)
  g

def after.says(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +c: Maybe<&2, Fl.Val>, +r1: Nt.Res, p: SfN.Packed(own9, x, h, k, c, Rf.Bound(x, 15n), n, r1)) -> Says(own9, h, Fl.Norm.of(k, c), 1n+Rf.Bound(x, 15n), 1n+n, Me9.After(x, 1n+n, Me9.Locals(t, k, h), r1)):
  match p:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Says(own9, h, Fl.Norm.of(k, c), 1n+Rf.Bound(x, 15n), 1n+n, Me9.After(x, 1n+n, Me9.Locals(t, k, h), _))
      Inl{({==}, lt)}
    case Inr{Tuple{+m, Tuple{+e2, Tuple{+e, says}}}}:
      +w = Rf.Pack.of(c, k, Sf.Place())
      +ls = {[t, Nt.Wd.lab{k}, Nt.Wd.adr{Sf.Here.top(h)}, w] : List<&2, Nt.Wd>}
      +c2 = Sf.At(h, m, Sf.Here.top(h))
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), Sf.At(h, m, e2))}, e) : Says(own9, h, Fl.Norm.of(k, c), 1n+Rf.Bound(x, 15n), 1n+n, Me9.After(x, 1n+n, Me9.Locals(t, k, h), _))
      Inr{pack.gives(own9, x, h, c, k, m, e2, RfQ.Runs(Dp9.own(own9), x, 1n+n, Me9.Strict.last(), ls, Sf.At(h, m, e2)),
        Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, 1n+n, Me9.Strict.last(), ls, Sf.At(h, m, e2)), RfQ.Runs(Dp9.own(own9), x, 1n+n, Nt.Ins.ret{Rt.L(3n)}, ls, c2), Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), c2)}, hp.back(own9, x, fine, h, live0, 1n+n, m, e2, Nt.Ins.ret{Rt.L(3n)}, ls, {==}),
          Sr.run.ret(1n+n, Rt.L(3n), ls, SsQ.Here.state(Dp9.own(own9), c2), Ss.Fix.fs(x), w, RkQ.exp.loc(Dp9.own(own9), c2, 3n, ls, w, {==}))), says)}

def call.exps(+own9: Dp9.Deep(), +c: Ss.Here, +t: Nt.Wd, +k: List<&2, Word(8n)>, +h: Sf.Given, +t2: Nt.Wd, el: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), Nt.Exp.load{Rt.L(0n), 1n}, Me9.Locals(t, k, h)) == Some{t2} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(SsQ.Here.state(Dp9.own(own9), c), Me9.Strict.words(), Me9.Locals(t, k, h)) == Some{Sf.Args(t2, Sf.Place(), 0n, k, True{})} : Maybe<&2, List<&2, Nt.Wd>>}:
  +ls = Me9.Locals(t, k, h)
  +a = {Nt.Wd.adr{Sf.Place()} : Nt.Wd}
  +e6 = RkQ.exps.con(Dp9.own(own9), c, Rt.N(1n), Nil{}, ls, Nt.Wd.num{1n}, Nil{}, RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.num{1n}, ls), RkQ.exps.nil(Dp9.own(own9), c, ls))
  +e5 = RkQ.exps.con(Dp9.own(own9), c, Rt.N(1n), [Rt.N(1n)], ls, Nt.Wd.num{1n}, [Nt.Wd.num{1n}], RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.num{1n}, ls), e6)
  +e4 = RkQ.exps.con(Dp9.own(own9), c, Rt.L(1n), [Rt.N(1n), Rt.N(1n)], ls, Nt.Wd.lab{k}, [Nt.Wd.num{1n}, Nt.Wd.num{1n}], RkQ.exp.loc(Dp9.own(own9), c, 1n, ls, Nt.Wd.lab{k}, {==}), e5)
  +e3 = RkQ.exps.con(Dp9.own(own9), c, Rt.N(0n), [Rt.L(1n), Rt.N(1n), Rt.N(1n)], ls, Nt.Wd.num{0n}, [Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{1n}], RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.num{0n}, ls), e4)
  +e2 = RkQ.exps.con(Dp9.own(own9), c, Rt.A(Sf.Place()), [Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(1n)], ls, a, [Nt.Wd.num{0n}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{1n}], RkQ.exp.imm(Dp9.own(own9), c, a, ls), e3)
  RkQ.exps.con(Dp9.own(own9), c, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.A(Sf.Place()), Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(1n)], ls, t2, [a, Nt.Wd.num{0n}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{1n}], el, e2)

def call.says(+own9: Dp9.Deep(), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +c: Ss.Here, +k: List<&2, Word(8n)>, +t: Nt.Wd, +t2: Nt.Wd, +z: Maybe<&2, Fl.Val>, +el: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), c), Nt.Exp.load{Rt.L(0n), 1n}, Me9.Locals(t, k, h)) == Some{t2} : Maybe<&2, Nt.Wd>},
  p: @+q: Nat -> SfN.Packed(own9, x, h, k, z, Rf.Bound(x, 15n), q, SfN.Fields(own9, x, q, t2, Sf.Place(), 0n, k, True{}, c))) -> Says(own9, h, Fl.Norm.of(k, z), 1n+Rf.Bound(x, 15n), n, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.call(), Me9.Locals(t, k, h), c)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+q):
      +r1 = SfN.Fields(own9, x, q, t2, Sf.Place(), 0n, k, True{}, c)
      says.eq(own9, h, Fl.Norm.of(k, z), 1n+Rf.Bound(x, 15n), 1n+q, RfQ.Runs(Dp9.own(own9), x, 1n+q, Me9.Strict.call(), Me9.Locals(t, k, h), c), Me9.After(x, 1n+q, Me9.Locals(t, k, h), r1),
        Sr.run.call(q, Rt.Rt.fields(), Me9.Strict.words(), Me9.Strict.last(), Me9.Locals(t, k, h), SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Sf.Args(t2, Sf.Place(), 0n, k, True{}), r1, call.exps(own9, c, t, k, h, t2, el), {==}), after.says(own9, x, fine, h, live0, q, k, t, z, r1, p(q)))

def ok.live(+own9: Dp9.Deep(), -x: Ss.Fix, h: Sf.Given, live0: SfN.Ok(own9, x, h)) -> SsQ.Here.live(Dp9.own(own9), x, Me9.heap(h)):
  match h live0:
    case Sf.Given{_, _, _} Tuple{lv, _}:
      lv

def self.live(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Sf.Given, live0: SfN.Ok(own9, x, h)) -> SsQ.Here.live(Dp9.own(own9), x, Me9.Self(h)):
  %Equal.sym(Ss.Here, Me9.Self(h), Me9.heap(h), Me9.self.eq(h)) : SsQ.Here.live(Dp9.own(own9), x, _)
  ok.live(own9, x, h, live0)

def self.holds(+own9: Dp9.Deep(), +h: Sf.Given, +z: Gc.Tree, +w: Nt.Wd, hw: SsQ.Here.holds(Dp9.own(own9), Me9.heap(h), z, w)) -> SsQ.Here.holds(Dp9.own(own9), Me9.Self(h), z, w):
  %Equal.sym(Ss.Here, Me9.Self(h), Me9.heap(h), Me9.self.eq(h)) : SsQ.Here.holds(Dp9.own(own9), _, z, w)
  hw

def top.low(+own9: Dp9.Deep(), +x: Ss.Fix, fine: SsQ.Fix.fine(Dp9.own(own9), x), h: Sf.Given, live0: SfN.Ok(own9, x, h)) -> Gc.Le(Nu.n24(), Sf.Here.top(h)):
  match x fine h live0:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, _, _} Tuple{lv, _}:
      Dp9.low(own9, y, layout, q, max, r, g, new, old, ShQ.live.out(Dp9.own(own9), y, q, max, st, ps, m0, r, g, new, old, lv))

def fields.start(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +k: List<&2, Word(8n)>, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +j: Sv.Ad, +hj: SsQ.Here.holds(Dp9.own(own9), Me9.Self(h), Re.Tree.of(b0), Sv.Val.word(b0, j))) ->
  SfN.Packed(own9, x, h, k, Ds.Strict.fields(15n, b0), Rf.Bound(x, 15n), n, SfN.Fields(own9, x, n, Sv.Val.word(b0, j), Sf.Place(), 0n, k, True{}, Me9.Self(h))):
  match h:
    case Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +i}:
      +h1 = {Sf.Given{Ss.Here{m0, r, g, new, old}, a, i} : Sf.Given}
      +fl = {(self.live(own9, x, h1, live0), ((Ow.keeps.refl(Dp9.own(own9), m0, new, old), {==}), Unit{})) : SfN.Filled(own9, x, h1, m0, Gc.Regs.hp(r), Fl.Val.nil{})}
      %Rn.total.nil(Ds.Strict.fields(15n, b0)) : SfN.Packed(own9, x, h1, k, _, Rf.Bound(x, 15n), n, SfN.Fields(own9, x, n, Sv.Val.word(b0, j), Sf.Place(), 0n, k, True{}, Me9.Self(h1)))
      SfN.fields.at(own9, 15n, b0, j, n, x, fine, h1, live0, top.low(own9, x, fine, h1, live0), k, m0, Fl.Val.nil{}, {==}, fl, {==}, tb, gb, hj)

def rest.says(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})),
  o: Hp.Ex(Nt.Wd, y1 => Gc.And({Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.Self(h)), Nt.Exp.load{Rt.L(0n), 1n}, Me9.Locals(t, k, h)) == Some{y1} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(Dp9.own(own9), Me9.Self(h), Re.Tree.of(b0), y1)))) -> Says(own9, h, Fl.Norm.of(k, Ds.Strict.fields(15n, b0)), 1n+Rf.Bound(x, 15n), n, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.call(), Me9.Locals(t, k, h), Me9.Self(h))):
  (+t2, (el, +h2)) = o
  call.says(own9, n, x, fine, h, live0, Me9.Self(h), k, t, t2, Ds.Strict.fields(15n, b0), el, +q => RfQ.by.word(Dp9.own(own9), b0, t2, Me9.Self(h), w => SfN.Packed(own9, x, h, k, Ds.Strict.fields(15n, b0), Rf.Bound(x, 15n), q, SfN.Fields(own9, x, q, w, Sf.Place(), 0n, k, True{}, Me9.Self(h))), SvQ.tree.word(Dp9.own(own9), Re.Tree.of(b0), Me9.Self(h), t2, Sp.tree.value(b0), h2), h2,
    +j => +hj => fields.start(own9, x, fine, h, live0, q, k, b0, tb, gb, j, hj)))

def open.run(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd) -> {RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.open(), [t, Nt.Wd.lab{k}], Me9.heap(h)) == RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.call(), Me9.Locals(t, k, h), Me9.Self(h)) : Nt.Res}:
  match h:
    case Sf.Given{Ss.Here{+m0, +r, +g, +new, +old}, +a, +i}:
      +h1 = {Sf.Given{Ss.Here{m0, r, g, new, old}, a, i} : Sf.Given}
      +set = {Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(0n)), Me9.Strict.call()} : Nt.Ins}
      Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.open(), [t, Nt.Wd.lab{k}], Me9.heap(h1)), RfQ.Runs(Dp9.own(own9), x, n, set, Me9.Locals(t, k, h1), Me9.heap(h1)), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.call(), Me9.Locals(t, k, h1), Me9.Self(h1)),
        Sr.run.let(n, Rt.Reg(Nt.Reg.hp()), set, [t, Nt.Wd.lab{k}], Ow.state(Dp9.own(own9), m0, r, g), Ss.Fix.fs(x), Nt.Wd.adr{Gc.Regs.hp(r)}, RnQ.reg.hp(Dp9.own(own9), m0, r, g, [t, Nt.Wd.lab{k}])),
        (%Me9.self.eq(h1) : {RfQ.Runs(Dp9.own(own9), x, n, set, Me9.Locals(t, k, h1), _) == RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.call(), Me9.Locals(t, k, h1), Me9.Self(h1)) : Nt.Res}; hp.back(own9, x, fine, h1, live0, n, m0, Gc.Regs.hp(r), Me9.Strict.call(), Me9.Locals(t, k, h1), {==})))

def lab.says(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})),
  +hw: SsQ.Here.holds(Dp9.own(own9), Me9.heap(h), Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b0}), t)) -> Says(own9, h, Fl.Norm.of(k, Ds.Strict.fields(15n, b0)), 1n+Rf.Bound(x, 15n), n, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.open(), [t, Nt.Wd.lab{k}], Me9.heap(h))):
  +ls = Me9.Locals(t, k, h)
  says.eq(own9, h, Fl.Norm.of(k, Ds.Strict.fields(15n, b0)), 1n+Rf.Bound(x, 15n), n, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.open(), [t, Nt.Wd.lab{k}], Me9.heap(h)), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.call(), ls, Me9.Self(h)), open.run(own9, x, fine, h, live0, n, k, t),
    rest.says(own9, x, fine, h, live0, n, k, t, b0, tb, gb,
      ShQ.load(Dp9.own(own9), x, fine, Me9.Self(h), self.live(own9, x, h, live0), Nt.Cell.pair{Bk.Quan.Q1{}}, {==}, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b0}), Re.Pair.trees(Re.Tree.of(Fl.Val.lab{k}), Re.Tree.of(b0)), t, self.holds(own9, h, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, b0}), t, hw), 1n, Re.Tree.of(b0), {==}, Sp.tree.value(b0), Rt.L(0n), ls, RkQ.exp.loc(Dp9.own(own9), Me9.Self(h), 0n, ls, t, {==}))))

def odd.says(+own9: Dp9.Deep(), +x: Ss.Fix, h: Sf.Given, +live0: SfN.Ok(own9, x, h), +b: Nat, +n: Nat, +r: Nt.Res, e: {r == Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, SsQ.Here.state(Dp9.own(own9), Me9.heap(h))} : Nt.Res}) -> Says(own9, h, Fl.Val.odd{Rf.Unit.name()}, b, n, r):
  match h live0:
    case Sf.Given{+h0, +a, +k} Tuple{live, _}:
      Inr{odd.gives(own9, x, h0, live, a, k, r, e)}

def steps.most(+own9: Dp9.Deep(), +x: Ss.Fix, -h: Sf.Given, -z: Fl.Val, +n: Nat, -r: Nt.Res, g: Says(own9, h, z, 1n+Rf.Bound(x, 15n), n, r)) -> Says(own9, h, z, Ss.Helper.steps(x), n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, 1n+Rf.Bound(x, 15n), Ss.Helper.steps(x), lt, Y.le.right(Nu.n33(), Nu.n64(), Ss.Far(x), {==})))}
    case Inr{o}:
      Inr{o}

def first.no(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +w: Nt.Wd, +v: Nt.Wd, no: {Nt.Test.run(Nt.Test.is_lab{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Says(own9, h, Fl.Val.odd{Rf.Unit.name()}, 1n+Rf.Bound(x, 15n), n, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], Me9.heap(h))):
  +c = Me9.heap(h)
  odd.says(own9, x, h, live0, 1n+Rf.Bound(x, 15n), n, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], c), Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.no(), [w, v], c), Nt.Res.ret{Nt.Wd.odd{Rf.Unit.name()}, SsQ.Here.state(Dp9.own(own9), c)},
    loc.if(own9, x, n, False{}, Nt.Test.is_lab{}, 1n, Me9.Strict.open(), Me9.Strict.no(), [w, v], v, c, {==}, no), no.run(own9, x, n, [w, v], c)))

def first.says(+own9: Dp9.Deep(), a0: Fl.Val, +i: Sv.Ad, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +t: Nt.Wd, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +hw: SsQ.Here.holds(Dp9.own(own9), Me9.heap(h), Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), t)) ->
  Says(own9, h, Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), 1n+Rf.Bound(x, 15n), n, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [t, Sv.Val.word(a0, i)], Me9.heap(h))):
  match a0:
    case Fl.Val.lab{+k}:
      +ls = {[t, Nt.Wd.lab{k}] : List<&2, Nt.Wd>}
      says.eq(own9, h, Fl.Norm.of(k, Ds.Strict.fields(15n, b0)), 1n+Rf.Bound(x, 15n), n, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), ls, Me9.heap(h)), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.open(), ls, Me9.heap(h)), loc.if(own9, x, n, True{}, Nt.Test.is_lab{}, 1n, Me9.Strict.open(), Me9.Strict.no(), ls, Nt.Wd.lab{k}, Me9.heap(h), {==}, {==}),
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
  o: Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(SsQ.Here.state(Dp9.own(own9), Me9.heap(h)), Nt.Exp.load{Rt.L(0n), 0n}, [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j)]) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(Dp9.own(own9), Me9.heap(h), Re.Tree.of(a0), v)))) ->
  Says(own9, h, Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), Ss.Helper.steps(x), n, Strict(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j), Me9.heap(h))):
  (+v, (ld, +hv)) = o
  +w = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j)
  +z = Ds.Val.strict(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0})
  +c = Me9.heap(h)
  steps.most(own9, x, h, z, n, Strict(own9, x, n, w, c), says.eq(own9, h, z, 1n+Rf.Bound(x, 15n), n, Strict(own9, x, n, w, c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, v], c), pair.run(own9, x, n, w, c, v, {==}, ld),
    RfQ.by.word(Dp9.own(own9), a0, v, c, u => Says(own9, h, z, 1n+Rf.Bound(x, 15n), n, RfQ.Runs(Dp9.own(own9), x, n, Me9.Strict.rest(), [w, u], c)), SvQ.tree.word(Dp9.own(own9), Re.Tree.of(a0), c, v, Sp.tree.value(a0), hv), hv, +i => +hi => first.says(own9, a0, i, x, fine, h, live0, n, w, b0, ta, tb, gb, hw))))

def none.says(+own9: Dp9.Deep(), +b: Bool, +x: Ss.Fix, +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +w: Nt.Wd, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t2: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  Says(own9, h, Fl.Val.odd{Rf.Unit.name()}, Ss.Helper.steps(x), n, Strict(own9, x, n, w, Me9.heap(h))):
  odd.says(own9, x, h, live0, Ss.Helper.steps(x), n, Strict(own9, x, n, w, Me9.heap(h)), none.run(own9, b, x, n, w, Me9.heap(h), t1, t2))

def value.says(+own9: Dp9.Deep(), v: Fl.Val, +j: Sv.Ad, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Sf.Given, +live0: SfN.Ok(own9, x, h), +n: Nat, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +hw: SsQ.Here.holds(Dp9.own(own9), Me9.heap(h), Re.Tree.of(v), Sv.Val.word(v, j))) ->
  Says(own9, h, Ds.Val.strict(v), Ss.Helper.steps(x), n, Strict(own9, x, n, Sv.Val.word(v, j), Me9.heap(h))):
  match v:
    case Fl.Val.tup{Bk.Quan.Q1{}, +a0, +b0}:
      +w = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}, j)
      tup.says(own9, x, fine, h, live0, n, j, a0, b0, Rf.tup.a(a0, b0, good), Rf.tup.b(a0, b0, good), Rf.tup.gb(a0, b0, good), hw,
        ShQ.load(Dp9.own(own9), x, fine, Me9.heap(h), ok.live(own9, x, h, live0), Nt.Cell.pair{Bk.Quan.Q1{}}, {==}, Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, a0, b0}), Re.Pair.trees(Re.Tree.of(a0), Re.Tree.of(b0)), w, hw, 0n, Re.Tree.of(a0), {==}, Sp.tree.value(a0), Rt.L(0n), [w], RkQ.exp.loc(Dp9.own(own9), Me9.heap(h), 0n, [w], w, {==})))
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
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.strict(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.strict(), [w], h) == Nt.Res.ret{Sv.Val.cell(Ds.Val.strict(v), Rt.Strict.fields(), False{}), SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m))} : Nt.Res},
      Gc.And(DsN.Here.keeps(own9, h, m, a, k), DsN.Here.fields(own9, h, Ds.Val.strict(v), m, Rt.Strict.fields()))))):
  RfQ.by.word(Dp9.own(own9), v, w, h, w0 => Says(own9, Sf.Given{h, a, k}, Ds.Val.strict(v), Ss.Helper.steps(x), n, Strict(own9, x, n, w0, h)), SvQ.tree.word(Dp9.own(own9), Re.Tree.of(v), h, w, Sp.tree.value(v), holds), holds,
    +j => +hj => value.says(own9, v, j, x, fine, Sf.Given{h, a, k}, (live, (spare, past)), n, term, good, hj))

def DsN.strict(own9, x, fine, h, live, spare, v, term, good, other, w, holds, a, past, k, n):
  strict.apart(own9, x, fine, h, live, spare, v, term, good, other, w, holds, a, k, Ds.past.apart(h, a, k, past), n)
