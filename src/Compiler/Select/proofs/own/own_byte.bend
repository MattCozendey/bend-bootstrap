# byte.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ./sim_spec.bend as SsQ
import ./own_done_spec.bend as DsN
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../done_spec.bend as Ds
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ../../../../Shared/proofs/kit.bend as K
import ../byte.bend as Me9
import ./own_sim_heap.bend as ShN
import ./rt_fields.bend as RfQ
import ./rt_kit.bend as RkQ
import ../sim_run.bend as Sr
import ./own_ctor_open.bend as CoN
import ../../../Runtime/impl.bend as Rt
import ../../../Flow/impl.bend as Fl
import ../ctor_open.bend as Co
import ../../impl.bend as Sl
import ../../../../Program/impl.bend as Pg
import ../byte_read.bend as Rd
import ../done_read.bend as Dr
import ../rel.bend as Re
import ../rt_kit.bend as Rk
import ../../../Flow/proofs/view.bend as Fv
import ../sim_good.bend as Sg
import ../../../Flow/spec.bend as Fs
import ../turn_input.bend as Ti
import ../../../Runtime/proofs/gc_lin.bend as L
import ./sim_arm.bend as SmQ
import ../sim_val.bend as Sv
import ../sim_arm.bend as Sm
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/nums.bend as Nu

def Ends(+own9: Dp9.Deep(), +h: Ss.Here, +a: Nat, +k: Nat, +b: Nat, +n: Nat, +w: Nt.Wd, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({r == Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m))} : Nt.Res}, DsN.Here.keeps(own9, h, m, a, k))))

def ends.eq(+own9: Dp9.Deep(), -h: Ss.Here, -a: Nat, -k: Nat, -b: Nat, -n: Nat, -w: Nt.Wd, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Ends(own9, h, a, k, b, n, w, q)) -> Ends(own9, h, a, k, b, n, w, r):
  %Equal.sym(Nt.Res, r, q, e) : Ends(own9, h, a, k, b, n, w, _)
  g

def ends.word(+own9: Dp9.Deep(), -h: Ss.Here, -a: Nat, -k: Nat, -b: Nat, -n: Nat, -w: Nt.Wd, -v: Nt.Wd, -r: Nt.Res, e: {v == w : Nt.Wd}, g: Ends(own9, h, a, k, b, n, v, r)) -> Ends(own9, h, a, k, b, n, w, r):
  %e : Ends(own9, h, a, k, b, n, _, r)
  g

def ends.less(+own9: Dp9.Deep(), -h: Ss.Here, -a: Nat, -k: Nat, +b: Nat, +c: Nat, +le: Gc.Le(b, c), +n: Nat, -w: Nt.Wd, -r: Nt.Res, g: Ends(own9, h, a, k, b, n, w, r)) -> Ends(own9, h, a, k, c, n, w, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, K.lt.le.lt(n, b, c, lt, le))}
    case Inr{o}:
      Inr{o}

def ends.step(+own9: Dp9.Deep(), -h: Ss.Here, -a: Nat, -k: Nat, -b: Nat, -n: Nat, -w: Nt.Wd, -r: Nt.Res, g: Ends(own9, h, a, k, b, n, w, r)) -> Ends(own9, h, a, k, 1n+b, 1n+n, w, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, lt)}
    case Inr{o}:
      Inr{o}

def keeps.trans(+own9: Dp9.Deep(), h: Ss.Here, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +a: Nat, +k: Nat, one: DsN.Here.keeps(own9, h, m, a, k), two: DsN.Here.keeps(own9, Ds.Here.with(h, m), n, a, k)) -> DsN.Here.keeps(own9, h, n, a, k):
  match h one two:
    case Ss.Here{+m0, +r, +g, +new, +old} Tuple{ka, Tuple{wa, _}} Tuple{kb, Tuple{wb, fb}}:
      (Ow.keeps.trans(Dp9.own(own9), m0, new, old, m, new, old, n, new, old, ka, kb), (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, n, a), Hp.Mem.words(k, m, a), Hp.Mem.words(k, m0, a), wb, wa), fb))

def ends.after(+own9: Dp9.Deep(), +h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, -b: Nat, -n: Nat, +w: Nt.Wd, +r: Nt.Res, +one: DsN.Here.keeps(own9, h, m, a, k), g: Ends(own9, Ds.Here.with(h, m), a, k, b, n, w, r)) -> Ends(own9, h, a, k, b, n, w, r):
  match g:
    case Inl{o}:
      Inl{o}
    case Inr{Tuple{+m2, Tuple{e, two}}}:
      Inr{(m2, ((%Me9.with.twice(h, m, m2) : {r == Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), _)} : Nt.Res}; e : {r == Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m2))} : Nt.Res}), keeps.trans(own9, h, m, m2, a, k, one, two)))}

def with.live(+own9: Dp9.Deep(), x: Ss.Fix, h: Ss.Here, +m: List<&2, Nt.Wd>, -a: Nat, -k: Nat, keeps: DsN.Here.keeps(own9, h, m, a, k), live: SsQ.Here.live(Dp9.own(own9), x, h)) -> SsQ.Here.live(Dp9.own(own9), x, Ds.Here.with(h, m)):
  match h keeps:
    case Ss.Here{m0, r, g, new, old} Tuple{_, Tuple{_, flats}}:
      ShN.flats.in(own9, x, m0, m, r, g, new, old, live, flats)

def with.holds(+own9: Dp9.Deep(), h: Ss.Here, +m: List<&2, Nt.Wd>, -a: Nat, -k: Nat, keeps: DsN.Here.keeps(own9, h, m, a, k), +z: Gc.Tree, +w: Nt.Wd, +hw: SsQ.Here.holds(Dp9.own(own9), h, z, w)) -> SsQ.Here.holds(Dp9.own(own9), Ds.Here.with(h, m), z, w):
  match h keeps:
    case Ss.Here{+m0, +r, +g, +new, +old} Tuple{+ks, _}:
      Ow.keep(Dp9.own(own9), z, m0, new, old, m, new, old, ks, w, hw)

def no.run(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> {RfQ.Runs(Dp9.own(own9), x, n, Me9.No(), ls, c) == Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.none{}}, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nt.Wd.none{}, RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.none{}, ls))

def ret.ends(+own9: Dp9.Deep(), +h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, -b: Nat, -n: Nat, +w: Nt.Wd, +r: Nt.Res, keeps: DsN.Here.keeps(own9, h, m, a, k), e: {r == Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m))} : Nt.Res}) -> Ends(own9, h, a, k, b, n, w, r):
  Inr{(m, (e, keeps))}

def exact.if(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +l: Nat, +i: Nat, +e: Nt.Ins, +f: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here, +u: Fl.Val, +w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, +nn: {Sl.Tree.named(j) == Sl.Tree.none{} : Sl.Tree}, o: CoN.Opened(own9, c, u, w)) ->
  {RfQ.Runs(Dp9.own(own9), x, n, Rt.If.ctor(j, l, Rt.L(i), e, f), ls, c) == RfQ.Runs(Dp9.own(own9), x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), j, l), e, f), ls, c) : Nt.Res}:
  Sr.run.if(n, Co.Is.exact(Fl.Val.view(u), j, l), Nt.Test.exact{j, l}, Rt.L(i), Sl.Exp.any(), e, f, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ.test.one(Dp9.own(own9), c, Nt.Test.exact{j, l}, Rt.L(i), ls, w, Co.Is.exact(Fl.Val.view(u), j, l), RkQ.exp.loc(Dp9.own(own9), c, i, ls, w, g), CoN.open.exact(own9, u, c, w, j, l, nn, o)))

def ctor.ret(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> {RfQ.Runs(Dp9.own(own9), x, n, Rt.Ret(Nt.Wd.ctor{j}), ls, c) == Nt.Res.ret{Nt.Wd.ctor{j}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.ctor{j}}, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nt.Wd.ctor{j}, RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.ctor{j}, ls))

def bit.pick(+own9: Dp9.Deep(), b1: Bool, b2: Bool, +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +c: Ss.Here, one: {RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.test(), ls, c) == RfQ.Runs(Dp9.own(own9), x, n, Sr.Pick(b1, Rt.Ret(Nt.Wd.ctor{Me9.Bit.name(True{})}), Me9.Bit.no()), ls, c) : Nt.Res},
  two: {RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.no(), ls, c) == RfQ.Runs(Dp9.own(own9), x, n, Sr.Pick(b2, Rt.Ret(Nt.Wd.ctor{Me9.Bit.name(False{})}), Me9.No()), ls, c) : Nt.Res}) -> {RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.test(), ls, c) == Nt.Res.ret{Me9.Bit.word(Pg.Program.unbit.if(b1, b2)), SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  match b1 b2:
    case True{} _:
      Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.test(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Rt.Ret(Nt.Wd.ctor{Me9.Bit.name(True{})}), ls, c), Nt.Res.ret{Nt.Wd.ctor{Me9.Bit.name(True{})}, SsQ.Here.state(Dp9.own(own9), c)}, one, ctor.ret(own9, x, n, Me9.Bit.name(True{}), ls, c))
    case False{} True{}:
      Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.test(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.no(), ls, c), Nt.Res.ret{Nt.Wd.ctor{Me9.Bit.name(False{})}, SsQ.Here.state(Dp9.own(own9), c)}, one,
        Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.no(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Rt.Ret(Nt.Wd.ctor{Me9.Bit.name(False{})}), ls, c), Nt.Res.ret{Nt.Wd.ctor{Me9.Bit.name(False{})}, SsQ.Here.state(Dp9.own(own9), c)}, two, ctor.ret(own9, x, n, Me9.Bit.name(False{}), ls, c)))
    case False{} False{}:
      Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.test(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.no(), ls, c), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)}, one,
        Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.no(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Me9.No(), ls, c), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)}, two, no.run(own9, x, n, ls, c)))

def bit.goes(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +w: Nt.Wd, +v: Fl.Val, +r: Nt.Res, g: CoN.Goes(own9, x, h, a, k, n, Me9.Bit.test(), [w], Dr.Val.read(v), r)) -> Ends(own9, h, a, k, 1n+Ss.Helper.steps(x), n, Me9.Bit.word(Rd.Bit.of(Dr.Read(v))), r):
  match g:
    case Inl{o}:
      Inl{o}
    case Inr{Tuple{+m, Tuple{+w3, Tuple{e, Tuple{keeps, o1}}}}}:
      +c = Ds.Here.with(h, m)
      +ls = {[w, w3] : List<&2, Nt.Wd>}
      +u = Dr.Val.read(v)
      +o = {o1 : CoN.Opened(own9, c, u, w3)}
      ret.ends(own9, h, m, a, k, 1n+Ss.Helper.steps(x), n, Me9.Bit.word(Rd.Bit.of(Dr.Read(v))), r, keeps, Equal.trans(Nt.Res, r, RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.test(), ls, c), Nt.Res.ret{Me9.Bit.word(Rd.Bit.of(Dr.Read(v))), SsQ.Here.state(Dp9.own(own9), c)}, e,
        bit.pick(own9, Co.Is.exact(Fl.Val.view(u), Me9.Bit.name(True{}), 0n), Co.Is.exact(Fl.Val.view(u), Me9.Bit.name(False{}), 0n), x, n, ls, c, exact.if(own9, x, n, Me9.Bit.name(True{}), 0n, 1n, Rt.Ret(Nt.Wd.ctor{Me9.Bit.name(True{})}), Me9.Bit.no(), ls, c, u, w3, {==}, {==}, o),
          exact.if(own9, x, n, Me9.Bit.name(False{}), 0n, 1n, Rt.Ret(Nt.Wd.ctor{Me9.Bit.name(False{})}), Me9.No(), ls, c, u, w3, {==}, {==}, o))))

def bit.ends(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat) ->
  Ends(own9, h, a, k, 1n+Ss.Helper.steps(x), n, Me9.Bit.word(Rd.Bit.of(Dr.Read(v))), SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bit(), [w], h)):
  ends.eq(own9, h, a, k, 1n+Ss.Helper.steps(x), n, Me9.Bit.word(Rd.Bit.of(Dr.Read(v))), SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bit(), [w], h), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.code(), [w], h), Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.bit()}, 1n, Me9.Bit.code(), [w], SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x), Me9.bit.found(x), {==}),
    bit.goes(own9, x, h, a, k, n, w, v, RfQ.Runs(Dp9.own(own9), x, n, Me9.Bit.code(), [w], h), CoN.open.run(own9, x, fine, h, live, spare, v, term, good, w, holds, a, k, past, n, Rt.L(0n), Me9.Bit.test(), [w], RkQ.exp.loc(Dp9.own(own9), h, 0n, [w], w, {==}))))

def ends.self(+own9: Dp9.Deep(), +h: Ss.Here, +a: Nat, +k: Nat, -b: Nat, -n: Nat, +w: Nt.Wd, +r: Nt.Res, e: {r == Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), h)} : Nt.Res}, s: Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ds.Here.with(h, m) == h : Ss.Here}, DsN.Here.keeps(own9, h, m, a, k)))) -> Ends(own9, h, a, k, b, n, w, r):
  (+m, (+eh, keeps)) = s
  Inr{(m, ((%Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : {r == Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), _)} : Nt.Res}; e : {r == Nt.Res.ret{w, SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m))} : Nt.Res}), keeps))}

def last.pick(+own9: Dp9.Deep(), b: Bool, +x: Ss.Fix, +n: Nat, +j: Nat, +acc: Word(j), +ls: List<&2, Nt.Wd>, +c: Ss.Here, loc: {Nt.Wds.get(ls, 1n) == Some{Nt.Wd.word{j, acc}} : Maybe<&2, Nt.Wd>}, one: {RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.last(), ls, c) == RfQ.Runs(Dp9.own(own9), x, n, Sr.Pick(b, Nt.Ins.ret{Rt.L(1n)}, Me9.No()), ls, c) : Nt.Res}) ->
  {RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.last(), ls, c) == Nt.Res.ret{Me9.Out(0n, j, acc, Pg.Program.unword.nil(b)), SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  match b:
    case True{}:
      Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.last(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Nt.Ins.ret{Rt.L(1n)}, ls, c), Nt.Res.ret{Nt.Wd.word{j, acc}, SsQ.Here.state(Dp9.own(own9), c)}, one,
        Sr.run.ret(n, Rt.L(1n), ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nt.Wd.word{j, acc}, RkQ.exp.loc(Dp9.own(own9), c, 1n, ls, Nt.Wd.word{j, acc}, loc)))
    case False{}:
      Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.last(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Me9.No(), ls, c), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)}, one, no.run(own9, x, n, ls, c))

def last.goes(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +w: Nt.Wd, +j: Nat, +acc: Word(j), +v: Fl.Val, +r: Nt.Res, g: CoN.Goes(own9, x, h, a, k, n, Me9.Bits.last(), Me9.Args(w, j, acc, 0n), Dr.Val.read(v), r)) -> Ends(own9, h, a, k, 1n+Ss.Helper.steps(x), n, Me9.Out(0n, j, acc, Rd.Zero.of(Dr.Read(v))), r):
  match g:
    case Inl{o}:
      Inl{o}
    case Inr{Tuple{+m, Tuple{+w3, Tuple{e, Tuple{keeps, o1}}}}}:
      +c = Ds.Here.with(h, m)
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{0n}, w3] : List<&2, Nt.Wd>}
      +u = Dr.Val.read(v)
      ret.ends(own9, h, m, a, k, 1n+Ss.Helper.steps(x), n, Me9.Out(0n, j, acc, Rd.Zero.of(Dr.Read(v))), r, keeps, Equal.trans(Nt.Res, r, RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.last(), ls, c), Nt.Res.ret{Me9.Out(0n, j, acc, Rd.Zero.of(Dr.Read(v))), SsQ.Here.state(Dp9.own(own9), c)}, e,
        last.pick(own9, Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wnil(), 0n), x, n, j, acc, ls, c, {==}, exact.if(own9, x, n, Pg.Program.name.wnil(), 0n, 3n, Nt.Ins.ret{Rt.L(1n)}, Me9.No(), ls, c, u, w3, {==}, {==}, o1))))

def made.ctor(+own9: Dp9.Deep(), -k0: List<&2, Word(8n)>, -vs0: Fl.Val, -m0: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, -j: Nat, m: CoN.Made(own9, Fl.Val.ctor{k0, vs0}, Ss.Here{m0, r, g, new, old}, j)) -> Ss.T(Re.Val.is_good(vs0, Re.Place.fields{})):
  match m:
    case Tuple{good, _}: good

def made.good(+own9: Dp9.Deep(), u: Fl.Val, c: Ss.Here, +j: Nat, m: CoN.Made(own9, u, c, j)) -> Ss.T(Sg.Fields.good(Fl.Val.view(u))):
  match c m:
    case Ss.Here{+m0, +r, +g, +new, +old} m00:
      Fv.val.at.f2(4n, 8n, Data, u, v => CoN.Made(own9, v, Ss.Here{m0, r, g, new, old}, j), _ => Empty, v => M => M -> Ss.T(Sg.Fields.good(Fl.Val.view(v))),
        +x => no => Empty.absurd(Ss.T(Sg.Fields.good(Fl.Val.view(x))), no), {==},
        +k0 => +vs0 => p => made.ctor(own9, k0, vs0, m0, r, g, new, old, j, p),
        +k0 => _ => {==})(m00)

def opened.good(+own9: Dp9.Deep(), +u: Fl.Val, +c: Ss.Here, +w: Nt.Wd, o: CoN.Opened(own9, c, u, w)) -> Ss.T(Sg.Fields.good(Fl.Val.view(u))):
  match o:
    case Inl{Tuple{+j, Tuple{_, Tuple{_, Tuple{good, _}}}}}:
      Sg.view.good(u, good)
    case Inr{Tuple{+j, Tuple{_, m}}}:
      made.good(own9, u, c, j, m)

def Again(+own9: Dp9.Deep(), +x: Ss.Fix, +a: Nat, +k: Nat, +p: Nat) -> Type:
  @+c: Ss.Here -> @+live: SsQ.Here.live(Dp9.own(own9), x, c) -> @+spare: Ds.Here.spare(x, c) -> @+past: Ds.Here.apart(c, a, k) -> @+v: Fl.Val -> @+term: Ss.T(Fl.Val.is_term(v)) -> @+good: Ss.T(Re.Val.is_good(v, Re.Place.value{})) -> @+w: Nt.Wd -> @+holds: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(v), w) ->
    @+j: Nat -> @+acc: Word(j) -> @+fit: Gc.Le(Nat.add(p, j), 8n) -> @+n: Nat ->
      Ends(own9, c, a, k, Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(p, j, acc, Pg.Program.unword(p, Fs.Val.term(v, False{}))), SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), Me9.Args(w, j, acc, p), c))

def bits.jump(+own9: Dp9.Deep(), +b: Bool, +x: Ss.Fix, +p: Nat, +q: Nat, +c: Ss.Here, +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd) ->
  {RfQ.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Nt.Wd.ctor{Me9.Bit.name(b)}], c) == SsQ.Helper.run(Dp9.own(own9), x, q, Rt.Rt.bits(), Me9.Args(w5, 1n+j, Nt.Word.snoc(j, acc, b), p), c) : Nt.Res}:
  +v = {Nt.Wd.ctor{Me9.Bit.name(b)} : Nt.Wd}
  +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, v] : List<&2, Nt.Wd>}
  +e1 = {Nt.Exp.op{Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n)} : Nt.Exp}
  +e2 = Rt.Sub(Rt.L(2n), Rt.N(1n))
  +go = Rt.Go(Rt.Rt.bits(), [Rt.L(5n), e1, e2])
  +y = {Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, b)} : Nt.Wd}
  +z = {Nt.Wd.num{p} : Nt.Wd}
  Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.more(), ls, c), RfQ.Runs(Dp9.own(own9), x, 1n+q, go, ls, c), SsQ.Helper.run(Dp9.own(own9), x, q, Rt.Rt.bits(), Me9.Args(w5, 1n+j, Nt.Word.snoc(j, acc, b), p), c),
    Sr.run.if(1n+q, False{}, Nt.Test.none{}, Rt.L(6n), Sl.Exp.any(), Me9.No(), go, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ.test.one(Dp9.own(own9), c, Nt.Test.none{}, Rt.L(6n), ls, v, False{}, RkQ.exp.loc(Dp9.own(own9), c, 6n, ls, v, {==}), {==})),
    Sr.run.jump(q, Nt.Fn.rt{Rt.Rt.bits()}, [Rt.L(5n), e1, e2], ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), [w5, y, z], RkQ.exps.con(Dp9.own(own9), c, Rt.L(5n), [e1, e2], ls, w5, [y, z], RkQ.exp.loc(Dp9.own(own9), c, 5n, ls, w5, {==}),
      RkQ.exps.con(Dp9.own(own9), c, e1, [e2], ls, y, [z], RkQ.exp.op(Dp9.own(own9), c, Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n), ls, v, Nt.Wd.word{j, acc}, Some{y}, RkQ.exp.loc(Dp9.own(own9), c, 6n, ls, v, {==}), RkQ.exp.loc(Dp9.own(own9), c, 1n, ls, Nt.Wd.word{j, acc}, {==}), Me9.snoc.run(b, j, acc, Me9.bits.fit(p, j, fit))),
        RkQ.exps.con(Dp9.own(own9), c, e2, Nil{}, ls, z, Nil{}, RkQ.exp.op(Dp9.own(own9), c, Nt.Op.sub{}, Rt.L(2n), Rt.N(1n), ls, Nt.Wd.num{1n+p}, Nt.Wd.num{1n}, Some{z}, RkQ.exp.loc(Dp9.own(own9), c, 2n, ls, Nt.Wd.num{1n+p}, {==}), RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.num{1n}, ls), Ti.one.less(p, Me9.left.fits(p, j, fit))), RkQ.exps.nil(Dp9.own(own9), c, ls))))))

def step.bit(+own9: Dp9.Deep(), mb: Maybe<&2, Bool>, +x: Ss.Fix, +a: Nat, +k: Nat, +p: Nat, +q: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +w4: Nt.Wd, +r: Fl.Val, +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), +w5: Nt.Wd, +hr: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(r), w5), again: Again(own9, x, a, k, p)) ->
  Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Me9.Bit.word(mb)], c)):
  match mb:
    case Some{+b}:
      +y = {Nt.Word.snoc(j, acc, b) : Word(1n+j)}
      +u = Pg.Program.unword(p, Fs.Val.term(r, False{}))
      +out = Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Some{b}, u))
      +run = SsQ.Helper.run(Dp9.own(own9), x, q, Rt.Rt.bits(), Me9.Args(w5, 1n+j, y, p), c)
      ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, out, RfQ.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Nt.Wd.ctor{Me9.Bit.name(b)}], c), run, bits.jump(own9, b, x, p, q, c, w, j, acc, fit, w3, w4, w5),
        ends.step(own9, c, a, k, Nat.add(p, 2n+Ss.Helper.steps(x)), q, out, run, ends.word(own9, c, a, k, Nat.add(p, 2n+Ss.Helper.steps(x)), q, out, Me9.Out(p, 1n+j, y, u), run, Me9.out.bit(p, j, acc, b, u), again(c, live, spare, past, r, tr, gr, w5, hr, 1n+j, y, Me9.one.more(p, j, fit), q))))
    case None{}:
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Nt.Wd.none{}] : List<&2, Nt.Wd>}
      +go = Rt.Go(Rt.Rt.bits(), [Rt.L(5n), Nt.Exp.op{Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n)}, Rt.Sub(Rt.L(2n), Rt.N(1n))])
      +run = RfQ.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.more(), ls, c)
      ends.word(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, None{}, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Nt.Wd.none{}, run, Me9.out.nobit(p, j, acc, True{}, Pg.Program.unword(p, Fs.Val.term(r, False{}))),
        ends.self(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Nt.Wd.none{}, run, Equal.trans(Nt.Res, run, RfQ.Runs(Dp9.own(own9), x, 1n+q, Me9.No(), ls, c), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)},
          Sr.run.if(1n+q, True{}, Nt.Test.none{}, Rt.L(6n), Sl.Exp.any(), Me9.No(), go, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ.test.one(Dp9.own(own9), c, Nt.Test.none{}, Rt.L(6n), ls, Nt.Wd.none{}, True{}, RkQ.exp.loc(Dp9.own(own9), c, 6n, ls, Nt.Wd.none{}, {==}), {==})),
          no.run(own9, x, 1n+q, ls, c)), CoN.with.self(own9, x, c, live, a, k)))

def step.then(+own9: Dp9.Deep(), +x: Ss.Fix, +a: Nat, +k: Nat, +p: Nat, +q: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +w4: Nt.Wd, +r: Fl.Val, +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), +w5: Nt.Wd, +hr: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(r), w5), +mb: Maybe<&2, Bool>, +r1: Nt.Res, s: Ends(own9, c, a, k, 1n+Ss.Helper.steps(x), q, Me9.Bit.word(mb), r1), again: Again(own9, x, a, k, p)) ->
  Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Nt.Res.then(r1, v0 => s2 => Nt.Ins.run(1n+q, Me9.Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], v0), s2, Ss.Fix.fs(x)))):
  match s:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Nt.Res.then(_, v0 => s2 => Nt.Ins.run(1n+q, Me9.Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], v0), s2, Ss.Fix.fs(x))))
      Inl{({==}, K.lt.le.lt(q, 1n+Ss.Helper.steps(x), Nat.add(p, 2n+Ss.Helper.steps(x)), lt, L.lin([p, Ss.Helper.steps(x)], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, Nil{}, Unit{}, {==})))}
    case Inr{Tuple{+m, Tuple{e, keeps1}}}:
      +keeps = {keeps1 : DsN.Here.keeps(own9, c, m, a, k)}
      +c2 = Ds.Here.with(c, m)
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Me9.Bit.word(mb), SsQ.Here.state(Dp9.own(own9), c2)}, e) : Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Nt.Res.then(_, v0 => s2 => Nt.Ins.run(1n+q, Me9.Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], v0), s2, Ss.Fix.fs(x))))
      ends.after(own9, c, m, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Me9.Bit.word(mb)], c2), keeps,
        step.bit(own9, mb, x, a, k, p, q, c2, with.live(own9, x, c, m, a, k, keeps, live), Me9.with.spare(x, c, m, spare), Me9.with.past(c, m, a, k, past), w, j, acc, fit, w3, w4, r, tr, gr, w5, with.holds(own9, c, m, a, k, keeps, Re.Tree.of(r), w5, hr), again))

def step.call(+own9: Dp9.Deep(), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +p: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +b: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b)), +gb: Ss.T(Re.Val.is_good(b, Re.Place.value{})), +w4: Nt.Wd, +hb: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(b), w4), +r: Fl.Val, +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), +w5: Nt.Wd, +hr: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(r), w5), again: Again(own9, x, a, k, p)) ->
  Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.call(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], c)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+q):
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5] : List<&2, Nt.Wd>}
      +r1 = SsQ.Helper.run(Dp9.own(own9), x, q, Rt.Rt.bit(), [w4], c)
      ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.call(), ls, c), Nt.Res.then(r1, v0 => s2 => Nt.Ins.run(1n+q, Me9.Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], v0), s2, Ss.Fix.fs(x))),
        Sr.run.call(q, Rt.Rt.bit(), [Rt.L(4n)], Me9.Bits.more(), ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), [w4], r1, RkQ.exps.con(Dp9.own(own9), c, Rt.L(4n), Nil{}, ls, w4, Nil{}, RkQ.exp.loc(Dp9.own(own9), c, 4n, ls, w4, {==}), RkQ.exps.nil(Dp9.own(own9), c, ls)), {==}),
        step.then(own9, x, a, k, p, q, c, live, spare, past, w, j, acc, fit, w3, w4, r, tr, gr, w5, hr, Rd.Bit.of(Dr.Read(b)), r1, bit.ends(own9, x, fine, c, live, spare, b, tb, gb, w4, hb, a, k, past, q), again))

def step.second(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +b: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b)), +gb: Ss.T(Re.Val.is_good(b, Re.Place.value{})), +w4: Nt.Wd, +hb: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(b), w4), +r: Fl.Val, +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), f: SmQ.Field(Dp9.own(own9), c, [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4], Rt.L(3n), Pg.Program.name.wcon(), 1n, r), again: Again(own9, x, a, k, p)) ->
  Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.rest(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4], c)):
  match f:
    case Tuple{+w5, Tuple{e, h1}}:
      +hr = {h1 : SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(r), w5)}
      ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.rest(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4], c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.call(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], c), Sr.run.let(n, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(3n), 1n}, Me9.Bits.call(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4], SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), w5, e),
        step.call(own9, n, x, fine, a, k, p, c, live, spare, past, w, j, acc, fit, w3, b, tb, gb, w4, hb, r, tr, gr, w5, hr, again))

def step.first(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +u: Fl.Val, +w3: Nt.Wd, +o: CoN.Opened(own9, c, u, w3), +b: Fl.Val, +r: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b)), +gb: Ss.T(Re.Val.is_good(b, Re.Place.value{})), +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), Pg.Program.name.wcon())), +ar: {Fl.Val.at(Sm.Val.fields(u), 1n) == Some{r} : Maybe<&2, Fl.Val>}, f: SmQ.Field(Dp9.own(own9), c, [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], Rt.L(3n), Pg.Program.name.wcon(), 0n, b), again: Again(own9, x, a, k, p)) ->
  Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.con(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c)):
  match f:
    case Tuple{+w4, Tuple{e, h1}}:
      +hb = {h1 : SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(b), w4)}
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4] : List<&2, Nt.Wd>}
      ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.con(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.rest(), ls, c), Sr.run.let(n, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(3n), 0n}, Me9.Bits.rest(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), w4, e),
        step.second(own9, x, fine, a, k, p, n, c, live, spare, past, w, j, acc, fit, w3, b, tb, gb, w4, hb, r, tr, gr, CoN.open.field(own9, u, 1n, x, fine, c, live, ls, Rt.L(3n), Pg.Program.name.wcon(), r, w3, RkQ.exp.loc(Dp9.own(own9), c, 3n, ls, w3, {==}), label, ar, {==}, o), again))

def step.con(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +u: Fl.Val, +w3: Nt.Wd, +o: CoN.Opened(own9, c, u, w3), +b: Fl.Val, +r: Fl.Val, +k0: List<&2, Word(8n)>, +ev: {Fl.Val.view(u) == Some{Fl.View{k0, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k0, Pg.Program.name.wcon()) == True{} : Bool}, again: Again(own9, x, a, k, p)) ->
  Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, Fl.Val.view(u))), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c)):
  +t = {Some{Fl.View{k0, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}
  +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3] : List<&2, Nt.Wd>}
  +vs = {Fl.Val.con{r, Fl.Val.nil{}} : Fl.Val}
  +label = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : Ss.T(Nt.Label.is(Sv.View.label(_), Pg.Program.name.wcon())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), Pg.Program.name.wcon()))}
  +ab = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{b} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 0n) == Some{b} : Maybe<&2, Fl.Val>}}
  +ar = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{r} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 1n) == Some{r} : Maybe<&2, Fl.Val>}}
  +good = {(%ev : Ss.T(Sg.Fields.good(_)); opened.good(own9, u, c, w3, o)) : Ss.T(Re.Val.is_good(Fl.Val.con{b, vs}, Re.Place.fields{}))}
  +gv = Rk.field.rest(b, vs, good)
  +is2 = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : {Co.Is.exact(_, Pg.Program.name.wcon(), 2n) == True{} : Bool}; (%Equal.sym(Bool, Sd.Name.is_eq(k0, Pg.Program.name.wcon()), True{}, ek) : {Bool.and(_, True{}) == True{} : Bool}; {==})) : {Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n) == True{} : Bool}}
  +run = {Equal.trans(Nt.Res, RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n), Me9.Bits.con(), Me9.No()), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.con(), ls, c), exact.if(own9, x, n, Pg.Program.name.wcon(), 2n, 3n, Me9.Bits.con(), Me9.No(), ls, c, u, w3, {==}, {==}, o),
    (%Equal.sym(Bool, Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n), True{}, is2) : {RfQ.Runs(Dp9.own(own9), x, n, Sr.Pick(_, Me9.Bits.con(), Me9.No()), ls, c) == RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.con(), ls, c) : Nt.Res}; {==})) : {RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), ls, c) == RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.con(), ls, c) : Nt.Res}}
  %Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, _)), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), ls, c))
  %Equal.sym(Bool, Sd.Name.is_eq(k0, Pg.Program.name.wcon()), True{}, ek) : Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, _, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), ls, c))
  ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.con(), ls, c), run,
    step.first(own9, x, fine, a, k, p, n, c, live, spare, past, w, j, acc, fit, u, w3, o, b, r, Rk.field.term(b, vs, good), Rk.field.good(b, vs, good), Rk.field.term(r, Fl.Val.nil{}, gv), Rk.field.good(r, Fl.Val.nil{}, gv), label, ar,
      CoN.open.field(own9, u, 0n, x, fine, c, live, ls, Rt.L(3n), Pg.Program.name.wcon(), b, w3, RkQ.exp.loc(Dp9.own(own9), c, 3n, ls, w3, {==}), label, ab, {==}, o), again))

def step.two(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +u: Fl.Val, +w3: Nt.Wd, +o: CoN.Opened(own9, c, u, w3), t: Me9.Two(p, Fl.Val.view(u)), again: Again(own9, x, a, k, p)) ->
  Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, Fl.Val.view(u))), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c)):
  match t:
    case Inl{Tuple{e1, e2}}:
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3] : List<&2, Nt.Wd>}
      +run = RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), ls, c)
      %Equal.sym(Maybe<&2, Word(1n+p)>, Rd.Step.of(p, Fl.Val.view(u)), None{}, e2) : Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, _), run)
      ends.self(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Nt.Wd.none{}, run, Equal.trans(Nt.Res, run, RfQ.Runs(Dp9.own(own9), x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n), Me9.Bits.con(), Me9.No()), ls, c), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)},
        exact.if(own9, x, n, Pg.Program.name.wcon(), 2n, 3n, Me9.Bits.con(), Me9.No(), ls, c, u, w3, {==}, {==}, o),
        (%Equal.sym(Bool, Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n), False{}, e1) : {RfQ.Runs(Dp9.own(own9), x, n, Sr.Pick(_, Me9.Bits.con(), Me9.No()), ls, c) == Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}; no.run(own9, x, n, ls, c))), CoN.with.self(own9, x, c, live, a, k))
    case Inr{Tuple{+k0, Tuple{+b, Tuple{+r, Tuple{ev, ek}}}}}:
      step.con(own9, x, fine, a, k, p, n, c, live, spare, past, w, j, acc, fit, u, w3, o, b, r, k0, ev, ek, again)

def step.goes(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +v: Fl.Val, +r: Nt.Res, g: CoN.Goes(own9, x, c, a, k, n, Me9.Bits.step(), Me9.Args(w, j, acc, 1n+p), Dr.Val.read(v), r), again: Again(own9, x, a, k, p)) ->
  Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), r):
  match g:
    case Inl{o}:
      ends.less(own9, c, a, k, 1n+Ss.Helper.steps(x), 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), L.lin([p, Ss.Helper.steps(x)], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, Nil{}, Unit{}, {==}), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), r, Inl{o})
    case Inr{Tuple{+m, Tuple{+w3, Tuple{e, Tuple{+keeps, o1}}}}}:
      +c1 = Ds.Here.with(c, m)
      +u = Dr.Val.read(v)
      +o = {o1 : CoN.Opened(own9, c1, u, w3)}
      +run = RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c1)
      ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), r, run, e, ends.after(own9, c, m, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), run, keeps,
        step.two(own9, x, fine, a, k, p, n, c1, with.live(own9, x, c, m, a, k, keeps, live), Me9.with.spare(x, c, m, spare), Me9.with.past(c, m, a, k, past), w, j, acc, fit, u, w3, o, Me9.two.of(Fl.Val.view(u), p, opened.good(own9, u, c1, w3, o)), again)))

def bits.pick(+own9: Dp9.Deep(), l: Nat, +x: Ss.Fix, +n: Nat, +c: Ss.Here, +w: Nt.Wd, +j: Nat, +acc: Word(j)) ->
  {SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), Me9.Args(w, j, acc, l), c) == RfQ.Runs(Dp9.own(own9), x, n, Rt.Ctor(Rt.L(0n), Bool.pick(Nt.Ins, Nat.is_eq(l, 0n), Me9.Bits.last(), Me9.Bits.step())), Me9.Args(w, j, acc, l), c) : Nt.Res}:
  match l:
    case 0n:
      +ls = Me9.Args(w, j, acc, 0n)
      +one = Rt.Ctor(Rt.L(0n), Me9.Bits.last())
      +two = Rt.Ctor(Rt.L(0n), Me9.Bits.step())
      Equal.trans(Nt.Res, SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.code(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, one, ls, c), Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.bits()}, 3n, Me9.Bits.code(), ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Me9.bits.found(x), {==}),
        Sr.run.if(n, True{}, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), one, two, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ.test.two(Dp9.own(own9), c, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), ls, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Some{True{}}, RkQ.exp.loc(Dp9.own(own9), c, 2n, ls, Nt.Wd.num{0n}, {==}), RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.num{0n}, ls), {==})))
    case 1n+(+p):
      +ls = Me9.Args(w, j, acc, 1n+p)
      +one = Rt.Ctor(Rt.L(0n), Me9.Bits.last())
      +two = Rt.Ctor(Rt.L(0n), Me9.Bits.step())
      Equal.trans(Nt.Res, SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, Me9.Bits.code(), ls, c), RfQ.Runs(Dp9.own(own9), x, n, two, ls, c), Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.bits()}, 3n, Me9.Bits.code(), ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Me9.bits.found(x), {==}),
        Sr.run.if(n, False{}, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), one, two, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ.test.two(Dp9.own(own9), c, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), ls, Nt.Wd.num{1n+p}, Nt.Wd.num{0n}, Some{False{}}, RkQ.exp.loc(Dp9.own(own9), c, 2n, ls, Nt.Wd.num{1n+p}, {==}), RkQ.exp.imm(Dp9.own(own9), c, Nt.Wd.num{0n}, ls), {==})))

def bits.ends(+own9: Dp9.Deep(), l: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(v), w), +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(l, j), 8n), +n: Nat) ->
  Ends(own9, c, a, k, Nat.add(l, 2n+Ss.Helper.steps(x)), n, Me9.Out(l, j, acc, Pg.Program.unword(l, Fs.Val.term(v, False{}))), SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), Me9.Args(w, j, acc, l), c)):
  match l:
    case 0n:
      +ls = Me9.Args(w, j, acc, 0n)
      +run = RfQ.Runs(Dp9.own(own9), x, n, Rt.Ctor(Rt.L(0n), Me9.Bits.last()), ls, c)
      +out = Me9.Out(0n, j, acc, Pg.Program.unword(0n, Fs.Val.term(v, False{})))
      +old = Me9.Out(0n, j, acc, Rd.Zero.of(Dr.Read(v)))
      ends.eq(own9, c, a, k, 2n+Ss.Helper.steps(x), n, out, SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), ls, c), run, bits.pick(own9, 0n, x, n, c, w, j, acc), ends.less(own9, c, a, k, 1n+Ss.Helper.steps(x), 2n+Ss.Helper.steps(x), L.lin([Ss.Helper.steps(x)], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, Nil{}, Unit{}, {==}), n, out, run,
        ends.word(own9, c, a, k, 1n+Ss.Helper.steps(x), n, out, old, run, (%Rd.zero.read(v, good) : {Me9.Out(0n, j, acc, _) == out : Nt.Wd}; {==} : {old == out : Nt.Wd}), last.goes(own9, x, c, a, k, n, w, j, acc, v, run, CoN.open.run(own9, x, fine, c, live, spare, v, term, good, w, holds, a, k, past, n, Rt.L(0n), Me9.Bits.last(), Me9.Args(w, j, acc, 0n), RkQ.exp.loc(Dp9.own(own9), c, 0n, Me9.Args(w, j, acc, 0n), w, {==}))))))
    case 1n+(+p):
      +ls = Me9.Args(w, j, acc, 1n+p)
      +run = RfQ.Runs(Dp9.own(own9), x, n, Rt.Ctor(Rt.L(0n), Me9.Bits.step()), ls, c)
      +out = Me9.Out(1n+p, j, acc, Pg.Program.unword(1n+p, Fs.Val.term(v, False{})))
      +old = Me9.Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v)))
      ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, out, SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), ls, c), run, bits.pick(own9, 1n+p, x, n, c, w, j, acc),
        ends.word(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, out, old, run, (%Rd.step.read(v, p, good) : {Me9.Out(1n+p, j, acc, _) == out : Nt.Wd}; {==} : {old == out : Nt.Wd}),
          step.goes(own9, x, fine, a, k, p, n, c, live, spare, past, w, j, acc, fit, v, run, CoN.open.run(own9, x, fine, c, live, spare, v, term, good, w, holds, a, k, past, n, Rt.L(0n), Me9.Bits.step(), Me9.Args(w, j, acc, 1n+p), RkQ.exp.loc(Dp9.own(own9), c, 0n, Me9.Args(w, j, acc, 1n+p), w, {==})),
            +c2 => +live2 => +spare2 => +past2 => +v2 => +term2 => +good2 => +w2 => +holds2 => +j2 => +acc2 => +fit2 => +n2 => bits.ends(own9, p, x, fine, a, k, c2, live2, spare2, past2, v2, term2, good2, w2, holds2, j2, acc2, fit2, n2))))

def byte.jump(+own9: Dp9.Deep(), +x: Ss.Fix, +q: Nat, +c: Ss.Here, +w: Nt.Wd) -> {RfQ.Runs(Dp9.own(own9), x, 1n+q, Me9.Byte.code(), [w], c) == SsQ.Helper.run(Dp9.own(own9), x, q, Rt.Rt.bits(), Me9.Args(w, 0n, WNil{}, 8n), c) : Nt.Res}:
  +y = {Nt.Wd.word{0n, WNil{}} : Nt.Wd}
  +z = {Nt.Wd.num{8n} : Nt.Wd}
  Sr.run.jump(q, Nt.Fn.rt{Rt.Rt.bits()}, [Rt.L(0n), Rt.W(y), Rt.N(8n)], [w], SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), [w, y, z],
    RkQ.exps.con(Dp9.own(own9), c, Rt.L(0n), [Rt.W(y), Rt.N(8n)], [w], w, [y, z], RkQ.exp.loc(Dp9.own(own9), c, 0n, [w], w, {==}), RkQ.exps.two(Dp9.own(own9), c, Rt.W(y), Rt.N(8n), [w], y, z, RkQ.exp.imm(Dp9.own(own9), c, y, [w]), RkQ.exp.imm(Dp9.own(own9), c, z, [w]))))

def byte.ends(+own9: Dp9.Deep(), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(v), w)) -> Ends(own9, c, a, k, Ds.Byte.steps(x), n, Ds.Byte.word(Ds.Val.byte(v)), RfQ.Runs(Dp9.own(own9), x, n, Me9.Byte.code(), [w], c)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+q):
      +out = Ds.Byte.word(Ds.Val.byte(v))
      +run = SsQ.Helper.run(Dp9.own(own9), x, q, Rt.Rt.bits(), Me9.Args(w, 0n, WNil{}, 8n), c)
      ends.eq(own9, c, a, k, Ds.Byte.steps(x), 1n+q, out, RfQ.Runs(Dp9.own(own9), x, 1n+q, Me9.Byte.code(), [w], c), run, byte.jump(own9, x, q, c, w), ends.less(own9, c, a, k, 11n+Ss.Helper.steps(x), Ds.Byte.steps(x), L.lin([Ss.Helper.steps(x)], L.P{L.C{11n}, L.V{0n}}, L.P{L.C{Nu.n64()}, L.V{0n}}, Nil{}, Unit{}, {==}), 1n+q, out, run, ends.step(own9, c, a, k, 10n+Ss.Helper.steps(x), q, out, run,
        ends.word(own9, c, a, k, 10n+Ss.Helper.steps(x), q, out, Me9.Out(8n, 0n, WNil{}, Ds.Val.byte(v)), run, Me9.out.byte(Ds.Val.byte(v)), bits.ends(own9, 8n, x, fine, a, k, c, live, spare, past, v, term, good, w, holds, 0n, WNil{}, {==}, q)))))

def byte.apart(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat) ->
  Gc.Alt(Ss.Ends.more(Ds.Byte.steps(x), n, SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.byte(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.byte(), [w], h) == Nt.Res.ret{Ds.Byte.word(Ds.Val.byte(v)), SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m))} : Nt.Res}, DsN.Here.keeps(own9, h, m, a, k)))):
  ends.eq(own9, h, a, k, Ds.Byte.steps(x), n, Ds.Byte.word(Ds.Val.byte(v)), SsQ.Helper.run(Dp9.own(own9), x, n, Rt.Rt.byte(), [w], h), RfQ.Runs(Dp9.own(own9), x, n, Me9.Byte.code(), [w], h), Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.byte()}, 1n, Me9.Byte.code(), [w], SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x), Me9.byte.found(x), {==}),
    byte.ends(own9, n, x, fine, a, k, h, live, spare, past, v, term, good, w, holds))

def DsN.byte(own9, x, fine, h, live, spare, v, term, good, w, holds, a, past, k, n):
  byte.apart(own9, x, fine, h, live, spare, v, term, good, w, holds, a, k, Ds.past.apart(h, a, k, past), n)
