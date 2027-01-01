# own_byte.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../seen/own_rt_fields.bend as RfQ0
import ../seen/plain_sim_run.bend as Sr0
import ../seen/own_rt_kit.bend as RkQ0
import ../../../../../Compiler/Select/proofs/own/deep.bend as Dp9
import ../../../../../Compiler/Select/proofs/byte.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/ctor_open.bend as Co
import ../../../../../Compiler/Select/proofs/own/own_ctor_open.bend as CoN
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Program/impl.bend as Pg
import ./own_own_ctor_open.bend as CoN0
import ../../../../../Compiler/Select/proofs/own/own_byte.bend as Me0
import ../../../../../Compiler/Select/proofs/done_read.bend as Dr
import ../../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../../Compiler/Select/proofs/byte_read.bend as Rd
import ../seen/own_sim_spec.bend as SsQ0
import ../seen/plain_rt_kit.bend as Rk0
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/turn_input.bend as Ti
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/own/own_done_spec.bend as DsN
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../seen/own_sim_arm.bend as SmQ0
import ../../../../../Compiler/Select/proofs/sim_arm.bend as Sm
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./own_own_done_spec.bend as DsN0

def no.run(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> {RfQ0.Runs(Dp9.own(own9), x, n, Me9.No(), ls, c) == Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  Sr0.run.ret(Dp9.own(own9), n, Nt.Exp.imm{Nt.Wd.none{}}, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nt.Wd.none{}, RkQ0.exp.imm(Dp9.own(own9), c, Nt.Wd.none{}, ls))

def exact.if(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +l: Nat, +i: Nat, +e: Nt.Ins, +f: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here, +u: Fl.Val, +w: Nt.Wd, g: {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, +nn: {Sl.Tree.named(j) == Sl.Tree.none{} : Sl.Tree}, o: CoN.Opened(own9, c, u, w)) ->
  {RfQ0.Runs(Dp9.own(own9), x, n, Rt.If.ctor(j, l, Rt.L(i), e, f), ls, c) == RfQ0.Runs(Dp9.own(own9), x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), j, l), e, f), ls, c) : Nt.Res}:
  Sr0.run.if(Dp9.own(own9), n, Co.Is.exact(Fl.Val.view(u), j, l), Nt.Test.exact{j, l}, Rt.L(i), Sl.Exp.any(), e, f, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ0.test.one(Dp9.own(own9), c, Nt.Test.exact{j, l}, Rt.L(i), ls, w, Co.Is.exact(Fl.Val.view(u), j, l), RkQ0.exp.loc(Dp9.own(own9), c, i, ls, w, g), CoN.open.exact(own9, u, c, w, j, l, nn, o)))

def ctor.ret(+own9: Dp9.Deep(), +x: Ss.Fix, +n: Nat, +j: List<&2, Word(8n)>, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> {RfQ0.Runs(Dp9.own(own9), x, n, Rt.Ret(Nt.Wd.ctor{j}), ls, c) == Nt.Res.ret{Nt.Wd.ctor{j}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  Sr0.run.ret(Dp9.own(own9), n, Nt.Exp.imm{Nt.Wd.ctor{j}}, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nt.Wd.ctor{j}, RkQ0.exp.imm(Dp9.own(own9), c, Nt.Wd.ctor{j}, ls))

def bit.pick(+own9: Dp9.Deep(), b1: Bool, b2: Bool, +x: Ss.Fix, +n: Nat, +ls: List<&2, Nt.Wd>, +c: Ss.Here, one: {RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.test(), ls, c) == RfQ0.Runs(Dp9.own(own9), x, n, Sr.Pick(b1, Rt.Ret(Nt.Wd.ctor{Me9.Bit.name(True{})}), Me9.Bit.no()), ls, c) : Nt.Res},
  two: {RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.no(), ls, c) == RfQ0.Runs(Dp9.own(own9), x, n, Sr.Pick(b2, Rt.Ret(Nt.Wd.ctor{Me9.Bit.name(False{})}), Me9.No()), ls, c) : Nt.Res}) -> {RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.test(), ls, c) == Nt.Res.ret{Me9.Bit.word(Pg.Program.unbit.if(b1, b2)), SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  match b1 b2:
    case True{} _:
      Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.test(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, Rt.Ret(Nt.Wd.ctor{Me9.Bit.name(True{})}), ls, c), Nt.Res.ret{Nt.Wd.ctor{Me9.Bit.name(True{})}, SsQ.Here.state(Dp9.own(own9), c)}, one, ctor.ret(own9, x, n, Me9.Bit.name(True{}), ls, c))
    case False{} True{}:
      Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.test(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.no(), ls, c), Nt.Res.ret{Nt.Wd.ctor{Me9.Bit.name(False{})}, SsQ.Here.state(Dp9.own(own9), c)}, one,
        Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.no(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, Rt.Ret(Nt.Wd.ctor{Me9.Bit.name(False{})}), ls, c), Nt.Res.ret{Nt.Wd.ctor{Me9.Bit.name(False{})}, SsQ.Here.state(Dp9.own(own9), c)}, two, ctor.ret(own9, x, n, Me9.Bit.name(False{}), ls, c)))
    case False{} False{}:
      Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.test(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.no(), ls, c), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)}, one,
        Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.no(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.No(), ls, c), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)}, two, no.run(own9, x, n, ls, c)))

def bit.goes(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +w: Nt.Wd, +v: Fl.Val, +r: Nt.Res, g: CoN0.Goes(own9, x, h, a, k, n, Me9.Bit.test(), [w], Dr.Val.read(v), r)) -> Me0.Ends(own9, h, a, k, 1n+Ss.Helper.steps(x), n, Me9.Bit.word(Rd.Bit.of(Dr.Read(v))), r):
  match g:
    case Inl{o}:
      Inl{o}
    case Inr{Tuple{+m, Tuple{+w3, Tuple{e, Tuple{keeps, o1}}}}}:
      +c = Ds.Here.with(h, m)
      +ls = {[w, w3] : List<&2, Nt.Wd>}
      +u = Dr.Val.read(v)
      +o = {o1 : CoN.Opened(own9, c, u, w3)}
      Me0.ret.ends(own9, h, m, a, k, 1n+Ss.Helper.steps(x), n, Me9.Bit.word(Rd.Bit.of(Dr.Read(v))), r, keeps, Equal.trans(Nt.Res, r, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.test(), ls, c), Nt.Res.ret{Me9.Bit.word(Rd.Bit.of(Dr.Read(v))), SsQ.Here.state(Dp9.own(own9), c)}, e,
        bit.pick(own9, Co.Is.exact(Fl.Val.view(u), Me9.Bit.name(True{}), 0n), Co.Is.exact(Fl.Val.view(u), Me9.Bit.name(False{}), 0n), x, n, ls, c, exact.if(own9, x, n, Me9.Bit.name(True{}), 0n, 1n, Rt.Ret(Nt.Wd.ctor{Me9.Bit.name(True{})}), Me9.Bit.no(), ls, c, u, w3, {==}, {==}, o),
          exact.if(own9, x, n, Me9.Bit.name(False{}), 0n, 1n, Rt.Ret(Nt.Wd.ctor{Me9.Bit.name(False{})}), Me9.No(), ls, c, u, w3, {==}, {==}, o))))

def bit.ends(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat) ->
  Me0.Ends(own9, h, a, k, 1n+Ss.Helper.steps(x), n, Me9.Bit.word(Rd.Bit.of(Dr.Read(v))), SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bit(), [w], h)):
  Me0.ends.eq(own9, h, a, k, 1n+Ss.Helper.steps(x), n, Me9.Bit.word(Rd.Bit.of(Dr.Read(v))), SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bit(), [w], h), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.code(), [w], h), Rk0.free.run(Dp9.own(own9), n, Nt.Fn.rt{Rt.Rt.bit()}, 1n, Me9.Bit.code(), [w], SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x), Me9.bit.found(x), {==}, {==}),
    bit.goes(own9, x, h, a, k, n, w, v, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bit.code(), [w], h), CoN0.open.run(own9, x, fine, h, live, spare, v, term, good, w, holds, a, k, past, n, Rt.L(0n), Me9.Bit.test(), [w], RkQ0.exp.loc(Dp9.own(own9), h, 0n, [w], w, {==}))))

def last.pick(+own9: Dp9.Deep(), b: Bool, +x: Ss.Fix, +n: Nat, +j: Nat, +acc: Word(j), +ls: List<&2, Nt.Wd>, +c: Ss.Here, loc: {Nt.Wds.get(ls, 1n) == Some{Nt.Wd.word{j, acc}} : Maybe<&2, Nt.Wd>}, one: {RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.last(), ls, c) == RfQ0.Runs(Dp9.own(own9), x, n, Sr.Pick(b, Nt.Ins.ret{Rt.L(1n)}, Me9.No()), ls, c) : Nt.Res}) ->
  {RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.last(), ls, c) == Nt.Res.ret{Me9.Out(0n, j, acc, Pg.Program.unword.nil(b)), SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}:
  match b:
    case True{}:
      Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.last(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, Nt.Ins.ret{Rt.L(1n)}, ls, c), Nt.Res.ret{Nt.Wd.word{j, acc}, SsQ.Here.state(Dp9.own(own9), c)}, one,
        Sr0.run.ret(Dp9.own(own9), n, Rt.L(1n), ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Nt.Wd.word{j, acc}, RkQ0.exp.loc(Dp9.own(own9), c, 1n, ls, Nt.Wd.word{j, acc}, loc)))
    case False{}:
      Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.last(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.No(), ls, c), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)}, one, no.run(own9, x, n, ls, c))

def last.goes(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +w: Nt.Wd, +j: Nat, +acc: Word(j), +v: Fl.Val, +r: Nt.Res, g: CoN0.Goes(own9, x, h, a, k, n, Me9.Bits.last(), Me9.Args(w, j, acc, 0n), Dr.Val.read(v), r)) -> Me0.Ends(own9, h, a, k, 1n+Ss.Helper.steps(x), n, Me9.Out(0n, j, acc, Rd.Zero.of(Dr.Read(v))), r):
  match g:
    case Inl{o}:
      Inl{o}
    case Inr{Tuple{+m, Tuple{+w3, Tuple{e, Tuple{keeps, o1}}}}}:
      +c = Ds.Here.with(h, m)
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{0n}, w3] : List<&2, Nt.Wd>}
      +u = Dr.Val.read(v)
      Me0.ret.ends(own9, h, m, a, k, 1n+Ss.Helper.steps(x), n, Me9.Out(0n, j, acc, Rd.Zero.of(Dr.Read(v))), r, keeps, Equal.trans(Nt.Res, r, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.last(), ls, c), Nt.Res.ret{Me9.Out(0n, j, acc, Rd.Zero.of(Dr.Read(v))), SsQ.Here.state(Dp9.own(own9), c)}, e,
        last.pick(own9, Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wnil(), 0n), x, n, j, acc, ls, c, {==}, exact.if(own9, x, n, Pg.Program.name.wnil(), 0n, 3n, Nt.Ins.ret{Rt.L(1n)}, Me9.No(), ls, c, u, w3, {==}, {==}, o1))))

def Again(+own9: Dp9.Deep(), +x: Ss.Fix, +a: Nat, +k: Nat, +p: Nat) -> Type:
  @+c: Ss.Here -> @+live: SsQ.Here.live(Dp9.own(own9), x, c) -> @+spare: Ds.Here.spare(x, c) -> @+past: Ds.Here.apart(c, a, k) -> @+v: Fl.Val -> @+term: Ss.T(Fl.Val.is_term(v)) -> @+good: Ss.T(Re.Val.is_good(v, Re.Place.value{})) -> @+w: Nt.Wd -> @+holds: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(v), w) ->
    @+j: Nat -> @+acc: Word(j) -> @+fit: Gc.Le(Nat.add(p, j), 8n) -> @+n: Nat ->
      Me0.Ends(own9, c, a, k, Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(p, j, acc, Pg.Program.unword(p, Fs.Val.term(v, False{}))), SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), Me9.Args(w, j, acc, p), c))

def bits.jump(+own9: Dp9.Deep(), +b: Bool, +x: Ss.Fix, +p: Nat, +q: Nat, +c: Ss.Here, +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +w4: Nt.Wd, +w5: Nt.Wd) ->
  {RfQ0.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Nt.Wd.ctor{Me9.Bit.name(b)}], c) == SsQ0.Helper.run(Dp9.own(own9), x, q, Rt.Rt.bits(), Me9.Args(w5, 1n+j, Nt.Word.snoc(j, acc, b), p), c) : Nt.Res}:
  +v = {Nt.Wd.ctor{Me9.Bit.name(b)} : Nt.Wd}
  +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, v] : List<&2, Nt.Wd>}
  +e1 = {Nt.Exp.op{Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n)} : Nt.Exp}
  +e2 = Rt.Sub(Rt.L(2n), Rt.N(1n))
  +go = Rt.Go(Rt.Rt.bits(), [Rt.L(5n), e1, e2])
  +y = {Nt.Wd.word{1n+j, Nt.Word.snoc(j, acc, b)} : Nt.Wd}
  +z = {Nt.Wd.num{p} : Nt.Wd}
  Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.more(), ls, c), RfQ0.Runs(Dp9.own(own9), x, 1n+q, go, ls, c), SsQ0.Helper.run(Dp9.own(own9), x, q, Rt.Rt.bits(), Me9.Args(w5, 1n+j, Nt.Word.snoc(j, acc, b), p), c),
    Sr0.run.if(Dp9.own(own9), 1n+q, False{}, Nt.Test.none{}, Rt.L(6n), Sl.Exp.any(), Me9.No(), go, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ0.test.one(Dp9.own(own9), c, Nt.Test.none{}, Rt.L(6n), ls, v, False{}, RkQ0.exp.loc(Dp9.own(own9), c, 6n, ls, v, {==}), {==})),
    Sr0.run.jump(Dp9.own(own9), q, Nt.Fn.rt{Rt.Rt.bits()}, [Rt.L(5n), e1, e2], ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), [w5, y, z], RkQ0.exps.con(Dp9.own(own9), c, Rt.L(5n), [e1, e2], ls, w5, [y, z], RkQ0.exp.loc(Dp9.own(own9), c, 5n, ls, w5, {==}),
      RkQ0.exps.con(Dp9.own(own9), c, e1, [e2], ls, y, [z], RkQ0.exp.op(Dp9.own(own9), c, Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n), ls, v, Nt.Wd.word{j, acc}, Some{y}, RkQ0.exp.loc(Dp9.own(own9), c, 6n, ls, v, {==}), RkQ0.exp.loc(Dp9.own(own9), c, 1n, ls, Nt.Wd.word{j, acc}, {==}), Me9.snoc.run(b, j, acc, Me9.bits.fit(p, j, fit))),
        RkQ0.exps.con(Dp9.own(own9), c, e2, Nil{}, ls, z, Nil{}, RkQ0.exp.op(Dp9.own(own9), c, Nt.Op.sub{}, Rt.L(2n), Rt.N(1n), ls, Nt.Wd.num{1n+p}, Nt.Wd.num{1n}, Some{z}, RkQ0.exp.loc(Dp9.own(own9), c, 2n, ls, Nt.Wd.num{1n+p}, {==}), RkQ0.exp.imm(Dp9.own(own9), c, Nt.Wd.num{1n}, ls), Ti.one.less(p, Me9.left.fits(p, j, fit))), RkQ0.exps.nil(Dp9.own(own9), c, ls))))))

def step.bit(+own9: Dp9.Deep(), mb: Maybe<&2, Bool>, +x: Ss.Fix, +a: Nat, +k: Nat, +p: Nat, +q: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +w4: Nt.Wd, +r: Fl.Val, +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), +w5: Nt.Wd, +hr: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(r), w5), again: Again(own9, x, a, k, p)) ->
  Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ0.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Me9.Bit.word(mb)], c)):
  match mb:
    case Some{+b}:
      +y = {Nt.Word.snoc(j, acc, b) : Word(1n+j)}
      +u = Pg.Program.unword(p, Fs.Val.term(r, False{}))
      +out = Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Some{b}, u))
      +run = SsQ0.Helper.run(Dp9.own(own9), x, q, Rt.Rt.bits(), Me9.Args(w5, 1n+j, y, p), c)
      Me0.ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, out, RfQ0.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Nt.Wd.ctor{Me9.Bit.name(b)}], c), run, bits.jump(own9, b, x, p, q, c, w, j, acc, fit, w3, w4, w5),
        Me0.ends.step(own9, c, a, k, Nat.add(p, 2n+Ss.Helper.steps(x)), q, out, run, Me0.ends.word(own9, c, a, k, Nat.add(p, 2n+Ss.Helper.steps(x)), q, out, Me9.Out(p, 1n+j, y, u), run, Me9.out.bit(p, j, acc, b, u), again(c, live, spare, past, r, tr, gr, w5, hr, 1n+j, y, Me9.one.more(p, j, fit), q))))
    case None{}:
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Nt.Wd.none{}] : List<&2, Nt.Wd>}
      +go = Rt.Go(Rt.Rt.bits(), [Rt.L(5n), Nt.Exp.op{Nt.Op.snoc{}, Rt.L(6n), Rt.L(1n)}, Rt.Sub(Rt.L(2n), Rt.N(1n))])
      +run = RfQ0.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.more(), ls, c)
      Me0.ends.word(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, None{}, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Nt.Wd.none{}, run, Me9.out.nobit(p, j, acc, True{}, Pg.Program.unword(p, Fs.Val.term(r, False{}))),
        Me0.ends.self(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Nt.Wd.none{}, run, Equal.trans(Nt.Res, run, RfQ0.Runs(Dp9.own(own9), x, 1n+q, Me9.No(), ls, c), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)},
          Sr0.run.if(Dp9.own(own9), 1n+q, True{}, Nt.Test.none{}, Rt.L(6n), Sl.Exp.any(), Me9.No(), go, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ0.test.one(Dp9.own(own9), c, Nt.Test.none{}, Rt.L(6n), ls, Nt.Wd.none{}, True{}, RkQ0.exp.loc(Dp9.own(own9), c, 6n, ls, Nt.Wd.none{}, {==}), {==})),
          no.run(own9, x, 1n+q, ls, c)), CoN.with.self(own9, x, c, live, a, k)))

def step.then(+own9: Dp9.Deep(), +x: Ss.Fix, +a: Nat, +k: Nat, +p: Nat, +q: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +w4: Nt.Wd, +r: Fl.Val, +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), +w5: Nt.Wd, +hr: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(r), w5), +mb: Maybe<&2, Bool>, +r1: Nt.Res, s: Me0.Ends(own9, c, a, k, 1n+Ss.Helper.steps(x), q, Me9.Bit.word(mb), r1), again: Again(own9, x, a, k, p)) ->
  Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Nt.Res.then(r1, v0 => s2 => Gv9.Ins.run(Dp9.own(own9), 1n+q, Me9.Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], v0), s2, Ss.Fix.fs(x)))):
  match s:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Nt.Res.then(_, v0 => s2 => Gv9.Ins.run(Dp9.own(own9), 1n+q, Me9.Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], v0), s2, Ss.Fix.fs(x))))
      Inl{({==}, K.lt.le.lt(q, 1n+Ss.Helper.steps(x), Nat.add(p, 2n+Ss.Helper.steps(x)), lt, L.lin([p, Ss.Helper.steps(x)], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}, Nil{}, Unit{}, {==})))}
    case Inr{Tuple{+m, Tuple{e, keeps1}}}:
      +keeps = {keeps1 : DsN.Here.keeps(own9, c, m, a, k)}
      +c2 = Ds.Here.with(c, m)
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Me9.Bit.word(mb), SsQ.Here.state(Dp9.own(own9), c2)}, e) : Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), Nt.Res.then(_, v0 => s2 => Gv9.Ins.run(Dp9.own(own9), 1n+q, Me9.Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], v0), s2, Ss.Fix.fs(x))))
      Me0.ends.after(own9, c, m, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, mb, Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ0.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.more(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5, Me9.Bit.word(mb)], c2), keeps,
        step.bit(own9, mb, x, a, k, p, q, c2, Me0.with.live(own9, x, c, m, a, k, keeps, live), Me9.with.spare(x, c, m, spare), Me9.with.past(c, m, a, k, past), w, j, acc, fit, w3, w4, r, tr, gr, w5, Me0.with.holds(own9, c, m, a, k, keeps, Re.Tree.of(r), w5, hr), again))

def step.call(+own9: Dp9.Deep(), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +p: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +b: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b)), +gb: Ss.T(Re.Val.is_good(b, Re.Place.value{})), +w4: Nt.Wd, +hb: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(b), w4), +r: Fl.Val, +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), +w5: Nt.Wd, +hr: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(r), w5), again: Again(own9, x, a, k, p)) ->
  Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.call(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], c)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+q):
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5] : List<&2, Nt.Wd>}
      +r1 = SsQ0.Helper.run(Dp9.own(own9), x, q, Rt.Rt.bit(), [w4], c)
      Me0.ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), 1n+q, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ0.Runs(Dp9.own(own9), x, 1n+q, Me9.Bits.call(), ls, c), Nt.Res.then(r1, v0 => s2 => Gv9.Ins.run(Dp9.own(own9), 1n+q, Me9.Bits.more(), Nt.Wds.snoc([w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], v0), s2, Ss.Fix.fs(x))),
        Sr0.run.call(Dp9.own(own9), q, Rt.Rt.bit(), [Rt.L(4n)], Me9.Bits.more(), ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), [w4], r1, RkQ0.exps.con(Dp9.own(own9), c, Rt.L(4n), Nil{}, ls, w4, Nil{}, RkQ0.exp.loc(Dp9.own(own9), c, 4n, ls, w4, {==}), RkQ0.exps.nil(Dp9.own(own9), c, ls)), {==}),
        step.then(own9, x, a, k, p, q, c, live, spare, past, w, j, acc, fit, w3, w4, r, tr, gr, w5, hr, Rd.Bit.of(Dr.Read(b)), r1, bit.ends(own9, x, fine, c, live, spare, b, tb, gb, w4, hb, a, k, past, q), again))

def step.second(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +w3: Nt.Wd, +b: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b)), +gb: Ss.T(Re.Val.is_good(b, Re.Place.value{})), +w4: Nt.Wd, +hb: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(b), w4), +r: Fl.Val, +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), f: SmQ0.Field(Dp9.own(own9), c, [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4], Rt.L(3n), Pg.Program.name.wcon(), 1n, r), again: Again(own9, x, a, k, p)) ->
  Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.rest(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4], c)):
  match f:
    case Tuple{+w5, Tuple{e, h1}}:
      +hr = {h1 : SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(r), w5)}
      Me0.ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.rest(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4], c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.call(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4, w5], c), Sr0.run.let(Dp9.own(own9), n, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(3n), 1n}, Me9.Bits.call(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4], SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), w5, e),
        step.call(own9, n, x, fine, a, k, p, c, live, spare, past, w, j, acc, fit, w3, b, tb, gb, w4, hb, r, tr, gr, w5, hr, again))

def step.first(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +u: Fl.Val, +w3: Nt.Wd, +o: CoN.Opened(own9, c, u, w3), +b: Fl.Val, +r: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b)), +gb: Ss.T(Re.Val.is_good(b, Re.Place.value{})), +tr: Ss.T(Fl.Val.is_term(r)), +gr: Ss.T(Re.Val.is_good(r, Re.Place.value{})), +label: Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), Pg.Program.name.wcon())), +ar: {Fl.Val.at(Sm.Val.fields(u), 1n) == Some{r} : Maybe<&2, Fl.Val>}, f: SmQ0.Field(Dp9.own(own9), c, [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], Rt.L(3n), Pg.Program.name.wcon(), 0n, b), again: Again(own9, x, a, k, p)) ->
  Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.con(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c)):
  match f:
    case Tuple{+w4, Tuple{e, h1}}:
      +hb = {h1 : SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(b), w4)}
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3, w4] : List<&2, Nt.Wd>}
      Me0.ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.con(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.rest(), ls, c), Sr0.run.let(Dp9.own(own9), n, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(3n), 0n}, Me9.Bits.rest(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), w4, e),
        step.second(own9, x, fine, a, k, p, n, c, live, spare, past, w, j, acc, fit, w3, b, tb, gb, w4, hb, r, tr, gr, CoN0.open.field(own9, u, 1n, x, fine, c, live, ls, Rt.L(3n), Pg.Program.name.wcon(), r, w3, RkQ0.exp.loc(Dp9.own(own9), c, 3n, ls, w3, {==}), label, ar, {==}, o), again))

def step.con(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +u: Fl.Val, +w3: Nt.Wd, +o: CoN.Opened(own9, c, u, w3), +b: Fl.Val, +r: Fl.Val, +k0: List<&2, Word(8n)>, +ev: {Fl.Val.view(u) == Some{Fl.View{k0, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k0, Pg.Program.name.wcon()) == True{} : Bool}, again: Again(own9, x, a, k, p)) ->
  Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, Fl.Val.view(u))), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c)):
  +t = {Some{Fl.View{k0, Fl.Val.con{b, Fl.Val.con{r, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}
  +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3] : List<&2, Nt.Wd>}
  +vs = {Fl.Val.con{r, Fl.Val.nil{}} : Fl.Val}
  +label = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : Ss.T(Nt.Label.is(Sv.View.label(_), Pg.Program.name.wcon())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Fl.Val.view(u)), Pg.Program.name.wcon()))}
  +ab = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{b} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 0n) == Some{b} : Maybe<&2, Fl.Val>}}
  +ar = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{r} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.Val.fields(u), 1n) == Some{r} : Maybe<&2, Fl.Val>}}
  +good = {(%ev : Ss.T(Sg.Fields.good(_)); Me0.opened.good(own9, u, c, w3, o)) : Ss.T(Re.Val.is_good(Fl.Val.con{b, vs}, Re.Place.fields{}))}
  +gv = Rk.field.rest(b, vs, good)
  +is2 = {(%Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : {Co.Is.exact(_, Pg.Program.name.wcon(), 2n) == True{} : Bool}; (%Equal.sym(Bool, Sd.Name.is_eq(k0, Pg.Program.name.wcon()), True{}, ek) : {Bool.and(_, True{}) == True{} : Bool}; {==})) : {Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n) == True{} : Bool}}
  +run = {Equal.trans(Nt.Res, RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n), Me9.Bits.con(), Me9.No()), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.con(), ls, c), exact.if(own9, x, n, Pg.Program.name.wcon(), 2n, 3n, Me9.Bits.con(), Me9.No(), ls, c, u, w3, {==}, {==}, o),
    (%Equal.sym(Bool, Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n), True{}, is2) : {RfQ0.Runs(Dp9.own(own9), x, n, Sr.Pick(_, Me9.Bits.con(), Me9.No()), ls, c) == RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.con(), ls, c) : Nt.Res}; {==})) : {RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), ls, c) == RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.con(), ls, c) : Nt.Res}}
  %Equal.sym(Maybe<&2, Fl.View>, Fl.Val.view(u), t, ev) : Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, _)), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), ls, c))
  %Equal.sym(Bool, Sd.Name.is_eq(k0, Pg.Program.name.wcon()), True{}, ek) : Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, _, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), ls, c))
  Me0.ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Pg.Program.unword.con(p, True{}, Rd.Bit.of(Dr.Read(b)), Pg.Program.unword(p, Fs.Val.term(r, False{})))), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.con(), ls, c), run,
    step.first(own9, x, fine, a, k, p, n, c, live, spare, past, w, j, acc, fit, u, w3, o, b, r, Rk.field.term(b, vs, good), Rk.field.good(b, vs, good), Rk.field.term(r, Fl.Val.nil{}, gv), Rk.field.good(r, Fl.Val.nil{}, gv), label, ar,
      CoN0.open.field(own9, u, 0n, x, fine, c, live, ls, Rt.L(3n), Pg.Program.name.wcon(), b, w3, RkQ0.exp.loc(Dp9.own(own9), c, 3n, ls, w3, {==}), label, ab, {==}, o), again))

def step.two(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +u: Fl.Val, +w3: Nt.Wd, +o: CoN.Opened(own9, c, u, w3), t: Me9.Two(p, Fl.Val.view(u)), again: Again(own9, x, a, k, p)) ->
  Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, Fl.Val.view(u))), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c)):
  match t:
    case Inl{Tuple{e1, e2}}:
      +ls = {[w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3] : List<&2, Nt.Wd>}
      +run = RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), ls, c)
      %Equal.sym(Maybe<&2, Word(1n+p)>, Rd.Step.of(p, Fl.Val.view(u)), None{}, e2) : Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, _), run)
      Me0.ends.self(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Nt.Wd.none{}, run, Equal.trans(Nt.Res, run, RfQ0.Runs(Dp9.own(own9), x, n, Sr.Pick(Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n), Me9.Bits.con(), Me9.No()), ls, c), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)},
        exact.if(own9, x, n, Pg.Program.name.wcon(), 2n, 3n, Me9.Bits.con(), Me9.No(), ls, c, u, w3, {==}, {==}, o),
        (%Equal.sym(Bool, Co.Is.exact(Fl.Val.view(u), Pg.Program.name.wcon(), 2n), False{}, e1) : {RfQ0.Runs(Dp9.own(own9), x, n, Sr.Pick(_, Me9.Bits.con(), Me9.No()), ls, c) == Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(Dp9.own(own9), c)} : Nt.Res}; no.run(own9, x, n, ls, c))), CoN.with.self(own9, x, c, live, a, k))
    case Inr{Tuple{+k0, Tuple{+b, Tuple{+r, Tuple{ev, ek}}}}}:
      step.con(own9, x, fine, a, k, p, n, c, live, spare, past, w, j, acc, fit, u, w3, o, b, r, k0, ev, ek, again)

def step.goes(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +p: Nat, +n: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +w: Nt.Wd, +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(1n+p, j), 8n), +v: Fl.Val, +r: Nt.Res, g: CoN0.Goes(own9, x, c, a, k, n, Me9.Bits.step(), Me9.Args(w, j, acc, 1n+p), Dr.Val.read(v), r), again: Again(own9, x, a, k, p)) ->
  Me0.Ends(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), r):
  match g:
    case Inl{o}:
      Me0.ends.less(own9, c, a, k, 1n+Ss.Helper.steps(x), 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), L.lin([p, Ss.Helper.steps(x)], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{2n}, L.V{1n}}}}, Nil{}, Unit{}, {==}), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), r, Inl{o})
    case Inr{Tuple{+m, Tuple{+w3, Tuple{e, Tuple{+keeps, o1}}}}}:
      +c1 = Ds.Here.with(c, m)
      +u = Dr.Val.read(v)
      +o = {o1 : CoN.Opened(own9, c1, u, w3)}
      +run = RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.step(), [w, Nt.Wd.word{j, acc}, Nt.Wd.num{1n+p}, w3], c1)
      Me0.ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), r, run, e, Me0.ends.after(own9, c, m, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, Me9.Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v))), run, keeps,
        step.two(own9, x, fine, a, k, p, n, c1, Me0.with.live(own9, x, c, m, a, k, keeps, live), Me9.with.spare(x, c, m, spare), Me9.with.past(c, m, a, k, past), w, j, acc, fit, u, w3, o, Me9.two.of(Fl.Val.view(u), p, Me0.opened.good(own9, u, c1, w3, o)), again)))

def bits.pick(+own9: Dp9.Deep(), l: Nat, +x: Ss.Fix, +n: Nat, +c: Ss.Here, +w: Nt.Wd, +j: Nat, +acc: Word(j)) ->
  {SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), Me9.Args(w, j, acc, l), c) == RfQ0.Runs(Dp9.own(own9), x, n, Rt.Ctor(Rt.L(0n), Bool.pick(Nt.Ins, Nat.is_eq(l, 0n), Me9.Bits.last(), Me9.Bits.step())), Me9.Args(w, j, acc, l), c) : Nt.Res}:
  match l:
    case 0n:
      +ls = Me9.Args(w, j, acc, 0n)
      +one = Rt.Ctor(Rt.L(0n), Me9.Bits.last())
      +two = Rt.Ctor(Rt.L(0n), Me9.Bits.step())
      Equal.trans(Nt.Res, SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.code(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, one, ls, c), Rk0.free.run(Dp9.own(own9), n, Nt.Fn.rt{Rt.Rt.bits()}, 3n, Me9.Bits.code(), ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Me9.bits.found(x), {==}, {==}),
        Sr0.run.if(Dp9.own(own9), n, True{}, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), one, two, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ0.test.two(Dp9.own(own9), c, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), ls, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Some{True{}}, RkQ0.exp.loc(Dp9.own(own9), c, 2n, ls, Nt.Wd.num{0n}, {==}), RkQ0.exp.imm(Dp9.own(own9), c, Nt.Wd.num{0n}, ls), {==})))
    case 1n+(+p):
      +ls = Me9.Args(w, j, acc, 1n+p)
      +one = Rt.Ctor(Rt.L(0n), Me9.Bits.last())
      +two = Rt.Ctor(Rt.L(0n), Me9.Bits.step())
      Equal.trans(Nt.Res, SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Bits.code(), ls, c), RfQ0.Runs(Dp9.own(own9), x, n, two, ls, c), Rk0.free.run(Dp9.own(own9), n, Nt.Fn.rt{Rt.Rt.bits()}, 3n, Me9.Bits.code(), ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), Me9.bits.found(x), {==}, {==}),
        Sr0.run.if(Dp9.own(own9), n, False{}, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), one, two, ls, SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), RkQ0.test.two(Dp9.own(own9), c, Nt.Test.eq{}, Rt.L(2n), Rt.N(0n), ls, Nt.Wd.num{1n+p}, Nt.Wd.num{0n}, Some{False{}}, RkQ0.exp.loc(Dp9.own(own9), c, 2n, ls, Nt.Wd.num{1n+p}, {==}), RkQ0.exp.imm(Dp9.own(own9), c, Nt.Wd.num{0n}, ls), {==})))

def bits.ends(+own9: Dp9.Deep(), l: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(v), w), +j: Nat, +acc: Word(j), +fit: Gc.Le(Nat.add(l, j), 8n), +n: Nat) ->
  Me0.Ends(own9, c, a, k, Nat.add(l, 2n+Ss.Helper.steps(x)), n, Me9.Out(l, j, acc, Pg.Program.unword(l, Fs.Val.term(v, False{}))), SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), Me9.Args(w, j, acc, l), c)):
  match l:
    case 0n:
      +ls = Me9.Args(w, j, acc, 0n)
      +run = RfQ0.Runs(Dp9.own(own9), x, n, Rt.Ctor(Rt.L(0n), Me9.Bits.last()), ls, c)
      +out = Me9.Out(0n, j, acc, Pg.Program.unword(0n, Fs.Val.term(v, False{})))
      +old = Me9.Out(0n, j, acc, Rd.Zero.of(Dr.Read(v)))
      Me0.ends.eq(own9, c, a, k, 2n+Ss.Helper.steps(x), n, out, SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), ls, c), run, bits.pick(own9, 0n, x, n, c, w, j, acc), Me0.ends.less(own9, c, a, k, 1n+Ss.Helper.steps(x), 2n+Ss.Helper.steps(x), L.lin([Ss.Helper.steps(x)], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{0n}}, Nil{}, Unit{}, {==}), n, out, run,
        Me0.ends.word(own9, c, a, k, 1n+Ss.Helper.steps(x), n, out, old, run, (%Rd.zero.read(v, good) : {Me9.Out(0n, j, acc, _) == out : Nt.Wd}; {==} : {old == out : Nt.Wd}), last.goes(own9, x, c, a, k, n, w, j, acc, v, run, CoN0.open.run(own9, x, fine, c, live, spare, v, term, good, w, holds, a, k, past, n, Rt.L(0n), Me9.Bits.last(), Me9.Args(w, j, acc, 0n), RkQ0.exp.loc(Dp9.own(own9), c, 0n, Me9.Args(w, j, acc, 0n), w, {==}))))))
    case 1n+(+p):
      +ls = Me9.Args(w, j, acc, 1n+p)
      +run = RfQ0.Runs(Dp9.own(own9), x, n, Rt.Ctor(Rt.L(0n), Me9.Bits.step()), ls, c)
      +out = Me9.Out(1n+p, j, acc, Pg.Program.unword(1n+p, Fs.Val.term(v, False{})))
      +old = Me9.Out(1n+p, j, acc, Rd.Step.of(p, Dr.Read(v)))
      Me0.ends.eq(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, out, SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.bits(), ls, c), run, bits.pick(own9, 1n+p, x, n, c, w, j, acc),
        Me0.ends.word(own9, c, a, k, 1n+Nat.add(p, 2n+Ss.Helper.steps(x)), n, out, old, run, (%Rd.step.read(v, p, good) : {Me9.Out(1n+p, j, acc, _) == out : Nt.Wd}; {==} : {old == out : Nt.Wd}),
          step.goes(own9, x, fine, a, k, p, n, c, live, spare, past, w, j, acc, fit, v, run, CoN0.open.run(own9, x, fine, c, live, spare, v, term, good, w, holds, a, k, past, n, Rt.L(0n), Me9.Bits.step(), Me9.Args(w, j, acc, 1n+p), RkQ0.exp.loc(Dp9.own(own9), c, 0n, Me9.Args(w, j, acc, 1n+p), w, {==})),
            +c2 => +live2 => +spare2 => +past2 => +v2 => +term2 => +good2 => +w2 => +holds2 => +j2 => +acc2 => +fit2 => +n2 => bits.ends(own9, p, x, fine, a, k, c2, live2, spare2, past2, v2, term2, good2, w2, holds2, j2, acc2, fit2, n2))))

def byte.jump(+own9: Dp9.Deep(), +x: Ss.Fix, +q: Nat, +c: Ss.Here, +w: Nt.Wd) -> {RfQ0.Runs(Dp9.own(own9), x, 1n+q, Me9.Byte.code(), [w], c) == SsQ0.Helper.run(Dp9.own(own9), x, q, Rt.Rt.bits(), Me9.Args(w, 0n, WNil{}, 8n), c) : Nt.Res}:
  +y = {Nt.Wd.word{0n, WNil{}} : Nt.Wd}
  +z = {Nt.Wd.num{8n} : Nt.Wd}
  Sr0.run.jump(Dp9.own(own9), q, Nt.Fn.rt{Rt.Rt.bits()}, [Rt.L(0n), Rt.W(y), Rt.N(8n)], [w], SsQ.Here.state(Dp9.own(own9), c), Ss.Fix.fs(x), [w, y, z],
    RkQ0.exps.con(Dp9.own(own9), c, Rt.L(0n), [Rt.W(y), Rt.N(8n)], [w], w, [y, z], RkQ0.exp.loc(Dp9.own(own9), c, 0n, [w], w, {==}), RkQ0.exps.two(Dp9.own(own9), c, Rt.W(y), Rt.N(8n), [w], y, z, RkQ0.exp.imm(Dp9.own(own9), c, y, [w]), RkQ0.exp.imm(Dp9.own(own9), c, z, [w]))))

def byte.ends(+own9: Dp9.Deep(), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +a: Nat, +k: Nat, +c: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, c), +spare: Ds.Here.spare(x, c), +past: Ds.Here.apart(c, a, k), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), c, Re.Tree.of(v), w)) -> Me0.Ends(own9, c, a, k, Ds.Byte.steps(x), n, Ds.Byte.word(Ds.Val.byte(v)), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Byte.code(), [w], c)):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+q):
      +out = Ds.Byte.word(Ds.Val.byte(v))
      +run = SsQ0.Helper.run(Dp9.own(own9), x, q, Rt.Rt.bits(), Me9.Args(w, 0n, WNil{}, 8n), c)
      Me0.ends.eq(own9, c, a, k, Ds.Byte.steps(x), 1n+q, out, RfQ0.Runs(Dp9.own(own9), x, 1n+q, Me9.Byte.code(), [w], c), run, byte.jump(own9, x, q, c, w), Me0.ends.less(own9, c, a, k, 11n+Ss.Helper.steps(x), Ds.Byte.steps(x), L.lin([Ss.Helper.steps(x)], L.P{L.C{11n}, L.V{0n}}, L.P{L.C{Nu.n64()}, L.V{0n}}, Nil{}, Unit{}, {==}), 1n+q, out, run, Me0.ends.step(own9, c, a, k, 10n+Ss.Helper.steps(x), q, out, run,
        Me0.ends.word(own9, c, a, k, 10n+Ss.Helper.steps(x), q, out, Me9.Out(8n, 0n, WNil{}, Ds.Val.byte(v)), run, Me9.out.byte(Ds.Val.byte(v)), bits.ends(own9, 8n, x, fine, a, k, c, live, spare, past, v, term, good, w, holds, 0n, WNil{}, {==}, q)))))

def byte.apart(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Dp9.own(own9), x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat) ->
  Gc.Alt(Ss.Ends.more(Ds.Byte.steps(x), n, SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.byte(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.byte(), [w], h) == Nt.Res.ret{Ds.Byte.word(Ds.Val.byte(v)), SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m))} : Nt.Res}, DsN.Here.keeps(own9, h, m, a, k)))):
  Me0.ends.eq(own9, h, a, k, Ds.Byte.steps(x), n, Ds.Byte.word(Ds.Val.byte(v)), SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.byte(), [w], h), RfQ0.Runs(Dp9.own(own9), x, n, Me9.Byte.code(), [w], h), Rk0.free.run(Dp9.own(own9), n, Nt.Fn.rt{Rt.Rt.byte()}, 1n, Me9.Byte.code(), [w], SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x), Me9.byte.found(x), {==}, {==}),
    byte.ends(own9, n, x, fine, a, k, h, live, spare, past, v, term, good, w, holds))

def DsN0.byte(own9, x, fine, h, live, spare, v, term, good, w, holds, a, past, k, n):
  byte.apart(own9, x, fine, h, live, spare, v, term, good, w, holds, a, k, Ds.past.apart(h, a, k, past), n)
