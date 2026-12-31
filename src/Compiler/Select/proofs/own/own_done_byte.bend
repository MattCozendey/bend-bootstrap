# done_byte.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ./rt_fields.bend as RfQ
import ./sim_spec.bend as SsQ
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ./own_done_spec.bend as DsN
import ../../../Flow/impl.bend as Fl
import ../done_spec.bend as Ds
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../done_byte.bend as Me9
import ../sim_run.bend as Sr
import ./rt_kit.bend as RkQ
import ./own_byte.bend as BtN
import ../../../Runtime/impl.bend as Rt
import ../rel.bend as Re
import ../../impl.bend as Sl
import ./own_ctor_open.bend as CoN
import ../sim_val.bend as Sv

def Then(+own9: Dp9.Deep(), b: Maybe<&2, Word(8n)>, +x: Ss.Fix, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +r: Nt.Res) -> Data:
  match b:
    case Some{w}:
      {r == RfQ.Runs(Dp9.own(own9), x, n, d, Nt.Wds.snoc(ls, Nt.Wd.word{8n, w}), h) : Nt.Res}
    case None{}:
      {r == Nt.Res.ret{Nt.Status.none(), SsQ.Here.state(Dp9.own(own9), h)} : Nt.Res}

def Goes(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(1n+Ds.Byte.steps(x), n, r), Hp.Ex(List<&2, Nt.Wd>, m => Gc.And(DsN.Here.keeps(own9, h, m, a, k), Then(own9, Ds.Val.byte(v), x, n, d, ls, Ds.Here.with(h, m), r))))

def own.goes(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +w: Nt.Wd, +r: Nt.Res, +e: {r == RfQ.Runs(Dp9.own(own9), x, n, d, Nt.Wds.snoc(ls, w), h) : Nt.Res}, one: Me9.Is.byte(v, w), s: Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ds.Here.with(h, m) == h : Ss.Here}, DsN.Here.keeps(own9, h, m, a, k)))) ->
  Goes(own9, x, h, a, k, n, d, ls, v, r):
  match one s:
    case Tuple{+b, Tuple{+ew, eb}} Tuple{+m, Tuple{+eh, keeps}}:
      Inr{(m, (keeps, (%Equal.sym(Maybe<&2, Word(8n)>, Ds.Val.byte(v), Some{b}, eb) : Then(own9, _, x, n, d, ls, Ds.Here.with(h, m), r);
        %Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : {r == RfQ.Runs(Dp9.own(own9), x, n, d, Nt.Wds.snoc(ls, Nt.Wd.word{8n, b}), _) : Nt.Res};
        %ew : {r == RfQ.Runs(Dp9.own(own9), x, n, d, Nt.Wds.snoc(ls, _), h) : Nt.Res};
        e : Then(own9, Ds.Val.byte(v), x, n, d, ls, Ds.Here.with(h, m), r))))}

def next.then(+own9: Dp9.Deep(), b: Maybe<&2, Word(8n)>, +x: Ss.Fix, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Then(own9, b, x, n, d, ls, h, Me9.Next(x, n, d, ls, Nt.Res.ret{Ds.Byte.word(b), SsQ.Here.state(Dp9.own(own9), h)})):
  match b:
    case Some{+w}:
      Sr.need.some(Nt.Wd.word{8n, w}, SsQ.Here.state(Dp9.own(own9), h), v => s2 => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, v), s2, Ss.Fix.fs(x)), {==})
    case None{}:
      {==}

def call.goes(+own9: Dp9.Deep(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +r1: Nt.Res,
  s: Gc.Alt(Ss.Ends.more(Ds.Byte.steps(x), n, r1), Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({r1 == Nt.Res.ret{Ds.Byte.word(Ds.Val.byte(v)), SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m))} : Nt.Res}, DsN.Here.keeps(own9, h, m, a, k))))) -> Goes(own9, x, h, a, k, 1n+n, d, ls, v, Me9.Next(x, 1n+n, d, ls, r1)):
  match s:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Goes(own9, x, h, a, k, 1n+n, d, ls, v, Me9.Next(x, 1n+n, d, ls, _))
      Inl{({==}, lt)}
    case Inr{Tuple{+m, Tuple{+e, keeps}}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Ds.Byte.word(Ds.Val.byte(v)), SsQ.Here.state(Dp9.own(own9), Ds.Here.with(h, m))}, e) : Goes(own9, x, h, a, k, 1n+n, d, ls, v, Me9.Next(x, 1n+n, d, ls, _))
      Inr{(m, (keeps, next.then(own9, Ds.Val.byte(v), x, 1n+n, d, ls, Ds.Here.with(h, m))))}

def none.goes(+own9: Dp9.Deep(), n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), Rt.L(5n), ls) == Some{w} : Maybe<&2, Nt.Wd>}, +test: {Nt.State.test(SsQ.Here.state(Dp9.own(own9), h), Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), ls) == Some{False{}} : Maybe<&2, Bool>}) -> Goes(own9, x, h, a, k, n, d, ls, v, RfQ.Runs(Dp9.own(own9), x, n, Me9.Byte.ins(d), ls, h)):
  match n:
    case 0n:
      Inl{(Sr.res.fix(Nt.State.test(SsQ.Here.state(Dp9.own(own9), h), Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), ls), False{}, Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), Rt.L(5n), ls), u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, u), SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x)), u => Nt.Res.more{}, test), {==})}
    case 1n+(+p):
      +r1 = SsQ.Helper.run(Dp9.own(own9), x, p, Rt.Rt.byte(), [w], h)
      +one = Sr.run.fix.call(p, Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), Rt.L(5n), Rt.Rt.byte(), [Rt.L(5n)], d, ls, SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x), [w], r1, test, RkQ.exps.con(Dp9.own(own9), h, Rt.L(5n), Nil{}, ls, w, Nil{}, ev, RkQ.exps.nil(Dp9.own(own9), h, ls)), {==})
      %Equal.sym(Nt.Res, RfQ.Runs(Dp9.own(own9), x, 1n+p, Me9.Byte.ins(d), ls, h), Me9.Next(x, 1n+p, d, ls, r1), one) : Goes(own9, x, h, a, k, 1n+p, d, ls, v, _)
      call.goes(own9, x, h, a, k, p, d, ls, v, r1, BtN.byte.apart(own9, x, fine, h, live, spare, v, term, good, w, holds, a, k, past, p))

def goes.if(+own9: Dp9.Deep(), yes: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +j: Sv.Ad, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), Sv.Val.word(v, j)), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), Rt.L(5n), ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +num: {Fl.Val.is_num(Nt.Num.word{8n}, v) == yes : Bool}, +test: {Nt.State.test(SsQ.Here.state(Dp9.own(own9), h), Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), ls) == Some{yes} : Maybe<&2, Bool>}) ->
  Goes(own9, x, h, a, k, n, d, ls, v, RfQ.Runs(Dp9.own(own9), x, n, Me9.Byte.ins(d), ls, h)):
  match yes:
    case True{}:
      +w = Sv.Val.word(v, j)
      own.goes(own9, x, h, a, k, n, d, ls, v, w, RfQ.Runs(Dp9.own(own9), x, n, Me9.Byte.ins(d), ls, h), Sr.run.fix.has(n, Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), Rt.L(5n), Rt.Rt.byte(), [Rt.L(5n)], d, ls, SsQ.Here.state(Dp9.own(own9), h), Ss.Fix.fs(x), w, test, ev), Me9.num.byte(v, j, num), CoN.with.self(own9, x, h, live, a, k))
    case False{}:
      none.goes(own9, n, x, fine, h, live, spare, v, term, good, Sv.Val.word(v, j), holds, a, k, past, d, ls, ev, test)

def goes(+own9: Dp9.Deep(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(Dp9.own(own9), x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w),
  +ev: {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), Rt.L(5n), ls) == Some{w} : Maybe<&2, Nt.Wd>}, o: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd})) -> Goes(own9, x, h, a, k, n, d, ls, v, RfQ.Runs(Dp9.own(own9), x, n, Me9.Byte.ins(d), ls, h)):
  (+j, ew1) = o
  +ew = {ew1 : {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd}}
  +hj = {(%ew : SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), _); holds) : SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), Sv.Val.word(v, j))}
  +ej = {(%ew : {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), Rt.L(5n), ls) == Some{_} : Maybe<&2, Nt.Wd>}; ev) : {Nt.State.exp(SsQ.Here.state(Dp9.own(own9), h), Rt.L(5n), ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}}
  goes.if(own9, Fl.Val.is_num(Nt.Num.word{8n}, v), x, fine, h, live, spare, v, term, good, j, hj, a, k, past, n, d, ls, ej, {==},
    RkQ.test.one(Dp9.own(own9), h, Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), ls, Sv.Val.word(v, j), Fl.Val.is_num(Nt.Num.word{8n}, v), ej, Sv.test.num(v, Nt.Num.word{8n}, j, Nt.Wd.none{}, term)))
