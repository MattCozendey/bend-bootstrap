# Reading a byte, in a main
# =========================
#
# done_byte.bend for the functions gs of a main. LEMMA goes: the words l stay too

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/rt_fields.bend as Rf
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/ctor_open.bend as Co
import ../../../../Compiler/Select/proofs/byte.bend as Bt
import ../../../../Compiler/Select/proofs/done_byte.bend as Own
import ./closed.bend as Cl
import ./any/sim_spec.bend as Ss9
import ./main_run.bend as Mr

# d goes on with the byte b in a new local; without a byte the turn has no result
def Then(+gs: Cl.Funs(), b: Maybe<&2, Word(8n)>, +x: Ss.Fix, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +r: Nt.Res) -> Data:
  match b:
    case Some{w}:
      {r == Mr.Runs(gs, n, d, Nt.Wds.snoc(ls, Nt.Wd.word{8n, w}), h) : Nt.Res}
    case None{}:
      {r == Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)} : Nt.Res}

def Goes(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +l: Mr.Lw, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(1n+Ds.Byte.steps(x), n, r), Hp.Ex(List<&2, Nt.Wd>, m => Gc.And(Gc.And(Ds.Here.keeps(h, m, a, k), Mr.Stay(h, Ds.Here.with(h, m), l)), Then(gs, Ds.Val.byte(v), x, n, d, ls, Ds.Here.with(h, m), r))))

# the byte is there
def own.goes(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +l: Mr.Lw, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +w: Nt.Wd, +r: Nt.Res, +e: {r == Mr.Runs(gs, n, d, Nt.Wds.snoc(ls, w), h) : Nt.Res}, one: Own.Is.byte(v, w), s: Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({Ds.Here.with(h, m) == h : Ss.Here}, Ds.Here.keeps(h, m, a, k)))) ->
  Goes(gs, x, h, a, k, l, n, d, ls, v, r):
  match one s:
    case Tuple{+b, Tuple{+ew, eb}} Tuple{+m, Tuple{+eh, keeps}}:
      Inr{(m, ((keeps, Mr.with.stays(h, l, m, eh)), (%Equal.sym(Maybe<&2, Word(8n)>, Ds.Val.byte(v), Some{b}, eb) : Then(gs, _, x, n, d, ls, Ds.Here.with(h, m), r);
        %Equal.sym(Ss.Here, Ds.Here.with(h, m), h, eh) : {r == Mr.Runs(gs, n, d, Nt.Wds.snoc(ls, Nt.Wd.word{8n, b}), _) : Nt.Res};
        %ew : {r == Mr.Runs(gs, n, d, Nt.Wds.snoc(ls, _), h) : Nt.Res};
        e : Then(gs, Ds.Val.byte(v), x, n, d, ls, Ds.Here.with(h, m), r))))}

# the code after Rt.byte, whose run is r1
def Next(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +r1: Nt.Res) -> Nt.Res:
  Nt.Res.need(r1, w => s2 => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), s2, gs))

def next.then(+gs: Cl.Funs(), b: Maybe<&2, Word(8n)>, +x: Ss.Fix, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Then(gs, b, x, n, d, ls, h, Next(gs, x, n, d, ls, Nt.Res.ret{Ds.Byte.word(b), Ss.Here.state(h)})):
  match b:
    case Some{+w}:
      Sr.need.some(Nt.Wd.word{8n, w}, Ss.Here.state(h), v => s2 => Nt.Ins.run(n, d, Nt.Wds.snoc(ls, v), s2, gs), {==})
    case None{}:
      {==}

def call.goes(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +a: Nat, +k: Nat, +l: Mr.Lw, +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +v: Fl.Val, +r1: Nt.Res,
  s: Gc.Alt(Ss.Ends.more(Ds.Byte.steps(x), n, r1), Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({r1 == Nt.Res.ret{Ds.Byte.word(Ds.Val.byte(v)), Ss.Here.state(Ds.Here.with(h, m))} : Nt.Res}, Ds.Here.keeps(h, m, a, k)))), t: Gc.Alt(Ss.Ends.more(Ds.Byte.steps(x), n, r1), Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({r1 == Nt.Res.ret{Ds.Byte.word(Ds.Val.byte(v)), Ss.Here.state(Ds.Here.with(h, m))} : Nt.Res}, Ds.Here.keeps(h, m, Mr.Lw.at(l), Mr.Lw.count(l)))))) -> Goes(gs, x, h, a, k, l, 1n+n, d, ls, v, Next(gs, x, 1n+n, d, ls, r1)):
  match s t:
    case Inl{Tuple{e, lt}} _:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Goes(gs, x, h, a, k, l, 1n+n, d, ls, v, Next(gs, x, 1n+n, d, ls, _))
      Inl{({==}, lt)}
    case Inr{_} Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Goes(gs, x, h, a, k, l, 1n+n, d, ls, v, Next(gs, x, 1n+n, d, ls, _))
      Inl{({==}, lt)}
    case Inr{Tuple{+m, Tuple{+e, keeps}}} Inr{Tuple{+m2, Tuple{+e2, keeps2}}}:
      +stay = Mr.with.one(h, l, r1, Ds.Byte.word(Ds.Val.byte(v)), m, m2, e, e2, keeps2)
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Ds.Byte.word(Ds.Val.byte(v)), Ss.Here.state(Ds.Here.with(h, m))}, e) : Goes(gs, x, h, a, k, l, 1n+n, d, ls, v, Next(gs, x, 1n+n, d, ls, _))
      Inr{(m, ((keeps, stay), next.then(gs, Ds.Val.byte(v), x, 1n+n, d, ls, Ds.Here.with(h, m))))}

def none.goes(+gs: Cl.Funs(), n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +l: Mr.Lw, +bl: Mr.Below(h, l), +ag: Mr.Same.funs(gs, x), +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(Ss.Here.state(h), Rt.L(5n), ls) == Some{w} : Maybe<&2, Nt.Wd>}, +test: {Nt.State.test(Ss.Here.state(h), Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), ls) == Some{False{}} : Maybe<&2, Bool>}) -> Goes(gs, x, h, a, k, l, n, d, ls, v, Mr.Runs(gs, n, Own.Byte.ins(d), ls, h)):
  match n:
    case 0n:
      Inl{(Sr.res.fix(Nt.State.test(Ss.Here.state(h), Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), ls), False{}, Nt.State.exp(Ss.Here.state(h), Rt.L(5n), ls), u => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, u), Ss.Here.state(h), gs), u => Nt.Res.more{}, test), {==})}
    case 1n+(+p):
      +r1 = Ss.Helper.run(x, p, Rt.Rt.byte(), [w], h)
      +one = Sr.run.fix.call(p, Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), Rt.L(5n), Rt.Rt.byte(), [Rt.L(5n)], d, ls, Ss.Here.state(h), gs, [w], r1, test, Rk.exps.con(h, Rt.L(5n), Nil{}, ls, w, Nil{}, ev, Rk.exps.nil(h, ls)), Mr.helper(gs, x, ag, p, Rt.Rt.byte(), [w], Ss.Here.state(h), {==}))
      %Equal.sym(Nt.Res, Mr.Runs(gs, 1n+p, Own.Byte.ins(d), ls, h), Next(gs, x, 1n+p, d, ls, r1), one) : Goes(gs, x, h, a, k, l, 1n+p, d, ls, v, _)
      call.goes(gs, x, h, a, k, l, p, d, ls, v, r1, Bt.byte.apart(x, fine, h, live, spare, v, term, good, w, holds, a, k, past, p),
        Bt.byte.apart(x, fine, h, live, spare, v, term, good, w, holds, Mr.Lw.at(l), Mr.Lw.count(l), Mr.below.apart(h, l, bl), p))

# yes: v is a byte itself
def goes.if(+gs: Cl.Funs(), yes: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +j: Sv.Ad, +holds: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, j)), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +l: Mr.Lw, +bl: Mr.Below(h, l), +ag: Mr.Same.funs(gs, x), +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>,
  +ev: {Nt.State.exp(Ss.Here.state(h), Rt.L(5n), ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +num: {Fl.Val.is_num(Nt.Num.word{8n}, v) == yes : Bool}, +test: {Nt.State.test(Ss.Here.state(h), Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), ls) == Some{yes} : Maybe<&2, Bool>}) ->
  Goes(gs, x, h, a, k, l, n, d, ls, v, Mr.Runs(gs, n, Own.Byte.ins(d), ls, h)):
  match yes:
    case True{}:
      +w = Sv.Val.word(v, j)
      own.goes(gs, x, h, a, k, l, n, d, ls, v, w, Mr.Runs(gs, n, Own.Byte.ins(d), ls, h), Sr.run.fix.has(n, Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), Sl.Exp.any(), Rt.L(5n), Rt.Rt.byte(), [Rt.L(5n)], d, ls, Ss.Here.state(h), gs, w, test, ev), Own.num.byte(v, j, num), Co.with.self(x, h, live, a, k))
    case False{}:
      none.goes(gs, n, x, fine, h, live, spare, v, term, good, Sv.Val.word(v, j), holds, a, k, past, l, bl, ag, d, ls, ev, test)

# LEMMA: the local 5 has the word w of the value v: the code d gets the byte that v is
def goes(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +spare: Ds.Here.spare(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +a: Nat, +k: Nat, +past: Ds.Here.apart(h, a, k), +l: Mr.Lw, +bl: Mr.Below(h, l), +ag: Mr.Same.funs(gs, x), +n: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w),
  +ev: {Nt.State.exp(Ss.Here.state(h), Rt.L(5n), ls) == Some{w} : Maybe<&2, Nt.Wd>}, o: Hp.Ex(Sv.Ad, j => {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd})) -> Goes(gs, x, h, a, k, l, n, d, ls, v, Mr.Runs(gs, n, Own.Byte.ins(d), ls, h)):
  (+j, ew1) = o
  +ew = {ew1 : {w == Sv.Tree.word(Re.Tree.of(v), j) : Nt.Wd}}
  +hj = {(%ew : Ss.Here.holds(h, Re.Tree.of(v), _); holds) : Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, j))}
  +ej = {(%ew : {Nt.State.exp(Ss.Here.state(h), Rt.L(5n), ls) == Some{_} : Maybe<&2, Nt.Wd>}; ev) : {Nt.State.exp(Ss.Here.state(h), Rt.L(5n), ls) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}}
  goes.if(gs, Fl.Val.is_num(Nt.Num.word{8n}, v), x, fine, h, live, spare, v, term, good, j, hj, a, k, past, l, bl, ag, n, d, ls, ej, {==},
    Rk.test.one(h, Nt.Test.num{Nt.Num.word{8n}}, Rt.L(5n), ls, Sv.Val.word(v, j), Fl.Val.is_num(Nt.Num.word{8n}, v), ej, Sv.test.num(v, Nt.Num.word{8n}, j, Nt.Wd.none{}, term)))
