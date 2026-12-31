# tree_near.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./tree_kit.bend as TkQ
import ../tree_near.bend as Me9
import ./rt_kit.bend as RkQ
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../sim_spec.bend as Ss
import ../tree_num.bend as Tn
import ../tree_spec.bend as Ts
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./tree_size.bend as TzQ
import ./sim_spec.bend as SsQ
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../../Shared/proofs/nums.bend as Nu
import ../tree_size.bend as Tz
import ../rel.bend as Re
import ../../impl.bend as Sl
import ../tree_kit.bend as Tk
import ../sim_run.bend as Sr
import ./tree_spec.bend as TsQ
import ./tree_run.bend as TuQ
import ./tree_at.bend as TaQ
import ../../../../Shared/proofs/double.bend as Dou
import ../tree_at.bend as Ta
import ../tree_run.bend as Tu
import ../tree_view.bend as Tv
import ./tree_view.bend as TvQ
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Runtime/proofs/arr_fast.bend as Aq
import ../walk_fast.bend as Fa
import ../../../../Shared/proofs/sums.bend as U
import ../walk_val.bend as W
import ../tree_put.bend as Tp
import ./tree_job.bend as JbQ
import ./rt_list.bend as RlQ
import ../tree_job.bend as Jb
import ../tree_up.bend as Tup
import ./sim_ctor.bend as Sk2Q
import ./sim_heap.bend as ShQ
import ./tree_put.bend as TpQ
import ../tree_look.bend as Lk
import ./sim_val.bend as SvQ
import ./walk_test.bend as WxQ
import ./walk_fast.bend as FaQ
import ./tree_hop.bend as ThQ
import ./tree_up.bend as TupQ
import ./tree_walk.bend as TdQ

def wrap(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +b: U32, +u: U32, g1: TkQ.Exp.is(own9, h, e, ls, Ts.Wu(b)), g2: TkQ.Exp.is(own9, h, f, ls, Ts.Wu(u))) -> TkQ.Exp.is(own9, h, Rt.Exp.wrap(e, f), ls, Ts.Wu(Me9.At(b, u))):
  RkQ.exp.op(own9, h, Nt.Op.prim{Nt.Prim.u32_and{}}, e, Rt.Op.u32(Nt.Prim.u32_sub{}, f, Rt.One()), ls, Ts.Wu(b), Ts.Wu(U32.sub(u, 1)), Some{Ts.Wu(Me9.At(b, u))}, g1,
    RkQ.exp.op(own9, h, Nt.Op.prim{Nt.Prim.u32_sub{}}, f, Rt.One(), ls, Ts.Wu(u), Ts.Wu(1), Some{Ts.Wu(U32.sub(u, 1))}, g2, TkQ.imm(own9, h, Ts.Wu(1), ls), Tn.word.sub(u, 1)), Me9.word.and(b, U32.sub(u, 1)))

def sized.of(+own9: Ow.Own, +h: Ss.Here, +v: Fl.Val, +n: Nat, +big: Gc.Le(Nu.n32(), n), +r: Nt.Res, s: TzQ.Said(own9, Nu.n31(), 0n, Fl.Val.depth(v), h, n, r)) -> {r == Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), SsQ.Here.state(own9, h)} : Nt.Res}:
  match s:
    case Inl{Tuple{_, l}}:
      K.ff({r == Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), SsQ.Here.state(own9, h)} : Nt.Res}, L.lin([n], L.C{1n}, L.C{0n}, [L.F{L.C{Nu.n32()}, L.V{0n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.C{Nu.n32()}}], (big, (K.lt.le(n, Nu.n32(), l), Unit{})), {==}))
    case Inr{g}:
      (%Tz.up.zero(Fl.Val.depth(v)) : {r == Nt.Res.ret{Ts.Size.wd(Fl.Size.of(_)), SsQ.Here.state(own9, h)} : Nt.Res}; g)

def sized(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat, +big: Gc.Le(Nu.n32(), n)) ->
  {SsQ.Helper.run(own9, x, n, Sl.Rt.tree.size(), [w, Ts.Wu(1)], h) == Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), SsQ.Here.state(own9, h)} : Nt.Res}:
  sized.of(own9, h, v, n, big, SsQ.Helper.run(own9, x, n, Sl.Rt.tree.size(), [w, Ts.Wu(1)], h), TzQ.walk(own9, Nu.n31(), x, fine, h, live, 0n, {==}, v, w, n, fv, holds))

def size.then(+own9: Ow.Own, -p: @-r: Nt.Res -> Data, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat, +big: Gc.Le(Nu.n32(), n), +l: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +g: {Nt.Wds.get(ls, 0n) == Some{w} : Maybe<&2, Nt.Wd>},
  k: p(TkQ.Run(own9, x, 1n+n, Me9.Sized.rest(l, c), Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h))) -> p(TkQ.Run(own9, x, 1n+n, Rt.Tree.sized(Rt.L(0n), l, c), ls, h)):
  +r = {Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), SsQ.Here.state(own9, h)} : Nt.Res}
  Tk.res.same(p, TkQ.Run(own9, x, 1n+n, Rt.Tree.sized(Rt.L(0n), l, c), ls, h), TkQ.Run(own9, x, 1n+n, Me9.Sized.rest(l, c), Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h),
    Sr.run.call(n, Sl.Rt.tree.size(), [Rt.L(0n), Rt.One()], Me9.Sized.rest(l, c), ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), [w, Ts.Wu(1)], r, RkQ.exps.two(own9, h, Rt.L(0n), Rt.One(), ls, w, Ts.Wu(1), TkQ.loc(own9, h, 0n, ls, w, g), TkQ.imm(own9, h, Ts.Wu(1), ls)), sized(own9, x, fine, h, live, v, fv, w, holds, n, big)), k)

def Fd(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +o: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  TsQ.Finds(own9, x, Sl.Row.most(), h, o, r)

def read.go(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +b: U32, +n: Nat, +steps: Gc.Le(Nat.add(Nu.n32(), 12n+TuQ.End(own9, h)), n), +u: U32) ->
  Fd(own9, x, h, Fl.Val.if(Fl.Val.look(v, U32.to_nat(u), U32.to_nat(Me9.At(b, u))), Fl.Val.look(v, U32.to_nat(u), U32.to_nat(Me9.At(b, u)))), TkQ.Run(own9, x, 1n+n, Me9.Read.go(), [w, Ts.Wu(b), Ts.Wu(u)], h)):
  +o = Fl.Val.look(v, U32.to_nat(u), U32.to_nat(Me9.At(b, u)))
  +ls = {[w, Ts.Wu(b), Ts.Wu(u)] : List<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.if(o, o), o, Me9.if.same(o)) : Fd(own9, x, h, _, TkQ.Run(own9, x, 1n+n, Me9.Read.go(), ls, h))
  TkQ.go(own9, r => Fd(own9, x, h, o, r), x, n, Sl.Rt.tree.at(), [Rt.L(0n), Rt.L(2n), Rt.Exp.wrap(Rt.L(1n), Rt.L(2n))], ls, h, [w, Ts.Wu(u), Ts.Wu(Me9.At(b, u))],
    RkQ.exps.con(own9, h, Rt.L(0n), [Rt.L(2n), Rt.Exp.wrap(Rt.L(1n), Rt.L(2n))], ls, w, [Ts.Wu(u), Ts.Wu(Me9.At(b, u))], TkQ.loc(own9, h, 0n, ls, w, {==}),
      RkQ.exps.two(own9, h, Rt.L(2n), Rt.Exp.wrap(Rt.L(1n), Rt.L(2n)), ls, Ts.Wu(u), Ts.Wu(Me9.At(b, u)), TkQ.loc(own9, h, 2n, ls, Ts.Wu(u), {==}), wrap(own9, h, Rt.L(1n), Rt.L(2n), ls, b, u, TkQ.loc(own9, h, 1n, ls, Ts.Wu(b), {==}), TkQ.loc(own9, h, 2n, ls, Ts.Wu(u), {==})))),
    (%Ta.all.args(w, u, Me9.At(b, u)) : Fd(own9, x, h, o, SsQ.Helper.run(own9, x, n, Sl.Rt.tree.at(), _, h));
      TaQ.walk(own9, Nu.n32(), n, x, fine, h, live, room, v, fv, w, holds, U32.to_nat(u), U32.to_nat(Me9.At(b, u)), Dou.fits.u32(u), Dou.fits.u32(u), Dou.fits.u32(Me9.At(b, u)), steps)))

def read.sized(+own9: Ow.Own, m: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +b: U32, +n: Nat, +steps: Gc.Le(Nat.add(Nu.n32(), 12n+TuQ.End(own9, h)), n), s: Tv.Sized(m)) ->
  Fd(own9, x, h, Me9.Read(m, v, b), TkQ.Run(own9, x, 1n+n, Me9.Sized.rest(2n, Me9.Read.go()), [w, Ts.Wu(b), Ts.Size.wd(m)], h)):
  match s:
    case Inl{e}:
      +ls = {[w, Ts.Wu(b), Nt.Wd.nil{}] : List<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Fl.Val>, m, None{}, e) : Fd(own9, x, h, Me9.Read(_, v, b), TkQ.Run(own9, x, 1n+n, Me9.Sized.rest(2n, Me9.Read.go()), [w, Ts.Wu(b), Ts.Size.wd(_)], h))
      TkQ.one(own9, r => Fd(own9, x, h, None{}, r), x, 1n+n, True{}, Nt.Test.nil{}, Rt.L(2n), Tu.None.code(), Me9.Read.go(), ls, h, Nt.Wd.nil{}, TkQ.loc(own9, h, 2n, ls, Nt.Wd.nil{}, {==}), {==}, TuQ.none.run(own9, x, 1n+n, Sl.Row.most(), ls, h, live, None{}, {==}))
    case Inr{Tuple{+u, e}}:
      +ls = {[w, Ts.Wu(b), Ts.Wu(u)] : List<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Fl.Val>, m, Some{Fl.Val.u32{u}}, e) : Fd(own9, x, h, Me9.Read(_, v, b), TkQ.Run(own9, x, 1n+n, Me9.Sized.rest(2n, Me9.Read.go()), [w, Ts.Wu(b), Ts.Size.wd(_)], h))
      TkQ.one(own9, r => Fd(own9, x, h, Me9.Read(Some{Fl.Val.u32{u}}, v, b), r), x, 1n+n, False{}, Nt.Test.nil{}, Rt.L(2n), Tu.None.code(), Me9.Read.go(), ls, h, Ts.Wu(u), TkQ.loc(own9, h, 2n, ls, Ts.Wu(u), {==}), Me9.nil.not(u),
        read.go(own9, x, fine, h, live, room, v, fv, w, holds, b, n, steps, u))

def read.flat(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +b: U32, +n: Nat, +steps: Gc.Le(11n+TuQ.End(own9, h), n), g: TvQ.Flat(own9, x, h, v, w)) ->
  Fd(own9, x, h, Me9.Read(Fl.Val.size(v), v, b), TkQ.Run(own9, x, n, Me9.Read.code(), [w, Ts.Wu(b)], h)):
  match g:
    case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{+sees, Tuple{+len, Tuple{+deep, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}}:
      +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
      +op = {(sees, (len, (deep, (el, (ea, (ist, tree)))))) : Fa.Opened(v, ds, p, s, k, sh, es, t)}
      +w1 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
      +ls = {[w1, Ts.Wu(b)] : List<&2, Nt.Wd>}
      +u = U.U(W.Size(k))
      +i = U32.to_nat(Me9.At(b, u))
      +fk = {Tn.fits.pow(k, Tv.deep.lt(k, deep)) : W.Fits(W.Size(k))}
      +o = Fl.Val.look(v, W.Size(k), i)
      %Equal.sym(Nt.Wd, w, w1, ew) : Fd(own9, x, h, Me9.Read(Fl.Val.size(v), v, b), TkQ.Run(own9, x, n, Me9.Read.code(), [_, Ts.Wu(b)], h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{W.Num(W.Size(k))}, Tv.size.flat(v, ds, p, s, k, sh, es, t, op)) : Fd(own9, x, h, Me9.Read(_, v, b), TkQ.Run(own9, x, n, Me9.Read.code(), ls, h))
      %Equal.sym(Nat, U32.to_nat(u), W.Size(k), Fa.to.fits(W.Size(k), fk)) : Fd(own9, x, h, Fl.Val.if(Fl.Val.look(v, _, i), Fl.Val.look(v, _, i)), TkQ.Run(own9, x, n, Me9.Read.code(), ls, h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.if(o, o), o, Me9.if.same(o)) : Fd(own9, x, h, _, TkQ.Run(own9, x, n, Me9.Read.code(), ls, h))
      TkQ.one(own9, r => Fd(own9, x, h, o, r), x, n, True{}, Nt.Test.arr{}, Rt.L(0n), Me9.Read.flat(), Rt.Tree.sized(Rt.L(0n), 2n, Me9.Read.go()), ls, h, w1, TkQ.loc(own9, h, 0n, ls, w1, {==}), {==},
        TkQ.let(own9, r => Fd(own9, x, h, o, r), x, n, Rt.Exp.wrap(Rt.L(1n), Sl.Exp.count(Rt.L(0n))), Aq.Read.code(), ls, h, Ts.Wu(Me9.At(b, u)), wrap(own9, h, Rt.L(1n), Sl.Exp.count(Rt.L(0n)), ls, b, u, TkQ.loc(own9, h, 1n, ls, Ts.Wu(b), {==}), TkQ.count(own9, h, Rt.L(0n), ls, p, s, k, uw, TkQ.loc(own9, h, 0n, ls, w1, {==}))),
          (%Ta.u.word(Me9.At(b, u)) : Fd(own9, x, h, o, TkQ.Run(own9, x, n, Aq.Read.code(), [w1, Ts.Wu(b), _], h));
            TaQ.flat.read(own9, x, fine, h, live, room, ds, f, v, good, p, s, k, uw, sh, es, t, op, i, Dou.fits.u32(Me9.At(b, u)), Me9.at.lt(b, W.Size(k), fk, Tn.size.some(k)), Ts.Wu(b), n, steps))))

def read.view(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +fv: Tk.Fine(v), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +b: U32, +n: Nat, +steps: Gc.Le(Nat.add(Nu.n32(), 12n+TuQ.End(own9, h)), n), z: TvQ.View(own9, x, h, v, w)) ->
  Fd(own9, x, h, Me9.Read(Fl.Val.size(v), v, b), TkQ.Run(own9, x, 1n+n, Me9.Read.code(), [w, Ts.Wu(b)], h)):
  match z:
    case Inl{+deep}:
      +ls = {[w, Ts.Wu(b)] : List<&2, Nt.Wd>}
      TkQ.one(own9, r => Fd(own9, x, h, Me9.Read(Fl.Val.size(v), v, b), r), x, 1n+n, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Read.flat(), Rt.Tree.sized(Rt.L(0n), 2n, Me9.Read.go()), ls, h, w, TkQ.loc(own9, h, 0n, ls, w, {==}), deep,
        size.then(own9, r => Fd(own9, x, h, Me9.Read(Fl.Val.size(v), v, b), r), x, fine, h, live, v, fv, w, holds, n, L.lin([TuQ.End(own9, h), n], L.C{Nu.n32()}, L.V{1n}, [L.F{L.P{L.C{Nu.n32()}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], (steps, Unit{}), {==}), 2n, Me9.Read.go(), ls, {==},
          read.sized(own9, Fl.Val.size(v), x, fine, h, live, room, v, fv, w, holds, b, n, steps, Tv.sized(v))))
    case Inr{g}:
      read.flat(own9, x, fine, h, live, room, v, good, w, b, 1n+n, L.lin([TuQ.End(own9, h), n], L.P{L.C{11n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.P{L.C{Nu.n32()}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], (steps, Unit{}), {==}), g)

def TsQ.near(own9, x, fine, h, live, room, v, term, good, b, w, holds, n):
  +m = Tu.Most(x)
  TuQ.later(own9, x, Sl.Row.most(), h, Me9.Read(Fl.Val.size(v), v, b), n, Sl.Rt.near.at(), [w, Ts.Wu(b)],
    TkQ.fun(own9, r => Fd(own9, x, h, Me9.Read(Fl.Val.size(v), v, b), r), x, 1n+Tp.Less(m), Sl.Rt.near.at(), 2n, Me9.Read.code(), [w, Ts.Wu(b)], h, Tk.near.at.found(x), {==},
      read.view(own9, x, fine, h, live, room, v, (term, good), good, w, holds, b, Tp.Less(m), Me9.few(m, TuQ.End(own9, h), TuQ.end.max(own9, x, h, live)), TvQ.view(own9, x, h, live, v, term, good, w, holds))))

def Fw(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +o: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  TsQ.Finds(own9, x, Tp.Room(), h, o, r)

def Given(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd) -> Data:
  Gc.And(SsQ.Here.live(own9, x, h), Gc.And(Ss.Here.room(h, Nu.n141()), Gc.And(Tk.Fine(v), Gc.And(SsQ.Here.holds(own9, h, Re.Tree.of(v), w), Gc.And(Ss.T(Re.Val.is_good(y, Re.Place.value{})), SsQ.Here.holds(own9, h, Re.Tree.of(y), uy))))))

def given.live(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(own9, x, h, v, w, y, uy)) -> SsQ.Here.live(own9, x, h):
  (a, _) = g
  a

def given.room(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(own9, x, h, v, w, y, uy)) -> Ss.Here.room(h, Nu.n141()):
  (_, (a, _)) = g
  a

def given.fv(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(own9, x, h, v, w, y, uy)) -> Tk.Fine(v):
  (_, (_, (a, _))) = g
  a

def given.holds(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(own9, x, h, v, w, y, uy)) -> SsQ.Here.holds(own9, h, Re.Tree.of(v), w):
  (_, (_, (_, (a, _)))) = g
  a

def given.fy(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(own9, x, h, v, w, y, uy)) -> Ss.T(Re.Val.is_good(y, Re.Place.value{})):
  (_, (_, (_, (_, (a, _))))) = g
  a

def given.holdsy(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(own9, x, h, v, w, y, uy)) -> SsQ.Here.holds(own9, h, Re.Tree.of(y), uy):
  (_, (_, (_, (_, (_, a))))) = g
  a

def ok.job(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +n: Nat, +fn: W.Fits(n), +i: Nat, +fi: W.Fits(i), +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n133()), +fv: Tk.Fine(v), +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +fy: Tk.Fine(y), +holdsy: SsQ.Here.holds(own9, h, Re.Tree.of(y), uy)) -> JbQ.Ok(own9, x, Tp.Job(h, v, w, n, i, y, uy, Tp.Less(Tu.Most(x)))):
  (live, (holds, (holdsy, (RlQ.nil.holds(own9, h), (fv, (fy, (Unit{}, (fn, (fn, (fi, (Tp.Lots(Tu.Most(x)), (Tp.big(Tu.Most(x)), room))))))))))))

def lost.up(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, live: SsQ.Here.live(own9, x, k), after: SsQ.Here.after(own9, Sl.Row.most(), h, k)) -> Fw(own9, x, h, None{}, Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, k)}):
  (k, ({==}, (live, JbQ.after.le(own9, 8n, Tp.Room(), h, k, {==}, after))))

def down.exps(+own9: Ow.Own, +k: Ss.Here, +w: Nt.Wd, +b: U32, +uy: Nt.Wd, +u: U32, +z: Nt.Wd) -> {Nt.State.exps(SsQ.Here.state(own9, k), Me9.Down.es(), Me9.Ls(w, b, uy, u, z)) == Some{[w, Ts.Wu(u), Ts.Wu(Me9.At(b, u)), uy, Nt.Wd.nil{}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  +ls = Me9.Ls(w, b, uy, u, z)
  RkQ.exps.con(own9, k, Rt.L(0n), [Rt.L(3n), Rt.Exp.wrap(Rt.L(1n), Rt.L(3n)), Rt.L(2n), Rt.W(Nt.Wd.nil{})], ls, w, [Ts.Wu(u), Ts.Wu(Me9.At(b, u)), uy, Nt.Wd.nil{}], TkQ.loc(own9, k, 0n, ls, w, {==}),
    RkQ.exps.con(own9, k, Rt.L(3n), [Rt.Exp.wrap(Rt.L(1n), Rt.L(3n)), Rt.L(2n), Rt.W(Nt.Wd.nil{})], ls, Ts.Wu(u), [Ts.Wu(Me9.At(b, u)), uy, Nt.Wd.nil{}], TkQ.loc(own9, k, 3n, ls, Ts.Wu(u), {==}),
      RkQ.exps.con(own9, k, Rt.Exp.wrap(Rt.L(1n), Rt.L(3n)), [Rt.L(2n), Rt.W(Nt.Wd.nil{})], ls, Ts.Wu(Me9.At(b, u)), [uy, Nt.Wd.nil{}], wrap(own9, k, Rt.L(1n), Rt.L(3n), ls, b, u, TkQ.loc(own9, k, 1n, ls, Ts.Wu(b), {==}), TkQ.loc(own9, k, 3n, ls, Ts.Wu(u), {==})),
        RkQ.exps.two(own9, k, Rt.L(2n), Rt.W(Nt.Wd.nil{}), ls, uy, Nt.Wd.nil{}, TkQ.loc(own9, k, 2n, ls, uy, {==}), TkQ.imm(own9, k, Nt.Wd.nil{}, ls)))))

def write.down(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +k: Ss.Here, +after: SsQ.Here.after(own9, Sl.Row.most(), h, k), +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +a: U32, +i: U32, +ok: JbQ.Ok(own9, x, Tp.Job(k, v, w, U32.to_nat(a), U32.to_nat(i), y, uy, Tp.Less(Tu.Most(x))))) ->
  Fw(own9, x, h, Fl.Val.write(v, U32.to_nat(a), U32.to_nat(i), y), SsQ.Helper.run(own9, x, Tp.Less(Tu.Most(x)), Rt.Rt.tree.down(), [w, Ts.Wu(a), Ts.Wu(i), uy, Nt.Wd.nil{}], k)):
  +q = Tp.Less(Tu.Most(x))
  +o = Fl.Val.write(v, U32.to_nat(a), U32.to_nat(i), y)
  %Me9.down.args(w, a, i, uy) : Fw(own9, x, h, o, SsQ.Helper.run(own9, x, q, Rt.Rt.tree.down(), _, k))
  +r = SsQ.Helper.run(own9, x, q, Rt.Rt.tree.down(), [w, Tn.Wn(U32.to_nat(a)), Tn.Wn(U32.to_nat(i)), uy, Nt.Wd.nil{}], k)
  %Jb.plug.nil(o) : Fw(own9, x, h, _, r)
  JbQ.finds.after(own9, x, 8n, Nu.n133(), Tp.Room(), h, k, Tup.Plug.maybe(Nil{}, o), r, after, {==}, JbQ.down(own9, x, fine, Tp.Job(k, v, w, U32.to_nat(a), U32.to_nat(i), y, uy, q), ok))

def write.then(+own9: Ow.Own, o: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(own9, x, h, v, w, y, uy), +b: U32, +u: U32, +r: Nt.Res, +t: Me9.Term(y, o), g: TsQ.Finds(own9, x, Sl.Row.most(), h, o, r)) ->
  Fw(own9, x, h, Fl.Val.if(o, Fl.Val.write(v, U32.to_nat(u), U32.to_nat(Me9.At(b, u)), y)), Nt.Res.then(r, z => s => Nt.Ins.run(1n+Tp.Less(Tu.Most(x)), Me9.Write.last(), Me9.Ls(w, b, uy, u, z), s, Ss.Fix.fs(x)))):
  match o g:
    case Some{+v0} Tuple{Tuple{+term, _}, Tuple{+z, Tuple{+k, Tuple{e, Tuple{+live, Tuple{+after, holds0}}}}}}:
      +room = {given.room(own9, x, h, v, w, y, uy, given) : Ss.Here.room(h, Nu.n141())}
      +fv = {given.fv(own9, x, h, v, w, y, uy, given) : Tk.Fine(v)}
      +holds = {given.holds(own9, x, h, v, w, y, uy, given) : SsQ.Here.holds(own9, h, Re.Tree.of(v), w)}
      +fy = {(Me9.term.of(Fl.Val.is_term(y), t), given.fy(own9, x, h, v, w, y, uy, given)) : Tk.Fine(y)}
      +holdsy = {given.holdsy(own9, x, h, v, w, y, uy, given) : SsQ.Here.holds(own9, h, Re.Tree.of(y), uy)}
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +ls = Me9.Ls(w, b, uy, u, z)
      +o1 = Fl.Val.write(v, U32.to_nat(u), U32.to_nat(Me9.At(b, u)), y)
      +has = {holds0 : SsQ.Here.holds(own9, k, Re.Tree.of(v0), z)}
      %Equal.sym(Nt.Res, r, Nt.Res.ret{z, SsQ.Here.state(own9, k)}, e) : Fw(own9, x, h, o1, Nt.Res.then(_, z => s => Nt.Ins.run(n, Me9.Write.last(), Me9.Ls(w, b, uy, u, z), s, Ss.Fix.fs(x))))
      TkQ.one(own9, r => Fw(own9, x, h, o1, r), x, n, False{}, Nt.Test.none{}, Rt.L(4n), Tu.None.code(), Rt.Go(Rt.Rt.tree.down(), Me9.Down.es()), ls, k, z, TkQ.loc(own9, k, 4n, ls, z, {==}), Me9.not.none(z, Sk2Q.some.word(own9, v0, z, k, term, has)),
        TkQ.go(own9, r => Fw(own9, x, h, o1, r), x, Tp.Less(Tu.Most(x)), Rt.Rt.tree.down(), Me9.Down.es(), ls, k, [w, Ts.Wu(u), Ts.Wu(Me9.At(b, u)), uy, Nt.Wd.nil{}], down.exps(own9, k, w, b, uy, u, z),
          write.down(own9, x, fine, h, k, after, v, w, y, uy, u, Me9.At(b, u),
            ok.job(own9, x, k, v, w, y, uy, U32.to_nat(u), Dou.fits.u32(u), U32.to_nat(Me9.At(b, u)), Dou.fits.u32(Me9.At(b, u)), live, ShQ.room.after(own9, 8n, h, k, after, Nu.n133(), room), fv, ShQ.keep(own9, 8n, h, k, after, Re.Tree.of(v), w, holds), fy, ShQ.keep(own9, 8n, h, k, after, Re.Tree.of(y), uy, holdsy)))))
    case None{} Tuple{+k, Tuple{e, Tuple{live, after}}}:
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +ls = Me9.Ls(w, b, uy, u, Nt.Wd.none{})
      %Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, k)}, e) : Fw(own9, x, h, None{}, Nt.Res.then(_, z => s => Nt.Ins.run(n, Me9.Write.last(), Me9.Ls(w, b, uy, u, z), s, Ss.Fix.fs(x))))
      TkQ.one(own9, r => Fw(own9, x, h, None{}, r), x, n, True{}, Nt.Test.none{}, Rt.L(4n), Tu.None.code(), Rt.Go(Rt.Rt.tree.down(), Me9.Down.es()), ls, k, Nt.Wd.none{}, TkQ.loc(own9, k, 4n, ls, Nt.Wd.none{}, {==}), {==},
        TkQ.ret(own9, r => Fw(own9, x, h, None{}, r), x, n, Rt.W(Nt.Wd.none{}), ls, k, Nt.Wd.none{}, TkQ.imm(own9, k, Nt.Wd.none{}, ls), lost.up(own9, x, h, k, live, after)))

def write.go(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(own9, x, h, v, w, y, uy), +b: U32, +u: U32, +t: Me9.Term(y, Me9.Read(Some{Fl.Val.u32{u}}, v, b))) ->
  Fw(own9, x, h, Me9.Write(Some{Fl.Val.u32{u}}, v, b, y), TkQ.Run(own9, x, 1n+Tp.Less(Tu.Most(x)), Me9.Write.go(), [w, Ts.Wu(b), uy, Ts.Wu(u)], h)):
  +live = {given.live(own9, x, h, v, w, y, uy, given) : SsQ.Here.live(own9, x, h)}
  +room = {given.room(own9, x, h, v, w, y, uy, given) : Ss.Here.room(h, Nu.n141())}
  +fv = {given.fv(own9, x, h, v, w, y, uy, given) : Tk.Fine(v)}
  +holds = {given.holds(own9, x, h, v, w, y, uy, given) : SsQ.Here.holds(own9, h, Re.Tree.of(v), w)}
  +q = Tp.Less(Tu.Most(x))
  +ls = {[w, Ts.Wu(b), uy, Ts.Wu(u)] : List<&2, Nt.Wd>}
  +ws = {[w, Ts.Wu(u), Ts.Wu(Me9.At(b, u))] : List<&2, Nt.Wd>}
  +o = Fl.Val.look(v, U32.to_nat(u), U32.to_nat(Me9.At(b, u)))
  +r = SsQ.Helper.run(own9, x, q, Sl.Rt.tree.at(), ws, h)
  +big = {Me9.few(Tu.Most(x), TuQ.End(own9, h), TuQ.end.max(own9, x, h, live)) : Gc.Le(Nat.add(Nu.n32(), 12n+TuQ.End(own9, h)), q)}
  Tk.res.same(a => Fw(own9, x, h, Me9.Write(Some{Fl.Val.u32{u}}, v, b, y), a), TkQ.Run(own9, x, 1n+q, Me9.Write.go(), ls, h), Nt.Res.then(r, z => s => Nt.Ins.run(1n+q, Me9.Write.last(), Me9.Ls(w, b, uy, u, z), s, Ss.Fix.fs(x))),
    Sr.run.call(q, Sl.Rt.tree.at(), Me9.Look.es(), Me9.Write.last(), ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), ws, r,
      RkQ.exps.con(own9, h, Rt.L(0n), [Rt.L(3n), Rt.Exp.wrap(Rt.L(1n), Rt.L(3n))], ls, w, [Ts.Wu(u), Ts.Wu(Me9.At(b, u))], TkQ.loc(own9, h, 0n, ls, w, {==}),
        RkQ.exps.two(own9, h, Rt.L(3n), Rt.Exp.wrap(Rt.L(1n), Rt.L(3n)), ls, Ts.Wu(u), Ts.Wu(Me9.At(b, u)), TkQ.loc(own9, h, 3n, ls, Ts.Wu(u), {==}), wrap(own9, h, Rt.L(1n), Rt.L(3n), ls, b, u, TkQ.loc(own9, h, 1n, ls, Ts.Wu(b), {==}), TkQ.loc(own9, h, 3n, ls, Ts.Wu(u), {==})))), {==}),
    write.then(own9, o, x, fine, h, v, w, y, uy, given, b, u, r, Me9.term.if(y, o, t),
      (%Ta.all.args(w, u, Me9.At(b, u)) : Fd(own9, x, h, o, SsQ.Helper.run(own9, x, q, Sl.Rt.tree.at(), _, h));
        TaQ.walk(own9, Nu.n32(), q, x, fine, h, live, Jb.room.le(h, 8n, Nu.n141(), {==}, room), v, fv, w, holds, U32.to_nat(u), U32.to_nat(Me9.At(b, u)), Dou.fits.u32(u), Dou.fits.u32(u), Dou.fits.u32(Me9.At(b, u)), big))))

def write.sized(+own9: Ow.Own, m: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(own9, x, h, v, w, y, uy), +b: U32, +t: Me9.Term(y, Me9.Read(m, v, b)), s: Tv.Sized(m)) ->
  Fw(own9, x, h, Me9.Write(m, v, b, y), TkQ.Run(own9, x, 1n+Tp.Less(Tu.Most(x)), Me9.Sized.rest(3n, Me9.Write.go()), [w, Ts.Wu(b), uy, Ts.Size.wd(m)], h)):
  match s:
    case Inl{e}:
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +ls = {[w, Ts.Wu(b), uy, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
      +live = {given.live(own9, x, h, v, w, y, uy, given) : SsQ.Here.live(own9, x, h)}
      %Equal.sym(Maybe<&2, Fl.Val>, m, None{}, e) : Fw(own9, x, h, Me9.Write(_, v, b, y), TkQ.Run(own9, x, n, Me9.Sized.rest(3n, Me9.Write.go()), [w, Ts.Wu(b), uy, Ts.Size.wd(_)], h))
      TkQ.one(own9, r => Fw(own9, x, h, None{}, r), x, n, True{}, Nt.Test.nil{}, Rt.L(3n), Tu.None.code(), Me9.Write.go(), ls, h, Nt.Wd.nil{}, TkQ.loc(own9, h, 3n, ls, Nt.Wd.nil{}, {==}), {==}, TuQ.none.run(own9, x, n, Tp.Room(), ls, h, live, None{}, {==}))
    case Inr{Tuple{+u, e0}}:
      +e = {e0 : {m == Some{Fl.Val.u32{u}} : Maybe<&2, Fl.Val>}}
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +ls = {[w, Ts.Wu(b), uy, Ts.Wu(u)] : List<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Fl.Val>, m, Some{Fl.Val.u32{u}}, e) : Fw(own9, x, h, Me9.Write(_, v, b, y), TkQ.Run(own9, x, n, Me9.Sized.rest(3n, Me9.Write.go()), [w, Ts.Wu(b), uy, Ts.Size.wd(_)], h))
      TkQ.one(own9, r => Fw(own9, x, h, Me9.Write(Some{Fl.Val.u32{u}}, v, b, y), r), x, n, False{}, Nt.Test.nil{}, Rt.L(3n), Tu.None.code(), Me9.Write.go(), ls, h, Ts.Wu(u), TkQ.loc(own9, h, 3n, ls, Ts.Wu(u), {==}), Me9.nil.not(u),
        write.go(own9, x, fine, h, v, w, y, uy, given, b, u, (%e : Me9.Term(y, Me9.Read(_, v, b)); t)))

def write.flat(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(own9, x, h, v, w, y, uy), +b: U32, +t0: Me9.Term(y, Me9.Read(Fl.Val.size(v), v, b)), g: TvQ.Flat(own9, x, h, v, w)) ->
  Fw(own9, x, h, Me9.Write(Fl.Val.size(v), v, b, y), TkQ.Run(own9, x, 1n+Tp.Less(Tu.Most(x)), Me9.Write.code(), [w, Ts.Wu(b), uy], h)):
  match g:
    case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{+sees, Tuple{+len, Tuple{+deep, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}}:
      +live = {given.live(own9, x, h, v, w, y, uy, given) : SsQ.Here.live(own9, x, h)}
      +room = {given.room(own9, x, h, v, w, y, uy, given) : Ss.Here.room(h, Nu.n141())}
      +fv = {given.fv(own9, x, h, v, w, y, uy, given) : Tk.Fine(v)}
      +holds = {given.holds(own9, x, h, v, w, y, uy, given) : SsQ.Here.holds(own9, h, Re.Tree.of(v), w)}
      +holdsy = {given.holdsy(own9, x, h, v, w, y, uy, given) : SsQ.Here.holds(own9, h, Re.Tree.of(y), uy)}
      +tree = {tree0 : {Re.Tree.of(W.Tr.val(t)) == A.Els.tree(sh, k, s, es) : Gc.Tree}}
      +op = {(sees, (len, (deep, (el, (ea, (ist, tree)))))) : Fa.Opened(v, ds, p, s, k, sh, es, t)}
      +w1 = {Nt.Wd.arr{p, s, k, uw} : Nt.Wd}
      +ls = {[w1, Ts.Wu(b), uy] : List<&2, Nt.Wd>}
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +u = U.U(W.Size(k))
      +i = U32.to_nat(Me9.At(b, u))
      +fk = {Tn.fits.pow(k, Tv.deep.lt(k, deep)) : W.Fits(W.Size(k))}
      +lt = {Me9.at.lt(b, W.Size(k), fk, Tn.size.some(k)) : Tn.Lt(i, W.Size(k))}
      +v1 = W.Tr.val(t)
      +o = Fl.Val.write(v1, W.Size(k), i, y)
      +hit = {(%Equal.sym(Fl.Val, v, v1, ea) : {Fl.Val.look(_, W.Size(k), i) == Some{W.Tr.at(k, t, i)} : Maybe<&2, Fl.Val>}; Lk.look.hit(k, t, ist, i, lt)) : {Fl.Val.look(v, W.Size(k), i) == Some{W.Tr.at(k, t, i)} : Maybe<&2, Fl.Val>}}
      +fy = {(Me9.flat.term(y, v, k, u, b, W.Tr.at(k, t, i), Tv.size.flat(v, ds, p, s, k, sh, es, t, op), Fa.to.fits(W.Size(k), fk), hit, t0), given.fy(own9, x, h, v, w, y, uy, given)) : Tk.Fine(y)}
      +ok = {ok.job(own9, x, h, v, w, y, uy, W.Size(k), fk, i, Dou.fits.u32(Me9.At(b, u)), live, Jb.room.le(h, Nu.n133(), Nu.n141(), {==}, room), fv, holds, fy, holdsy) : JbQ.Ok(own9, x, Tp.Job(h, v, w, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x))))}
      +ok1 = {(%ea : JbQ.Ok(own9, x, Tp.Job(h, _, w, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x)))); ok) : JbQ.Ok(own9, x, Tp.Job(h, v1, w, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x))))}
      +ok2 = {(%ew : JbQ.Ok(own9, x, Tp.Job(h, v1, _, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x)))); ok1) : JbQ.Ok(own9, x, Tp.Job(h, v1, w1, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x))))}
      +good = {K.p2.snd(Ss.T(Fl.Val.is_term(v)), Ss.T(Re.Val.is_good(v, Re.Place.value{})), fv) : Ss.T(Re.Val.is_good(v, Re.Place.value{}))}
      %Equal.sym(Nt.Wd, w, w1, ew) : Fw(own9, x, h, Me9.Write(Fl.Val.size(v), v, b, y), TkQ.Run(own9, x, n, Me9.Write.code(), [_, Ts.Wu(b), uy], h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{W.Num(W.Size(k))}, Tv.size.flat(v, ds, p, s, k, sh, es, t, op)) : Fw(own9, x, h, Me9.Write(_, v, b, y), TkQ.Run(own9, x, n, Me9.Write.code(), ls, h))
      %Equal.sym(Nat, U32.to_nat(u), W.Size(k), Fa.to.fits(W.Size(k), fk)) : Fw(own9, x, h, Fl.Val.if(Fl.Val.look(v, _, i), Fl.Val.write(v, _, i, y)), TkQ.Run(own9, x, n, Me9.Write.code(), ls, h))
      %Equal.sym(Fl.Val, v, v1, ea) : Fw(own9, x, h, Fl.Val.if(Fl.Val.look(_, W.Size(k), i), Fl.Val.write(_, W.Size(k), i, y)), TkQ.Run(own9, x, n, Me9.Write.code(), ls, h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.look(v1, W.Size(k), i), Some{W.Tr.at(k, t, i)}, Lk.look.hit(k, t, ist, i, lt)) : Fw(own9, x, h, Fl.Val.if(_, o), TkQ.Run(own9, x, n, Me9.Write.code(), ls, h))
      TkQ.one(own9, r => Fw(own9, x, h, o, r), x, n, True{}, Nt.Test.arr{}, Rt.L(0n), Me9.Write.flat(), Rt.Tree.sized(Rt.L(0n), 3n, Me9.Write.go()), ls, h, w1, TkQ.loc(own9, h, 0n, ls, w1, {==}), {==},
        TkQ.let(own9, r => Fw(own9, x, h, o, r), x, n, Rt.Exp.wrap(Rt.L(1n), Sl.Exp.count(Rt.L(0n))), Rt.Tree.set(), ls, h, Ts.Wu(Me9.At(b, u)), wrap(own9, h, Rt.L(1n), Sl.Exp.count(Rt.L(0n)), ls, b, u, TkQ.loc(own9, h, 1n, ls, Ts.Wu(b), {==}), TkQ.count(own9, h, Rt.L(0n), ls, p, s, k, uw, TkQ.loc(own9, h, 0n, ls, w1, {==}))),
          (%Ta.u.word(Me9.At(b, u)) : Fw(own9, x, h, o, TkQ.Run(own9, x, n, Rt.Tree.set(), [w1, Ts.Wu(b), uy, _], h));
            TpQ.set.run(own9, x, fine, h, ds, f, p, s, k, uw, sh, es, t, Ts.Wu(b), i, y, uy, Tp.Less(Tu.Most(x)), ok2, sees, len, deep, (ist, ((%ea : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good), tree)), ist, lt))))

def write.view(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(own9, x, h, v, w, y, uy), +b: U32, +t: Me9.Term(y, Me9.Read(Fl.Val.size(v), v, b)), z: TvQ.View(own9, x, h, v, w)) ->
  Fw(own9, x, h, Me9.Write(Fl.Val.size(v), v, b, y), TkQ.Run(own9, x, 1n+Tp.Less(Tu.Most(x)), Me9.Write.code(), [w, Ts.Wu(b), uy], h)):
  match z:
    case Inl{+deep}:
      +live = {given.live(own9, x, h, v, w, y, uy, given) : SsQ.Here.live(own9, x, h)}
      +fv = {given.fv(own9, x, h, v, w, y, uy, given) : Tk.Fine(v)}
      +holds = {given.holds(own9, x, h, v, w, y, uy, given) : SsQ.Here.holds(own9, h, Re.Tree.of(v), w)}
      +q = Tp.Less(Tu.Most(x))
      +ls = {[w, Ts.Wu(b), uy] : List<&2, Nt.Wd>}
      TkQ.one(own9, r => Fw(own9, x, h, Me9.Write(Fl.Val.size(v), v, b, y), r), x, 1n+q, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Write.flat(), Rt.Tree.sized(Rt.L(0n), 3n, Me9.Write.go()), ls, h, w, TkQ.loc(own9, h, 0n, ls, w, {==}), deep,
        size.then(own9, r => Fw(own9, x, h, Me9.Write(Fl.Val.size(v), v, b, y), r), x, fine, h, live, v, fv, w, holds, q, L.lin([TuQ.End(own9, h), q], L.C{Nu.n32()}, L.V{1n}, [L.F{L.P{L.C{Nu.n32()}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], (Me9.few(Tu.Most(x), TuQ.End(own9, h), TuQ.end.max(own9, x, h, live)), Unit{}), {==}), 3n, Me9.Write.go(), ls, {==},
          write.sized(own9, Fl.Val.size(v), x, fine, h, v, w, y, uy, given, b, t, Tv.sized(v))))
    case Inr{g}:
      write.flat(own9, x, fine, h, v, w, y, uy, given, b, t, g)

def TsQ.near_put(own9, x, fine, h, live, room, v, term, good, b, y, termy, goody, w, holds, u, holdsy, n):
  +given = {(live, (Jb.room.le(h, Nu.n141(), Tp.Room(), {==}, room), ((term, good), (holds, (goody, holdsy))))) : Given(own9, x, h, v, w, y, u)}
  TuQ.later(own9, x, Tp.Room(), h, Me9.Write(Fl.Val.size(v), v, b, y), n, Sl.Rt.near.put(), [w, Ts.Wu(b), u],
    TkQ.fun(own9, r => Fw(own9, x, h, Me9.Write(Fl.Val.size(v), v, b, y), r), x, 1n+Tp.Less(Tu.Most(x)), Sl.Rt.near.put(), 3n, Me9.Write.code(), [w, Ts.Wu(b), u], h, Tk.near.put.found(x), {==},
      write.view(own9, x, fine, h, v, w, y, u, given, b, termy, TvQ.view(own9, x, h, live, v, term, good, w, holds))))

def none.view(+own9: Ow.Own, +c: Nt.Ins, +i: Nat, +es: List<&2, Nt.Wd>, +o: Nt.Ins, +a: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +fv: Tk.Fine(v), +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +l: {Nt.Wds.get(Nt.Wds.snoc(Con{w, es}, Nt.Wd.nil{}), i) == Some{Nt.Wd.nil{}} : Maybe<&2, Nt.Wd>}, z: TvQ.View(own9, x, h, v, w)) ->
  TsQ.Finds(own9, x, a, h, None{}, TkQ.Run(own9, x, 1n+Tp.Less(Tu.Most(x)), Rt.If1(Nt.Test.arr{}, Rt.L(0n), o, Rt.Tree.sized(Rt.L(0n), i, c)), Con{w, es}, h)):
  match z:
    case Inl{+deep}:
      +q = Tp.Less(Tu.Most(x))
      +ls = {Con{w, es} : List<&2, Nt.Wd>}
      TkQ.one(own9, r => TsQ.Finds(own9, x, a, h, None{}, r), x, 1n+q, False{}, Nt.Test.arr{}, Rt.L(0n), o, Rt.Tree.sized(Rt.L(0n), i, c), ls, h, w, TkQ.loc(own9, h, 0n, ls, w, {==}), deep,
        size.then(own9, r => TsQ.Finds(own9, x, a, h, None{}, r), x, fine, h, live, v, fv, w, holds, q, L.lin([TuQ.End(own9, h), q], L.C{Nu.n32()}, L.V{1n}, [L.F{L.P{L.C{Nu.n32()}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], (Me9.few(Tu.Most(x), TuQ.End(own9, h), TuQ.end.max(own9, x, h, live)), Unit{}), {==}), i, c, ls, {==},
          (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), None{}, no) : TsQ.Finds(own9, x, a, h, None{}, TkQ.Run(own9, x, 1n+q, Me9.Sized.rest(i, c), Nt.Wds.snoc(ls, Ts.Size.wd(_)), h));
            TkQ.one(own9, r => TsQ.Finds(own9, x, a, h, None{}, r), x, 1n+q, True{}, Nt.Test.nil{}, Rt.L(i), Tu.None.code(), c, Nt.Wds.snoc(ls, Nt.Wd.nil{}), h, Nt.Wd.nil{}, TkQ.loc(own9, h, i, Nt.Wds.snoc(ls, Nt.Wd.nil{}), Nt.Wd.nil{}, l), {==}, TuQ.none.run(own9, x, 1n+q, a, Nt.Wds.snoc(ls, Nt.Wd.nil{}), h, live, None{}, {==})))))
    case Inr{Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es1, Tuple{+t, op}}}}}}}}}}}:
      K.none.some(Fl.Val, TsQ.Finds(own9, x, a, h, None{}, TkQ.Run(own9, x, 1n+Tp.Less(Tu.Most(x)), Rt.If1(Nt.Test.arr{}, Rt.L(0n), o, Rt.Tree.sized(Rt.L(0n), i, c)), Con{w, es}, h)), W.Num(W.Size(k)), Equal.trans(Maybe<&2, Fl.Val>, None{}, Fl.Val.size(v), Some{W.Num(W.Size(k))}, Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), None{}, no), Tv.size.flat(v, ds, p, s, k, sh, es1, t, op)))

def TsQ.near_none(own9, x, fine, h, live, v, term, good, no, w, holds, z, n):
  TuQ.later(own9, x, Sl.Row.most(), h, None{}, n, Sl.Rt.near.at(), [w, z],
    TkQ.fun(own9, r => Fd(own9, x, h, None{}, r), x, 1n+Tp.Less(Tu.Most(x)), Sl.Rt.near.at(), 2n, Me9.Read.code(), [w, z], h, Tk.near.at.found(x), {==},
      none.view(own9, Me9.Read.go(), 2n, [z], Me9.Read.flat(), Sl.Row.most(), x, fine, h, live, v, (term, good), no, w, holds, {==}, TvQ.view(own9, x, h, live, v, term, good, w, holds))))

def TsQ.near_put_none(own9, x, fine, h, live, v, term, good, no, w, holds, z, u, n):
  TuQ.later(own9, x, Tp.Room(), h, None{}, n, Sl.Rt.near.put(), [w, z, u],
    TkQ.fun(own9, r => Fw(own9, x, h, None{}, r), x, 1n+Tp.Less(Tu.Most(x)), Sl.Rt.near.put(), 3n, Me9.Write.code(), [w, z, u], h, Tk.near.put.found(x), {==},
      none.view(own9, Me9.Write.go(), 3n, [z, u], Me9.Write.flat(), Tp.Room(), x, fine, h, live, v, (term, good), no, w, holds, {==}, TvQ.view(own9, x, h, live, v, term, good, w, holds))))
