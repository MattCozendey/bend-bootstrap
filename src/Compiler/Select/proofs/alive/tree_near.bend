# tree_near.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../tree_near.bend as Me9
import ./tree_size.bend as TzQ
import ../../impl.bend as Sl
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../tree_spec.bend as Ts
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../tree_kit.bend as Tk
import ../../../Runtime/impl.bend as Rt
import ../rt_kit.bend as Rk
import ../sim_run.bend as Sr
import ./tree_spec.bend as TsQ
import ./tree_at.bend as TaQ
import ../tree_at.bend as Ta
import ../tree_run.bend as Tu
import ../../../../Shared/proofs/double.bend as Dou
import ./tree_run.bend as TuQ
import ../tree_view.bend as Tv
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Runtime/proofs/arr_fast.bend as Aq
import ../../../../Shared/proofs/sums.bend as U
import ../walk_val.bend as W
import ../walk_fast.bend as Fa
import ../tree_num.bend as Tn
import ../../../Runtime/proofs/gc_lin.bend as L
import ./tree_view.bend as TvQ
import ../tree_put.bend as Tp
import ./tree_job.bend as JbQ
import ../rt_list.bend as Rl
import ../tree_job.bend as Jb
import ../tree_up.bend as Tup
import ../sim_ctor.bend as Sk2
import ../sim_heap.bend as Sh
import ./tree_put.bend as TpQ
import ../../../../Shared/proofs/kit.bend as K
import ../tree_look.bend as Lk
import ./sim_heap.bend as ShQ
import ./rt_kit.bend as RkQ
import ./rt_list.bend as RlQ
import ./tree_kit.bend as TkQ
import ./tree_hop.bend as ThQ
import ./tree_up.bend as TupQ
import ./tree_walk.bend as TdQ

def sized(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +n: Nat, +big: Gc.Le(Nu.n32(), n)) ->
  {Ss.Helper.run(x, n, Sl.Rt.tree.size(), [w, Ts.Wu(1)], h) == Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), Ss.Here.state(h)} : Nt.Res}:
  Me9.sized.of(h, v, n, big, Ss.Helper.run(x, n, Sl.Rt.tree.size(), [w, Ts.Wu(1)], h), TzQ.walk(Nu.n31(), x, fine, h, live, 0n, {==}, v, w, n, fv, holds))

def size.then(-p: @-r: Nt.Res -> Data, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +n: Nat, +big: Gc.Le(Nu.n32(), n), +l: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +g: {Nt.Wds.get(ls, 0n) == Some{w} : Maybe<&2, Nt.Wd>},
  k: p(Tk.Run(x, 1n+n, Me9.Sized.rest(l, c), Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h))) -> p(Tk.Run(x, 1n+n, Rt.Tree.sized(Rt.L(0n), l, c), ls, h)):
  +r = {Nt.Res.ret{Ts.Size.wd(Fl.Val.size(v)), Ss.Here.state(h)} : Nt.Res}
  Tk.res.same(p, Tk.Run(x, 1n+n, Rt.Tree.sized(Rt.L(0n), l, c), ls, h), Tk.Run(x, 1n+n, Me9.Sized.rest(l, c), Nt.Wds.snoc(ls, Ts.Size.wd(Fl.Val.size(v))), h),
    Sr.run.call(n, Sl.Rt.tree.size(), [Rt.L(0n), Rt.One()], Me9.Sized.rest(l, c), ls, Ss.Here.state(h), Ss.Fix.fs(x), [w, Ts.Wu(1)], r, Rk.exps.two(h, Rt.L(0n), Rt.One(), ls, w, Ts.Wu(1), Tk.loc(h, 0n, ls, w, g), Tk.imm(h, Ts.Wu(1), ls)), sized(x, fine, h, live, v, fv, w, holds, n, big)), k)

def Fd(+x: Ss.Fix, +h: Ss.Here, +o: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  TsQ.Finds(x, Sl.Row.most(), h, o, r)

def read.go(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +b: U32, +n: Nat, +steps: Gc.Le(Nat.add(Nu.n32(), 12n+Tu.End(h)), n), +u: U32) ->
  Fd(x, h, Fl.Val.if(Fl.Val.look(v, U32.to_nat(u), U32.to_nat(Me9.At(b, u))), Fl.Val.look(v, U32.to_nat(u), U32.to_nat(Me9.At(b, u)))), Tk.Run(x, 1n+n, Me9.Read.go(), [w, Ts.Wu(b), Ts.Wu(u)], h)):
  +o = Fl.Val.look(v, U32.to_nat(u), U32.to_nat(Me9.At(b, u)))
  +ls = {[w, Ts.Wu(b), Ts.Wu(u)] : List<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.if(o, o), o, Me9.if.same(o)) : Fd(x, h, _, Tk.Run(x, 1n+n, Me9.Read.go(), ls, h))
  Tk.go(r => Fd(x, h, o, r), x, n, Sl.Rt.tree.at(), [Rt.L(0n), Rt.L(2n), Rt.Exp.wrap(Rt.L(1n), Rt.L(2n))], ls, h, [w, Ts.Wu(u), Ts.Wu(Me9.At(b, u))],
    Rk.exps.con(h, Rt.L(0n), [Rt.L(2n), Rt.Exp.wrap(Rt.L(1n), Rt.L(2n))], ls, w, [Ts.Wu(u), Ts.Wu(Me9.At(b, u))], Tk.loc(h, 0n, ls, w, {==}),
      Rk.exps.two(h, Rt.L(2n), Rt.Exp.wrap(Rt.L(1n), Rt.L(2n)), ls, Ts.Wu(u), Ts.Wu(Me9.At(b, u)), Tk.loc(h, 2n, ls, Ts.Wu(u), {==}), Me9.wrap(h, Rt.L(1n), Rt.L(2n), ls, b, u, Tk.loc(h, 1n, ls, Ts.Wu(b), {==}), Tk.loc(h, 2n, ls, Ts.Wu(u), {==})))),
    (%Ta.all.args(w, u, Me9.At(b, u)) : Fd(x, h, o, Ss.Helper.run(x, n, Sl.Rt.tree.at(), _, h));
      TaQ.walk(Nu.n32(), n, x, fine, h, live, room, v, fv, w, holds, U32.to_nat(u), U32.to_nat(Me9.At(b, u)), Dou.fits.u32(u), Dou.fits.u32(u), Dou.fits.u32(Me9.At(b, u)), steps)))

def read.sized(m: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +fv: Tk.Fine(v), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +b: U32, +n: Nat, +steps: Gc.Le(Nat.add(Nu.n32(), 12n+Tu.End(h)), n), s: Tv.Sized(m)) ->
  Fd(x, h, Me9.Read(m, v, b), Tk.Run(x, 1n+n, Me9.Sized.rest(2n, Me9.Read.go()), [w, Ts.Wu(b), Ts.Size.wd(m)], h)):
  match s:
    case Inl{e}:
      +ls = {[w, Ts.Wu(b), Nt.Wd.nil{}] : List<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Fl.Val>, m, None{}, e) : Fd(x, h, Me9.Read(_, v, b), Tk.Run(x, 1n+n, Me9.Sized.rest(2n, Me9.Read.go()), [w, Ts.Wu(b), Ts.Size.wd(_)], h))
      Tk.one(r => Fd(x, h, None{}, r), x, 1n+n, True{}, Nt.Test.nil{}, Rt.L(2n), Tu.None.code(), Me9.Read.go(), ls, h, Nt.Wd.nil{}, Tk.loc(h, 2n, ls, Nt.Wd.nil{}, {==}), {==}, TuQ.none.run(x, 1n+n, Sl.Row.most(), ls, h, live, None{}, {==}))
    case Inr{Tuple{+u, e}}:
      +ls = {[w, Ts.Wu(b), Ts.Wu(u)] : List<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Fl.Val>, m, Some{Fl.Val.u32{u}}, e) : Fd(x, h, Me9.Read(_, v, b), Tk.Run(x, 1n+n, Me9.Sized.rest(2n, Me9.Read.go()), [w, Ts.Wu(b), Ts.Size.wd(_)], h))
      Tk.one(r => Fd(x, h, Me9.Read(Some{Fl.Val.u32{u}}, v, b), r), x, 1n+n, False{}, Nt.Test.nil{}, Rt.L(2n), Tu.None.code(), Me9.Read.go(), ls, h, Ts.Wu(u), Tk.loc(h, 2n, ls, Ts.Wu(u), {==}), Me9.nil.not(u),
        read.go(x, fine, h, live, room, v, fv, w, holds, b, n, steps, u))

def read.flat(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +b: U32, +n: Nat, +steps: Gc.Le(11n+Tu.End(h), n), g: Tv.Flat(x, h, v, w)) ->
  Fd(x, h, Me9.Read(Fl.Val.size(v), v, b), Tk.Run(x, n, Me9.Read.code(), [w, Ts.Wu(b)], h)):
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
      %Equal.sym(Nt.Wd, w, w1, ew) : Fd(x, h, Me9.Read(Fl.Val.size(v), v, b), Tk.Run(x, n, Me9.Read.code(), [_, Ts.Wu(b)], h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{W.Num(W.Size(k))}, Tv.size.flat(v, ds, p, s, k, sh, es, t, op)) : Fd(x, h, Me9.Read(_, v, b), Tk.Run(x, n, Me9.Read.code(), ls, h))
      %Equal.sym(Nat, U32.to_nat(u), W.Size(k), Fa.to.fits(W.Size(k), fk)) : Fd(x, h, Fl.Val.if(Fl.Val.look(v, _, i), Fl.Val.look(v, _, i)), Tk.Run(x, n, Me9.Read.code(), ls, h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.if(o, o), o, Me9.if.same(o)) : Fd(x, h, _, Tk.Run(x, n, Me9.Read.code(), ls, h))
      Tk.one(r => Fd(x, h, o, r), x, n, True{}, Nt.Test.arr{}, Rt.L(0n), Me9.Read.flat(), Rt.Tree.sized(Rt.L(0n), 2n, Me9.Read.go()), ls, h, w1, Tk.loc(h, 0n, ls, w1, {==}), {==},
        Tk.let(r => Fd(x, h, o, r), x, n, Rt.Exp.wrap(Rt.L(1n), Sl.Exp.count(Rt.L(0n))), Aq.Read.code(), ls, h, Ts.Wu(Me9.At(b, u)), Me9.wrap(h, Rt.L(1n), Sl.Exp.count(Rt.L(0n)), ls, b, u, Tk.loc(h, 1n, ls, Ts.Wu(b), {==}), Tk.count(h, Rt.L(0n), ls, p, s, k, uw, Tk.loc(h, 0n, ls, w1, {==}))),
          (%Ta.u.word(Me9.At(b, u)) : Fd(x, h, o, Tk.Run(x, n, Aq.Read.code(), [w1, Ts.Wu(b), _], h));
            TaQ.flat.read(x, fine, h, live, room, ds, f, v, good, p, s, k, uw, sh, es, t, op, i, Dou.fits.u32(Me9.At(b, u)), Me9.at.lt(b, W.Size(k), fk, Tn.size.some(k)), Ts.Wu(b), n, steps))))

def read.view(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +fv: Tk.Fine(v), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +b: U32, +n: Nat, +steps: Gc.Le(Nat.add(Nu.n32(), 12n+Tu.End(h)), n), z: Tv.View(x, h, v, w)) ->
  Fd(x, h, Me9.Read(Fl.Val.size(v), v, b), Tk.Run(x, 1n+n, Me9.Read.code(), [w, Ts.Wu(b)], h)):
  match z:
    case Inl{+deep}:
      +ls = {[w, Ts.Wu(b)] : List<&2, Nt.Wd>}
      Tk.one(r => Fd(x, h, Me9.Read(Fl.Val.size(v), v, b), r), x, 1n+n, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Read.flat(), Rt.Tree.sized(Rt.L(0n), 2n, Me9.Read.go()), ls, h, w, Tk.loc(h, 0n, ls, w, {==}), deep,
        size.then(r => Fd(x, h, Me9.Read(Fl.Val.size(v), v, b), r), x, fine, h, live, v, fv, w, holds, n, L.lin([Tu.End(h), n], L.C{Nu.n32()}, L.V{1n}, [L.F{L.P{L.C{Nu.n32()}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], (steps, Unit{}), {==}), 2n, Me9.Read.go(), ls, {==},
          read.sized(Fl.Val.size(v), x, fine, h, live, room, v, fv, w, holds, b, n, steps, Tv.sized(v))))
    case Inr{g}:
      read.flat(x, fine, h, live, room, v, good, w, b, 1n+n, L.lin([Tu.End(h), n], L.P{L.C{11n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.P{L.C{Nu.n32()}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], (steps, Unit{}), {==}), g)

def TsQ.near(x, fine, h, live, room, v, term, good, b, w, holds, n):
  +m = Tu.Most(x)
  TuQ.later(x, Sl.Row.most(), h, Me9.Read(Fl.Val.size(v), v, b), n, Sl.Rt.near.at(), [w, Ts.Wu(b)],
    Tk.fun(r => Fd(x, h, Me9.Read(Fl.Val.size(v), v, b), r), x, 1n+Tp.Less(m), Sl.Rt.near.at(), 2n, Me9.Read.code(), [w, Ts.Wu(b)], h, Tk.near.at.found(x), {==},
      read.view(x, fine, h, live, room, v, (term, good), good, w, holds, b, Tp.Less(m), Me9.few(m, Tu.End(h), TuQ.end.max(x, h, live)), TvQ.view(x, h, live, v, term, good, w, holds))))

def Fw(+x: Ss.Fix, +h: Ss.Here, +o: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  TsQ.Finds(x, Tp.Room(), h, o, r)

def Given(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd) -> Data:
  Gc.And(SsQ.Here.live(x, h), Gc.And(Ss.Here.room(h, Nu.n141()), Gc.And(Tk.Fine(v), Gc.And(Ss.Here.holds(h, Re.Tree.of(v), w), Gc.And(Ss.T(Re.Val.is_good(y, Re.Place.value{})), Ss.Here.holds(h, Re.Tree.of(y), uy))))))

def given.live(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> SsQ.Here.live(x, h):
  (a, _) = g
  a

def given.room(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.Here.room(h, Nu.n141()):
  (_, (a, _)) = g
  a

def given.fv(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Tk.Fine(v):
  (_, (_, (a, _))) = g
  a

def given.holds(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.Here.holds(h, Re.Tree.of(v), w):
  (_, (_, (_, (a, _)))) = g
  a

def given.fy(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.T(Re.Val.is_good(y, Re.Place.value{})):
  (_, (_, (_, (_, (a, _))))) = g
  a

def given.holdsy(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, g: Given(x, h, v, w, y, uy)) -> Ss.Here.holds(h, Re.Tree.of(y), uy):
  (_, (_, (_, (_, (_, a))))) = g
  a

def ok.job(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +n: Nat, +fn: W.Fits(n), +i: Nat, +fi: W.Fits(i), +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Nu.n133()), +fv: Tk.Fine(v), +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +fy: Tk.Fine(y), +holdsy: Ss.Here.holds(h, Re.Tree.of(y), uy)) -> JbQ.Ok(x, Tp.Job(h, v, w, n, i, y, uy, Tp.Less(Tu.Most(x)))):
  (live, (holds, (holdsy, (Rl.nil.holds(h), (fv, (fy, (Unit{}, (fn, (fn, (fi, (Tp.Lots(Tu.Most(x)), (Tp.big(Tu.Most(x)), room))))))))))))

def lost.up(+x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, live: SsQ.Here.live(x, k), after: Ss.Here.after(Sl.Row.most(), h, k)) -> Fw(x, h, None{}, Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)}):
  (k, ({==}, (live, Jb.after.le(8n, Tp.Room(), h, k, {==}, after))))

def write.down(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +k: Ss.Here, +after: Ss.Here.after(Sl.Row.most(), h, k), +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +a: U32, +i: U32, +ok: JbQ.Ok(x, Tp.Job(k, v, w, U32.to_nat(a), U32.to_nat(i), y, uy, Tp.Less(Tu.Most(x))))) ->
  Fw(x, h, Fl.Val.write(v, U32.to_nat(a), U32.to_nat(i), y), Ss.Helper.run(x, Tp.Less(Tu.Most(x)), Rt.Rt.tree.down(), [w, Ts.Wu(a), Ts.Wu(i), uy, Nt.Wd.nil{}], k)):
  +q = Tp.Less(Tu.Most(x))
  +o = Fl.Val.write(v, U32.to_nat(a), U32.to_nat(i), y)
  %Me9.down.args(w, a, i, uy) : Fw(x, h, o, Ss.Helper.run(x, q, Rt.Rt.tree.down(), _, k))
  +r = Ss.Helper.run(x, q, Rt.Rt.tree.down(), [w, Tn.Wn(U32.to_nat(a)), Tn.Wn(U32.to_nat(i)), uy, Nt.Wd.nil{}], k)
  %Jb.plug.nil(o) : Fw(x, h, _, r)
  JbQ.finds.after(x, 8n, Nu.n133(), Tp.Room(), h, k, Tup.Plug.maybe(Nil{}, o), r, after, {==}, JbQ.down(x, fine, Tp.Job(k, v, w, U32.to_nat(a), U32.to_nat(i), y, uy, q), ok))

def write.then(o: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(x, h, v, w, y, uy), +b: U32, +u: U32, +r: Nt.Res, +t: Me9.Term(y, o), g: TsQ.Finds(x, Sl.Row.most(), h, o, r)) ->
  Fw(x, h, Fl.Val.if(o, Fl.Val.write(v, U32.to_nat(u), U32.to_nat(Me9.At(b, u)), y)), Nt.Res.then(r, z => s => Nt.Ins.run(1n+Tp.Less(Tu.Most(x)), Me9.Write.last(), Me9.Ls(w, b, uy, u, z), s, Ss.Fix.fs(x)))):
  match o g:
    case Some{+v0} Tuple{Tuple{+term, _}, Tuple{+z, Tuple{+k, Tuple{e, Tuple{+live, Tuple{+after, holds0}}}}}}:
      +room = {given.room(x, h, v, w, y, uy, given) : Ss.Here.room(h, Nu.n141())}
      +fv = {given.fv(x, h, v, w, y, uy, given) : Tk.Fine(v)}
      +holds = {given.holds(x, h, v, w, y, uy, given) : Ss.Here.holds(h, Re.Tree.of(v), w)}
      +fy = {(Me9.term.of(Fl.Val.is_term(y), t), given.fy(x, h, v, w, y, uy, given)) : Tk.Fine(y)}
      +holdsy = {given.holdsy(x, h, v, w, y, uy, given) : Ss.Here.holds(h, Re.Tree.of(y), uy)}
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +ls = Me9.Ls(w, b, uy, u, z)
      +o1 = Fl.Val.write(v, U32.to_nat(u), U32.to_nat(Me9.At(b, u)), y)
      +has = {holds0 : Ss.Here.holds(k, Re.Tree.of(v0), z)}
      %Equal.sym(Nt.Res, r, Nt.Res.ret{z, Ss.Here.state(k)}, e) : Fw(x, h, o1, Nt.Res.then(_, z => s => Nt.Ins.run(n, Me9.Write.last(), Me9.Ls(w, b, uy, u, z), s, Ss.Fix.fs(x))))
      Tk.one(r => Fw(x, h, o1, r), x, n, False{}, Nt.Test.none{}, Rt.L(4n), Tu.None.code(), Rt.Go(Rt.Rt.tree.down(), Me9.Down.es()), ls, k, z, Tk.loc(k, 4n, ls, z, {==}), Me9.not.none(z, Sk2.some.word(v0, z, k, term, has)),
        Tk.go(r => Fw(x, h, o1, r), x, Tp.Less(Tu.Most(x)), Rt.Rt.tree.down(), Me9.Down.es(), ls, k, [w, Ts.Wu(u), Ts.Wu(Me9.At(b, u)), uy, Nt.Wd.nil{}], Me9.down.exps(k, w, b, uy, u, z),
          write.down(x, fine, h, k, after, v, w, y, uy, u, Me9.At(b, u),
            ok.job(x, k, v, w, y, uy, U32.to_nat(u), Dou.fits.u32(u), U32.to_nat(Me9.At(b, u)), Dou.fits.u32(Me9.At(b, u)), live, Sh.room.after(8n, h, k, after, Nu.n133(), room), fv, Sh.keep(8n, h, k, after, Re.Tree.of(v), w, holds), fy, Sh.keep(8n, h, k, after, Re.Tree.of(y), uy, holdsy)))))
    case None{} Tuple{+k, Tuple{e, Tuple{live, after}}}:
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +ls = Me9.Ls(w, b, uy, u, Nt.Wd.none{})
      %Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)}, e) : Fw(x, h, None{}, Nt.Res.then(_, z => s => Nt.Ins.run(n, Me9.Write.last(), Me9.Ls(w, b, uy, u, z), s, Ss.Fix.fs(x))))
      Tk.one(r => Fw(x, h, None{}, r), x, n, True{}, Nt.Test.none{}, Rt.L(4n), Tu.None.code(), Rt.Go(Rt.Rt.tree.down(), Me9.Down.es()), ls, k, Nt.Wd.none{}, Tk.loc(k, 4n, ls, Nt.Wd.none{}, {==}), {==},
        Tk.ret(r => Fw(x, h, None{}, r), x, n, Rt.W(Nt.Wd.none{}), ls, k, Nt.Wd.none{}, Tk.imm(k, Nt.Wd.none{}, ls), lost.up(x, h, k, live, after)))

def write.go(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(x, h, v, w, y, uy), +b: U32, +u: U32, +t: Me9.Term(y, Me9.Read(Some{Fl.Val.u32{u}}, v, b))) ->
  Fw(x, h, Me9.Write(Some{Fl.Val.u32{u}}, v, b, y), Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Me9.Write.go(), [w, Ts.Wu(b), uy, Ts.Wu(u)], h)):
  +live = {given.live(x, h, v, w, y, uy, given) : SsQ.Here.live(x, h)}
  +room = {given.room(x, h, v, w, y, uy, given) : Ss.Here.room(h, Nu.n141())}
  +fv = {given.fv(x, h, v, w, y, uy, given) : Tk.Fine(v)}
  +holds = {given.holds(x, h, v, w, y, uy, given) : Ss.Here.holds(h, Re.Tree.of(v), w)}
  +q = Tp.Less(Tu.Most(x))
  +ls = {[w, Ts.Wu(b), uy, Ts.Wu(u)] : List<&2, Nt.Wd>}
  +ws = {[w, Ts.Wu(u), Ts.Wu(Me9.At(b, u))] : List<&2, Nt.Wd>}
  +o = Fl.Val.look(v, U32.to_nat(u), U32.to_nat(Me9.At(b, u)))
  +r = Ss.Helper.run(x, q, Sl.Rt.tree.at(), ws, h)
  +big = {Me9.few(Tu.Most(x), Tu.End(h), TuQ.end.max(x, h, live)) : Gc.Le(Nat.add(Nu.n32(), 12n+Tu.End(h)), q)}
  Tk.res.same(a => Fw(x, h, Me9.Write(Some{Fl.Val.u32{u}}, v, b, y), a), Tk.Run(x, 1n+q, Me9.Write.go(), ls, h), Nt.Res.then(r, z => s => Nt.Ins.run(1n+q, Me9.Write.last(), Me9.Ls(w, b, uy, u, z), s, Ss.Fix.fs(x))),
    Sr.run.call(q, Sl.Rt.tree.at(), Me9.Look.es(), Me9.Write.last(), ls, Ss.Here.state(h), Ss.Fix.fs(x), ws, r,
      Rk.exps.con(h, Rt.L(0n), [Rt.L(3n), Rt.Exp.wrap(Rt.L(1n), Rt.L(3n))], ls, w, [Ts.Wu(u), Ts.Wu(Me9.At(b, u))], Tk.loc(h, 0n, ls, w, {==}),
        Rk.exps.two(h, Rt.L(3n), Rt.Exp.wrap(Rt.L(1n), Rt.L(3n)), ls, Ts.Wu(u), Ts.Wu(Me9.At(b, u)), Tk.loc(h, 3n, ls, Ts.Wu(u), {==}), Me9.wrap(h, Rt.L(1n), Rt.L(3n), ls, b, u, Tk.loc(h, 1n, ls, Ts.Wu(b), {==}), Tk.loc(h, 3n, ls, Ts.Wu(u), {==})))), {==}),
    write.then(o, x, fine, h, v, w, y, uy, given, b, u, r, Me9.term.if(y, o, t),
      (%Ta.all.args(w, u, Me9.At(b, u)) : Fd(x, h, o, Ss.Helper.run(x, q, Sl.Rt.tree.at(), _, h));
        TaQ.walk(Nu.n32(), q, x, fine, h, live, Jb.room.le(h, 8n, Nu.n141(), {==}, room), v, fv, w, holds, U32.to_nat(u), U32.to_nat(Me9.At(b, u)), Dou.fits.u32(u), Dou.fits.u32(u), Dou.fits.u32(Me9.At(b, u)), big))))

def write.sized(m: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(x, h, v, w, y, uy), +b: U32, +t: Me9.Term(y, Me9.Read(m, v, b)), s: Tv.Sized(m)) ->
  Fw(x, h, Me9.Write(m, v, b, y), Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Me9.Sized.rest(3n, Me9.Write.go()), [w, Ts.Wu(b), uy, Ts.Size.wd(m)], h)):
  match s:
    case Inl{e}:
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +ls = {[w, Ts.Wu(b), uy, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
      +live = {given.live(x, h, v, w, y, uy, given) : SsQ.Here.live(x, h)}
      %Equal.sym(Maybe<&2, Fl.Val>, m, None{}, e) : Fw(x, h, Me9.Write(_, v, b, y), Tk.Run(x, n, Me9.Sized.rest(3n, Me9.Write.go()), [w, Ts.Wu(b), uy, Ts.Size.wd(_)], h))
      Tk.one(r => Fw(x, h, None{}, r), x, n, True{}, Nt.Test.nil{}, Rt.L(3n), Tu.None.code(), Me9.Write.go(), ls, h, Nt.Wd.nil{}, Tk.loc(h, 3n, ls, Nt.Wd.nil{}, {==}), {==}, TuQ.none.run(x, n, Tp.Room(), ls, h, live, None{}, {==}))
    case Inr{Tuple{+u, e0}}:
      +e = {e0 : {m == Some{Fl.Val.u32{u}} : Maybe<&2, Fl.Val>}}
      +n = {1n+Tp.Less(Tu.Most(x)) : Nat}
      +ls = {[w, Ts.Wu(b), uy, Ts.Wu(u)] : List<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Fl.Val>, m, Some{Fl.Val.u32{u}}, e) : Fw(x, h, Me9.Write(_, v, b, y), Tk.Run(x, n, Me9.Sized.rest(3n, Me9.Write.go()), [w, Ts.Wu(b), uy, Ts.Size.wd(_)], h))
      Tk.one(r => Fw(x, h, Me9.Write(Some{Fl.Val.u32{u}}, v, b, y), r), x, n, False{}, Nt.Test.nil{}, Rt.L(3n), Tu.None.code(), Me9.Write.go(), ls, h, Ts.Wu(u), Tk.loc(h, 3n, ls, Ts.Wu(u), {==}), Me9.nil.not(u),
        write.go(x, fine, h, v, w, y, uy, given, b, u, (%e : Me9.Term(y, Me9.Read(_, v, b)); t)))

def write.flat(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(x, h, v, w, y, uy), +b: U32, +t0: Me9.Term(y, Me9.Read(Fl.Val.size(v), v, b)), g: Tv.Flat(x, h, v, w)) ->
  Fw(x, h, Me9.Write(Fl.Val.size(v), v, b, y), Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Me9.Write.code(), [w, Ts.Wu(b), uy], h)):
  match g:
    case Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es, Tuple{+t, Tuple{+sees, Tuple{+len, Tuple{+deep, Tuple{+el, Tuple{+ea, Tuple{+ist, tree0}}}}}}}}}}}}}}}}:
      +live = {given.live(x, h, v, w, y, uy, given) : SsQ.Here.live(x, h)}
      +room = {given.room(x, h, v, w, y, uy, given) : Ss.Here.room(h, Nu.n141())}
      +fv = {given.fv(x, h, v, w, y, uy, given) : Tk.Fine(v)}
      +holds = {given.holds(x, h, v, w, y, uy, given) : Ss.Here.holds(h, Re.Tree.of(v), w)}
      +holdsy = {given.holdsy(x, h, v, w, y, uy, given) : Ss.Here.holds(h, Re.Tree.of(y), uy)}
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
      +fy = {(Me9.flat.term(y, v, k, u, b, W.Tr.at(k, t, i), Tv.size.flat(v, ds, p, s, k, sh, es, t, op), Fa.to.fits(W.Size(k), fk), hit, t0), given.fy(x, h, v, w, y, uy, given)) : Tk.Fine(y)}
      +ok = {ok.job(x, h, v, w, y, uy, W.Size(k), fk, i, Dou.fits.u32(Me9.At(b, u)), live, Jb.room.le(h, Nu.n133(), Nu.n141(), {==}, room), fv, holds, fy, holdsy) : JbQ.Ok(x, Tp.Job(h, v, w, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x))))}
      +ok1 = {(%ea : JbQ.Ok(x, Tp.Job(h, _, w, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x)))); ok) : JbQ.Ok(x, Tp.Job(h, v1, w, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x))))}
      +ok2 = {(%ew : JbQ.Ok(x, Tp.Job(h, v1, _, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x)))); ok1) : JbQ.Ok(x, Tp.Job(h, v1, w1, W.Size(k), i, y, uy, Tp.Less(Tu.Most(x))))}
      +good = {K.p2.snd(Ss.T(Fl.Val.is_term(v)), Ss.T(Re.Val.is_good(v, Re.Place.value{})), fv) : Ss.T(Re.Val.is_good(v, Re.Place.value{}))}
      %Equal.sym(Nt.Wd, w, w1, ew) : Fw(x, h, Me9.Write(Fl.Val.size(v), v, b, y), Tk.Run(x, n, Me9.Write.code(), [_, Ts.Wu(b), uy], h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), Some{W.Num(W.Size(k))}, Tv.size.flat(v, ds, p, s, k, sh, es, t, op)) : Fw(x, h, Me9.Write(_, v, b, y), Tk.Run(x, n, Me9.Write.code(), ls, h))
      %Equal.sym(Nat, U32.to_nat(u), W.Size(k), Fa.to.fits(W.Size(k), fk)) : Fw(x, h, Fl.Val.if(Fl.Val.look(v, _, i), Fl.Val.write(v, _, i, y)), Tk.Run(x, n, Me9.Write.code(), ls, h))
      %Equal.sym(Fl.Val, v, v1, ea) : Fw(x, h, Fl.Val.if(Fl.Val.look(_, W.Size(k), i), Fl.Val.write(_, W.Size(k), i, y)), Tk.Run(x, n, Me9.Write.code(), ls, h))
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.look(v1, W.Size(k), i), Some{W.Tr.at(k, t, i)}, Lk.look.hit(k, t, ist, i, lt)) : Fw(x, h, Fl.Val.if(_, o), Tk.Run(x, n, Me9.Write.code(), ls, h))
      Tk.one(r => Fw(x, h, o, r), x, n, True{}, Nt.Test.arr{}, Rt.L(0n), Me9.Write.flat(), Rt.Tree.sized(Rt.L(0n), 3n, Me9.Write.go()), ls, h, w1, Tk.loc(h, 0n, ls, w1, {==}), {==},
        Tk.let(r => Fw(x, h, o, r), x, n, Rt.Exp.wrap(Rt.L(1n), Sl.Exp.count(Rt.L(0n))), Rt.Tree.set(), ls, h, Ts.Wu(Me9.At(b, u)), Me9.wrap(h, Rt.L(1n), Sl.Exp.count(Rt.L(0n)), ls, b, u, Tk.loc(h, 1n, ls, Ts.Wu(b), {==}), Tk.count(h, Rt.L(0n), ls, p, s, k, uw, Tk.loc(h, 0n, ls, w1, {==}))),
          (%Ta.u.word(Me9.At(b, u)) : Fw(x, h, o, Tk.Run(x, n, Rt.Tree.set(), [w1, Ts.Wu(b), uy, _], h));
            TpQ.set.run(x, fine, h, ds, f, p, s, k, uw, sh, es, t, Ts.Wu(b), i, y, uy, Tp.Less(Tu.Most(x)), ok2, sees, len, deep, (ist, ((%ea : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good), tree)), ist, lt))))

def write.view(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd, +y: Fl.Val, +uy: Nt.Wd, +given: Given(x, h, v, w, y, uy), +b: U32, +t: Me9.Term(y, Me9.Read(Fl.Val.size(v), v, b)), z: Tv.View(x, h, v, w)) ->
  Fw(x, h, Me9.Write(Fl.Val.size(v), v, b, y), Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Me9.Write.code(), [w, Ts.Wu(b), uy], h)):
  match z:
    case Inl{+deep}:
      +live = {given.live(x, h, v, w, y, uy, given) : SsQ.Here.live(x, h)}
      +fv = {given.fv(x, h, v, w, y, uy, given) : Tk.Fine(v)}
      +holds = {given.holds(x, h, v, w, y, uy, given) : Ss.Here.holds(h, Re.Tree.of(v), w)}
      +q = Tp.Less(Tu.Most(x))
      +ls = {[w, Ts.Wu(b), uy] : List<&2, Nt.Wd>}
      Tk.one(r => Fw(x, h, Me9.Write(Fl.Val.size(v), v, b, y), r), x, 1n+q, False{}, Nt.Test.arr{}, Rt.L(0n), Me9.Write.flat(), Rt.Tree.sized(Rt.L(0n), 3n, Me9.Write.go()), ls, h, w, Tk.loc(h, 0n, ls, w, {==}), deep,
        size.then(r => Fw(x, h, Me9.Write(Fl.Val.size(v), v, b, y), r), x, fine, h, live, v, fv, w, holds, q, L.lin([Tu.End(h), q], L.C{Nu.n32()}, L.V{1n}, [L.F{L.P{L.C{Nu.n32()}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], (Me9.few(Tu.Most(x), Tu.End(h), TuQ.end.max(x, h, live)), Unit{}), {==}), 3n, Me9.Write.go(), ls, {==},
          write.sized(Fl.Val.size(v), x, fine, h, v, w, y, uy, given, b, t, Tv.sized(v))))
    case Inr{g}:
      write.flat(x, fine, h, v, w, y, uy, given, b, t, g)

def TsQ.near_put(x, fine, h, live, room, v, term, good, b, y, termy, goody, w, holds, u, holdsy, n):
  +given = {(live, (Jb.room.le(h, Nu.n141(), Tp.Room(), {==}, room), ((term, good), (holds, (goody, holdsy))))) : Given(x, h, v, w, y, u)}
  TuQ.later(x, Tp.Room(), h, Me9.Write(Fl.Val.size(v), v, b, y), n, Sl.Rt.near.put(), [w, Ts.Wu(b), u],
    Tk.fun(r => Fw(x, h, Me9.Write(Fl.Val.size(v), v, b, y), r), x, 1n+Tp.Less(Tu.Most(x)), Sl.Rt.near.put(), 3n, Me9.Write.code(), [w, Ts.Wu(b), u], h, Tk.near.put.found(x), {==},
      write.view(x, fine, h, v, w, y, u, given, b, termy, TvQ.view(x, h, live, v, term, good, w, holds))))

def none.view(+c: Nt.Ins, +i: Nat, +es: List<&2, Nt.Wd>, +o: Nt.Ins, +a: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +v: Fl.Val, +fv: Tk.Fine(v), +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +l: {Nt.Wds.get(Nt.Wds.snoc(Con{w, es}, Nt.Wd.nil{}), i) == Some{Nt.Wd.nil{}} : Maybe<&2, Nt.Wd>}, z: Tv.View(x, h, v, w)) ->
  TsQ.Finds(x, a, h, None{}, Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Rt.If1(Nt.Test.arr{}, Rt.L(0n), o, Rt.Tree.sized(Rt.L(0n), i, c)), Con{w, es}, h)):
  match z:
    case Inl{+deep}:
      +q = Tp.Less(Tu.Most(x))
      +ls = {Con{w, es} : List<&2, Nt.Wd>}
      Tk.one(r => TsQ.Finds(x, a, h, None{}, r), x, 1n+q, False{}, Nt.Test.arr{}, Rt.L(0n), o, Rt.Tree.sized(Rt.L(0n), i, c), ls, h, w, Tk.loc(h, 0n, ls, w, {==}), deep,
        size.then(r => TsQ.Finds(x, a, h, None{}, r), x, fine, h, live, v, fv, w, holds, q, L.lin([Tu.End(h), q], L.C{Nu.n32()}, L.V{1n}, [L.F{L.P{L.C{Nu.n32()}, L.P{L.C{12n}, L.V{0n}}}, L.V{1n}}], (Me9.few(Tu.Most(x), Tu.End(h), TuQ.end.max(x, h, live)), Unit{}), {==}), i, c, ls, {==},
          (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), None{}, no) : TsQ.Finds(x, a, h, None{}, Tk.Run(x, 1n+q, Me9.Sized.rest(i, c), Nt.Wds.snoc(ls, Ts.Size.wd(_)), h));
            Tk.one(r => TsQ.Finds(x, a, h, None{}, r), x, 1n+q, True{}, Nt.Test.nil{}, Rt.L(i), Tu.None.code(), c, Nt.Wds.snoc(ls, Nt.Wd.nil{}), h, Nt.Wd.nil{}, Tk.loc(h, i, Nt.Wds.snoc(ls, Nt.Wd.nil{}), Nt.Wd.nil{}, l), {==}, TuQ.none.run(x, 1n+q, a, Nt.Wds.snoc(ls, Nt.Wd.nil{}), h, live, None{}, {==})))))
    case Inr{Tuple{+ds, Tuple{+f, Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+ew, Tuple{+sh, Tuple{+es1, Tuple{+t, op}}}}}}}}}}}:
      K.none.some(Fl.Val, TsQ.Finds(x, a, h, None{}, Tk.Run(x, 1n+Tp.Less(Tu.Most(x)), Rt.If1(Nt.Test.arr{}, Rt.L(0n), o, Rt.Tree.sized(Rt.L(0n), i, c)), Con{w, es}, h)), W.Num(W.Size(k)), Equal.trans(Maybe<&2, Fl.Val>, None{}, Fl.Val.size(v), Some{W.Num(W.Size(k))}, Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.size(v), None{}, no), Tv.size.flat(v, ds, p, s, k, sh, es1, t, op)))

def TsQ.near_none(x, fine, h, live, v, term, good, no, w, holds, z, n):
  TuQ.later(x, Sl.Row.most(), h, None{}, n, Sl.Rt.near.at(), [w, z],
    Tk.fun(r => Fd(x, h, None{}, r), x, 1n+Tp.Less(Tu.Most(x)), Sl.Rt.near.at(), 2n, Me9.Read.code(), [w, z], h, Tk.near.at.found(x), {==},
      none.view(Me9.Read.go(), 2n, [z], Me9.Read.flat(), Sl.Row.most(), x, fine, h, live, v, (term, good), no, w, holds, {==}, TvQ.view(x, h, live, v, term, good, w, holds))))

def TsQ.near_put_none(x, fine, h, live, v, term, good, no, w, holds, z, u, n):
  TuQ.later(x, Tp.Room(), h, None{}, n, Sl.Rt.near.put(), [w, z, u],
    Tk.fun(r => Fw(x, h, None{}, r), x, 1n+Tp.Less(Tu.Most(x)), Sl.Rt.near.put(), 3n, Me9.Write.code(), [w, z, u], h, Tk.near.put.found(x), {==},
      none.view(Me9.Write.go(), 3n, [z, u], Me9.Write.flat(), Tp.Room(), x, fine, h, live, v, (term, good), no, w, holds, {==}, TvQ.view(x, h, live, v, term, good, w, holds))))
