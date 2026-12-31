# turn_begin.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ../turn_begin.bend as Me9
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ../../../Runtime/proofs/gc_lin.bend as L
import ../turn_spec.bend as Ts
import ../rt_kit.bend as Rk
import ../../impl.bend as Sl
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Program/impl.bend as Pg
import ../turn_input.bend as Ti
import ../sim_run.bend as Sr
import ./own_turn_input.bend as TiN
import ../turn_bytes.bend as By
import ../../../Runtime/proofs/gc_mem.bend as M
import ../sim_spec.bend as Ss
import ./frame.bend as Fm
import ./sim_spec.bend as SsQ
import ./own_turn_spec.bend as TsN

def run.store(+own9: Dp9.Deep(), p: Nat, +i: Nat, +w: Nt.Wd, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +t: Nt.State, e: {Nt.State.store(Ow.state(Dp9.own(own9), m, r, g), Nat.add(i, Rt.Bottom.frame()), w) == Some{t} : Maybe<&2, Nt.State>}) ->
  {Nt.Ins.run(p, Nt.Ins.store{Rt.A(Rt.Bottom.frame()), i, Rt.W(w), c}, ls, Ow.state(Dp9.own(own9), m, r, g), fs) == Nt.Ins.run(p, c, ls, t, fs) : Nt.Res}:
  match p:
    case 0n:
      Me9.res.store(Nt.State.store(Ow.state(Dp9.own(own9), m, r, g), Nat.add(i, Rt.Bottom.frame()), w), t, s2 => Nt.Ins.run(0n, c, ls, s2, fs), e)
    case 1n+(+j):
      Me9.res.store(Nt.State.store(Ow.state(Dp9.own(own9), m, r, g), Nat.add(i, Rt.Bottom.frame()), w), t, s2 => Nt.Ins.run(1n+j, c, ls, s2, fs), e)

def ends.past(+own9: Dp9.Deep(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old)) -> Gc.Le(4n, Ow.Top(g)):
  L.fst(Gc.Le(4n, Ow.Top(g)), Gc.Le(Hp.Regs.most(y, r), Ow.Top(g)), Ow.top.of(Dp9.own(own9), y, fine, q, max, r, g, new, old, live))

def start.goes(+own9: Dp9.Deep(), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old), +a: Nat, +n: Nat) ->
  {Ts.Turn.run(p, a, n, Ow.state(Dp9.own(own9), m, r, g), fs) == Nt.Ins.run(p, Me9.Run.call(), Me9.Run.locals(a, n), Ow.state(Dp9.own(own9), Me9.Bottom.put(m), r, g), fs) : Nt.Res}:
  +ls = Me9.Run.locals(a, n)
  +hdr = {Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}} : Nt.Wd}
  +end = Ow.Top(g)
  +four = ends.past(own9, y, fine, q, max, r, g, new, old, live)
  +s = Ow.state(Dp9.own(own9), m, r, g)
  +m1 = Nt.Mem.put([hdr], m, 2n)
  +s1 = Ow.state(Dp9.own(own9), m1, r, g)
  +s2 = Ow.state(Dp9.own(own9), Me9.Bottom.put(m), r, g)
  +e = Nt.Ins.run(p, Me9.Run.call(), ls, s2, fs)
  Equal.trans(Nt.Res, Ts.Turn.run(p, a, n, s, fs), Nt.Ins.run(p, Me9.Run.code(), ls, s, fs), e, Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.run()}, 2n, Me9.Run.code(), ls, s, fs, Me9.run.found(y, fs, linked), {==}),
    Equal.trans(Nt.Res, Nt.Ins.run(p, Me9.Run.code(), ls, s, fs), Nt.Ins.run(p, Me9.Run.next(), ls, s1, fs), e, run.store(own9, p, 0n, hdr, Me9.Run.next(), ls, m, r, g, fs, s1, Ow.store(Dp9.own(own9), y, q, max, m, r, g, new, old, live, 2n, hdr, K.le.lt(2n, end, K.le.trans(3n, 4n, end, {==}, four)), {==})),
      run.store(own9, p, 1n, Nt.Wd.none{}, Me9.Run.call(), ls, m1, r, g, fs, s2, Ow.store(Dp9.own(own9), y, q, max, m1, r, g, new, old, live, 3n, Nt.Wd.none{}, K.le.lt(3n, end, four), {==}))))

def start.step(+own9: Dp9.Deep(), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old), +a: Nat, +n: Nat) ->
  {Ts.Turn.run(1n+p, a, n, Ow.state(Dp9.own(own9), m, r, g), fs) == Ti.Input.run(p, a, n, Nt.Wd.ctor{Pg.Program.name.nil()}, Ow.state(Dp9.own(own9), Me9.Bottom.put(m), r, g), fs) : Nt.Res}:
  +ls = Me9.Run.locals(a, n)
  +nil = {Nt.Wd.ctor{Pg.Program.name.nil()} : Nt.Wd}
  +s2 = Ow.state(Dp9.own(own9), Me9.Bottom.put(m), r, g)
  Equal.trans(Nt.Res, Ts.Turn.run(1n+p, a, n, Ow.state(Dp9.own(own9), m, r, g), fs), Nt.Ins.run(1n+p, Me9.Run.call(), ls, s2, fs), Ti.Input.run(p, a, n, nil, s2, fs), start.goes(own9, 1n+p, y, fine, fs, linked, q, max, m, r, g, new, old, live, a, n),
    Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.input()}, [Rt.L(0n), Rt.L(1n), Rt.W(nil)], ls, s2, fs, [Nt.Wd.adr{a}, Nt.Wd.num{n}, nil], {==}))

def start.ready(+own9: Dp9.Deep(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fl: Nt.Wd, +fe: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +z: Gc.Tree, +i: List<&2, Word(8n)>, +a: Nat, +live: Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old),
  hz: Ow.Holds(Dp9.own(own9), z, m, new, old, Gc.Regs.next(r)), words: By.words(i, m, a), room: Gc.Regs.room(r, Nat.add(By.len(i), By.len(i))), low: Gc.Le(Nat.add(Nt.Byte.words(By.len(i)), a), Gc.Regs.hp(r)), four: Gc.Le(Nat.add(2n, Rt.Bottom.frame()), a), free: Ss.T(Ts.Tree.is_free(z))) ->
  TiN.Ready(own9, y, q, max, fl, z, i, a, By.len(i), Nil{}, Nt.Wd.ctor{Pg.Program.name.nil()}, Ss.Here{Me9.Bottom.put(m), r, g, new, old}):
  +wb = Nt.Byte.words(By.len(i))
  +m2 = Me9.Bottom.put(m)
  +stay = Fm.apart(own9, y, fine, q, max, r, g, new, old, live, m)
  ((live, Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, Me9.bottom.flat(m), fe)), (Fm.stays(Dp9.own(own9), z, new, old, m, m2, stay, Me9.bottom.flat(m), free, Gc.Regs.next(r), hz), (Fm.bottom(Dp9.own(own9), m, new, old), (Ow.leaf.holds(Dp9.own(own9), Nt.Wd.ctor{Pg.Program.name.nil()}, m2, new, old, {==}), ({==},
    (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(wb, m2, a), Hp.Mem.words(wb, m, a), Nt.Bytes.words(i), M.put.high(Me9.Bottom.words(), wb, m, Rt.Bottom.frame(), a, four), words), (room, low)))))))

def loop.all(+own9: Dp9.Deep(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +z: Gc.Tree, +i: List<&2, Word(8n)>, +a: Nat, +w: Nt.Wd, +h: Ss.Here, ready: TiN.Ready(own9, y, q, max, fl, z, i, a, By.len(i), Nil{}, w, h)) ->
  TiN.Goes(own9, y, q, max, fl, z, i, fs, 1n+By.len(i), p => Ti.Input.run(p, a, By.len(i), w, SsQ.Here.state(Dp9.own(own9), h), fs)):
  +rs = By.Back(i, Nil{})
  +e = By.back.twice(i)
  +l = Equal.trans(Nat, By.len(rs), Nat.add(By.len(i), 0n), By.len(i), By.back.len(i, Nil{}), K.add.zero(By.len(i)))
  +r0 = {(%Equal.sym(Nat, By.len(rs), By.len(i), l) : TiN.Ready(own9, y, q, max, fl, z, i, a, _, Nil{}, w, h); ready) : TiN.Ready(own9, y, q, max, fl, z, i, a, By.len(rs), Nil{}, w, h)}
  +r1 = {(%Equal.sym(List<&2, Word(8n)>, By.Back(rs, Nil{}), i, e) : TiN.Ready(own9, y, q, max, fl, z, _, a, By.len(rs), Nil{}, w, h); r0) : TiN.Ready(own9, y, q, max, fl, z, By.Back(rs, Nil{}), a, By.len(rs), Nil{}, w, h)}
  %l : TiN.Goes(own9, y, q, max, fl, z, i, fs, 1n+_, p => Ti.Input.run(p, a, _, w, SsQ.Here.state(Dp9.own(own9), h), fs))
  %e : TiN.Goes(own9, y, q, max, fl, z, _, fs, 1n+By.len(rs), p => Ti.Input.run(p, a, By.len(rs), w, SsQ.Here.state(Dp9.own(own9), h), fs))
  TiN.loop(own9, rs, y, fine, fs, linked, q, max, fl, z, a, Nil{}, w, h, r1)

def TsN.begins(own9, y, fine, fs, linked, q, max, m, r, g, new, old, z, i, a, ws, fl, fe, input, free):
  (+live, (hz, (_, (words, (room, (low, (_, four))))))) = input
  +n = By.len(i)
  +nil = {Nt.Wd.ctor{Pg.Program.name.nil()} : Nt.Wd}
  TiN.goes.step(own9, y, q, max, fl, z, i, fs, 1n+n, p => Ts.Turn.run(p, a, n, Ow.state(Dp9.own(own9), m, r, g), fs), p => Ti.Input.run(p, a, n, nil, Ow.state(Dp9.own(own9), Me9.Bottom.put(m), r, g), fs), +p => start.step(own9, p, y, fine, fs, linked, q, max, m, r, g, new, old, live, a, n),
    +p => start.step(own9, p, y, fine, fs, linked, q, max, m, r, g, new, old, live, a, n), start.goes(own9, 0n, y, fine, fs, linked, q, max, m, r, g, new, old, live, a, n),
    loop.all(own9, y, fine, fs, linked, q, max, fl, z, i, a, nil, Ss.Here{Me9.Bottom.put(m), r, g, new, old}, start.ready(own9, y, fine, q, max, m, r, g, new, old, fl, fe, z, i, a, live, hz, words, room, low, four, free)))
