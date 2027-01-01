# turn_input.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ./own_turn_spec.bend as TsN
import ./sim_spec.bend as SsQ
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../turn_spec.bend as Ts
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ../turn_input.bend as Me9
import ../rt_kit.bend as Rk
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../sim_run.bend as Sr
import ./begin_found.bend as Bf
import ../turn_bytes.bend as By
import ../../../Flow/spec.bend as Fs
import ../rel.bend as Re
import ../sim_heap.bend as Sh
import ./sim_heap.bend as ShQ
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_mem.bend as M
import ../../../Runtime/proofs/gc_input.bend as In
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../Runtime/proofs/gc_fits.bend as Ft

def Goes(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +i: List<&2, Word(8n)>, +fs: List<&2, Nt.Fun>, +k: Nat, -run: Nat -> Nt.Res) -> Type:
  Sigma<&1, &1, Nt.Wd, w => Sigma<&1, &1, Ss.Here, h => Sigma<&1, &1, TsN.Begun(own9, y, q, max, fl, ak, z, i, h, w), b =>
    Sigma<&1, &1, (@+p: Nat -> {run(Nat.add(k, p)) == Nt.Ins.run(p, Ts.Turn.code(), [w], SsQ.Here.state(Dp9.own(own9), h), fs) : Nt.Res}), u => (@+p: Nat -> Gc.Lt(p, k) -> {run(p) == Nt.Res.more{} : Nt.Res})>>>>

def goes.step(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +i: List<&2, Word(8n)>, +fs: List<&2, Nt.Fun>, +k: Nat, -run: Nat -> Nt.Res, -run2: Nat -> Nt.Res, one: (@+p: Nat -> {run(1n+p) == run2(p) : Nt.Res}), two: (@+p: Nat -> {run(1n+p) == run2(p) : Nt.Res}),
  none: {run(0n) == Nt.Res.more{} : Nt.Res}, g: Goes(own9, y, q, max, fl, ak, z, i, fs, k, run2)) -> Goes(own9, y, q, max, fl, ak, z, i, fs, 1n+k, run):
  (+w, (+h, (b, (goes, less)))) = g
  (w, (h, (b, (+p => Equal.trans(Nt.Res, run(1n+Nat.add(k, p)), run2(Nat.add(k, p)), Nt.Ins.run(p, Ts.Turn.code(), [w], SsQ.Here.state(Dp9.own(own9), h), fs), one(Nat.add(k, p)), goes(p)),
    +p => lt => Me9.step.less(p, k, run, run2, two, none, less, lt)))))

def last.run(+own9: Dp9.Deep(), +p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Bf.Has(fs), +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) ->
  {Me9.Input.run(p, a, 0n, w, Ow.state(Dp9.own(own9), m, r, g), fs) == Nt.Ins.run(p, Me9.Input.last(), [Nt.Wd.adr{a}, Nt.Wd.num{0n}, w], Ow.state(Dp9.own(own9), m, r, g), fs) : Nt.Res}:
  +s = Ow.state(Dp9.own(own9), m, r, g)
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{0n}, w] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Me9.Input.run(p, a, 0n, w, s, fs), Nt.Ins.run(p, Me9.Input.code(), ls, s, fs), Nt.Ins.run(p, Me9.Input.last(), ls, s, fs), Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.input()}, 3n, Me9.Input.code(), ls, s, fs, Bf.input(fs, linked), {==}),
    Sr.run.if(p, True{}, Nt.Test.eq{}, Rt.L(1n), Rt.N(0n), Me9.Input.last(), Me9.Input.next(), ls, s, fs, {==}))

def last.goes(+own9: Dp9.Deep(), +p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Bf.Has(fs), +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) ->
  {Me9.Input.run(1n+p, a, 0n, w, Ow.state(Dp9.own(own9), m, r, g), fs) == Nt.Ins.run(p, Ts.Turn.code(), [w], Ow.state(Dp9.own(own9), m, r, g), fs) : Nt.Res}:
  +s = Ow.state(Dp9.own(own9), m, r, g)
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{0n}, w] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Me9.Input.run(1n+p, a, 0n, w, s, fs), Nt.Ins.run(1n+p, Me9.Input.last(), ls, s, fs), Nt.Ins.run(p, Ts.Turn.code(), [w], s, fs), last.run(own9, 1n+p, y, fs, linked, a, w, m, r, g),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Me9.Input.last(), ls, s, fs), Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.turn()}, [w], s, fs), Nt.Ins.run(p, Ts.Turn.code(), [w], s, fs), Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.turn()}, [Rt.L(2n)], ls, s, fs, [w], {==}),
      Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.turn()}, 1n, Ts.Turn.code(), [w], s, fs, Bf.turn(fs, linked), {==})))

def Ready(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +a: Nat, +n: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      Gc.And(Gc.And(Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old), Gc.And(Bf.Since(Dp9.own(own9), m, fl), {Hp.Eng.oks(g) == ak : List<&2, Bool>})), Gc.And(Ow.Holds(Dp9.own(own9), z, m, new, old, Gc.Regs.next(r)), Gc.And(Ow.Holds(Dp9.own(own9), Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame()),
        Gc.And(Ow.Holds(Dp9.own(own9), Re.Tree.of(Fs.Bytes.val(xs)), m, new, old, w), Gc.And({Nt.Wd.is_data(w) == True{} : Bool}, Gc.And(By.words(bs, m, a), Gc.And(Gc.Regs.room(r, Nat.add(n, n)), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), Gc.Regs.hp(r)))))))))

def byte.made(+own9: Dp9.Deep(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +a: Nat, +k: Nat, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  ready: Ready(own9, y, q, max, fl, ak, z, bs, a, 1n+k, xs, w, Ss.Here{m, r, g, new, old})) -> Ow.Cell.made(Dp9.own(own9), y, q, max, m, r, g, new, old, Me9.Byte.cell(), Me9.Byte.wds(x, w), Me9.Byte.trees(x, xs)):
  ((live, _), (_, (_, (hw, (_, (_, (room, _))))))) = ready
  Ow.cell(Dp9.own(own9), y, fine, q, max, m, r, g, new, old, live, Me9.Byte.cell(), Me9.Byte.wds(x, w), Me9.Byte.trees(x, xs), (Ow.leaf.holds(Dp9.own(own9), Nt.Wd.word{8n, x}, m, new, old, {==}), (hw, Unit{})), Unit{}, ({==}, ({==}, {==})), Sh.cell.most(y, r, 2n, Sh.room.sum(r, 2n, Nat.add(k, k), Me9.room.two(r, k, room))))

def round.of(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +a: Nat, +k: Nat, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  ready: Ready(own9, y, q, max, fl, ak, z, bs, a, 1n+k, xs, w, Ss.Here{m, r, g, new, old}), +four: Gc.Le(4n, Gc.Regs.hp(r)), made: Ow.Cell.made(Dp9.own(own9), y, q, max, m, r, g, new, old, Me9.Byte.cell(), Me9.Byte.wds(x, w), Me9.Byte.trees(x, xs))) -> Ready(own9, y, q, max, fl, ak, z, bs, a, k, Con{x, xs}, Me9.Byte.word(x, w, r), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w))):
  ((_, (fe, ae)), (+hz, (+hk, (_, (+dw, (+words, (+room, low))))))) = ready
  (_, (live2, (+keeps, holds))) = made
  +hp = Gc.Regs.hp(r)
  +ws = Me9.Byte.wds(x, w)
  +n = List.length(&2, Nt.Wd, ws)
  +small = Ow.small(Dp9.own(own9), y, r)
  +m2 = Nt.Mem.put(ws, m, hp)
  +r2 = Hp.Regs.at(r, Nat.add(n, hp))
  +new2 = Hp.New.add(small, Gc.Spot{hp, n}, new)
  +old2 = Hp.Old.add(small, Gc.Spot{hp, n}, old)
  +wb = Nt.Byte.words(By.len(bs))
  +le = {low : Gc.Le(Nat.add(wb, a), hp)}
  ((live2, (Bf.since.next(Dp9.own(own9), m, new, old, m2, new2, old2, keeps, fl, M.get.low(ws, m, hp, Nt.Flat.at(), K.le.trans(2n, 4n, hp, {==}, four)), fe), ae)), ((%Equal.sym(Nt.Wd, Gc.Regs.next(r2), Gc.Regs.next(r), In.next.at(r, Nat.add(n, hp))) : Ow.Holds(Dp9.own(own9), z, m2, new2, old2, _); Ow.keep(Dp9.own(own9), z, m, new, old, m2, new2, old2, keeps, Gc.Regs.next(r), hz) : Ow.Holds(Dp9.own(own9), z, m2, new2, old2, Gc.Regs.next(r2))),
    (Ow.keep(Dp9.own(own9), Re.Frames.tree(Nil{}), m, new, old, m2, new2, old2, keeps, Ts.Turn.frame(), hk),
      ((%Me9.tree.con(x, xs, w, dw) : Ow.Holds(Dp9.own(own9), _, m2, new2, old2, Me9.Byte.word(x, w, r)); holds : Ow.Holds(Dp9.own(own9), Re.Tree.of(Fs.Bytes.val(Con{x, xs})), m2, new2, old2, Me9.Byte.word(x, w, r))),
        (Me9.data.word(x, w, dw), (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(wb, m2, a), Hp.Mem.words(wb, m, a), Nt.Bytes.words(bs), M.put.low(ws, wb, m, hp, a, le), words),
          (Sh.room.at(r, r2, 2n, Nat.add(k, k), Nat.add(2n, hp), {==}, K.le.refl(Nat.add(2n, hp)), Me9.room.two(r, k, room)),
            (%Equal.sym(Nat, Gc.Regs.hp(r2), Nat.add(n, hp), Rk.at.hp(r, Nat.add(n, hp))) : Gc.Le(Nat.add(wb, a), _); K.le.trans(Nat.add(wb, a), hp, Nat.add(2n, hp), le, Sh.le.up(2n, hp)) : Gc.Le(Nat.add(wb, a), Gc.Regs.hp(r2))))))))))

def round.run(+own9: Dp9.Deep(), +p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Bf.Has(fs), +a: Nat, +k: Nat, +x: Word(8n), +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +w2: Nt.Wd, +s2: Nt.State, +fits: {Nt.Nat.fits(k) == True{} : Bool},
  +byte: {Nt.Mem.byte(m, Hp.Eng.pages(g), Nt.Place.of(k, a)) == Some{Nt.Wd.word{8n, x}} : Maybe<&2, Nt.Wd>}, +made: {Nt.State.cell(Ow.state(Dp9.own(own9), m, r, g), Me9.Byte.cell(), Me9.Byte.wds(x, w)) == Nt.Made{w2, s2} : Nt.Made}) ->
  {Me9.Input.run(p, a, 1n+k, w, Ow.state(Dp9.own(own9), m, r, g), fs) == Nt.Ins.run(p, Me9.Input.again(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2], s2, fs) : Nt.Res}:
  +s = Ow.state(Dp9.own(own9), m, r, g)
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w] : List<&2, Nt.Wd>}
  +ls1 = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}] : List<&2, Nt.Wd>}
  +e = Nt.Ins.run(p, Me9.Input.again(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2], s2, fs)
  Equal.trans(Nt.Res, Me9.Input.run(p, a, 1n+k, w, s, fs), Nt.Ins.run(p, Me9.Input.code(), ls, s, fs), e, Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.input()}, 3n, Me9.Input.code(), ls, s, fs, Bf.input(fs, linked), {==}),
    Equal.trans(Nt.Res, Nt.Ins.run(p, Me9.Input.code(), ls, s, fs), Nt.Ins.run(p, Me9.Input.next(), ls, s, fs), e, Sr.run.if(p, False{}, Nt.Test.eq{}, Rt.L(1n), Rt.N(0n), Me9.Input.last(), Me9.Input.next(), ls, s, fs, {==}),
      Equal.trans(Nt.Res, Nt.Ins.run(p, Me9.Input.next(), ls, s, fs), Nt.Ins.run(p, Me9.Input.cell(), ls1, s, fs), e, Sr.run.let(p, Rt.Sub(Rt.L(1n), Rt.N(1n)), Me9.Input.cell(), ls, s, fs, Nt.Wd.num{k}, Me9.one.less(k, fits)),
        Sr.run.cell(p, Me9.Byte.cell(), Me9.Input.exps(), Me9.Input.again(), ls1, s, fs, Me9.Byte.wds(x, w), w2, s2,
          (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Mem.byte(m, Hp.Eng.pages(g), Nt.Place.of(k, a)), Some{Nt.Wd.word{8n, x}}, byte) : {Nt.Wds.cons(_, Some{[w]}) == Some{Me9.Byte.wds(x, w)} : Maybe<&2, List<&2, Nt.Wd>>}; {==}
            : {Nt.State.exps(s, Me9.Input.exps(), ls1) == Some{Me9.Byte.wds(x, w)} : Maybe<&2, List<&2, Nt.Wd>>}), made))))

def bounds(+own9: Dp9.Deep(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +a: Nat, +k: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  ready: Ready(own9, y, q, max, fl, ak, z, bs, a, 1n+k, xs, w, Ss.Here{m, r, g, new, old})) -> Me9.Bounds(k, Nt.Byte.words(By.len(bs)), a, Ow.Top(g)):
  ((+live, _), (_, (_, (_, (_, (_, (room, low))))))) = ready
  +end = Ow.Top(g)
  Me9.bounds.of(k, Nt.Byte.words(By.len(bs)), a, Gc.Regs.hp(r), Hp.Regs.most(y, r), end, Sh.cell.most(y, r, Nat.add(1n+k, 1n+k), room), low,
    L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ow.top.of(Dp9.own(own9), y, fine, q, max, r, g, new, old, live)))

def ready.live(+own9: Dp9.Deep(), -y: Rt.Layout, -q: Gc.Lim, -max: Nat, -fl: Nt.Wd, -ak: List<&2, Bool>, -z: Gc.Tree, -bs: List<&2, Word(8n)>, -a: Nat, -n: Nat, -xs: List<&2, Word(8n)>, -w: Nt.Wd, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  ready: Ready(own9, y, q, max, fl, ak, z, bs, a, n, xs, w, Ss.Here{m, r, g, new, old})) -> Ow.Live(Dp9.own(own9), y, q, max, r, g, new, old):
  ((live, _), _) = ready
  live

def ready.words(+own9: Dp9.Deep(), -y: Rt.Layout, -q: Gc.Lim, -max: Nat, -fl: Nt.Wd, -ak: List<&2, Bool>, -z: Gc.Tree, -bs: List<&2, Word(8n)>, -a: Nat, -n: Nat, -xs: List<&2, Word(8n)>, -w: Nt.Wd, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  ready: Ready(own9, y, q, max, fl, ak, z, bs, a, n, xs, w, Ss.Here{m, r, g, new, old})) -> By.words(bs, m, a):
  (_, (_, (_, (_, (_, (h, _)))))) = ready
  h

def made.state(+own9: Dp9.Deep(), -y: Rt.Layout, -x: Word(8n), -xs: List<&2, Word(8n)>, -w: Nt.Wd, -q: Gc.Lim, -max: Nat, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, made: Ow.Cell.made(Dp9.own(own9), y, q, max, m, r, g, new, old, Me9.Byte.cell(), Me9.Byte.wds(x, w), Me9.Byte.trees(x, xs))) ->
  {Nt.State.cell(Ow.state(Dp9.own(own9), m, r, g), Me9.Byte.cell(), Me9.Byte.wds(x, w)) == Nt.Made{Me9.Byte.word(x, w, r), SsQ.Here.state(Dp9.own(own9), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w)))} : Nt.Made}:
  (e, _) = made
  e

def round.goes(+own9: Dp9.Deep(), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Bf.Has(fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +rest: List<&2, Word(8n)>, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +ready: Ready(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, 1n+By.len(rest), xs, w, Ss.Here{m, r, g, new, old})) ->
  {Me9.Input.run(p, a, 1n+By.len(rest), w, Ow.state(Dp9.own(own9), m, r, g), fs) ==
    Nt.Ins.run(p, Me9.Input.again(), [Nt.Wd.adr{a}, Nt.Wd.num{1n+By.len(rest)}, w, Nt.Wd.num{By.len(rest)}, Me9.Byte.word(x, w, r)], SsQ.Here.state(Dp9.own(own9), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w))), fs) : Nt.Res}:
  +bs = By.Back(Con{x, rest}, xs)
  +k = By.len(rest)
  +end = Ow.Top(g)
  +live = ready.live(own9, y, q, max, fl, ak, z, bs, a, 1n+k, xs, w, m, r, g, new, old, ready)
  +pg = Ow.pages(g)
  +bd = bounds(own9, y, fine, q, max, fl, ak, z, bs, a, k, xs, w, m, r, g, new, old, ready)
  round.run(own9, p, y, fs, linked, a, k, x, w, m, r, g, Me9.Byte.word(x, w, r), SsQ.Here.state(Dp9.own(own9), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w))),
    Ft.below(k, end, Ow.cap.of(g, end, Ow.engine(Dp9.own(own9), y, q, max, r, g, new, old, live), pg), L.fst(Gc.Le(k, end), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end), bd)),
    By.byte.at(k, bs, x, m, Hp.Eng.pages(g), end, a, pg, L.snd(Gc.Le(k, end), Gc.Le(Nat.add(Nt.Byte.words(By.len(bs)), a), end), bd), By.back.next(rest, x, xs), ready.words(own9, y, q, max, fl, ak, z, bs, a, 1n+k, xs, w, m, r, g, new, old, ready)),
    made.state(own9, y, x, xs, w, q, max, m, r, g, new, old, byte.made(own9, y, fine, q, max, fl, ak, z, bs, a, k, x, xs, w, m, r, g, new, old, ready)))

def round.step(+own9: Dp9.Deep(), +p: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Bf.Has(fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +rest: List<&2, Word(8n)>, +x: Word(8n), +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +ready: Ready(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, 1n+By.len(rest), xs, w, Ss.Here{m, r, g, new, old})) ->
  {Me9.Input.run(1n+p, a, 1n+By.len(rest), w, Ow.state(Dp9.own(own9), m, r, g), fs) == Me9.Input.run(p, a, By.len(rest), Me9.Byte.word(x, w, r), SsQ.Here.state(Dp9.own(own9), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w))), fs) : Nt.Res}:
  +k = By.len(rest)
  +w2 = Me9.Byte.word(x, w, r)
  +s2 = SsQ.Here.state(Dp9.own(own9), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w)))
  +ls = {[Nt.Wd.adr{a}, Nt.Wd.num{1n+k}, w, Nt.Wd.num{k}, w2] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Me9.Input.run(1n+p, a, 1n+k, w, Ow.state(Dp9.own(own9), m, r, g), fs), Nt.Ins.run(1n+p, Me9.Input.again(), ls, s2, fs), Me9.Input.run(p, a, k, w2, s2, fs), round.goes(own9, 1n+p, y, fine, fs, linked, q, max, fl, ak, z, a, rest, x, xs, w, m, r, g, new, old, ready),
    Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.input()}, [Rt.L(0n), Rt.L(3n), Rt.L(4n)], ls, s2, fs, [Nt.Wd.adr{a}, Nt.Wd.num{k}, w2], {==}))

def last.begun(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, ready: Ready(own9, y, q, max, fl, ak, z, xs, a, 0n, xs, w, Ss.Here{m, r, g, new, old})) ->
  TsN.Begun(own9, y, q, max, fl, ak, z, xs, Ss.Here{m, r, g, new, old}, w):
  (live, (hz, (hk, (hw, (_, (_, (room, _))))))) = ready
  (live, (Me9.room.none(r, room), (hz, (hw, (hk, Unit{})))))

def last.all(+own9: Dp9.Deep(), +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Bf.Has(fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, ready: Ready(own9, y, q, max, fl, ak, z, xs, a, 0n, xs, w, Ss.Here{m, r, g, new, old})) ->
  Goes(own9, y, q, max, fl, ak, z, xs, fs, 1n, p => Me9.Input.run(p, a, 0n, w, Ow.state(Dp9.own(own9), m, r, g), fs)):
  +s = Ow.state(Dp9.own(own9), m, r, g)
  goes.step(own9, y, q, max, fl, ak, z, xs, fs, 0n, p => Me9.Input.run(p, a, 0n, w, s, fs), p => Nt.Ins.run(p, Ts.Turn.code(), [w], s, fs), +p => last.goes(own9, p, y, fs, linked, a, w, m, r, g), +p => last.goes(own9, p, y, fs, linked, a, w, m, r, g),
    last.run(own9, 0n, y, fs, linked, a, w, m, r, g), (w, (Ss.Here{m, r, g, new, old}, (last.begun(own9, y, q, max, fl, ak, z, a, xs, w, m, r, g, new, old, ready), (+p => {==}, +p => lt => K.lt.zero({Nt.Ins.run(p, Ts.Turn.code(), [w], s, fs) == Nt.Res.more{} : Nt.Res}, p, lt))))))

def ready.back(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +n: Nat, +x: Word(8n), +rest: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, +w: Nt.Wd, +h: Ss.Here, ready: Ready(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, n, ys, w, h)) ->
  Ready(own9, y, q, max, fl, ak, z, By.Back(rest, Con{x, xs}), a, n, ys, w, h):
  %Equal.sym(List<&2, Word(8n)>, By.Back(rest, Con{x, xs}), By.Back(Con{x, rest}, xs), Me9.back.con(x, rest, xs)) : Ready(own9, y, q, max, fl, ak, z, _, a, n, ys, w, h)
  ready

def goes.back(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +x: Word(8n), +rest: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +fs: List<&2, Nt.Fun>, +k: Nat, -run: Nat -> Nt.Res, g: Goes(own9, y, q, max, fl, ak, z, By.Back(rest, Con{x, xs}), fs, k, run)) -> Goes(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), fs, k, run):
  %Me9.back.con(x, rest, xs) : Goes(own9, y, q, max, fl, ak, z, _, fs, k, run)
  g

def Loop(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +rs: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +h: Ss.Here) -> Type:
  Goes(own9, y, q, max, fl, ak, z, By.Back(rs, xs), fs, 1n+By.len(rs), p => Me9.Input.run(p, a, By.len(rs), w, SsQ.Here.state(Dp9.own(own9), h), fs))

def loop.con(+own9: Dp9.Deep(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Bf.Has(fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +x: Word(8n), +rest: List<&2, Word(8n)>, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +ready: Ready(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, 1n+By.len(rest), xs, w, Ss.Here{m, r, g, new, old}), ih: Loop(own9, y, q, max, fl, ak, z, a, fs, rest, Con{x, xs}, Me9.Byte.word(x, w, r), ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w)))) ->
  Loop(own9, y, q, max, fl, ak, z, a, fs, Con{x, rest}, xs, w, Ss.Here{m, r, g, new, old}):
  +k = By.len(rest)
  +h2 = ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w))
  goes.step(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), fs, 1n+k, p => Me9.Input.run(p, a, 1n+k, w, Ow.state(Dp9.own(own9), m, r, g), fs), p => Me9.Input.run(p, a, k, Me9.Byte.word(x, w, r), SsQ.Here.state(Dp9.own(own9), h2), fs),
    +p => round.step(own9, p, y, fine, fs, linked, q, max, fl, ak, z, a, rest, x, xs, w, m, r, g, new, old, ready), +p => round.step(own9, p, y, fine, fs, linked, q, max, fl, ak, z, a, rest, x, xs, w, m, r, g, new, old, ready),
    round.goes(own9, 0n, y, fine, fs, linked, q, max, fl, ak, z, a, rest, x, xs, w, m, r, g, new, old, ready), goes.back(own9, y, q, max, fl, ak, z, x, rest, xs, fs, 1n+k, p => Me9.Input.run(p, a, k, Me9.Byte.word(x, w, r), SsQ.Here.state(Dp9.own(own9), h2), fs), ih))

def ready.as(+own9: Dp9.Deep(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +bs: List<&2, Word(8n)>, +bs2: List<&2, Word(8n)>, +a: Nat, +n: Nat, +n2: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, +h: Ss.Here, +eb: {bs == bs2 : List<&2, Word(8n)>}, +en: {n == n2 : Nat},
  ready: Ready(own9, y, q, max, fl, ak, z, bs, a, n, xs, w, h)) -> Ready(own9, y, q, max, fl, ak, z, bs2, a, n2, xs, w, h):
  %eb : Ready(own9, y, q, max, fl, ak, z, _, a, n2, xs, w, h)
  %en : Ready(own9, y, q, max, fl, ak, z, bs, a, _, xs, w, h)
  ready

def loop(+own9: Dp9.Deep(), rs: List<&2, Word(8n)>, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Bf.Has(fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +ak: List<&2, Bool>, +z: Gc.Tree, +a: Nat, +xs: List<&2, Word(8n)>, +w: Nt.Wd, h: Ss.Here, +ready: Ready(own9, y, q, max, fl, ak, z, By.Back(rs, xs), a, By.len(rs), xs, w, h)) ->
  Loop(own9, y, q, max, fl, ak, z, a, fs, rs, xs, w, h):
  match rs h:
    case Nil{} Ss.Here{+m, +r, +g, +new, +old}:
      last.all(own9, y, fs, linked, q, max, fl, ak, z, a, xs, w, m, r, g, new, old, ready.as(own9, y, q, max, fl, ak, z, By.Back(Nil{}, xs), xs, a, By.len(Nil{}), 0n, xs, w, Ss.Here{m, r, g, new, old}, {==}, {==}, ready))
    case Con{+x, +rest} Ss.Here{+m, +r, +g, +new, +old}:
      +k = By.len(rest)
      +h2 = ShQ.Here.made(Dp9.own(own9), y, m, r, g, new, old, Me9.Byte.wds(x, w))
      +rd = {ready.as(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), By.Back(Con{x, rest}, xs), a, By.len(Con{x, rest}), 1n+k, xs, w, Ss.Here{m, r, g, new, old}, {==}, {==}, ready) : Ready(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, 1n+k, xs, w, Ss.Here{m, r, g, new, old})}
      loop.con(own9, y, fine, fs, linked, q, max, fl, ak, z, a, x, rest, xs, w, m, r, g, new, old, rd, loop(own9, rest, y, fine, fs, linked, q, max, fl, ak, z, a, Con{x, xs}, Me9.Byte.word(x, w, r), h2,
        ready.back(own9, y, q, max, fl, ak, z, a, k, x, rest, xs, Con{x, xs}, Me9.Byte.word(x, w, r), h2, round.of(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, k, x, xs, w, m, r, g, new, old, rd, Ow.low.of(Dp9.own(own9), y, fine, q, max, r, g, new, old, ready.live(own9, y, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, 1n+k, xs, w, m, r, g, new, old, rd)), byte.made(own9, y, fine, q, max, fl, ak, z, By.Back(Con{x, rest}, xs), a, k, x, xs, w, m, r, g, new, old, rd)))))
