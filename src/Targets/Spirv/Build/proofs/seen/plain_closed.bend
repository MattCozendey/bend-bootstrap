# closed.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../shared/roles/proofs/closed.bend as Me0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Runtime/proofs/bulk_call.bend as Bc
import ../../../../../Shared/proofs/kit.bend as K
import ./plain_gc_spec.bend as Gc0

def Enter(+own9: Ow.Own, d: Maybe<&2, Nt.Fun>, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: Me0.Funs(), k: Nt.Res -> Nt.Res) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => k(Gv9.Ins.run(own9, p, b, ws, s, fs)))

def enter(+own9: Ow.Own, +u: Nat, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +us: Me0.Us(), +fs: Me0.Funs(), +gs: Me0.Funs(), o: Me0.One(u, us, fs, gs), -k: Nt.Res -> Nt.Res, -l: Nt.Res -> Nt.Res,
  go: @+b: Nt.Ins -> @+hb: Me0.T(Me0.within(b, us)) -> Me0.Eq(Gv9.Ins.run(own9, p, b, ws, s, fs), Gv9.Ins.run(own9, p, b, ws, s, gs)), same: @+r: Nt.Res -> Me0.Eq(k(r), l(r))) ->
  Me0.Eq(Enter(own9, Nt.Fun.find(fs, Nt.Fn.rt{u}), p, ws, s, fs, r => k(r)), Enter(own9, Nt.Fun.find(gs, Nt.Fn.rt{u}), p, ws, s, gs, r => l(r))):
  (+e, +w) = o
  +d = Nt.Fun.find(fs, Nt.Fn.rt{u})
  %e : Me0.Eq(Enter(own9, d, p, ws, s, fs, r => k(r)), Enter(own9, _, p, ws, s, gs, r => l(r)))
  Me0.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), b => k(Gv9.Ins.run(own9, p, b, ws, s, fs)), b => l(Gv9.Ins.run(own9, p, b, ws, s, gs)), +b => q =>
    (%go(b)(Me0.code.in(d, List.length(&2, Nt.Wd, ws), b, us, q, w)) : Me0.Eq(k(Gv9.Ins.run(own9, p, b, ws, s, fs)), l(_)); same(Gv9.Ins.run(own9, p, b, ws, s, fs))))

def EnterC(+own9: Ow.Own, +u: Nat, d: Maybe<&2, Nt.Fun>, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: Me0.Funs(), k: Nt.Res -> Nt.Res) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), +b => k(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs)))

def enterc(+own9: Ow.Own, +u: Nat, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +us: Me0.Us(), +fs: Me0.Funs(), +gs: Me0.Funs(), o: Me0.One(u, us, fs, gs), -k: Nt.Res -> Nt.Res, -l: Nt.Res -> Nt.Res,
  go: @+b: Nt.Ins -> @+hb: Me0.T(Me0.within(b, us)) -> Me0.Eq(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs), Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, gs)), same: @+r: Nt.Res -> Me0.Eq(k(r), l(r))) ->
  Me0.Eq(EnterC(own9, u, Nt.Fun.find(fs, Nt.Fn.rt{u}), p, ws, s, fs, r => k(r)), EnterC(own9, u, Nt.Fun.find(gs, Nt.Fn.rt{u}), p, ws, s, gs, r => l(r))):
  (+e, +w) = o
  +d = Nt.Fun.find(fs, Nt.Fn.rt{u})
  %e : Me0.Eq(EnterC(own9, u, d, p, ws, s, fs, r => k(r)), EnterC(own9, u, _, p, ws, s, gs, r => l(r)))
  Me0.code(Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)), +b => k(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs)), +b => l(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, gs)), +b => q =>
    (%go(b)(Me0.code.in(d, List.length(&2, Nt.Wd, ws), b, us, q, w)) : Me0.Eq(k(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs)), l(_)); same(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs))))

def enterp.if(b: Bool, +own9: Ow.Own, +u: Nat, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +us: Me0.Us(), +fs: Me0.Funs(), +gs: Me0.Funs(), o: Me0.One(u, us, fs, gs), -k: Nt.Res -> Nt.Res, -l: Nt.Res -> Nt.Res,
  go: @+b: Nt.Ins -> @+hb: Me0.T(Me0.within(b, us)) -> Me0.Eq(Gv9.Ins.run(own9, p, b, ws, s, fs), Gv9.Ins.run(own9, p, b, ws, s, gs)), same: @+r: Nt.Res -> Me0.Eq(k(r), l(r))) ->
  Me0.Eq(Enter(own9, Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, Nt.Fun.find(fs, Nt.Fn.rt{u})), p, ws, s, fs, r => k(r)), Enter(own9, Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, Nt.Fun.find(gs, Nt.Fn.rt{u})), p, ws, s, gs, r => l(r))):
  match b:
    case True{}:
      {==}
    case False{}:
      enter(own9, u, p, ws, s, us, fs, gs, o, k, l, go, same)

def enterp(+own9: Ow.Own, +u: Nat, +p: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +us: Me0.Us(), +fs: Me0.Funs(), +gs: Me0.Funs(), o: Me0.One(u, us, fs, gs), -k: Nt.Res -> Nt.Res, -l: Nt.Res -> Nt.Res,
  go: @+b: Nt.Ins -> @+hb: Me0.T(Me0.within(b, us)) -> Me0.Eq(Gv9.Ins.run(own9, p, b, ws, s, fs), Gv9.Ins.run(own9, p, b, ws, s, gs)), same: @+r: Nt.Res -> Me0.Eq(k(r), l(r))) ->
  Me0.Eq(Enter(own9, Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), p, ws, s, fs, r => k(r)), Enter(own9, Ck.Plain.find(Gv9.rule(own9), gs, Nt.Fn.rt{u}), p, ws, s, gs, r => l(r))):
  enterp.if(Ck.Marked(Gv9.rule(own9), Nt.Fn.rt{u}), own9, u, p, ws, s, us, fs, gs, o, k, l, go, same)

def goes(+own9: Ow.Own, n: Nat, c: Nt.Ins, +us: Me0.Us(), +fs: Me0.Funs(), +gs: Me0.Funs(), +a: Me0.Agree(us, us, fs, gs), +ls: List<&2, Nt.Wd>, +s: Nt.State, +h: Me0.T(Me0.within(c, us))) -> Me0.Eq(Gv9.Ins.run(own9, n, c, ls, s, fs), Gv9.Ins.run(own9, n, c, ls, s, gs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      Me0.word(Gv9.State.exp(own9, s, e, ls), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => goes(own9, n0, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s, h))
    case +n0 Nt.Ins.if{+o, +x, +y, +t, +m}:
      Me0.test(Gv9.State.test(own9, s, o, x, y, ls), Gv9.Ins.run(own9, n0, t, ls, s, fs), Gv9.Ins.run(own9, n0, m, ls, s, fs), Gv9.Ins.run(own9, n0, t, ls, s, gs), Gv9.Ins.run(own9, n0, m, ls, s, gs),
        goes(own9, n0, t, us, fs, gs, a, ls, s, K.and.l(Me0.within(t, us), Me0.within(m, us), h)), goes(own9, n0, m, us, fs, gs, a, ls, s, K.and.r(Me0.within(t, us), Me0.within(m, us), h)))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      Me0.words(Gv9.State.exps(own9, s, es, ls), ws => Nt.Res.made(Gv9.State.cell(own9, s, t, ws), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Gv9.State.cell(own9, s, t, ws), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +ws =>
        Me0.made(Gv9.State.cell(own9, s, t, ws), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => goes(own9, n0, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s2, h)))
    case +n0 Nt.Ins.store{+b, +i, +e, +d}:
      Me0.adr(Nt.Wd.plus(Gv9.State.exp(own9, s, b, ls), i), q => Nt.Res.word(Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Gv9.State.store(own9, s, q, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs))), q => Nt.Res.word(Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Gv9.State.store(own9, s, q, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, gs))), +q =>
        Me0.word(Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Gv9.State.store(own9, s, q, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs)), w => Nt.Res.state(Gv9.State.store(own9, s, q, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, gs)), +w =>
          Me0.state(Gv9.State.store(own9, s, q, w), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, gs), +s2 => goes(own9, n0, d, us, fs, gs, a, ls, s2, h))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      Me0.word(Gv9.State.exp(own9, s, e, ls), w => Gv9.Ins.run(own9, n0, d, ls, Nt.State.set(s, i, w), fs), w => Gv9.Ins.run(own9, n0, d, ls, Nt.State.set(s, i, w), gs), +w => goes(own9, n0, d, us, fs, gs, a, ls, Nt.State.set(s, i, w), h))
    case +n0 Nt.Ins.put{+b, +x, +e, +d}:
      K.ff(Me0.Eq(Gv9.Ins.run(own9, n0, Nt.Ins.put{b, x, e, d}, ls, s, fs), Gv9.Ins.run(own9, n0, Nt.Ins.put{b, x, e, d}, ls, s, gs)), h)
    case +n0 Nt.Ins.grow{+e, +d}:
      Me0.num(Gv9.State.exp(own9, s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k =>
        Me0.made(Nt.State.grow(s, k), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => goes(own9, n0, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s2, h)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      Me0.word(Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, e, ls)), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s, gs), +w => goes(own9, n0, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s, h))
    case +n0 Nt.Ins.flat_set{+b, +e, +d}:
      Me0.word(Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, b, ls), w), s), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, b, ls), w), s), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, gs)), +w =>
        Me0.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, b, ls), w), s), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, fs), s2 => Gv9.Ins.run(own9, n0, d, ls, s2, gs), +s2 => goes(own9, n0, d, us, fs, gs, a, ls, s2, h)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      Me0.num(Gv9.State.exp(own9, s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, gs)), +k =>
        Me0.made(Nt.State.flat.grow(s, k), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Ins.run(own9, n0, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 => goes(own9, n0, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s2, h)))
    case 0n Nt.Ins.call{_, _, _}:
      {==}
    case 1n+(+p) Nt.Ins.call{+u, +es, +d}:
      +o = Me0.agree.at(us, u, us, fs, gs, a, K.and.l(Me0.has(us, u), Me0.within(d, us), h))
      Me0.words(Gv9.State.exps(own9, s, es, ls), ws => EnterC(own9, u, Nt.Fun.find(fs, Nt.Fn.rt{u}), p, ws, s, fs, r => Nt.Res.then(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
        ws => EnterC(own9, u, Nt.Fun.find(gs, Nt.Fn.rt{u}), p, ws, s, gs, r => Nt.Res.then(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws =>
          enterc(own9, u, p, ws, s, us, fs, gs, o, r => Nt.Res.then(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), r => Nt.Res.then(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)),
            +b => +hb => Bc.eq.call(Gv9.rule(own9), Nt.Fn.rt{u}, ws, s, Nt.Ins.run(p, b, ws, s, fs), Nt.Ins.run(p, b, ws, s, gs), +ws2 => +s0 => Gv9.Ins.run(own9, p, b, ws2, s0, fs), +ws2 => +s0 => Gv9.Ins.run(own9, p, b, ws2, s0, gs), Me0.goes(p, b, us, fs, gs, a, ws, s, hb), +ws2 => +s0 => goes(own9, p, b, us, fs, gs, a, ws2, s0, hb)), +r => Me0.then(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 =>
              goes(own9, 1n+p, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s2, K.and.r(Me0.has(us, u), Me0.within(d, us), h)))))
    case 0n Nt.Ins.fix{+o, +x, +y, +b, +u, _, +d}:
      Me0.fix(Gv9.State.test(own9, s, o, x, y, ls), Gv9.State.exp(own9, s, b, ls), w => Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), w => Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, gs), Nt.Res.more{}, Nt.Res.more{},
        +w => goes(own9, 0n, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s, K.and.r(Me0.has(us, u), Me0.within(d, us), h)), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +b, +u, +es, +d}:
      +q = Me0.agree.at(us, u, us, fs, gs, a, K.and.l(Me0.has(us, u), Me0.within(d, us), h))
      +hd = K.and.r(Me0.has(us, u), Me0.within(d, us), h)
      Me0.fix(Gv9.State.test(own9, s, o, x, y, ls), Gv9.State.exp(own9, s, b, ls), w => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), w => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, gs),
        Nt.Res.words(Gv9.State.exps(own9, s, es, ls), ws => Enter(own9, Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), p, ws, s, fs, r => Nt.Res.need(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))),
        Nt.Res.words(Gv9.State.exps(own9, s, es, ls), ws => Enter(own9, Ck.Plain.find(Gv9.rule(own9), gs, Nt.Fn.rt{u}), p, ws, s, gs, r => Nt.Res.need(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)))),
        +w => goes(own9, 1n+p, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s, hd),
        Me0.words(Gv9.State.exps(own9, s, es, ls), ws => Enter(own9, Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), p, ws, s, fs, r => Nt.Res.need(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
          ws => Enter(own9, Ck.Plain.find(Gv9.rule(own9), gs, Nt.Fn.rt{u}), p, ws, s, gs, r => Nt.Res.need(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs))), +ws =>
            enterp(own9, u, p, ws, s, us, fs, gs, q, r => Nt.Res.need(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), r => Nt.Res.need(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs)),
              +v => +hv => goes(own9, p, v, us, fs, gs, a, ws, s, hv), +r => Me0.need(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, gs), +w => +s2 =>
                goes(own9, 1n+p, d, us, fs, gs, a, Nt.Wds.snoc(ls, w), s2, hd)))))
    case 0n Nt.Ins.jump{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.jump{Nt.Fn.rt{+u}, +es}:
      +o = Me0.agree.at(us, u, us, fs, gs, a, h)
      Me0.words(Gv9.State.exps(own9, s, es, ls), ws => Enter(own9, Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), p, ws, s, fs, r => r), ws => Enter(own9, Ck.Plain.find(Gv9.rule(own9), gs, Nt.Fn.rt{u}), p, ws, s, gs, r => r), +ws =>
        enterp(own9, u, p, ws, s, us, fs, gs, o, r => r, r => r, +b => +hb => goes(own9, p, b, us, fs, gs, a, ws, s, hb), +r => {==}))
    case 1n+(+p) Nt.Ins.jump{Nt.Fn.def{+t, +k, +i}, +es}:
      K.ff(Me0.Eq(Gv9.Ins.run(own9, 1n+p, Nt.Ins.jump{Nt.Fn.def{t, k, i}, es}, ls, s, fs), Gv9.Ins.run(own9, 1n+p, Nt.Ins.jump{Nt.Fn.def{t, k, i}, es}, ls, s, gs)), h)
    case 0n Nt.Ins.goto{_, _}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      K.ff(Me0.Eq(Gv9.Ins.run(own9, 1n+p, Nt.Ins.goto{i, es}, ls, s, fs), Gv9.Ins.run(own9, 1n+p, Nt.Ins.goto{i, es}, ls, s, gs)), h)
    case _ Nt.Ins.ret{_}:
      {==}
    case _ Nt.Ins.trap{}:
      {==}

def helper(+own9: Ow.Own, +n: Nat, +u: Nat, +us: Me0.Us(), +fs: Me0.Funs(), +gs: Me0.Funs(), +a: Me0.Agree(us, us, fs, gs), +ws: List<&2, Nt.Wd>, +s: Nt.State, +h: Me0.T(Me0.has(us, u))) -> Me0.Eq(Gc0.Fn.run(own9, n, Nt.Fn.rt{u}, ws, s, fs), Gc0.Fn.run(own9, n, Nt.Fn.rt{u}, ws, s, gs)):
  enterc(own9, u, n, ws, s, us, fs, gs, Me0.agree.at(us, u, us, fs, gs, a, h), r => r, r => r, +b => +hb => Bc.eq.call(Gv9.rule(own9), Nt.Fn.rt{u}, ws, s, Nt.Ins.run(n, b, ws, s, fs), Nt.Ins.run(n, b, ws, s, gs), +ws2 => +s0 => Gv9.Ins.run(own9, n, b, ws2, s0, fs), +ws2 => +s0 => Gv9.Ins.run(own9, n, b, ws2, s0, gs), Me0.goes(n, b, us, fs, gs, a, ws, s, hb), +ws2 => +s0 => goes(own9, n, b, us, fs, gs, a, ws2, s0, hb)), +r => {==})
