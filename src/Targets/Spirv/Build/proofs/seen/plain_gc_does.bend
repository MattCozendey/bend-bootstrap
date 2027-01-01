# gc_does.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/gc_does.bend as Me0
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Native/proofs/checked_at.bend as At
import ../../../../../Compiler/Native/proofs/view.bend as Nv

def Does(+own9: Ow.Own, c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res) -> Data:
  match c:
    case Nt.Ins.let{+e, +d}:
      Hp.Ex(Nt.Wd, w => Sp.And({Gv9.State.exp(own9, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Does(own9, d, q, Nt.Wds.snoc(ls, w), s, fs, r)))
    case Nt.Ins.if{+o, +x, +y, +h, +m}:
      Sp.Alt(Sp.And({Gv9.State.test(own9, s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, Does(own9, h, q, ls, s, fs, r)),
        Sp.And({Gv9.State.test(own9, s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}, Does(own9, m, q, ls, s, fs, r)))
    case Nt.Ins.cell{+t, +es, +d}:
      Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, u => Sp.And({Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
        Sp.And({Gv9.State.cell(own9, s, t, ws) == Nt.Made{w, u} : Nt.Made}, Does(own9, d, q, Nt.Wds.snoc(ls, w), u, fs, r))))))
    case Nt.Ins.call{+u, +es, +d}:
      Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
        Sp.And({Sp0.Fn.run(own9, q, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, Does(own9, d, q, Nt.Wds.snoc(ls, w), t, fs, r))))))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      Sp.Alt(Hp.Ex(Nt.Wd, w => Sp.And({Gv9.State.test(own9, s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>},
          Sp.And({Gv9.State.exp(own9, s, a, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Does(own9, d, q, Nt.Wds.snoc(ls, w), s, fs, r)))),
        Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Gv9.State.test(own9, s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>},
          Sp.And({Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, Sp.And({Sp0.Fn.at(own9, q, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res},
            Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.none{}, w, w) == Some{True{}} : Maybe<&2, Bool>}, {Nt.Res.ret{Nt.Status.none(), t} == r : Nt.Res}),
              Sp.And({Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}, Does(own9, d, q, Nt.Wds.snoc(ls, w), t, fs, r))))))))))
    case Nt.Ins.store{+a, +i, +e, +d}:
      Hp.Ex(Nat, b => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Nt.Wd.plus(Gv9.State.exp(own9, s, a, ls), i) == Some{b} : Maybe<&2, Nat>},
        Sp.And({Gv9.State.exp(own9, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Sp.And({Gv9.State.store(own9, s, b, w) == Some{t} : Maybe<&2, Nt.State>}, Does(own9, d, q, ls, t, fs, r)))))))
    case Nt.Ins.set{+i, +e, +d}:
      Hp.Ex(Nt.Wd, w => Sp.And({Gv9.State.exp(own9, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Does(own9, d, q, ls, Nt.State.set(s, i, w), fs, r)))
    case Nt.Ins.put{+a, +x, +e, +d}:
      Hp.Ex(Nt.Place, p => Hp.Ex(Word(8n), b => Hp.Ex(Nt.State, t => Sp.And({Nt.Wd.place(Gv9.State.exp(own9, s, a, ls), Gv9.State.exp(own9, s, x, ls)) == Some{p} : Maybe<&2, Nt.Place>},
        Sp.And({Gv9.State.exp(own9, s, e, ls) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}, Sp.And({Gv9.State.put(own9, s, p, b) == Some{t} : Maybe<&2, Nt.State>}, Does(own9, d, q, ls, t, fs, r)))))))
    case Nt.Ins.grow{+e, +d}:
      Hp.Ex(Nat, k => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Gv9.State.exp(own9, s, e, ls) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>},
        Sp.And({Nt.State.grow(s, k) == Nt.Made{w, t} : Nt.Made}, Does(own9, d, q, Nt.Wds.snoc(ls, w), t, fs, r))))))
    case Nt.Ins.jump{+f, +es}:
      Hp.Ex(List<&2, Nt.Wd>, ws => Sp.And({Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, {Sp0.Fn.at(own9, q, f, ws, s, fs) == r : Nt.Res}))
    case Nt.Ins.goto{+i, +es}:
      Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Nt.Wd, x => Sp.And({Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
        Sp.And({Gv9.State.exp(own9, s, i, ls) == Some{x} : Maybe<&2, Nt.Wd>}, {Sp0.Wd.run(own9, q, x, ws, s, fs) == r : Nt.Res}))))
    case Nt.Ins.ret{+e}:
      Hp.Ex(Nt.Wd, w => Sp.And({Gv9.State.exp(own9, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, {Nt.Res.ret{w, s} == r : Nt.Res}))
    case Nt.Ins.trap{}:
      {Nt.Res.trap{} == r : Nt.Res}
    case Nt.Ins.flat_get{+e, +d}:
      Hp.Ex(Nt.Wd, w => Sp.And({Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, e, ls)) == Some{w} : Maybe<&2, Nt.Wd>}, Does(own9, d, q, Nt.Wds.snoc(ls, w), s, fs, r)))
    case Nt.Ins.flat_set{+a, +e, +d}:
      Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Gv9.State.exp(own9, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
        Sp.And({Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s) == Some{t} : Maybe<&2, Nt.State>}, Does(own9, d, q, ls, t, fs, r)))))
    case Nt.Ins.flat_grow{+e, +d}:
      Hp.Ex(Nat, k => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Gv9.State.exp(own9, s, e, ls) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>},
        Sp.And({Nt.State.flat.grow(s, k) == Nt.Made{w, t} : Nt.Made}, Does(own9, d, q, Nt.Wds.snoc(ls, w), t, fs, r))))))

def does.ok(+own9: Ow.Own, c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, h: Does(own9, c, q, ls, s, fs, r)) -> {Gv9.Ins.run(own9, 1n+q, c, ls, s, fs) == r : Nt.Res}:
  match c h:
    case Nt.Ins.let{+e, +d} Tuple{+w, Tuple{g, k}}:
      Me0.word.to(Gv9.State.exp(own9, s, e, ls), w, w => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), r, g, does.ok(own9, d, q, Nt.Wds.snoc(ls, w), s, fs, r, k))
    case Nt.Ins.if{+o, +x, +y, +a, +b} Inl{Tuple{g, k}}:
      Me0.if.to(Gv9.State.test(own9, s, o, x, y, ls), True{}, u => Gv9.Ins.run(own9, 1n+q, a, ls, s, fs), u => Gv9.Ins.run(own9, 1n+q, b, ls, s, fs), r, g, does.ok(own9, a, q, ls, s, fs, r, k))
    case Nt.Ins.if{+o, +x, +y, +a, +b} Inr{Tuple{g, k}}:
      Me0.if.to(Gv9.State.test(own9, s, o, x, y, ls), False{}, u => Gv9.Ins.run(own9, 1n+q, a, ls, s, fs), u => Gv9.Ins.run(own9, 1n+q, b, ls, s, fs), r, g, does.ok(own9, b, q, ls, s, fs, r, k))
    case Nt.Ins.cell{+t, +es, +d} Tuple{+ws, Tuple{+w, Tuple{+u, Tuple{g1, Tuple{g2, k}}}}}:
      Me0.words.to(Gv9.State.exps(own9, s, es, ls), ws, ws => Nt.Res.made(Gv9.State.cell(own9, s, t, ws), w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)), r, g1,
        Me0.made.to(Gv9.State.cell(own9, s, t, ws), w, u, w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g2, does.ok(own9, d, q, Nt.Wds.snoc(ls, w), u, fs, r, k)))
    case Nt.Ins.store{+a, +i, +e, +d} Tuple{+b, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, k}}}}}}:
      Me0.adr.to(Nt.Wd.plus(Gv9.State.exp(own9, s, a, ls), i), b, b => Nt.Res.word(Gv9.State.exp(own9, s, e, ls), w => Nt.Res.state(Gv9.State.store(own9, s, b, w), s2 => Gv9.Ins.run(own9, 1n+q, d, ls, s2, fs))), r, g1,
        Me0.word.to(Gv9.State.exp(own9, s, e, ls), w, w => Nt.Res.state(Gv9.State.store(own9, s, b, w), s2 => Gv9.Ins.run(own9, 1n+q, d, ls, s2, fs)), r, g2,
          Me0.state.to(Gv9.State.store(own9, s, b, w), t, s2 => Gv9.Ins.run(own9, 1n+q, d, ls, s2, fs), r, g3, does.ok(own9, d, q, ls, t, fs, r, k))))
    case Nt.Ins.set{+i, +e, +d} Tuple{+w, Tuple{g, k}}:
      Me0.word.to(Gv9.State.exp(own9, s, e, ls), w, w => Gv9.Ins.run(own9, 1n+q, d, ls, Nt.State.set(s, i, w), fs), r, g, does.ok(own9, d, q, ls, Nt.State.set(s, i, w), fs, r, k))
    case Nt.Ins.put{+a, +x, +e, +d} Tuple{+p, Tuple{+b, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, k}}}}}}:
      Me0.place.to(Nt.Wd.place(Gv9.State.exp(own9, s, a, ls), Gv9.State.exp(own9, s, x, ls)), p, p => Nt.Res.byte(Gv9.State.exp(own9, s, e, ls), b => Nt.Res.state(Gv9.State.put(own9, s, p, b), s2 => Gv9.Ins.run(own9, 1n+q, d, ls, s2, fs))), r, g1,
        Me0.byte.to(Gv9.State.exp(own9, s, e, ls), b, b => Nt.Res.state(Gv9.State.put(own9, s, p, b), s2 => Gv9.Ins.run(own9, 1n+q, d, ls, s2, fs)), r, g2,
          Me0.state.to(Gv9.State.put(own9, s, p, b), t, s2 => Gv9.Ins.run(own9, 1n+q, d, ls, s2, fs), r, g3, does.ok(own9, d, q, ls, t, fs, r, k))))
    case Nt.Ins.grow{+e, +d} Tuple{+n, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}}:
      Me0.num.to(Gv9.State.exp(own9, s, e, ls), n, n => Nt.Res.made(Nt.State.grow(s, n), w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)), r, g1,
        Me0.made.to(Nt.State.grow(s, n), w, t, w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g2, does.ok(own9, d, q, Nt.Wds.snoc(ls, w), t, fs, r, k)))
    case Nt.Ins.call{+u, +es, +d} Tuple{+ws, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}}:
      Me0.words.to(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), +b => Nt.Res.then(Gv9.Go(own9, q, Nt.Fn.rt{u}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), r, g1,
        Me0.code.then(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), +b => Gv9.Go(own9, q, Nt.Fn.rt{u}, b, ws, s, fs), w, t, w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g2, does.ok(own9, d, q, Nt.Wds.snoc(ls, w), t, fs, r, k)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} Inl{Tuple{+w, Tuple{g1, Tuple{g2, k}}}}:
      Me0.fix.to(Gv9.State.test(own9, s, o, x, y, ls), True{}, Gv9.State.exp(own9, s, a, ls), w => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs),
        v => Nt.Res.words(Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.need(Gv9.Ins.run(own9, q, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)))), r, g1,
        Me0.word.to(Gv9.State.exp(own9, s, a, ls), w, w => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), r, g2, does.ok(own9, d, q, Nt.Wds.snoc(ls, w), s, fs, r, k)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} Inr{Tuple{+ws, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, Inl{Tuple{g4, k}}}}}}}}}:
      Me0.fix.to(Gv9.State.test(own9, s, o, x, y, ls), False{}, Gv9.State.exp(own9, s, a, ls), w => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs),
        v => Nt.Res.words(Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.need(Gv9.Ins.run(own9, q, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)))), r, g1,
        Me0.words.to(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.need(Gv9.Ins.run(own9, q, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), r, g2,
          Me0.code.need(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Gv9.Ins.run(own9, q, b, ws, s, fs), w, t, True{}, w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, Sp0.at.to(own9, q, Nt.Fn.rt{u}, ws, s, fs, Nt.Res.ret{w, t}, g3), g4, k)))
    case Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} Inr{Tuple{+ws, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, Inr{Tuple{g4, k}}}}}}}}}:
      Me0.fix.to(Gv9.State.test(own9, s, o, x, y, ls), False{}, Gv9.State.exp(own9, s, a, ls), w => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs),
        v => Nt.Res.words(Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.need(Gv9.Ins.run(own9, q, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)))), r, g1,
        Me0.words.to(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.need(Gv9.Ins.run(own9, q, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), r, g2,
          Me0.code.need(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Gv9.Ins.run(own9, q, b, ws, s, fs), w, t, False{}, w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, Sp0.at.to(own9, q, Nt.Fn.rt{u}, ws, s, fs, Nt.Res.ret{w, t}, g3), g4, does.ok(own9, d, q, Nt.Wds.snoc(ls, w), t, fs, r, k))))
    case Nt.Ins.jump{+f, +es} Tuple{+ws, Tuple{g, k}}:
      Me0.words.to(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, f), Nv.Wds.length(ws)), b => Gv9.Ins.run(own9, q, b, ws, s, fs)), r, g, Sp0.at.to(own9, q, f, ws, s, fs, r, k))
    case Nt.Ins.goto{+i, +es} Tuple{+ws, Tuple{+x, Tuple{g1, Tuple{g2, k}}}}:
      Me0.words.to(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.word(Gv9.State.exp(own9, s, i, ls), x => Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, Nt.Wd.fn(x)), Nv.Wds.length(ws), b => Gv9.Ins.run(own9, q, b, ws, s, fs))), r, g1,
        Me0.word.to(Gv9.State.exp(own9, s, i, ls), x, x => Nt.Res.goto(Ck.Plain.named(Gv9.rule(own9), fs, Nt.Wd.fn(x)), Nv.Wds.length(ws), b => Gv9.Ins.run(own9, q, b, ws, s, fs)), r, g2, k))
    case Nt.Ins.ret{+e} Tuple{+w, Tuple{g, k}}:
      Me0.word.to(Gv9.State.exp(own9, s, e, ls), w, w => Nt.Res.ret{w, s}, r, g, k)
    case Nt.Ins.trap{} +h0:
      h0
    case Nt.Ins.flat_get{+e, +d} Tuple{+w, Tuple{g, k}}:
      Me0.word.to(Nt.Flat.get(Nt.State.flat(s), Gv9.State.exp(own9, s, e, ls)), w, w => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), r, g, does.ok(own9, d, q, Nt.Wds.snoc(ls, w), s, fs, r, k))
    case Nt.Ins.flat_set{+a, +e, +d} Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}:
      Me0.word.to(Gv9.State.exp(own9, s, e, ls), w, w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), s2 => Gv9.Ins.run(own9, 1n+q, d, ls, s2, fs)), r, g1,
        Me0.state.to(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Gv9.State.exp(own9, s, a, ls), w), s), t, s2 => Gv9.Ins.run(own9, 1n+q, d, ls, s2, fs), r, g2, does.ok(own9, d, q, ls, t, fs, r, k)))
    case Nt.Ins.flat_grow{+e, +d} Tuple{+n, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}}:
      Me0.num.to(Gv9.State.exp(own9, s, e, ls), n, n => Nt.Res.made(Nt.State.flat.grow(s, n), w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs)), r, g1,
        Me0.made.to(Nt.State.flat.grow(s, n), w, t, w => s2 => Gv9.Ins.run(own9, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g2, does.ok(own9, d, q, Nt.Wds.snoc(ls, w), t, fs, r, k)))

def fun.run(+own9: Ow.Own, d: Nt.Fun, +q: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, find: {Nt.Fun.find(fs, Me0.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>},
  len: {Nat.is_eq(Me0.Fun.takes(d), Nv.Wds.length(ws)) == True{} : Bool}, h: Does(own9, Me0.Fun.body(d), q, ws, s, fs, r), no: {Ck.Is.bulk(Me0.Fun.name(d)) == False{} : Bool}) -> {Sp0.Fn.run(own9, 1n+q, Me0.Fun.name(d), ws, s, fs) == r : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Bool, Ck.Marked(Gv9.rule(own9), f), False{}, At.unmarked(Gv9.rule(own9), f, no)) : {Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), Nv.Wds.length(ws)), +c => Ck.Call.if(_, Gv9.rule(own9), f, ws, s, Nt.Ins.run(1n+q, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Gv9.rule(own9), 1n+q, c, ws2, s0, fs))) == r : Nt.Res}
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, Nv.Wds.length(ws)), c => Gv9.Ins.run(own9, 1n+q, c, ws, s, fs)) == r : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, Nv.Wds.length(ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Gv9.Ins.run(own9, 1n+q, c, ws, s, fs)) == r : Nt.Res}
      does.ok(own9, c, q, ws, s, fs, r, h)
