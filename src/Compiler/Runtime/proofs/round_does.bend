# collector: what a round does, step by step
# ==========================================
#
# ./gc_does.bend for the code of a round under a rule (./round_kit.bend). hop: the run stops at the first jump and says where it goes, as the runs of ../../Native/proofs/checked_hop.bend do; else it is a call, from start to end

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ../../Native/proofs/checked_at.bend as At
import ../../Native/proofs/checked_hop.bend as Hoc
import ../../Native/proofs/hop.bend as Ho
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_does.bend as D

def Words() -> Data:
  List<&2, Nt.Wd>

def Len(+ws: Words()) -> Nat:
  List.length(&2, Nt.Wd, ws)

def No() -> Data:
  {False{} == True{} : Bool}

# a call of f
def Fn.run(+o: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), Len(ws)), +c => Ck.Call.run(o, f, ws, s, Nt.Ins.run(p, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, c, ws2, s0, fs)))

# a jump to f
def Jump(hop: Bool, +o: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match hop:
    case True{}:
      Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), Len(ws)), _ => Ho.tail(p, f, ws, s))
    case False{}:
      Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, f), Len(ws)), c => Ck.Ins.run(o, p, c, ws, s, fs))

def Done(hop: Bool, w: Nt.Wd, s: Nt.State) -> Nt.Res:
  match hop:
    case True{}:
      Ho.done(w, s)
    case False{}:
      Nt.Res.ret{w, s}

def Does(+hop: Bool, +o: Ck.Rule, c: Nt.Ins, +q: Nat, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res) -> Data:
  match c:
    case Nt.Ins.let{+e, +d}:
      Hp.Ex(Nt.Wd, w => Sp.And({Ck.State.exp(o, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Does(hop, o, d, q, Nt.Wds.snoc(ls, w), s, fs, r)))
    case Nt.Ins.if{+t, +x, +y, +h, +m}:
      Sp.Alt(Sp.And({Ck.State.test(o, s, t, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, Does(hop, o, h, q, ls, s, fs, r)),
        Sp.And({Ck.State.test(o, s, t, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}, Does(hop, o, m, q, ls, s, fs, r)))
    case Nt.Ins.call{+u, +es, +d}:
      Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Ck.State.exps(o, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
        Sp.And({Fn.run(o, q, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, Does(hop, o, d, q, Nt.Wds.snoc(ls, w), t, fs, r))))))
    case Nt.Ins.store{+a, +i, +e, +d}:
      Hp.Ex(Nat, b => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Sp.And({Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i) == Some{b} : Maybe<&2, Nat>},
        Sp.And({Ck.State.exp(o, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Sp.And({Ck.State.store(o, s, b, w) == Some{t} : Maybe<&2, Nt.State>}, Does(hop, o, d, q, ls, t, fs, r)))))))
    case Nt.Ins.set{+i, +e, +d}:
      Hp.Ex(Nt.Wd, w => Sp.And({Ck.State.exp(o, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, Does(hop, o, d, q, ls, Nt.State.set(s, i, w), fs, r)))
    case Nt.Ins.jump{+f, +es}:
      Hp.Ex(List<&2, Nt.Wd>, ws => Sp.And({Ck.State.exps(o, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, {Jump(hop, o, q, f, ws, s, fs) == r : Nt.Res}))
    case Nt.Ins.ret{+e}:
      Hp.Ex(Nt.Wd, w => Sp.And({Ck.State.exp(o, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, {Done(hop, w, s) == r : Nt.Res}))
    case _:
      No()

def does.hop(+o: Ck.Rule, c: Nt.Ins, +q: Nat, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, h: Does(True{}, o, c, q, ls, s, fs, r)) -> {Hoc.run(o, 1n+q, c, ls, s, fs) == r : Nt.Res}:
  match c h:
    case Nt.Ins.let{+e, +d} Tuple{+w, Tuple{g, k}}:
      D.word.to(Ck.State.exp(o, s, e, ls), w, w => Hoc.run(o, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), r, g, does.hop(o, d, q, Nt.Wds.snoc(ls, w), s, fs, r, k))
    case Nt.Ins.if{+t, +x, +y, +a, +b} Inl{Tuple{g, k}}:
      D.if.to(Ck.State.test(o, s, t, x, y, ls), True{}, u => Hoc.run(o, 1n+q, a, ls, s, fs), u => Hoc.run(o, 1n+q, b, ls, s, fs), r, g, does.hop(o, a, q, ls, s, fs, r, k))
    case Nt.Ins.if{+t, +x, +y, +a, +b} Inr{Tuple{g, k}}:
      D.if.to(Ck.State.test(o, s, t, x, y, ls), False{}, u => Hoc.run(o, 1n+q, a, ls, s, fs), u => Hoc.run(o, 1n+q, b, ls, s, fs), r, g, does.hop(o, b, q, ls, s, fs, r, k))
    case Nt.Ins.store{+a, +i, +e, +d} Tuple{+b, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, k}}}}}}:
      D.adr.to(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), b, b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), s2 => Hoc.run(o, 1n+q, d, ls, s2, fs))), r, g1,
        D.word.to(Ck.State.exp(o, s, e, ls), w, w => Nt.Res.state(Ck.State.store(o, s, b, w), s2 => Hoc.run(o, 1n+q, d, ls, s2, fs)), r, g2,
          D.state.to(Ck.State.store(o, s, b, w), t, s2 => Hoc.run(o, 1n+q, d, ls, s2, fs), r, g3, does.hop(o, d, q, ls, t, fs, r, k))))
    case Nt.Ins.set{+i, +e, +d} Tuple{+w, Tuple{g, k}}:
      D.word.to(Ck.State.exp(o, s, e, ls), w, w => Hoc.run(o, 1n+q, d, ls, Nt.State.set(s, i, w), fs), r, g, does.hop(o, d, q, ls, Nt.State.set(s, i, w), fs, r, k))
    case Nt.Ins.call{+u, +es, +d} Tuple{+ws, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}}:
      D.words.to(Ck.State.exps(o, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Len(ws)), +b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{u}, ws, s, Nt.Ins.run(q, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, q, b, ws2, s0, fs)), w => s2 => Hoc.run(o, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), r, g1,
        D.code.then(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Len(ws)), +b => Ck.Call.run(o, Nt.Fn.rt{u}, ws, s, Nt.Ins.run(q, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, q, b, ws2, s0, fs)), w, t, w => s2 => Hoc.run(o, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g2, does.hop(o, d, q, Nt.Wds.snoc(ls, w), t, fs, r, k)))
    case Nt.Ins.jump{+f, +es} Tuple{+ws, Tuple{g, k}}:
      D.words.to(Ck.State.exps(o, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), Len(ws)), _ => Ho.tail(q, f, ws, s)), r, g, k)
    case Nt.Ins.ret{+e} Tuple{+w, Tuple{g, k}}:
      D.word.to(Ck.State.exp(o, s, e, ls), w, w => Ho.done(w, s), r, g, k)
    case Nt.Ins.cell{+t, +es, +d} +z:
      K.ff({Hoc.run(o, 1n+q, Nt.Ins.cell{t, es, d}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.put{+a, +x, +e, +d} +z:
      K.ff({Hoc.run(o, 1n+q, Nt.Ins.put{a, x, e, d}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.grow{+e, +d} +z:
      K.ff({Hoc.run(o, 1n+q, Nt.Ins.grow{e, d}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.fix{+t, +x, +y, +a, +u, +es, +d} +z:
      K.ff({Hoc.run(o, 1n+q, Nt.Ins.fix{t, x, y, a, u, es, d}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.goto{+i, +es} +z:
      K.ff({Hoc.run(o, 1n+q, Nt.Ins.goto{i, es}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.trap{} +z:
      K.ff({Hoc.run(o, 1n+q, Nt.Ins.trap{}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.flat_get{+e, +d} +z:
      K.ff({Hoc.run(o, 1n+q, Nt.Ins.flat_get{e, d}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.flat_set{+a, +e, +d} +z:
      K.ff({Hoc.run(o, 1n+q, Nt.Ins.flat_set{a, e, d}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.flat_grow{+e, +d} +z:
      K.ff({Hoc.run(o, 1n+q, Nt.Ins.flat_grow{e, d}, ls, s, fs) == r : Nt.Res}, z)

def does.ok(+o: Ck.Rule, c: Nt.Ins, +q: Nat, +ls: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, h: Does(False{}, o, c, q, ls, s, fs, r)) -> {Ck.Ins.run(o, 1n+q, c, ls, s, fs) == r : Nt.Res}:
  match c h:
    case Nt.Ins.let{+e, +d} Tuple{+w, Tuple{g, k}}:
      D.word.to(Ck.State.exp(o, s, e, ls), w, w => Ck.Ins.run(o, 1n+q, d, Nt.Wds.snoc(ls, w), s, fs), r, g, does.ok(o, d, q, Nt.Wds.snoc(ls, w), s, fs, r, k))
    case Nt.Ins.if{+t, +x, +y, +a, +b} Inl{Tuple{g, k}}:
      D.if.to(Ck.State.test(o, s, t, x, y, ls), True{}, u => Ck.Ins.run(o, 1n+q, a, ls, s, fs), u => Ck.Ins.run(o, 1n+q, b, ls, s, fs), r, g, does.ok(o, a, q, ls, s, fs, r, k))
    case Nt.Ins.if{+t, +x, +y, +a, +b} Inr{Tuple{g, k}}:
      D.if.to(Ck.State.test(o, s, t, x, y, ls), False{}, u => Ck.Ins.run(o, 1n+q, a, ls, s, fs), u => Ck.Ins.run(o, 1n+q, b, ls, s, fs), r, g, does.ok(o, b, q, ls, s, fs, r, k))
    case Nt.Ins.store{+a, +i, +e, +d} Tuple{+b, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, Tuple{g3, k}}}}}}:
      D.adr.to(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), i), b, b => Nt.Res.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.state(Ck.State.store(o, s, b, w), s2 => Ck.Ins.run(o, 1n+q, d, ls, s2, fs))), r, g1,
        D.word.to(Ck.State.exp(o, s, e, ls), w, w => Nt.Res.state(Ck.State.store(o, s, b, w), s2 => Ck.Ins.run(o, 1n+q, d, ls, s2, fs)), r, g2,
          D.state.to(Ck.State.store(o, s, b, w), t, s2 => Ck.Ins.run(o, 1n+q, d, ls, s2, fs), r, g3, does.ok(o, d, q, ls, t, fs, r, k))))
    case Nt.Ins.set{+i, +e, +d} Tuple{+w, Tuple{g, k}}:
      D.word.to(Ck.State.exp(o, s, e, ls), w, w => Ck.Ins.run(o, 1n+q, d, ls, Nt.State.set(s, i, w), fs), r, g, does.ok(o, d, q, ls, Nt.State.set(s, i, w), fs, r, k))
    case Nt.Ins.call{+u, +es, +d} Tuple{+ws, Tuple{+w, Tuple{+t, Tuple{g1, Tuple{g2, k}}}}}:
      D.words.to(Ck.State.exps(o, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Len(ws)), +b => Nt.Res.then(Ck.Call.run(o, Nt.Fn.rt{u}, ws, s, Nt.Ins.run(q, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, q, b, ws2, s0, fs)), w => s2 => Ck.Ins.run(o, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs))), r, g1,
        D.code.then(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Len(ws)), +b => Ck.Call.run(o, Nt.Fn.rt{u}, ws, s, Nt.Ins.run(q, b, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, q, b, ws2, s0, fs)), w, t, w => s2 => Ck.Ins.run(o, 1n+q, d, Nt.Wds.snoc(ls, w), s2, fs), r, g2, does.ok(o, d, q, Nt.Wds.snoc(ls, w), t, fs, r, k)))
    case Nt.Ins.jump{+f, +es} Tuple{+ws, Tuple{g, k}}:
      D.words.to(Ck.State.exps(o, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(o, fs, f), Len(ws)), b => Ck.Ins.run(o, q, b, ws, s, fs)), r, g, k)
    case Nt.Ins.ret{+e} Tuple{+w, Tuple{g, k}}:
      D.word.to(Ck.State.exp(o, s, e, ls), w, w => Nt.Res.ret{w, s}, r, g, k)
    case Nt.Ins.cell{+t, +es, +d} +z:
      K.ff({Ck.Ins.run(o, 1n+q, Nt.Ins.cell{t, es, d}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.put{+a, +x, +e, +d} +z:
      K.ff({Ck.Ins.run(o, 1n+q, Nt.Ins.put{a, x, e, d}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.grow{+e, +d} +z:
      K.ff({Ck.Ins.run(o, 1n+q, Nt.Ins.grow{e, d}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.fix{+t, +x, +y, +a, +u, +es, +d} +z:
      K.ff({Ck.Ins.run(o, 1n+q, Nt.Ins.fix{t, x, y, a, u, es, d}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.goto{+i, +es} +z:
      K.ff({Ck.Ins.run(o, 1n+q, Nt.Ins.goto{i, es}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.trap{} +z:
      K.ff({Ck.Ins.run(o, 1n+q, Nt.Ins.trap{}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.flat_get{+e, +d} +z:
      K.ff({Ck.Ins.run(o, 1n+q, Nt.Ins.flat_get{e, d}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.flat_set{+a, +e, +d} +z:
      K.ff({Ck.Ins.run(o, 1n+q, Nt.Ins.flat_set{a, e, d}, ls, s, fs) == r : Nt.Res}, z)
    case Nt.Ins.flat_grow{+e, +d} +z:
      K.ff({Ck.Ins.run(o, 1n+q, Nt.Ins.flat_grow{e, d}, ls, s, fs) == r : Nt.Res}, z)

def fun.run(+o: Ck.Rule, d: Nt.Fun, +q: Nat, +ws: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res, find: {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>},
  len: {Nat.is_eq(D.Fun.takes(d), Len(ws)) == True{} : Bool}, h: Does(False{}, o, D.Fun.body(d), q, ws, s, fs, r), no: {Ck.Is.bulk(D.Fun.name(d)) == False{} : Bool}) -> {Fn.run(o, 1n+q, D.Fun.name(d), ws, s, fs) == r : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Bool, Ck.Marked(o, f), False{}, At.unmarked(o, f, no)) : {Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), Len(ws)), +c => Ck.Call.if(_, o, f, ws, s, Nt.Ins.run(1n+q, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, 1n+q, c, ws2, s0, fs))) == r : Nt.Res}
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, Len(ws)), c => Ck.Ins.run(o, 1n+q, c, ws, s, fs)) == r : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, Len(ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Ck.Ins.run(o, 1n+q, c, ws, s, fs)) == r : Nt.Res}
      does.ok(o, c, q, ws, s, fs, r, h)

# a jump to a function that the program has, with so many words
def jump.to(+p: Nat, d: Nt.Fun, +ws: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, find: {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, len: {Nat.is_eq(D.Fun.takes(d), Len(ws)) == True{} : Bool}) ->
  {Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, D.Fun.name(d)), Len(ws)), _ => Ho.tail(p, D.Fun.name(d), ws, s)) == Ho.tail(p, D.Fun.name(d), ws, s) : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, Len(ws)), _ => Ho.tail(p, f, ws, s)) == Ho.tail(p, f, ws, s) : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, Len(ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), _ => Ho.tail(p, f, ws, s)) == Ho.tail(p, f, ws, s) : Nt.Res}
      {==}

# a jump in a call, to a function that no mark stands for, is a call of it
def jump.call(+o: Ck.Rule, +p: Nat, +f: Nt.Fn, +ws: Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +no: {Ck.Is.bulk(f) == False{} : Bool}) -> {Jump(False{}, o, p, f, ws, s, fs) == Fn.run(o, p, f, ws, s, fs) : Nt.Res}:
  %Equal.sym(Bool, Ck.Marked(o, f), False{}, At.unmarked(o, f, no)) : {Nt.Res.code(Nt.Fun.code(Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)), Len(ws)), c => Ck.Ins.run(o, p, c, ws, s, fs)) == Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), Len(ws)), +c => Ck.Call.if(_, o, f, ws, s, Nt.Ins.run(p, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(o, p, c, ws2, s0, fs))) : Nt.Res}
  {==}
