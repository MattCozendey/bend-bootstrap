# One leg of a run, for the run that keeps a rule
# ===============================================
#
# For Run.run.law of ./lanes_x2_runs.bend. On: where the plain run (the rule All) comes to the aim a, there the run that keeps the rule q comes to it too. LEMMA jump: one leg that ends with a jump, and On from the code of this function.
# LEMMA none: with no fuel a run passes no stop, so a function that comes with no fuel left is never looked at.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_hits.bend as Ch
import ../../../../Compiler/Native/proofs/checked_leg.bend as Cl
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_same.bend as Cs
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../Link/proofs/ins_walk.bend as Wk

def All() -> Ck.Rule:
  Ck.Rule.all()

def From(a: Wk.Aim, +o: Ck.Rule, +n: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Data:
  match a:
    case Wk.Aim.stop{+g}:
      Pc.Passes(o, n, c, ls, s, fs, g)
    case Wk.Aim.last{+w, +t}:
      {Ck.Ins.run(o, n, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}
    case Wk.Aim.trap{}:
      {Ck.Ins.run(o, n, c, ls, s, fs) == Nt.Res.trap{} : Nt.Res}

def On(+a: Wk.Aim, +q: Ck.Rule, +fs: P.Fs(), +n: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State) -> Type:
  From(a, All(), n, c, ls, s, fs) -> From(a, q, n, c, ls, s, fs)

def Code(+fs: P.Fs(), +f: Nt.Fn, +ws: P.Wds()) -> Maybe<&2, Nt.Ins>:
  Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws))

# a function without a mark is found under each rule
def plain(+o: Ck.Rule, +fs: P.Fs(), +f: Nt.Fn, +no: {Ck.Marked(o, f) == False{} : Bool}) -> {Ck.Plain.find(o, fs, f) == Nt.Fun.find(fs, f) : Maybe<&2, Nt.Fun>}:
  %Equal.sym(Bool, Ck.Marked(o, f), False{}, no) : {Bool.pick(Maybe<&2, Nt.Fun>, _, None{}, Nt.Fun.find(fs, f)) == Nt.Fun.find(fs, f) : Maybe<&2, Nt.Fun>}
  {==}

# the run of a leg that ends with a jump
def ran(+o: Ck.Rule, +fs: P.Fs(), +p: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +f: Nt.Fn, +ws: P.Wds(), +s2: Nt.State, +b: Nt.Ins, +no: {Ck.Marked(o, f) == False{} : Bool}, +found: {Code(fs, f, ws) == Some{b} : Maybe<&2, Nt.Ins>}, +e: {Cs.Run(o, 1n+p, c, ls, s, fs) == Leg.jump(p, f, ws, s2) : Nt.Res}) ->
  {Ck.Ins.run(o, 1n+p, c, ls, s, fs) == Ck.Ins.run(o, p, b, ws, s2, fs) : Nt.Res}:
  Equal.trans(Nt.Res, Ck.Ins.run(o, 1n+p, c, ls, s, fs), Cl.Last(o, Cs.Run(o, 1n+p, c, ls, s, fs), fs), Ck.Ins.run(o, p, b, ws, s2, fs), Cl.last(o, 1n+p, c, ls, s, fs),
    (%Equal.sym(Nt.Res, Cs.Run(o, 1n+p, c, ls, s, fs), Leg.jump(p, f, ws, s2), e) : {Cl.Last(o, _, fs) == Ck.Ins.run(o, p, b, ws, s2, fs) : Nt.Res};
      (%Equal.sym(Maybe<&2, Nt.Fun>, Ck.Plain.find(o, fs, f), Nt.Fun.find(fs, f), plain(o, fs, f, no)) : {Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), d => Ck.Ins.run(o, p, d, ws, s2, fs)) == Ck.Ins.run(o, p, b, ws, s2, fs) : Nt.Res};
        (%Equal.sym(Maybe<&2, Nt.Ins>, Code(fs, f, ws), Some{b}, found) : {Nt.Res.code(_, d => Ck.Ins.run(o, p, d, ws, s2, fs)) == Ck.Ins.run(o, p, b, ws, s2, fs) : Nt.Res}; {==}))))

# where the run stops behind a jump: at the function, or later
def Later(+o: Ck.Rule, +fs: P.Fs(), +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s2: Nt.State, +b: Nt.Ins, +g: P.Stop) -> Data:
  P.Alt({P.Stop{p, f, ws, s2} == g : P.Stop}, Pc.Passes(o, p, b, ws, s2, fs, g))

def enters(+o: Ck.Rule, +fs: P.Fs(), +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s2: Nt.State, +b: Nt.Ins, +g: P.Stop, +no: {Ck.Marked(o, f) == False{} : Bool}, +found: {Code(fs, f, ws) == Some{b} : Maybe<&2, Nt.Ins>}, h: Cl.Found(o, p, f, ws, s2, fs, g)) -> Later(o, fs, p, f, ws, s2, b, g):
  (+d, (+e, t)) = h
  +e2 = {(%plain(o, fs, f, no) : {Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)) == Some{d} : Maybe<&2, Nt.Ins>}; e) : {Code(fs, f, ws) == Some{d} : Maybe<&2, Nt.Ins>}}
  %K.some.inj(Nt.Ins, d, b, Equal.trans(Maybe<&2, Nt.Ins>, Some{d}, Code(fs, f, ws), Some{b}, Equal.sym(Maybe<&2, Nt.Ins>, Code(fs, f, ws), Some{d}, e2), found)) : Later(o, fs, p, f, ws, s2, _, g)
  t

def found.of(+o: Ck.Rule, +fs: P.Fs(), +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s2: Nt.State, +b: Nt.Ins, +g: P.Stop, +no: {Ck.Marked(o, f) == False{} : Bool}, +found: {Code(fs, f, ws) == Some{b} : Maybe<&2, Nt.Ins>}, h: Later(o, fs, p, f, ws, s2, b, g)) -> Cl.Found(o, p, f, ws, s2, fs, g):
  (b, ((%Equal.sym(Maybe<&2, Nt.Fun>, Ck.Plain.find(o, fs, f), Nt.Fun.find(fs, f), plain(o, fs, f, no)) : {Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}; found), h))

def hits(+o: Ck.Rule, +fs: P.Fs(), +p: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +f: Nt.Fn, +ws: P.Wds(), +s2: Nt.State, +g: P.Stop, +e: {Cs.Run(o, 1n+p, c, ls, s, fs) == Leg.jump(p, f, ws, s2) : Nt.Res}, h: Pc.Passes(o, 1n+p, c, ls, s, fs, g)) -> Cl.Found(o, p, f, ws, s2, fs, g):
  (%e : Cl.Hits(o, _, fs, g); Ch.hits(o, 1n+p, c, ls, s, fs, g, h) : Cl.Hits(o, Leg.jump(p, f, ws, s2), fs, g))

def passes(+o: Ck.Rule, +fs: P.Fs(), +p: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +f: Nt.Fn, +ws: P.Wds(), +s2: Nt.State, +g: P.Stop, +e: {Cs.Run(o, 1n+p, c, ls, s, fs) == Leg.jump(p, f, ws, s2) : Nt.Res}, h: Cl.Found(o, p, f, ws, s2, fs, g)) -> Pc.Passes(o, 1n+p, c, ls, s, fs, g):
  Cl.passes(o, 1n+p, c, ls, s, fs, g, (%Equal.sym(Nt.Res, Cs.Run(o, 1n+p, c, ls, s, fs), Leg.jump(p, f, ws, s2), e) : Cl.Hits(o, _, fs, g); h))

def later(+q: Ck.Rule, +fs: P.Fs(), +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s2: Nt.State, +b: Nt.Ins, +g: P.Stop, rec: Pc.Passes(All(), p, b, ws, s2, fs, g) -> Pc.Passes(q, p, b, ws, s2, fs, g), h: Later(All(), fs, p, f, ws, s2, b, g)) -> Later(q, fs, p, f, ws, s2, b, g):
  match h:
    case Tuple{True{}, e}:
      (True{}, e)
    case Tuple{False{}, t}:
      (False{}, rec(t))

def jump.at(a: Wk.Aim, +q: Ck.Rule, +fs: P.Fs(), +p: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +f: Nt.Fn, +ws: P.Wds(), +s2: Nt.State, +b: Nt.Ins, +no: {Ck.Marked(q, f) == False{} : Bool}, +found: {Code(fs, f, ws) == Some{b} : Maybe<&2, Nt.Ins>},
  +ae: {Cs.Run(All(), 1n+p, c, ls, s, fs) == Leg.jump(p, f, ws, s2) : Nt.Res}, +qe: {Cs.Run(q, 1n+p, c, ls, s, fs) == Leg.jump(p, f, ws, s2) : Nt.Res}, rec: On(a, q, fs, p, b, ws, s2), h: From(a, All(), 1n+p, c, ls, s, fs)) -> From(a, q, 1n+p, c, ls, s, fs):
  match a rec h:
    case Wk.Aim.stop{+g} rec h:
      passes(q, fs, p, c, ls, s, f, ws, s2, g, qe, found.of(q, fs, p, f, ws, s2, b, g, no, found, later(q, fs, p, f, ws, s2, b, g, rec, enters(All(), fs, p, f, ws, s2, b, g, {==}, found, hits(All(), fs, p, c, ls, s, f, ws, s2, g, ae, h)))))
    case Wk.Aim.last{+w, +t} rec h:
      Equal.trans(Nt.Res, Ck.Ins.run(q, 1n+p, c, ls, s, fs), Ck.Ins.run(q, p, b, ws, s2, fs), Nt.Res.ret{w, t}, ran(q, fs, p, c, ls, s, f, ws, s2, b, no, found, qe),
        rec((%ran(All(), fs, p, c, ls, s, f, ws, s2, b, {==}, found, ae) : {_ == Nt.Res.ret{w, t} : Nt.Res}; h)))
    case Wk.Aim.trap{} rec h:
      Equal.trans(Nt.Res, Ck.Ins.run(q, 1n+p, c, ls, s, fs), Ck.Ins.run(q, p, b, ws, s2, fs), Nt.Res.trap{}, ran(q, fs, p, c, ls, s, f, ws, s2, b, no, found, qe),
        rec((%ran(All(), fs, p, c, ls, s, f, ws, s2, b, {==}, found, ae) : {_ == Nt.Res.trap{} : Nt.Res}; h)))

# LEMMA
def jump(+a: Wk.Aim, +q: Ck.Rule, +fs: P.Fs(), +p: Nat, +c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +f: Nt.Fn, +ws: P.Wds(), +s2: Nt.State, +b: Nt.Ins, +no: {Ck.Marked(q, f) == False{} : Bool}, +found: {Code(fs, f, ws) == Some{b} : Maybe<&2, Nt.Ins>},
  +ae: {Cs.Run(All(), 1n+p, c, ls, s, fs) == Leg.jump(p, f, ws, s2) : Nt.Res}, +qe: {Cs.Run(q, 1n+p, c, ls, s, fs) == Leg.jump(p, f, ws, s2) : Nt.Res}, rec: On(a, q, fs, p, b, ws, s2)) -> On(a, q, fs, 1n+p, c, ls, s):
  h => jump.at(a, q, fs, p, c, ls, s, f, ws, s2, b, no, found, ae, qe, rec, h)

# no run that has no fuel passes a stop
def none(+o: Ck.Rule, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Pc.Passes(o, 0n, c, ls, s, fs, g)) -> Empty:
  match c h:
    case Nt.Ins.let{+e, +d} h:
      P.in.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.more{}, w => Pc.Passes(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), r => Empty, h, +w => i => none(o, d, Nt.Wds.snoc(ls, w), s, fs, g, i))
    case Nt.Ins.if{+c0, +x, +y, +a, +d} h:
      P.in.if(Ck.State.test(o, s, c0, x, y, ls), u => Nt.Res.more{}, u => Nt.Res.more{}, u => Pc.Passes(o, 0n, a, ls, s, fs, g), u => Pc.Passes(o, 0n, d, ls, s, fs, g), r => Empty, h, i => none(o, a, ls, s, fs, g, i), i => none(o, d, ls, s, fs, g, i))
    case Nt.Ins.cell{+t, +es, +d} h:
      P.in.words(Ck.State.exps(o, s, es, ls), ws => Nt.Res.more{}, ws => P.In.made(Ck.State.cell(o, s, t, ws), w => s2 => Pc.Passes(o, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Empty, h, +ws => i =>
        P.in.made(Ck.State.cell(o, s, t, ws), w => s2 => Nt.Res.more{}, w => s2 => Pc.Passes(o, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Empty, i, +w => +s2 => i => none(o, d, Nt.Wds.snoc(ls, w), s2, fs, g, i)))
    case Nt.Ins.store{+a, +k, +e, +d} h:
      P.in.adr(Nt.Wd.plus(Ck.State.exp(o, s, a, ls), k), b => Nt.Res.more{}, b => P.In.word(Ck.State.exp(o, s, e, ls), w => P.In.state(Ck.State.store(o, s, b, w), s2 => Pc.Passes(o, 0n, d, ls, s2, fs, g))), r => Empty, h, +b => i =>
        P.in.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.more{}, w => P.In.state(Ck.State.store(o, s, b, w), s2 => Pc.Passes(o, 0n, d, ls, s2, fs, g)), r => Empty, i, +w => i =>
          P.in.state(Ck.State.store(o, s, b, w), s2 => Nt.Res.more{}, s2 => Pc.Passes(o, 0n, d, ls, s2, fs, g), r => Empty, i, +s2 => i => none(o, d, ls, s2, fs, g, i))))
    case Nt.Ins.set{+k, +e, +d} h:
      P.in.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.more{}, w => Pc.Passes(o, 0n, d, ls, Nt.State.set(s, k, w), fs, g), r => Empty, h, +w => i => none(o, d, ls, Nt.State.set(s, k, w), fs, g, i))
    case Nt.Ins.put{+a, +x, +e, +d} h:
      P.in.place(Nt.Wd.place(Ck.State.exp(o, s, a, ls), Ck.State.exp(o, s, x, ls)), q => Nt.Res.more{}, q => P.In.byte(Ck.State.exp(o, s, e, ls), b => P.In.state(Ck.State.put(o, s, q, b), s2 => Pc.Passes(o, 0n, d, ls, s2, fs, g))), r => Empty, h, +q => i =>
        P.in.byte(Ck.State.exp(o, s, e, ls), b => Nt.Res.more{}, b => P.In.state(Ck.State.put(o, s, q, b), s2 => Pc.Passes(o, 0n, d, ls, s2, fs, g)), r => Empty, i, +b => i =>
          P.in.state(Ck.State.put(o, s, q, b), s2 => Nt.Res.more{}, s2 => Pc.Passes(o, 0n, d, ls, s2, fs, g), r => Empty, i, +s2 => i => none(o, d, ls, s2, fs, g, i))))
    case Nt.Ins.grow{+e, +d} h:
      P.in.num(Ck.State.exp(o, s, e, ls), k => Nt.Res.more{}, k => P.In.made(Nt.State.grow(s, k), w => s2 => Pc.Passes(o, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Empty, h, +k => i =>
        P.in.made(Nt.State.grow(s, k), w => s2 => Nt.Res.more{}, w => s2 => Pc.Passes(o, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Empty, i, +w => +s2 => i => none(o, d, Nt.Wds.snoc(ls, w), s2, fs, g, i)))
    case Nt.Ins.flat_get{+e, +d} h:
      P.in.word(Nt.Flat.get(Nt.State.flat(s), Ck.State.exp(o, s, e, ls)), w => Nt.Res.more{}, w => Pc.Passes(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), r => Empty, h, +w => i => none(o, d, Nt.Wds.snoc(ls, w), s, fs, g, i))
    case Nt.Ins.flat_set{+a, +e, +d} h:
      P.in.word(Ck.State.exp(o, s, e, ls), w => Nt.Res.more{}, w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), s2 => Pc.Passes(o, 0n, d, ls, s2, fs, g)), r => Empty, h, +w => i =>
        P.in.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Ck.State.exp(o, s, a, ls), w), s), s2 => Nt.Res.more{}, s2 => Pc.Passes(o, 0n, d, ls, s2, fs, g), r => Empty, i, +s2 => i => none(o, d, ls, s2, fs, g, i)))
    case Nt.Ins.flat_grow{+e, +d} h:
      P.in.num(Ck.State.exp(o, s, e, ls), k => Nt.Res.more{}, k => P.In.made(Nt.State.flat.grow(s, k), w => s2 => Pc.Passes(o, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Empty, h, +k => i =>
        P.in.made(Nt.State.flat.grow(s, k), w => s2 => Nt.Res.more{}, w => s2 => Pc.Passes(o, 0n, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Empty, i, +w => +s2 => i => none(o, d, Nt.Wds.snoc(ls, w), s2, fs, g, i)))
    case Nt.Ins.call{_, _, _} h:
      h
    case Nt.Ins.fix{+c0, +x, +y, +a, _, _, +d} h:
      P.in.fix(Ck.State.test(o, s, c0, x, y, ls), Ck.State.exp(o, s, a, ls), w => Nt.Res.more{}, u => Nt.Res.more{}, w => Pc.Passes(o, 0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, r => Empty, h, +w => i => none(o, d, Nt.Wds.snoc(ls, w), s, fs, g, i), i => i)
    case Nt.Ins.jump{_, _} h:
      h
    case Nt.Ins.goto{_, _} h:
      h
    case Nt.Ins.ret{_} h:
      h
    case Nt.Ins.trap{} h:
      h
