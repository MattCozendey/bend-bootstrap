# The run from a call to the next one keeps one rule of the memory
# ================================================================
#
# Block.law of lanes_block.bend, and with it what Turns.law of lanes_turns.bend asks of the run of Native: Goes.kept to the same next call d, with the same steps left, and Ends.kept for an end. The rule is the one of kept_here.bend for
# the lane p: what a load may see is the lane's own words, the bottom frame and the shown cells, never the word 0; what a store may write is the lane's own words that are no shown cell, and the word 0, the result of a turn with no memory left.
# n9 is free: how many words behind the piece the rule forbids is 1 + n9. FACT kept.

import Base
import ./wrong_near.bend as Wn
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_same.bend as Cs
import ../../../../Compiler/Native/proofs/checked_pass.bend as Cp
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/passes.bend as Ps
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_below.bend as Be
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ./lane_named.bend as Nm
import ./lanes_block.bend as Bl
import ./kept_ends.bend as Ke
import ./seen_law/sim_spec.bend as Ws
import ./seen_law/lanes_block.bend as Wb
import ./seen_law/lane_law.bend as Wl

# THE RULE of the lane p in the program x
def Rule(+n9: Nat, +x: Ss.Fix, +p: Bl.Where) -> Ck.Rule:
  Gv9.rule(Wl.Of(n9, x, p))

# The law
# -------

# Goes.kept and Ends.kept of lanes_turns.bend, with the same text: as Bl.Goes.on, and each word that the run loads or stores on the way is one that q allows
def Goes.kept(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +j: Nat, +o2: Ss.Go, +us: Bl.Words(), +k: Ss.Here) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nt.Ins, c => Hp.Ex(Nt.Fn, f2 => Gc.And(Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, {Ss.Go.fn(o2) == Some{f2} : Maybe<&2, Nt.Fn>}), Gc.And({Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>},
    Pc.Passes(q, n, c, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x), Ps.Stop{j, f2, us, Bl.Lane.state(p, k)}))))))

def Ends.kept(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Fn, f => Hp.Ex(Nt.Ins, c => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, Gc.And({Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}, {Ck.Ins.run(q, n, c, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)) == r : Nt.Res}))))

# as Bl.Is.next, and the run to d keeps the rule
def Is.next(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +d: Ss.Call, +j: Nat, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Data:
  Hp.Ex(Ss.Go, o2 => Hp.Ex(Bl.Words(), us => Hp.Ex(Ss.Here, k => Hp.Ex(Nat, i => Gc.And(Gc.And(Bl.Kept(p, c, zs, i), Bl.Cells.same(p, h, i, c, ws, d, us, k)), Gc.And(Bl.Calls.at(x, p, h, zs, d, j, o2, us, k, i, n, o, ws), Goes.kept(q, x, p, h, n, o, ws, j, o2, us, k)))))))

# the run ends with r and keeps the rule; or its function takes another number of words
def Ends.last(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res) -> Data:
  Gc.Alt(Ends.kept(q, x, p, h, n, o, ws, r), Hp.Ex(Nt.Fn, f => Gc.And({Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == None{} : Maybe<&2, Nt.Ins>})))

def Ends.call(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And(Ss.Path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step},
    Gc.And(Gc.And(Th.Ends.in(s, d), Be.Keeps(Ss.Fix.bs(x), c)), Gc.And(Gc.And(Rd.Fuel(n, 3n, j), Wb.Far(n, j)), Is.next(q, x, p, h, zs, c, d, j, n, o, ws)))))))))

def Ends.pass(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, j => Gc.And({Ss.Call.step(Ss.Fix.bs(x), c) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Goes.over(c, d), Gc.And(Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)),
    Gc.And(Gc.And(Rd.Fuel(n, 3n, j), Wb.Far(n, j)), Is.next(q, x, p, h, zs, c, d, j, n, o, ws)))))))

# z: the run. With fewer than b steps nothing is said of it: where the run that keeps the rule has too few, it may have gone through a mark twice, and z has enough
def Goal(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +b: Nat, +z: Nt.Res) -> Data:
  Gc.Alt(Wn.Block(x, c), Gc.Alt(Gc.And(Ss.Ends.stuck(x, Ss.Call.step(Ss.Fix.bs(x), c), z), Ends.last(q, x, p, h, n, o, ws, z)), Gc.Alt(Gc.Lt(n, b),
    Gc.Alt(Gc.And(Ss.Ends.memory(x, Ss.Call.step(Ss.Fix.bs(x), c), z), Ends.last(q, x, p, h, n, o, ws, z)), Gc.Alt(Ends.call(q, x, p, h, zs, c, n, o, ws), Ends.pass(q, x, p, h, zs, c, n, o, ws))))))

# From the run that keeps the rule to the run
# -------------------------------------------

def go.same(o: Ss.Go, +w: Gv9.Wide, +n: Nat, +ws: Bl.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Cs.Sub(Ws.Go.run(w, n, o, ws, s, fs), Ss.Go.run(n, o, ws, s, fs)):
  match o:
    case Ss.Go.jump{+f}:
      Cs.r.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(w), fs, f), List.length(&2, Nt.Wd, ws)), Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Cs.s.code(Gv9.rule(w), fs, f, List.length(&2, Nt.Wd, ws)), c => Ck.Ins.run(Gv9.rule(w), n, c, ws, s, fs), c => Nt.Ins.run(n, c, ws, s, fs), +c => Cs.ins(Gv9.rule(w), n, c, ws, s, fs))
    case Ss.Go.goto{+v}:
      Cs.r.goto.at(Ck.Plain.named(Gv9.rule(w), fs, Nt.Wd.fn(v)), Nt.Fun.named(fs, Nt.Wd.fn(v)), Cs.s.named(Gv9.rule(w), fs, Nt.Wd.fn(v)), List.length(&2, Nt.Wd, ws), c => Ck.Ins.run(Gv9.rule(w), n, c, ws, s, fs), c => Nt.Ins.run(n, c, ws, s, fs), +c => Cs.ins(Gv9.rule(w), n, c, ws, s, fs))

def plain(+a: Nt.Res, +b: Nt.Res, +r: Nt.Res, +nw: {Cs.Bad(r) == False{} : Bool}, +e: {a == r : Nt.Res}, u: Cs.Sub(a, b)) -> {b == a : Nt.Res}:
  match u:
    case Inl{+z}:
      K.ft({b == a : Nt.Res}, Equal.trans(Bool, True{}, Cs.Bad(a), False{}, Equal.sym(Bool, Cs.Bad(a), True{}, z), Equal.trans(Bool, Cs.Bad(a), Cs.Bad(r), False{}, Equal.cong(Nt.Res, Bool, y => Cs.Bad(y), a, r, e), nw)))
    case Inr{z}:
      Equal.sym(Nt.Res, a, b, z)

def last.code(d: Maybe<&2, Nt.Ins>, +w: Gv9.Wide, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +ed: {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == d : Maybe<&2, Nt.Ins>},
  +e: {Nt.Res.code(d, c => Ck.Ins.run(Gv9.rule(w), n, c, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))) == r : Nt.Res}) -> Ends.last(Gv9.rule(w), x, p, h, n, o, ws, r):
  match d:
    case Some{+c}:
      Inl{(f, (c, (names, (ed, e))))}
    case None{}:
      Inr{(f, (names, ed))}

def last.if(b: Bool, +c: Nt.Ins, +w: Gv9.Wide, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +ed: {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Nt.Fun.code.if(b, c) : Maybe<&2, Nt.Ins>},
  +e: {Nt.Res.goto.if(b, c, i => Ck.Ins.run(Gv9.rule(w), n, i, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))) == r : Nt.Res}) -> Ends.last(Gv9.rule(w), x, p, h, n, o, ws, r):
  match b:
    case True{}:
      Inl{(f, (c, (names, (ed, e))))}
    case False{}:
      Inr{(f, (names, ed))}

def last.goto(d: Maybe<&2, Nt.Fun>, +w: Gv9.Wide, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +ed: {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Nt.Fun.code(d, List.length(&2, Nt.Wd, ws)) : Maybe<&2, Nt.Ins>},
  +e: {Nt.Res.goto(d, List.length(&2, Nt.Wd, ws), i => Ck.Ins.run(Gv9.rule(w), n, i, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))) == r : Nt.Res}) -> Ends.last(Gv9.rule(w), x, p, h, n, o, ws, r):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      last.if(Nat.is_eq(m, List.length(&2, Nt.Wd, ws)), c, w, x, p, h, n, o, ws, r, f, names, ed, e)
    case None{}:
      Inr{(f, (names, ed))}

# a run from a function with a mark is wrong where no mark may be
def last.jump(b: Bool, +w: Gv9.Wide, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +nw: {Ke.is_wrong(r) == False{} : Bool}, +e: {Nt.Res.code(Nt.Fun.code(Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, Nt.Fun.find(Bl.Lane.fs(x), f)), List.length(&2, Nt.Wd, ws)), c => Ck.Ins.run(Gv9.rule(w), n, c, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))) == r : Nt.Res}) -> Ends.last(Gv9.rule(w), x, p, h, n, o, ws, r):
  match b:
    case True{}:
      Ke.no(Ends.last(Gv9.rule(w), x, p, h, n, o, ws, r), r, nw, e)
    case False{}:
      last.code(Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)), w, x, p, h, n, o, ws, r, f, names, {==}, e)

def last.go(b: Bool, +w: Gv9.Wide, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +r: Nt.Res, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +nw: {Ke.is_wrong(r) == False{} : Bool}, +e: {Nt.Res.goto(Bool.pick(Maybe<&2, Nt.Fun>, b, None{}, Nt.Fun.find(Bl.Lane.fs(x), f)), List.length(&2, Nt.Wd, ws), c => Ck.Ins.run(Gv9.rule(w), n, c, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))) == r : Nt.Res}) -> Ends.last(Gv9.rule(w), x, p, h, n, o, ws, r):
  match b:
    case True{}:
      Ke.no(Ends.last(Gv9.rule(w), x, p, h, n, o, ws, r), r, nw, e)
    case False{}:
      last.goto(Nt.Fun.find(Bl.Lane.fs(x), f), w, x, p, h, n, o, ws, r, f, names, {==}, e)

# an end of the run that keeps the rule
def last(o: Ss.Go, +w: Gv9.Wide, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +ws: Bl.Words(), +r: Nt.Res, +f: Nt.Fn, +names: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +nw: {Ke.is_wrong(r) == False{} : Bool}, +e: {Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)) == r : Nt.Res}) -> Ends.last(Gv9.rule(w), x, p, h, n, o, ws, r):
  match o:
    case Ss.Go.jump{+f1}:
      last.jump(Ck.Is.bulk(f1), w, x, p, h, n, Ss.Go.jump{f1}, ws, r, f1, {==}, nw, e)
    case Ss.Go.goto{+v}:
      last.go(Ck.Is.bulk(f), w, x, p, h, n, Ss.Go.goto{v}, ws, r, f, names, nw, (%names : {Nt.Res.goto(Ck.Plain.named(Gv9.rule(w), Bl.Lane.fs(x), _), List.length(&2, Nt.Wd, ws), c => Ck.Ins.run(Gv9.rule(w), n, c, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))) == r : Nt.Res}; e))

# The next call
# -------------

def on(+w: Gv9.Wide, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +j: Nat, +o2: Ss.Go, +us: Bl.Words(), +k: Ss.Here, g: Wb.Goes.on(w, x, p, h, n, o, ws, j, o2, us, k)) -> Bl.Goes.on(x, p, h, n, o, ws, j, o2, us, k):
  (+f, (+b, (+v, (n1, (cd, (n2, ps)))))) = g
  (f, (b, (v, (n1, (cd, (n2, Cp.plain(Gv9.rule(w), n, b, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x), Ps.Stop{j, v, us, Bl.Lane.state(p, k)}, ps)))))))

def by(+w: Gv9.Wide, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), +j: Nat, +o2: Ss.Go, +us: Bl.Words(), +k: Ss.Here, g: Wb.Goes.on(w, x, p, h, n, o, ws, j, o2, us, k)) -> Goes.kept(Gv9.rule(w), x, p, h, n, o, ws, j, o2, us, k):
  (+f, (+b, (+v, (n1, (cd, (n2, ps)))))) = g
  (f, (b, (v, ((n1, n2), (cd, ps)))))

def next(+w: Gv9.Wide, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +d: Ss.Call, +j: Nat, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), i: Wb.Is.next(w, x, p, h, zs, c, d, j, n, o, ws)) -> Is.next(Gv9.rule(w), x, p, h, zs, c, d, j, n, o, ws):
  (+o2, (+us, (+k, (+a, (e, (+g, rest)))))) = i
  (o2, (us, (k, (a, (e, ((on(w, x, p, h, n, o, ws, j, o2, us, k, g), rest), by(w, x, p, h, n, o, ws, j, o2, us, k, g)))))))

def of(+w: Gv9.Wide, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +b: Nat, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +u: Cs.Sub(Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))), g: Wl.Goal(w, x, p, h, zs, c, ws, o, n, b)) -> Goal(Gv9.rule(w), x, p, h, zs, c, ws, o, n, b, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))):
  match g:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{i, Inl{Tuple{+s, +e}}}}}:
      +za = {plain(Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Nt.Res.ret{Nt.Status.none(), s}, {==}, e, u) : {Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)) == Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)) : Nt.Res}}
      Inr{Inl{((i, Inl{(s, Equal.trans(Nt.Res, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Nt.Res.ret{Nt.Status.none(), s}, za, e))}), last(o, w, x, p, h, n, ws, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ss.Call.fn(c), names, (%Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Nt.Res.ret{Nt.Status.none(), s}, Equal.trans(Nt.Res, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Nt.Res.ret{Nt.Status.none(), s}, za, e)) : {Ke.is_wrong(_) == False{} : Bool}; {==}), Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), za)))}}
    case Inr{Inl{Tuple{i, Inr{+e}}}}:
      +za = {plain(Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Nt.Res.trap{}, {==}, e, u) : {Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)) == Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)) : Nt.Res}}
      Inr{Inl{((i, Inr{Equal.trans(Nt.Res, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Nt.Res.trap{}, za, e)}), last(o, w, x, p, h, n, ws, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ss.Call.fn(c), names, (%Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Nt.Res.trap{}, Equal.trans(Nt.Res, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Nt.Res.trap{}, za, e)) : {Ke.is_wrong(_) == False{} : Bool}; {==}), Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), za)))}}
    case Inr{Inr{Inl{Tuple{_, lt}}}}:
      Inr{Inr{Inl{lt}}}
    case Inr{Inr{Inr{Inl{Tuple{Tuple{+s, +e}, y}}}}}:
      +za = {plain(Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Nt.Res.ret{Nt.Status.memory(), s}, {==}, e, u) : {Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)) == Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)) : Nt.Res}}
      Inr{Inr{Inr{Inl{(((s, Equal.trans(Nt.Res, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Nt.Res.ret{Nt.Status.memory(), s}, za, e)), y), last(o, w, x, p, h, n, ws, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ss.Call.fn(c), names, (%Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Nt.Res.ret{Nt.Status.memory(), s}, Equal.trans(Nt.Res, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Nt.Res.ret{Nt.Status.memory(), s}, za, e)) : {Ke.is_wrong(_) == False{} : Bool}; {==}), Equal.sym(Nt.Res, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Ws.Go.run(w, n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), za)))}}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{+i, Tuple{+s, Tuple{+d, Tuple{+j, Tuple{e1, Tuple{e2, Tuple{e3, Tuple{e4, nx}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{Inl{(i, (s, (d, (j, (e1, (e2, (e3, (e4, next(w, x, p, h, zs, c, d, j, n, o, ws, nx)))))))))}}}}}
    case Inr{Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+j, Tuple{e1, Tuple{e2, Tuple{e3, Tuple{e4, nx}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{Inr{(d, (j, (e1, (e2, (e3, (e4, next(w, x, p, h, zs, c, d, j, n, o, ws, nx)))))))}}}}}

# FACT: Block.law, with Goes.kept and Ends.kept
def kept(+n9: Nat, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +b: Nat, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +goes: Ss.T(Rd.Call.goes(c)), +good: Ss.T(Ss.Call.is_good(c)), +tight: Bl.Lane.tight(x, p, h, zs),
  +all: Bl.Lane.all(p, h, Ss.Call.trees(c), ws), +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +eb: {b == Nat.add(3n, Gc.Steps(Ss.Fix.max(x))) : Nat}) -> Goal(Rule(n9, x, p), x, p, h, zs, c, ws, o, n, b, Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x))):
  of(Wl.Of(n9, x, p), x, p, h, zs, c, ws, o, n, b, names, go.same(o, Wl.Of(n9, x, p), n, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)), Wl.open.law(n9, x, p, h, zs, c, ws, o, n, b, fine, lanes, wf, goes, good, tight, all, names, suits, eb))
