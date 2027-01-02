# selection: a run as the answers of its steps
# ============================================
#
# A proof about a run says what each of its steps gives: the word of an expression, the branch of a
# test, the cell that is made. What is run in between follows from this, so no proof states it: Goes
# computes what there is to show of the first k steps of a code, and go says that it is enough.

import Base
import ../../Native/impl.bend as Nt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Shared/proofs/split.bend as By
import ./sim_run.bend as Sr
import ../../Runtime/proofs/terms.bend as Te
import ../../Spirv/Link/proofs/terms.bend as Te2

def W() -> Data:
  Maybe<&2, Nt.Wd>

def Ws() -> Data:
  List<&2, Nt.Wd>

# The parts of a state, for one that is not written out
# -----------------------------------------------------

def mem(s: Nt.State) -> Ws():
  match s:
    case Nt.State{m, _, _, _, _}:
      m

def regs(s: Nt.State) -> Ws():
  match s:
    case Nt.State{_, gs, _, _, _}:
      gs

def pages(s: Nt.State) -> Nat:
  match s:
    case Nt.State{_, _, n, _, _}:
      n

# what the expression e gives
def Exp(+s: Nt.State, +e: Nt.Exp, +ls: Ws()) -> W():
  Nt.Exp.run(e, ls, mem(s), regs(s), pages(s))

def Exps(+s: Nt.State, +es: List<&2, Nt.Exp>, +ls: Ws()) -> Maybe<&2, Ws()>:
  Nt.Exp.runs(es, ls, mem(s), regs(s), pages(s))

def exp(s: Nt.State, -e: Nt.Exp, -ls: Ws(), -w: W(), h: {Exp(s, e, ls) == w : W()}) -> {Nt.State.exp(s, e, ls) == w : W()}:
  match s:
    case Nt.State{_, _, _, _, _}:
      h

def exps(s: Nt.State, -es: List<&2, Nt.Exp>, -ls: Ws(), -w: Maybe<&2, Ws()>, h: {Exps(s, es, ls) == w : Maybe<&2, Ws()>}) -> {Nt.State.exps(s, es, ls) == w : Maybe<&2, Ws()>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      h

def Test(+s: Nt.State, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +ls: Ws()) -> Maybe<&2, Bool>:
  Nt.Exp.test.run(o, Exp(s, x, ls), Exp(s, y, ls))

def test(s: Nt.State, -o: Nt.Test, -x: Nt.Exp, -y: Nt.Exp, -ls: Ws(), -b: Maybe<&2, Bool>, h: {Test(s, o, x, y, ls) == b : Maybe<&2, Bool>}) -> {Nt.State.test(s, o, x, y, ls) == b : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      h

def plus(s: Nt.State, -e: Nt.Exp, -ls: Ws(), -i: Nat, -b: Maybe<&2, Nat>, h: {Nt.Wd.plus(Exp(s, e, ls), i) == b : Maybe<&2, Nat>}) -> {Nt.Wd.plus(Nt.State.exp(s, e, ls), i) == b : Maybe<&2, Nat>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      h

# The first k steps
# -----------------

# e gives a word w, and G of it
def Gets(+e: W(), -G: Nt.Wd -> Data) -> Data:
  Hp.Ex(Nt.Wd, w => Gc.And({e == Some{w} : W()}, G(w)))

def Gets.all(+e: Maybe<&2, Ws()>, -G: Ws() -> Data) -> Data:
  Hp.Ex(Ws(), ws => Gc.And({e == Some{ws} : Maybe<&2, Ws()>}, G(ws)))

def Side(b: Bool, A: Data, B: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      B

# what there is to show for P of the run of c
def Goes(k: Nat, n: Nat, c: Nt.Ins, +ls: Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, P: Nt.Res -> Data) -> Data:
  match k n c:
    case 1n+(+k0) +n0 Nt.Ins.let{+e, +d}:
      Gets(Exp(s, e, ls), w => Goes(k0, n0, d, Nt.Wds.snoc(ls, w), s, fs, P))
    case 1n+(+k0) +n0 Nt.Ins.if{+o, +x, +y, +h, +m}:
      Hp.Ex(Bool, b => Gc.And({Test(s, o, x, y, ls) == Some{b} : Maybe<&2, Bool>}, Goes(k0, n0, Sr.Pick(b, h, m), ls, s, fs, P)))
    case 1n+(+k0) +n0 Nt.Ins.cell{+t, +es, +d}:
      Gets.all(Exps(s, es, ls), ws => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, s2 => Gc.And({Nt.State.cell(s, t, ws) == Nt.Made{w, s2} : Nt.Made}, Goes(k0, n0, d, Nt.Wds.snoc(ls, w), s2, fs, P)))))
    case 1n+(+k0) +n0 Nt.Ins.store{+a, +i, +e, +d}:
      Hp.Ex(Nat, b => Gc.And({Nt.Wd.plus(Exp(s, a, ls), i) == Some{b} : Maybe<&2, Nat>}, Gets(Exp(s, e, ls), w => Hp.Ex(Nt.State, s2 => Gc.And({Nt.State.store(s, b, w) == Some{s2} : Maybe<&2, Nt.State>}, Goes(k0, n0, d, ls, s2, fs, P))))))
    case 1n+(+k0) +n0 Nt.Ins.set{+i, +e, +d}:
      Gets(Exp(s, e, ls), w => Goes(k0, n0, d, ls, Nt.State.set(s, i, w), fs, P))
    case 1n+_ 0n Nt.Ins.call{_, _, _}:
      P(Nt.Res.more{})
    case 1n+(+k0) 1n+(+p) Nt.Ins.call{+u, +es, +d}:
      Gets.all(Exps(s, es, ls), ws => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, s2 => Gc.And({Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.ret{w, s2} : Nt.Res}, Goes(k0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P)))))
    case 1n+_ 0n Nt.Ins.jump{_, _}:
      P(Nt.Res.more{})
    case 1n+_ 1n+(+p) Nt.Ins.jump{+f, +es}:
      Gets.all(Exps(s, es, ls), ws => P(Gc.Fn.run(p, f, ws, s, fs)))
    case 1n+_ 0n Nt.Ins.goto{_, _}:
      P(Nt.Res.more{})
    case 1n+_ 1n+(+p) Nt.Ins.goto{+i, +es}:
      Gets.all(Exps(s, es, ls), ws => Gets(Exp(s, i, ls), w => P(Gc.Wd.run(p, w, ws, s, fs))))
    case 1n+_ _ Nt.Ins.ret{+e}:
      Gets(Exp(s, e, ls), w => P(Nt.Res.ret{w, s}))
    case 1n+(+k0) 0n Nt.Ins.fix{+o, +x, +y, +a, _, _, +d}:
      Hp.Ex(Bool, b => Gc.And({Test(s, o, x, y, ls) == Some{b} : Maybe<&2, Bool>}, Side(b, Gets(Exp(s, a, ls), w => Goes(k0, 0n, d, Nt.Wds.snoc(ls, w), s, fs, P)), P(Nt.Res.more{}))))
    case 1n+(+k0) 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d}:
      Hp.Ex(Bool, b => Gc.And({Test(s, o, x, y, ls) == Some{b} : Maybe<&2, Bool>}, Side(b, Gets(Exp(s, a, ls), w => Goes(k0, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, P)),
        Gets.all(Exps(s, es, ls), ws => Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, s2 => Gc.And({Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs) == Nt.Res.ret{w, s2} : Nt.Res}, Gc.And({Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}, Goes(k0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P)))))))))
    case _ +n0 +c0:
      P(Nt.Ins.run(n0, c0, ls, s, fs))

def by(-P: Nt.Res -> Data, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, h: P(q)) -> P(r):
  %Equal.sym(Nt.Res, r, q, e) : P(_)
  h

# FACT: this is enough
def go(k: Nat, n: Nat, c: Nt.Ins, +ls: Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, -P: Nt.Res -> Data, h: Goes(k, n, c, ls, s, fs, P)) -> P(Nt.Ins.run(n, c, ls, s, fs)):
  match k n c h:
    case 0n _ _ h0:
      h0
    case 1n+(+k0) +n0 Nt.Ins.let{+e, +d} Tuple{+w, Tuple{a, h0}}:
      by(P, Nt.Ins.run(n0, Nt.Ins.let{e, d}, ls, s, fs), Te2.run.snoc(n0, d, ls, w, s, fs), Sr.run.let(n0, e, d, ls, s, fs, w, exp(s, e, ls, Some{w}, a)), go(k0, n0, d, Nt.Wds.snoc(ls, w), s, fs, P, h0))
    case 1n+(+k0) +n0 Nt.Ins.if{+o, +x, +y, +c1, +c2} Tuple{+b, Tuple{a, h0}}:
      by(P, Nt.Ins.run(n0, Nt.Ins.if{o, x, y, c1, c2}, ls, s, fs), Nt.Ins.run(n0, Sr.Pick(b, c1, c2), ls, s, fs), Sr.run.if(n0, b, o, x, y, c1, c2, ls, s, fs, test(s, o, x, y, ls, Some{b}, a)), go(k0, n0, Sr.Pick(b, c1, c2), ls, s, fs, P, h0))
    case 1n+(+k0) +n0 Nt.Ins.cell{+t, +es, +d} Tuple{+ws, Tuple{a, Tuple{+w, Tuple{+s2, Tuple{b, h0}}}}}:
      by(P, Nt.Ins.run(n0, Nt.Ins.cell{t, es, d}, ls, s, fs), Te2.run.snoc(n0, d, ls, w, s2, fs), Sr.run.cell(n0, t, es, d, ls, s, fs, ws, w, s2, exps(s, es, ls, Some{ws}, a), b), go(k0, n0, d, Nt.Wds.snoc(ls, w), s2, fs, P, h0))
    case 1n+(+k0) +n0 Nt.Ins.store{+i, +j, +e, +d} Tuple{+b, Tuple{a, Tuple{+w, Tuple{a2, Tuple{+s2, Tuple{a3, h0}}}}}}:
      by(P, Nt.Ins.run(n0, Nt.Ins.store{i, j, e, d}, ls, s, fs), Nt.Ins.run(n0, d, ls, s2, fs), Sr.run.store(n0, i, j, e, d, ls, s, fs, b, w, s2, plus(s, i, ls, j, Some{b}, a), exp(s, e, ls, Some{w}, a2), a3), go(k0, n0, d, ls, s2, fs, P, h0))
    case 1n+(+k0) +n0 Nt.Ins.set{+i, +e, +d} Tuple{+w, Tuple{a, h0}}:
      by(P, Nt.Ins.run(n0, Nt.Ins.set{i, e, d}, ls, s, fs), Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), fs), Sr.run.set(n0, i, e, d, ls, s, fs, w, exp(s, e, ls, Some{w}, a)), go(k0, n0, d, ls, Nt.State.set(s, i, w), fs, P, h0))
    case 1n+_ 0n Nt.Ins.call{_, _, _} h0:
      h0
    case 1n+(+k0) 1n+(+p) Nt.Ins.call{+u, +es, +d} Tuple{+ws, Tuple{a, Tuple{+w, Tuple{+s2, Tuple{b, h0}}}}}:
      by(P, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, s, fs), Te.run.snoc(p, d, ls, w, s2, fs), Sr.run.call(p, u, es, d, ls, s, fs, ws, Nt.Res.ret{w, s2}, exps(s, es, ls, Some{ws}, a), b), go(k0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P, h0))
    case 1n+_ 0n Nt.Ins.jump{_, _} h0:
      h0
    case 1n+_ 1n+(+p) Nt.Ins.jump{+f, +es} Tuple{+ws, Tuple{a, h0}}:
      by(P, Nt.Ins.run(1n+p, Nt.Ins.jump{f, es}, ls, s, fs), Gc.Fn.run(p, f, ws, s, fs), Sr.run.jump(p, f, es, ls, s, fs, ws, exps(s, es, ls, Some{ws}, a)), h0)
    case 1n+_ 0n Nt.Ins.goto{_, _} h0:
      h0
    case 1n+_ 1n+(+p) Nt.Ins.goto{+i, +es} Tuple{+ws, Tuple{a, Tuple{+w, Tuple{b, h0}}}}:
      by(P, Nt.Ins.run(1n+p, Nt.Ins.goto{i, es}, ls, s, fs), Gc.Wd.run(p, w, ws, s, fs), Sr.run.goto(p, i, es, ls, s, fs, ws, w, exps(s, es, ls, Some{ws}, a), exp(s, i, ls, Some{w}, b)), h0)
    case 1n+_ +n0 Nt.Ins.ret{+e} Tuple{+w, Tuple{a, h0}}:
      by(P, Nt.Ins.run(n0, Nt.Ins.ret{e}, ls, s, fs), Nt.Res.ret{w, s}, Sr.run.ret(n0, e, ls, s, fs, w, exp(s, e, ls, Some{w}, a)), h0)
    case 1n+(+k0) 0n Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} Tuple{True{}, Tuple{b, Tuple{+w, Tuple{e, h0}}}}:
      by(P, Nt.Ins.run(0n, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs), Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), Sr.run.fix.has(0n, o, x, y, a, u, es, d, ls, s, fs, w, test(s, o, x, y, ls, Some{True{}}, b), exp(s, a, ls, Some{w}, e)), go(k0, 0n, d, Nt.Wds.snoc(ls, w), s, fs, P, h0))
    case 1n+_ 0n Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} Tuple{False{}, Tuple{b, h0}}:
      by(P, Nt.Ins.run(0n, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs), Nt.Res.more{}, Sr.res.fix(Nt.State.test(s, o, x, y, ls), False{}, Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), v => Nt.Res.more{}, test(s, o, x, y, ls, Some{False{}}, b)), h0)
    case 1n+(+k0) 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} Tuple{True{}, Tuple{b, Tuple{+w, Tuple{e, h0}}}}:
      by(P, Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs), Te.run.snoc(p, d, ls, w, s, fs), Sr.run.fix.has(1n+p, o, x, y, a, u, es, d, ls, s, fs, w, test(s, o, x, y, ls, Some{True{}}, b), exp(s, a, ls, Some{w}, e)), go(k0, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs, P, h0))
    case 1n+(+k0) 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +u, +es, +d} Tuple{False{}, Tuple{b, Tuple{+ws, Tuple{e, Tuple{+w, Tuple{+s2, Tuple{c, Tuple{no, h0}}}}}}}}:
      -t1 = Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs)
      by(P, t1, Te.run.snoc(p, d, ls, w, s2, fs), (%Sr.need.some(w, s2, w2 => s3 => Te.run.snoc(p, d, ls, w2, s3, fs), no) : {t1 == _ : Nt.Res}; Sr.run.fix.call(p, o, x, y, a, u, es, d, ls, s, fs, ws, Nt.Res.ret{w, s2}, test(s, o, x, y, ls, Some{False{}}, b), exps(s, es, ls, Some{ws}, e), c)), go(k0, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, P, h0))
    case 1n+_ _ Nt.Ins.put{_, _, _, _} h0:
      h0
    case 1n+_ _ Nt.Ins.grow{_, _} h0:
      h0
    case 1n+_ _ Nt.Ins.flat_get{_, _} h0:
      h0
    case 1n+_ _ Nt.Ins.flat_set{_, _, _} h0:
      h0
    case 1n+_ _ Nt.Ins.flat_grow{_, _} h0:
      h0
    case 1n+_ _ Nt.Ins.trap{} h0:
      h0

# a call of the function f, whose code is c
def call(-P: Nt.Res -> Data, +n: Nat, +f: Nt.Fn, +u: Nat, +c: Nt.Ins, +ws: Ws(), +s: Nt.State, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, u, c}} : Maybe<&2, Nt.Fun>}, len: {Nat.is_eq(u, List.length(&2, Nt.Wd, ws)) == True{} : Bool}, h: P(Nt.Ins.run(n, c, ws, s, fs))) -> P(Gc.Fn.run(n, f, ws, s, fs)):
  by(P, Gc.Fn.run(n, f, ws, s, fs), Nt.Ins.run(n, c, ws, s, fs), Sr.fn.run(n, f, u, c, ws, s, fs, found, len), h)
