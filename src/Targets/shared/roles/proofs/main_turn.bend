# A main begins a turn
# ====================
#
# Rt.turn of a main takes the function that the last turn left in Reg.next, puts a mark there, and calls that function, or the first one of the
# program. LEMMA turn: this is what the first step of Flow does, in the heap with the mark (main_mark.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../Compiler/Select/proofs/sim_test.bend as St
import ../../../../Compiler/Select/proofs/sim_call.bend as Sc
import ../../../../Compiler/Select/proofs/sim_op.bend as So
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_words.bend as Wo
import ../../../../Compiler/Select/proofs/sim_take.bend as Tk
import ../../../../Compiler/Select/proofs/sim_tail.bend as Ta
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../pays.bend as Py
import ../main.bend as Ma
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Select/proofs/done_ends.bend as De
import ./closed.bend as Cl
import ./state.bend as S
import ./main_mark.bend as Mm

# The statement
# -------------

# r is the run of n steps that makes the call o with the words ws in the heap h. The call takes one step
def Goes(n: Nat, +gs: Cl.Funs(), +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +r: Nt.Res) -> Data:
  match n:
    case 0n:
      {r == Nt.Res.more{} : Nt.Res}
    case 1n+(+p):
      {r == Ss.Go.run(p, o, ws, Ss.Here.state(h), gs) : Nt.Res}

def Calls(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Ss.Call, +h: Ss.Here, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Gc.And(Goes(n, gs, o, ws, h, r), S.Call.at(x, c, o, ws, h))))

# r does what the first step of Flow does from s: both are stuck, or it is a call in the heap h
def Opens(+gs: Cl.Funs(), +x: Ss.Fix, +s: Fl.State, +n: Nat, +h: Ss.Here, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.stuck{} : Fl.Step}, {r == Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)} : Nt.Res}),
    Hp.Ex(Ss.Call, c => Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step}, Gc.And(Gc.Le(Rd.Call.words(c), 2n+Fs.State.words(s)), Calls(gs, x, n, c, h, r)))))

def opens.same(-gs: Cl.Funs(), -x: Ss.Fix, -s: Fl.State, -n: Nat, -h: Ss.Here, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, o: Opens(gs, x, s, n, h, q)) -> Opens(gs, x, s, n, h, r):
  %Equal.sym(Nt.Res, r, q, e) : Opens(gs, x, s, n, h, _)
  o

# The code after the mark
# -----------------------

def First() -> Nt.Ins:
  Rt.Go(Rt.Rt.start(), [Rt.L(0n), Rt.W(Ts.Turn.frame())])

def Later() -> Nt.Ins:
  Sl.Ins.app(False{}, Rt.L(1n), Rt.L(0n), Rt.W(Ts.Turn.frame()))

def Code() -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Rt.L(1n), First(), Later())

def Body(+d: Nat) -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.next()), Ma.Mark.set(Rt.N(d), Code())}

# this is the code of Rt.turn
def turn.is(+pays: Py.Pays) -> {Ma.Fun.turn(pays) == Rt.Def(Rt.Rt.turn(), 1n, Body(Py.Pays.first(pays))) : Nt.Fun}:
  {==}

# The calls
# ---------

def goes.jump(n: Nat, +gs: Cl.Funs(), +f: Nt.Fn, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  Goes(n, gs, Ss.Go.jump{f}, ws, h, Nt.Ins.run(n, Nt.Ins.jump{f, es}, ls, Ss.Here.state(h), gs)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Sr.run.jump(p, f, es, ls, Ss.Here.state(h), gs, ws, exps)

def goes.goto(n: Nat, +gs: Cl.Funs(), +i: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +exps: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +e: {Nt.State.exp(Ss.Here.state(h), i, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Goes(n, gs, Ss.Go.goto{w}, ws, h, Nt.Ins.run(n, Nt.Ins.goto{i, es}, ls, Ss.Here.state(h), gs)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Sr.run.goto(p, i, es, ls, Ss.Here.state(h), gs, ws, w, exps, e)

def Start.call(+i: List<&2, Word(8n)>) -> Ss.Call:
  Ss.Call.block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Nil{}}

def start.good(+i: List<&2, Word(8n)>) -> Ss.T(Ss.Call.is_good(Start.call(i))):
  K.and.i(Re.Val.is_good(Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Re.Place.held{}), True{}, K.and.i(Re.Val.is_good(Fs.Bytes.val(i), Re.Place.value{}), True{}, Op.bytes.good(i), {==}), {==})

def first(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +w: Nt.Wd, +u: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) ->
  Opens(gs, x, Fs.Turn.start(None{}, i), n, h, Nt.Ins.run(n, First(), [w, u], Ss.Here.state(h), gs)):
  +f = {Nt.Fn.rt{Fs.Prog.start()} : Nt.Fn}
  +ls = {[w, u] : List<&2, Nt.Wd>}
  Inr{(Start.call(i), ({==}, (Wo.run(f, Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Nil{}, start.good(i)), (Ss.Go.jump{f}, ([w, Ts.Turn.frame()],
    (goes.jump(n, gs, f, [Rt.L(0n), Rt.W(Ts.Turn.frame())], ls, h, [w, Ts.Turn.frame()], Sc.exps.con(h, Rt.L(0n), [Rt.W(Ts.Turn.frame())], ls, w, [Ts.Turn.frame()], Se.exp.loc(h, 0n, ls, w, {==}), Sc.exps.one(h, Rt.W(Ts.Turn.frame()), ls, Ts.Turn.frame(), Se.exp.imm(h, Ts.Turn.frame(), ls)))),
      (({==}, {==}), (live, (So.all.two(h, Re.Tree.of(Fs.Bytes.val(i)), Re.Frames.tree(Nil{}), w, Ts.Turn.frame(), holds, hk), start.good(i))))))))))}

# a function
def later.fun(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +f1: Nt.Fn, +vs1: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.fun{f1, vs1}, Re.Place.value{})), +j: Sv.Ad, +hn: Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, vs1}), Sv.Val.word(Fl.Val.fun{f1, vs1}, j)),
  +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) ->
  Opens(gs, x, Fs.Turn.start(Some{Fl.Val.fun{f1, vs1}}, i), n, h, Nt.Ins.run(n, Later(), [w, Sv.Val.word(Fl.Val.fun{f1, vs1}, j)], Ss.Here.state(h), gs)):
  +v = {Fl.Val.fun{f1, vs1} : Fl.Val}
  +u = Sv.Val.word(Fl.Val.fun{f1, vs1}, j)
  +ls = {[w, u] : List<&2, Nt.Wd>}
  +k = Ts.Turn.frame()
  +es = Sl.Call.words(False{}, Rt.L(1n), Rt.L(0n), Rt.W(Ts.Turn.frame()))
  +ws = Ta.Call.ws(False{}, u, w, k)
  +e1 = Se.exp.loc(h, 1n, ls, u, {==})
  +ok = {K.and.i(Re.Val.is_good(Fl.Val.con{Fs.Bytes.val(i), vs1}, Re.Place.held{}), True{}, K.and.i(Re.Val.is_good(Fs.Bytes.val(i), Re.Place.value{}), Re.Val.is_good(vs1, Re.Place.held{}), Op.bytes.good(i), good), {==}) : Ss.T(Ss.Call.is_good(Ss.Call.block{f1, Fl.Way.fun{False{}}, Fl.Val.con{Fs.Bytes.val(i), vs1}, Nil{}}))}
  +w0 = Ta.Held.head(Fl.Val.length(vs1), Nt.Wd.fun{f1}, f1)
  opens.same(gs, x, Fs.Turn.start(Some{v}, i), n, h, Nt.Ins.run(n, Later(), ls, Ss.Here.state(h), gs), Nt.Ins.run(n, Nt.Ins.goto{Sl.Exp.code(Rt.L(1n)), es}, ls, Ss.Here.state(h), gs),
    St.run.one(n, True{}, Nt.Test.fun{}, Rt.L(1n), Nt.Ins.goto{Sl.Exp.code(Rt.L(1n)), es}, Sl.Ins.stuck(), ls, h, gs, u, e1, Sv.test.fun(v, j, Nt.Wd.none{}, {==})),
    Inr{(Ss.Call.block{f1, Fl.Way.fun{False{}}, Fl.Val.con{Fs.Bytes.val(i), vs1}, Nil{}}, ({==}, (Wo.fun(False{}, f1, vs1, Fs.Bytes.val(i), Nil{}, ok), (Ss.Go.goto{w0}, (ws,
      (goes.goto(n, gs, Sl.Exp.code(Rt.L(1n)), es, ls, h, ws, w0, Ta.call.exps(False{}, h, ls, Rt.L(1n), Rt.L(0n), Rt.W(Ts.Turn.frame()), u, w, k, e1, Se.exp.loc(h, 0n, ls, w, {==}), Se.exp.imm(h, k, ls)), Ta.fun.code(Fl.Val.length(vs1), f1, Re.Val.tree(vs1, True{}), x, fine, h, live, Rt.L(1n), ls, j, e1, hn)),
        ((Ta.fun.fn(Fl.Val.length(vs1), f1), {==}), (live, (Ta.call.all(False{}, h, Re.Tree.of(v), Re.Tree.of(Fs.Bytes.val(i)), Re.Frames.tree(Nil{}), u, w, k, hn, holds, hk), ok)))))))))})

# what is not a function
def later.not(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +no: {Sv.Is.fun(k) == False{} : Bool}, +j: Sv.Ad, +w: Nt.Wd, +step: {Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(Some{k}, i)) == Fl.Step.stuck{} : Fl.Step}) ->
  Opens(gs, x, Fs.Turn.start(Some{k}, i), n, h, Nt.Ins.run(n, Later(), [w, Sv.Val.word(k, j)], Ss.Here.state(h), gs)):
  +u = Sv.Val.word(k, j)
  +ls = {[w, u] : List<&2, Nt.Wd>}
  +go = {Nt.Ins.goto{Sl.Exp.code(Rt.L(1n)), Sl.Call.words(False{}, Rt.L(1n), Rt.L(0n), Rt.W(Ts.Turn.frame()))} : Nt.Ins}
  Inl{(step, Equal.trans(Nt.Res, Nt.Ins.run(n, Later(), ls, Ss.Here.state(h), gs), Nt.Ins.run(n, Sl.Ins.stuck(), ls, Ss.Here.state(h), gs), Nt.Res.ret{Nt.Status.none(), Ss.Here.state(h)},
    St.run.one(n, False{}, Nt.Test.fun{}, Rt.L(1n), go, Sl.Ins.stuck(), ls, h, gs, u, Se.exp.loc(h, 1n, ls, u, {==}), (%no : {Nt.Test.run(Nt.Test.fun{}, Sv.Val.word(k, j), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.fun(k, j, Nt.Wd.none{}, term))),
    St.stuck.run(n, ls, h, gs)))}

def later.val(k: Fl.Val, +gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +j: Sv.Ad, +hn: Ss.Here.holds(h, Re.Tree.of(k), Sv.Val.word(k, j)),
  +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) ->
  Opens(gs, x, Fs.Turn.start(Some{k}, i), n, h, Nt.Ins.run(n, Later(), [w, Sv.Val.word(k, j)], Ss.Here.state(h), gs)):
  match k:
    case Fl.Val.lab{+k1}:
      later.not(gs, x, n, i, h, Fl.Val.lab{k1}, term, {==}, j, w, {==})
    case Fl.Val.rfl{}:
      later.not(gs, x, n, i, h, Fl.Val.rfl{}, term, {==}, j, w, {==})
    case Fl.Val.opq{}:
      later.not(gs, x, n, i, h, Fl.Val.opq{}, term, {==}, j, w, {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      later.not(gs, x, n, i, h, Fl.Val.tup{q1, a1, b1}, term, {==}, j, w, {==})
    case Fl.Val.ctor{+k1, +vs1}:
      later.not(gs, x, n, i, h, Fl.Val.ctor{k1, vs1}, term, {==}, j, w, {==})
    case Fl.Val.nat{+n1}:
      later.not(gs, x, n, i, h, Fl.Val.nat{n1}, term, {==}, j, w, {==})
    case Fl.Val.u32{+u1}:
      later.not(gs, x, n, i, h, Fl.Val.u32{u1}, term, {==}, j, w, {==})
    case Fl.Val.word{+n1, +w1}:
      later.not(gs, x, n, i, h, Fl.Val.word{n1, w1}, term, {==}, j, w, {==})
    case Fl.Val.odd{+k1}:
      K.ff(Opens(gs, x, Fs.Turn.start(Some{Fl.Val.odd{k1}}, i), n, h, Nt.Ins.run(n, Later(), [w, Sv.Val.word(Fl.Val.odd{k1}, j)], Ss.Here.state(h), gs)), term)
    case Fl.Val.fun{+f1, +vs1}:
      later.fun(gs, x, fine, n, i, h, live, f1, vs1, good, j, hn, w, holds, hk)
    case Fl.Val.exp{+f1, +vs1}:
      later.not(gs, x, n, i, h, Fl.Val.exp{f1, vs1}, term, {==}, j, w, {==})
    case Fl.Val.nil{}:
      K.ff(Opens(gs, x, Fs.Turn.start(Some{Fl.Val.nil{}}, i), n, h, Nt.Ins.run(n, Later(), [w, Sv.Val.word(Fl.Val.nil{}, j)], Ss.Here.state(h), gs)), term)
    case Fl.Val.con{+a1, +b1}:
      K.ff(Opens(gs, x, Fs.Turn.start(Some{Fl.Val.con{a1, b1}}, i), n, h, Nt.Ins.run(n, Later(), [w, Sv.Val.word(Fl.Val.con{a1, b1}, j)], Ss.Here.state(h), gs)), term)

# The turn
# --------

def later(+gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +j: Sv.Ad, +hn: Ss.Here.holds(h, Re.Tree.of(k), Sv.Val.word(k, j)),
  +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) ->
  Opens(gs, x, Fs.Turn.start(Some{k}, i), n, h, Nt.Ins.run(n, Code(), [w, Sv.Val.word(k, j)], Ss.Here.state(h), gs)):
  +ls = {[w, Sv.Val.word(k, j)] : List<&2, Nt.Wd>}
  opens.same(gs, x, Fs.Turn.start(Some{k}, i), n, h, Nt.Ins.run(n, Code(), ls, Ss.Here.state(h), gs), Nt.Ins.run(n, Later(), ls, Ss.Here.state(h), gs),
    St.run.one(n, False{}, Nt.Test.nil{}, Rt.L(1n), First(), Later(), ls, h, gs, Sv.Val.word(k, j), Se.exp.loc(h, 1n, ls, Sv.Val.word(k, j), {==}), Sv.test.nil(k, j, Nt.Wd.none{}, term)),
    later.val(k, gs, x, fine, n, i, h, live, term, good, j, hn, w, holds, hk))

# LEMMA: the code after the mark, when u is what Reg.next had
def code(f: Maybe<&2, Fl.Val>, +gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +good: Ss.T(Op.Next.is_good(f)), +u: Nt.Wd, +hn: Ss.Here.holds(h, Op.Next.tree(f), u),
  +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(gs, x, Fs.Turn.start(f, i), n, h, Nt.Ins.run(n, Code(), [w, u], Ss.Here.state(h), gs)):
  match f:
    case None{}:
      %Equal.sym(Nt.Wd, u, Nt.Wd.nil{}, Sv.leaf.word(h, Nt.Wd.nil{}, u, hn)) : Opens(gs, x, Fs.Turn.start(None{}, i), n, h, Nt.Ins.run(n, Code(), [w, _], Ss.Here.state(h), gs))
      +ls = {[w, Nt.Wd.nil{}] : List<&2, Nt.Wd>}
      opens.same(gs, x, Fs.Turn.start(None{}, i), n, h, Nt.Ins.run(n, Code(), ls, Ss.Here.state(h), gs), Nt.Ins.run(n, First(), ls, Ss.Here.state(h), gs),
        St.run.one(n, True{}, Nt.Test.nil{}, Rt.L(1n), First(), Later(), ls, h, gs, Nt.Wd.nil{}, Se.exp.loc(h, 1n, ls, Nt.Wd.nil{}, {==}), {==}), first(gs, x, n, i, h, live, w, Nt.Wd.nil{}, holds, hk))
    case Some{+k}:
      Tk.word(h, k, u => Opens(gs, x, Fs.Turn.start(Some{k}, i), n, h, Nt.Ins.run(n, Code(), [w, u], Ss.Here.state(h), gs)), u, hn,
        +j => +hj => later(gs, x, fine, n, i, h, live, k, K.and.l(Fl.Val.is_term(k), Re.Val.is_good(k, Re.Place.value{}), good), K.and.r(Fl.Val.is_term(k), Re.Val.is_good(k, Re.Place.value{}), good), j, hj, w, holds, hk))

def Here.fits(h: Ss.Here, +d: Nat) -> Data:
  match h:
    case Ss.Here{_, r, _, _, _}:
      {Nt.Nat.fits(Mm.Far(r, d)) == True{} : Bool}

def here.mark(+n: Nat, x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, live: Ss.Here.tight(x, h), +d: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +gs: Cl.Funs(), +fit: Here.fits(h, d)) -> {Nt.Ins.run(n, Ma.Mark.set(Rt.N(d), c), ls, Ss.Here.state(h), gs) == Nt.Ins.run(n, c, ls, Ss.Here.state(Mm.Mark.here(h, d)), gs) : Nt.Res}:
  match x fine h live:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{lv, _}:
      Mm.mark.run(n, y, layout, q, max, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, lv), Rt.N(d), d, c, ls, gs, Mm.imm.exp(Hp.State.of(m, r, g), ls, Nt.Wd.num{d}), Mm.imm.exp(Hp.State.of(m, Hp.Regs.keep(r, Nt.Wd.adr{Mm.Mark.point(r, d)}), g), ls, Nt.Wd.num{d}), fit)

# LEMMA. h: a heap where Reg.next has what the last turn left; w: the list of the bytes i. The heap with the mark is good (mark.tight), has the
# mark (mark.marked) and all else that it had (mark.keeps, mark.other). It takes one step, the call
def turn(+f: Maybe<&2, Fl.Val>, +gs: Cl.Funs(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +good: Ss.T(Op.Next.is_good(f)), +hn: Ss.Here.holds(h, Op.Next.tree(f), Op.Here.next(h)),
  +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame()), +d: Nat, +fit: Here.fits(h, d)) -> Opens(gs, x, Fs.Turn.start(f, i), n, Mm.Mark.here(h, d), Nt.Ins.run(n, Body(d), [w], Ss.Here.state(h), gs)):
  +u = Op.Here.next(h)
  +ls = {[w, u] : List<&2, Nt.Wd>}
  +set = Ma.Mark.set(Rt.N(d), Code())
  +h2 = Mm.Mark.here(h, d)
  +lv = Sh.tight.live(x, h, live)
  opens.same(gs, x, Fs.Turn.start(f, i), n, h2, Nt.Ins.run(n, Body(d), [w], Ss.Here.state(h), gs), Nt.Ins.run(n, Code(), ls, Ss.Here.state(h2), gs),
    Equal.trans(Nt.Res, Nt.Ins.run(n, Body(d), [w], Ss.Here.state(h), gs), Nt.Ins.run(n, set, ls, Ss.Here.state(h), gs), Nt.Ins.run(n, Code(), ls, Ss.Here.state(h2), gs),
      Sr.run.let(n, Rt.Reg(Nt.Reg.next()), set, [w], Ss.Here.state(h), gs, u, Op.reg.next(h, [w])), here.mark(n, x, fine, h, live, d, Code(), ls, gs, fit)),
    code(f, gs, x, fine, n, i, h2, Mm.mark.tight(x, h, live, d), good, u, Mm.mark.keeps(x, fine, h, lv, d, Op.Next.tree(f), u, hn), w, Mm.mark.keeps(x, fine, h, lv, d, Re.Tree.of(Fs.Bytes.val(i)), w, holds), Mm.mark.keeps(x, fine, h, lv, d, Re.Frames.tree(Nil{}), Ts.Turn.frame(), hk)))

# The premise of the mark
# -----------------------

def fits.sum(+d: Nat, +hp: Nat, +room: Nat, +most: Nat, +end: Nat, +cap: Nat, +ask: Nat, a: Gc.Le(d, ask), b: Gc.Le(Nat.add(room, hp), most), c: Gc.Le(most, end), e: Gc.Le(end, cap)) -> Gc.Le(Nat.add(d, hp), Nat.add(ask, Nat.add(cap, cap))):
  L.lin([d, hp, room, most, end, cap, ask], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{6n}, L.P{L.V{5n}, L.V{5n}}}, [L.F{L.V{0n}, L.V{6n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}, L.F{L.V{4n}, L.V{5n}}], (a, (b, (c, (e, Unit{})))), {==})

# LEMMA: the address has 32 bits for each distance d that a function may ask for
def here.fits(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, tight: Ss.Here.tight(x, h), +d: Nat, +few: Gc.Le(d, U32.to_nat(Gc.Ask.most()))) -> Here.fits(h, d):
  match x fine h tight:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, +room}:
      +live = Sh.live.out(y, q, max, st, ps, m, r, g, new, old, lv)
      +end = Gc.Regs.end(r)
      +most = Hp.Regs.most(y, r)
      Fr.near.live(y, q, max, r, g, new, old, live, Mm.Far(r, d), fits.sum(d, Gc.Regs.hp(r), Fl.Split.room(), most, end, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), U32.to_nat(Gc.Ask.most()), few, De.spare.here(y, layout, r, room),
        L.snd(Gc.Le(4n, end), Gc.Le(most, end), Ce.end.of(y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))), Fr.end.cap(y, q, max, r, g, new, old, live)))
