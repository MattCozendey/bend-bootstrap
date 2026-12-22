# selection: the module that only says a status, its runs
# ========================================================
#
# The first turn gives the input to the program (law input), Rt.run gets to the code of
# Rt.turn (law begins), and this calls the one function of the program, which says the status.
# The proof is for any layout y of the memory: with the one of a module, Bend would count up
# the numbers in the code of the runtime.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Link/spec.bend as Ls
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_start.bend as Gs
import ../../Runtime/proofs/gc_input.bend as In
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_fits.bend as Ft
import ./spec.bend as Sp
import ./find.bend as F
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_linked.bend as Ln
import ./rt_kit.bend as Rk
import ./turn_spec.bend as Ts
import ./turn_begin.bend as Tb
import ./sim_heap.bend as Sh
import ./status_valid.bend as Sv
import ./start.bend as St

# The functions
# -------------

# the functions ds are found among more functions still
def in.app(ds: List<&2, Nt.Fun>, +as: List<&2, Nt.Fun>, +bs: List<&2, Nt.Fun>, h: Gc.Funs.in(ds, as)) -> Gc.Funs.in(ds, List.append(&2, Nt.Fun, as, bs)):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +rest} Tuple{e, t}:
      ((%Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(List.append(&2, Nt.Fun, as, bs), f), Maybe.or(&2, Nt.Fun, Nt.Fun.find(as, f), Nt.Fun.find(bs, f)), F.fun.app(as, bs, f)) : {_ == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>};
        %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(as, f), Some{Nt.Fun{f, n, c}}, e) : {Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(bs, f)) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}; {==}
        : {Nt.Fun.find(List.append(&2, Nt.Fun, as, bs), f) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}), in.app(rest, as, bs, t))

def funs.eq(+y: Rt.Layout, +none: Bool) -> {List.append(&2, Nt.Fun, F.Prog.funs(y, Nil{}, Nil{}), [Sv.Status.fun(none)]) == Sv.Status.funs(y, none) : List<&2, Nt.Fun>}:
  {==}

def linked(+y: Rt.Layout, +none: Bool) -> Gc.Funs.in(Rt.Runtime.funs.of(y), Sv.Status.funs(y, none)):
  %funs.eq(y, none) : Gc.Funs.in(Rt.Runtime.funs.of(y), _)
  in.app(Rt.Runtime.funs.of(y), F.Prog.funs(y, Nil{}, Nil{}), [Sv.Status.fun(none)], Ln.linked(y, Nil{}, Nil{}))

def start.found(+y: Rt.Layout, +none: Bool) -> {Nt.Fun.find(Sv.Status.funs(y, none), Nt.Fn.rt{Rt.Rt.start()}) == Some{Sv.Status.fun(none)} : Maybe<&2, Nt.Fun>}:
  {==}

# The end of a run
# ----------------

# the program with the layout y
def Prog(+y: Rt.Layout, +none: Bool) -> Nt.Program:
  Ls.Source.program(Ls.Source{Rt.Runtime.funs.of(y), [Sv.Status.fun(none)], Nil{}})

# how a turn ends that says the status
def Turn.last(none: Bool) -> Nt.Turn:
  match none:
    case True{}:
      Nt.Turn.none{}
    case False{}:
      Nt.Turn.memory{}

# the turn t of n steps says the status, or there is no memory, or it takes more steps, and
# then n is below b
def Says(+none: Bool, +t: Nt.Turn, +n: Nat, +b: Nat) -> Data:
  Gc.Alt({t == Turn.last(none) : Nt.Turn}, Gc.Alt({t == Nt.Turn.memory{} : Nt.Turn}, Gc.And({t == Nt.Turn.more{} : Nt.Turn}, Gc.Lt(n, b))))

def says.eq(-none: Bool, -t: Nt.Turn, -u: Nt.Turn, -n: Nat, -b: Nat, e: {t == u : Nt.Turn}, h: Says(none, u, n, b)) -> Says(none, t, n, b):
  %Equal.sym(Nt.Turn, t, u, e) : Says(none, _, n, b)
  h

def last.eq(none: Bool, -s: Nt.State) -> {Nt.Turn.status(Sp.Status.word(none), s) == Turn.last(none) : Nt.Turn}:
  match none:
    case True{}:
      {==}
    case False{}:
      {==}

# Rt.run
# ------

def reg.next(+m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Hp.State.of(m, r, g), Rt.Reg(Nt.Reg.next()), ls) == Some{Gc.Regs.next(r)} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# with nil in Reg.next, the code of Rt.turn calls the first function
def first.run(+p: Nat, +y: Rt.Layout, +none: Bool, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +nx: {Nt.Wd.nil{} == Gc.Regs.next(r) : Nt.Wd}) ->
  {Nt.Ins.run(p, Ts.Turn.code(), [w], Hp.State.of(m, r, g), Sv.Status.funs(y, none)) == Nt.Ins.run(p, Ts.Turn.first(), [w], Hp.State.of(m, r, g), Sv.Status.funs(y, none)) : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  Sr.run.if(p, True{}, Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), Sl.Exp.any(), Ts.Turn.first(), Ts.Turn.next(), [w], s, Sv.Status.funs(y, none),
    Rk.test.one(Ss.Here{m, r, g, new, old}, Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), [w], Gc.Regs.next(r), True{}, reg.next(m, r, g, [w]), (%nx : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==} : {Nt.Test.run(Nt.Test.nil{}, Gc.Regs.next(r), Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>})))

def first.goes(+p: Nat, +y: Rt.Layout, +none: Bool, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +nx: {Nt.Wd.nil{} == Gc.Regs.next(r) : Nt.Wd}) ->
  {Nt.Ins.run(1n+p, Ts.Turn.code(), [w], Hp.State.of(m, r, g), Sv.Status.funs(y, none)) == Nt.Res.ret{Sp.Status.word(none), Hp.State.of(m, r, g)} : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  +fs = Sv.Status.funs(y, none)
  +ret = {Nt.Ins.ret{Nt.Exp.imm{Sp.Status.word(none)}} : Nt.Ins}
  +e = {Nt.Res.ret{Sp.Status.word(none), s} : Nt.Res}
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Ts.Turn.code(), [w], s, fs), Nt.Ins.run(1n+p, Ts.Turn.first(), [w], s, fs), e, first.run(1n+p, y, none, w, m, r, g, new, old, nx),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Ts.Turn.first(), [w], s, fs), Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.start()}, [w, Ts.Turn.frame()], s, fs), e, Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.start()}, [Rt.L(0n), Rt.W(Ts.Turn.frame())], [w], s, fs, [w, Ts.Turn.frame()], {==}),
      Equal.trans(Nt.Res, Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.start()}, [w, Ts.Turn.frame()], s, fs), Nt.Ins.run(p, ret, [w, Ts.Turn.frame()], s, fs), e, Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.start()}, 2n, ret, [w, Ts.Turn.frame()], s, fs, start.found(y, none), {==}),
        Sr.run.ret(p, Nt.Exp.imm{Sp.Status.word(none)}, [w, Ts.Turn.frame()], s, fs, Sp.Status.word(none), {==}))))

# how the turn ends, by the run r of n steps of Rt.run
def ran.says(+none: Bool, +n: Nat, +b: Nat, +r: Nt.Res, -s: Nt.State, h: Gc.Alt({r == Nt.Res.ret{Sp.Status.word(none), s} : Nt.Res}, Gc.And({r == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, b)))) ->
  Says(none, Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)), n, b):
  match h:
    case Inl{e}:
      Inl{(%Equal.sym(Nt.Res, r, Nt.Res.ret{Sp.Status.word(none), s}, e) : {Nt.Turn.then(_, st => t3 => Nt.Turn.status(st, t3)) == Turn.last(none) : Nt.Turn}; last.eq(none, s) : {Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)) == Turn.last(none) : Nt.Turn})}
    case Inr{Tuple{e, lt}}:
      Inr{Inr{((%Equal.sym(Nt.Res, r, Nt.Res.more{}, e) : {Nt.Turn.then(_, st => t3 => Nt.Turn.status(st, t3)) == Nt.Turn.more{} : Nt.Turn}; {==} : {Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)) == Nt.Turn.more{} : Nt.Turn}), lt)}}

# the steps of Rt.run on k bytes, up to the status
def Run.steps(k: Nat) -> Nat:
  3n+k

def Ran(+none: Bool, +n: Nat, +b: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, s => Gc.Alt({r == Nt.Res.ret{Sp.Status.word(none), s} : Nt.Res}, Gc.And({r == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, b))))

def ran.of(+none: Bool, +n: Nat, +b: Nat, +r: Nt.Res, h: Ran(none, n, b, r)) -> Says(none, Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)), n, b):
  (s, a) = h
  ran.says(none, n, b, r, s, a)

# past the steps to the code of Rt.turn: j more
def ran.past(j: Nat, +y: Rt.Layout, +none: Bool, +k: Nat, +a: Nat, +s0: Nt.State, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +b: Nat, +le: Gc.Le(Run.steps(k), b), +nx: {Nt.Wd.nil{} == Gc.Regs.next(r) : Nt.Wd}, +n: Nat, +en: {Nat.add(2n+k, j) == n : Nat},
  goes: {Ts.Turn.run(Nat.add(2n+k, j), a, k, s0, Sv.Status.funs(y, none)) == Nt.Ins.run(j, Ts.Turn.code(), [w], Hp.State.of(m, r, g), Sv.Status.funs(y, none)) : Nt.Res}) -> Ran(none, n, b, Ts.Turn.run(n, a, k, s0, Sv.Status.funs(y, none))):
  match j:
    case 0n:
      +fs = Sv.Status.funs(y, none)
      %en : Ran(none, _, b, Ts.Turn.run(_, a, k, s0, fs))
      (Hp.State.of(m, r, g), Inr{(Equal.trans(Nt.Res, Ts.Turn.run(Nat.add(2n+k, 0n), a, k, s0, fs), Nt.Ins.run(0n, Ts.Turn.code(), [w], Hp.State.of(m, r, g), fs), Nt.Res.more{}, goes, first.run(0n, y, none, w, m, r, g, new, old, nx)),
        (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Gc.Lt(2n+_, b); K.le.lt(2n+k, b, le) : Gc.Lt(Nat.add(2n+k, 0n), b)))})
    case 1n+(+p):
      +fs = Sv.Status.funs(y, none)
      %en : Ran(none, _, b, Ts.Turn.run(_, a, k, s0, fs))
      (Hp.State.of(m, r, g), Inl{Equal.trans(Nt.Res, Ts.Turn.run(Nat.add(2n+k, 1n+p), a, k, s0, fs), Nt.Ins.run(1n+p, Ts.Turn.code(), [w], Hp.State.of(m, r, g), fs), Nt.Res.ret{Sp.Status.word(none), Hp.State.of(m, r, g)}, goes, first.goes(p, y, none, w, m, r, g, new, old, nx))})

def Bytes.len(+i: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), i)

def nil.held(-m: List<&2, Nt.Wd>, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, -u: Nt.Wd, h: Gc.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, u)) -> {Nt.Wd.nil{} == u : Nt.Wd}:
  (e, _) = h
  e

def begun.nil(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -i: List<&2, Word(8n)>, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, -w: Nt.Wd, h: Ts.Begun(y, q, max, Gc.Tree.leaf{Nt.Wd.nil{}}, i, Ss.Here{m, r, g, new, old}, w)) ->
  {Nt.Wd.nil{} == Gc.Regs.next(r) : Nt.Wd}:
  (_, (_, (hz, _))) = h
  nil.held(m, new, old, Gc.Regs.next(r), hz)

def few.less(+n: Nat, +k: Nat, +b: Nat, +lt: Gc.Le(1n+n, 2n+k), +le: Gc.Le(Run.steps(k), b)) -> Gc.Lt(n, b):
  K.le.lt(n, b, K.le.trans(1n+n, 2n+k, b, lt, K.le.trans(2n+k, 3n+k, b, K.le.succ(2n+k, 2n+k, K.le.refl(2n+k)), le)))

# what the law begins gives for n steps
def ran.begun(+n: Nat, +y: Rt.Layout, +none: Bool, +q: Gc.Lim, +max: Nat, +i: List<&2, Word(8n)>, +a: Nat, +s0: Nt.State, +b: Nat, +le: Gc.Le(Run.steps(Bytes.len(i)), b), +w: Nt.Wd, h: Ss.Here, begun: Ts.Begun(y, q, max, Gc.Tree.leaf{Nt.Wd.nil{}}, i, h, w),
  goes: (@+p: Nat -> {Ts.Turn.run(Nat.add(2n+Bytes.len(i), p), a, Bytes.len(i), s0, Sv.Status.funs(y, none)) == Nt.Ins.run(p, Ts.Turn.code(), [w], Ss.Here.state(h), Sv.Status.funs(y, none)) : Nt.Res}),
  more: (@+p: Nat -> Gc.Lt(p, 2n+Bytes.len(i)) -> {Ts.Turn.run(p, a, Bytes.len(i), s0, Sv.Status.funs(y, none)) == Nt.Res.more{} : Nt.Res}), o: Gc.Alt(Gc.Le(2n+Bytes.len(i), n), Gc.Le(1n+n, 2n+Bytes.len(i)))) ->
  Ran(none, n, b, Ts.Turn.run(n, a, Bytes.len(i), s0, Sv.Status.funs(y, none))):
  match h begun o:
    case Ss.Here{+m, +r, +g, +new, +old} bg Inl{+le2}:
      +k = Bytes.len(i)
      +j = Nat.sub(n, 2n+k)
      ran.past(j, y, none, k, a, s0, w, m, r, g, new, old, b, le, begun.nil(y, q, max, i, m, r, g, new, old, w, bg), n, K.le.sub(2n+k, n, le2), goes(j))
    case Ss.Here{+m, +r, +g, +new, +old} _ Inr{+lt}:
      +k = Bytes.len(i)
      (s0, Inr{(more(n, K.le.lt(n, 2n+k, lt)), few.less(n, k, b, lt, le))})

def Began(+y: Rt.Layout, +none: Bool, +q: Gc.Lim, +max: Nat, +i: List<&2, Word(8n)>, +a: Nat, +s0: Nt.State) -> Type:
  Sigma<&1, &1, Nt.Wd, w => Sigma<&1, &1, Ss.Here, h => Sigma<&1, &1, Ts.Begun(y, q, max, Gc.Tree.leaf{Nt.Wd.nil{}}, i, h, w), u =>
    Sigma<&1, &1, (@+p: Nat -> {Ts.Turn.run(Nat.add(2n+Bytes.len(i), p), a, Bytes.len(i), s0, Sv.Status.funs(y, none)) == Nt.Ins.run(p, Ts.Turn.code(), [w], Ss.Here.state(h), Sv.Status.funs(y, none)) : Nt.Res}), v =>
      (@+p: Nat -> Gc.Lt(p, 2n+Bytes.len(i)) -> {Ts.Turn.run(p, a, Bytes.len(i), s0, Sv.Status.funs(y, none)) == Nt.Res.more{} : Nt.Res})>>>>

def ran.open(+n: Nat, +y: Rt.Layout, +none: Bool, +q: Gc.Lim, +max: Nat, +i: List<&2, Word(8n)>, +a: Nat, +s0: Nt.State, +b: Nat, +le: Gc.Le(Run.steps(Bytes.len(i)), b), began: Began(y, none, q, max, i, a, s0)) -> Ran(none, n, b, Ts.Turn.run(n, a, Bytes.len(i), s0, Sv.Status.funs(y, none))):
  (+w, (h, (begun, (goes, more)))) = began
  ran.begun(n, y, none, q, max, i, a, s0, b, le, w, h, begun, goes, more, M.le.or(2n+Bytes.len(i), n))

# The first turn
# --------------

# what the host does with the word w that Rt.alloc gives, in the state t
def Given(+n: Nat, +y: Rt.Layout, +none: Bool, +i: List<&2, Word(8n)>, +w: Nt.Wd, +t: Nt.State) -> Nt.Turn:
  Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, i), t2 => Nt.Turn.call(n, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{Bytes.len(i)}], t2, Sv.Status.funs(y, none), st => t3 => Nt.Turn.status(st, t3))))

def given.says(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +none: Bool, +q: Gc.Lim, +max: Nat, +i: List<&2, Word(8n)>, +a: Nat, +t: Nt.State, +b: Nat, +le: Gc.Le(Run.steps(Bytes.len(i)), b), e: Hp.Turned,
  +in: Hp.Input.is(y, q, max, Gc.Tree.leaf{Nt.Wd.nil{}}, i, a, e), run: Hp.Input.run(e, i, a, t)) -> Says(none, Given(n, y, none, i, Hp.Input.word(e, a), t), n, b):
  match e:
    case Hp.Turned.goes{+ws, +m, +r, +g, +new, +old}:
      +fs = Sv.Status.funs(y, none)
      +s0 = Hp.State.of(m, r, g)
      %Equal.sym(Maybe<&2, Nt.State>, Nt.State.write(t, a, i), Some{s0}, run) :
        Says(none, Nt.Turn.state(_, t2 => Nt.Turn.call(n, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{Bytes.len(i)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))), n, b)
      ran.of(none, n, b, Ts.Turn.run(n, a, Bytes.len(i), s0, fs), ran.open(n, y, none, q, max, i, a, s0, b, le, Ts.begins(y, fine, fs, linked(y, none), q, max, m, r, g, new, old, Gc.Tree.leaf{Nt.Wd.nil{}}, i, a, ws, in, {==})))
    case Hp.Turned.full{_}:
      Inr{Inl{{==}}}

# the run r of n steps ends with e, or it takes more, and n is not above the steps of a full
# collection
def Few(+n: Nat, +max: Nat, +r: Nt.Res, +e: Nt.Res) -> Data:
  Gc.Alt({r == e : Nt.Res}, Gc.And({r == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, 1n+Gc.Steps(max))))

def Alloc.run(+n: Nat, +i: List<&2, Word(8n)>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{Bytes.len(i)}], s, fs)

# with no steps, as with one or more
def zero.code(+c: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +e: Nt.Res, +max: Nat,
  o: Gc.Alt({Nt.Ins.run(0n, c, ws, s, fs) == Nt.Res.more{} : Nt.Res}, {Nt.Ins.run(1n, c, ws, s, fs) == Nt.Ins.run(0n, c, ws, s, fs) : Nt.Res}), h: Gc.Runs(0n, max, Nt.Ins.run(1n, c, ws, s, fs), e)) -> Few(0n, max, Nt.Ins.run(0n, c, ws, s, fs), e):
  match o h:
    case Inl{m} _:
      Inr{(m, {==})}
    case Inr{q} Inl{g}:
      Inl{Equal.trans(Nt.Res, Nt.Ins.run(0n, c, ws, s, fs), Nt.Ins.run(1n, c, ws, s, fs), e, Equal.sym(Nt.Res, Nt.Ins.run(1n, c, ws, s, fs), Nt.Ins.run(0n, c, ws, s, fs), q), g)}
    case Inr{q} Inr{Tuple{g, _}}:
      Inr{(Equal.trans(Nt.Res, Nt.Ins.run(0n, c, ws, s, fs), Nt.Ins.run(1n, c, ws, s, fs), Nt.Res.more{}, Equal.sym(Nt.Res, Nt.Ins.run(1n, c, ws, s, fs), Nt.Ins.run(0n, c, ws, s, fs), q), g), {==})}

def zero.any(m: Maybe<&2, Nt.Ins>, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +e: Nt.Res, +max: Nat, h: Gc.Runs(0n, max, Nt.Res.code(m, c => Nt.Ins.run(1n, c, ws, s, fs)), e)) -> Few(0n, max, Nt.Res.code(m, c => Nt.Ins.run(0n, c, ws, s, fs)), e):
  match m h:
    case Some{+c} h0:
      zero.code(c, ws, s, fs, e, max, Hp.more(0n, 1n, c, ws, s, fs), h0)
    case None{} Inl{g}:
      Inl{g}
    case None{} Inr{Tuple{g, _}}:
      Inr{(g, {==})}

def alloc.few(n: Nat, +i: List<&2, Word(8n)>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +e: Nt.Res, +max: Nat, runs: (@+p: Nat -> Gc.Runs(p, max, Alloc.run(1n+p, i, s, fs), e))) -> Few(n, max, Alloc.run(n, i, s, fs), e):
  match n:
    case 0n:
      zero.any(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}), 1n), [Nt.Wd.num{Bytes.len(i)}], s, fs, e, max, runs(0n))
    case 1n+(+p):
      runs(p)

def few.lt(+n: Nat, +k: Nat, +b: Nat, lt: Gc.Lt(n, k), le: Gc.Le(k, b)) -> Gc.Lt(n, b):
  K.le.lt(n, b, K.le.trans(1n+n, k, b, M.lt.to(n, k, lt), le))

# the call of Rt.alloc, and what follows
def alloc.says(+n: Nat, +y: Rt.Layout, +none: Bool, +i: List<&2, Word(8n)>, +s: Nt.State, +w: Nt.Wd, +t: Nt.State, +max: Nat, +b: Nat, +le: Gc.Le(1n+Gc.Steps(max), b), few: Few(n, max, Alloc.run(n, i, s, Sv.Status.funs(y, none)), Nt.Res.ret{w, t}), says: Says(none, Given(n, y, none, i, w, t), n, b)) ->
  Says(none, Nt.Turn.then(Alloc.run(n, i, s, Sv.Status.funs(y, none)), w => t => Given(n, y, none, i, w, t)), n, b):
  match few:
    case Inl{e}:
      %Equal.sym(Nt.Res, Alloc.run(n, i, s, Sv.Status.funs(y, none)), Nt.Res.ret{w, t}, e) : Says(none, Nt.Turn.then(_, w => t => Given(n, y, none, i, w, t)), n, b)
      says
    case Inr{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, Alloc.run(n, i, s, Sv.Status.funs(y, none)), Nt.Res.more{}, e) : Says(none, Nt.Turn.then(_, w => t => Given(n, y, none, i, w, t)), n, b)
      Inr{Inr{({==}, few.lt(n, 1n+Gc.Steps(max), b, lt, le))}}

# the steps that are enough for an input of k bytes
def Bound(+max: Nat, +k: Nat) -> Nat:
  Nat.add(Run.steps(k), 1n+Gc.Steps(max))

def input.says(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +none: Bool, +i: List<&2, Word(8n)>, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, h: In.Inputs(y, Sv.Status.funs(y, none), Gc.Lim.none{}, max, m, r, g, Gc.Tree.leaf{Nt.Wd.nil{}}, i)) ->
  Says(none, Nt.Turn.then(Alloc.run(n, i, Hp.State.of(m, r, g), Sv.Status.funs(y, none)), w => t => Given(n, y, none, i, w, t)), n, Bound(max, Bytes.len(i))):
  (+e, (+a, (+t, (+in, (run, runs))))) = h
  +k = Bytes.len(i)
  +b = Bound(max, k)
  +s = Hp.State.of(m, r, g)
  +w = Hp.Input.word(e, a)
  alloc.says(n, y, none, i, s, w, t, max, b, Sh.le.up(Run.steps(k), 1n+Gc.Steps(max)), alloc.few(n, i, s, Sv.Status.funs(y, none), Nt.Res.ret{w, t}, max, runs),
    given.says(n, y, fine, none, Gc.Lim.none{}, max, i, a, t, b, K.le.add(Run.steps(k), 1n+Gc.Steps(max)), e, in, run))
