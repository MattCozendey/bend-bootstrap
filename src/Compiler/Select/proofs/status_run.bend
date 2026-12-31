# selection: the module that only says a status, its runs
# ========================================================
#
# The first turn gives the input to the program (law input), Rt.run gets to the code of
# Rt.turn (law begins), and this calls the one function of the program, which says the status.
# The proof is for any layout y of the memory: with the one of a module, Bend would count up
# the numbers in the code of the runtime.

import Base
import ./layout.bend as Lm
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_start.bend as Gs
import ../../Runtime/proofs/gc_input.bend as In
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/arr_hold.bend as Ah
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
import ./run_start.bend as Rst
import ../../Runtime/program.bend as Rup
import ../../../Shared/proofs/nums.bend as Nu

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

def whole.nil(+r: List<&2, Nt.Fun>, +s: List<&2, Nt.Fun>) -> {List.append(&2, Nt.Fun, F.Prog.whole(r, Nil{}, Nil{}), s) == List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, r, s), Nil{}) : List<&2, Nt.Fun>}:
  %Equal.sym(List<&2, Nt.Fun>, List.append(&2, Nt.Fun, r, Nil{}), r, K.app.nil(Nt.Fun, r)) : {List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, _, Nil{}), s) == List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, r, s), Nil{}) : List<&2, Nt.Fun>}
  %Equal.sym(List<&2, Nt.Fun>, List.append(&2, Nt.Fun, r, Nil{}), r, K.app.nil(Nt.Fun, r)) : {List.append(&2, Nt.Fun, _, s) == List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, r, s), Nil{}) : List<&2, Nt.Fun>}
  %Equal.sym(List<&2, Nt.Fun>, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, r, s), Nil{}), List.append(&2, Nt.Fun, r, s), K.app.nil(Nt.Fun, List.append(&2, Nt.Fun, r, s))) : {List.append(&2, Nt.Fun, r, s) == _ : List<&2, Nt.Fun>}
  {==}

def funs.eq(+y: Rt.Layout, +none: Bool) -> {List.append(&2, Nt.Fun, F.Prog.funs(y, Nil{}, Nil{}), [Sv.Status.fun(none)]) == Sv.Status.funs(y, none) : List<&2, Nt.Fun>}:
  %K.heads.eq(Nt.Fun, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Sv.Status.fun(none)]), Nil{}), Sv.Status.funs(y, none), {==}) : {List.append(&2, Nt.Fun, F.Prog.funs(y, Nil{}, Nil{}), [Sv.Status.fun(none)]) == _ : List<&2, Nt.Fun>}
  %K.heads.eq(Nt.Fun, F.Prog.whole(Rt.Runtime.funs.of(y), Nil{}, Nil{}), F.Prog.funs(y, Nil{}, Nil{}), {==}) : {List.append(&2, Nt.Fun, _, [Sv.Status.fun(none)]) == List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Sv.Status.fun(none)]), Nil{}) : List<&2, Nt.Fun>}
  whole.nil(Rt.Runtime.funs.of(y), [Sv.Status.fun(none)])

def linked(+y: Rt.Layout, +none: Bool) -> Gc.Funs.in(Rt.Runtime.funs.of(y), Sv.Status.funs(y, none)):
  %funs.eq(y, none) : Gc.Funs.in(Rt.Runtime.funs.of(y), _)
  in.app(Rt.Runtime.funs.of(y), F.Prog.funs(y, Nil{}, Nil{}), [Sv.Status.fun(none)], Ln.linked(y, Nil{}, Nil{}))

def start.found(+y: Rt.Layout, +none: Bool) -> {Nt.Fun.find(Sv.Status.funs(y, none), Nt.Fn.rt{Rt.Rt.start()}) == Some{Sv.Status.fun(none)} : Maybe<&2, Nt.Fun>}:
  {==}

# The end of a run
# ----------------

# the program with the parts ps
def Prog(~memory: Rt.Layout, +ps: List<&2, Nt.Part>) -> Nt.Program:
  Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~memory), Rt.Start.pages(~memory)}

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

# the program's first function
def Found(+none: Bool, +fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.start()}) == Some{Sv.Status.fun(none)} : Maybe<&2, Nt.Fun>}

# with nil in Reg.next, the code of Rt.turn calls the first function
def first.run(+p: Nat, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +nx: {Nt.Wd.nil{} == Gc.Regs.next(r) : Nt.Wd}) ->
  {Nt.Ins.run(p, Ts.Turn.code(), [w], Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, Ts.Turn.first(), [w], Hp.State.of(m, r, g), fs) : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  Sr.run.if(p, True{}, Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), Sl.Exp.any(), Ts.Turn.first(), Ts.Turn.next(), [w], s, fs,
    Rk.test.one(Ss.Here{m, r, g, new, old}, Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), [w], Gc.Regs.next(r), True{}, reg.next(m, r, g, [w]), (%nx : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==} : {Nt.Test.run(Nt.Test.nil{}, Gc.Regs.next(r), Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>})))

def first.goes(+p: Nat, +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +nx: {Nt.Wd.nil{} == Gc.Regs.next(r) : Nt.Wd}) ->
  {Nt.Ins.run(1n+p, Ts.Turn.code(), [w], Hp.State.of(m, r, g), fs) == Nt.Res.ret{Sp.Status.word(none), Hp.State.of(m, r, g)} : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  +ret = {Nt.Ins.ret{Nt.Exp.imm{Sp.Status.word(none)}} : Nt.Ins}
  +e = {Nt.Res.ret{Sp.Status.word(none), s} : Nt.Res}
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Ts.Turn.code(), [w], s, fs), Nt.Ins.run(1n+p, Ts.Turn.first(), [w], s, fs), e, first.run(1n+p, fs, w, m, r, g, new, old, nx),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Ts.Turn.first(), [w], s, fs), Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.start()}, [w, Ts.Turn.frame()], s, fs), e, Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.start()}, [Rt.L(0n), Rt.W(Ts.Turn.frame())], [w], s, fs, [w, Ts.Turn.frame()], {==}),
      Equal.trans(Nt.Res, Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.start()}, [w, Ts.Turn.frame()], s, fs), Nt.Ins.run(p, ret, [w, Ts.Turn.frame()], s, fs), e, Rk.fn.run(p, Nt.Fn.rt{Rt.Rt.start()}, 2n, ret, [w, Ts.Turn.frame()], s, fs, found, {==}),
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
def ran.past(j: Nat, +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +k: Nat, +a: Nat, +s0: Nt.State, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +b: Nat, +le: Gc.Le(Run.steps(k), b), +nx: {Nt.Wd.nil{} == Gc.Regs.next(r) : Nt.Wd}, +n: Nat, +en: {Nat.add(2n+k, j) == n : Nat},
  goes: {Ts.Turn.run(Nat.add(2n+k, j), a, k, s0, fs) == Nt.Ins.run(j, Ts.Turn.code(), [w], Hp.State.of(m, r, g), fs) : Nt.Res}) -> Ran(none, n, b, Ts.Turn.run(n, a, k, s0, fs)):
  match j:
    case 0n:
          %en : Ran(none, _, b, Ts.Turn.run(_, a, k, s0, fs))
      (Hp.State.of(m, r, g), Inr{(Equal.trans(Nt.Res, Ts.Turn.run(Nat.add(2n+k, 0n), a, k, s0, fs), Nt.Ins.run(0n, Ts.Turn.code(), [w], Hp.State.of(m, r, g), fs), Nt.Res.more{}, goes, first.run(0n, fs, w, m, r, g, new, old, nx)),
        (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Gc.Lt(2n+_, b); K.le.lt(2n+k, b, le) : Gc.Lt(Nat.add(2n+k, 0n), b)))})
    case 1n+(+p):
          %en : Ran(none, _, b, Ts.Turn.run(_, a, k, s0, fs))
      (Hp.State.of(m, r, g), Inl{Equal.trans(Nt.Res, Ts.Turn.run(Nat.add(2n+k, 1n+p), a, k, s0, fs), Nt.Ins.run(1n+p, Ts.Turn.code(), [w], Hp.State.of(m, r, g), fs), Nt.Res.ret{Sp.Status.word(none), Hp.State.of(m, r, g)}, goes, first.goes(p, none, fs, found, w, m, r, g, new, old, nx))})

def Bytes.len(+i: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), i)

def nil.word(-m: List<&2, Nt.Wd>, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, -u: Nt.Wd, h: Gc.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, u)) -> {Nt.Wd.nil{} == u : Nt.Wd}:
  (e, _) = h
  e

def nil.held(+m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +u: Nt.Wd, h: Ah.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, u)) -> {Nt.Wd.nil{} == u : Nt.Wd}:
  nil.word(m, new, old, u, Ah.leaf(Nt.Wd.nil{}, m, new, old, u, h))

def begun.nil(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -fl: Nt.Wd, -i: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, -g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, -w: Nt.Wd, h: Ts.Begun(y, q, max, fl, Gc.Tree.leaf{Nt.Wd.nil{}}, i, Ss.Here{m, r, g, new, old}, w)) ->
  {Nt.Wd.nil{} == Gc.Regs.next(r) : Nt.Wd}:
  (_, (_, (hz, _))) = h
  nil.held(m, new, old, Gc.Regs.next(r), hz)

def few.less(+n: Nat, +k: Nat, +b: Nat, +lt: Gc.Le(1n+n, 2n+k), +le: Gc.Le(Run.steps(k), b)) -> Gc.Lt(n, b):
  K.le.lt(n, b, K.le.trans(1n+n, 2n+k, b, lt, K.le.trans(2n+k, 3n+k, b, K.le.succ(2n+k, 2n+k, K.le.refl(2n+k)), le)))

# what the law begins gives for n steps
def ran.begun(+n: Nat, +y: Rt.Layout, +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +i: List<&2, Word(8n)>, +a: Nat, +s0: Nt.State, +b: Nat, +le: Gc.Le(Run.steps(Bytes.len(i)), b), +w: Nt.Wd, h: Ss.Here, begun: Ts.Begun(y, q, max, fl, Gc.Tree.leaf{Nt.Wd.nil{}}, i, h, w),
  goes: (@+p: Nat -> {Ts.Turn.run(Nat.add(2n+Bytes.len(i), p), a, Bytes.len(i), s0, fs) == Nt.Ins.run(p, Ts.Turn.code(), [w], Ss.Here.state(h), fs) : Nt.Res}),
  more: (@+p: Nat -> Gc.Lt(p, 2n+Bytes.len(i)) -> {Ts.Turn.run(p, a, Bytes.len(i), s0, fs) == Nt.Res.more{} : Nt.Res}), o: Gc.Alt(Gc.Le(2n+Bytes.len(i), n), Gc.Le(1n+n, 2n+Bytes.len(i)))) ->
  Ran(none, n, b, Ts.Turn.run(n, a, Bytes.len(i), s0, fs)):
  match h begun o:
    case Ss.Here{+m, +r, +g, +new, +old} bg Inl{+le2}:
      +k = Bytes.len(i)
      +j = Nat.sub(n, 2n+k)
      ran.past(j, none, fs, found, k, a, s0, w, m, r, g, new, old, b, le, begun.nil(y, q, max, fl, i, m, r, g, new, old, w, bg), n, K.le.sub(2n+k, n, le2), goes(j))
    case Ss.Here{+m, +r, +g, +new, +old} _ Inr{+lt}:
      +k = Bytes.len(i)
      (s0, Inr{(more(n, K.le.lt(n, 2n+k, lt)), few.less(n, k, b, lt, le))})

def Began(+y: Rt.Layout, +none: Bool, +fs: List<&2, Nt.Fun>, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +i: List<&2, Word(8n)>, +a: Nat, +s0: Nt.State) -> Type:
  Sigma<&1, &1, Nt.Wd, w => Sigma<&1, &1, Ss.Here, h => Sigma<&1, &1, Ts.Begun(y, q, max, fl, Gc.Tree.leaf{Nt.Wd.nil{}}, i, h, w), u =>
    Sigma<&1, &1, (@+p: Nat -> {Ts.Turn.run(Nat.add(2n+Bytes.len(i), p), a, Bytes.len(i), s0, fs) == Nt.Ins.run(p, Ts.Turn.code(), [w], Ss.Here.state(h), fs) : Nt.Res}), v =>
      (@+p: Nat -> Gc.Lt(p, 2n+Bytes.len(i)) -> {Ts.Turn.run(p, a, Bytes.len(i), s0, fs) == Nt.Res.more{} : Nt.Res})>>>>

def ran.open(+n: Nat, +y: Rt.Layout, +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +i: List<&2, Word(8n)>, +a: Nat, +s0: Nt.State, +b: Nat, +le: Gc.Le(Run.steps(Bytes.len(i)), b), began: Began(y, none, fs, q, max, fl, i, a, s0)) -> Ran(none, n, b, Ts.Turn.run(n, a, Bytes.len(i), s0, fs)):
  (+w, (h, (begun, (goes, more)))) = began
  ran.begun(n, y, none, fs, found, q, max, fl, i, a, s0, b, le, w, h, begun, goes, more, M.le.or(2n+Bytes.len(i), n))

# The first turn
# --------------

# what the host does with the word w that Rt.alloc gives, in the state t
def Given(+n: Nat, +y: Rt.Layout, +none: Bool, +fs: List<&2, Nt.Fun>, +i: List<&2, Word(8n)>, +w: Nt.Wd, +t: Nt.State) -> Nt.Turn:
  Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, i), t2 => Nt.Turn.call(n, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{Bytes.len(i)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))

def given.says(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +lk: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +i: List<&2, Word(8n)>, +a: Nat, +t: Nt.State, +b: Nat, +le: Gc.Le(Run.steps(Bytes.len(i)), b), e: Hp.Turned,
  +in: Ah.Input.is(y, q, max, Gc.Tree.leaf{Nt.Wd.nil{}}, i, a, e), run: Hp.Input.run(e, i, a, t)) -> Says(none, Given(n, y, none, fs, i, Hp.Input.word(e, a), t), n, b):
  match e:
    case Hp.Turned.goes{+ws, +m, +r, +g, +new, +old}:
          +s0 = Hp.State.of(m, r, g)
      %Equal.sym(Maybe<&2, Nt.State>, Nt.State.write(t, a, i), Some{s0}, run) :
        Says(none, Nt.Turn.state(_, t2 => Nt.Turn.call(n, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{Bytes.len(i)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))), n, b)
      ran.of(none, n, b, Ts.Turn.run(n, a, Bytes.len(i), s0, fs), ran.open(n, y, none, fs, found, q, max, Nt.Mem.get(m, Nt.Flat.at()), i, a, s0, b, le, Ts.begins(y, fine, fs, lk, q, max, m, r, g, new, old, Gc.Tree.leaf{Nt.Wd.nil{}}, i, a, ws, Nt.Mem.get(m, Nt.Flat.at()), {==}, in, {==})))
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

# the call of Rt.alloc, and what follows
def alloc.says(+n: Nat, +y: Rt.Layout, +none: Bool, +fs: List<&2, Nt.Fun>, +i: List<&2, Word(8n)>, +s: Nt.State, +w: Nt.Wd, +t: Nt.State, +max: Nat, +b: Nat, +le: Gc.Le(1n+Gc.Steps(max), b), few: Few(n, max, Alloc.run(n, i, s, fs), Nt.Res.ret{w, t}), says: Says(none, Given(n, y, none, fs, i, w, t), n, b)) ->
  Says(none, Nt.Turn.then(Alloc.run(n, i, s, fs), w => t => Given(n, y, none, fs, i, w, t)), n, b):
  match few:
    case Inl{e}:
      %Equal.sym(Nt.Res, Alloc.run(n, i, s, fs), Nt.Res.ret{w, t}, e) : Says(none, Nt.Turn.then(_, w => t => Given(n, y, none, fs, i, w, t)), n, b)
      says
    case Inr{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, Alloc.run(n, i, s, fs), Nt.Res.more{}, e) : Says(none, Nt.Turn.then(_, w => t => Given(n, y, none, fs, i, w, t)), n, b)
      Inr{Inr{({==}, K.lt.le.lt(n, 1n+Gc.Steps(max), b, lt, le))}}

# the steps that are enough for an input of k bytes
def Bound(+max: Nat, +k: Nat) -> Nat:
  Nat.add(Run.steps(k), 1n+Gc.Steps(max))

def input.says(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +lk: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +i: List<&2, Word(8n)>, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, h: Ah.Inputs(y, fs, Gc.Lim.none{}, max, m, r, g, Gc.Tree.leaf{Nt.Wd.nil{}}, i)) ->
  Says(none, Nt.Turn.then(Alloc.run(n, i, Hp.State.of(m, r, g), fs), w => t => Given(n, y, none, fs, i, w, t)), n, Bound(max, Bytes.len(i))):
  (+e, (+a, (+t, (+in, (run, runs))))) = h
  +k = Bytes.len(i)
  +b = Nat.add(Run.steps(k), 1n+Gc.Steps(max))
  +s = Hp.State.of(m, r, g)
  +w = Hp.Input.word(e, a)
  alloc.says(n, y, none, fs, i, s, w, t, max, b, Sh.le.up(Run.steps(k), 1n+Gc.Steps(max)), alloc.few(n, i, s, fs, Nt.Res.ret{w, t}, max, runs),
    given.says(n, y, fine, none, fs, found, lk, Gc.Lim.none{}, max, i, a, t, b, K.le.add(Run.steps(k), 1n+Gc.Steps(max)), e, in, run))

# the heap before the first turn. The pair is made anew, so that Bend compares its halves as
# they are written: they hold large numbers
def start.live(+y: Rt.Layout, +max: Nat, +oks: List<&2, Bool>,
  h: Gc.And(Gc.Heap(y, Gc.Start.state(y, max, oks), Gc.Start.regs(y), Nil{}, Nil{}), Gc.Lim.fits(y, Gc.Lim.none{}, Gc.Start.state(y, max, oks), Gc.Start.regs(y)))) ->
  Hp.Live(y, Gc.Lim.none{}, max, Gc.Start.regs(y), Hp.Eng{Rt.Layout.pages(y), max, oks}, Nil{}, Nil{}):
  (heap, fits) = h
  (heap, (fits, {==}))

# LAW: the first turn says the status, or there is no memory, or it takes more steps
def turn.says(ok: Bool, +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +lk: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +i: List<&2, Word(8n)>, +max: Nat, +oks: List<&2, Bool>, +few: Gc.Le(Rt.Layout.pages(y), max), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), fits: {Nt.Nat.fits(Bytes.len(i)) == ok : Bool}) ->
  Says(none, Nt.Turn.sized(ok, u => Nt.Turn.then(Alloc.run(n, i, Gc.Start.state(y, max, oks), fs), w => t => Given(n, y, none, fs, i, w, t))), n, Bound(max, Bytes.len(i))):
  match ok:
    case True{}:
      +r = Gc.Start.regs(y)
      +g = {Hp.Eng{Rt.Layout.pages(y), max, oks} : Hp.Eng}
      input.says(n, y, fine, none, fs, found, lk, i, max, Nil{}, r, g, Ah.input(y, fine, fs, lk, Gc.Lim.none{}, max, Nil{}, r, g, Nil{}, Nil{}, start.live(y, max, oks, Gc.start(y, fine, max, oks, few, most, Gc.Lim.none{}, Unit{})), Rst.start.flats(y, fine, max, few),
        Gc.Tree.leaf{Nt.Wd.nil{}}, {==}, Inl{({==}, {==})}, i, fits, Unit{}))
    case False{}:
      Inr{Inl{{==}}}

# The end
# -------

# the run ends with the status, or there is no memory, or it takes more steps, and then n is
# below b
def Ended(+none: Bool, +e: Nt.End, +n: Nat, +b: Nat) -> Data:
  Gc.Alt({e == Sp.Status.end(none) : Nt.End}, Gc.Alt({e == Nt.End.memory{} : Nt.End}, Gc.And({e == Nt.End.more{} : Nt.End}, Gc.Lt(n, b))))

def turns.last(rs: List<&2, List<&2, Word(8n)>>, none: Bool, +n: Nat, +p: Nt.Program) -> {Nt.Program.turns(rs, Turn.last(none), n, p) == Sp.Status.end(none) : Nt.End}:
  match rs none:
    case Nil{} True{}:
      {==}
    case Nil{} False{}:
      {==}
    case Con{_, _} True{}:
      {==}
    case Con{_, _} False{}:
      {==}

def turns.memory(rs: List<&2, List<&2, Word(8n)>>, +n: Nat, +p: Nt.Program) -> {Nt.Program.turns(rs, Nt.Turn.memory{}, n, p) == Nt.End.memory{} : Nt.End}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def turns.more(rs: List<&2, List<&2, Word(8n)>>, +n: Nat, +p: Nt.Program) -> {Nt.Program.turns(rs, Nt.Turn.more{}, n, p) == Nt.End.more{} : Nt.End}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def turns.says(+rs: List<&2, List<&2, Word(8n)>>, +t: Nt.Turn, +none: Bool, +n: Nat, +p: Nt.Program, +b: Nat, h: Says(none, t, n, b)) -> Ended(none, Nt.Program.turns(rs, t, n, p), n, b):
  match h:
    case Inl{e}:
      Inl{(%Equal.sym(Nt.Turn, t, Turn.last(none), e) : {Nt.Program.turns(rs, _, n, p) == Sp.Status.end(none) : Nt.End}; turns.last(rs, none, n, p) : {Nt.Program.turns(rs, t, n, p) == Sp.Status.end(none) : Nt.End})}
    case Inr{Inl{e}}:
      Inr{Inl{(%Equal.sym(Nt.Turn, t, Nt.Turn.memory{}, e) : {Nt.Program.turns(rs, _, n, p) == Nt.End.memory{} : Nt.End}; turns.memory(rs, n, p) : {Nt.Program.turns(rs, t, n, p) == Nt.End.memory{} : Nt.End})}}
    case Inr{Inr{Tuple{e, lt}}}:
      Inr{Inr{((%Equal.sym(Nt.Turn, t, Nt.Turn.more{}, e) : {Nt.Program.turns(rs, _, n, p) == Nt.End.more{} : Nt.End}; turns.more(rs, n, p) : {Nt.Program.turns(rs, t, n, p) == Nt.End.more{} : Nt.End}), lt)}}

# the turn of a program and what turn.says has. The parts of the program are variables first, so
# that Bend does not compare their functions
def turn.gen(-ps: List<&2, Nt.Part>, -al: Nat, -ru: Nat, -gs: List<&2, Nt.Wd>, -k: Nat, +n: Nat, +i: List<&2, Word(8n)>, +s: Nt.State) ->
  {Nt.Program.turn(n, Nt.Program{ps, al, ru, gs, k}, i, s) == Nt.Turn.sized(Nt.Nat.fits(Bytes.len(i)), u => Nt.Turn.then(Gc.Fn.run(n, Nt.Fn.rt{al}, [Nt.Wd.num{Bytes.len(i)}], s, Nt.Parts.funs(ps)), w => t =>
    Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, i), t2 => Nt.Turn.call(n, ru, [Nt.Wd.adr{a}, Nt.Wd.num{Bytes.len(i)}], t2, Nt.Parts.funs(ps), st => t3 => Nt.Turn.status(st, t3)))))) : Nt.Turn}:
  {==}

def turn.prog(~memory: Rt.Layout, +n: Nat, +y: Rt.Layout, +none: Bool, +ps: List<&2, Nt.Part>, +i: List<&2, Word(8n)>, +s: Nt.State) ->
  {Nt.Program.turn(n, Prog(~memory, ps), i, s) == Nt.Turn.sized(Nt.Nat.fits(Bytes.len(i)), u => Nt.Turn.then(Alloc.run(n, i, s, Nt.Parts.funs(ps)), w => t => Given(n, y, none, Nt.Parts.funs(ps), i, w, t))) : Nt.Turn}:
  turn.gen(ps, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~memory), Rt.Start.pages(~memory), n, i, s)

def run.gen(+p: Nt.Program, +n: Nat, +rs: List<&2, List<&2, Word(8n)>>, +t: Nt.Turn, +none: Bool, +b: Nat, h: Says(none, t, n, b)) -> Ended(none, Nt.Program.run.if(True{}, u => Nt.Program.turns(rs, t, n, p)), n, b):
  turns.says(rs, t, none, n, p, b, h)

def run.says(~memory: Rt.Layout, ok: Bool, +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +none: Bool, +ps: List<&2, Nt.Part>, +found: Found(none, Nt.Parts.funs(ps)), +lk: Gc.Funs.in(Rt.Runtime.funs.of(y), Nt.Parts.funs(ps)), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>, +gs: List<&2, Nt.Wd>, +pages: Nat, +eg: {gs == Gc.Regs.words(Gc.Start.regs(y)) : List<&2, Nt.Wd>}, +ep: {pages == Rt.Layout.pages(y) : Nat},
  +few: {Nat.is_le(pages, max) == ok : Bool}, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most()))) ->
  Ended(none, Nt.Program.run.if(ok, u => Nt.Program.turns(rs, Nt.Program.turn(n, Prog(~memory, ps), i, Nt.State{Nil{}, gs, pages, max, oks}), n, Prog(~memory, ps))), n, Bound(max, Bytes.len(i))):
  match ok:
    case True{}:
      +p = Prog(~memory, ps)
      +b = Bound(max, Bytes.len(i))
      +few2 = {(%ep : Gc.Le(_, max); few) : Gc.Le(Rt.Layout.pages(y), max)}
      run.gen(p, n, rs, Nt.Program.turn(n, p, i, Nt.State{Nil{}, gs, pages, max, oks}), none, b,
        (%Equal.sym(List<&2, Nt.Wd>, gs, Gc.Regs.words(Gc.Start.regs(y)), eg) : Says(none, Nt.Program.turn(n, p, i, Nt.State{Nil{}, _, pages, max, oks}), n, b);
         %Equal.sym(Nat, pages, Rt.Layout.pages(y), ep) : Says(none, Nt.Program.turn(n, p, i, Nt.State{Nil{}, Gc.Regs.words(Gc.Start.regs(y)), _, max, oks}), n, b);
         says.eq(none, Nt.Program.turn(n, p, i, Gc.Start.state(y, max, oks)), Nt.Turn.sized(Nt.Nat.fits(Bytes.len(i)), u => Nt.Turn.then(Alloc.run(n, i, Gc.Start.state(y, max, oks), Nt.Parts.funs(ps)), w => t => Given(n, y, none, Nt.Parts.funs(ps), i, w, t))), n, b,
           turn.prog(~memory, n, y, none, ps, i, Gc.Start.state(y, max, oks)), turn.says(Nt.Nat.fits(Bytes.len(i)), n, y, fine, none, Nt.Parts.funs(ps), found, lk, i, max, oks, few2, most, {==})) : Says(none, Nt.Program.turn(n, p, i, Nt.State{Nil{}, gs, pages, max, oks}), n, b)))
    case False{}:
      Inr{Inl{{==}}}

def ended.eq(-none: Bool, -e: Nt.End, -f: Nt.End, -n: Nat, -b: Nat, q: {e == f : Nt.End}, h: Ended(none, f, n, b)) -> Ended(none, e, n, b):
  %Equal.sym(Nt.End, e, f, q) : Ended(none, _, n, b)
  h

# a run of the program p, whose parts are known
def prog.gen(+p: Nt.Program, -ps: List<&2, Nt.Part>, -al: Nat, -ru: Nat, +gs: List<&2, Nt.Wd>, +k: Nat, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>, +e: {p == Nt.Program{ps, al, ru, gs, k} : Nt.Program}) ->
  {Nt.Program.run(n, p, i, rs, max, oks) == Nt.Program.run.if(Nat.is_le(k, max), u => Nt.Program.turns(rs, Nt.Program.turn(n, p, i, Nt.State{Nil{}, gs, k, max, oks}), n, p)) : Nt.End}:
  %Equal.sym(Nt.Program, p, Nt.Program{ps, al, ru, gs, k}, e) : {Nt.Program.run(n, _, i, rs, max, oks) == Nt.Program.run.if(Nat.is_le(k, max), u => Nt.Program.turns(rs, Nt.Program.turn(n, _, i, Nt.State{Nil{}, gs, k, max, oks}), n, _)) : Nt.End}
  {==}

def prog.run(~memory: Rt.Layout, +n: Nat, +ps: List<&2, Nt.Part>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>) ->
  {Nt.Program.run(n, Prog(~memory, ps), i, rs, max, oks) ==
    Nt.Program.run.if(Nat.is_le(Rt.Start.pages(~memory), max), u => Nt.Program.turns(rs, Nt.Program.turn(n, Prog(~memory, ps), i, Nt.State{Nil{}, Rup.Start.regs(~memory), Rt.Start.pages(~memory), max, oks}), n, Prog(~memory, ps))) : Nt.End}:
  prog.gen(Prog(~memory, ps), ps, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~memory), Rt.Start.pages(~memory), n, i, rs, max, oks, {==})

# LAW: how the program with the layout y ends
def ends.of(~memory: Rt.Layout, +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +none: Bool, +ps: List<&2, Nt.Part>, +found: Found(none, Nt.Parts.funs(ps)), +lk: Gc.Funs.in(Rt.Runtime.funs.of(y), Nt.Parts.funs(ps)), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>, +eg: {Rup.Start.regs(~memory) == Gc.Regs.words(Gc.Start.regs(y)) : List<&2, Nt.Wd>}, +ep: {Rt.Start.pages(~memory) == Rt.Layout.pages(y) : Nat},
  +most: Gc.Le(max, U32.to_nat(Gc.Pages.most()))) -> Ended(none, Nt.Program.run(n, Prog(~memory, ps), i, rs, max, oks), n, Bound(max, Bytes.len(i))):
  ended.eq(none, Nt.Program.run(n, Prog(~memory, ps), i, rs, max, oks),
    Nt.Program.run.if(Nat.is_le(Rt.Start.pages(~memory), max), u => Nt.Program.turns(rs, Nt.Program.turn(n, Prog(~memory, ps), i, Nt.State{Nil{}, Rup.Start.regs(~memory), Rt.Start.pages(~memory), max, oks}), n, Prog(~memory, ps))), n, Bound(max, Bytes.len(i)),
    prog.run(~memory, n, ps, i, rs, max, oks), run.says(~memory, Nat.is_le(Rt.Start.pages(~memory), max), n, y, fine, none, ps, found, lk, i, rs, max, oks, Rup.Start.regs(~memory), Rt.Start.pages(~memory), eg, ep, {==}, most))

# the parts of the program
def Parts(+y: Rt.Layout, +none: Bool) -> List<&2, Nt.Part>:
  [Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Sv.Status.fun(none)])}]

def parts.one(+h: Nt.Home, +fs: List<&2, Nt.Fun>) -> {List.append(&2, Nt.Fun, fs, Nil{}) == Nt.Parts.funs([Nt.Part{h, fs}]) : List<&2, Nt.Fun>}:
  {==}

def parts.eq(+y: Rt.Layout, +none: Bool) -> {Nt.Parts.funs(Parts(y, none)) == Sv.Status.funs(y, none) : List<&2, Nt.Fun>}:
  %K.heads.eq(Nt.Part, [Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Sv.Status.fun(none)])}], Parts(y, none), {==}) : {Nt.Parts.funs(_) == Sv.Status.funs(y, none) : List<&2, Nt.Fun>}
  %parts.one(Nt.Home.rt{}, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Sv.Status.fun(none)])) : {_ == Sv.Status.funs(y, none) : List<&2, Nt.Fun>}
  K.heads.eq(Nt.Fun, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Sv.Status.fun(none)]), Nil{}), Sv.Status.funs(y, none), {==})

def parts.found(+y: Rt.Layout, +none: Bool) -> Found(none, Nt.Parts.funs(Parts(y, none))):
  %Equal.sym(List<&2, Nt.Fun>, Nt.Parts.funs(Parts(y, none)), Sv.Status.funs(y, none), parts.eq(y, none)) : Found(none, _)
  start.found(y, none)

def parts.linked(+y: Rt.Layout, +none: Bool) -> Gc.Funs.in(Rt.Runtime.funs.of(y), Nt.Parts.funs(Parts(y, none))):
  %Equal.sym(List<&2, Nt.Fun>, Nt.Parts.funs(Parts(y, none)), Sv.Status.funs(y, none), parts.eq(y, none)) : Gc.Funs.in(Rt.Runtime.funs.of(y), _)
  linked(y, none)

def source.is(~memory: Rt.Layout, +rs: List<&2, Nt.Fun>, +ss: List<&2, Nt.Fun>) -> {Rup.Source.program(~memory, Rup.Source{rs, ss, Nil{}}) == Prog(~memory, [Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}]) : Nt.Program}:
  {==}

# the same, with the program as it is written: so Bend does not unfold it for the layout of a
# module
def ends.text(~memory: Rt.Layout, +n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +none: Bool, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>, +eg: {Rup.Start.regs(~memory) == Gc.Regs.words(Gc.Start.regs(y)) : List<&2, Nt.Wd>}, +ep: {Rt.Start.pages(~memory) == Rt.Layout.pages(y) : Nat},
  +most: Gc.Le(max, U32.to_nat(Gc.Pages.most()))) -> Ended(none, Nt.Program.run(n, Rup.Source.program(~memory, Rup.Source{Rt.Runtime.funs.of(y), [Sv.Status.fun(none)], Nil{}}), i, rs, max, oks), n, Bound(max, Bytes.len(i))):
  ended.eq(none, Nt.Program.run(n, Rup.Source.program(~memory, Rup.Source{Rt.Runtime.funs.of(y), [Sv.Status.fun(none)], Nil{}}), i, rs, max, oks), Nt.Program.run(n, Prog(~memory, Parts(y, none)), i, rs, max, oks), n, Bound(max, Bytes.len(i)),
    Equal.cong(Nt.Program, Nt.End, p => Nt.Program.run(n, p, i, rs, max, oks), Rup.Source.program(~memory, Rup.Source{Rt.Runtime.funs.of(y), [Sv.Status.fun(none)], Nil{}}), Prog(~memory, Parts(y, none)),
      (%K.heads.eq(Nt.Part, [Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Sv.Status.fun(none)])}], Parts(y, none), {==}) : {Rup.Source.program(~memory, Rup.Source{Rt.Runtime.funs.of(y), [Sv.Status.fun(none)], Nil{}}) == Prog(~memory, _) : Nt.Program}; source.is(~memory, Rt.Runtime.funs.of(y), [Sv.Status.fun(none)]))), ends.of(~memory, n, y, fine, none, Parts(y, none), parts.found(y, none), parts.linked(y, none), i, rs, max, oks, eg, ep, most))

# The laws
# --------

def ends.main(~memory: Unit -> Lm.Memory, +n: Nat, +none: Bool, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>, +few: Sp.Pages.fit(max)) ->
  Ended(none, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Status.source(~Lm.Memory.layout(memory(Unit{})), none)), i, rs, max, oks), n, Bound(max, Bytes.len(i))):
  %Equal.sym(Rup.Source, Sp.Status.source(~Lm.Memory.layout(memory(Unit{})), none), Rup.Source{Rt.Runtime.funs.of(Lm.Memory.layout(memory(Unit{}))), [Sv.Status.fun(none)], Nil{}}, Sv.status.eq.at(~Lm.Memory.layout(memory(Unit{})), Lm.Memory.layout(memory(Unit{})), {==}, none)) : Ended(none, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), _), i, rs, max, oks), n, Bound(max, Bytes.len(i)))
  ends.text(~Lm.Memory.layout(memory(Unit{})), n, Lm.Memory.layout(memory(Unit{})), Lm.Memory.fine(memory(Unit{})), none, i, rs, max, oks, St.regs.main(~Lm.Memory.layout(memory(Unit{}))), {==},
    (%Equal.sym(Nat, U32.to_nat(Gc.Pages.most()), Nu.n65536(), St.pages.most()) : Gc.Le(max, _); few : Gc.Le(max, U32.to_nat(Gc.Pages.most()))))

def only.of(-none: Bool, -e: Nt.End, -n: Nat, -b: Nat, h: Ended(none, e, n, b)) -> {e == Sp.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End} | {e == Nt.End.more{} : Nt.End}:
  match h:
    case Inl{q}:
      Inl{q}
    case Inr{Inl{q}}:
      Inr{Inl{q}}
    case Inr{Inr{Tuple{q, _}}}:
      Inr{Inr{q}}

def Sp.a_status_ends_only_so(memory, none, i, rs, n, max, few, oks):
  only.of(none, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Status.source(~Lm.Memory.layout(memory(Unit{})), none)), i, rs, max, oks), n, Bound(max, Bytes.len(i)), ends.main(~memory, n, none, i, rs, max, oks, few))

# with enough steps it does not take more
def not.below(-G: Data, +n: Nat, lt: Gc.Lt(n, n)) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_eq(n, n), True{}, Equal.sym(Bool, Nat.is_eq(n, n), False{}, K.lt.ne(n, n, lt)), K.eq.refl(n)))

def done.of(-none: Bool, -e: Nt.End, +n: Nat, +b: Nat, h: Ended(none, e, n, b), le: Gc.Le(b, n)) -> {e == Sp.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End}:
  match h:
    case Inl{q}:
      Inl{q}
    case Inr{Inl{q}}:
      Inr{q}
    case Inr{Inr{Tuple{_, lt}}}:
      Inr{not.below({e == Nt.End.memory{} : Nt.End}, n, K.lt.le.lt(n, b, n, lt, le))}

# more pages, more steps
def bound.le(+a: Nat, +c: Nat, +k: Nat, le: Gc.Le(a, c)) -> Gc.Le(Bound(a, k), Bound(c, k)):
  +x = Nat.mul(a, Nt.Page.words())
  +z = Nat.mul(c, Nt.Page.words())
  K.le.mono(Run.steps(k), 1n+Gc.Steps(a), 1n+Gc.Steps(c), K.le.mono(Nu.n65(), Nat.double(Nat.double(x)), Nat.double(Nat.double(z)), Ft.le.double(Nat.double(x), Nat.double(z), Ft.le.double(x, z, L.le.mul(a, c, Nt.Page.words(), le)))))

def done.pages(~memory: Unit -> Lm.Memory, +none: Bool, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +few: Sp.Pages.fit(max), +oks: List<&2, Bool>) ->
  {Nt.Program.run(Bound(U32.to_nat(Gc.Pages.most()), Bytes.len(i)), Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Status.source(~Lm.Memory.layout(memory(Unit{})), none)), i, rs, max, oks) == Sp.Status.end(none) : Nt.End} |
    {Nt.Program.run(Bound(U32.to_nat(Gc.Pages.most()), Bytes.len(i)), Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Status.source(~Lm.Memory.layout(memory(Unit{})), none)), i, rs, max, oks) == Nt.End.memory{} : Nt.End}:
  +n = Bound(U32.to_nat(Gc.Pages.most()), Bytes.len(i))
  done.of(none, Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Sp.Status.source(~Lm.Memory.layout(memory(Unit{})), none)), i, rs, max, oks), n, Bound(max, Bytes.len(i)), ends.main(~memory, n, none, i, rs, max, oks, few),
    bound.le(max, U32.to_nat(Gc.Pages.most()), Bytes.len(i), (%Equal.sym(Nat, U32.to_nat(Gc.Pages.most()), Nu.n65536(), St.pages.most()) : Gc.Le(max, _); few : Gc.Le(max, U32.to_nat(Gc.Pages.most())))))

def Sp.a_status_ends(memory, none, i, rs):
  (Bound(U32.to_nat(Gc.Pages.most()), Bytes.len(i)), +max => +few => +oks => done.pages(~memory, none, i, rs, max, few, oks))
