# selection: the module that only says a status, its runs
# ========================================================
#
# The first turn gives the input to the program (law input), Rt.run gets to the code of
# Rt.turn (law begins), and this calls the one function of the program, which says the status.
# The proof is for any layout y of the memory: with the one of a module, Bend would count up
# the numbers in the code of the runtime.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_start.bend as Gs
import ../../Runtime/proofs/gc_input.bend as In
import ../../../Shared/proofs/lin.bend as L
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
import ./status_valid.bend as Sv
import ./start.bend as St
import ./run_start.bend as Rst
import ../../Runtime/program.bend as Rup
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/shared.bend as Sd
import ./terms.bend as Te

# The functions
# -------------

# the functions ds are found among more functions still
def in.app(ds: List<&2, Nt.Fun>, +as: List<&2, Nt.Fun>, +bs: List<&2, Nt.Fun>, h: Gc.Funs.in(ds, as)) -> Gc.Funs.in(ds, List.append(&2, Nt.Fun, as, bs)):
  match ds h:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +rest} Tuple{e, t}:
      -t1 = Nt.Fun.find(List.append(&2, Nt.Fun, as, bs), f)
      ((%Equal.sym(Maybe<&2, Nt.Fun>, t1, Maybe.or(&2, Nt.Fun, Nt.Fun.find(as, f), Nt.Fun.find(bs, f)), F.fun.app(as, bs, f)) : {_ == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>};
        %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(as, f), Some{Nt.Fun{f, n, c}}, e) : {Maybe.or(&2, Nt.Fun, _, Nt.Fun.find(bs, f)) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}; {==}
        : {t1 == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}), in.app(rest, as, bs, t))

# The end of a run
# ----------------

# the program with the parts ps
def Prog(+ps: List<&2, Nt.Part>) -> Nt.Program:
  Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(), Rt.Start.pages()}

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

# the program's first function
def Found(+none: Bool, +fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.start()}) == Some{Sv.Status.fun(none)} : Maybe<&2, Nt.Fun>}

# with nil in Reg.next, the code of Rt.turn calls the first function
def first.run(+p: Nat, +y: Rt.Layout, +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +lk: Gc.in.of(y, fs), +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +nx: {Nt.Wd.nil{} == Gc.Regs.next(r) : Nt.Wd}) ->
  {Nt.Ins.run(p, Ts.Turn.code(), [w], Hp.State.of(m, r, g), fs) == Nt.Ins.run(p, Ts.Turn.first(), [w], Hp.State.of(m, r, g), fs) : Nt.Res}:
  +t1 = Rt.Reg(Nt.Reg.next())
  +s = Hp.State.of(m, r, g)
  Sr.run.if(p, True{}, Nt.Test.nil{}, t1, Sl.Exp.any(), Ts.Turn.first(), Ts.Turn.next(), [w], s, fs,
    Rk.test.one(Ss.Here{m, r, g, new, old}, Nt.Test.nil{}, t1, [w], Gc.Regs.next(r), True{}, {\{Gc.Regs: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @r2: Gc.Regs -> {Nt.State.exp(Hp.State.of(m, r2, g), t1, [w]) == Some{Gc.Regs.next(r2)} : Maybe<&2, Nt.Wd>}}(r), (%nx : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==} : {Nt.Test.run(Nt.Test.nil{}, Gc.Regs.next(r), Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>})))

# the steps of Rt.run on k bytes, up to the status
def Run.steps(k: Nat) -> Nat:
  3n+k

def Ran(+none: Bool, +n: Nat, +b: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, s => Gc.Alt({r == Nt.Res.ret{Sp.Status.word(none), s} : Nt.Res}, Gc.And({r == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, b))))

def ran.of(+none: Bool, +n: Nat, +b: Nat, +r: Nt.Res, h: Ran(none, n, b, r)) -> Says(none, Nt.Turn.then(r, st => t3 => Nt.Turn.status(st, t3)), n, b):
  (s, a) = h
  match a:
    case Inl{e}:
      Inl{(%Equal.sym(Nt.Res, r, Nt.Res.ret{Sp.Status.word(none), s}, e) : {Nt.Turn.then(_, st2 => t32 => Nt.Turn.status(st2, t32)) == Turn.last(none) : Nt.Turn}; By.bool(none, none2 => {Nt.Turn.status(Sp.Status.word(none2), s) == Turn.last(none2) : Nt.Turn}, {==}, {==}) : {Nt.Turn.then(r, st2 => t32 => Nt.Turn.status(st2, t32)) == Turn.last(none) : Nt.Turn})}
    case Inr{Tuple{e, lt}}:
      Inr{Inr{((%Equal.sym(Nt.Res, r, Nt.Res.more{}, e) : {Nt.Turn.then(_, st2 => t32 => Nt.Turn.status(st2, t32)) == Nt.Turn.more{} : Nt.Turn}; {==} : {Nt.Turn.then(r, st2 => t32 => Nt.Turn.status(st2, t32)) == Nt.Turn.more{} : Nt.Turn}), lt)}}

# past the steps to the code of Rt.turn: j more
def ran.past(j: Nat, +y: Rt.Layout, +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +lk: Gc.in.of(y, fs), +k: Nat, +a: Nat, +s0: Nt.State, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +b: Nat, +le: Gc.Le(Run.steps(k), b), +nx: {Nt.Wd.nil{} == Gc.Regs.next(r) : Nt.Wd}, +n: Nat, +en: {Nat.add(2n+k, j) == n : Nat},
  goes: {Ts.Turn.run(Nat.add(2n+k, j), a, k, s0, fs) == Nt.Ins.run(j, Ts.Turn.code(), [w], Hp.State.of(m, r, g), fs) : Nt.Res}) -> Ran(none, n, b, Ts.Turn.run(n, a, k, s0, fs)):
  match j:
    case 0n:
          %en : Ran(none, _, b, Ts.Turn.run(_, a, k, s0, fs))
      (Hp.State.of(m, r, g), Inr{(Equal.trans(Nt.Res, Ts.Turn.run(Nat.add(2n+k, 0n), a, k, s0, fs), Nt.Ins.run(0n, Ts.Turn.code(), [w], Hp.State.of(m, r, g), fs), Nt.Res.more{}, goes, first.run(0n, y, none, fs, found, lk, w, m, r, g, new, old, nx)),
        (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Gc.Lt(2n+_, b); K.le.lt(2n+k, b, le) : Gc.Lt(Nat.add(2n+k, 0n), b)))})
    case 1n+(+p):
          +t3 = Hp.State.of(m, r, g)
          +t2 = Sp.Status.word(none)
          %en : Ran(none, _, b, Ts.Turn.run(_, a, k, s0, fs))
      (t3, Inl{Equal.trans(Nt.Res, Ts.Turn.run(Nat.add(2n+k, 1n+p), a, k, s0, fs), Nt.Ins.run(1n+p, Ts.Turn.code(), [w], t3, fs), Nt.Res.ret{t2, t3}, goes, (+s = t3; -t1 = Nt.Ins.run(1n+p, Ts.Turn.code(), [w], s, fs); +ret = {Nt.Ins.ret{Nt.Exp.imm{t2}} : Nt.Ins}; +e = {Nt.Res.ret{t2, s} : Nt.Res}; (%Sr.run.ret(p, Nt.Exp.imm{t2}, [w, Ts.Turn.frame()], s, fs, t2, {==}) : {t1 == _ : Nt.Res}; %Sr.fn.run(p, Nt.Fn.rt{Rt.Rt.start()}, 2n, ret, [w, Ts.Turn.frame()], s, fs, found, {==}) : {t1 == _ : Nt.Res}; %Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.start()}, [Rt.L(0n), Rt.W(Ts.Turn.frame())], [w], s, fs, [w, Ts.Turn.frame()], {==}) : {t1 == _ : Nt.Res}; first.run(1n+p, y, none, fs, found, lk, w, m, r, g, new, old, nx))))})

# what the law begins gives for n steps
def ran.begun(+n: Nat, +y: Rt.Layout, +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +lk: Gc.in.of(y, fs), +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +i: List<&2, Word(8n)>, +a: Nat, +s0: Nt.State, +b: Nat, +le: Gc.Le(Run.steps(Sd.Name.len(i)), b), +w: Nt.Wd, h: Ss.Here, begun: Ts.Begun(y, q, max, fl, Gc.Tree.leaf{Nt.Wd.nil{}}, i, h, w),
  goes: (@+p: Nat -> {Ts.Turn.run(Nat.add(2n+Sd.Name.len(i), p), a, Sd.Name.len(i), s0, fs) == Nt.Ins.run(p, Ts.Turn.code(), [w], Ss.Here.state(h), fs) : Nt.Res}),
  more: (@+p: Nat -> Gc.Lt(p, 2n+Sd.Name.len(i)) -> {Ts.Turn.run(p, a, Sd.Name.len(i), s0, fs) == Nt.Res.more{} : Nt.Res}), o: Gc.Alt(Gc.Le(2n+Sd.Name.len(i), n), Gc.Le(1n+n, 2n+Sd.Name.len(i)))) ->
  Ran(none, n, b, Ts.Turn.run(n, a, Sd.Name.len(i), s0, fs)):
  match h begun o:
    case Ss.Here{+m, +r, +g, +new, +old} bg Inl{+le2}:
      +k = Sd.Name.len(i)
      +j = Nat.sub(n, 2n+k)
      ran.past(j, y, none, fs, found, lk, k, a, s0, w, m, r, g, new, old, b, le, {\{Tuple: _ => \{Tuple: _ => \{Tuple: hz => _ => {\{Tuple: e => _ => e; \{}} : @h2: Gc.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, Gc.Regs.next(r)) -> {Nt.Wd.nil{} == Gc.Regs.next(r) : Nt.Wd}}(Ah.leaf(Nt.Wd.nil{}, m, new, old, Gc.Regs.next(r), hz)); \{}}; \{}}; \{}} : @h3: Ts.Begun(y, q, max, fl, Gc.Tree.leaf{Nt.Wd.nil{}}, i, Ss.Here{m, r, g, new, old}, w) -> {Nt.Wd.nil{} == Gc.Regs.next(r) : Nt.Wd}}(bg), n, K.le.sub(2n+k, n, le2), goes(j))
    case Ss.Here{_, _, _, _, _} _ Inr{+lt}:
      +k = Sd.Name.len(i)
      (s0, Inr{(more(n, K.le.lt(n, 2n+k, lt)), K.le.lt(n, b, K.le.trans(1n+n, 2n+k, b, lt, K.le.trans(2n+k, 3n+k, b, K.le.succ(2n+k, 2n+k, K.le.refl(2n+k)), le))))})

def Began(+y: Rt.Layout, +none: Bool, +fs: List<&2, Nt.Fun>, +q: Gc.Lim, +max: Nat, +fl: Nt.Wd, +i: List<&2, Word(8n)>, +a: Nat, +s0: Nt.State) -> Type:
  Sigma<&1, &1, Nt.Wd, w => Sigma<&1, &1, Ss.Here, h => Sigma<&1, &1, Ts.Begun(y, q, max, fl, Gc.Tree.leaf{Nt.Wd.nil{}}, i, h, w), u =>
    Sigma<&1, &1, (@+p: Nat -> {Ts.Turn.run(Nat.add(2n+Sd.Name.len(i), p), a, Sd.Name.len(i), s0, fs) == Nt.Ins.run(p, Ts.Turn.code(), [w], Ss.Here.state(h), fs) : Nt.Res}), v =>
      (@+p: Nat -> Gc.Lt(p, 2n+Sd.Name.len(i)) -> {Ts.Turn.run(p, a, Sd.Name.len(i), s0, fs) == Nt.Res.more{} : Nt.Res})>>>>

# The first turn
# --------------

# what the host does with the word w that Rt.alloc gives, in the state t
def Given(+n: Nat, +y: Rt.Layout, +none: Bool, +fs: List<&2, Nt.Fun>, +i: List<&2, Word(8n)>, +w: Nt.Wd, +t: Nt.State) -> Nt.Turn:
  Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, i), t2 => Nt.Turn.call(n, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{Sd.Name.len(i)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))))

def given.says(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +lk: Gc.in.of(y, fs), +q: Gc.Lim, +max: Nat, +i: List<&2, Word(8n)>, +a: Nat, +t: Nt.State, +b: Nat, +le: Gc.Le(Run.steps(Sd.Name.len(i)), b), e: Hp.Turned,
  +in: Ah.Input.is(y, q, max, Gc.Tree.leaf{Nt.Wd.nil{}}, i, a, e), run: Hp.Input.run(e, i, a, t)) -> Says(none, Given(n, y, none, fs, i, Hp.Input.word(e, a), t), n, b):
  match e:
    case Hp.Turned.goes{+ws, +m, +r, +g, +new, +old}:
          +s0 = Hp.State.of(m, r, g)
      %Equal.sym(Maybe<&2, Nt.State>, Nt.State.write(t, a, i), Some{s0}, run) :
        Says(none, Nt.Turn.state(_, t2 => Nt.Turn.call(n, Rt.Rt.run(), [Nt.Wd.adr{a}, Nt.Wd.num{Sd.Name.len(i)}], t2, fs, st => t3 => Nt.Turn.status(st, t3))), n, b)
      ran.of(none, n, b, Ts.Turn.run(n, a, Sd.Name.len(i), s0, fs), {\{Tuple: w => \{Tuple: h => \{Tuple: begun => \{Tuple: goes => more => ran.begun(n, y, none, fs, found, lk, q, max, Nt.Mem.get(m, Nt.Flat.at()), i, a, s0, b, le, w, h, begun, goes, more, M.le.or(2n+Sd.Name.len(i), n)); \{}}; \{}}; \{}}; \{}} : @began2: Began(y, none, fs, q, max, Nt.Mem.get(m, Nt.Flat.at()), i, a, s0) -> Ran(none, n, b, Ts.Turn.run(n, a, Sd.Name.len(i), s0, fs))}(Ts.begins(y, fine, fs, lk, q, max, m, r, g, new, old, Gc.Tree.leaf{Nt.Wd.nil{}}, i, a, ws, Nt.Mem.get(m, Nt.Flat.at()), {==}, in, {==})))
    case Hp.Turned.full{_}:
      Inr{Inl{{==}}}

# the run r of n steps ends with e, or it takes more, and n is not above the steps of a full
# collection
def Few(+n: Nat, +max: Nat, +r: Nt.Res, +e: Nt.Res) -> Data:
  Gc.Alt({r == e : Nt.Res}, Gc.And({r == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, 1n+Gc.Steps(max))))

def Alloc.run(+n: Nat, +i: List<&2, Word(8n)>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{Sd.Name.len(i)}], s, fs)

def zero.any(m: Maybe<&2, Nt.Ins>, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +e: Nt.Res, +max: Nat, h: Gc.Runs(0n, max, Nt.Res.code(m, c => Nt.Ins.run(1n, c, ws, s, fs)), e)) -> Few(0n, max, Nt.Res.code(m, c => Nt.Ins.run(0n, c, ws, s, fs)), e):
  match m h:
    case Some{+c} h0:
      -t2 = Nt.Ins.run(1n, c, ws, s, fs)
      -t1 = Nt.Ins.run(0n, c, ws, s, fs)
      {\{Inl: m2 => _ => Inr{(m2, {==})}; \{Inr: q => \{Inl: g2 => Inl{Equal.trans(Nt.Res, t1, t2, e, Equal.sym(Nt.Res, t2, t1, q), g2)}; \{Inr: \{Tuple: g2 => _ => Inr{(Equal.trans(Nt.Res, t1, t2, Nt.Res.more{}, Equal.sym(Nt.Res, t2, t1, q), g2), {==})}; \{}}; \{}}}; \{}}} : @o2: Gc.Alt({t1 == Nt.Res.more{} : Nt.Res}, {t2 == t1 : Nt.Res}) -> @h2: Gc.Runs(0n, max, t2, e) -> Few(0n, max, t1, e)}(Hp.more(0n, 1n, c, ws, s, fs), h0)
    case None{} Inl{_}:
      h
    case None{} Inr{Tuple{g, _}}:
      Inr{(g, {==})}

# the call of Rt.alloc, and what follows
def alloc.says(+n: Nat, +y: Rt.Layout, +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +lk: Gc.in.of(y, fs), +i: List<&2, Word(8n)>, +s: Nt.State, +w: Nt.Wd, +t: Nt.State, +max: Nat, +b: Nat, +le: Gc.Le(1n+Gc.Steps(max), b), few: Few(n, max, Alloc.run(n, i, s, fs), Nt.Res.ret{w, t}), says: Says(none, Given(n, y, none, fs, i, w, t), n, b)) ->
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

def input.says(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +none: Bool, +fs: List<&2, Nt.Fun>, +found: Found(none, fs), +lk: Gc.in.of(y, fs), +i: List<&2, Word(8n)>, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, h: Ah.Inputs(y, fs, Gc.Lim.none{}, max, m, r, g, Gc.Tree.leaf{Nt.Wd.nil{}}, i)) ->
  Says(none, Nt.Turn.then(Alloc.run(n, i, Hp.State.of(m, r, g), fs), w => t => Given(n, y, none, fs, i, w, t)), n, Bound(max, Sd.Name.len(i))):
  (+e, (+a, (+t, (+in, (run, runs))))) = h
  +k = Sd.Name.len(i)
  +b = Nat.add(Run.steps(k), 1n+Gc.Steps(max))
  +s = Hp.State.of(m, r, g)
  +w = Hp.Input.word(e, a)
  alloc.says(n, y, none, fs, found, lk, i, s, w, t, max, b, L.le.up(Run.steps(k), 1n+Gc.Steps(max)), {\{Zero: zero.any(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}), 1n), [Nt.Wd.num{Sd.Name.len(i)}], s, fs, Nt.Res.ret{w, t}, max, runs(0n)); \{Succ: p => runs(p); \{}}} : @n2: Nat -> Few(n2, max, Alloc.run(n2, i, s, fs), Nt.Res.ret{w, t})}(n),
    given.says(n, y, fine, none, fs, found, lk, Gc.Lim.none{}, max, i, a, t, b, K.le.add(Run.steps(k), 1n+Gc.Steps(max)), e, in, run))

# the heap before the first turn. The pair is made anew, so that Bend compares its halves as
# they are written: they hold large numbers
def start.live(+y: Rt.Layout, +max: Nat, +oks: List<&2, Bool>,
  h: Gc.And(Gc.Heap(y, Gc.Start.state(y, max, oks), Gc.Start.regs(y), Nil{}, Nil{}), Gc.Lim.fits(y, Gc.Lim.none{}, Gc.Start.state(y, max, oks), Gc.Start.regs(y)))) ->
  Hp.Live(y, Gc.Lim.none{}, max, Gc.Start.regs(y), Hp.Eng{Rt.Layout.pages(y), max, oks}, Nil{}, Nil{}):
  (heap, fits) = h
  (heap, (fits, {==}))

# The end
# -------

# the run ends with the status, or there is no memory, or it takes more steps, and then n is
# below b
def Ended(+none: Bool, +e: Nt.End, +n: Nat, +b: Nat) -> Data:
  Gc.Alt({e == Sp.Status.end(none) : Nt.End}, Gc.Alt({e == Nt.End.memory{} : Nt.End}, Gc.And({e == Nt.End.more{} : Nt.End}, Gc.Lt(n, b))))

def run.gen(+p: Nt.Program, +n: Nat, +rs: List<&2, List<&2, Word(8n)>>, +t: Nt.Turn, +none: Bool, +b: Nat, h: Says(none, t, n, b)) -> Ended(none, Nt.Program.run.if(True{}, u => Nt.Program.turns(rs, t, n, p)), n, b):
  match h:
    case Inl{e}:
      Inl{(%Equal.sym(Nt.Turn, t, Turn.last(none), e) : {Nt.Program.turns(rs, _, n, p) == Sp.Status.end(none) : Nt.End}; {\{Nil: \{True: {==}; \{False: {==}; \{}}}; \{Con: _ => _ => \{True: {==}; \{False: {==}; \{}}}; \{}}} : @rs2: List<&2, List<&2, Word(8n)>> -> @none2: Bool -> {Nt.Program.turns(rs2, Turn.last(none2), n, p) == Sp.Status.end(none2) : Nt.End}}(rs, none) : {Nt.Program.turns(rs, t, n, p) == Sp.Status.end(none) : Nt.End})}
    case Inr{Inl{e}}:
      Inr{Inl{(%Equal.sym(Nt.Turn, t, Nt.Turn.memory{}, e) : {Nt.Program.turns(rs, _, n, p) == Nt.End.memory{} : Nt.End}; {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @rs3: List<&2, List<&2, Word(8n)>> -> {Nt.Program.turns(rs3, Nt.Turn.memory{}, n, p) == Nt.End.memory{} : Nt.End}}(rs) : {Nt.Program.turns(rs, t, n, p) == Nt.End.memory{} : Nt.End})}}
    case Inr{Inr{Tuple{e, lt}}}:
      Inr{Inr{((%Equal.sym(Nt.Turn, t, Nt.Turn.more{}, e) : {Nt.Program.turns(rs, _, n, p) == Nt.End.more{} : Nt.End}; {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @rs4: List<&2, List<&2, Word(8n)>> -> {Nt.Program.turns(rs4, Nt.Turn.more{}, n, p) == Nt.End.more{} : Nt.End}}(rs) : {Nt.Program.turns(rs, t, n, p) == Nt.End.more{} : Nt.End}), lt)}}

def ended.eq(-none: Bool, -e: Nt.End, -f: Nt.End, -n: Nat, -b: Nat, q: {e == f : Nt.End}, h: Ended(none, f, n, b)) -> Ended(none, e, n, b):
  %Equal.sym(Nt.End, e, f, q) : Ended(none, _, n, b)
  h

# LAW: how the program with the layout y ends
def ends.of(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +none: Bool, +ps: List<&2, Nt.Part>, +found: Found(none, Nt.Parts.funs(ps)), +lk: Gc.Funs.in(Rt.Runtime.funs.of(y), Nt.Parts.funs(ps)), +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>, +eg: {Rup.Start.regs() == Gc.Regs.words(Gc.Start.regs(y)) : List<&2, Nt.Wd>}, +ep: {Rt.Start.pages() == Rt.Layout.pages(y) : Nat},
  +most: Gc.le.most(max)) -> Ended(none, Nt.Program.run(n, Prog(ps), i, rs, max, oks), n, Bound(max, Sd.Name.len(i))):
  -t5 = Gc.Start.state(y, max, oks)
  +t4 = Te.State.regs(max, oks)
  +t3 = Nt.Parts.funs(ps)
  -t1 = Nt.Program.turns(rs, Nt.Program.turn(n, Prog(ps), i, t4), n, Prog(ps))
  ended.eq(none, Nt.Program.run(n, Prog(ps), i, rs, max, oks),
    Nt.Program.run.if(Te.is_le.of3(max), u => t1), n, Bound(max, Sd.Name.len(i)),
    (%Equal.sym(Nt.Program, Prog(ps), Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(), Rt.Start.pages()}, {==}) : {Nt.Program.run(n, _, i, rs, max, oks) == Nt.Program.run.if(Te.is_le.of3(max), u => Nt.Program.turns(rs, Nt.Program.turn(n, _, i, t4), n, _)) : Nt.End}; {==}), By.bool.of(Te.is_le.of3(max), ok => Ended(none, Nt.Program.run.if(ok, u3 => t1), n, Bound(max, Sd.Name.len(i))), +few => (+p = Prog(ps); +b = Bound(max, Sd.Name.len(i)); +few2 = {(%ep : Gc.Le(_, max); few) : Gc.Le(Rt.Layout.pages(y), max)}; run.gen(p, n, rs, Nt.Program.turn(n, p, i, t4), none, b, (%Equal.sym(List<&2, Nt.Wd>, Rup.Start.regs(), Gc.Regs.words(Gc.Start.regs(y)), eg) : Says(none, Nt.Program.turn(n, p, i, Nt.State{Nil{}, _, Rt.Start.pages(), max, oks}), n, b); %Equal.sym(Nat, Rt.Start.pages(), Rt.Layout.pages(y), ep) : Says(none, Nt.Program.turn(n, p, i, Nt.State{Nil{}, Gc.Regs.words(Gc.Start.regs(y)), _, max, oks}), n, b); (%Equal.sym(Nt.Turn, Nt.Program.turn(n, p, i, t5), Nt.Turn.sized(Nt.Nat.fits(Sd.Name.len(i)), u3 => Nt.Turn.then(Alloc.run(n, i, t5, t3), w => t => Given(n, y, none, t3, i, w, t))), {==}) : Says(none, _, n, b); By.bool.of(Nt.Nat.fits(Sd.Name.len(i)), ok2 => Says(none, Nt.Turn.sized(ok2, u2 => Nt.Turn.then(Alloc.run(n, i, t5, t3), w2 => t2 => Given(n, y, none, t3, i, w2, t2))), n, Bound(max, Sd.Name.len(i))), fits => (+r = Gc.Start.regs(y); +g = {Hp.Eng{Rt.Layout.pages(y), max, oks} : Hp.Eng}; input.says(n, y, fine, none, t3, found, lk, i, max, Nil{}, r, g, Ah.input(y, fine, t3, lk, Gc.Lim.none{}, max, Nil{}, r, g, Nil{}, Nil{}, start.live(y, max, oks, Gc.start(y, fine, max, oks, few2, most, Gc.Lim.none{}, Unit{})), Rst.start.flats(y, fine, max, few2), Gc.Tree.leaf{Nt.Wd.nil{}}, {==}, Inl{({==}, {==})}, i, fits, Unit{}))), fits => Inr{Inl{{==}}})) : Says(none, Nt.Program.turn(n, p, i, t4), n, b)))), few => Inr{Inl{{==}}}))

# the parts of the program
def Parts(+y: Rt.Layout, +none: Bool) -> List<&2, Nt.Part>:
  [Nt.Part{Nt.Home.rt{}, Sv.append.fun(y, none)}]

def parts.eq(+y: Rt.Layout, +none: Bool) -> {Nt.Parts.funs(Parts(y, none)) == Sv.Status.funs(y, none) : List<&2, Nt.Fun>}:
  +t2 = Sv.Status.funs(y, none)
  +t1 = Sv.append.fun(y, none)
  %K.heads.eq(Nt.Part, [Nt.Part{Nt.Home.rt{}, t1}], Parts(y, none), {==}) : {Nt.Parts.funs(_) == t2 : List<&2, Nt.Fun>}
  %{{==} : {List.append(&2, Nt.Fun, t1, Nil{}) == Nt.Parts.funs([Nt.Part{Nt.Home.rt{}, t1}]) : List<&2, Nt.Fun>}} : {_ == t2 : List<&2, Nt.Fun>}
  K.heads.eq(Nt.Fun, List.append(&2, Nt.Fun, t1, Nil{}), t2, {==})

# The laws
# --------

def ends.main(+n: Nat, +none: Bool, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>, +few: Sp.Pages.fit(max)) ->
  Ended(none, Nt.Program.run(n, Rup.Source.program(Sp.Status.source(none)), i, rs, max, oks), n, Bound(max, Sd.Name.len(i))):
  +t2 = Sv.Status.fun(none)
  -t3 = Rup.Source.program(Rup.Source{Te.of.main(), [t2], Nil{}})
  +t1 = Rt.Layout.main()
  +t6 = Parts(t1, none)
  +t5 = Sv.Status.funs(t1, none)
  +t4 = F.Prog.funs(t1, Nil{}, Nil{})
  +y = t1
  %Equal.sym(Rup.Source, Sp.Status.source(none), Rup.Source{Te.of.main(), [t2], Nil{}}, Sv.status.eq(none)) : Ended(none, Nt.Program.run(n, Rup.Source.program(_), i, rs, max, oks), n, Bound(max, Sd.Name.len(i)))
  ended.eq(none, Nt.Program.run(n, t3, i, rs, max, oks), Nt.Program.run(n, Prog(t6), i, rs, max, oks), n, Bound(max, Sd.Name.len(i)), Equal.cong(Nt.Program, Nt.End, p => Nt.Program.run(n, p, i, rs, max, oks), t3, Prog(t6), (%K.heads.eq(Nt.Part, [Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, Te.of.main(), [t2])}], t6, {==}) : {t3 == Prog(_) : Nt.Program}; {==})), ends.of(n, t1, K.p2.fst(Gc.Layout.fine(t1), Gc.Le(Gc.Need.fixed(t1), U32.to_nat(1050000)), Gc.layout()), none, t6, (%Equal.sym(List<&2, Nt.Fun>, Nt.Parts.funs(t6), t5, parts.eq(t1, none)) : Found(none, _); {==}), (%Equal.sym(List<&2, Nt.Fun>, Nt.Parts.funs(t6), t5, parts.eq(t1, none)) : Gc.Funs.in(Te.of.main(), _); %{(%K.heads.eq(Nt.Fun, List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Te.of.main(), [t2]), Nil{}), t5, {==}) : {List.append(&2, Nt.Fun, t4, [t2]) == _ : List<&2, Nt.Fun>}; %K.heads.eq(Nt.Fun, F.Prog.whole(Te.of.main(), Nil{}, Nil{}), t4, {==}) : {List.append(&2, Nt.Fun, _, [t2]) == List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Te.of.main(), [t2]), Nil{}) : List<&2, Nt.Fun>}; (-t1 = List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, Te.of.main(), [t2]), Nil{}); %Equal.sym(List<&2, Nt.Fun>, List.append(&2, Nt.Fun, Te.of.main(), Nil{}), Te.of.main(), K.app.nil(Nt.Fun, Te.of.main())) : {List.append(&2, Nt.Fun, List.append(&2, Nt.Fun, _, Nil{}), [t2]) == t1 : List<&2, Nt.Fun>}; %Equal.sym(List<&2, Nt.Fun>, List.append(&2, Nt.Fun, Te.of.main(), Nil{}), Te.of.main(), K.app.nil(Nt.Fun, Te.of.main())) : {List.append(&2, Nt.Fun, _, [t2]) == t1 : List<&2, Nt.Fun>}; %Equal.sym(List<&2, Nt.Fun>, t1, List.append(&2, Nt.Fun, Te.of.main(), [t2]), K.app.nil(Nt.Fun, List.append(&2, Nt.Fun, Te.of.main(), [t2]))) : {List.append(&2, Nt.Fun, Te.of.main(), [t2]) == _ : List<&2, Nt.Fun>}; {==})) : {List.append(&2, Nt.Fun, t4, [t2]) == t5 : List<&2, Nt.Fun>}} : Gc.Funs.in(Te.of.main(), _); in.app(Te.of.main(), t4, [t2], Ln.linked(t1, Nil{}, Nil{}))), i, rs, max, oks, St.regs.main(), {==}, (%Equal.sym(Nat, U32.to_nat(Gc.Pages.most()), 65536n, St.pages.most()) : Gc.Le(max, _); few : Gc.le.most(max))))

def only.of(-none: Bool, -e: Nt.End, -n: Nat, -b: Nat, h: Ended(none, e, n, b)) -> {e == Sp.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End} | {e == Nt.End.more{} : Nt.End}:
  match h:
    case Inl{_}:
      h
    case Inr{Inl{_}}:
      h
    case Inr{Inr{Tuple{q, _}}}:
      Inr{Inr{q}}

def Sp.a_status_ends_only_so(none, i, rs, n, max, few, oks):
  only.of(none, Nt.Program.run(n, Rup.Source.program(Sp.Status.source(none)), i, rs, max, oks), n, Bound(max, Sd.Name.len(i)), ends.main(n, none, i, rs, max, oks, few))

def done.of(-none: Bool, -e: Nt.End, +n: Nat, +b: Nat, h: Ended(none, e, n, b), le: Gc.Le(b, n)) -> {e == Sp.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End}:
  match h:
    case Inl{_}:
      h
    case Inr{Inl{q}}:
      Inr{q}
    case Inr{Inr{Tuple{_, lt}}}:
      Inr{K.ff({e == Nt.End.memory{} : Nt.End}, (%K.lt.ne(n, n, K.lt.le.lt(n, b, n, lt, le)) : {_ == True{} : Bool}; K.eq.refl(n)))}

def done.pages(+none: Bool, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +few: Sp.Pages.fit(max), +oks: List<&2, Bool>) ->
  {Nt.Program.run(Bound(U32.to_nat(Gc.Pages.most()), Sd.Name.len(i)), Rup.Source.program(Sp.Status.source(none)), i, rs, max, oks) == Sp.Status.end(none) : Nt.End} |
    {Nt.Program.run(Bound(U32.to_nat(Gc.Pages.most()), Sd.Name.len(i)), Rup.Source.program(Sp.Status.source(none)), i, rs, max, oks) == Nt.End.memory{} : Nt.End}:
  +t1 = Gc.Pages.most()
  +n = Bound(U32.to_nat(t1), Sd.Name.len(i))
  done.of(none, Nt.Program.run(n, Rup.Source.program(Sp.Status.source(none)), i, rs, max, oks), n, Bound(max, Sd.Name.len(i)), ends.main(n, none, i, rs, max, oks, few),
    (+x = Nat.mul(max, Nt.Page.words()); +z = Nat.mul(U32.to_nat(t1), Nt.Page.words()); K.le.mono(Run.steps(Sd.Name.len(i)), 1n+Gc.Steps(max), 1n+Gc.Steps(U32.to_nat(t1)), K.le.mono(65n, Nat.double(Nat.double(x)), Nat.double(Nat.double(z)), Ft.le.double(Nat.double(x), Nat.double(z), Ft.le.double(x, z, L.le.mul(max, U32.to_nat(t1), Nt.Page.words(), (%Equal.sym(Nat, U32.to_nat(t1), 65536n, St.pages.most()) : Gc.Le(max, _); few : Gc.le.most(max)))))))))

def Sp.a_status_ends(none, i, rs):
  (Bound(U32.to_nat(Gc.Pages.most()), Sd.Name.len(i)), max => few => oks => done.pages(none, i, rs, max, few, oks))
