# roles: the end of a row, in a helper
# =====================================
#
# Ins.go of ../worker.bend: the counts of the step are 0, and the call that did not come to its end goes on, or Fun.next.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Sm
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tn
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Pr
import ../names.bend as Nm
import ../codec.bend as Cd
import ../slots.bend as Ss
import ../commands.bend as Cm
import ../main.bend as Ma
import ../cut.bend as Cu
import ../worker.bend as Wk
import ./field_spec.bend as Fs
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_number.bend as Nu
import ./row_bytes.bend as Rb
import ./talk_held.bend as H
import ./talk_slots.bend as Ts
import ./mark.bend as Mk
import ./state.bend as Sa
import ./work_row_spec.bend as W
import ./commands_held.bend as Hd
import ./commands_evict.bend as Ev
import ./help_state.bend as Cs
import ./help_slot.bend as Sl2
import ./help_block.bend as Bk
import ./help_handle.bend as Hh
import ./help_known.bend as Kn
import ../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../Pair/partner.bend as Pa
import ./slots_free.bend as Fe
import ./says_row.bend as Sr
import ./queue_spec.bend as Q
import ./queue_laws.bend as Ql
import ./commands_kids.bend as Kd
import ./help_read.bend as Rd
import ./help_loop.bend as Lo
import ./help_commands.bend as Co
import ./help_evict.bend as Et
import ./help_queue.bend as Hq
import ./names_spec.bend as Ns
import ./read_words.bend as Rw
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh

# A word that no command reads
# ----------------------------

def words.busy(run: List<&2, H.Call>, +m: T.Mem(), +n: T.Mem(), +a: {Nt.Mem.get(n, 32n) == Nt.Mem.get(m, 32n) : Nt.Wd}, +b: {Nt.Mem.get(n, 33n) == Nt.Mem.get(m, 33n) : Nt.Wd}, h: H.Busy.has(run, m)) -> H.Busy.has(run, n):
  match run h:
    case Nil{} e: Equal.trans(Nt.Wd, Nt.Mem.get(n, 33n), Nt.Mem.get(m, 33n), Nt.Wd.num{0n}, b, e)
    case Con{H.Call{U32{+w}, _}, Nil{}} Tuple{e, f}: (Equal.trans(Nt.Wd, Nt.Mem.get(n, 33n), Nt.Mem.get(m, 33n), Nt.Wd.num{1n}, b, e), Equal.trans(Nt.Wd, Nt.Mem.get(n, 32n), Nt.Mem.get(m, 32n), Nt.Wd.u32{w}, a, f))
    case Con{H.Call{U32{_}, _}, Con{_, _}} e: e

def words.last(qs: H.Nexts(), +m: T.Mem(), +n: T.Mem(), +a: {Nt.Mem.get(n, 37n) == Nt.Mem.get(m, 37n) : Nt.Wd}, h: H.Last.has(qs, m)) -> H.Last.has(qs, n):
  match qs h:
    case Nil{} _: Unit{}
    case Con{+q, +rest} e: Equal.trans(Nt.Wd, Nt.Mem.get(n, 37n), Nt.Mem.get(m, 37n), Nt.Wd.num{H.Nexts.last(Con{q, rest}, 0n)}, a, e)

def words.has(t: Pr.Talk, +cs: Cs.Cuts(), +run: List<&2, H.Call>, +qs: H.Nexts(), +ss: H.Seens(), +m: T.Mem(), +n: T.Mem(), +e2: {Nt.Mem.get(n, 32n) == Nt.Mem.get(m, 32n) : Nt.Wd}, +e3: {Nt.Mem.get(n, 33n) == Nt.Mem.get(m, 33n) : Nt.Wd}, +e6: {Nt.Mem.get(n, 36n) == Nt.Mem.get(m, 36n) : Nt.Wd}, +e7: {Nt.Mem.get(n, 37n) == Nt.Mem.get(m, 37n) : Nt.Wd},
  h: H.Worker.has(t, cs, run, Nil{}, qs, ss, m)) -> H.Worker.has(t, cs, run, Nil{}, qs, ss, n):
  match t h:
    case Pr.Talk{_, _, _, _, _, _, _, _} Tuple{got, Tuple{names, Tuple{Tuple{busy, Tuple{first, last}}, more}}}:
      (got, (names, ((words.busy(run, m, n, e2, e3, busy), (Equal.trans(Nt.Wd, Nt.Mem.get(n, 36n), Nt.Mem.get(m, 36n), Nt.Wd.num{H.Nexts.first(qs)}, e6, first), words.last(qs, m, n, e7, last))), more)))

# b is Done.at, Turns.at or Base.at
def Count.at(+b: Nat) -> Data:
  Gc.And(Gc.And(Gc.Le(31n, b), Gc.Le(1n+b, 40n)), Gc.And(Gc.And({Nat.is_eq(b, 32n) == False{} : Bool}, {Nat.is_eq(b, 33n) == False{} : Bool}), Gc.And(Gc.And({Nat.is_eq(b, 36n) == False{} : Bool}, {Nat.is_eq(b, 37n) == False{} : Bool}), Gc.And({Nat.is_eq(b, 38n) == False{} : Bool}, {Nat.is_eq(31n, b) == False{} : Bool}))))

# FACT: such a word can change
def put.loop(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs), +b: Nat, +w: Nt.Wd, d: Count.at(b)) -> Lo.Loop(s, p, Lo.D{r, h, Nt.Wds.set(m, b, w), new, old, ss, xs}, t, run, c, qs):
  match d:
    case Tuple{Tuple{+lo, +hi}, Tuple{Tuple{+n2, +n3}, Tuple{Tuple{+n6, +n7}, Tuple{+n8, +n1}}}}:
      +n = {Nt.Wds.set(m, b, w) : T.Mem()}
      +a = Lo.S.a(s)
      +x = {Lo.Env(s, r, m, new, old, ss) : Cs.Env}
      +f = {Co.loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l) : Lo.Fine(s, r)}
      +fine = {Lo.fine.env(s, r, m, new, old, ss, f) : Cs.Env.fine(x)}
      +inv = {Co.loop.inv(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l) : Cs.Inv(x, Cs.Now{h, m, new, old, ss, xs})}
      +ok = {Sl2.inv.mem(x, h, m, new, old, ss, xs, inv) : Cs.Mem.ok(x, m, new, old, ss, xs)}
      +live = {Sl2.inv.live(x, h, m, new, old, ss, xs, inv) : Cs.Live(x, h, new, old)}
      +ba = {K.le.trans(1n+b, 40n, a, hi, Lo.fine.low(s, r, f)) : Gc.Le(1n+b, a)}
      +top = {K.le.trans(1n+b, a, Cs.E.top(x), ba, Kd.past.low(a, Lo.S.c(s), Cs.E.top(x), K.le.refl(Cs.E.top(x)))) : Gc.Le(1n+b, Cs.E.top(x))}
      +keep = {Ts.quiet(m, new, old, Cs.E.top(x), b, w, K.le.trans(4n, 31n, b, {==}, lo), top, Cs.live.low(x, fine, h, new, old, live)) : Ah.Keeps(m, new, old, n, new, old)}
      +ac = {K.le.trans(1n+b, a, Nat.add(a, Lo.S.c(s)), ba, K.le.add(a, Lo.S.c(s))) : Gc.Le(1n+b, Nat.add(a, Lo.S.c(s)))}
      Hq.again.at(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, r, f, Sl2.inv.up(x, h, m, new, old, ss, xs, inv), live, n, t, Co.loop.talk(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), run, c, qs, Co.loop.kept(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), Hq.roots.next(Lo.S.b(s), c, r, m, new, old, Co.loop.roots(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)), ss, xs,
        (%Cs.fine.count(x, fine) : H.Table(ss, xs, n, new, old, a, _); Ts.table.set(ss, xs, m, new, old, a, Lo.S.c(s), b, w, (n1, (Inl{ba}, Inl{ac})), keep, Hq.ok.table(x, m, new, old, ss, xs, ok))),
        words.has(t, Lo.S.cs(s), run, qs, ss, m, n, Me.get.other(m, b, 32n, w, n2), Me.get.other(m, b, 33n, w, n3), Me.get.other(m, b, 36n, w, n6), Me.get.other(m, b, 37n, w, n7), Co.loop.has(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l)), keep,
        (Kd.words.past(31n, m, b, w, 0n, lo), (Me.get.other(m, b, 38n, w, n8), Ev.words.set(Hq.J(s), m, b, w, Lo.S.e(s), K.le.trans(1n+b, a, Lo.S.e(s), ba, Cs.past.a(x, fine))))))

# What goes on
# ------------

# Reg.next is nil from here on
def St2(+s: Lo.Sta, +r: Gc.Regs, +h: Nat, +m: T.Mem()) -> Nt.State:
  R.St(m, Hp.Regs.at(Hp.Regs.keep(r, Nt.Wd.nil{}), h), Lo.S.g(s))

def Counts(+m: T.Mem()) -> Data:
  Gc.And({Nt.Mem.get(m, Wk.Done.at()) == Nt.Wd.num{0n} : Nt.Wd}, {Nt.Mem.get(m, Wk.Turns.at()) == Nt.Wd.num{0n} : Nt.Wd})

# a stop with a cell goes on. e: the run of the function for it, with f steps
def Resumed(+s: Lo.Sta, +c: Sa.Stop, +f: Nat, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +e: Nt.Res) -> Data:
  Gc.And(Counts(m), Gc.And({Nt.Mem.get(m, Wk.Base.at()) == Nt.Wd.adr{h} : Nt.Wd}, Hp.Ex(Nt.Wd, w => Gc.And(Ah.Holds(Sa.Stop.tree(Lo.S.b(s), c), m, new, old, w),
    {e == Gc.Fn.run(f, Nt.Fn.rt{Wk.Code.resume(Lo.S.b(s), Sa.Stop.words(c))}, [w], St2(s, r, h, m), Lo.S.gs(s)) : Nt.Res}))))

# e is the run of the function that goes on, with f steps
def Begins(+s: Lo.Sta, d: Lo.Dyn, c: Sa.Stop, +f: Nat, +e: Nt.Res) -> Data:
  match d c:
    case Lo.D{+r, +h, +m, _, _, _, _} Sa.Stop.none{}: Gc.And(Counts(m), {e == Gc.Fn.run(f, Nt.Fn.rt{Wk.Code.next(Lo.S.b(s))}, Nil{}, St2(s, r, h, m), Lo.S.gs(s)) : Nt.Res})
    case Lo.D{+r, +h, +m, +new, +old, _, _} Sa.Stop.next{}: Resumed(s, Sa.Stop.next{}, f, r, h, m, new, old, e)
    case Lo.D{+r, +h, +m, +new, +old, _, _} Sa.Stop.refused{}: Resumed(s, Sa.Stop.refused{}, f, r, h, m, new, old, e)
    case Lo.D{+r, +h, +m, +new, +old, _, _} Sa.Stop.at{+d1}: Resumed(s, Sa.Stop.at{d1}, f, r, h, m, new, old, e)

# WHAT A ROW COMES TO: the step gives up, or a function goes on with f steps
def End(+s: Lo.Sta, +p: Lo.Par, +u: Pr.Talk, +f: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Hp.Ex(Nt.State, st => {e == Nt.Res.ret{Nt.Status.none(), st} : Nt.Res}),
    Hp.Ex(Lo.Dyn, d => Hp.Ex(List<&2, H.Call>, run => Hp.Ex(Sa.Stop, c => Hp.Ex(H.Nexts(), qs => Gc.And(Lo.Loop(s, p, d, u, run, c, qs), Gc.And(Lo.D.room(d, 0n), Begins(s, d, c, f, e))))))))

def next.exp(+m: T.Mem(), r: Gc.Regs, +h: Nat, +g: Hp.Eng, +ls: T.Mem()) -> {Nt.State.exp(R.St(m, Hp.Regs.at(r, h), g), Rt.Reg(Nt.Reg.next()), ls) == Some{Mk.Regs.next(r)} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}: {==}

def Leaf.word(z: Gc.Tree) -> Nt.Wd:
  match z:
    case Gc.Tree.leaf{w}: w
    case _: Nt.Wd.nil{}

def part.is(+k: Nt.Wd, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +v: Nt.Wd, h: Gc.Alt(Ah.Holds(Gc.Tree.leaf{k}, m, new, old, v), Gc.And({Nt.Cell.frame{} == Nt.Cell.frame{} : Nt.Cell}, {Gc.Tree.leaf{k} == Gc.Tree.leaf{v} : Gc.Tree}))) -> {v == k : Nt.Wd}:
  match h:
    case Inl{+h}: Rw.leaf.is(k, m, new, old, v, h)
    case Inr{Tuple{_, e}}: Equal.cong(Gc.Tree, Nt.Wd, z => Leaf.word(z), Gc.Tree.leaf{v}, Gc.Tree.leaf{k}, Equal.sym(Gc.Tree, Gc.Tree.leaf{k}, Gc.Tree.leaf{v}, e))

def loaded.is(+l: Maybe<&2, Nt.Wd>, +k: Nt.Wd, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), h: Ah.Loaded(l, Nt.Cell.frame{}, Gc.Tree.leaf{k}, m, new, old)) -> {l == Some{k} : Maybe<&2, Nt.Wd>}:
  match h:
    case Tuple{+v, Tuple{+e, part}}: (%part.is(k, m, new, old, v, part) : {l == Some{_} : Maybe<&2, Nt.Wd>}; e)

# the first word of the cell w
def hdr.load(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Cs.Spots(), +old: Cs.Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +k: Nt.Wd, +zs: Gc.Tree, +w: Nt.Wd, +holds: Ah.Holds(Sa.Kept.tree(k, zs), m, new, old, w)) ->
  {Nt.Mem.load(m, Hp.Eng.pages(g), w, 0n) == Some{k} : Maybe<&2, Nt.Wd>}:
  +ks = {Gc.Tree.con{Gc.Tree.leaf{k}, zs} : Gc.Tree}
  loaded.is(Nt.Mem.load(m, Hp.Eng.pages(g), w, 0n), k, m, new, old, Ah.load(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.frame{}, False{}, ks, w, Sh.solid(Sm.Here{m, r, g, new, old}, Nt.Cell.frame{}, {==}, False{}, ks, w, holds), 0n, Gc.Tree.leaf{k}, {==}))

def nil.no(+w: Nt.Wd, d: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}))) -> {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match d:
    case Tuple{+a, Tuple{+u, +e}}: (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, e) : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})

def forty(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs)) -> Gc.Le(40n, Lo.S.end(s)):
  +f = {Co.loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l) : Lo.Fine(s, r)}
  +x = {Lo.Env(s, r, m, new, old, ss) : Cs.Env}
  +fine = {Lo.fine.env(s, r, m, new, old, ss, f) : Cs.Env.fine(x)}
  K.le.trans(40n, Lo.S.a(s), Lo.S.end(s), Lo.fine.low(s, r, f), Kd.past.low(Lo.S.a(s), Lo.S.c(s), Lo.S.end(s), Bk.place.end(Lo.S.a(s), Lo.S.c(s), Lo.S.end(s), Lo.S.g(s), Cs.fine.place(x, fine))))

# the words that Ins.go writes
def M1(+m: T.Mem()) -> T.Mem():
  Nt.Wds.set(m, 34n, Nt.Wd.num{0n})
def M2(+m: T.Mem()) -> T.Mem():
  Nt.Wds.set(M1(m), 35n, Nt.Wd.num{0n})
def M3(+m: T.Mem(), +h: Nat) -> T.Mem():
  Nt.Wds.set(M2(m), 39n, Nt.Wd.adr{h})

def loop.two(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs)) -> Lo.Loop(s, p, Lo.D{r, h, M2(m), new, old, ss, xs}, t, run, c, qs):
  put.loop(s, p, r, h, M1(m), new, old, ss, xs, t, run, c, qs, put.loop(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, 34n, Nt.Wd.num{0n}, (({==}, {==}), (({==}, {==}), (({==}, {==}), ({==}, {==}))))), 35n, Nt.Wd.num{0n}, (({==}, {==}), (({==}, {==}), (({==}, {==}), ({==}, {==})))))

def loop.three(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs)) -> Lo.Loop(s, p, Lo.D{r, h, M3(m, h), new, old, ss, xs}, t, run, c, qs):
  put.loop(s, p, r, h, M2(m), new, old, ss, xs, t, run, c, qs, loop.two(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), 39n, Nt.Wd.adr{h}, (({==}, {==}), (({==}, {==}), (({==}, {==}), ({==}, {==})))))

# the code after the two counts, with w at the local 4
def Rest(+b: Nat) -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Rt.L(4n), Rt.Go(Wk.Code.next(b), []), Wk.Base.set(Nt.Ins.goto{Nt.Exp.load{Rt.L(4n), 0n}, [Rt.L(4n)]}))

def stored(+s: Lo.Sta, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +b: Nat, +w: Nt.Wd, +ep: {Lo.S.end(s) == Nat.mul(Hp.Eng.pages(Lo.S.g(s)), Nt.Page.words()) : Nat}, +le: Gc.Le(1n+b, Lo.S.end(s)), +two: Gc.Le(2n, b)) -> {Nt.State.store(St2(s, r, h, m), b, w) == Some{St2(s, r, h, Nt.Wds.set(m, b, w))} : Maybe<&2, Nt.State>}:
  O.store(m, Hp.Regs.at(Hp.Regs.keep(r, Nt.Wd.nil{}), h), Lo.S.g(s), Lo.S.end(s), b, w, ep, le, two)

def go.does(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs), +a1: Nt.Wd, +a2: Nt.Wd, +a3: Nt.Wd, +q: Nat, +z: Nt.Res, k: Do.Does(Rest(Lo.S.b(s)), q, [Nt.Wd.adr{Lo.S.e(s)}, a1, a2, a3, Mk.Regs.next(r)], St2(s, r, h, M2(m)), Lo.S.gs(s), z)) ->
  Do.Does(Wk.Ins.go(Lo.S.b(s), 4n), q, [Nt.Wd.adr{Lo.S.e(s)}, a1, a2, a3], R.St(m, Hp.Regs.at(r, h), Lo.S.g(s)), Lo.S.gs(s), z):
  +x = {Lo.Env(s, r, m, new, old, ss) : Cs.Env}
  +g = Lo.S.g(s)
  +ep = {Hh.ends.pages(x, Lo.fine.env(s, r, m, new, old, ss, Co.loop.fine(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l))) : {Lo.S.end(s) == Nat.mul(Hp.Eng.pages(Lo.S.g(s)), Nt.Page.words()) : Nat}}
  +end = {forty(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l) : Gc.Le(40n, Lo.S.end(s))}
  +ls = {[Nt.Wd.adr{Lo.S.e(s)}, a1, a2, a3, Mk.Regs.next(r)] : T.Mem()}
  +zero = {Nt.Wd.num{0n} : Nt.Wd}
  (Mk.Regs.next(r), (next.exp(m, r, h, g, [Nt.Wd.adr{Lo.S.e(s)}, a1, a2, a3]), (Nt.Wd.nil{}, ({==},
    (%Equal.sym(Nt.State, Nt.State.set(R.St(m, Hp.Regs.at(r, h), g), Nt.Reg.next(), Nt.Wd.nil{}), St2(s, r, h, m), Hq.set.keep(m, r, h, g)) :
        Do.Does(Ma.Low.put(Wk.Done.at(), Rt.N(0n), Ma.Low.put(Wk.Turns.at(), Rt.N(0n), Rest(Lo.S.b(s)))), q, ls, _, Lo.S.gs(s), z);
      (34n, (zero, (St2(s, r, h, M1(m)), ({==}, ({==}, (stored(s, r, h, m, 34n, zero, ep, K.le.trans(35n, 40n, Lo.S.end(s), {==}, end), {==}),
        (35n, (zero, (St2(s, r, h, M2(m)), ({==}, ({==}, (stored(s, r, h, M1(m), 35n, zero, ep, K.le.trans(36n, 40n, Lo.S.end(s), {==}, end), {==}), k)))))))))))))))))

def D0(+r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots()) -> Lo.Dyn:
  Lo.D{r, h, m, new, old, ss, xs}

def zero.room(+r: Gc.Regs, +h: Nat, +left: Nat, +room: Gc.Le(Nat.add(left, h), Hp.Regs.lim(r))) -> Gc.Le(Nat.add(0n, h), Hp.Regs.lim(r)):
  K.le.trans(h, Nat.add(left, h), Hp.Regs.lim(r), L.le.up(left, h), room)

# the function that goes on with the call
def Resumes(+s: Lo.Sta, c: Sa.Stop) -> Data:
  match c:
    case Sa.Stop.none{}: Unit
    case Sa.Stop.next{}: {Nt.Fun.find(Lo.S.gs(s), Nt.Fn.rt{Wk.Code.resume(Lo.S.b(s), 0n)}) == Some{Wk.Fun.resume(Lo.S.b(s), 0n)} : Maybe<&2, Nt.Fun>}
    case Sa.Stop.refused{}: {Nt.Fun.find(Lo.S.gs(s), Nt.Fn.rt{Wk.Code.resume(Lo.S.b(s), 2n)}) == Some{Wk.Fun.resume(Lo.S.b(s), 2n)} : Maybe<&2, Nt.Fun>}
    case Sa.Stop.at{d}:
      +n = Gc.Tree.count(Sm.Call.trees(d))
      {Nt.Fun.find(Lo.S.gs(s), Nt.Fn.rt{Wk.Code.resume(Lo.S.b(s), n)}) == Some{Wk.Fun.resume(Lo.S.b(s), n)} : Maybe<&2, Nt.Fun>}

def goto.is(+b: Nat, +n: Nat, +q: Nat, +w: Nt.Wd, +st: Nt.State, +gs: List<&2, Nt.Fun>, +fr: {Nt.Fun.find(gs, Nt.Fn.rt{Wk.Code.resume(b, n)}) == Some{Wk.Fun.resume(b, n)} : Maybe<&2, Nt.Fun>}) ->
  {Gc.Wd.run(q, Nt.Wd.hdr{2n+n, Nt.Fn.rt{Wk.Code.resume(b, n)}}, [w], st, gs) == Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.resume(b, n)}, [w], st, gs) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(gs, Nt.Fn.rt{Wk.Code.resume(b, n)}), Some{Wk.Fun.resume(b, n)}, fr) :
    {Nt.Res.goto(_, 1n, c => Nt.Ins.run(q, c, [w], st, gs)) == Nt.Res.code(Nt.Fun.code(_, 1n), c => Nt.Ins.run(q, c, [w], st, gs)) : Nt.Res}
  {==}

# a stop with the cell of f0 and zs
def ended.cell(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs), +a1: Nt.Wd, +a2: Nt.Wd, +a3: Nt.Wd, +q: Nat, +left: Nat, +room: Gc.Le(Nat.add(left, h), Hp.Regs.lim(r)), +e: Nt.Res, +f0: Nt.Fn, +zs: Gc.Tree, +et: {Sa.Stop.tree(Lo.S.b(s), c) == Sa.Stop.cell(Lo.S.b(s), f0, zs) : Gc.Tree}, +ew: {Sa.Stop.words(c) == Gc.Tree.count(zs) : Nat},
  +fr: {Nt.Fun.find(Lo.S.gs(s), Nt.Fn.rt{Wk.Code.resume(Lo.S.b(s), Gc.Tree.count(zs))}) == Some{Wk.Fun.resume(Lo.S.b(s), Gc.Tree.count(zs))} : Maybe<&2, Nt.Fun>},
  k: @+z: Nt.Res -> @d: Do.Does(Wk.Ins.go(Lo.S.b(s), 4n), q, [Nt.Wd.adr{Lo.S.e(s)}, a1, a2, a3], R.St(m, Hp.Regs.at(r, h), Lo.S.g(s)), Lo.S.gs(s), z) -> {e == z : Nt.Res}) -> Gc.And(Lo.Loop(s, p, D0(r, h, M3(m, h), new, old, ss, xs), t, run, c, qs), Gc.And(Gc.Le(Nat.add(0n, h), Hp.Regs.lim(r)), Resumed(s, c, q, r, h, M3(m, h), new, old, e))):
  +b = Lo.S.b(s)
  +g = Lo.S.g(s)
  +w = Mk.Regs.next(r)
  +n = Gc.Tree.count(zs)
  +k0 = {Nt.Wd.hdr{2n+n, Nt.Fn.rt{Wk.Code.resume(b, n)}} : Nt.Wd}
  +ks = {Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{0n, f0}}, zs} : Gc.Tree}
  +m3 = {M3(m, h) : T.Mem()}
  +l3 = {loop.three(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l) : Lo.Loop(s, p, Lo.D{r, h, m3, new, old, ss, xs}, t, run, c, qs)}
  +holds = {Hq.roots.next(b, c, r, m3, new, old, Co.loop.roots(s, p, r, h, m3, new, old, ss, xs, t, run, c, qs, l3)) : Ah.Holds(Sa.Stop.tree(b, c), m3, new, old, w)}
  +hc = {(%et : Ah.Holds(_, m3, new, old, w); holds) : Ah.Holds(Sa.Stop.cell(b, f0, zs), m3, new, old, w)}
  +x = {Lo.Env(s, r, m3, new, old, ss) : Cs.Env}
  +fine = {Lo.fine.env(s, r, m3, new, old, ss, Co.loop.fine(s, p, r, h, m3, new, old, ss, xs, t, run, c, qs, l3)) : Cs.Env.fine(x)}
  +live = {Sl2.inv.live(x, h, m3, new, old, ss, xs, Co.loop.inv(s, p, r, h, m3, new, old, ss, xs, t, run, c, qs, l3)) : Cs.Live(x, h, new, old)}
  +z = {Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.resume(b, n)}, [w], St2(s, r, h, m3), Lo.S.gs(s)) : Nt.Res}
  +num = {Nt.Wd.num{0n} : Nt.Wd}
  +rn = {Hp.Regs.keep(r, Nt.Wd.nil{}) : Gc.Regs}
  +ls = {[Nt.Wd.adr{Lo.S.e(s)}, a1, a2, a3, w] : T.Mem()}
  +c4 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, 34n), Nt.Mem.get(M2(m), 34n), num, Me.get.other(M2(m), 39n, 34n, Nt.Wd.adr{h}, {==}), Equal.trans(Nt.Wd, Nt.Mem.get(M2(m), 34n), Nt.Mem.get(M1(m), 34n), num, Me.get.other(M1(m), 35n, 34n, num, {==}), Me.get.same(m, 34n, num))) : {Nt.Mem.get(m3, 34n) == num : Nt.Wd}}
  +c5 = {Equal.trans(Nt.Wd, Nt.Mem.get(m3, 35n), Nt.Mem.get(M2(m), 35n), num, Me.get.other(M2(m), 39n, 35n, Nt.Wd.adr{h}, {==}), Me.get.same(M1(m), 35n, num)) : {Nt.Mem.get(m3, 35n) == num : Nt.Wd}}
  +ptr = Ah.pointer(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{k0}, ks}, m3, new, old, w, Sh.solid(Sm.Here{m3, r, g, new, old}, Nt.Cell.frame{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{k0}, ks}, w, hc))
  (l3, (zero.room(r, h, left, room), ((c4, c5), (Me.get.same(M2(m), 39n, Nt.Wd.adr{h}), (w, (holds, (%Equal.sym(Nat, Sa.Stop.words(c), n, ew) : {e == Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.resume(b, _)}, [w], St2(s, r, h, m3), Lo.S.gs(s)) : Nt.Res};
    k(z, go.does(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, a1, a2, a3, q, z, Inr{(nil.no(w, ptr),
      (39n, (Nt.Wd.adr{h}, (St2(s, r, h, m3), ({==}, (Bk.hp.exp(M2(m), rn, h, g, ls), (stored(s, r, h, M2(m), 39n, Nt.Wd.adr{h}, Hh.ends.pages(x, fine), forty(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l), {==}),
        ([w], (k0, ({==}, (hdr.load(Lo.S.y(s), Cs.fine.layout(x, fine), Lo.S.l(s), Lo.S.max(s), m3, Hp.Regs.at(r, h), g, new, old, live, k0, ks, w, hc), goto.is(b, n, q, w, St2(s, r, h, m3), Lo.S.gs(s), fr))))))))))))})))))))))

# FACT: after all commands. e: the run at the code of Ins.go
def ended(+s: Lo.Sta, +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, c: Sa.Stop, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs), +a1: Nt.Wd, +a2: Nt.Wd, +a3: Nt.Wd, +q: Nat, +left: Nat, +room: Gc.Le(Nat.add(left, h), Hp.Regs.lim(r)), +e: Nt.Res, +fr: Resumes(s, c),
  k: @+z: Nt.Res -> @d: Do.Does(Wk.Ins.go(Lo.S.b(s), 4n), q, [Nt.Wd.adr{Lo.S.e(s)}, a1, a2, a3], R.St(m, Hp.Regs.at(r, h), Lo.S.g(s)), Lo.S.gs(s), z) -> {e == z : Nt.Res}) -> End(s, p, t, q, e):
  match c l fr:
    case Sa.Stop.none{} +l _:
      +z = {Gc.Fn.run(q, Nt.Fn.rt{Wk.Code.next(Lo.S.b(s))}, Nil{}, St2(s, r, h, M2(m)), Lo.S.gs(s)) : Nt.Res}
      +w = Mk.Regs.next(r)
      +ew = {Rw.leaf.is(Nt.Wd.nil{}, m, new, old, w, Hq.roots.next(Lo.S.b(s), Sa.Stop.none{}, r, m, new, old, Co.loop.roots(s, p, r, h, m, new, old, ss, xs, t, run, Sa.Stop.none{}, qs, l))) : {w == Nt.Wd.nil{} : Nt.Wd}}
      Inr{(D0(r, h, M2(m), new, old, ss, xs), (run, (Sa.Stop.none{}, (qs, (loop.two(s, p, r, h, m, new, old, ss, xs, t, run, Sa.Stop.none{}, qs, l), (zero.room(r, h, left, room), ((Equal.trans(Nt.Wd, Nt.Mem.get(M2(m), 34n), Nt.Mem.get(M1(m), 34n), Nt.Wd.num{0n}, Me.get.other(M1(m), 35n, 34n, Nt.Wd.num{0n}, {==}), Me.get.same(m, 34n, Nt.Wd.num{0n})), Me.get.same(M1(m), 35n, Nt.Wd.num{0n})),
        k(z, go.does(s, p, r, h, m, new, old, ss, xs, t, run, Sa.Stop.none{}, qs, l, a1, a2, a3, q, z, Inl{((%Equal.sym(Nt.Wd, w, Nt.Wd.nil{}, ew) : {Nt.Test.run(Nt.Test.nil{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), (Nil{}, ({==}, {==})))})))))))))}
    case Sa.Stop.next{} +l +fr: Inr{(D0(r, h, M3(m, h), new, old, ss, xs), (run, (Sa.Stop.next{}, (qs, ended.cell(s, p, r, h, m, new, old, ss, xs, t, run, Sa.Stop.next{}, qs, l, a1, a2, a3, q, left, room, e, Nt.Fn.rt{Wk.Code.next(Lo.S.b(s))}, Gc.Tree.nil{}, {==}, {==}, fr, k)))))}
    case Sa.Stop.refused{} +l +fr: Inr{(D0(r, h, M3(m, h), new, old, ss, xs), (run, (Sa.Stop.refused{}, (qs, ended.cell(s, p, r, h, m, new, old, ss, xs, t, run, Sa.Stop.refused{}, qs, l, a1, a2, a3, q, left, room, e, Cu.Hook.fn(), Sa.Refused.trees(), {==}, {==}, fr, k)))))}
    case Sa.Stop.at{+d1} +l +fr: Inr{(D0(r, h, M3(m, h), new, old, ss, xs), (run, (Sa.Stop.at{d1}, (qs, ended.cell(s, p, r, h, m, new, old, ss, xs, t, run, Sa.Stop.at{d1}, qs, l, a1, a2, a3, q, left, room, e, Sm.Call.fn(d1), Sm.Call.trees(d1), {==}, {==}, fr, k)))))}

# FACT: the tag 0 ends the row
def end.step(+s: Lo.Sta, +lk: Lo.Linked(s), +p: Lo.Par, +r: Gc.Regs, +h: Nat, +m: T.Mem(), +new: Cs.Spots(), +old: Cs.Spots(), +ss: H.Seens(), +xs: T.Slots(), +t: Pr.Talk, +run: List<&2, H.Call>, +c: Sa.Stop, +qs: H.Nexts(), +l: Lo.Loop(s, p, Lo.D{r, h, m, new, old, ss, xs}, t, run, c, qs),
  +pre: Fs.Bytes(), +zs: Fs.Bytes(), +at: Co.At(s, pre, 0, zs), +room: Gc.Le(Nat.add(By.len(Rb.Name(0, zs)), h), Hp.Regs.lim(r)), +q: Nat, +f: Co.Fuel(s, q), +fr: Resumes(s, c)) -> End(s, p, t, q, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs})):
  ended(s, p, r, h, Ev.Read.mem(0, pre, m), new, old, ss, xs, t, run, c, qs, Co.loop.read(s, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, 0, pre), Nt.Wd.num{By.len(pre)}, Fs.Wd.u32(0), Nt.Wd.num{By.len(Fs.Plus(pre, Fs.Field(0)))}, q, By.len(Rb.Name(0, zs)), room, Lo.Run(s, 1n+q, By.len(pre), Lo.D{r, h, m, new, old, ss, xs}), fr,
    +z => d => Co.command.run(s, lk, p, r, h, m, new, old, ss, xs, t, run, c, qs, l, pre, 0, zs, at, q, f, z, Inl{({==}, d)}))
