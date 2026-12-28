# selection: how a turn opens, once its input is a list
# =====================================================
#
# Rt.turn calls the first block of the program with the list of the bytes, or, in a later
# turn, the function that the program left. This is what Flow's first step does.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_test.bend as St
import ./sim_call.bend as Sc
import ./sim_op.bend as So
import ./sim_round.bend as Rd
import ./sim_words.bend as Wo
import ./sim_makes.bend as Mk
import ./sim_take.bend as Tk
import ./turn_spec.bend as Ts

# The input
# ---------

def bytes.term(i: List<&2, Word(8n)>) -> Ss.T(Fl.Val.is_term(Fs.Bytes.val(i))):
  match i:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def bytes.good(i: List<&2, Word(8n)>) -> Ss.T(Re.Val.is_good(Fs.Bytes.val(i), Re.Place.value{})):
  match i:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.and.i(Fl.Val.is_term(Fs.Bytes.val(rest)) && Re.Val.is_good(Fs.Bytes.val(rest), Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(Fs.Bytes.val(rest)), Re.Val.is_good(Fs.Bytes.val(rest), Re.Place.value{}), bytes.term(rest), bytes.good(rest)), {==})

# What waits for it
# -----------------

# Reg.next is nil before the first turn, and then it holds the function f
def Next.tree(f: Maybe<&2, Fl.Val>) -> Gc.Tree:
  match f:
    case None{}:
      Gc.Tree.leaf{Nt.Wd.nil{}}
    case Some{k}:
      Re.Tree.of(k)

def Next.is_good(f: Maybe<&2, Fl.Val>) -> Bool:
  match f:
    case None{}:
      True{}
    case Some{+k}:
      Fl.Val.is_term(k) && Re.Val.is_good(k, Re.Place.value{})

def Here.next(h: Ss.Here) -> Nt.Wd:
  match h:
    case Ss.Here{_, r, _, _, _}:
      Gc.Regs.next(r)

def reg.next(h: Ss.Here, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Ss.Here.state(h), Rt.Reg(Nt.Reg.next()), ls) == Some{Here.next(h)} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, Gc.Regs{_, _, _, _, _, _, _, _}, _, _, _}:
      {==}

# the run r of n steps does what Flow's first step does: both are stuck, or it is a call
def Opens(+x: Ss.Fix, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Gc.And({Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)) == Fl.Step.stuck{} : Fl.Step}, Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})),
    Hp.Ex(Ss.Call, c => Gc.And({Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i)) == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step}, Gc.And(Gc.Le(Rd.Call.words(c), 2n+Fs.State.words(Fs.Turn.start(f, i))), Mk.Makes(x, n, c, r)))))

def opens.same(-x: Ss.Fix, -f: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>, -n: Nat, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, h: Opens(x, f, i, n, q)) -> Opens(x, f, i, n, r):
  %Equal.sym(Nt.Res, r, q, e) : Opens(x, f, i, n, _)
  h

# The first turn
# --------------

def first(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(x, None{}, i, n, Nt.Ins.run(n, Ts.Turn.first(), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  +good = {K.and.i(Re.Val.is_good(Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Re.Place.held{}), True{}, K.and.i(Re.Val.is_good(Fs.Bytes.val(i), Re.Place.value{}), True{}, bytes.good(i), {==}), {==}) : Ss.T(Ss.Call.is_good(Ss.Call.block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Nil{}}))}
  Inr{(Ss.Call.block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Nil{}}, ({==}, (Wo.run(Nt.Fn.rt{Fs.Prog.start()}, Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Nil{}, good),
    Mk.jump(n, x, Ss.Call.block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}, Nil{}}, [Rt.L(0n), Rt.W(Ts.Turn.frame())], [w], h, [w, Ts.Turn.frame()], Sc.exps.con(h, Rt.L(0n), [Rt.W(Ts.Turn.frame())], [w], w, [Ts.Turn.frame()], Se.exp.loc(h, 0n, [w], w, {==}), Sc.exps.one(h, Rt.W(Ts.Turn.frame()), [w], Ts.Turn.frame(), Se.exp.imm(h, Ts.Turn.frame(), [w]))), {==}, live,
      So.all.two(h, Re.Tree.of(Fs.Bytes.val(i)), Re.Frames.tree(Nil{}), w, Ts.Turn.frame(), holds, hk), good))))}

# A later turn
# ------------

def called(k: Fl.Val, +x: Ss.Fix, +n: Nat, +i: List<&2, Word(8n)>, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +r: Nt.Res, +s: Nt.State, a: Mk.Applied(k, x, n, False{}, Fs.Bytes.val(i), Nil{}, r, s)) -> Opens(x, Some{k}, i, n, r):
  match k:
    case Fl.Val.lab{+k1}:
      Inl{({==}, (s, a))}
    case Fl.Val.rfl{}:
      Inl{({==}, (s, a))}
    case Fl.Val.opq{}:
      Inl{({==}, (s, a))}
    case Fl.Val.tup{+q1, +a1, +b1}:
      Inl{({==}, (s, a))}
    case Fl.Val.ctor{+k1, +vs1}:
      Inl{({==}, (s, a))}
    case Fl.Val.nat{+n1}:
      Inl{({==}, (s, a))}
    case Fl.Val.u32{+u1}:
      Inl{({==}, (s, a))}
    case Fl.Val.word{+n1, +w1}:
      Inl{({==}, (s, a))}
    case Fl.Val.odd{+k1}:
      K.ff(Opens(x, Some{Fl.Val.odd{k1}}, i, n, r), term)
    case Fl.Val.fun{+f1, +vs1}:
      Inr{(Ss.Call.block{f1, Fl.Way.fun{False{}}, Fl.Val.con{Fs.Bytes.val(i), vs1}, Nil{}}, ({==}, (Wo.fun(False{}, f1, vs1, Fs.Bytes.val(i), Nil{}, K.and.i(Re.Val.is_good(Fl.Val.con{Fs.Bytes.val(i), vs1}, Re.Place.held{}), True{}, K.and.i(Re.Val.is_good(Fs.Bytes.val(i), Re.Place.value{}), Re.Val.is_good(vs1, Re.Place.held{}), bytes.good(i), good), {==})), a)))}
    case Fl.Val.exp{+f1, +vs1}:
      Inl{({==}, (s, a))}
    case Fl.Val.nil{}:
      K.ff(Opens(x, Some{Fl.Val.nil{}}, i, n, r), term)
    case Fl.Val.con{+a1, +b1}:
      K.ff(Opens(x, Some{Fl.Val.con{a1, b1}}, i, n, r), term)

def later.word(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +j: Sv.Ad, +hn: Ss.Here.holds(h, Re.Tree.of(k), Sv.Val.word(k, j)), +en: {Here.next(h) == Sv.Val.word(k, j) : Nt.Wd}, +l: Sv.Ad, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), Sv.Val.word(Fs.Bytes.val(i), l)), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(x, Some{k}, i, n, Nt.Ins.run(n, Ts.Turn.next(), [Sv.Val.word(Fs.Bytes.val(i), l)], Ss.Here.state(h), Ss.Fix.fs(x))):
  called(k, x, n, i, term, good, Nt.Ins.run(n, Ts.Turn.next(), [Sv.Val.word(Fs.Bytes.val(i), l)], Ss.Here.state(h), Ss.Fix.fs(x)), Ss.Here.state(h), Mk.app(k, x, fine, n, False{}, Nil{}, Rt.Reg(Nt.Reg.next()), Rt.L(0n), Rt.W(Ts.Turn.frame()), [Sv.Val.word(Fs.Bytes.val(i), l)], h, live, j, l, Fs.Bytes.val(i), (%en : {Nt.State.exp(Ss.Here.state(h), Rt.Reg(Nt.Reg.next()), [Sv.Val.word(Fs.Bytes.val(i), l)]) == Some{_} : Maybe<&2, Nt.Wd>}; reg.next(h, [Sv.Val.word(Fs.Bytes.val(i), l)])), hn, good,
    Se.exp.loc(h, 0n, [Sv.Val.word(Fs.Bytes.val(i), l)], Sv.Val.word(Fs.Bytes.val(i), l), {==}), holds, bytes.good(i), {==}, Ts.Turn.frame(), Se.exp.imm(h, Ts.Turn.frame(), [Sv.Val.word(Fs.Bytes.val(i), l)]), hk, term))

def later.code(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +hn: Ss.Here.holds(h, Re.Tree.of(k), Here.next(h)), +j: Sv.Ad, +en: {Here.next(h) == Sv.Val.word(k, j) : Nt.Wd}, +l: Sv.Ad, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), Sv.Val.word(Fs.Bytes.val(i), l)), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(x, Some{k}, i, n, Nt.Ins.run(n, Ts.Turn.code(), [Sv.Val.word(Fs.Bytes.val(i), l)], Ss.Here.state(h), Ss.Fix.fs(x))):
  opens.same(x, Some{k}, i, n, Nt.Ins.run(n, Ts.Turn.code(), [Sv.Val.word(Fs.Bytes.val(i), l)], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Ts.Turn.next(), [Sv.Val.word(Fs.Bytes.val(i), l)], Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, False{}, Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), Ts.Turn.first(), Ts.Turn.next(), [Sv.Val.word(Fs.Bytes.val(i), l)], h, Ss.Fix.fs(x), Sv.Val.word(k, j), (%en : {Nt.State.exp(Ss.Here.state(h), Rt.Reg(Nt.Reg.next()), [Sv.Val.word(Fs.Bytes.val(i), l)]) == Some{_} : Maybe<&2, Nt.Wd>}; reg.next(h, [Sv.Val.word(Fs.Bytes.val(i), l)])), Sv.test.nil(k, j, Nt.Wd.none{}, term)),
    later.word(x, fine, n, i, h, live, k, term, good, j, (%en : Ss.Here.holds(h, Re.Tree.of(k), _); hn), en, l, holds, hk))

def later.at(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +hn: Ss.Here.holds(h, Re.Tree.of(k), Here.next(h)), +l: Sv.Ad, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), Sv.Val.word(Fs.Bytes.val(i), l)), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame()), e: Hp.Ex(Sv.Ad, j => {Here.next(h) == Sv.Val.word(k, j) : Nt.Wd})) -> Opens(x, Some{k}, i, n, Nt.Ins.run(n, Ts.Turn.code(), [Sv.Val.word(Fs.Bytes.val(i), l)], Ss.Here.state(h), Ss.Fix.fs(x))):
  match e:
    case Tuple{+j, en}:
      later.code(x, fine, n, i, h, live, k, term, good, hn, j, en, l, holds, hk)

def later(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +k: Fl.Val, +term: Ss.T(Fl.Val.is_term(k)), +good: Ss.T(Re.Val.is_good(k, Re.Place.value{})), +hn: Ss.Here.holds(h, Re.Tree.of(k), Here.next(h)), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(x, Some{k}, i, n, Nt.Ins.run(n, Ts.Turn.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  Tk.word(h, Fs.Bytes.val(i), w => Opens(x, Some{k}, i, n, Nt.Ins.run(n, Ts.Turn.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x))), w, holds, +l => +hl => later.at(x, fine, n, i, h, live, k, term, good, hn, l, hl, hk, Sv.tree.word(Re.Tree.of(k), h, Here.next(h), Sp.tree.value(k), hn)))

def none(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +hn: Ss.Here.holds(h, Gc.Tree.leaf{Nt.Wd.nil{}}, Here.next(h)), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(x, None{}, i, n, Nt.Ins.run(n, Ts.Turn.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  opens.same(x, None{}, i, n, Nt.Ins.run(n, Ts.Turn.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Ts.Turn.first(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), Ts.Turn.first(), Ts.Turn.next(), [w], h, Ss.Fix.fs(x), Nt.Wd.nil{}, (%Sv.leaf.word(h, Nt.Wd.nil{}, Here.next(h), hn) : {Nt.State.exp(Ss.Here.state(h), Rt.Reg(Nt.Reg.next()), [w]) == Some{_} : Maybe<&2, Nt.Wd>}; reg.next(h, [w])), {==}),
    first(x, fine, n, i, h, live, w, holds, hk))

# LAW: the code of Rt.turn does what Flow's first step does
def opens(f: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +good: Ss.T(Next.is_good(f)), +hn: Ss.Here.holds(h, Next.tree(f), Here.next(h)), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(x, f, i, n, Nt.Ins.run(n, Ts.Turn.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  match f:
    case None{}:
      none(x, fine, n, i, h, live, hn, w, holds, hk)
    case Some{+k}:
      later(x, fine, n, i, h, live, k, K.and.l(Fl.Val.is_term(k), Re.Val.is_good(k, Re.Place.value{}), good), K.and.r(Fl.Val.is_term(k), Re.Val.is_good(k, Re.Place.value{}), good), hn, w, holds, hk)
