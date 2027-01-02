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
import ./rt_kit.bend as Srt_kit

# The input
# ---------

def bytes.good(i: List<&2, Word(8n)>) -> K.Yes(Re.Val.is_good(Fs.Bytes.val(i), Re.Place.value{})):
  match i:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      -t1 = Re.Val.is_good(Fs.Bytes.val(rest), Re.Place.value{})
      K.and.i(Fl.Val.is_term(Fs.Bytes.val(rest)) && t1, True{}, K.and.i(Fl.Val.is_term(Fs.Bytes.val(rest)), t1, {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @i2: List<&2, Word(8n)> -> K.Yes(Fl.Val.is_term(Fs.Bytes.val(i2)))}(rest), bytes.good(rest)), {==})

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
      Fl.Val.is_term(k) && Re.is_good.value(k)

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
  -t1 = Fl.State.step(Ss.Fix.bs(x), Fs.Turn.start(f, i))
  Gc.Alt(Gc.And({t1 == Fl.Step.stuck{} : Fl.Step}, Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})),
    Hp.Ex(Ss.Call, c => Gc.And({t1 == Ss.Call.step(Ss.Fix.bs(x), c) : Fl.Step}, Gc.And(Gc.Le(Rd.Call.words(c), 2n+Fs.State.words(Fs.Turn.start(f, i))), Mk.Makes(x, n, c, r)))))

def opens.same(-x: Ss.Fix, -f: Maybe<&2, Fl.Val>, -i: List<&2, Word(8n)>, -n: Nat, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, h: Opens(x, f, i, n, q)) -> Opens(x, f, i, n, r):
  %Equal.sym(Nt.Res, r, q, e) : Opens(x, f, i, n, _)
  h

# A later turn
# ------------

def called(k: Fl.Val, +x: Ss.Fix, +n: Nat, +i: List<&2, Word(8n)>, +term: K.Yes(Fl.Val.is_term(k)), +good: K.Yes(Re.is_good.value(k)), +r: Nt.Res, +s: Nt.State, a: Mk.Applied(k, x, n, False{}, Fs.Bytes.val(i), Nil{}, r, s)) -> Opens(x, Some{k}, i, n, r):
  match k:
    case Fl.Val.lab{_}:
      Inl{({==}, (s, a))}
    case Fl.Val.rfl{}:
      Inl{({==}, (s, a))}
    case Fl.Val.opq{}:
      Inl{({==}, (s, a))}
    case Fl.Val.tup{_, _, _}:
      Inl{({==}, (s, a))}
    case Fl.Val.ctor{_, _}:
      Inl{({==}, (s, a))}
    case Fl.Val.nat{_}:
      Inl{({==}, (s, a))}
    case Fl.Val.u32{_}:
      Inl{({==}, (s, a))}
    case Fl.Val.word{_, _}:
      Inl{({==}, (s, a))}
    case Fl.Val.odd{_}:
      K.ff(Opens(x, Some{k}, i, n, r), term)
    case Fl.Val.fun{+f1, +vs1}:
      Inr{(Ss.Call.block{f1, Fl.Way.fun{False{}}, Fl.Val.con{Fs.Bytes.val(i), vs1}, Nil{}}, ({==}, (Wo.fun(False{}, f1, vs1, Fs.Bytes.val(i), Nil{}, K.and.i(Re.Val.is_good(Fl.Val.con{Fs.Bytes.val(i), vs1}, Re.Place.held{}), True{}, K.and.i(Re.Val.is_good(Fs.Bytes.val(i), Re.Place.value{}), Re.is_good.held(vs1), bytes.good(i), good), {==})), a)))}
    case Fl.Val.exp{_, _}:
      Inl{({==}, (s, a))}
    case Fl.Val.nil{}:
      K.ff(Opens(x, Some{k}, i, n, r), term)
    case Fl.Val.con{_, _}:
      K.ff(Opens(x, Some{k}, i, n, r), term)

# LAW: the code of Rt.turn does what Flow's first step does
def opens(f: Maybe<&2, Fl.Val>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +i: List<&2, Word(8n)>, +h: Ss.Here, +live: Ss.Here.tight(x, h), +good: K.Yes(Next.is_good(f)), +hn: Ss.Here.holds(h, Next.tree(f), Here.next(h)), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(Fs.Bytes.val(i)), w), +hk: Ss.Here.holds(h, Re.Frames.tree(Nil{}), Ts.Turn.frame())) -> Opens(x, f, i, n, Nt.Ins.run(n, Ts.Turn.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  match f:
    case None{}:
      +t3: Fl.Val = Fl.Val.con{Fs.Bytes.val(i), Fl.Val.nil{}}
      +t2 = Ts.Turn.frame()
      +t1: Ss.Call = Ss.Call.block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, t3, Nil{}}
      opens.same(x, None{}, i, n, Nt.Ins.run(n, Ts.Turn.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Ts.Turn.first(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), St.run.one(n, True{}, Nt.Test.nil{}, Rt.Reg(Nt.Reg.next()), Ts.Turn.first(), Ts.Turn.next(), [w], h, Ss.Fix.fs(x), Nt.Wd.nil{}, (%Sv.leaf.word(h, Nt.Wd.nil{}, Here.next(h), hn) : {Nt.State.exp(Ss.Here.state(h), Rt.Reg(Nt.Reg.next()), [w]) == Some{_} : Maybe<&2, Nt.Wd>}; reg.next(h, [w])), {==}), (+good = {K.and.i(Re.Val.is_good(t3, Re.Place.held{}), True{}, K.and.i(Re.Val.is_good(Fs.Bytes.val(i), Re.Place.value{}), True{}, bytes.good(i), {==}), {==}) : K.Yes(Ss.Call.is_good(t1))}; Inr{(t1, ({==}, (Wo.run(Nt.Fn.rt{Fs.Prog.start()}, t3, Nil{}, good), Mk.jump(n, x, t1, [Rt.L(0n), Rt.W(t2)], [w], h, [w, t2], Srt_kit.exps.con(h, Rt.L(0n), [Rt.W(t2)], [w], w, [t2], Srt_kit.exp.loc(h, 0n, [w], w, {==}), Sc.exps.one(h, Rt.W(t2), [w], t2, Se.exp.imm(h, t2, [w]))), {==}, live, Srt_kit.all.two(h, Re.Tree.of(Fs.Bytes.val(i)), Re.Frames.tree(Nil{}), w, t2, holds, hk), good))))}))
    case Some{+k}:
      +t10 = K.and.r(Fl.Val.is_term(k), Re.is_good.value(k), good)
      +t7 = Rt.Reg(Nt.Reg.next())
      +t6 = Ss.Here.state(h)
      +t5 = K.and.l(Fl.Val.is_term(k), Re.is_good.value(k), good)
      Tk.word(h, Fs.Bytes.val(i), w2 => Opens(x, Some{k}, i, n, Nt.Ins.run(n, Ts.Turn.code(), [w2], t6, Ss.Fix.fs(x))), w, holds, +l => hl => (+t4 = Sv.Val.word(Fs.Bytes.val(i), l); +t9 = Nt.Ins.run(n, Ts.Turn.next(), [t4], t6, Ss.Fix.fs(x)); -t8 = Nt.Ins.run(n, Ts.Turn.code(), [t4], t6, Ss.Fix.fs(x)); {\{Tuple: +j => en_c => (+en = {en_c : {Here.next(h) == Sv.Tree.word(Re.Val.tree(k, False{}), j) : Nt.Wd}}; opens.same(x, Some{k}, i, n, t8, t9, St.run.one(n, False{}, Nt.Test.nil{}, t7, Ts.Turn.first(), Ts.Turn.next(), [t4], h, Ss.Fix.fs(x), Sv.Val.word(k, j), (%en : {Nt.State.exp(t6, t7, [t4]) == Some{_} : Maybe<&2, Nt.Wd>}; reg.next(h, [t4])), Sv.test.nil(k, j, Nt.Wd.none{}, t5)), called(k, x, n, i, t5, t10, t9, t6, Mk.app(k, x, fine, n, False{}, Nil{}, t7, Rt.L(0n), Rt.W(Ts.Turn.frame()), [t4], h, live, j, l, Fs.Bytes.val(i), (%en : {Nt.State.exp(t6, t7, [t4]) == Some{_} : Maybe<&2, Nt.Wd>}; reg.next(h, [t4])), (%en : Ss.Here.holds(h, Re.Tree.of(k), _); hn), t10, Srt_kit.exp.loc(h, 0n, [t4], t4, {==}), hl, bytes.good(i), {==}, Ts.Turn.frame(), Se.exp.imm(h, Ts.Turn.frame(), [t4]), hk, t5)))); \{}} : @e2: Hp.Ex(Sv.Ad, j2 => {Here.next(h) == Sv.Val.word(k, j2) : Nt.Wd}) -> Opens(x, Some{k}, i, n, t8)}(Sv.tree.word(Re.Tree.of(k), h, Here.next(h), Sp.tree.value(k), hn))))
