# selection: Rt.eval makes a constructor a pair, and all of Rt.eval
# =================================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_then.bend as Th
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_tail.bend as Tl
import ./sim_round.bend as Rd
import ./sim_words.bend as Wo
import ./sim_makes.bend as Mk
import ./sim_rkit.bend as Rk
import ./sim_take.bend as Tk
import ./sim_good.bend as Sg
import ./sim_atoms.bend as Sa
import ./sim_call.bend as Sc
import ./sim_chain.bend as Ch
import ./sim_reval.bend as Ev
import ./rt_help.bend as Rh
import ./sim_dispatch.bend as Dp
import ../../../Shared/proofs/nums.bend as Nu

# A constructor
# -------------

# Flow does the same with the constructor as with its pair
def step(+bs: List<&2, Fl.Block>, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}) -> {Ss.Call.step(bs, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}) == Ss.Call.step(bs, Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, fs}) : Fl.Step}:
  Equal.trans(Fl.Step, Fl.Step.eval(bs, Fl.Val.ctor{k1, vs}, fs), Fl.Step.eval.pair(False{}, Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs), fs), Fl.Step.eval(bs, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, fs),
    (%Equal.sym(Bool, Fl.Val.is_data(Fl.Val.ctor{k1, vs}), False{}, no) : {Fl.Step.eval.if(_, bs, Fl.Val.ctor{k1, vs}, fs) == Fl.Step.eval.pair(False{}, Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs), fs) : Fl.Step}; {==}),
    (%Equal.sym(Bool, Fl.Val.is_data.go(Fl.Val.chain(vs), False{}), False{}, Equal.trans(Bool, Fl.Val.is_data.go(Fl.Val.chain(vs), False{}), Fl.Val.is_data.go(vs, True{}), False{}, Ch.data(vs, good), no)) :
      {Fl.Step.eval.pair(False{}, Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs), fs) == Fl.Step.eval.if(_, bs, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, fs) : Fl.Step}; {==}))

def pair.then(+k1: List<&2, Word(8n)>, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}) -> Th.Goes.over(Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, fs}):
  Inr{(k1, (vs, (fs, ({==}, ({==}, (no, Equal.trans(Bool, Fl.Val.is_data.go(Fl.Val.chain(vs), False{}), Fl.Val.is_data.go(vs, True{}), False{}, Ch.data(vs, good), no)))))))}

def pair.good(+k1: List<&2, Word(8n)>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, Re.Place.value{})):
  K.and.i(Fl.Val.is_term(Fl.Val.chain(vs)) && True{}, Re.Val.is_good(Fl.Val.chain(vs), Re.Place.value{}), K.and.i(Fl.Val.is_term(Fl.Val.chain(vs)), True{}, Sg.chain.term(vs), {==}), Sg.chain.good(vs, K.and.r(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), good)))

# the pair is there: Rt.eval gets it
def got.on(+p: Nat, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +fs: List<&2, Fl.Frame>, +h: Ss.Here, +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}, +w: Nt.Wd, +j: Ss.Here, +e: {Ss.Helper.run(x, p, Sl.Rt.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], h) == Nt.Res.ret{w, Ss.Here.state(j)} : Nt.Res}, +live2: Ss.Here.live(x, j), +after: Ss.Here.after(Fl.Split.room(), h, j), +hw: Ss.Here.holds(j, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}), w)) -> Rd.Round(x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  Rk.same(x, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(1n+p, Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, w], Ss.Here.state(j), Ss.Fix.fs(x)), Sr.run.call(p, Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], Nt.Res.ret{w, Ss.Here.state(j)}, Sc.exps.one(h, Rt.L(0n), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Sv.Val.word(Fl.Val.ctor{k1, vs}, i), Se.exp.loc(h, 0n, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Sv.Val.word(Fl.Val.ctor{k1, vs}, i), {==})), e),
    Tk.word(j, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, w => Rd.Round(x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(1n+p, Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, w], Ss.Here.state(j), Ss.Fix.fs(x))), w, hw, +a => +ha =>
      Rk.pass(x, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Ss.Call.eval{Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, fs}, Nt.Ins.run(1n+p, Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a)], Ss.Here.state(j), Ss.Fix.fs(x)), step(Ss.Fix.bs(x), k1, vs, fs, K.and.r(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), o1), no), pair.then(k1, vs, fs, K.and.r(Nat.is_lt(Fl.Val.length(vs), Nu.n16()), Re.Val.is_good(vs, Re.Place.fields{}), o1), no), {==}, _ => Ch.less(k1, vs, fs, o1),
        Mk.eval.rt(x, fine, 1n+p, fs, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, Rt.L(2n), Rt.L(1n), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a)], j, (live2, Sh.room.after(Fl.Split.room(), h, j, after, 0n, room)), a, Se.exp.loc(j, 2n, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a)], Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a), {==}), ha, pair.good(k1, vs, o1), gf, {==}, wk, Se.exp.loc(j, 1n, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}, a)], wk, {==}), Sh.keep(Fl.Split.room(), h, j, after, Re.Frames.tree(fs), wk, hk)))))

def got(+p: Nat, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +fs: List<&2, Fl.Frame>, +h: Ss.Here, +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}, r: Ss.Gives(x, Fl.Split.room(), h, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}), Ss.Helper.run(x, p, Sl.Rt.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], h))) -> Rd.Round(x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match r:
    case Tuple{+w, Tuple{+j, Tuple{e, Tuple{live2, Tuple{after, hw}}}}}:
      got.on(p, k1, vs, x, fine, fs, h, room, i, wk, hk, o1, gf, no, w, j, e, live2, after, hw)

def more(+x: Ss.Fix, +n: Nat, +c: Ss.Call, +r: Nt.Res, g: {r == Nt.Res.more{} : Nt.Res}, few: Gc.Lt(n, Sn.Code.steps(x))) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, c, r):
  Inr{Inr{Inl{(g, few)}}}

def split.of(+p: Nat, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +fs: List<&2, Fl.Frame>, +h: Ss.Here, +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}, r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss.Helper.run(x, p, Sl.Rt.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], h)), Ss.Gives(x, Fl.Split.room(), h, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k1}, Fl.Val.chain(vs)}), Ss.Helper.run(x, p, Sl.Rt.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], h)))) -> Rd.Round(x, Sn.Code.steps(x), 1n, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match r:
    case Inl{Tuple{e, few}}:
      more(x, 1n+p, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(1n+p, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x)), Sr.run.call(p, Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)]), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i)], Nt.Res.more{}, Sc.exps.one(h, Rt.L(0n), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Sv.Val.word(Fl.Val.ctor{k1, vs}, i), Se.exp.loc(h, 0n, [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Sv.Val.word(Fl.Val.ctor{k1, vs}, i), {==})), e), Sc.short.lt(x, p, few))
    case Inr{g}:
      got(p, k1, vs, x, fine, fs, h, room, i, wk, hk, o1, gf, no, g)

def split(n: Nat, +k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, vs}), Sv.Val.word(Fl.Val.ctor{k1, vs}, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(n, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match n:
    case 0n:
      more(x, 0n, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(0n, Dp.Eval.split(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x)), {==}, {==})
    case 1n+(+p):
      split.of(p, k1, vs, x, fine, fs, h, room, i, wk, hk, o1, gf, no, Ss.split(x, fine, h, live, room, Fl.Val.ctor{k1, vs}, {==}, o1, {==}, Sv.Val.word(Fl.Val.ctor{k1, vs}, i), h1, p))

def ctor(+k1: List<&2, Word(8n)>, +vs: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Fl.Split.room()), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, vs}), Sv.Val.word(Fl.Val.ctor{k1, vs}, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(Fl.Val.ctor{k1, vs})), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, vs}, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(Fl.Val.ctor{k1, vs}) == False{} : Bool}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.ctor{k1, vs}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  +word = Sv.Val.word(Fl.Val.ctor{k1, vs}, i)
  +run: Dp.Run = Dp.Run{x, n, Ss.Call.eval{Fl.Val.ctor{k1, vs}, fs}, [word, wk], h}
  Dp.choose(run, 0n, word, False{}, Nt.Test.data{}, Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Dp.Eval.exp(), {==},
    (%no : {Nt.Test.run(Nt.Test.data{}, word, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.data(Fl.Val.ctor{k1, vs}, i, term, o1)),
    Dp.choose(run, 0n, word, False{}, Nt.Test.exp{}, Dp.Eval.thunk(), Dp.Eval.ctor(), {==},
      Sv.test.exp(Fl.Val.ctor{k1, vs}, i, Nt.Wd.none{}, term),
    Dp.choose(run, 0n, word, True{}, Nt.Test.is_ctor{}, Dp.Eval.split(), Dp.Eval.q0(), {==},
      Sv.test.is_ctor(Fl.Val.ctor{k1, vs}, i, Nt.Wd.none{}, term),
    split(n, k1, vs, x, fine, fs, h, live, room, i, wk, h1, hk, o1, gf, no))))

# Rt.eval
# -------

def room.part(h: Ss.Here, +a: Nat, +c: Nat, room: Ss.Here.room(h, Nat.add(a, c))) -> Ss.Here.room(h, a):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      Sa.room.of(r, a, c, room)

# the word of a function is no pair
def fun.pair(n: Nat, +q: Bk.Quan, +f: Nt.Fn, +xs: Gc.Tree, +a: Sv.Ad) -> {Nt.Test.run(Nt.Test.pair{q}, Sv.Tree.word(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), a), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def not(v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +no: {Fl.Val.is_data(v) == False{} : Bool}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(v, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match v:
    case Fl.Val.lab{+k1}:
      K.ft(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.lab{k1}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.lab{k1}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))), no)
    case Fl.Val.rfl{}:
      K.ft(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.rfl{}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.rfl{}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))), no)
    case Fl.Val.opq{}:
      Ev.other(Fl.Val.opq{}, x, fine, n, fs, h, live, room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no, {==}, {==}, {==}, {==}, {==}, {==}, {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      Ev.pair(q1, a1, b1, x, fine, n, fs, h, live, room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no)
    case Fl.Val.ctor{+k1, +vs1}:
      ctor(k1, vs1, x, fine, n, fs, h, live, room.part(h, Fl.Split.room(), 3n, room), i, wk, h1, hk, term, o1, gf, no)
    case Fl.Val.nat{+n1}:
      K.ft(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.nat{n1}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.nat{n1}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))), no)
    case Fl.Val.u32{+u1}:
      K.ft(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.u32{u1}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.u32{u1}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))), no)
    case Fl.Val.word{+n1, +w1}:
      K.ft(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.word{n1, w1}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.word{n1, w1}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))), no)
    case Fl.Val.odd{+k1}:
      K.ff(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.odd{k1}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.odd{k1}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))), term)
    case Fl.Val.fun{+f1, +vs1}:
      Ev.other(Fl.Val.fun{f1, vs1}, x, fine, n, fs, h, live, room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no, {==}, {==}, fun.pair(Fl.Val.length(vs1), Bk.Quan.Q0{}, f1, Re.Val.tree(vs1, True{}), i), fun.pair(Fl.Val.length(vs1), Bk.Quan.Q1{}, f1, Re.Val.tree(vs1, True{}), i), fun.pair(Fl.Val.length(vs1), Bk.Quan.Q2{}, f1, Re.Val.tree(vs1, True{}), i), {==}, {==})
    case Fl.Val.exp{+f1, +vs1}:
      Ev.thunk(f1, vs1, x, fine, n, fs, h, live, room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, no)
    case Fl.Val.nil{}:
      K.ff(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.nil{}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.nil{}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))), term)
    case Fl.Val.con{+a1, +b1}:
      K.ff(Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{Fl.Val.con{a1, b1}, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(Fl.Val.con{a1, b1}, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))), term)

def code(b: Bool, +v: Fl.Val, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +fs: List<&2, Fl.Frame>, +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +i: Sv.Ad, +wk: Nt.Wd, +h1: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, i)), +hk: Ss.Here.holds(h, Re.Frames.tree(fs), wk), +term: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(fs)), +kind: {Fl.Val.is_data(v) == b : Bool}) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), [Sv.Val.word(v, i), wk], Ss.Here.state(h), Ss.Fix.fs(x))):
  match b:
    case True{}:
      Ev.data(v, x, fine, n, fs, h, live, room.part(h, 3n, Fl.Split.room(), room), i, wk, h1, hk, term, o1, gf, kind)
    case False{}:
      not(v, x, fine, n, fs, h, live, room, i, wk, h1, hk, term, o1, gf, kind)

# LAW: the code of Rt.eval on the words of the call
def body(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +good: Ss.T(Ss.Call.is_good(Ss.Call.eval{v, fs})), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room())), +ws: List<&2, Nt.Wd>, +all: Ss.Here.all(h, Ss.Call.trees(Ss.Call.eval{v, fs}), ws)) -> Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  +g2 = K.and.l(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), good)
  Tk.two(h, Re.Tree.of(v), Re.Frames.tree(fs), ws, l => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), l, Ss.Here.state(h), Ss.Fix.fs(x))), all, +w1 => +wk => +a1 => +hk =>
    Tk.word(h, v, w => Rd.Round(x, Sn.Code.steps(x), 1n, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), [w, wk], Ss.Here.state(h), Ss.Fix.fs(x))), w1, a1, +i => +h1 =>
      code(Fl.Val.is_data(v), v, x, fine, n, fs, h, live, room, i, wk, h1, hk, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), g2), K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), good), {==})))
