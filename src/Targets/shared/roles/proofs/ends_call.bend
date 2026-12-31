# A call that the program needs ends in a helper
# ==============================================
#
# bs: the blocks of the program, cs: those of a role, which has the blocks that Select makes of bs, and then the cuts and the hook. FACT hooked: a call that ends in the
# program, over a real frame, comes back to the hook in a helper, and is stuck there, in a number of steps that does not depend on its values. FACT cut: so does the cut
# whose code comes to this call.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Native/proofs/one.bend as Oc
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../cut.bend as Cu
import ./code_size.bend as Z
import ./cut_found.bend as F
import ./cut_quiet.bend as Q
import ./cut_short.bend as Sh
import ./ends_place.bend as E
import ./more_run.bend as M
import ./steps_bound.bend as Sb
import ./value_flow.bend as V

# The call comes back to the hook
# -------------------------------

def later.over(+i: Nat, +k: Nat, +n: Nat, +cs: Z.Bs(), +s: Fl.Step, +t: Fl.Step, +l: Z.Le(i, k), +h: {Fl.State.run(i, cs, s) == t : Fl.Step}, +o: Z.Over(Fl.State.run(n, cs, t))) -> Z.Over(Fl.State.run(Nat.add(k, n), cs, s)):
  Sb.less(Nat.add(i, n), Nat.add(k, n), cs, s, (%K.add.comm(n, i) : Z.Le(_, Nat.add(k, n)); %K.add.comm(n, k) : Z.Le(Nat.add(n, i), _); K.le.mono(n, i, k, l)),
    (%Equal.sym(Fl.Step, Fl.State.run(Nat.add(i, n), cs, s), Fl.State.run(n, cs, Fl.State.run(i, cs, s)), Rf.run.add(i, n, cs, s)) : Z.Over(_); (%Equal.sym(Fl.Step, Fl.State.run(i, cs, s), t, h) : Z.Over(Fl.State.run(n, cs, _)); o)))

def hook.ret(+cs: Z.Bs(), +hk: V.Has.hook(cs), +y: Fl.Val) -> {Fl.Step.ret(cs, y, [V.Hook()]) == V.At(Fl.Code.stuck{}, Fl.Val.nil{}, y) : Fl.Step}:
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(cs, Cu.Hook.fn()), Some{Fl.Block{Cu.Hook.fn(), Fl.Way.frame{}, 1n, Fl.Code.stuck{}}}, hk) : {Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{y, Fl.Val.nil{}}, Nil{}) == V.At(Fl.Code.stuck{}, Fl.Val.nil{}, y) : Fl.Step}
  {==}

# the hook gets the value y and is stuck
def hook.over(+m: Nat, +cs: Z.Bs(), +t: Fl.Step, +y: Fl.Val, +h: {Fl.State.run(m, cs, t) == V.At(Fl.Code.stuck{}, Fl.Val.nil{}, y) : Fl.Step}) -> Z.Over(Fl.State.run(1n+m, cs, t)):
  %K.add.comm(m, 1n) : Z.Over(Fl.State.run(_, cs, t))
  later.over(m, m, 1n, cs, t, V.At(Fl.Code.stuck{}, Fl.Val.nil{}, y), K.le.refl(m), h, {==})

def hook.stage(h: Nc.Stage, +m: Nat, +n: Nat, +cs: Z.Bs(), +hk: V.Has.hook(cs), +s: Fl.Step, +t: Fl.Step, +g: Fl.Frame, +fs: Z.Fs(), +a: A.T(Nc.Stage.is_after(h, m, n)), +en: E.Ends(n, cs, s),
  real: Nc.Stage.holds(h, cs, Con{g, fs}, Fl.State.run(m, cs, s)), hook: Nc.Stage.holds(h, cs, [V.Hook()], Fl.State.run(m, cs, t))) -> Z.Over(Fl.State.run(1n+n, cs, t)):
  match h:
    case Nc.Stage.more{}:
      E.more.end(Z.Over(Fl.State.run(1n+n, cs, t)), n, cs, Con{g, fs}, s, en, (%K.eq.nat(m, n, a) : Nc.Stage.holds(Nc.Stage.more{}, cs, Con{g, fs}, Fl.State.run(_, cs, s)); real))
    case Nc.Stage.back{+y}:
      Sb.less(1n+m, 1n+n, cs, t, a, hook.over(m, cs, t, y, Equal.trans(Fl.Step, Fl.State.run(m, cs, t), Fl.Step.ret(cs, y, [V.Hook()]), V.At(Fl.Code.stuck{}, Fl.Val.nil{}, y), hook, hook.ret(cs, hk, y))))
    case Nc.Stage.stuck{}:
      Sb.less(m, 1n+n, cs, t, K.le.trans(m, n, 1n+n, a, Z.le.up(n)), Sb.end.over(m, cs, t, Fl.Step.stuck{}, hook, {==}))
    case Nc.Stage.wrong{}:
      Sb.less(m, 1n+n, cs, t, K.le.trans(m, n, 1n+n, a, Z.le.up(n)), Sb.end.over(m, cs, t, Fl.Step.wrong{}, hook, {==}))

# LEMMA: c ends with the values u over the frame g after n steps. With the values e over the hook it ends one step later. The holes hs are not used
def hooked(+n: Nat, +cs: Z.Bs(), +hk: V.Has.hook(cs), +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +s: A.Same(hs, e, u), +g: Fl.Frame, +fs: Z.Fs(), +en: E.Ends(n, cs, Wa.St(c, u, Con{g, fs}))) ->
  Z.Over(Fl.State.run(1n+n, cs, Wa.St(c, e, [V.Hook()]))):
  hook.stage(Cc.stage.of(cs, n, c, e, hs, Nil{}, Oc.one(cs, n, c, e, hs, Nil{}, q)), Cc.stage.steps(cs, n, c, e, hs, Nil{}, Oc.one(cs, n, c, e, hs, Nil{}, q)), n, cs, hk, Wa.St(c, u, Con{g, fs}), Wa.St(c, e, [V.Hook()]), g, fs,
    Cc.stage.after(cs, n, c, e, hs, Nil{}, Oc.one(cs, n, c, e, hs, Nil{}, q)), en, Cc.stage.at(cs, n, c, e, hs, Nil{}, Oc.one(cs, n, c, e, hs, Nil{}, q), u, s, g, fs),
    Cc.stage.at(cs, n, c, e, hs, Nil{}, Oc.one(cs, n, c, e, hs, Nil{}, q), e, A.same.refl(hs, e), V.Hook(), Nil{}))

# the start of the call r, with the holes that nobody uses
def Started(+n: Nat, +cs: Z.Bs(), r: Nc.Beside) -> Data:
  match r:
    case Nc.Beside{+c, +e, _, _, _, _}:
      Z.Over(Fl.State.run(1n+n, cs, Wa.St(c, e, [V.Hook()])))

# The cut comes to the call
# -------------------------

# LEMMA: c2 is the cut whose run comes to r, and k is as much as its instructions
def cut(+n: Nat, +k: Nat, +cs: Z.Bs(), +c2: Fl.Code, +v: Fl.Val, r: Nc.Beside, +l: Z.Le(Sh.Long(c2), k), h: Sh.Found(cs, c2, v, Cu.End.call{}, r, Nil{}, [V.Hook()]), +o: Started(n, cs, r)) -> Z.Over(Fl.State.run(Nat.add(k, 1n+n), cs, Wa.St(c2, v, [V.Hook()]))):
  match r:
    case Nc.Beside{+c, +e, +hs, +g, +gs, +js}:
      (_, (+i, (+l2, +q))) = h
      later.over(i, k, 1n+n, cs, Wa.St(c2, v, [V.Hook()]), Wa.St(c, e, [V.Hook()]), K.le.trans(i, Sh.Long(c2), k, l2, l), q, o)

# a cut has no more instructions than its size
def long.size(c: Fl.Code) -> Z.Le(Sh.Long(c), Z.Size(c)):
  match c:
    case Fl.Code.op{_, +b}:
      long.size(b)
    case Fl.Code.open{_, +b}:
      long.size(b)
    case Fl.Code.split{_, _, +d}:
      long.size(d)
    case Fl.Code.unpair{_, +b}:
      long.size(b)
    case Fl.Code.pair{_, _, +d}:
      long.size(d)
    case Fl.Code.data{_, +b}:
      long.size(b)
    case Fl.Code.rfl{_, +b}:
      long.size(b)
    case Fl.Code.norm{_, +b}:
      long.size(b)
    case Fl.Code.push{_, _, +d}:
      K.le.of_zero(Z.Size(d))
    case Fl.Code.mat{_, _, _, _}:
      {==}
    case Fl.Code.arm{_, _, _, _, _, _}:
      {==}
    case Fl.Code.more{_, _, _}:
      {==}
    case Fl.Code.num{_, _, _, _}:
      {==}
    case Fl.Code.test{_, _, _, _, _}:
      {==}
    case Fl.Code.len{_, _, _}:
      {==}
    case Fl.Code.at{_, _, _, _, _}:
      {==}
    case Fl.Code.put{_, _, _, _, _, _}:
      {==}
    case Fl.Code.ret{_}:
      {==}
    case Fl.Code.eval{_}:
      {==}
    case Fl.Code.app{_, _, _}:
      {==}
    case Fl.Code.apply{_, _, _}:
      {==}
    case Fl.Code.jump{_, _}:
      {==}
    case Fl.Code.min{_, _}:
      {==}
    case Fl.Code.stuck{}:
      {==}

# a frame with the same code gets the values v, but a number of values that it does not take
def start(ok: Bool, +n: Nat, +k: Nat, +cs: Z.Bs(), +c2: Fl.Code, +v: Fl.Val, +r: Nc.Beside, +l: Z.Le(Sh.Long(c2), k), h: Sh.Found(cs, c2, v, Cu.End.call{}, r, Nil{}, [V.Hook()]), +o: Started(n, cs, r)) -> Z.Over(Fl.State.run(Nat.add(k, 1n+n), cs, Fl.Step.start(ok, c2, v, [V.Hook()]))):
  match ok:
    case True{}:
      cut(n, k, cs, c2, v, r, l, h, o)
    case False{}:
      Z.over.stays(Nat.add(k, 1n+n), cs, Fl.Step.wrong{}, {==})

# FACT: the helper that has the cut c2 under the name g, and starts it with the values us
def app(+n: Nat, +k: Nat, +cs: Z.Bs(), +w: Z.Whole(cs, k), +g: Nt.Fn, +a: Nat, +c2: Fl.Code, +us: Fl.Val, +x: Fl.Val, +r: Nc.Beside, +at: {Fl.Block.find(cs, g) == Some{Fl.Block{g, Fl.Way.fun{False{}}, a, c2}} : Maybe<&2, Fl.Block>},
  h: Sh.Found(cs, c2, Fl.Val.con{x, us}, Cu.End.call{}, r, Nil{}, [V.Hook()]), +o: Started(n, cs, r)) -> Z.Over(Fl.State.run(Nat.add(k, 1n+n), cs, Fl.Step.app(cs, False{}, Fl.Val.fun{g, us}, x, [V.Hook()]))):
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(cs, g), Some{Fl.Block{g, Fl.Way.fun{False{}}, a, c2}}, at) : Z.Over(Fl.State.run(Nat.add(k, 1n+n), cs, Fl.Step.app.enter(_, False{}, Fl.Val.con{x, us}, [V.Hook()])))
  start(Nat.is_eq(a, Fl.Val.length(Fl.Val.con{x, us})), n, k, cs, c2, Fl.Val.con{x, us}, r, K.le.trans(Sh.Long(c2), Z.Size(c2), k, long.size(c2),
    (%at : Z.Le(Z.Block.size(_), k); Z.found(cs, k, w, g))), h, o)
