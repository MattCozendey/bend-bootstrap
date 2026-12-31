# The value that comes to the hook, seen in the end of a run
# ==========================================================
#
# Two runs that end in the same way are not in the same state before. So the hook is a block here that ends the run
# with its value in a function: then the end says the value, whatever it is. A role has its own function in place of the
# hook, and nothing is said here of what comes after it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../cut.bend as Cu
import ./more_run.bend as M
import ./value_flow.bend as V

def Show.code() -> Fl.Code:
  Fl.Code.op{Fl.Op.fun{Cu.Hook.fn(), [Fl.Atom.loc{0n}]}, Fl.Code.ret{Fl.Atom.loc{1n}}}

def Show() -> Fl.Block:
  Fl.Block{Cu.Hook.fn(), Fl.Way.frame{}, 1n, Show.code()}

def Shows(+cs: M.Bs()) -> Data:
  {Fl.Block.find(cs, Cu.Hook.fn()) == Some{Show()} : Maybe<&2, Fl.Block>}

def Hook() -> Fl.Frame:
  Fl.Frame{Cu.Hook.fn(), Fl.Val.nil{}}

def End(+y: Fl.Val) -> Fl.Step:
  Fl.Step.done{Fl.Val.fun{Cu.Hook.fn(), Fl.Val.con{y, Fl.Val.nil{}}}}

def end.value(s: Fl.Step) -> Fl.Val:
  match s:
    case Fl.Step.done{Fl.Val.fun{_, Fl.Val.con{y, _}}}:
      y
    case _:
      Fl.Val.nil{}

def is_done(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.done{_}:
      True{}
    case _:
      False{}

# the value y comes to the hook
def At(+y: Fl.Val) -> Fl.Step:
  V.At(Show.code(), Fl.Val.nil{}, y)

def comes(+cs: M.Bs(), +h: Shows(cs), +y: Fl.Val) -> V.Eq(Fl.Step.ret(cs, y, [Hook()]), At(y)):
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(cs, Cu.Hook.fn()), Some{Show()}, h) : V.Eq(Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{y, Fl.Val.nil{}}, Nil{}), At(y))
  {==}

def at.end(+cs: M.Bs(), +y: Fl.Val) -> V.Eq(Fl.State.run(2n, cs, At(y)), End(y)):
  {==}

def show.end(+cs: M.Bs(), +h: Shows(cs), +y: Fl.Val) -> V.Eq(Fl.State.run(2n, cs, Fl.Step.ret(cs, y, [Hook()])), End(y)):
  %Equal.sym(Fl.Step, Fl.Step.ret(cs, y, [Hook()]), At(y), comes(cs, h, y)) : V.Eq(Fl.State.run(2n, cs, _), End(y))
  {==}

def done.stays(m: Nat, +cs: M.Bs(), +y: Fl.Val) -> V.Eq(Fl.State.run(m, cs, End(y)), End(y)):
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run.then(+n: Nat, +m: Nat, +bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +u: Fl.Step, e: V.Eq(Fl.State.run(n, bs, s), t), h: V.Eq(Fl.State.run(m, bs, t), u)) -> V.Eq(Fl.State.run(Nat.add(n, m), bs, s), u):
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(n, m), bs, s), Fl.State.run(m, bs, Fl.State.run(n, bs, s)), u, Rf.run.add(n, m, bs, s),
    (%Equal.sym(Fl.Step, Fl.State.run(n, bs, s), t, e) : V.Eq(Fl.State.run(m, bs, _), u); h))

# two ends of one run are one
def both.end(+n: Nat, +m: Nat, +bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +u: Fl.Step, e: V.Eq(Fl.State.run(n, bs, s), t), h: V.Eq(Fl.State.run(m, bs, s), u), te: V.Eq(Fl.State.run(m, bs, t), t), ue: V.Eq(Fl.State.run(n, bs, u), u)) -> V.Eq(t, u):
  Equal.trans(Fl.Step, t, Fl.State.run(Nat.add(n, m), bs, s), u, Equal.sym(Fl.Step, Fl.State.run(Nat.add(n, m), bs, s), t, run.then(n, m, bs, s, t, t, e, te)),
    (%K.add.comm(m, n) : V.Eq(Fl.State.run(_, bs, s), u); run.then(m, n, bs, s, u, u, h, ue)))

def done.not(-G: Type, -y: Fl.Val, -t: Fl.Step, e: V.Eq(t, End(y)), f: {is_done(t) == False{} : Bool}) -> G:
  K.ft(G, (%Equal.cong(Fl.Step, Bool, s => is_done(s), t, End(y), e) : {_ == False{} : Bool}; f))

# The call gives the value to other frames, too
# ---------------------------------------------

def Back(+bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +t: Fl.Frame, +y: Fl.Val) -> Data:
  A.Ex(Nat, i => V.Eq(Fl.State.run(i, bs, Wa.St(c, e, [t])), Fl.Step.ret(bs, y, [t])))

def more.not(-G: Type, +bs: M.Bs(), +s: Fl.Step, +y: Fl.Val, h: Nc.Stage.holds(Nc.Stage.more{}, bs, [Hook()], s), e: V.Eq(s, End(y))) -> G:
  (+c, (+v, (+js, q))) = h
  done.not(G, y, Fl.Step.next{Fl.State{c, v, List.append(&2, Fl.Frame, js, [Hook()])}}, (%q : V.Eq(_, End(y)); e), {==})

def show.other(h: Nc.Stage, +m: Nat, +n: Nat, +bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +t: Fl.Frame, +y: Fl.Val, +sh: Shows(bs), +a: A.T(Nc.Stage.is_after(h, m, n)),
  hg: V.Holds(h, m, bs, c, e, Hook(), Nil{}), ht: V.Holds(h, m, bs, c, e, t, Nil{}), +hn: V.Eq(Fl.State.run(n, bs, Wa.St(c, e, [Hook()])), End(y))) -> Back(bs, c, e, t, y):
  match h:
    case Nc.Stage.more{}:
      more.not(Back(bs, c, e, t, y), bs, Fl.State.run(m, bs, Wa.St(c, e, [Hook()])), y, hg, (%Equal.sym(Nat, m, n, K.eq.nat(m, n, a)) : V.Eq(Fl.State.run(_, bs, Wa.St(c, e, [Hook()])), End(y)); hn))
    case Nc.Stage.back{+z}:
      (m, (%Equal.cong(Fl.Step, Fl.Val, s => end.value(s), End(z), End(y), both.end(Nat.add(m, 2n), n, bs, Wa.St(c, e, [Hook()]), End(z), End(y),
        run.then(m, 2n, bs, Wa.St(c, e, [Hook()]), Fl.Step.ret(bs, z, [Hook()]), End(z), hg, show.end(bs, sh, z)), hn, done.stays(n, bs, z), done.stays(Nat.add(m, 2n), bs, y))) :
        V.Eq(Fl.State.run(m, bs, Wa.St(c, e, [t])), Fl.Step.ret(bs, _, [t])); ht))
    case Nc.Stage.stuck{}:
      done.not(Back(bs, c, e, t, y), y, Fl.Step.stuck{}, both.end(m, n, bs, Wa.St(c, e, [Hook()]), Fl.Step.stuck{}, End(y), hg, hn, V.run.stuck(n, bs), done.stays(m, bs, y)), {==})
    case Nc.Stage.wrong{}:
      done.not(Back(bs, c, e, t, y), y, Fl.Step.wrong{}, both.end(m, n, bs, Wa.St(c, e, [Hook()]), Fl.Step.wrong{}, End(y), hg, hn, Wa.run.wrong(n, bs), done.stays(m, bs, y)), {==})

# when the run on the hook ends with y, the call gives y
def gives(+bs: M.Bs(), +ms: M.Bs(), +ha: V.Has.app(bs), +sh: Shows(M.More(bs, ms)), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +f: Fl.Frame, +fs: Ac.Fs(), s: V.Safe(bs, c, e, f, fs), +n: Nat, +y: Fl.Val,
  +h: V.Eq(Fl.State.run(n, M.More(bs, ms), Wa.St(c, e, [Hook()])), End(y))) -> V.Gives(bs, c, e, y):
  V.back.gives(bs, ms, ha, c, e, hs, q, f, fs, s, y, show.other(V.Way(M.More(bs, ms), n, c, e, hs, q), V.Count(M.More(bs, ms), n, c, e, hs, q), n, M.More(bs, ms), c, e, V.T(), y, sh,
    V.kind.after(M.More(bs, ms), n, c, e, hs, q), V.kind.at(M.More(bs, ms), n, c, e, hs, q, Hook(), Nil{}), V.kind.at(M.More(bs, ms), n, c, e, hs, q, V.T(), Nil{}), h))

# The run on the hook is not wrong
# --------------------------------

def at.fine(i: Nat, +bs: M.Bs(), +y: Fl.Val) -> V.Fine(Fl.State.run(i, bs, At(y))):
  match i:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+j):
      V.fine.to(Fl.State.run(2n+j, bs, At(y)), End(y), done.stays(j, bs, y), {==})

def stage.fine(h: Nc.Stage, +m: Nat, +n: Nat, +bs: M.Bs(), +c: Fl.Code, +e: Fl.Val, +f: Fl.Frame, +fs: Ac.Fs(), +sh: Shows(bs), +a: A.T(Nc.Stage.is_after(h, m, n)),
  hg: V.Holds(h, m, bs, c, e, Hook(), Nil{}), hf: V.Holds(h, m, bs, c, e, f, fs), w: V.Eq(Fl.State.run(m, bs, Wa.St(c, e, Con{f, fs})), Fl.Step.wrong{}) -> Empty) -> V.Fine(Fl.State.run(n, bs, Wa.St(c, e, [Hook()]))):
  match h:
    case Nc.Stage.more{}:
      %K.eq.nat(m, n, a) : V.Fine(Fl.State.run(_, bs, Wa.St(c, e, [Hook()])))
      V.next.fine(bs, [Hook()], Fl.State.run(m, bs, Wa.St(c, e, [Hook()])), hg)
    case Nc.Stage.back{+y}:
      V.still.fine(m, n, bs, Wa.St(c, e, [Hook()]), At(y), a, Equal.trans(Fl.Step, Fl.State.run(m, bs, Wa.St(c, e, [Hook()])), Fl.Step.ret(bs, y, [Hook()]), At(y), hg, comes(bs, sh, y)), +i => at.fine(i, bs, y))
    case Nc.Stage.stuck{}:
      V.still.fine(m, n, bs, Wa.St(c, e, [Hook()]), Fl.Step.stuck{}, a, hg, +i => V.fine.to(Fl.State.run(i, bs, Fl.Step.stuck{}), Fl.Step.stuck{}, V.run.stuck(i, bs), {==}))
    case Nc.Stage.wrong{}:
      Empty.absurd(V.Fine(Fl.State.run(n, bs, Wa.St(c, e, [Hook()]))), w(hf))

def fine(+bs: M.Bs(), +ms: M.Bs(), +sh: Shows(M.More(bs, ms)), +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +f: Fl.Frame, +fs: Ac.Fs(), s: V.Safe(bs, c, e, f, fs), +n: Nat) ->
  V.Fine(Fl.State.run(n, M.More(bs, ms), Wa.St(c, e, [Hook()]))):
  stage.fine(V.Way(M.More(bs, ms), n, c, e, hs, q), V.Count(M.More(bs, ms), n, c, e, hs, q), n, M.More(bs, ms), c, e, f, fs, sh, V.kind.after(M.More(bs, ms), n, c, e, hs, q),
    V.kind.at(M.More(bs, ms), n, c, e, hs, q, Hook(), Nil{}), V.kind.at(M.More(bs, ms), n, c, e, hs, q, f, fs),
    V.safe.more(bs, ms, c, e, f, fs, V.Count(M.More(bs, ms), n, c, e, hs, q), V.fine.of(Fl.State.run(V.Count(M.More(bs, ms), n, c, e, hs, q), bs, Wa.St(c, e, Con{f, fs})), s(V.Count(M.More(bs, ms), n, c, e, hs, q)))))
