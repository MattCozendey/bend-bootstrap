# Drive: the calls of primitives in the whole code
# ================================================
#
# When our solver finds a book, Build compiles it with Cd.Def.whole on each def (Build/proofs/whole.bend). A run of the
# whole code is the whole of the run of the code (W.step.whole, on fine states). The arguments and results of the
# primitives are data of pairs of Q1 (D.K.ctor), which the whole leaves as they are; so K gives for a primitive's call in
# the whole code what it gives in the code (./call_prim.bend's Calls).

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Build/proofs/whole.bend as Bw
import ../../Code/proofs/whole.bend as W
import ../../Code/proofs/kinds.bend as Kc
import ../../Code/proofs/run.bend as Rc
import ../../Code/proofs/fine.bend as Fi
import ../../Code/proofs/book.bend as Bo
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/lin.bend as Li
import ../../../Shared/proofs/kit.bend as Kw
import ./call_on.bend as O

# Values that are whole
# ---------------------

# v has no pair of Q2, also in the code that it holds
def Whole(v: Cd.Val) -> Data:
  {W.Val.all(v) == v : Cd.Val}

def con.whole(+a: Cd.Val, +b: Cd.Val, ha: Whole(a), hb: Whole(b)) -> Whole(Cd.Val.con{a, b}):
  %Equal.sym(Cd.Val, W.Val.all(a), a, ha) : {Cd.Val.con{_, W.Val.all(b)} == Cd.Val.con{a, b} : Cd.Val}
  %Equal.sym(Cd.Val, W.Val.all(b), b, hb) : {Cd.Val.con{a, _} == Cd.Val.con{a, b} : Cd.Val}
  {==}

# The whole code
# --------------

# the call of the whole of a def on whole arguments and frames is the whole of its call
def call.whole(m: Maybe<&2, Cd.Def>, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, hx: Whole(xs), hf: {W.Frames.whole(kf) == kf : List<&2, Cd.Frame>}) ->
  {Cd.Step.call(W.Df.whole(m), xs, kf) == W.Step.whole(Cd.Step.call(m, xs, kf)) : Cd.Step}:
  %hx : {Cd.Step.call(W.Df.whole(m), _, kf) == W.Step.whole(Cd.Step.call(m, xs, kf)) : Cd.Step}
  %hf : {Cd.Step.call(W.Df.whole(m), W.Val.all(xs), _) == W.Step.whole(Cd.Step.call(m, xs, kf)) : Cd.Step}
  W.call(m, xs, kf)

def Step.nx(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.next{_}:
      True{}
    case _:
      False{}

# the place that a run comes to has the kinds
def wp.run(m: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +p: Kc.Dfs(kd, kd), +w: Kc.Wp(s, kd), -t: Cd.State, e: {Cd.State.run(m, kd, s) == Cd.Step.next{t} : Cd.Step}) -> Kc.Ws(t, kd):
  match m s:
    case 0n +s0:
      (%e : Kc.Wp(_, kd); w)
    case 1n+m0 Cd.Step.next{+t0}:
      wp.run(m0, kd, Cd.State.step(kd, t0), p, Rc.step.wp(kd, t0, p, w), t, e)
    case 1n+_ Cd.Step.done{+v}:
      Kw.ff(Kc.Ws(t, kd), Equal.cong(Cd.Step, Bool, Step.nx, Cd.Step.done{v}, Cd.Step.next{t}, e))
    case 1n+_ Cd.Step.stuck{}:
      Kw.ff(Kc.Ws(t, kd), Equal.cong(Cd.Step, Bool, Step.nx, Cd.Step.stuck{}, Cd.Step.next{t}, e))
    case 1n+_ Cd.Step.wrong{}:
      Kw.ff(Kc.Ws(t, kd), Equal.cong(Cd.Step, Bool, Step.nx, Cd.Step.wrong{}, Cd.Step.next{t}, e))

# where K gets from s to v for the frames kf, it gets from the whole of s to the whole of v for the whole of kf, holding as many words
def gets.whole(+kd: List<&2, Cd.Def>, +s: Cd.Step, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +p: Kc.Dfs(kd, kd), +w: Kc.Wp(s, kd), g: O.Gets(kd, s, v, kf)) ->
  O.Gets(W.Defs.whole(kd), W.Step.whole(s), W.Val.all(v), W.Frames.whole(kf)):
  (+m, (+t, (+e, (+st, (+u, (+ew, +le)))))) = g
  +wt = {wp.run(m, kd, s, p, w, t, e) : Kc.Ws(t, kd)}
  (m, (W.State.whole(t), (
    Equal.trans(Cd.Step, Cd.State.run(m, W.Defs.whole(kd), W.Step.whole(s)), W.Step.whole(Cd.State.run(m, kd, s)), Cd.Step.next{W.State.whole(t)}, Bw.run.go(m, kd, s, p, w), Equal.cong(Cd.Step, Cd.Step, W.Step.whole, Cd.State.run(m, kd, s), Cd.Step.next{t}, e)),
    (Equal.trans(Cd.Step, Cd.State.step(W.Defs.whole(kd), W.State.whole(t)), W.Step.whole(Cd.State.step(kd, t)), Cd.Step.ret(W.Val.all(v), W.Frames.whole(kf)), W.step.whole(kd, t, Fi.ws.fine(kd, t, wt)),
      Equal.trans(Cd.Step, W.Step.whole(Cd.State.step(kd, t)), W.Step.whole(Cd.Step.ret(v, kf)), Cd.Step.ret(W.Val.all(v), W.Frames.whole(kf)), Equal.cong(Cd.Step, Cd.Step, W.Step.whole, Cd.State.step(kd, t), Cd.Step.ret(v, kf), st), Equal.sym(Cd.Step, Cd.Step.ret(W.Val.all(v), W.Frames.whole(kf)), W.Step.whole(Cd.Step.ret(v, kf)), W.ret(v, kf)))),
     (u, (Equal.trans(Maybe<&2, Nat>, Sp.State.words(W.Defs.whole(kd), W.State.whole(t)), Sp.State.words(kd, t), Some{u}, W.words.whole(kd, t), ew),
       (%Equal.sym(Nat, Sp.Val.words(W.Val.all(v), False{}), Sp.Val.words(v, False{}), W.vwords(v, False{})) : Li.Le(Nat.add(_, Sp.Frames.words(W.Frames.whole(kf))), u);
        (%Equal.sym(Nat, Sp.Frames.words(W.Frames.whole(kf)), Sp.Frames.words(kf), W.fwords(kf)) : Li.Le(Nat.add(Sp.Val.words(v, False{}), _), u); le))))))))

# Calls of primitives
# -------------------

# K gives r for the call of k on the live arguments xs, in the whole code of ds
def Calls.w(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +xs: Cd.Val, +r: Cd.Val) -> Data:
  O.Gets(W.Defs.whole(Nv.Book.code(ds)), Cd.Step.call(Cd.Def.find(W.Defs.whole(Nv.Book.code(ds)), k), xs, kf), r, kf)

# FACT: a call that gives r in the code gives r in the whole code, where its arguments, r and the frames are whole
def calls.whole(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +kf: List<&2, Cd.Frame>, +xs: Cd.Val, +r: Cd.Val, hx: Whole(xs), hr: Whole(r), +hf: {W.Frames.whole(kf) == kf : List<&2, Cd.Frame>},
  +w: Kc.Wp(Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, kf), Nv.Book.code(ds)), c: O.Gets(Nv.Book.code(ds), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, kf), r, kf)) -> Calls.w(ds, k, kf, xs, r):
  %W.find(Nv.Book.code(ds), k) : O.Gets(W.Defs.whole(Nv.Book.code(ds)), Cd.Step.call(_, xs, kf), r, kf)
  %Equal.sym(Cd.Step, Cd.Step.call(W.Df.whole(Cd.Def.find(Nv.Book.code(ds), k)), xs, kf), W.Step.whole(Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, kf)), call.whole(Cd.Def.find(Nv.Book.code(ds), k), xs, kf, hx, hf)) : O.Gets(W.Defs.whole(Nv.Book.code(ds)), _, r, kf)
  %hr : O.Gets(W.Defs.whole(Nv.Book.code(ds)), W.Step.whole(Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, kf)), _, kf)
  %hf : O.Gets(W.Defs.whole(Nv.Book.code(ds)), W.Step.whole(Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, kf)), W.Val.all(r), _)
  gets.whole(Nv.Book.code(ds), Cd.Step.call(Cd.Def.find(Nv.Book.code(ds), k), xs, kf), r, kf, Bo.book.k(ds), w, c)
