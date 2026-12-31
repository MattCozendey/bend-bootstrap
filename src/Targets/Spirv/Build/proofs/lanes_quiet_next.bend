# The next step of a helper with holes is as good as that of the owner
# ====================================================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/terms.bend as Te
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Native/proofs/waits.bend as Wt
import ../../../../Compiler/Native/proofs/reach.bend as Re
import ../../../../Compiler/Native/proofs/same.bend as Sa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_atoms.bend as Sm
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ../../../../Compiler/Select/forks.bend as Fk
import ./lanes_quiet_way.bend as Q
import ./lanes_quiet.bend as S

def Good(+s: Fl.Step, +r: Fl.Step) -> Data:
  A.T(S.Step.is_as_good(s, r))

def good.wrong(s: Fl.Step) -> Good(s, Fl.Step.wrong{}):
  match s:
    case Fl.Step.wrong{}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.next{_}:
      {==}
    case Fl.Step.done{_}:
      {==}

# The owner's values e and the helper's u, with the holes hs. fs and gs: their frames
def Rel(+c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs()) -> Data:
  K.P2(A.Same(hs, e, u), K.P2(Te.Terms(True{}, e, u), K.P2(A.T(S.Frames.are_like(fs, gs)), Q.Ok(c, Fl.Val.length(e), hs))))

# Steps out of a block
# --------------------

def start.good(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +ws: Fl.Val, +fs: P.Fs(), +gs: P.Fs()) -> Good(Fl.Step.start(ok, c, ws, gs), Fl.Step.start(ok, c, vs, fs)):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def enter.good(b: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +ws: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), n: {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat}) ->
  Good(Fl.Step.enter(b, w, ws, gs), Fl.Step.enter(b, w, vs, fs)):
  match b:
    case Some{Fl.Block{+f, +w2, +k, +c}}:
      %n : Good(Fl.Step.start(Fl.Way.is_eq(w2, w) && Nat.is_eq(k, _), c, ws, gs), Fl.Step.start(Fl.Way.is_eq(w2, w) && Nat.is_eq(k, Fl.Val.length(vs)), c, vs, fs))
      start.good(Fl.Way.is_eq(w2, w) && Nat.is_eq(k, Fl.Val.length(vs)), c, vs, ws, fs, gs)
    case None{}:
      {==}

def like.nil(x: Fl.Frame, +r: P.Fs(), h: A.T(S.Frames.are_like(Con{x, r}, Nil{}))) -> {False{} == True{} : Bool}:
  match x:
    case Fl.Frame{_, _}:
      h

def ret.good(+bs: P.Bls(), +v: Fl.Val, +w: Fl.Val, fs: P.Fs(), gs: P.Fs(), +l: A.T(S.Frames.are_like(fs, gs))) -> Good(Fl.Step.ret(bs, w, gs), Fl.Step.ret(bs, v, fs)):
  match fs gs:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +s}:
      K.ff(Good(Fl.Step.ret(bs, w, Con{y, s}), Fl.Step.ret(bs, v, Nil{})), l)
    case Con{+x, +r} Nil{}:
      K.ff(Good(Fl.Step.ret(bs, w, Nil{}), Fl.Step.ret(bs, v, Con{x, r})), like.nil(x, r, l))
    case Con{Fl.Frame{+f, +vs}, +r} Con{Fl.Frame{+g, +ws}, +s}:
      +l2 = K.and.l(Nt.Fn.is_eq(f, g) && Nat.is_eq(Fl.Val.length(vs), Fl.Val.length(ws)), S.Frames.are_like(r, s), l)
      %Sa.fn.eq(f, g, K.and.l(Nt.Fn.is_eq(f, g), Nat.is_eq(Fl.Val.length(vs), Fl.Val.length(ws)), l2)) : Good(Fl.Step.ret(bs, w, Con{Fl.Frame{_, ws}, s}), Fl.Step.ret(bs, v, Con{Fl.Frame{f, vs}, r}))
      enter.good(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{v, vs}, Fl.Val.con{w, ws}, r, s,
        Equal.cong(Nat, Nat, z => 1n+z, Fl.Val.length(vs), Fl.Val.length(ws), K.eq.nat(Fl.Val.length(vs), Fl.Val.length(ws), K.and.r(Nt.Fn.is_eq(f, g), Nat.is_eq(Fl.Val.length(vs), Fl.Val.length(ws)), l2))))

def app.if.good(b: Bool, ok: Bool, +c: Fl.Code, +vs: Fl.Val, +ws: Fl.Val, +fs: P.Fs(), +gs: P.Fs()) -> Good(Fl.Step.app.if(b, ok, c, ws, gs), Fl.Step.app.if(b, ok, c, vs, fs)):
  match b:
    case True{}:
      start.good(ok, c, vs, ws, fs, gs)
    case False{}:
      {==}

def app.enter.good(b: Maybe<&2, Fl.Block>, +d: Bool, +vs: Fl.Val, +ws: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), n: {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat}) ->
  Good(Fl.Step.app.enter(b, d, ws, gs), Fl.Step.app.enter(b, d, vs, fs)):
  match b:
    case Some{Fl.Block{+f, Fl.Way.fun{+d2}, +k, +c}}:
      %n : Good(Fl.Step.app.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(k, _), c, ws, gs), Fl.Step.app.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(k, Fl.Val.length(vs)), c, vs, fs))
      app.if.good(Nt.Bool.is_eq(d, d2), Nat.is_eq(k, Fl.Val.length(vs)), c, vs, ws, fs, gs)
    case Some{Fl.Block{+f, Fl.Way.run{}, +k, +c}}:
      {==}
    case Some{Fl.Block{+f, Fl.Way.exp{}, +k, +c}}:
      {==}
    case Some{Fl.Block{+f, Fl.Way.frame{}, +k, +c}}:
      {==}
    case None{}:
      {==}

def app.good(+bs: P.Bls(), +d: Bool, f: Fl.Val, +x: Fl.Val, +y: Fl.Val, +fs: P.Fs(), +gs: P.Fs()) -> Good(Fl.Step.app(bs, d, f, y, gs), Fl.Step.app(bs, d, f, x, fs)):
  match f:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{+g, +vs}:
      app.enter.good(Fl.Block.find(bs, g), d, Fl.Val.con{x, vs}, Fl.Val.con{y, vs}, fs, gs, {==})
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def apply.if.good(dead: Bool, t: Bool, +bs: P.Bls(), +f: Fl.Val, +x: Fl.Val, +fs: P.Fs(), +gs: P.Fs()) -> Good(Fl.Step.apply.if(dead, t, bs, f, x, gs), Fl.Step.apply.if(dead, t, bs, f, x, fs)):
  match dead t:
    case True{} True{}:
      app.good(bs, True{}, f, x, x, fs, gs)
    case True{} False{}:
      app.good(bs, True{}, f, x, x, fs, gs)
    case False{} False{}:
      app.good(bs, False{}, f, x, x, fs, gs)
    case False{} True{}:
      {==}

def apply.good(+bs: P.Bls(), +t: Bool, +f: Fl.Val, xs: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), l: A.T(S.Frames.are_like(fs, gs))) -> Good(Fl.Step.apply(bs, t, f, xs, gs), Fl.Step.apply(bs, t, f, xs, fs)):
  match xs:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      ret.good(bs, f, f, fs, gs, l)
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.lab{_}}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.rfl{}}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.opq{}}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.tup{_, _, _}}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.ctor{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.nat{_}}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.u32{_}}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.word{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.odd{_}}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.fun{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.exp{_, _}}:
      {==}
    case Fl.Val.con{Fl.Val.lab{_}, Fl.Val.nil{}}:
      {==}
    case Fl.Val.con{Fl.Val.lab{+q}, Fl.Val.con{+x, +rest}}:
      apply.if.good(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, Fl.Step.apply.rest(t, rest, fs), Fl.Step.apply.rest(t, rest, gs))
    case Fl.Val.con{Fl.Val.rfl{}, _}:
      {==}
    case Fl.Val.con{Fl.Val.opq{}, _}:
      {==}
    case Fl.Val.con{Fl.Val.tup{_, _, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.ctor{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.nat{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.u32{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.word{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.odd{_}, _}:
      {==}
    case Fl.Val.con{Fl.Val.fun{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.exp{_, _}, _}:
      {==}
    case Fl.Val.con{Fl.Val.nil{}, _}:
      {==}
    case Fl.Val.con{Fl.Val.con{_, _}, _}:
      {==}

def min.of.good(m: Maybe<Bk.Term>, +bs: P.Bls(), +fs: P.Fs(), +gs: P.Fs(), l: A.T(S.Frames.are_like(fs, gs))) -> Good(Fl.Step.min.of(m, bs, gs), Fl.Step.min.of(m, bs, fs)):
  match m:
    case Some{Bk.Term.Var{_}}:
      {==}
    case Some{Bk.Term.Ref{_}}:
      {==}
    case Some{Bk.Term.Ann{_, _}}:
      {==}
    case Some{Bk.Term.Let{_, _, _}}:
      {==}
    case Some{Bk.Term.Typ{_}}:
      {==}
    case Some{Bk.Term.Min{_, _}}:
      {==}
    case Some{Bk.Term.All{_, _, _}}:
      {==}
    case Some{Bk.Term.Lam{_, _}}:
      {==}
    case Some{Bk.Term.App{_, _, _}}:
      {==}
    case Some{Bk.Term.Sig{_, _, _}}:
      {==}
    case Some{Bk.Term.Tup{_, _, _}}:
      {==}
    case Some{Bk.Term.Prj{_}}:
      {==}
    case Some{Bk.Term.Enu{_}}:
      {==}
    case Some{Bk.Term.Lab{+k}}:
      ret.good(bs, Fl.Val.lab{k}, Fl.Val.lab{k}, fs, gs, l)
    case Some{Bk.Term.Mat{_, _, _}}:
      {==}
    case Some{Bk.Term.Efq{}}:
      {==}
    case Some{Bk.Term.Eql{_, _, _}}:
      {==}
    case Some{Bk.Term.Rfl{}}:
      {==}
    case Some{Bk.Term.Rwt{_, _, _}}:
      {==}
    case None{}:
      {==}


def min.good(+bs: P.Bls(), x: Fl.Val, y: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), l: A.T(S.Frames.are_like(fs, gs))) -> Good(Fl.Step.min(x, y, bs, gs), Fl.Step.min(x, y, bs, fs)):
  match x y:
    case Fl.Val.lab{+i} Fl.Val.lab{+j}:
      min.of.good(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), bs, fs, gs, l)
    case Fl.Val.lab{_} Fl.Val.rfl{}:
      {==}
    case Fl.Val.lab{_} Fl.Val.opq{}:
      {==}
    case Fl.Val.lab{_} Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.lab{_} Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.lab{_} Fl.Val.nat{_}:
      {==}
    case Fl.Val.lab{_} Fl.Val.u32{_}:
      {==}
    case Fl.Val.lab{_} Fl.Val.word{_, _}:
      {==}
    case Fl.Val.lab{_} Fl.Val.odd{_}:
      {==}
    case Fl.Val.lab{_} Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.lab{_} Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.lab{_} Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{_} Fl.Val.con{_, _}:
      {==}
    case Fl.Val.rfl{} _:
      {==}
    case Fl.Val.opq{} _:
      {==}
    case Fl.Val.tup{_, _, _} _:
      {==}
    case Fl.Val.ctor{_, _} _:
      {==}
    case Fl.Val.nat{_} _:
      {==}
    case Fl.Val.u32{_} _:
      {==}
    case Fl.Val.word{_, _} _:
      {==}
    case Fl.Val.odd{_} _:
      {==}
    case Fl.Val.fun{_, _} _:
      {==}
    case Fl.Val.exp{_, _} _:
      {==}
    case Fl.Val.nil{} _:
      {==}
    case Fl.Val.con{_, _} _:
      {==}
# A step that looks at its values first
# -------------------------------------

def gate.good(b: Bool, b2: Bool, +r: Fl.Step, +s: Fl.Step, f: A.T(b) -> A.T(b2), h: Good(s, r)) -> Good(Ac.Gate(b2, s), Ac.Gate(b, r)):
  match b b2:
    case False{} True{}:
      good.wrong(s)
    case False{} False{}:
      {==}
    case True{} True{}:
      h
    case True{} False{}:
      K.ff(Good(Fl.Step.wrong{}, r), f({==}))

# the same values are there
def Both(m: A.MV(), n: A.MV()) -> Data:
  {Te.Has(m) == Te.Has(n) : Bool}

def with.good(m: A.MV(), n: A.MV(), -f: Fl.Val -> Fl.Step, -g: Fl.Val -> Fl.Step, h: Both(m, n), bad: @+w: Fl.Val -> Good(g(w), Fl.Step.wrong{}), k: @+v: Fl.Val -> @+w: Fl.Val -> Good(g(w), f(v))) -> Good(Fl.Step.with(n, g), Fl.Step.with(m, f)):
  match m n:
    case Some{+v} Some{+w}:
      k(v, w)
    case None{} Some{+w}:
      bad(w)
    case None{} None{}:
      {==}
    case Some{+v} None{}:
      K.ft(Good(Fl.Step.wrong{}, f(v)), h)

# Two alike values of an atom
# ---------------------------

def ret.fine(+e: Fl.Val, +u: Fl.Val, +a: Fl.Atom, fs: P.Fs(), gs: P.Fs(), +l: A.T(S.Frames.are_like(fs, gs)), ts: Te.Terms(True{}, e, u), h: A.T(Fl.Ret.is_fine(e, a, fs))) -> A.T(Fl.Ret.is_fine(u, a, gs)):
  match fs gs:
    case Nil{} Nil{}:
      Te.atom.term(True{}, e, u, a, ts, {==}, h)
    case Nil{} Con{+y, +s}:
      K.ff(A.T(True{}), l)
    case Con{+x, +r} Nil{}:
      K.ff(A.T(Fl.Ret.is_fine(u, a, Nil{})), like.nil(x, r, l))
    case Con{+x, +r} Con{+y, +s}:
      {==}

# the step of c with the values u is as good as the one with e
def Keeps(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs()) -> Data:
  Good(Fl.State.step(bs, Fl.State{c, u, gs}), Fl.State.step(bs, Fl.State{c, e, fs}))

def gated(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), h: Good(Ac.Gate(Fl.State.is_fine(Fl.State{c, u, gs}), Fl.State.step.of(bs, Fl.State{c, u, gs})), Ac.Gate(Fl.State.is_fine(Fl.State{c, e, fs}), Fl.State.step.of(bs, Fl.State{c, e, fs})))) ->
  Keeps(bs, c, e, u, fs, gs):
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, u, gs}), Ac.Gate(Fl.State.is_fine(Fl.State{c, u, gs}), Fl.State.step.of(bs, Fl.State{c, u, gs})), Ac.step.gate(bs, Fl.State{c, u, gs})) : Good(_, Fl.State.step(bs, Fl.State{c, e, fs}))
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, fs}), Ac.Gate(Fl.State.is_fine(Fl.State{c, e, fs}), Fl.State.step.of(bs, Fl.State{c, e, fs})), Ac.step.gate(bs, Fl.State{c, e, fs})) :
    Good(Ac.Gate(Fl.State.is_fine(Fl.State{c, u, gs}), Fl.State.step.of(bs, Fl.State{c, u, gs})), _)
  h

def ret.keeps(+bs: P.Bls(), +a: Fl.Atom, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +s: A.Same(hs, e, u), +ts: Te.Terms(True{}, e, u), +l: A.T(S.Frames.are_like(fs, gs))) -> Keeps(bs, Fl.Code.ret{a}, e, u, fs, gs):
  gated(bs, Fl.Code.ret{a}, e, u, fs, gs, gate.good(Fl.Ret.is_fine(e, a, fs), Fl.Ret.is_fine(u, a, gs), Fl.State.step.of(bs, Fl.State{Fl.Code.ret{a}, e, fs}), Fl.State.step.of(bs, Fl.State{Fl.Code.ret{a}, u, gs}),
    t => ret.fine(e, u, a, fs, gs, l, ts, t),
    with.good(Fl.Atom.val(e, a), Fl.Atom.val(u, a), v => Fl.Step.ret(bs, v, fs), v => Fl.Step.ret(bs, v, gs), Te.atom.some(e, u, a, A.same.length(hs, e, u, s)), +w => good.wrong(Fl.Step.ret(bs, w, gs)), +v => +w => ret.good(bs, v, w, fs, gs, l))))

def vals.long(+e: Fl.Val, +u: Fl.Val, +as: List<&2, Fl.Atom>, +vs: Fl.Val, +ws: Fl.Val, p: {Fl.Atom.vals(e, as) == Some{vs} : A.MV()}, q: {Fl.Atom.vals(u, as) == Some{ws} : A.MV()}) -> {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat}:
  Equal.trans(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), Fl.Val.length(ws), Sm.vals.length(as, e, vs, p), Equal.sym(Nat, Fl.Val.length(ws), List.length(&2, Fl.Atom, as), Sm.vals.length(as, u, ws, q)))

def jump.vals(m: A.MV(), n: A.MV(), +bs: P.Bls(), +f: Nt.Fn, +fs: P.Fs(), +gs: P.Fs(), k: @+vs: Fl.Val -> @+ws: Fl.Val -> {m == Some{vs} : A.MV()} -> {n == Some{ws} : A.MV()} -> {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat}, h: Both(m, n)) ->
  Good(Fl.Step.with(n, vs => Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, gs)), Fl.Step.with(m, vs => Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, vs, fs))):
  match m n:
    case Some{+v} Some{+w}:
      enter.good(Fl.Block.find(bs, f), Fl.Way.run{}, v, w, fs, gs, k(v, w, {==}, {==}))
    case None{} Some{+w}:
      good.wrong(Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, w, gs))
    case None{} None{}:
      {==}
    case Some{+v} None{}:
      K.ft(Good(Fl.Step.wrong{}, Fl.Step.enter(Fl.Block.find(bs, f), Fl.Way.run{}, v, fs)), h)

def jump.keeps(+bs: P.Bls(), +f: Nt.Fn, +as: List<&2, Fl.Atom>, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +s: A.Same(hs, e, u)) -> Keeps(bs, Fl.Code.jump{f, as}, e, u, fs, gs):
  jump.vals(Fl.Atom.vals(e, as), Fl.Atom.vals(u, as), bs, f, fs, gs, +vs => +ws => p => q => vals.long(e, u, as, vs, ws, p, q), Te.atoms.some(e, u, as, A.same.length(hs, e, u, s)))

def Calls(+f: A.MV(), +x: A.MV(), +bs: P.Bls(), +d: Bool, +fs: P.Fs()) -> Fl.Step:
  Ac.Gate(Te.May.term(f), Fl.Step.with2(f, x, g => y => Fl.Step.app(bs, d, g, y, fs)))

def app.vals(f: A.MV(), x: A.MV(), y: A.MV(), +bs: P.Bls(), +d: Bool, +fs: P.Fs(), +gs: P.Fs(), h: Both(x, y)) -> Good(Calls(f, y, bs, d, gs), Calls(f, x, bs, d, fs)):
  match f x y:
    case Some{+g} Some{+v} Some{+w}:
      gate.good(Fl.Val.is_term(g), Fl.Val.is_term(g), Fl.Step.app(bs, d, g, v, fs), Fl.Step.app(bs, d, g, w, gs), t => t, app.good(bs, d, g, v, w, fs, gs))
    case Some{+g} None{} Some{+w}:
      gate.good(Fl.Val.is_term(g), Fl.Val.is_term(g), Fl.Step.wrong{}, Fl.Step.app(bs, d, g, w, gs), t => t, good.wrong(Fl.Step.app(bs, d, g, w, gs)))
    case Some{+g} None{} None{}:
      gate.good(Fl.Val.is_term(g), Fl.Val.is_term(g), Fl.Step.wrong{}, Fl.Step.wrong{}, t => t, {==})
    case Some{+g} Some{+v} None{}:
      K.ft(Good(Calls(Some{g}, None{}, bs, d, gs), Calls(Some{g}, Some{v}, bs, d, fs)), h)
    case None{} _ _:
      {==}

def app.keeps(+bs: P.Bls(), +d: Bool, +f: Fl.Atom, +x: Fl.Atom, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +s: A.Same(hs, e, u), t: A.T(Nc.Atom.is_there(f, hs))) -> Keeps(bs, Fl.Code.app{d, f, x}, e, u, fs, gs):
  gated(bs, Fl.Code.app{d, f, x}, e, u, fs, gs,
    (%Te.atom.same(hs, e, u, f, s, t) : Good(Calls(_, Fl.Atom.val(u, x), bs, d, gs), Calls(Fl.Atom.val(e, f), Fl.Atom.val(e, x), bs, d, fs));
      app.vals(Fl.Atom.val(e, f), Fl.Atom.val(e, x), Fl.Atom.val(u, x), bs, d, fs, gs, Te.atom.some(e, u, x, A.same.length(hs, e, u, s)))))

def Applies(+f: A.MV(), +x: A.MV(), +bs: P.Bls(), +d: Bool, +fs: P.Fs()) -> Fl.Step:
  Ac.Gate(Te.May.term(f), Fl.Step.with2(f, x, g => y => Fl.Step.apply(bs, d, g, y, fs)))

def apply.vals(f: A.MV(), x: A.MV(), +bs: P.Bls(), +d: Bool, +fs: P.Fs(), +gs: P.Fs(), l: A.T(S.Frames.are_like(fs, gs))) -> Good(Applies(f, x, bs, d, gs), Applies(f, x, bs, d, fs)):
  match f x:
    case Some{+g} Some{+v}:
      gate.good(Fl.Val.is_term(g), Fl.Val.is_term(g), Fl.Step.apply(bs, d, g, v, fs), Fl.Step.apply(bs, d, g, v, gs), t => t, apply.good(bs, d, g, v, fs, gs, l))
    case Some{+g} None{}:
      gate.good(Fl.Val.is_term(g), Fl.Val.is_term(g), Fl.Step.wrong{}, Fl.Step.wrong{}, t => t, {==})
    case None{} _:
      {==}

def apply.keeps(+bs: P.Bls(), +d: Bool, +f: Fl.Atom, +x: Fl.Atom, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +s: A.Same(hs, e, u), +l: A.T(S.Frames.are_like(fs, gs)),
  +t: A.T(Nc.Atom.is_there(f, hs) && Nc.Atom.is_there(x, hs))) -> Keeps(bs, Fl.Code.apply{d, f, x}, e, u, fs, gs):
  gated(bs, Fl.Code.apply{d, f, x}, e, u, fs, gs,
    (%Te.atom.same(hs, e, u, f, s, K.and.l(Nc.Atom.is_there(f, hs), Nc.Atom.is_there(x, hs), t)) : Good(Applies(_, Fl.Atom.val(u, x), bs, d, gs), Applies(Fl.Atom.val(e, f), Fl.Atom.val(e, x), bs, d, fs));
      %Te.atom.same(hs, e, u, x, s, K.and.r(Nc.Atom.is_there(f, hs), Nc.Atom.is_there(x, hs), t)) : Good(Applies(Fl.Atom.val(e, f), _, bs, d, gs), Applies(Fl.Atom.val(e, f), Fl.Atom.val(e, x), bs, d, fs));
      apply.vals(Fl.Atom.val(e, f), Fl.Atom.val(e, x), bs, d, fs, gs, l)))

def Meets(+f: A.MV(), +x: A.MV(), +bs: P.Bls(), +fs: P.Fs()) -> Fl.Step:
  Ac.Gate(Te.May.term(f) && Te.May.term(x), Fl.Step.with2(f, x, g => y => Fl.Step.min(g, y, bs, fs)))

def min.vals(f: A.MV(), x: A.MV(), +bs: P.Bls(), +fs: P.Fs(), +gs: P.Fs(), l: A.T(S.Frames.are_like(fs, gs))) -> Good(Meets(f, x, bs, gs), Meets(f, x, bs, fs)):
  match f x:
    case Some{+g} Some{+v}:
      gate.good(Fl.Val.is_term(g) && Fl.Val.is_term(v), Fl.Val.is_term(g) && Fl.Val.is_term(v), Fl.Step.min(g, v, bs, fs), Fl.Step.min(g, v, bs, gs), t => t, min.good(bs, g, v, fs, gs, l))
    case Some{+g} None{}:
      gate.good(Fl.Val.is_term(g) && False{}, Fl.Val.is_term(g) && False{}, Fl.Step.wrong{}, Fl.Step.wrong{}, t => t, {==})
    case None{} _:
      {==}

def min.keeps(+bs: P.Bls(), +f: Fl.Atom, +x: Fl.Atom, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +s: A.Same(hs, e, u), +l: A.T(S.Frames.are_like(fs, gs)),
  +t: A.T(Nc.Atom.is_there(f, hs) && Nc.Atom.is_there(x, hs))) -> Keeps(bs, Fl.Code.min{f, x}, e, u, fs, gs):
  gated(bs, Fl.Code.min{f, x}, e, u, fs, gs,
    (%Te.atom.same(hs, e, u, f, s, K.and.l(Nc.Atom.is_there(f, hs), Nc.Atom.is_there(x, hs), t)) : Good(Meets(_, Fl.Atom.val(u, x), bs, gs), Meets(Fl.Atom.val(e, f), Fl.Atom.val(e, x), bs, fs));
      %Te.atom.same(hs, e, u, x, s, K.and.r(Nc.Atom.is_there(f, hs), Nc.Atom.is_there(x, hs), t)) : Good(Meets(Fl.Atom.val(e, f), _, bs, gs), Meets(Fl.Atom.val(e, f), Fl.Atom.val(e, x), bs, fs));
      min.vals(Fl.Atom.val(e, f), Fl.Atom.val(e, x), bs, fs, gs, l)))

# A step inside a block
# ---------------------

def inst(+bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +t: A.T(Ac.Head(c, hs))) -> Ac.Instr(bs, c, hs, e, Fg.Kid.ok(c)):
  Ac.inner(bs, hs, e, Ac.Want.kid{c}, c, t, Wt.nexts.kid(c))

def act.of(-bs: P.Bls(), -c: Fl.Code, -hs: Nc.Holes(), -e: Fl.Val, i: Ac.Instr(bs, c, hs, e, Fg.Kid.ok(c))) -> Ac.Act:
  (o, _) = i
  o

def act.kid(-bs: P.Bls(), -c: Fl.Code, -hs: Nc.Holes(), -e: Fl.Val, i: Ac.Instr(bs, c, hs, e, Fg.Kid.ok(c))) -> Ac.Act.ok(act.of(bs, c, hs, e, i), Fg.Kid.ok(c)):
  (_, r) = i
  (k, _) = r
  k

def act.eq(-bs: P.Bls(), -c: Fl.Code, -hs: Nc.Holes(), -e: Fl.Val, i: Ac.Instr(bs, c, hs, e, Fg.Kid.ok(c)), +u: Fl.Val, s: A.Same(hs, e, u), +fs: P.Fs()) ->
  {Fl.State.step(bs, Fl.State{c, u, fs}) == Ac.Act.step(act.of(bs, c, hs, e, i), u, fs) : Fl.Step}:
  (_, r) = i
  (_, f) = r
  f(u, s, fs)

# what the instruction c does
def Does(+bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +t: A.T(Ac.Head(c, hs))) -> Ac.Act:
  act.of(bs, c, hs, e, inst(bs, c, hs, e, t))

def does.kid(+bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +t: A.T(Ac.Head(c, hs)), +o: Ac.Act, w: {Does(bs, c, hs, e, t) == o : Ac.Act}) -> Ac.Act.ok(o, Fg.Kid.ok(c)):
  %w : Ac.Act.ok(_, Fg.Kid.ok(c))
  act.kid(bs, c, hs, e, inst(bs, c, hs, e, t))

def does(+bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +t: A.T(Ac.Head(c, hs)), +o: Ac.Act, w: {Does(bs, c, hs, e, t) == o : Ac.Act}, +u: Fl.Val, s: A.Same(hs, e, u), +fs: P.Fs()) ->
  {Fl.State.step(bs, Fl.State{c, u, fs}) == Ac.Act.step(o, u, fs) : Fl.Step}:
  %w : {Fl.State.step(bs, Fl.State{c, u, fs}) == Ac.Act.step(_, u, fs) : Fl.Step}
  act.eq(bs, c, hs, e, inst(bs, c, hs, e, t), u, s, fs)

def act.good(o: Ac.Act, +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs()) -> Good(Ac.Act.step(o, u, gs), Ac.Act.step(o, e, fs)):
  match o:
    case Ac.Act.stay{_}:
      {==}
    case Ac.Act.bind{_, _}:
      {==}
    case Ac.Act.stuck{}:
      {==}
    case Ac.Act.wrong{}:
      {==}

def head.keeps(+bs: P.Bls(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +s: A.Same(hs, e, u), +t: A.T(Ac.Head(c, hs))) -> Keeps(bs, c, e, u, fs, gs):
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, u, gs}), Ac.Act.step(Does(bs, c, hs, e, t), u, gs), does(bs, c, hs, e, t, Does(bs, c, hs, e, t), {==}, u, s, gs)) : Good(_, Fl.State.step(bs, Fl.State{c, e, fs}))
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, fs}), Ac.Act.step(Does(bs, c, hs, e, t), e, fs), does(bs, c, hs, e, t, Does(bs, c, hs, e, t), {==}, e, A.same.refl(hs, e), fs)) : Good(Ac.Act.step(Does(bs, c, hs, e, t), u, gs), _)
  act.good(Does(bs, c, hs, e, t), e, u, fs, gs)

def cell.vals(b: Bool, b2: Bool, m: A.MV(), n: A.MV(), +d: Fl.Code, +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), f: A.T(b) -> A.T(b2), h: Both(m, n)) -> Good(Re.Cell(b2, n, d, u, gs), Re.Cell(b, m, d, e, fs)):
  match b b2 m n:
    case False{} True{} _ Some{_}:
      {==}
    case False{} True{} _ None{}:
      {==}
    case False{} False{} _ _:
      {==}
    case True{} True{} Some{_} Some{_}:
      {==}
    case True{} True{} None{} Some{_}:
      {==}
    case True{} True{} None{} None{}:
      {==}
    case True{} True{} Some{+v} None{}:
      K.ft(Good(Re.Cell(True{}, None{}, d, u, gs), Re.Cell(True{}, Some{v}, d, e, fs)), h)
    case True{} False{} +m1 +n1:
      K.ff(Good(Re.Cell(False{}, n1, d, u, gs), Re.Cell(True{}, m1, d, e, fs)), f({==}))

def cell.keeps(+bs: P.Bls(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +s: A.Same(hs, e, u), +ts: Te.Terms(True{}, e, u), +c: A.T(Nc.Op.is_cell(o))) -> Keeps(bs, Fl.Code.op{o, d}, e, u, fs, gs):
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, u, gs}), Re.Cell(Fl.Op.is_fine(o, u), Fl.Op.run(o, u), d, u, gs), Re.cell.step(bs, o, d, u, gs, Fl.Op.is_fine(o, u), Fl.Op.run(o, u), {==}, {==})) :
    Good(_, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, fs}))
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, fs}), Re.Cell(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), d, e, fs), Re.cell.step(bs, o, d, e, fs, Fl.Op.is_fine(o, e), Fl.Op.run(o, e), {==}, {==})) :
    Good(Re.Cell(Fl.Op.is_fine(o, u), Fl.Op.run(o, u), d, u, gs), _)
  cell.vals(Fl.Op.is_fine(o, e), Fl.Op.is_fine(o, u), Fl.Op.run(o, e), Fl.Op.run(o, u), d, e, u, fs, gs, t => Te.cell.fine(True{}, e, u, o, ts, {==}, c, t), Te.cell.has(e, u, o, A.same.length(hs, e, u, s), c))

def push.vals(m: A.MV(), n: A.MV(), +g: Nt.Fn, +d: Fl.Code, +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), h: Both(m, n)) ->
  Good(Fl.Step.with(n, vs => Fl.Step.next{Fl.State{d, u, Con{Fl.Frame{g, vs}, gs}}}), Fl.Step.with(m, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, fs}}})):
  match m n:
    case Some{_} Some{_}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}
    case Some{+v} None{}:
      K.ft(Good(Fl.Step.wrong{}, Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, v}, fs}}}), h)

def push.keeps(+bs: P.Bls(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +s: A.Same(hs, e, u)) -> Keeps(bs, Fl.Code.push{g, as, d}, e, u, fs, gs):
  push.vals(Fl.Atom.vals(e, as), Fl.Atom.vals(u, as), g, d, e, u, fs, gs, Te.atoms.some(e, u, as, A.same.length(hs, e, u, s)))

def stay.keeps(+c: Fl.Code, +hs: Nc.Holes(), w: Q.Sort(c, hs), +l: A.F(Ex.Leaver(c)), +bs: P.Bls(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +s: A.Same(hs, e, u), +ts: Te.Terms(True{}, e, u)) -> Keeps(bs, c, e, u, fs, gs):
  match w:
    case Inl{Tuple{+t, _}}:
      head.keeps(bs, c, hs, e, u, fs, gs, s, t)
    case Inr{Inl{t}}:
      K.ft(Keeps(bs, c, e, u, fs, gs), Equal.trans(Bool, True{}, Ex.Leaver(c), False{}, Equal.sym(Bool, Ex.Leaver(c), True{}, t), l))
    case Inr{Inr{Inl{Tuple{+o, Tuple{+d, Tuple{+q, Tuple{_, +z}}}}}}}:
      %Equal.sym(Fl.Code, c, Fl.Code.op{o, d}, q) : Keeps(bs, _, e, u, fs, gs)
      cell.keeps(bs, o, d, hs, e, u, fs, gs, s, ts, z)
    case Inr{Inr{Inr{Tuple{+g, Tuple{+as, Tuple{+d, +q}}}}}}:
      %Equal.sym(Fl.Code, c, Fl.Code.push{g, as, d}, q) : Keeps(bs, _, e, u, fs, gs)
      push.keeps(bs, g, as, d, hs, e, u, fs, gs, s)

# The call at the end
# -------------------

def Calls.some(m: Maybe<&2, Ss.Call>) -> Bool:
  Maybe.is_some(&2, Ss.Call, m)

def Alike(+m: Maybe<&2, Ss.Call>, +n: Maybe<&2, Ss.Call>) -> Data:
  {Calls.some(m) == Calls.some(n) : Bool}

def map.alike(m: A.MV(), n: A.MV(), -f: Fl.Val -> Ss.Call, -g: Fl.Val -> Ss.Call, h: Both(m, n)) -> Alike(Maybe.map(&2, Fl.Val, Ss.Call, g, n), Maybe.map(&2, Fl.Val, Ss.Call, f, m)):
  match m n:
    case Some{_} Some{_}:
      {==}
    case None{} None{}:
      {==}
    case Some{_} None{}:
      Equal.sym(Bool, True{}, False{}, h)
    case None{} Some{_}:
      Equal.sym(Bool, False{}, True{}, h)

def app.tail(f: Fl.Val, x: A.MV(), y: A.MV(), +d: Bool, +fs: P.Fs(), +gs: P.Fs(), h: Both(x, y)) -> Alike(Maybe.bind(&2, Fl.Val, Ss.Call, y, z => Ss.App.call(d, f, z, gs)), Maybe.bind(&2, Fl.Val, Ss.Call, x, z => Ss.App.call(d, f, z, fs))):
  match f x y:
    case Fl.Val.lab{_} Some{_} Some{_}:
      {==}
    case Fl.Val.lab{_} None{} None{}:
      {==}
    case Fl.Val.lab{_} Some{_} None{}:
      {==}
    case Fl.Val.lab{_} None{} Some{_}:
      {==}
    case Fl.Val.rfl{} Some{_} Some{_}:
      {==}
    case Fl.Val.rfl{} None{} None{}:
      {==}
    case Fl.Val.rfl{} Some{_} None{}:
      {==}
    case Fl.Val.rfl{} None{} Some{_}:
      {==}
    case Fl.Val.opq{} Some{_} Some{_}:
      {==}
    case Fl.Val.opq{} None{} None{}:
      {==}
    case Fl.Val.opq{} Some{_} None{}:
      {==}
    case Fl.Val.opq{} None{} Some{_}:
      {==}
    case Fl.Val.tup{_, _, _} Some{_} Some{_}:
      {==}
    case Fl.Val.tup{_, _, _} None{} None{}:
      {==}
    case Fl.Val.tup{_, _, _} Some{_} None{}:
      {==}
    case Fl.Val.tup{_, _, _} None{} Some{_}:
      {==}
    case Fl.Val.ctor{_, _} Some{_} Some{_}:
      {==}
    case Fl.Val.ctor{_, _} None{} None{}:
      {==}
    case Fl.Val.ctor{_, _} Some{_} None{}:
      {==}
    case Fl.Val.ctor{_, _} None{} Some{_}:
      {==}
    case Fl.Val.nat{_} Some{_} Some{_}:
      {==}
    case Fl.Val.nat{_} None{} None{}:
      {==}
    case Fl.Val.nat{_} Some{_} None{}:
      {==}
    case Fl.Val.nat{_} None{} Some{_}:
      {==}
    case Fl.Val.u32{_} Some{_} Some{_}:
      {==}
    case Fl.Val.u32{_} None{} None{}:
      {==}
    case Fl.Val.u32{_} Some{_} None{}:
      {==}
    case Fl.Val.u32{_} None{} Some{_}:
      {==}
    case Fl.Val.word{_, _} Some{_} Some{_}:
      {==}
    case Fl.Val.word{_, _} None{} None{}:
      {==}
    case Fl.Val.word{_, _} Some{_} None{}:
      {==}
    case Fl.Val.word{_, _} None{} Some{_}:
      {==}
    case Fl.Val.odd{_} Some{_} Some{_}:
      {==}
    case Fl.Val.odd{_} None{} None{}:
      {==}
    case Fl.Val.odd{_} Some{_} None{}:
      {==}
    case Fl.Val.odd{_} None{} Some{_}:
      {==}
    case Fl.Val.fun{_, _} Some{_} Some{_}:
      {==}
    case Fl.Val.fun{_, _} None{} None{}:
      {==}
    case Fl.Val.fun{_, _} Some{_} None{}:
      Equal.sym(Bool, True{}, False{}, h)
    case Fl.Val.fun{_, _} None{} Some{_}:
      Equal.sym(Bool, False{}, True{}, h)
    case Fl.Val.exp{_, _} Some{_} Some{_}:
      {==}
    case Fl.Val.exp{_, _} None{} None{}:
      {==}
    case Fl.Val.exp{_, _} Some{_} None{}:
      {==}
    case Fl.Val.exp{_, _} None{} Some{_}:
      {==}
    case Fl.Val.nil{} Some{_} Some{_}:
      {==}
    case Fl.Val.nil{} None{} None{}:
      {==}
    case Fl.Val.nil{} Some{_} None{}:
      {==}
    case Fl.Val.nil{} None{} Some{_}:
      {==}
    case Fl.Val.con{_, _} Some{_} Some{_}:
      {==}
    case Fl.Val.con{_, _} None{} None{}:
      {==}
    case Fl.Val.con{_, _} Some{_} None{}:
      {==}
    case Fl.Val.con{_, _} None{} Some{_}:
      {==}

def app.calls(f: A.MV(), +x: A.MV(), +y: A.MV(), +d: Bool, +fs: P.Fs(), +gs: P.Fs(), h: Both(x, y)) ->
  Alike(Maybe.bind(&2, Fl.Val, Ss.Call, f, g => Maybe.bind(&2, Fl.Val, Ss.Call, y, z => Ss.App.call(d, g, z, gs))), Maybe.bind(&2, Fl.Val, Ss.Call, f, g => Maybe.bind(&2, Fl.Val, Ss.Call, x, z => Ss.App.call(d, g, z, fs)))):
  match f:
    case Some{+g}:
      app.tail(g, x, y, d, fs, gs, h)
    case None{}:
      {==}

def apply.calls(f: A.MV(), x: A.MV(), +t: Bool, +fs: P.Fs(), +gs: P.Fs()) ->
  Alike(Maybe.bind(&2, Fl.Val, Ss.Call, f, g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{t, g, xs, gs}, x)), Maybe.bind(&2, Fl.Val, Ss.Call, f, g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{t, g, xs, fs}, x))):
  match f x:
    case Some{_} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def min.call(s: Fl.Step, +fs: P.Fs(), +gs: P.Fs()) -> Alike(Ss.Min.call(s, gs), Ss.Min.call(s, fs)):
  match s:
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.next{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def min.calls(f: A.MV(), x: A.MV(), +fs: P.Fs(), +gs: P.Fs()) -> Alike(Maybe.bind(&2, Fl.Val, Ss.Call, f, y => Maybe.bind(&2, Fl.Val, Ss.Call, x, z => Ss.Min.call(Fl.Step.min(y, z, Nil{}, Nil{}), gs))),
  Maybe.bind(&2, Fl.Val, Ss.Call, f, y => Maybe.bind(&2, Fl.Val, Ss.Call, x, z => Ss.Min.call(Fl.Step.min(y, z, Nil{}, Nil{}), fs)))):
  match f x:
    case Some{+y} Some{+z}:
      min.call(Fl.Step.min(y, z, Nil{}, Nil{}), fs, gs)
    case Some{_} None{}:
      {==}
    case None{} _:
      {==}

def Eval(+v: Fl.Val, +fs: P.Fs()) -> Ss.Call:
  Ss.Eval.call(Fl.Val.is_data(v), v, fs)

def Tails(+c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs()) -> Data:
  Alike(Ss.Tail.call(Fl.State{c, u, gs}), Ss.Tail.call(Fl.State{c, e, fs}))

def tails(c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +s: A.Same(hs, e, u), +ok: Q.Ok(c, Fl.Val.length(e), hs)) -> Tails(c, e, u, fs, gs):
  match c:
    case Fl.Code.ret{+a0}:
      map.alike(Fl.Atom.val(e, a0), Fl.Atom.val(u, a0), v => Ss.Give.call(v, fs), v => Ss.Give.call(v, gs), Te.atom.some(e, u, a0, A.same.length(hs, e, u, s)))
    case Fl.Code.eval{+a0}:
      map.alike(Fl.Atom.val(e, a0), Fl.Atom.val(u, a0), v => Eval(v, fs), v => Eval(v, gs), Te.atom.some(e, u, a0, A.same.length(hs, e, u, s)))
    case Fl.Code.app{+a0, +a1, +a2}:
      %Te.atom.same(hs, e, u, a1, s, ok) : Alike(Maybe.bind(&2, Fl.Val, Ss.Call, _, g => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(u, a2), z => Ss.App.call(a0, g, z, gs))), Ss.Tail.call(Fl.State{Fl.Code.app{a0, a1, a2}, e, fs}))
      app.calls(Fl.Atom.val(e, a1), Fl.Atom.val(e, a2), Fl.Atom.val(u, a2), a0, fs, gs, Te.atom.some(e, u, a2, A.same.length(hs, e, u, s)))
    case Fl.Code.apply{+a0, +a1, +a2}:
      %Te.atom.same(hs, e, u, a1, s, K.and.l(Nc.Atom.is_there(a1, hs), Nc.Atom.is_there(a2, hs), ok)) :
        Alike(Maybe.bind(&2, Fl.Val, Ss.Call, _, g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{a0, g, xs, gs}, Fl.Atom.val(u, a2))), Ss.Tail.call(Fl.State{Fl.Code.apply{a0, a1, a2}, e, fs}))
      %Te.atom.same(hs, e, u, a2, s, K.and.r(Nc.Atom.is_there(a1, hs), Nc.Atom.is_there(a2, hs), ok)) :
        Alike(Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a1), g => Maybe.map(&2, Fl.Val, Ss.Call, xs => Ss.Call.apply{a0, g, xs, gs}, _)), Ss.Tail.call(Fl.State{Fl.Code.apply{a0, a1, a2}, e, fs}))
      apply.calls(Fl.Atom.val(e, a1), Fl.Atom.val(e, a2), a0, fs, gs)
    case Fl.Code.jump{+a0, +a1}:
      map.alike(Fl.Atom.vals(e, a1), Fl.Atom.vals(u, a1), vs => Ss.Call.block{a0, Fl.Way.run{}, vs, fs}, vs => Ss.Call.block{a0, Fl.Way.run{}, vs, gs}, Te.atoms.some(e, u, a1, A.same.length(hs, e, u, s)))
    case Fl.Code.min{+a0, +a1}:
      %Te.atom.same(hs, e, u, a0, s, K.and.l(Nc.Atom.is_there(a0, hs), Nc.Atom.is_there(a1, hs), ok)) :
        Alike(Maybe.bind(&2, Fl.Val, Ss.Call, _, y => Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(u, a1), z => Ss.Min.call(Fl.Step.min(y, z, Nil{}, Nil{}), gs))), Ss.Tail.call(Fl.State{Fl.Code.min{a0, a1}, e, fs}))
      %Te.atom.same(hs, e, u, a1, s, K.and.r(Nc.Atom.is_there(a0, hs), Nc.Atom.is_there(a1, hs), ok)) :
        Alike(Maybe.bind(&2, Fl.Val, Ss.Call, Fl.Atom.val(e, a0), y => Maybe.bind(&2, Fl.Val, Ss.Call, _, z => Ss.Min.call(Fl.Step.min(y, z, Nil{}, Nil{}), gs))), Ss.Tail.call(Fl.State{Fl.Code.min{a0, a1}, e, fs}))
      min.calls(Fl.Atom.val(e, a0), Fl.Atom.val(e, a1), fs, gs)
    case Fl.Code.stuck{}:
      {==}
    case Fl.Code.op{_, _}:
      {==}
    case Fl.Code.push{_, _, _}:
      {==}
    case Fl.Code.open{_, _}:
      {==}
    case Fl.Code.split{_, _, _}:
      {==}
    case Fl.Code.unpair{_, _}:
      {==}
    case Fl.Code.pair{_, _, _}:
      {==}
    case Fl.Code.data{_, _}:
      {==}
    case Fl.Code.rfl{_, _}:
      {==}
    case Fl.Code.mat{_, _, _, _}:
      {==}
    case Fl.Code.norm{_, _}:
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

# Every step
# ----------

def step.next(c: Fl.Code, +bs: P.Bls(), +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +s: A.Same(hs, e, u), +ts: Te.Terms(True{}, e, u), +l: A.T(S.Frames.are_like(fs, gs)), +ok: Q.Ok(c, Fl.Val.length(e), hs)) ->
  A.T(S.Next.if(S.Code.is_eval(c), bs, Fl.State{c, e, fs}, Fl.State{c, u, gs})):
  match c:
    case Fl.Code.ret{+a0}:
      ret.keeps(bs, a0, hs, e, u, fs, gs, s, ts, l)
    case Fl.Code.eval{+a0}:
      Te.imp.of(Fl.Atom.is_term(e, a0), Fl.Atom.is_term(u, a0), t => Te.atom.term(True{}, e, u, a0, ts, {==}, t))
    case Fl.Code.app{+a0, +a1, +a2}:
      app.keeps(bs, a0, a1, a2, hs, e, u, fs, gs, s, ok)
    case Fl.Code.apply{+a0, +a1, +a2}:
      apply.keeps(bs, a0, a1, a2, hs, e, u, fs, gs, s, l, ok)
    case Fl.Code.jump{+a0, +a1}:
      jump.keeps(bs, a0, a1, hs, e, u, fs, gs, s)
    case Fl.Code.min{+a0, +a1}:
      min.keeps(bs, a0, a1, hs, e, u, fs, gs, s, l, ok)
    case Fl.Code.stuck{}:
      {==}
    case Fl.Code.op{+a0, +a1}:
      stay.keeps(Fl.Code.op{a0, a1}, hs, Q.sort(Fl.Code.op{a0, a1}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.push{+a0, +a1, +a2}:
      stay.keeps(Fl.Code.push{a0, a1, a2}, hs, Q.sort(Fl.Code.push{a0, a1, a2}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.open{+a0, +a1}:
      stay.keeps(Fl.Code.open{a0, a1}, hs, Q.sort(Fl.Code.open{a0, a1}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.split{+a0, +a1, +a2}:
      stay.keeps(Fl.Code.split{a0, a1, a2}, hs, Q.sort(Fl.Code.split{a0, a1, a2}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.unpair{+a0, +a1}:
      stay.keeps(Fl.Code.unpair{a0, a1}, hs, Q.sort(Fl.Code.unpair{a0, a1}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.pair{+a0, +a1, +a2}:
      stay.keeps(Fl.Code.pair{a0, a1, a2}, hs, Q.sort(Fl.Code.pair{a0, a1, a2}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.data{+a0, +a1}:
      stay.keeps(Fl.Code.data{a0, a1}, hs, Q.sort(Fl.Code.data{a0, a1}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.rfl{+a0, +a1}:
      stay.keeps(Fl.Code.rfl{a0, a1}, hs, Q.sort(Fl.Code.rfl{a0, a1}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.mat{+a0, +a1, +a2, +a3}:
      stay.keeps(Fl.Code.mat{a0, a1, a2, a3}, hs, Q.sort(Fl.Code.mat{a0, a1, a2, a3}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.norm{+a0, +a1}:
      stay.keeps(Fl.Code.norm{a0, a1}, hs, Q.sort(Fl.Code.norm{a0, a1}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.arm{+a0, +a1, +a2, +a3, +a4, +a5}:
      stay.keeps(Fl.Code.arm{a0, a1, a2, a3, a4, a5}, hs, Q.sort(Fl.Code.arm{a0, a1, a2, a3, a4, a5}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.more{+a0, +a1, +a2}:
      stay.keeps(Fl.Code.more{a0, a1, a2}, hs, Q.sort(Fl.Code.more{a0, a1, a2}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.num{+a0, +a1, +a2, +a3}:
      stay.keeps(Fl.Code.num{a0, a1, a2, a3}, hs, Q.sort(Fl.Code.num{a0, a1, a2, a3}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.test{+a0, +a1, +a2, +a3, +a4}:
      stay.keeps(Fl.Code.test{a0, a1, a2, a3, a4}, hs, Q.sort(Fl.Code.test{a0, a1, a2, a3, a4}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.len{+a0, +a1, +a2}:
      stay.keeps(Fl.Code.len{a0, a1, a2}, hs, Q.sort(Fl.Code.len{a0, a1, a2}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.at{+a0, +a1, +a2, +a3, +a4}:
      stay.keeps(Fl.Code.at{a0, a1, a2, a3, a4}, hs, Q.sort(Fl.Code.at{a0, a1, a2, a3, a4}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)
    case Fl.Code.put{+a0, +a1, +a2, +a3, +a4, +a5}:
      stay.keeps(Fl.Code.put{a0, a1, a2, a3, a4, a5}, hs, Q.sort(Fl.Code.put{a0, a1, a2, a3, a4, a5}, Fl.Val.length(e), hs, ok), {==}, bs, e, u, fs, gs, s, ts)

def next(+c: Fl.Code, +bs: P.Bls(), +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +fs: P.Fs(), +gs: P.Fs(), +s: A.Same(hs, e, u), +ts: Te.Terms(True{}, e, u), +l: A.T(S.Frames.are_like(fs, gs)), +ok: Q.Ok(c, Fl.Val.length(e), hs)) ->
  S.Next.fine(bs, Fl.State{c, e, fs}, Fl.State{c, u, gs}):
  (step.next(c, bs, hs, e, u, fs, gs, s, ts, l, ok), tails(c, hs, e, u, fs, gs, s, ok))
