# selection: after a walk
# =======================

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./join_spec.bend as Js
import ./join_env.bend as E
import ./join_sym.bend as Y
import ./join_got.bend as G
import ./sim_spec.bend as Ss
import ./join_tail.bend as Ta
import ./join_run.bend as Rn
import ./join_last.bend as La
import ./join_base.bend as Ba
import ./walk_val.bend as W
import ./walk_wrong.bend as Wr
import ./join_walk.bend as Wk

def St(+c: Fl.Code, +e: Fl.Val, +F: Y.Frs()) -> Fl.State:
  Fl.State{c, e, F}

# Runs
# ----

def Is.next(s: Fl.Step) -> Data:
  match s:
    case Fl.Step.wrong{}:
      Empty
    case _:
      Unit

def next.wrong(-G: Type, +u: Fl.State, h: {Fl.Step.next{u} == Fl.Step.wrong{} : Fl.Step}) -> G:
  Empty.absurd(G, (%h : Is.next(_); Unit{}))

def like.wrong(n: Nat, +p: Fs.Prog, +u: Fl.State, +u2: Fl.State, +s: {Fl.State.step(Js.Raw(p), u) == Fl.State.step(Js.Raw(p), u2) : Fl.Step}, h: {Fl.State.run(n, Js.Raw(p), Fl.Step.next{u}) == Fl.Step.wrong{} : Fl.Step}) -> Rn.Wrong(p, Fl.Step.next{u2}):
  match n:
    case 0n:
      next.wrong(Rn.Wrong(p, Fl.Step.next{u2}), u, h)
    case 1n+m:
      (1n+m, (%s : {Fl.State.run(m, Js.Raw(p), _) == Fl.Step.wrong{} : Fl.Step}; h))

# two old states that go the same way
def like(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +u2: Fl.State, +t: Fl.Step, +s: {Fl.State.step(Js.Raw(p), u) == Fl.State.step(Js.Raw(p), u2) : Fl.Step}, +w: {Fs.State.words(u) == Fs.State.words(u2) : Nat}, +ta: {Ss.Tail.call(u) == Ss.Tail.call(u2) : Ta.MC()}, k: Rn.Seg(~limits, p, Fl.Step.next{u}, t)) -> Rn.Seg(~limits, p, Fl.Step.next{u2}, t):
  match k:
    case Inl{Tuple{+m, h}}:
      Inl{like.wrong(m, p, u, u2, s, h)}
    case Inr{Tuple{+i, Tuple{+j, Tuple{r, Tuple{l, Tuple{q, e}}}}}}:
      Inr{(i, (j, ((%s : Rn.R(~limits, p, Fl.State.run(i, Js.Raw(p), _), Fl.State.run(1n+j, Js.Mid(~limits, p), t)); r),
        ((%s : E.T(Nat.is_le(Fs.Run.words(1n+j, Js.Mid(~limits, p), t), Nat.max(Fs.State.words(u2), Fs.Run.words(i, Js.Raw(p), _)))); %w : E.T(Nat.is_le(Fs.Run.words(1n+j, Js.Mid(~limits, p), t), Nat.max(_, Fs.Run.words(i, Js.Raw(p), Fl.State.step(Js.Raw(p), u))))); l), (q, Ta.tail.like(i, Js.Raw(p), u, u2, s, ta, Ta.Step.tail(Fl.State.run(j, Js.Mid(~limits, p), t)), e))))))}

# the old side runs first
def runs(~limits: Cfg.Limits, k: Nat, +p: Fs.Prog, s: Fl.Step, +t: Fl.Step, h: Rn.Seg(~limits, p, Fl.State.run(k, Js.Raw(p), s), t)) -> Rn.Seg(~limits, p, s, t):
  match k s:
    case 1n+m Fl.Step.next{+u}:
      Rn.seg.old(~limits, p, u, t, runs(~limits, m, p, Fl.State.step(Js.Raw(p), u), t, h))
    case 0n Fl.Step.next{_}:
      h
    case _ Fl.Step.done{_}:
      h
    case _ Fl.Step.wrong{}:
      h
    case _ Fl.Step.stuck{}:
      h

def One(+y: Fl.Val, +x: Fl.Val) -> Fl.Val:
  Ba.One(W.Both(y, x))

def ret.fine(+a: Fl.Atom, +e: Fl.Val, +y: Fl.Val, +x: Fl.Val, F: Y.Frs(), +q: {Fl.Atom.val(e, a) == Some{W.Both(y, x)} : E.Mv()}) -> E.T(Fl.Ret.is_fine(e, a, F)):
  match F:
    case Nil{}:
      E.term.put(e, a, W.Both(y, x), q, {==})
    case Con{_, _}:
      {==}

def fine.one(+y: Fl.Val, +x: Fl.Val, F: Y.Frs()) -> E.T(Fl.Ret.is_fine(One(y, x), Sl.Loc(0n), F)):
  match F:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def ret.step(+bs: Rn.Bs(), +a: Fl.Atom, +e: Fl.Val, +y: Fl.Val, +x: Fl.Val, +F: Y.Frs(), +q: {Fl.Atom.val(e, a) == Some{W.Both(y, x)} : E.Mv()}) -> {Fl.State.step(bs, St(Fl.Code.ret{Sl.Loc(0n)}, One(y, x), F)) == Fl.State.step(bs, St(Fl.Code.ret{a}, e, F)) : Fl.Step}:
  %Rn.fine.step(bs, St(Fl.Code.ret{Sl.Loc(0n)}, One(y, x), F), fine.one(y, x, F)) : {_ == Fl.State.step(bs, St(Fl.Code.ret{a}, e, F)) : Fl.Step}
  %Rn.fine.step(bs, St(Fl.Code.ret{a}, e, F), ret.fine(a, e, y, x, F, q)) : {Fl.Step.ret(bs, W.Both(y, x), F) == _ : Fl.Step}
  %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{W.Both(y, x)}, q) : {Fl.Step.ret(bs, W.Both(y, x), F) == Fl.Step.with(_, v => Fl.Step.ret(bs, v, F)) : Fl.Step}
  {==}

def ret.words(+a: Fl.Atom, +e: Fl.Val, +y: Fl.Val, +x: Fl.Val, +F: Y.Frs(), +q: {Fl.Atom.val(e, a) == Some{W.Both(y, x)} : E.Mv()}) -> {Fs.State.words(St(Fl.Code.ret{Sl.Loc(0n)}, One(y, x), F)) == Fs.State.words(St(Fl.Code.ret{a}, e, F)) : Nat}:
  %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{W.Both(y, x)}, q) : {Fs.State.words(St(Fl.Code.ret{Sl.Loc(0n)}, One(y, x), F)) == Nat.add(Fs.Maybe.words(_, False{}), Fs.Frames.words(F)) : Nat}
  {==}

# After a walk
# ------------

# the pair of y and x has no cell in the new code
def pair.inv(+G: Y.Frs(), +m2: Nat, +k2: La.Ks(), +ws: La.Hs(), +g2: Fl.Val, +F: Y.Frs(), +a1: Fl.Atom, +a2: Fl.Atom, +y: Fl.Val, +x: Fl.Val, +q1: {Fl.Atom.val(g2, a1) == Some{y} : E.Mv()}, +q2: {Fl.Atom.val(g2, a2) == Some{x} : E.Mv()},
  +t1: E.T(Fl.Val.is_term(y)), +t2: E.T(Fl.Val.is_term(x)), l: {Fl.Val.length(g2) == m2 : Nat}, kn: Y.Knowns(k2, g2), hs: Y.Helds(ws, g2, G, F)) -> La.Inv(m2, [Sl.Sym.pair(a1, a2)], k2, ws, One(y, x), g2, F, G):
  (l, ((({==}, (Fl.Val.con{y, Fl.Val.con{x, Fl.Val.nil{}}}, ((%Equal.sym(E.Mv(), Fl.Atom.val(g2, a1), Some{y}, q1) : {Fl.Atom.vals.con(_, Fl.Atom.vals.con(Fl.Atom.val(g2, a2), Some{Fl.Val.nil{}})) == Some{Fl.Val.con{y, Fl.Val.con{x, Fl.Val.nil{}}}} : E.Mv()}; %Equal.sym(E.Mv(), Fl.Atom.val(g2, a2), Some{x}, q2) : {Fl.Atom.vals.con(Some{y}, Fl.Atom.vals.con(_, Some{Fl.Val.nil{}})) == Some{Fl.Val.con{y, Fl.Val.con{x, Fl.Val.nil{}}}} : E.Mv()}; {==}),
      ({==}, K.and.i(Fl.Atom.is_term(g2, a1), Fl.Atom.is_term(g2, a2) && True{}, E.term.put(g2, a1, y, q1, t1), K.and.i(Fl.Atom.is_term(g2, a2), True{}, E.term.put(g2, a2, x, q2, t2), {==})))))), Unit{}), (kn, hs)))

def after(~limits: Cfg.Limits, +p: Fs.Prog, +z: Nat, +h: Nt.Home, +all: Rn.Bs(), +G: Y.Frs(), +m2: Nat, +k2: La.Ks(), +ws: La.Hs(), +g2: Fl.Val, +F: Y.Frs(), +a1: Fl.Atom, +a2: Fl.Atom, +y: Fl.Val, +x: Fl.Val, +s: Fl.Step, c: Wk.Comes(Js.Raw(p), s, W.Both(y, x), F), +j: La.Inv(m2, [Sl.Sym.pair(a1, a2)], k2, ws, One(y, x), g2, F, G), ih: Ba.Ih(~limits, p, z, Fl.Code.ret{Sl.Loc(0n)}, h, all, G)) ->
  Rn.Seg(~limits, p, s, Ba.At(Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, m2, [Sl.Sym.pair(a1, a2)], k2, ws, h, all), g2, G)):
  match c:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+k, Tuple{+e2, Tuple{+a, Tuple{+r, +q}}}}}:
      +t = Ba.At(Sl.Code.join(~limits, z, Fl.Code.ret{Sl.Loc(0n)}, m2, [Sl.Sym.pair(a1, a2)], k2, ws, h, all), g2, G)
      runs(~limits, k, p, s, t, (%Equal.sym(Fl.Step, Fl.State.run(k, Js.Raw(p), s), Fl.Step.next{Fl.State{Fl.Code.ret{a}, e2, F}}, r) : Rn.Seg(~limits, p, _, t);
        like(~limits, p, St(Fl.Code.ret{Sl.Loc(0n)}, One(y, x), F), St(Fl.Code.ret{a}, e2, F), t, ret.step(Js.Raw(p), a, e2, y, x, F, q), ret.words(a, e2, y, x, F, q), Ta.tail.ret(One(y, x), e2, F, Sl.Loc(0n), a, W.Both(y, x), {==}, q), ih(m2, [Sl.Sym.pair(a1, a2)], k2, ws, One(y, x), g2, F, j))))

# The arguments
# -------------

def con.go(-Gl: Type, +e: Fl.Val, +a: Fl.Atom, +r: Y.Atms(), m: E.Mv(), m2: E.Mv(), +qa: {Fl.Atom.val(e, a) == m : E.Mv()}, +qr: {Fl.Atom.vals(e, r) == m2 : E.Mv()}, +vs: Fl.Val, q: {Fl.Atom.vals.con(m, m2) == Some{vs} : E.Mv()},
  k: @+v: Fl.Val -> @+w: Fl.Val -> @+q0: {Fl.Atom.val(e, a) == Some{v} : E.Mv()} -> @+q1: {Fl.Atom.vals(e, r) == Some{w} : E.Mv()} -> @+q2: {Fl.Val.con{v, w} == vs : Fl.Val} -> Gl) -> Gl:
  match m m2:
    case Some{+v} Some{+w}:
      k(v, w, qa, qr, K.some.inj(Fl.Val, Fl.Val.con{v, w}, vs, q))
    case None{} _:
      E.none.at(Gl, vs, q)
    case Some{_} None{}:
      E.none.at(Gl, vs, q)

def vals.con(-Gl: Type, +e: Fl.Val, +a: Fl.Atom, +r: Y.Atms(), +vs: Fl.Val, q: {Fl.Atom.vals(e, Con{a, r}) == Some{vs} : E.Mv()},
  k: @+v: Fl.Val -> @+w: Fl.Val -> @+q0: {Fl.Atom.val(e, a) == Some{v} : E.Mv()} -> @+q1: {Fl.Atom.vals(e, r) == Some{w} : E.Mv()} -> @+q2: {Fl.Val.con{v, w} == vs : Fl.Val} -> Gl) -> Gl:
  con.go(Gl, e, a, r, Fl.Atom.val(e, a), Fl.Atom.vals(e, r), {==}, {==}, vs, q, k)

def vals.nil(+e: Fl.Val, +vs: Fl.Val, q: {Fl.Atom.vals(e, Nil{}) == Some{vs} : E.Mv()}) -> {Fl.Val.nil{} == vs : Fl.Val}:
  K.some.inj(Fl.Val, Fl.Val.nil{}, vs, q)

def Jump(+f: Nt.Fn, +l: Y.Atms(), +e: Fl.Val, +F: Y.Frs()) -> Fl.State:
  Fl.State{Fl.Code.jump{f, l}, e, F}

def has.go(~limits: Cfg.Limits, m: E.Mv(), +p: Fs.Prog, +f: Nt.Fn, +l: Y.Atms(), +e: Fl.Val, +F: Y.Frs(), +t: Fl.Step, +q: {Fl.Atom.vals(e, l) == m : E.Mv()}, k: @+vs: Fl.Val -> @+q0: {Fl.Atom.vals(e, l) == Some{vs} : E.Mv()} -> Rn.Seg(~limits, p, Fl.Step.next{Jump(f, l, e, F)}, t)) -> Rn.Seg(~limits, p, Fl.Step.next{Jump(f, l, e, F)}, t):
  match m:
    case Some{+vs}:
      k(vs, q)
    case None{}:
      Inl{(1n, (%Equal.sym(E.Mv(), Fl.Atom.vals(e, l), None{}, q) : {Fl.Step.with(_, vs => Fl.Step.enter(Fl.Block.find(Js.Raw(p), f), Fl.Way.run{}, vs, F)) == Fl.Step.wrong{} : Fl.Step}; {==}))}

# a jump that has no values goes wrong
def has(~limits: Cfg.Limits, +p: Fs.Prog, +f: Nt.Fn, +l: Y.Atms(), +e: Fl.Val, +F: Y.Frs(), +t: Fl.Step, k: @+vs: Fl.Val -> @+q0: {Fl.Atom.vals(e, l) == Some{vs} : E.Mv()} -> Rn.Seg(~limits, p, Fl.Step.next{Jump(f, l, e, F)}, t)) -> Rn.Seg(~limits, p, Fl.Step.next{Jump(f, l, e, F)}, t):
  has.go(~limits, Fl.Atom.vals(e, l), p, f, l, e, F, t, {==}, k)

# the first step of a jump
def jumps(+p: Fs.Prog, +f: Nt.Fn, +l: Y.Atms(), +e: Fl.Val, +F: Y.Frs(), +vs: Fl.Val, +n: Nat, +c: Fl.Code, +q: {Fl.Atom.vals(e, l) == Some{vs} : E.Mv()}, +fd: {Fl.Block.find(Js.Raw(p), f) == Some{Fl.Block{f, Fl.Way.run{}, n, c}} : Maybe<&2, Fl.Block>}, +len: {Nat.is_eq(n, Fl.Val.length(vs)) == True{} : Bool}) ->
  {Fl.State.step(Js.Raw(p), Jump(f, l, e, F)) == Fl.Step.next{Fl.State{c, vs, F}} : Fl.Step}:
  %Equal.sym(E.Mv(), Fl.Atom.vals(e, l), Some{vs}, q) : {Fl.Step.with(_, vs0 => Fl.Step.enter(Fl.Block.find(Js.Raw(p), f), Fl.Way.run{}, vs0, F)) == Fl.Step.next{Fl.State{c, vs, F}} : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Js.Raw(p), f), Some{Fl.Block{f, Fl.Way.run{}, n, c}}, fd) : {Fl.Step.enter(_, Fl.Way.run{}, vs, F) == Fl.Step.next{Fl.State{c, vs, F}} : Fl.Step}
  %Equal.sym(Bool, Nat.is_eq(n, Fl.Val.length(vs)), True{}, len) : {Fl.Step.start(_, c, vs, F) == Fl.Step.next{Fl.State{c, vs, F}} : Fl.Step}
  {==}

def jump.seg(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +s: Fl.Step, +t: Fl.Step, j: {Fl.State.step(Js.Raw(p), u) == s : Fl.Step}, k: Rn.Seg(~limits, p, s, t)) -> Rn.Seg(~limits, p, Fl.Step.next{u}, t):
  Rn.seg.old(~limits, p, u, t, (%Equal.sym(Fl.Step, Fl.State.step(Js.Raw(p), u), s, j) : Rn.Seg(~limits, p, _, t); k))

def jump.wrong(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +s: Fl.Step, +t: Fl.Step, j: {Fl.State.step(Js.Raw(p), u) == s : Fl.Step}, k: Wr.Wrong(Js.Raw(p), s)) -> Rn.Seg(~limits, p, Fl.Step.next{u}, t):
  Inl{Wr.wrong.run(1n, Js.Raw(p), Fl.Step.next{u}, s, j, k)}
