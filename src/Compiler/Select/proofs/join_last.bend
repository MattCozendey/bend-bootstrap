# selection: the last instruction of a joined block
# =================================================

import Base
import ../../../Shared/proofs/kit.bend as K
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
import ./join_run.bend as Rn
import ./join_end.bend as En

# What the join knows
# -------------------

def Ks() -> Data:
  List<&2, Sl.Known>

def Hs() -> Data:
  List<&2, Sl.Held>

# the old code has the values e and the frames F, the joined one g and G
def Inv(+n: Nat, +env: Y.Syms(), +ks: Ks(), +ws: Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +G: Y.Frs()) -> Data:
  K.P2({Fl.Val.length(g) == n : Nat}, K.P2(Y.Envs(env, g, e), K.P2(Y.Knowns(ks, g), Y.Helds(ws, g, G, F))))

def inv.len(-n: Nat, -env: Y.Syms(), -ks: Ks(), -ws: Hs(), -e: Fl.Val, -g: Fl.Val, -F: Y.Frs(), -G: Y.Frs(), i: Inv(n, env, ks, ws, e, g, F, G)) -> {Fl.Val.length(g) == n : Nat}:
  (a, r) = i
  a

def inv.env(-n: Nat, -env: Y.Syms(), -ks: Ks(), -ws: Hs(), -e: Fl.Val, -g: Fl.Val, -F: Y.Frs(), -G: Y.Frs(), i: Inv(n, env, ks, ws, e, g, F, G)) -> Y.Envs(env, g, e):
  match i:
    case Tuple{_, Tuple{b, _}}:
      b

def inv.ks(-n: Nat, -env: Y.Syms(), -ks: Ks(), -ws: Hs(), -e: Fl.Val, -g: Fl.Val, -F: Y.Frs(), -G: Y.Frs(), i: Inv(n, env, ks, ws, e, g, F, G)) -> Y.Knowns(ks, g):
  match i:
    case Tuple{_, Tuple{_, Tuple{c, _}}}:
      c

def inv.ws(-n: Nat, -env: Y.Syms(), -ks: Ks(), -ws: Hs(), -e: Fl.Val, -g: Fl.Val, -F: Y.Frs(), -G: Y.Frs(), i: Inv(n, env, ks, ws, e, g, F, G)) -> Y.Helds(ws, g, G, F):
  match i:
    case Tuple{_, Tuple{_, Tuple{_, d}}}:
      d

def inv.ext(+n: Nat, +env: Y.Syms(), +ks: Ks(), +ws: Hs(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +G: Y.Frs(), i: Inv(n, env, ks, ws, e, g, F, G), +m: Nat, +g1: Fl.Val, +x: E.Ext(g, g1), l: {Fl.Val.length(g1) == m : Nat}) -> Inv(m, env, ks, ws, e, g1, F, G):
  match i:
    case Tuple{_, Tuple{b, Tuple{c, d}}}:
      (l, (Y.envs.ext(env, g, g1, e, x, b), (Y.knowns.ext(ks, g, g1, x, c), Y.helds.ext(ws, g, g1, G, F, x, d))))

# Frames
# ------

# the frames that wait are made at the end
def helds(ws: Hs(), +p: Fs.Prog, +s: Fl.Step, +c: Fl.Code, +g: Fl.Val, +G: Y.Frs(), +F: Y.Frs(), h: Y.Helds(ws, g, G, F), k: Rn.Seg(p, s, Fl.Step.next{Fl.State{c, g, F}})) -> Rn.Seg(p, s, Fl.Step.next{Fl.State{Sl.Helds.code(ws, c), g, G}}):
  match ws:
    case Nil{}:
      %Equal.sym(Y.Frs(), G, F, h) : Rn.Seg(p, s, Fl.Step.next{Fl.State{c, g, _}})
      k
    case Con{Sl.Held{+f, +as}, +rest}:
      match h:
        case Tuple{+vs, Tuple{+F1, Tuple{a, Tuple{b, r}}}}:
          helds(rest, p, s, Fl.Code.push{f, as, c}, g, G, F1, r, Rn.new.do(p, s, Fl.State{Fl.Code.push{f, as, c}, g, F1}, {==}, {==},
            (%Equal.sym(E.Mv(), Fl.Atom.vals(g, as), Some{vs}, a) : Rn.Seg(p, s, Fl.Step.with(_, x => Fl.Step.next{Fl.State{c, g, Con{Fl.Frame{f, x}, F1}}})); %b : Rn.Seg(p, s, Fl.Step.next{Fl.State{c, g, _}}); k)))

# Ends
# ----

def le.eq(+a: Nat, +b: Nat, h: {a == b : Nat}) -> E.T(Nat.is_le(a, b)):
  %h : E.T(Nat.is_le(a, _))
  K.le.refl(a)

def ends(+p: Fs.Prog, +u: Fl.State, +v: Fl.State, w: {Fs.State.words(v) == Fs.State.words(u) : Nat}, f: @f: E.T(Fl.State.is_fine(u)) -> E.T(Fl.State.is_fine(v)),
  r: Rn.R(p, Fl.State.step.of(Js.Raw(p), u), Fl.State.step.of(Js.Mid(p), v))) -> Rn.Seg(p, Fl.Step.next{u}, Fl.Step.next{v}):
  Rn.last.do(p, u, v, le.eq(Fs.State.words(v), Fs.State.words(u), w), f, Inr{r})

# no value: the old code goes wrong
def none(+p: Fs.Prog, +u: Fl.State, +t: Fl.Step, +h: {Fl.State.step.of(Js.Raw(p), u) == Fl.Step.wrong{} : Fl.Step}) -> Rn.Seg(p, Fl.Step.next{u}, t):
  Rn.old.do(p, u, t, f => (%Equal.sym(Fl.Step, Fl.State.step.of(Js.Raw(p), u), Fl.Step.wrong{}, h) : Rn.Seg(p, _, t); Rn.seg.wrong(p, t)))

def ret.fine(F: Y.Frs(), +e: Fl.Val, +a: Fl.Atom, +g: Fl.Val, +b: Fl.Atom, h: E.Hold(Fl.Atom.val(e, a), g, b), t: E.T(Fl.Ret.is_fine(e, a, F))) -> E.T(Fl.Ret.is_fine(g, b, F)):
  match F:
    case Nil{}:
      E.term.hold(e, a, g, b, h, t)
    case Con{_, _}:
      {==}

def ret.some(+p: Fs.Prog, +ok: En.Ok(p), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b), +v: Fl.Val, +xv: {Fl.Atom.val(e, a) == Some{v} : E.Mv()}, +yv: {Fl.Atom.val(g, b) == Some{v} : E.Mv()}) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.ret{b}, g, F}}):
  ends(p, Fl.State{Fl.Code.ret{a}, e, F}, Fl.State{Fl.Code.ret{b}, g, F}, (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, yv) : {Nat.add(Fs.Maybe.words(_, False{}), Fs.Frames.words(F)) == Nat.add(Fs.Maybe.words(Fl.Atom.val(e, a), False{}), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : {Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Frames.words(F)) == Nat.add(Fs.Maybe.words(_, False{}), Fs.Frames.words(F)) : Nat}; {==}),
    t => ret.fine(F, e, a, g, b, hb, t),
    (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, yv) : Rn.R(p, Fl.Step.with(Fl.Atom.val(e, a), r => Fl.Step.ret(Js.Raw(p), r, F)), Fl.Step.with(_, r => Fl.Step.ret(Js.Mid(p), r, F))); %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : Rn.R(p, Fl.Step.with(_, r => Fl.Step.ret(Js.Raw(p), r, F)), Fl.Step.with(Some{v}, r => Fl.Step.ret(Js.Mid(p), r, F))); En.ret(F, p, ok, v)))

def ret(+p: Fs.Prog, +ok: En.Ok(p), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b)) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.ret{b}, g, F}}):
  E.opt(Fl.Val, Fl.Atom.val(e, a), Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.ret{b}, g, F}}),
    n => none(p, Fl.State{Fl.Code.ret{a}, e, F}, Fl.Step.next{Fl.State{Fl.Code.ret{b}, g, F}}, (%Equal.sym(E.Mv(), Fl.Atom.val(e, a), None{}, n) : {Fl.Step.with(_, r => Fl.Step.ret(Js.Raw(p), r, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    v => xv => ret.some(p, ok, e, g, F, a, b, hb, v, xv, E.hold.of(Fl.Atom.val(e, a), g, b, v, hb, xv)))

def eval.some(+p: Fs.Prog, +ok: En.Ok(p), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b), +v: Fl.Val, +xv: {Fl.Atom.val(e, a) == Some{v} : E.Mv()}, +yv: {Fl.Atom.val(g, b) == Some{v} : E.Mv()}) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.eval{a}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.eval{b}, g, F}}):
  ends(p, Fl.State{Fl.Code.eval{a}, e, F}, Fl.State{Fl.Code.eval{b}, g, F}, (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, yv) : {Nat.add(Fs.Maybe.words(_, False{}), Fs.Frames.words(F)) == Nat.add(Fs.Maybe.words(Fl.Atom.val(e, a), False{}), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : {Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Frames.words(F)) == Nat.add(Fs.Maybe.words(_, False{}), Fs.Frames.words(F)) : Nat}; {==}),
    t => E.term.hold(e, a, g, b, hb, t),
    (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, yv) : Rn.R(p, Fl.Step.with(Fl.Atom.val(e, a), r => Fl.Step.eval(Js.Raw(p), r, F)), Fl.Step.with(_, r => Fl.Step.eval(Js.Mid(p), r, F))); %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : Rn.R(p, Fl.Step.with(_, r => Fl.Step.eval(Js.Raw(p), r, F)), Fl.Step.with(Some{v}, r => Fl.Step.eval(Js.Mid(p), r, F))); En.eval(p, ok, v, F)))

def eval(+p: Fs.Prog, +ok: En.Ok(p), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b)) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.eval{a}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.eval{b}, g, F}}):
  E.opt(Fl.Val, Fl.Atom.val(e, a), Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.eval{a}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.eval{b}, g, F}}),
    n => none(p, Fl.State{Fl.Code.eval{a}, e, F}, Fl.Step.next{Fl.State{Fl.Code.eval{b}, g, F}}, (%Equal.sym(E.Mv(), Fl.Atom.val(e, a), None{}, n) : {Fl.Step.with(_, r => Fl.Step.eval(Js.Raw(p), r, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    v => xv => eval.some(p, ok, e, g, F, a, b, hb, v, xv, E.hold.of(Fl.Atom.val(e, a), g, b, v, hb, xv)))

def app.some(+p: Fs.Prog, +ok: En.Ok(p), +d: Bool, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +a2: Fl.Atom, +b2: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b), +hb2: E.Hold(Fl.Atom.val(e, a2), g, b2), +v: Fl.Val, +xv: {Fl.Atom.val(e, a) == Some{v} : E.Mv()}, +yv: {Fl.Atom.val(g, b) == Some{v} : E.Mv()}, +v2: Fl.Val, +xv2: {Fl.Atom.val(e, a2) == Some{v2} : E.Mv()}, +yv2: {Fl.Atom.val(g, b2) == Some{v2} : E.Mv()}) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.app{d, a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.app{d, b, b2}, g, F}}):
  ends(p, Fl.State{Fl.Code.app{d, a, a2}, e, F}, Fl.State{Fl.Code.app{d, b, b2}, g, F}, (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, yv) : {Nat.add(Nat.add(Fs.Maybe.words(_, False{}), Fs.Maybe.words(Fl.Atom.val(g, b2), False{})), Fs.Frames.words(F)) == Nat.add(Nat.add(Fs.Maybe.words(Fl.Atom.val(e, a), False{}), Fs.Maybe.words(Fl.Atom.val(e, a2), False{})), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, yv2) : {Nat.add(Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Maybe.words(_, False{})), Fs.Frames.words(F)) == Nat.add(Nat.add(Fs.Maybe.words(Fl.Atom.val(e, a), False{}), Fs.Maybe.words(Fl.Atom.val(e, a2), False{})), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : {Nat.add(Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Maybe.words(Some{v2}, False{})), Fs.Frames.words(F)) == Nat.add(Nat.add(Fs.Maybe.words(_, False{}), Fs.Maybe.words(Fl.Atom.val(e, a2), False{})), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(e, a2), Some{v2}, xv2) : {Nat.add(Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Maybe.words(Some{v2}, False{})), Fs.Frames.words(F)) == Nat.add(Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Maybe.words(_, False{})), Fs.Frames.words(F)) : Nat}; {==}),
    t => E.term.hold(e, a, g, b, hb, t),
    (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, yv) : Rn.R(p, Fl.Step.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, a2), r => r2 => Fl.Step.app(Js.Raw(p), d, r, r2, F)), Fl.Step.with2(_, Fl.Atom.val(g, b2), r => r2 => Fl.Step.app(Js.Mid(p), d, r, r2, F))); %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, yv2) : Rn.R(p, Fl.Step.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, a2), r => r2 => Fl.Step.app(Js.Raw(p), d, r, r2, F)), Fl.Step.with2(Some{v}, _, r => r2 => Fl.Step.app(Js.Mid(p), d, r, r2, F))); %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : Rn.R(p, Fl.Step.with2(_, Fl.Atom.val(e, a2), r => r2 => Fl.Step.app(Js.Raw(p), d, r, r2, F)), Fl.Step.with2(Some{v}, Some{v2}, r => r2 => Fl.Step.app(Js.Mid(p), d, r, r2, F))); %Equal.sym(E.Mv(), Fl.Atom.val(e, a2), Some{v2}, xv2) : Rn.R(p, Fl.Step.with2(Some{v}, _, r => r2 => Fl.Step.app(Js.Raw(p), d, r, r2, F)), Fl.Step.with2(Some{v}, Some{v2}, r => r2 => Fl.Step.app(Js.Mid(p), d, r, r2, F))); En.app(v, p, ok, d, v2, F)))

def app(+p: Fs.Prog, +ok: En.Ok(p), +d: Bool, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +a2: Fl.Atom, +b2: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b), +hb2: E.Hold(Fl.Atom.val(e, a2), g, b2)) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.app{d, a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.app{d, b, b2}, g, F}}):
  E.opt(Fl.Val, Fl.Atom.val(e, a), Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.app{d, a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.app{d, b, b2}, g, F}}),
    n => none(p, Fl.State{Fl.Code.app{d, a, a2}, e, F}, Fl.Step.next{Fl.State{Fl.Code.app{d, b, b2}, g, F}}, (%Equal.sym(E.Mv(), Fl.Atom.val(e, a), None{}, n) : {Fl.Step.with2(_, Fl.Atom.val(e, a2), r => r2 => Fl.Step.app(Js.Raw(p), d, r, r2, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    v => xv => E.opt(Fl.Val, Fl.Atom.val(e, a2), Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.app{d, a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.app{d, b, b2}, g, F}}),
    n => none(p, Fl.State{Fl.Code.app{d, a, a2}, e, F}, Fl.Step.next{Fl.State{Fl.Code.app{d, b, b2}, g, F}}, (%Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : {Fl.Step.with2(_, Fl.Atom.val(e, a2), r => r2 => Fl.Step.app(Js.Raw(p), d, r, r2, F)) == Fl.Step.wrong{} : Fl.Step}; %Equal.sym(E.Mv(), Fl.Atom.val(e, a2), None{}, n) : {Fl.Step.with2(Some{v}, _, r => r2 => Fl.Step.app(Js.Raw(p), d, r, r2, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    v2 => xv2 => app.some(p, ok, d, e, g, F, a, b, a2, b2, hb, hb2, v, xv, E.hold.of(Fl.Atom.val(e, a), g, b, v, hb, xv), v2, xv2, E.hold.of(Fl.Atom.val(e, a2), g, b2, v2, hb2, xv2))))

def apply.some(+p: Fs.Prog, +ok: En.Ok(p), +d: Bool, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +a2: Fl.Atom, +b2: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b), +hb2: E.Hold(Fl.Atom.val(e, a2), g, b2), +v: Fl.Val, +xv: {Fl.Atom.val(e, a) == Some{v} : E.Mv()}, +yv: {Fl.Atom.val(g, b) == Some{v} : E.Mv()}, +v2: Fl.Val, +xv2: {Fl.Atom.val(e, a2) == Some{v2} : E.Mv()}, +yv2: {Fl.Atom.val(g, b2) == Some{v2} : E.Mv()}) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.apply{d, a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.apply{d, b, b2}, g, F}}):
  ends(p, Fl.State{Fl.Code.apply{d, a, a2}, e, F}, Fl.State{Fl.Code.apply{d, b, b2}, g, F}, (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, yv) : {Nat.add(Nat.add(Fs.Maybe.words(_, False{}), Fs.Maybe.words(Fl.Atom.val(g, b2), False{})), Fs.Frames.words(F)) == Nat.add(Nat.add(Fs.Maybe.words(Fl.Atom.val(e, a), False{}), Fs.Maybe.words(Fl.Atom.val(e, a2), False{})), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, yv2) : {Nat.add(Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Maybe.words(_, False{})), Fs.Frames.words(F)) == Nat.add(Nat.add(Fs.Maybe.words(Fl.Atom.val(e, a), False{}), Fs.Maybe.words(Fl.Atom.val(e, a2), False{})), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : {Nat.add(Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Maybe.words(Some{v2}, False{})), Fs.Frames.words(F)) == Nat.add(Nat.add(Fs.Maybe.words(_, False{}), Fs.Maybe.words(Fl.Atom.val(e, a2), False{})), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(e, a2), Some{v2}, xv2) : {Nat.add(Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Maybe.words(Some{v2}, False{})), Fs.Frames.words(F)) == Nat.add(Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Maybe.words(_, False{})), Fs.Frames.words(F)) : Nat}; {==}),
    t => E.term.hold(e, a, g, b, hb, t),
    (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, yv) : Rn.R(p, Fl.Step.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, a2), r => r2 => Fl.Step.apply(Js.Raw(p), d, r, r2, F)), Fl.Step.with2(_, Fl.Atom.val(g, b2), r => r2 => Fl.Step.apply(Js.Mid(p), d, r, r2, F))); %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, yv2) : Rn.R(p, Fl.Step.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, a2), r => r2 => Fl.Step.apply(Js.Raw(p), d, r, r2, F)), Fl.Step.with2(Some{v}, _, r => r2 => Fl.Step.apply(Js.Mid(p), d, r, r2, F))); %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : Rn.R(p, Fl.Step.with2(_, Fl.Atom.val(e, a2), r => r2 => Fl.Step.apply(Js.Raw(p), d, r, r2, F)), Fl.Step.with2(Some{v}, Some{v2}, r => r2 => Fl.Step.apply(Js.Mid(p), d, r, r2, F))); %Equal.sym(E.Mv(), Fl.Atom.val(e, a2), Some{v2}, xv2) : Rn.R(p, Fl.Step.with2(Some{v}, _, r => r2 => Fl.Step.apply(Js.Raw(p), d, r, r2, F)), Fl.Step.with2(Some{v}, Some{v2}, r => r2 => Fl.Step.apply(Js.Mid(p), d, r, r2, F))); En.apply(v2, p, ok, d, v, F)))

def apply(+p: Fs.Prog, +ok: En.Ok(p), +d: Bool, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +a2: Fl.Atom, +b2: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b), +hb2: E.Hold(Fl.Atom.val(e, a2), g, b2)) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.apply{d, a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.apply{d, b, b2}, g, F}}):
  E.opt(Fl.Val, Fl.Atom.val(e, a), Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.apply{d, a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.apply{d, b, b2}, g, F}}),
    n => none(p, Fl.State{Fl.Code.apply{d, a, a2}, e, F}, Fl.Step.next{Fl.State{Fl.Code.apply{d, b, b2}, g, F}}, (%Equal.sym(E.Mv(), Fl.Atom.val(e, a), None{}, n) : {Fl.Step.with2(_, Fl.Atom.val(e, a2), r => r2 => Fl.Step.apply(Js.Raw(p), d, r, r2, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    v => xv => E.opt(Fl.Val, Fl.Atom.val(e, a2), Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.apply{d, a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.apply{d, b, b2}, g, F}}),
    n => none(p, Fl.State{Fl.Code.apply{d, a, a2}, e, F}, Fl.Step.next{Fl.State{Fl.Code.apply{d, b, b2}, g, F}}, (%Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : {Fl.Step.with2(_, Fl.Atom.val(e, a2), r => r2 => Fl.Step.apply(Js.Raw(p), d, r, r2, F)) == Fl.Step.wrong{} : Fl.Step}; %Equal.sym(E.Mv(), Fl.Atom.val(e, a2), None{}, n) : {Fl.Step.with2(Some{v}, _, r => r2 => Fl.Step.apply(Js.Raw(p), d, r, r2, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    v2 => xv2 => apply.some(p, ok, d, e, g, F, a, b, a2, b2, hb, hb2, v, xv, E.hold.of(Fl.Atom.val(e, a), g, b, v, hb, xv), v2, xv2, E.hold.of(Fl.Atom.val(e, a2), g, b2, v2, hb2, xv2))))

def and.both(+a: Bool, +b: Bool, +c: Bool, +d: Bool, f: E.T(a) -> E.T(c), g: E.T(b) -> E.T(d), +h: E.T(a && b)) -> E.T(c && d):
  K.and.i(c, d, f(K.and.l(a, b, h)), g(K.and.r(a, b, h)))

def min.some(+p: Fs.Prog, +ok: En.Ok(p), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +a2: Fl.Atom, +b2: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b), +hb2: E.Hold(Fl.Atom.val(e, a2), g, b2), +v: Fl.Val, +xv: {Fl.Atom.val(e, a) == Some{v} : E.Mv()}, +yv: {Fl.Atom.val(g, b) == Some{v} : E.Mv()}, +v2: Fl.Val, +xv2: {Fl.Atom.val(e, a2) == Some{v2} : E.Mv()}, +yv2: {Fl.Atom.val(g, b2) == Some{v2} : E.Mv()}) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.min{a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.min{b, b2}, g, F}}):
  ends(p, Fl.State{Fl.Code.min{a, a2}, e, F}, Fl.State{Fl.Code.min{b, b2}, g, F}, (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, yv) : {Nat.add(Nat.add(Fs.Maybe.words(_, False{}), Fs.Maybe.words(Fl.Atom.val(g, b2), False{})), Fs.Frames.words(F)) == Nat.add(Nat.add(Fs.Maybe.words(Fl.Atom.val(e, a), False{}), Fs.Maybe.words(Fl.Atom.val(e, a2), False{})), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, yv2) : {Nat.add(Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Maybe.words(_, False{})), Fs.Frames.words(F)) == Nat.add(Nat.add(Fs.Maybe.words(Fl.Atom.val(e, a), False{}), Fs.Maybe.words(Fl.Atom.val(e, a2), False{})), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : {Nat.add(Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Maybe.words(Some{v2}, False{})), Fs.Frames.words(F)) == Nat.add(Nat.add(Fs.Maybe.words(_, False{}), Fs.Maybe.words(Fl.Atom.val(e, a2), False{})), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(e, a2), Some{v2}, xv2) : {Nat.add(Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Maybe.words(Some{v2}, False{})), Fs.Frames.words(F)) == Nat.add(Nat.add(Fs.Maybe.words(Some{v}, False{}), Fs.Maybe.words(_, False{})), Fs.Frames.words(F)) : Nat}; {==}),
    t => and.both(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, a2), Fl.Atom.is_term(g, b), Fl.Atom.is_term(g, b2), t1 => E.term.hold(e, a, g, b, hb, t1), t2 => E.term.hold(e, a2, g, b2, hb2, t2), t),
    (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, yv) : Rn.R(p, Fl.Step.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, a2), r => r2 => Fl.Step.min(r, r2, Js.Raw(p), F)), Fl.Step.with2(_, Fl.Atom.val(g, b2), r => r2 => Fl.Step.min(r, r2, Js.Mid(p), F))); %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, yv2) : Rn.R(p, Fl.Step.with2(Fl.Atom.val(e, a), Fl.Atom.val(e, a2), r => r2 => Fl.Step.min(r, r2, Js.Raw(p), F)), Fl.Step.with2(Some{v}, _, r => r2 => Fl.Step.min(r, r2, Js.Mid(p), F))); %Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : Rn.R(p, Fl.Step.with2(_, Fl.Atom.val(e, a2), r => r2 => Fl.Step.min(r, r2, Js.Raw(p), F)), Fl.Step.with2(Some{v}, Some{v2}, r => r2 => Fl.Step.min(r, r2, Js.Mid(p), F))); %Equal.sym(E.Mv(), Fl.Atom.val(e, a2), Some{v2}, xv2) : Rn.R(p, Fl.Step.with2(Some{v}, _, r => r2 => Fl.Step.min(r, r2, Js.Raw(p), F)), Fl.Step.with2(Some{v}, Some{v2}, r => r2 => Fl.Step.min(r, r2, Js.Mid(p), F))); En.min(v, v2, p, ok, F)))

def min(+p: Fs.Prog, +ok: En.Ok(p), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +a2: Fl.Atom, +b2: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b), +hb2: E.Hold(Fl.Atom.val(e, a2), g, b2)) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.min{a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.min{b, b2}, g, F}}):
  E.opt(Fl.Val, Fl.Atom.val(e, a), Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.min{a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.min{b, b2}, g, F}}),
    n => none(p, Fl.State{Fl.Code.min{a, a2}, e, F}, Fl.Step.next{Fl.State{Fl.Code.min{b, b2}, g, F}}, (%Equal.sym(E.Mv(), Fl.Atom.val(e, a), None{}, n) : {Fl.Step.with2(_, Fl.Atom.val(e, a2), r => r2 => Fl.Step.min(r, r2, Js.Raw(p), F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    v => xv => E.opt(Fl.Val, Fl.Atom.val(e, a2), Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.min{a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.min{b, b2}, g, F}}),
    n => none(p, Fl.State{Fl.Code.min{a, a2}, e, F}, Fl.Step.next{Fl.State{Fl.Code.min{b, b2}, g, F}}, (%Equal.sym(E.Mv(), Fl.Atom.val(e, a), Some{v}, xv) : {Fl.Step.with2(_, Fl.Atom.val(e, a2), r => r2 => Fl.Step.min(r, r2, Js.Raw(p), F)) == Fl.Step.wrong{} : Fl.Step}; %Equal.sym(E.Mv(), Fl.Atom.val(e, a2), None{}, n) : {Fl.Step.with2(Some{v}, _, r => r2 => Fl.Step.min(r, r2, Js.Raw(p), F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    v2 => xv2 => min.some(p, ok, e, g, F, a, b, a2, b2, hb, hb2, v, xv, E.hold.of(Fl.Atom.val(e, a), g, b, v, hb, xv), v2, xv2, E.hold.of(Fl.Atom.val(e, a2), g, b2, v2, hb2, xv2))))

def jump.some(+p: Fs.Prog, +ok: En.Ok(p), +f: Nt.Fn, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +as: Y.Atms(), +bs: Y.Atms(), +vs: Fl.Val, +x: {Fl.Atom.vals(e, as) == Some{vs} : E.Mv()}, +y: {Fl.Atom.vals(g, bs) == Some{vs} : E.Mv()}) ->
  Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.jump{f, as}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.jump{f, bs}, g, F}}):
  ends(p, Fl.State{Fl.Code.jump{f, as}, e, F}, Fl.State{Fl.Code.jump{f, bs}, g, F},
    (%Equal.sym(E.Mv(), Fl.Atom.vals(e, as), Some{vs}, x) : {Nat.add(Fs.Maybe.words(Fl.Atom.vals(g, bs), True{}), Fs.Frames.words(F)) == Nat.add(Fs.Maybe.words(_, True{}), Fs.Frames.words(F)) : Nat};
     %Equal.sym(E.Mv(), Fl.Atom.vals(g, bs), Some{vs}, y) : {Nat.add(Fs.Maybe.words(_, True{}), Fs.Frames.words(F)) == Nat.add(Fs.Maybe.words(Some{vs}, True{}), Fs.Frames.words(F)) : Nat}; {==}),
    t => t,
    (%Equal.sym(E.Mv(), Fl.Atom.vals(e, as), Some{vs}, x) : Rn.R(p, Fl.Step.with(_, w => Fl.Step.enter(Fl.Block.find(Js.Raw(p), f), Fl.Way.run{}, w, F)), Fl.Step.with(Fl.Atom.vals(g, bs), w => Fl.Step.enter(Fl.Block.find(Js.Mid(p), f), Fl.Way.run{}, w, F)));
     %Equal.sym(E.Mv(), Fl.Atom.vals(g, bs), Some{vs}, y) : Rn.R(p, Fl.Step.with(Some{vs}, w => Fl.Step.enter(Fl.Block.find(Js.Raw(p), f), Fl.Way.run{}, w, F)), Fl.Step.with(_, w => Fl.Step.enter(Fl.Block.find(Js.Mid(p), f), Fl.Way.run{}, w, F)));
     En.enter(p, ok, f, Fl.Way.run{}, vs, F)))

def jump(+p: Fs.Prog, +ok: En.Ok(p), +f: Nt.Fn, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +as: Y.Atms(), +bs: Y.Atms(), +h: E.Vals(as, e, bs, g)) ->
  Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.jump{f, as}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.jump{f, bs}, g, F}}):
  E.opt(Fl.Val, Fl.Atom.vals(e, as), Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.jump{f, as}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.jump{f, bs}, g, F}}),
    n => none(p, Fl.State{Fl.Code.jump{f, as}, e, F}, Fl.Step.next{Fl.State{Fl.Code.jump{f, bs}, g, F}}, (%Equal.sym(E.Mv(), Fl.Atom.vals(e, as), None{}, n) : {Fl.Step.with(_, w => Fl.Step.enter(Fl.Block.find(Js.Raw(p), f), Fl.Way.run{}, w, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    vs => x => jump.some(p, ok, f, e, g, F, as, bs, vs, x, E.vals.hold(as, e, bs, g, vs, h, x)))

def stuck(+p: Fs.Prog, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs()) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.stuck{}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.stuck{}, g, F}}):
  ends(p, Fl.State{Fl.Code.stuck{}, e, F}, Fl.State{Fl.Code.stuck{}, g, F}, {==}, t => t, Inl{{==}})
