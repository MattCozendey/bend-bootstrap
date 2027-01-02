# recode: an instruction of both codes
# ====================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Select/impl.bend as Sl
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../../Select/proofs/join_ins.bend as I
import ../impl.bend as Rc
import ./twin.bend as Js
import ./know.bend as Kn
import ./run.bend as Rn
import ./last.bend as La
import ./step.bend as St
import ../../../Shared/proofs/lin.bend as L

def hold(-e: Fl.Val, -a: Fl.Atom, -g: Fl.Val, -b: Fl.Atom, h: Kn.Held(e, a, g, b)) -> E.Hold(Fl.Atom.val(e, a), g, b):
  match h:
    case Tuple{x, _}:
      x

def kept(-e: Fl.Val, -a: Fl.Atom, -g: Fl.Val, -b: Fl.Atom, h: Kn.Held(e, a, g, b)) -> E.Kept(a, b):
  match h:
    case Tuple{_, y}:
      y

# both codes do the same operation
def op.both(+p: Js.Twin, +o: Fl.Op, +o1: Fl.Op, +c: Fl.Code, +c2: Fl.Code, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +h: Kn.Ops(o, o1, e, g),
  k: @+x: Fl.Val -> @+r: {Fl.Op.run(o, e) == Some{x} : E.Mv()} -> @+r2: {Fl.Op.run(o1, g) == Some{x} : E.Mv()} -> Rn.Seg(p, St.At(c, Fl.Val.snoc(e, x), F), St.At(c2, Fl.Val.snoc(g, x), F))) -> Rn.Seg(p, St.At(Fl.Code.op{o, c}, e, F), St.At(Fl.Code.op{o1, c2}, g, F)):
  +t3: Fl.Code = Fl.Code.op{o1, c2}
  +t1: Fl.State = Fl.State{Fl.Code.op{o, c}, e, F}
  E.opt(Fl.Val, Fl.Op.run(o, e), Rn.Seg(p, St.At(Fl.Code.op{o, c}, e, F), St.At(t3, g, F)),
    q => La.none(p, t1, St.At(t3, g, F), (%Equal.sym(E.Mv(), Fl.Op.run(o, e), None{}, q) : {Fl.Step.with(_, w => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w), F}}) == Fl.Step.wrong{} : Fl.Step}; {==})),
    +x => +r => (+t2 = Kn.ops.run(o, o1, e, g, x, h, r); Rn.both.do(p, t1, Fl.State{t3, g, F}, L.eq.le(Fs.State.words(Fl.State{t3, g, F}), Fs.State.words(t1), {\{Tuple: +bs => \{Tuple: _ => +q2 => (%q2 : {Fs.State.words(Fl.State{Fl.Code.op{_, c2}, g, F}) == Fs.State.words(t1) : Nat}; I.op.words(o, c, c2, e, g, F, F, bs, x, r, (%Equal.sym(Fl.Op, Sl.Op.on(o, bs), o1, q2) : {Fl.Op.run(_, g) == Some{x} : E.Mv()}; t2))); \{}}; \{}} : @h2: Kn.Ops(o, o1, e, g) -> {Fs.State.words(Fl.State{t3, g, F}) == Fs.State.words(t1) : Nat}}(h)), t => Kn.ops.fine(o, o1, e, g, h, t), t => (%Equal.sym(E.Mv(), Fl.Op.run(o, e), Some{x}, r) : Rn.Seg(p, Fl.Step.with(_, w2 => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w2), F}}), Fl.Step.with(Fl.Op.run(o1, g), w2 => Fl.Step.next{Fl.State{c2, Fl.Val.snoc(g, w2), F}})); %Equal.sym(E.Mv(), Fl.Op.run(o1, g), Some{x}, t2) : Rn.Seg(p, Fl.Step.with(Some{x}, w2 => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w2), F}}), Fl.Step.with(_, w2 => Fl.Step.next{Fl.State{c2, Fl.Val.snoc(g, w2), F}})); k(x, r, t2)))))

# the old code does an operation, and the new one waits
def op.old(+p: Js.Twin, +o: Fl.Op, +c: Fl.Code, +e: Fl.Val, +F: Y.Frs(), +t: Fl.Step, k: @+x: Fl.Val -> @+r: {Fl.Op.run(o, e) == Some{x} : E.Mv()} -> Rn.Seg(p, St.At(c, Fl.Val.snoc(e, x), F), t)) -> Rn.Seg(p, St.At(Fl.Code.op{o, c}, e, F), t):
  Rn.old.do(p, Fl.State{Fl.Code.op{o, c}, e, F}, t, f => Rn.with.old(p, Fl.Op.run(o, e), Fl.Op.run(o, e), {==}, w => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w), F}}, t, x => r => k(x, r)))
# Instructions
# ------------


def num(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +t: Nt.Num, +a: Fl.Atom, +a1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, ls, m, ks), ihd: St.Go(p, d, d2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.num{t, a, c, d}, e, F), St.At(Fl.Code.num{t, a1, c2, d2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.num{t, a, c, d}, e, F}, Fl.State{Fl.Code.num{t, a1, c2, d2}, g, F}, {==}, t => E.term.hold(e, a, g, a1, hold(e, a, g, a1, ha), t),
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.pick(Fl.Val.is_num(t, w), c, d, e, F), w => Fl.Step.pick(Fl.Val.is_num(t, w), c2, d2, g, F), hold(e, a, g, a1, ha),
      w => St.pick(Fl.Val.is_num(t, w), p, ls, m, ks, e, g, F, i, c, c2, d, d2, ihc, ihd)))

def put(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +b: Fl.Atom, +b1: Fl.Atom, +b2: Fl.Atom, +b21: Fl.Atom, +x: Fl.Atom, +x1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, +ha: Kn.Held(e, a, g, a1), +hb: Kn.Held(e, b, g, b1), +hb2: Kn.Held(e, b2, g, b21), +hx: Kn.Held(e, x, g, x1), ihc: St.Go(p, c, c2, Rc.Levels.more(ls, 1n, m), 1n+m, ks), ihd: St.Go(p, d, d2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.put{a, b, b2, x, c, d}, e, F), St.At(Fl.Code.put{a1, b1, b21, x1, c2, d2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.put{a, b, b2, x, c, d}, e, F}, Fl.State{Fl.Code.put{a1, b1, b21, x1, c2, d2}, g, F}, {==}, t => E.put.hold(e, a, b, b2, x, g, a1, b1, b21, x1, hold(e, a, g, a1, ha), kept(e, b, g, b1, hb), hold(e, b2, g, b21, hb2), hold(e, x, g, x1, hx), t),
    f => Rn.with2.both(p, Fl.Atom.val(e, a), Fl.Atom.val(e, x), g, a1, x1, v => w => Fl.Step.with2(Fl.Atom.val(e, b), Fl.Atom.val(e, b2), y => y2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(b), v, y, y2, n0 => i0 => Fl.Val.write(v, n0, i0, w)), c, d, e, F)), v => w => Fl.Step.with2(Fl.Atom.val(g, b1), Fl.Atom.val(g, b21), y => y2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(b1), v, y, y2, n0 => i0 => Fl.Val.write(v, n0, i0, w)), c2, d2, g, F)), hold(e, a, g, a1, ha), hold(e, x, g, x1, hx),
      v => w => Rn.index.both(p, b, Fl.Atom.val(e, b), Fl.Atom.val(e, b2), g, b1, b21, v, n0 => i0 => Fl.Val.write(v, n0, i0, w), u => Fl.Step.array(u, c, d, e, F), u => Fl.Step.array(u, c2, d2, g, F), hold(e, b, g, b1, hb), hold(e, b2, g, b21, hb2), kept(e, b, g, b1, hb), {==},
        u => St.array(u, p, ls, m, ks, e, g, F, i, c, c2, d, d2, ihc, ihd))))

def push(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +f: Nt.Fn, +l: Y.Atms(), +l1: Y.Atms(), +c: Fl.Code, +c2: Fl.Code, +hl: E.Vals(l, e, l1, g), ihc: St.Go(p, c, c2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.push{f, l, c}, e, F), St.At(Fl.Code.push{f, l1, c2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.push{f, l, c}, e, F}, Fl.State{Fl.Code.push{f, l1, c2}, g, F}, {==}, t => {==},
    t => Rn.with.old(p, Fl.Atom.vals(e, l), Fl.Atom.vals(e, l), {==}, w => Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{f, w}, F}}}, Fl.Step.with(Fl.Atom.vals(g, l1), w => Fl.Step.next{Fl.State{c2, g, Con{Fl.Frame{f, w}, F}}}),
      +w => q => (%Equal.sym(E.Mv(), Fl.Atom.vals(g, l1), Some{w}, E.vals.hold(l, e, l1, g, w, hl, q)) : Rn.Seg(p, St.At(c, e, Con{Fl.Frame{f, w}, F}), Fl.Step.with(_, w0 => Fl.Step.next{Fl.State{c2, g, Con{Fl.Frame{f, w0}, F}}}));
        ihc(e, g, Con{Fl.Frame{f, w}, F}, i))))
