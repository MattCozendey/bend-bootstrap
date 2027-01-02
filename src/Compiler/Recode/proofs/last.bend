# recode: the last instruction of a block
# =======================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Select/impl.bend as Sl
import ../impl.bend as Rc
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./twin.bend as Js
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../../Select/proofs/join_got.bend as G
import ./run.bend as Rn
import ./end.bend as En
import ../../../Shared/proofs/lin.bend as L
import ./terms.bend as Te
import ../../Select/proofs/terms.bend as Te2

# Ends
# ----

def ends(+p: Js.Twin, +u: Fl.State, +v: Fl.State, w: {Fs.State.words(v) == Fs.State.words(u) : Nat}, f: @f: K.Yes(Fl.State.is_fine(u)) -> K.Yes(Fl.State.is_fine(v)),
  r: Rn.R(p, Fl.State.step.of(Js.Raw(p), u), Fl.State.step.of(Js.Mid(p), v))) -> Rn.Seg(p, Fl.Step.next{u}, Fl.Step.next{v}):
  Rn.last.do(p, u, v, L.eq.le(Fs.State.words(v), Fs.State.words(u), w), f, Inr{r})

# no value: the old code goes wrong
def none(+p: Js.Twin, +u: Fl.State, +t: Fl.Step, +h: {Fl.State.step.of(Js.Raw(p), u) == Fl.Step.wrong{} : Fl.Step}) -> Rn.Seg(p, Fl.Step.next{u}, t):
  Rn.old.do(p, u, t, f => (%Equal.sym(Fl.Step, Fl.State.step.of(Js.Raw(p), u), Fl.Step.wrong{}, h) : Rn.Seg(p, _, t); Rn.seg.wrong(p, t)))

def ret(+p: Js.Twin, +ok: En.Ok(p), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b)) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.ret{a}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.ret{b}, g, F}}):
  +t4: Fl.State = Fl.State{Fl.Code.ret{b}, g, F}
  +t3: Fl.State = Fl.State{Fl.Code.ret{a}, e, F}
  +t1 = Fl.Atom.val(e, a)
  E.opt(Fl.Val, t1, Rn.Seg(p, Fl.Step.next{t3}, Fl.Step.next{t4}),
    n => none(p, t3, Fl.Step.next{t4}, (%Equal.sym(E.Mv(), t1, None{}, n) : {Fl.Step.with(_, r => Fl.Step.ret(Js.Raw(p), r, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    +v => +xv => ends(p, t3, t4, (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, E.hold.of(t1, g, b, v, hb, xv)) : {Nat.add(Fs.Maybe.words(_, False{}), Fs.Frames.words(F)) == Nat.add(Te.words.val(e, a), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), t1, Some{v}, xv) : {Nat.add(Te2.words.of2(v), Fs.Frames.words(F)) == Nat.add(Fs.Maybe.words(_, False{}), Fs.Frames.words(F)) : Nat}; {==}), t => {\{Nil: t2 => E.term.hold(e, a, g, b, hb, t2); \{Con: _ => _ => t2 => {==}; \{}}} : @F2: Y.Frs() -> @t2: K.Yes(Fl.Ret.is_fine(e, a, F2)) -> K.Yes(Fl.Ret.is_fine(g, b, F2))}(F, t), (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, E.hold.of(t1, g, b, v, hb, xv)) : Rn.R(p, Fl.Step.with(t1, r2 => Fl.Step.ret(Js.Raw(p), r2, F)), Fl.Step.with(_, r2 => Fl.Step.ret(Js.Mid(p), r2, F))); %Equal.sym(E.Mv(), t1, Some{v}, xv) : Rn.R(p, Fl.Step.with(_, r2 => Fl.Step.ret(Js.Raw(p), r2, F)), Fl.Step.with(Some{v}, r2 => Fl.Step.ret(Js.Mid(p), r2, F))); En.ret(F, p, ok, v))))

def eval(+p: Js.Twin, +ok: En.Ok(p), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b)) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.eval{a}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.eval{b}, g, F}}):
  +t3: Fl.State = Fl.State{Fl.Code.eval{b}, g, F}
  +t2: Fl.State = Fl.State{Fl.Code.eval{a}, e, F}
  +t1 = Fl.Atom.val(e, a)
  E.opt(Fl.Val, t1, Rn.Seg(p, Fl.Step.next{t2}, Fl.Step.next{t3}),
    n => none(p, t2, Fl.Step.next{t3}, (%Equal.sym(E.Mv(), t1, None{}, n) : {Fl.Step.with(_, r => Fl.Step.eval(Js.Raw(p), r, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    +v => +xv => ends(p, t2, t3, (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, E.hold.of(t1, g, b, v, hb, xv)) : {Nat.add(Fs.Maybe.words(_, False{}), Fs.Frames.words(F)) == Nat.add(Te.words.val(e, a), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), t1, Some{v}, xv) : {Nat.add(Te2.words.of2(v), Fs.Frames.words(F)) == Nat.add(Fs.Maybe.words(_, False{}), Fs.Frames.words(F)) : Nat}; {==}), t => E.term.hold(e, a, g, b, hb, t), (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, E.hold.of(t1, g, b, v, hb, xv)) : Rn.R(p, Fl.Step.with(t1, r2 => Fl.Step.eval(Js.Raw(p), r2, F)), Fl.Step.with(_, r2 => Fl.Step.eval(Js.Mid(p), r2, F))); %Equal.sym(E.Mv(), t1, Some{v}, xv) : Rn.R(p, Fl.Step.with(_, r2 => Fl.Step.eval(Js.Raw(p), r2, F)), Fl.Step.with(Some{v}, r2 => Fl.Step.eval(Js.Mid(p), r2, F))); En.eval.if(Fl.Val.is_data(v), v, p, ok, F))))

def app(+p: Js.Twin, +ok: En.Ok(p), +d: Bool, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +a2: Fl.Atom, +b2: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b), +hb2: E.Hold(Fl.Atom.val(e, a2), g, b2)) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.app{d, a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.app{d, b, b2}, g, F}}):
  -t7 = Nat.add(Te.add.val(e, a, a2), Fs.Frames.words(F))
  +t4 = Fl.Atom.val(e, a)
  +t3: Fl.State = Fl.State{Fl.Code.app{d, a, a2}, e, F}
  +t2: Fl.Step = Fl.Step.next{Fl.State{Fl.Code.app{d, b, b2}, g, F}}
  +t1 = Fl.Atom.val(e, a2)
  -t6 = Fl.Step.with2(t4, t1, r3 => r22 => Fl.Step.app(Js.Raw(p), d, r3, r22, F))
  E.opt(Fl.Val, t4, Rn.Seg(p, Fl.Step.next{t3}, t2),
    n => none(p, t3, t2, (%Equal.sym(E.Mv(), t4, None{}, n) : {Fl.Step.with2(_, t1, r => r2 => Fl.Step.app(Js.Raw(p), d, r, r2, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    +v => +xv => E.opt(Fl.Val, t1, Rn.Seg(p, Fl.Step.next{t3}, t2),
    n => none(p, t3, t2, (%Equal.sym(E.Mv(), t4, Some{v}, xv) : {Fl.Step.with2(_, t1, r => r2 => Fl.Step.app(Js.Raw(p), d, r, r2, F)) == Fl.Step.wrong{} : Fl.Step}; %Equal.sym(E.Mv(), t1, None{}, n) : {Fl.Step.with2(Some{v}, _, r => r2 => Fl.Step.app(Js.Raw(p), d, r, r2, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    +v2 => +xv2 => (-t8 = Nat.add(Te2.add.of22(v, v2), Fs.Frames.words(F)); (-t5 = Fl.Step.with2(Some{v}, Some{v2}, r3 => r22 => Fl.Step.app(Js.Mid(p), d, r3, r22, F)); ends(p, t3, Fl.State{Fl.Code.app{d, b, b2}, g, F}, (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, E.hold.of(t4, g, b, v, hb, xv)) : {Nat.add(Nat.add(Fs.Maybe.words(_, False{}), Te.words.val(g, b2)), Fs.Frames.words(F)) == t7 : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, E.hold.of(t1, g, b2, v2, hb2, xv2)) : {Nat.add(Nat.add(Te2.words.of2(v), Fs.Maybe.words(_, False{})), Fs.Frames.words(F)) == t7 : Nat}; %Equal.sym(E.Mv(), t4, Some{v}, xv) : {t8 == Nat.add(Nat.add(Fs.Maybe.words(_, False{}), Te.words.val(e, a2)), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), t1, Some{v2}, xv2) : {t8 == Nat.add(Nat.add(Te2.words.of2(v), Fs.Maybe.words(_, False{})), Fs.Frames.words(F)) : Nat}; {==}), t => E.term.hold(e, a, g, b, hb, t), (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, E.hold.of(t4, g, b, v, hb, xv)) : Rn.R(p, t6, Fl.Step.with2(_, Fl.Atom.val(g, b2), r3 => r22 => Fl.Step.app(Js.Mid(p), d, r3, r22, F))); %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, E.hold.of(t1, g, b2, v2, hb2, xv2)) : Rn.R(p, t6, Fl.Step.with2(Some{v}, _, r3 => r22 => Fl.Step.app(Js.Mid(p), d, r3, r22, F))); %Equal.sym(E.Mv(), t4, Some{v}, xv) : Rn.R(p, Fl.Step.with2(_, t1, r3 => r22 => Fl.Step.app(Js.Raw(p), d, r3, r22, F)), t5); %Equal.sym(E.Mv(), t1, Some{v2}, xv2) : Rn.R(p, Fl.Step.with2(Some{v}, _, r3 => r22 => Fl.Step.app(Js.Raw(p), d, r3, r22, F)), t5); En.app(v, p, ok, d, v2, F)))))))

def apply(+p: Js.Twin, +ok: En.Ok(p), +d: Bool, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +a2: Fl.Atom, +b2: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b), +hb2: E.Hold(Fl.Atom.val(e, a2), g, b2)) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.apply{d, a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.apply{d, b, b2}, g, F}}):
  -t7 = Nat.add(Te.add.val(e, a, a2), Fs.Frames.words(F))
  +t4 = Fl.Atom.val(e, a)
  +t3: Fl.State = Fl.State{Fl.Code.apply{d, a, a2}, e, F}
  +t2: Fl.Step = Fl.Step.next{Fl.State{Fl.Code.apply{d, b, b2}, g, F}}
  +t1 = Fl.Atom.val(e, a2)
  -t6 = Fl.Step.with2(t4, t1, r3 => r22 => Fl.Step.apply(Js.Raw(p), d, r3, r22, F))
  E.opt(Fl.Val, t4, Rn.Seg(p, Fl.Step.next{t3}, t2),
    n => none(p, t3, t2, (%Equal.sym(E.Mv(), t4, None{}, n) : {Fl.Step.with2(_, t1, r => r2 => Fl.Step.apply(Js.Raw(p), d, r, r2, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    +v => +xv => E.opt(Fl.Val, t1, Rn.Seg(p, Fl.Step.next{t3}, t2),
    n => none(p, t3, t2, (%Equal.sym(E.Mv(), t4, Some{v}, xv) : {Fl.Step.with2(_, t1, r => r2 => Fl.Step.apply(Js.Raw(p), d, r, r2, F)) == Fl.Step.wrong{} : Fl.Step}; %Equal.sym(E.Mv(), t1, None{}, n) : {Fl.Step.with2(Some{v}, _, r => r2 => Fl.Step.apply(Js.Raw(p), d, r, r2, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    +v2 => +xv2 => (-t8 = Nat.add(Te2.add.of22(v, v2), Fs.Frames.words(F)); (-t5 = Fl.Step.with2(Some{v}, Some{v2}, r3 => r22 => Fl.Step.apply(Js.Mid(p), d, r3, r22, F)); ends(p, t3, Fl.State{Fl.Code.apply{d, b, b2}, g, F}, (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, E.hold.of(t4, g, b, v, hb, xv)) : {Nat.add(Nat.add(Fs.Maybe.words(_, False{}), Te.words.val(g, b2)), Fs.Frames.words(F)) == t7 : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, E.hold.of(t1, g, b2, v2, hb2, xv2)) : {Nat.add(Nat.add(Te2.words.of2(v), Fs.Maybe.words(_, False{})), Fs.Frames.words(F)) == t7 : Nat}; %Equal.sym(E.Mv(), t4, Some{v}, xv) : {t8 == Nat.add(Nat.add(Fs.Maybe.words(_, False{}), Te.words.val(e, a2)), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), t1, Some{v2}, xv2) : {t8 == Nat.add(Nat.add(Te2.words.of2(v), Fs.Maybe.words(_, False{})), Fs.Frames.words(F)) : Nat}; {==}), t => E.term.hold(e, a, g, b, hb, t), (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, E.hold.of(t4, g, b, v, hb, xv)) : Rn.R(p, t6, Fl.Step.with2(_, Fl.Atom.val(g, b2), r3 => r22 => Fl.Step.apply(Js.Mid(p), d, r3, r22, F))); %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, E.hold.of(t1, g, b2, v2, hb2, xv2)) : Rn.R(p, t6, Fl.Step.with2(Some{v}, _, r3 => r22 => Fl.Step.apply(Js.Mid(p), d, r3, r22, F))); %Equal.sym(E.Mv(), t4, Some{v}, xv) : Rn.R(p, Fl.Step.with2(_, t1, r3 => r22 => Fl.Step.apply(Js.Raw(p), d, r3, r22, F)), t5); %Equal.sym(E.Mv(), t1, Some{v2}, xv2) : Rn.R(p, Fl.Step.with2(Some{v}, _, r3 => r22 => Fl.Step.apply(Js.Raw(p), d, r3, r22, F)), t5); En.apply(v2, p, ok, d, v, F)))))))

def min(+p: Js.Twin, +ok: En.Ok(p), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +a: Fl.Atom, +b: Fl.Atom, +a2: Fl.Atom, +b2: Fl.Atom, +hb: E.Hold(Fl.Atom.val(e, a), g, b), +hb2: E.Hold(Fl.Atom.val(e, a2), g, b2)) -> Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.min{a, a2}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.min{b, b2}, g, F}}):
  -t7 = Nat.add(Te.add.val(e, a, a2), Fs.Frames.words(F))
  +t4: Fl.State = Fl.State{Fl.Code.min{a, a2}, e, F}
  +t3 = Fl.Atom.val(e, a)
  +t2: Fl.Step = Fl.Step.next{Fl.State{Fl.Code.min{b, b2}, g, F}}
  +t1 = Fl.Atom.val(e, a2)
  -t6 = Fl.Step.with2(t3, t1, r3 => r22 => Fl.Step.min(r3, r22, Js.Raw(p), F))
  E.opt(Fl.Val, t3, Rn.Seg(p, Fl.Step.next{t4}, t2),
    n => none(p, t4, t2, (%Equal.sym(E.Mv(), t3, None{}, n) : {Fl.Step.with2(_, t1, r => r2 => Fl.Step.min(r, r2, Js.Raw(p), F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    +v => +xv => E.opt(Fl.Val, t1, Rn.Seg(p, Fl.Step.next{t4}, t2),
    n => none(p, t4, t2, (%Equal.sym(E.Mv(), t3, Some{v}, xv) : {Fl.Step.with2(_, t1, r => r2 => Fl.Step.min(r, r2, Js.Raw(p), F)) == Fl.Step.wrong{} : Fl.Step}; %Equal.sym(E.Mv(), t1, None{}, n) : {Fl.Step.with2(Some{v}, _, r => r2 => Fl.Step.min(r, r2, Js.Raw(p), F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    +v2 => +xv2 => (-t8 = Nat.add(Te2.add.of22(v, v2), Fs.Frames.words(F)); (-t5 = Fl.Step.with2(Some{v}, Some{v2}, r3 => r22 => Fl.Step.min(r3, r22, Js.Mid(p), F)); ends(p, t4, Fl.State{Fl.Code.min{b, b2}, g, F}, (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, E.hold.of(t3, g, b, v, hb, xv)) : {Nat.add(Nat.add(Fs.Maybe.words(_, False{}), Te.words.val(g, b2)), Fs.Frames.words(F)) == t7 : Nat}; %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, E.hold.of(t1, g, b2, v2, hb2, xv2)) : {Nat.add(Nat.add(Te2.words.of2(v), Fs.Maybe.words(_, False{})), Fs.Frames.words(F)) == t7 : Nat}; %Equal.sym(E.Mv(), t3, Some{v}, xv) : {t8 == Nat.add(Nat.add(Fs.Maybe.words(_, False{}), Te.words.val(e, a2)), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), t1, Some{v2}, xv2) : {t8 == Nat.add(Nat.add(Te2.words.of2(v), Fs.Maybe.words(_, False{})), Fs.Frames.words(F)) : Nat}; {==}), +t => K.and.i(Fl.Atom.is_term(g, b), Fl.Atom.is_term(g, b2), E.term.hold(e, a, g, b, hb, K.and.l(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, a2), t)), E.term.hold(e, a2, g, b2, hb2, K.and.r(Fl.Atom.is_term(e, a), Fl.Atom.is_term(e, a2), t))), (%Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, E.hold.of(t3, g, b, v, hb, xv)) : Rn.R(p, t6, Fl.Step.with2(_, Fl.Atom.val(g, b2), r3 => r22 => Fl.Step.min(r3, r22, Js.Mid(p), F))); %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{v2}, E.hold.of(t1, g, b2, v2, hb2, xv2)) : Rn.R(p, t6, Fl.Step.with2(Some{v}, _, r3 => r22 => Fl.Step.min(r3, r22, Js.Mid(p), F))); %Equal.sym(E.Mv(), t3, Some{v}, xv) : Rn.R(p, Fl.Step.with2(_, t1, r3 => r22 => Fl.Step.min(r3, r22, Js.Raw(p), F)), t5); %Equal.sym(E.Mv(), t1, Some{v2}, xv2) : Rn.R(p, Fl.Step.with2(Some{v}, _, r3 => r22 => Fl.Step.min(r3, r22, Js.Raw(p), F)), t5); En.min(v, v2, p, ok, F)))))))

def jump(+p: Js.Twin, +ok: En.Ok(p), +f: Nt.Fn, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +as: Y.Atms(), +bs: Y.Atms(), +h: E.Vals(as, e, bs, g)) ->
  Rn.Seg(p, Fl.Step.next{Fl.State{Fl.Code.jump{f, as}, e, F}}, Fl.Step.next{Fl.State{Fl.Code.jump{f, bs}, g, F}}):
  -t5 = Fl.Block.find(Js.Raw(p), f)
  -t4 = Fl.Atom.vals(g, bs)
  +t3 = Fl.Atom.vals(e, as)
  +t2: Fl.State = Fl.State{Fl.Code.jump{f, bs}, g, F}
  +t1: Fl.State = Fl.State{Fl.Code.jump{f, as}, e, F}
  E.opt(Fl.Val, t3, Rn.Seg(p, Fl.Step.next{t1}, Fl.Step.next{t2}),
    n => none(p, t1, Fl.Step.next{t2}, (%Equal.sym(E.Mv(), t3, None{}, n) : {Fl.Step.with(_, w => Fl.Step.enter(t5, Fl.Way.run{}, w, F)) == Fl.Step.wrong{} : Fl.Step}; {==})),
    +vs => +x => ends(p, t1, t2, (%Equal.sym(E.Mv(), t3, Some{vs}, x) : {Nat.add(Fs.Maybe.words(t4, True{}), Fs.Frames.words(F)) == Nat.add(Fs.Maybe.words(_, True{}), Fs.Frames.words(F)) : Nat}; %Equal.sym(E.Mv(), t4, Some{vs}, E.vals.hold(as, e, bs, g, vs, h, x)) : {Nat.add(Fs.Maybe.words(_, True{}), Fs.Frames.words(F)) == Nat.add(Fs.Maybe.words(Some{vs}, True{}), Fs.Frames.words(F)) : Nat}; {==}), t => t, (%Equal.sym(E.Mv(), t3, Some{vs}, x) : Rn.R(p, Fl.Step.with(_, w2 => Fl.Step.enter(t5, Fl.Way.run{}, w2, F)), Fl.Step.with(t4, w2 => Fl.Step.enter(Fl.Block.find(Js.Mid(p), f), Fl.Way.run{}, w2, F))); %Equal.sym(E.Mv(), t4, Some{vs}, E.vals.hold(as, e, bs, g, vs, h, x)) : Rn.R(p, Fl.Step.with(Some{vs}, w2 => Fl.Step.enter(t5, Fl.Way.run{}, w2, F)), Fl.Step.with(_, w2 => Fl.Step.enter(Fl.Block.find(Js.Mid(p), f), Fl.Way.run{}, w2, F))); En.enter(p, ok, f, Fl.Way.run{}, vs, F))))
