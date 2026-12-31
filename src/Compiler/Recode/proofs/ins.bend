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

def hold(-e: Fl.Val, -a: Fl.Atom, -g: Fl.Val, -b: Fl.Atom, h: Kn.Held(e, a, g, b)) -> E.Hold(Fl.Atom.val(e, a), g, b):
  match h:
    case Tuple{x, _}:
      x

def kept(-e: Fl.Val, -a: Fl.Atom, -g: Fl.Val, -b: Fl.Atom, h: Kn.Held(e, a, g, b)) -> E.Kept(a, b):
  match h:
    case Tuple{_, y}:
      y

# Operations
# ----------

def op.words(+o: Fl.Op, +o1: Fl.Op, +c: Fl.Code, +c2: Fl.Code, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +x: Fl.Val, h: Kn.Ops(o, o1, e, g), +r: {Fl.Op.run(o, e) == Some{x} : E.Mv()}, +r2: {Fl.Op.run(o1, g) == Some{x} : E.Mv()}) ->
  {Fs.State.words(Fl.State{Fl.Code.op{o1, c2}, g, F}) == Fs.State.words(Fl.State{Fl.Code.op{o, c}, e, F}) : Nat}:
  match h:
    case Tuple{+bs, Tuple{v, +q}}:
      %q : {Fs.State.words(Fl.State{Fl.Code.op{_, c2}, g, F}) == Fs.State.words(Fl.State{Fl.Code.op{o, c}, e, F}) : Nat}
      I.op.words(o, c, c2, e, g, F, F, bs, x, r, (%Equal.sym(Fl.Op, Sl.Op.on(o, bs), o1, q) : {Fl.Op.run(_, g) == Some{x} : E.Mv()}; r2))

def op.go(+p: Js.Twin, +o: Fl.Op, +o1: Fl.Op, +c: Fl.Code, +c2: Fl.Code, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +h: Kn.Ops(o, o1, e, g), +x: Fl.Val, +r: {Fl.Op.run(o, e) == Some{x} : E.Mv()}, +r2: {Fl.Op.run(o1, g) == Some{x} : E.Mv()},
  k: @+x: Fl.Val -> @+r: {Fl.Op.run(o, e) == Some{x} : E.Mv()} -> @+r2: {Fl.Op.run(o1, g) == Some{x} : E.Mv()} -> Rn.Seg(p, St.At(c, Fl.Val.snoc(e, x), F), St.At(c2, Fl.Val.snoc(g, x), F))) -> Rn.Seg(p, St.At(Fl.Code.op{o, c}, e, F), St.At(Fl.Code.op{o1, c2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.op{o, c}, e, F}, Fl.State{Fl.Code.op{o1, c2}, g, F}, {==}, La.le.eq(Fs.State.words(Fl.State{Fl.Code.op{o1, c2}, g, F}), Fs.State.words(Fl.State{Fl.Code.op{o, c}, e, F}), op.words(o, o1, c, c2, e, g, F, x, h, r, r2)), t => Kn.ops.fine(o, o1, e, g, h, t),
    t => (%Equal.sym(E.Mv(), Fl.Op.run(o, e), Some{x}, r) : Rn.Seg(p, Fl.Step.with(_, w => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w), F}}), Fl.Step.with(Fl.Op.run(o1, g), w => Fl.Step.next{Fl.State{c2, Fl.Val.snoc(g, w), F}}));
      %Equal.sym(E.Mv(), Fl.Op.run(o1, g), Some{x}, r2) : Rn.Seg(p, Fl.Step.with(Some{x}, w => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w), F}}), Fl.Step.with(_, w => Fl.Step.next{Fl.State{c2, Fl.Val.snoc(g, w), F}}));
      k(x, r, r2)))

# both codes do the same operation
def op.both(+p: Js.Twin, +o: Fl.Op, +o1: Fl.Op, +c: Fl.Code, +c2: Fl.Code, +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +h: Kn.Ops(o, o1, e, g),
  k: @+x: Fl.Val -> @+r: {Fl.Op.run(o, e) == Some{x} : E.Mv()} -> @+r2: {Fl.Op.run(o1, g) == Some{x} : E.Mv()} -> Rn.Seg(p, St.At(c, Fl.Val.snoc(e, x), F), St.At(c2, Fl.Val.snoc(g, x), F))) -> Rn.Seg(p, St.At(Fl.Code.op{o, c}, e, F), St.At(Fl.Code.op{o1, c2}, g, F)):
  E.opt(Fl.Val, Fl.Op.run(o, e), Rn.Seg(p, St.At(Fl.Code.op{o, c}, e, F), St.At(Fl.Code.op{o1, c2}, g, F)),
    q => La.none(p, Fl.State{Fl.Code.op{o, c}, e, F}, St.At(Fl.Code.op{o1, c2}, g, F), (%Equal.sym(E.Mv(), Fl.Op.run(o, e), None{}, q) : {Fl.Step.with(_, w => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w), F}}) == Fl.Step.wrong{} : Fl.Step}; {==})),
    +x => +r => op.go(p, o, o1, c, c2, e, g, F, h, x, r, Kn.ops.run(o, o1, e, g, x, h, r), k))

# the old code does an operation, and the new one waits
def op.old(+p: Js.Twin, +o: Fl.Op, +c: Fl.Code, +e: Fl.Val, +F: Y.Frs(), +t: Fl.Step, k: @+x: Fl.Val -> @+r: {Fl.Op.run(o, e) == Some{x} : E.Mv()} -> Rn.Seg(p, St.At(c, Fl.Val.snoc(e, x), F), t)) -> Rn.Seg(p, St.At(Fl.Code.op{o, c}, e, F), t):
  Rn.old.do(p, Fl.State{Fl.Code.op{o, c}, e, F}, t, f => Rn.with.old(p, Fl.Op.run(o, e), Fl.Op.run(o, e), {==}, w => Fl.Step.next{Fl.State{c, Fl.Val.snoc(e, w), F}}, t, +x => +r => k(x, r)))

# Instructions
# ------------

def open(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, Rc.Levels.more(ls, 2n, m), 2n+m, ks)) -> Rn.Seg(p, St.At(Fl.Code.open{a, c}, e, F), St.At(Fl.Code.open{a1, c2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.open{a, c}, e, F}, Fl.State{Fl.Code.open{a1, c2}, g, F}, {==}, {==}, t => {==},
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.open(w, c, e, F), w => Fl.Step.open(w, c2, g, F), hold(e, a, g, a1, ha),
      w => St.open(w, p, ls, m, ks, e, g, F, i, c, c2, ihc)))

def split(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +q: Bool, +a: Fl.Atom, +a1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, Rc.Levels.more(ls, 2n, m), 2n+m, ks)) -> Rn.Seg(p, St.At(Fl.Code.split{q, a, c}, e, F), St.At(Fl.Code.split{q, a1, c2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.split{q, a, c}, e, F}, Fl.State{Fl.Code.split{q, a1, c2}, g, F}, {==}, {==}, t => E.term.hold(e, a, g, a1, hold(e, a, g, a1, ha), t),
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.split(q, Fl.Val.two(w), c, e, F), w => Fl.Step.split(q, Fl.Val.two(w), c2, g, F), hold(e, a, g, a1, ha),
      w => St.split(Fl.Val.two(w), p, ls, m, ks, e, g, F, i, q, c, c2, ihc)))

def pair(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +q: Bool, +a: Fl.Atom, +a1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, Rc.Levels.more(ls, 2n, m), 2n+m, ks)) -> Rn.Seg(p, St.At(Fl.Code.pair{q, a, c}, e, F), St.At(Fl.Code.pair{q, a1, c2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.pair{q, a, c}, e, F}, Fl.State{Fl.Code.pair{q, a1, c2}, g, F}, {==}, {==}, t => E.term.hold(e, a, g, a1, hold(e, a, g, a1, ha), t),
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.split(q, Fl.Val.pair(w), c, e, F), w => Fl.Step.split(q, Fl.Val.pair(w), c2, g, F), hold(e, a, g, a1, ha),
      w => St.split(Fl.Val.pair(w), p, ls, m, ks, e, g, F, i, q, c, c2, ihc)))

def unpair(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, Rc.Levels.more(ls, 3n, m), 3n+m, ks)) -> Rn.Seg(p, St.At(Fl.Code.unpair{a, c}, e, F), St.At(Fl.Code.unpair{a1, c2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.unpair{a, c}, e, F}, Fl.State{Fl.Code.unpair{a1, c2}, g, F}, {==}, {==}, t => E.term.hold(e, a, g, a1, hold(e, a, g, a1, ha), t),
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.unpair(Fl.Val.two(w), c, e, F), w => Fl.Step.unpair(Fl.Val.two(w), c2, g, F), hold(e, a, g, a1, ha),
      w => St.unpair(Fl.Val.two(w), p, ls, m, ks, e, g, F, i, c, c2, ihc)))

def data(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.data{a, c}, e, F), St.At(Fl.Code.data{a1, c2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.data{a, c}, e, F}, Fl.State{Fl.Code.data{a1, c2}, g, F}, {==}, {==}, t => E.term.hold(e, a, g, a1, hold(e, a, g, a1, ha), t),
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.if(Fl.Val.is_data(w), Fl.State{c, e, F}), w => Fl.Step.if(Fl.Val.is_data(w), Fl.State{c2, g, F}), hold(e, a, g, a1, ha),
      w => St.if(Fl.Val.is_data(w), p, ls, m, ks, e, g, F, i, c, c2, ihc)))

def rfl(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.rfl{a, c}, e, F), St.At(Fl.Code.rfl{a1, c2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.rfl{a, c}, e, F}, Fl.State{Fl.Code.rfl{a1, c2}, g, F}, {==}, {==}, t => E.term.hold(e, a, g, a1, hold(e, a, g, a1, ha), t),
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.rfl(w, Fl.State{c, e, F}), w => Fl.Step.rfl(w, Fl.State{c2, g, F}), hold(e, a, g, a1, ha),
      w => St.rfl(w, p, ls, m, ks, e, g, F, i, c, c2, ihc)))

def mat(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +k: List<&2, Word(8n)>, +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, ls, m, ks), ihd: St.Go(p, d, d2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.mat{a, k, c, d}, e, F), St.At(Fl.Code.mat{a1, k, c2, d2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.mat{a, k, c, d}, e, F}, Fl.State{Fl.Code.mat{a1, k, c2, d2}, g, F}, {==}, {==}, t => E.term.hold(e, a, g, a1, hold(e, a, g, a1, ha), t),
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.mat(w, k, c, d, e, F), w => Fl.Step.mat(w, k, c2, d2, g, F), hold(e, a, g, a1, ha),
      w => St.mat(w, p, ls, m, ks, e, g, F, i, k, c, c2, d, d2, ihc, ihd)))

def norm(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, Rc.Levels.more(ls, 1n, m), 1n+m, ks)) -> Rn.Seg(p, St.At(Fl.Code.norm{a, c}, e, F), St.At(Fl.Code.norm{a1, c2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.norm{a, c}, e, F}, Fl.State{Fl.Code.norm{a1, c2}, g, F}, {==}, {==}, t => E.term.hold(e, a, g, a1, hold(e, a, g, a1, ha), t),
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.bind(Fl.Val.norm(w), c, e, F), w => Fl.Step.bind(Fl.Val.norm(w), c2, g, F), hold(e, a, g, a1, ha),
      w => St.bind(Fl.Val.norm(w), p, ls, m, ks, e, g, F, i, c, c2, ihc)))

def arm(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +k: List<&2, Word(8n)>, +n0: Nat, +c: Fl.Code, +c2: Fl.Code, +o: Fl.Code, +o2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, Rc.Levels.more(ls, n0, m), Nat.add(n0, m), ks), iho: St.Go(p, o, o2, ls, m, ks), ihd: St.Go(p, d, d2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.arm{a, k, n0, c, o, d}, e, F), St.At(Fl.Code.arm{a1, k, n0, c2, o2, d2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.arm{a, k, n0, c, o, d}, e, F}, Fl.State{Fl.Code.arm{a1, k, n0, c2, o2, d2}, g, F}, {==}, {==}, t => {==},
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.arm(w, k, n0, c, o, d, e, F), w => Fl.Step.arm(w, k, n0, c2, o2, d2, g, F), hold(e, a, g, a1, ha),
      w => St.arm(w, p, ls, m, ks, e, g, F, i, k, n0, c, c2, o, o2, d, d2, ihc, iho, ihd)))

def more(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, ls, m, ks), ihd: St.Go(p, d, d2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.more{a, c, d}, e, F), St.At(Fl.Code.more{a1, c2, d2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.more{a, c, d}, e, F}, Fl.State{Fl.Code.more{a1, c2, d2}, g, F}, {==}, {==}, t => {==},
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.more(w, c, d, e, F), w => Fl.Step.more(w, c2, d2, g, F), hold(e, a, g, a1, ha),
      w => St.more(w, p, ls, m, ks, e, g, F, i, c, c2, d, d2, ihc, ihd)))

def num(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +t: Nt.Num, +a: Fl.Atom, +a1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, ls, m, ks), ihd: St.Go(p, d, d2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.num{t, a, c, d}, e, F), St.At(Fl.Code.num{t, a1, c2, d2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.num{t, a, c, d}, e, F}, Fl.State{Fl.Code.num{t, a1, c2, d2}, g, F}, {==}, {==}, t => E.term.hold(e, a, g, a1, hold(e, a, g, a1, ha), t),
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.pick(Fl.Val.is_num(t, w), c, d, e, F), w => Fl.Step.pick(Fl.Val.is_num(t, w), c2, d2, g, F), hold(e, a, g, a1, ha),
      w => St.pick(Fl.Val.is_num(t, w), p, ls, m, ks, e, g, F, i, c, c2, d, d2, ihc, ihd)))

def test(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +r: Nt.Rel, +a: Fl.Atom, +a1: Fl.Atom, +b: Fl.Atom, +b1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, +ha: Kn.Held(e, a, g, a1), +hb: Kn.Held(e, b, g, b1), ihc: St.Go(p, c, c2, ls, m, ks), ihd: St.Go(p, d, d2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.test{r, a, b, c, d}, e, F), St.At(Fl.Code.test{r, a1, b1, c2, d2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.test{r, a, b, c, d}, e, F}, Fl.State{Fl.Code.test{r, a1, b1, c2, d2}, g, F}, {==}, {==}, t => Y.second.hold(Nt.Rel.is_two(r), e, b, g, b1, hold(e, b, g, b1, hb), t),
    f => Rn.with2.both(p, Fl.Atom.val(e, a), Fl.Atom.val(e, b), g, a1, b1, x => y => Fl.Step.test(Fl.Rel.run(r, x, y), c, d, e, F), x => y => Fl.Step.test(Fl.Rel.run(r, x, y), c2, d2, g, F), hold(e, a, g, a1, ha), hold(e, b, g, b1, hb),
      x => y => St.test(Fl.Rel.run(r, x, y), p, ls, m, ks, e, g, F, i, c, c2, d, d2, ihc, ihd)))

def len(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, +ha: Kn.Held(e, a, g, a1), ihc: St.Go(p, c, c2, Rc.Levels.more(ls, 1n, m), 1n+m, ks), ihd: St.Go(p, d, d2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.len{a, c, d}, e, F), St.At(Fl.Code.len{a1, c2, d2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.len{a, c, d}, e, F}, Fl.State{Fl.Code.len{a1, c2, d2}, g, F}, {==}, {==}, t => E.term.hold(e, a, g, a1, hold(e, a, g, a1, ha), t),
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, w => Fl.Step.found(Fl.Val.size(w), c, d, e, F), w => Fl.Step.found(Fl.Val.size(w), c2, d2, g, F), hold(e, a, g, a1, ha),
      w => St.found(Fl.Val.size(w), p, ls, m, ks, e, g, F, i, c, c2, d, d2, ihc, ihd)))

def at(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +b: Fl.Atom, +b1: Fl.Atom, +b2: Fl.Atom, +b21: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, +ha: Kn.Held(e, a, g, a1), +hb: Kn.Held(e, b, g, b1), +hb2: Kn.Held(e, b2, g, b21), ihc: St.Go(p, c, c2, Rc.Levels.more(ls, 1n, m), 1n+m, ks), ihd: St.Go(p, d, d2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.at{a, b, b2, c, d}, e, F), St.At(Fl.Code.at{a1, b1, b21, c2, d2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.at{a, b, b2, c, d}, e, F}, Fl.State{Fl.Code.at{a1, b1, b21, c2, d2}, g, F}, {==}, {==}, t => E.term.hold(e, a, g, a1, hold(e, a, g, a1, ha), t),
    f => Rn.with.both(p, Fl.Atom.val(e, a), g, a1, v => Fl.Step.with2(Fl.Atom.val(e, b), Fl.Atom.val(e, b2), y => y2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(b), v, y, y2, n0 => i0 => Fl.Val.look(v, n0, i0)), c, d, e, F)), v => Fl.Step.with2(Fl.Atom.val(g, b1), Fl.Atom.val(g, b21), y => y2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(b1), v, y, y2, n0 => i0 => Fl.Val.look(v, n0, i0)), c2, d2, g, F)), hold(e, a, g, a1, ha),
      v => Rn.index.both(p, b, Fl.Atom.val(e, b), Fl.Atom.val(e, b2), g, b1, b21, v, n0 => i0 => Fl.Val.look(v, n0, i0), u => Fl.Step.array(u, c, d, e, F), u => Fl.Step.array(u, c2, d2, g, F), hold(e, b, g, b1, hb), hold(e, b2, g, b21, hb2), kept(e, b, g, b1, hb), {==},
        u => St.array(u, p, ls, m, ks, e, g, F, i, c, c2, d, d2, ihc, ihd))))

def put(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +a: Fl.Atom, +a1: Fl.Atom, +b: Fl.Atom, +b1: Fl.Atom, +b2: Fl.Atom, +b21: Fl.Atom, +x: Fl.Atom, +x1: Fl.Atom, +c: Fl.Code, +c2: Fl.Code, +d: Fl.Code, +d2: Fl.Code, +ha: Kn.Held(e, a, g, a1), +hb: Kn.Held(e, b, g, b1), +hb2: Kn.Held(e, b2, g, b21), +hx: Kn.Held(e, x, g, x1), ihc: St.Go(p, c, c2, Rc.Levels.more(ls, 1n, m), 1n+m, ks), ihd: St.Go(p, d, d2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.put{a, b, b2, x, c, d}, e, F), St.At(Fl.Code.put{a1, b1, b21, x1, c2, d2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.put{a, b, b2, x, c, d}, e, F}, Fl.State{Fl.Code.put{a1, b1, b21, x1, c2, d2}, g, F}, {==}, {==}, t => E.put.hold(e, a, b, b2, x, g, a1, b1, b21, x1, hold(e, a, g, a1, ha), kept(e, b, g, b1, hb), hold(e, b2, g, b21, hb2), hold(e, x, g, x1, hx), t),
    f => Rn.with2.both(p, Fl.Atom.val(e, a), Fl.Atom.val(e, x), g, a1, x1, v => w => Fl.Step.with2(Fl.Atom.val(e, b), Fl.Atom.val(e, b2), y => y2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(b), v, y, y2, n0 => i0 => Fl.Val.write(v, n0, i0, w)), c, d, e, F)), v => w => Fl.Step.with2(Fl.Atom.val(g, b1), Fl.Atom.val(g, b21), y => y2 => Fl.Step.array(Fl.Val.index(Fl.Atom.is_nil(b1), v, y, y2, n0 => i0 => Fl.Val.write(v, n0, i0, w)), c2, d2, g, F)), hold(e, a, g, a1, ha), hold(e, x, g, x1, hx),
      v => w => Rn.index.both(p, b, Fl.Atom.val(e, b), Fl.Atom.val(e, b2), g, b1, b21, v, n0 => i0 => Fl.Val.write(v, n0, i0, w), u => Fl.Step.array(u, c, d, e, F), u => Fl.Step.array(u, c2, d2, g, F), hold(e, b, g, b1, hb), hold(e, b2, g, b21, hb2), kept(e, b, g, b1, hb), {==},
        u => St.array(u, p, ls, m, ks, e, g, F, i, c, c2, d, d2, ihc, ihd))))

def push(+p: Js.Twin, +ls: Rc.Levels(), +m: Nat, +ks: Rc.Seens(), +e: Fl.Val, +g: Fl.Val, +F: Y.Frs(), +i: Kn.Inv(ls, m, ks, e, g), +f: Nt.Fn, +l: Y.Atms(), +l1: Y.Atms(), +c: Fl.Code, +c2: Fl.Code, +hl: E.Vals(l, e, l1, g), ihc: St.Go(p, c, c2, ls, m, ks)) -> Rn.Seg(p, St.At(Fl.Code.push{f, l, c}, e, F), St.At(Fl.Code.push{f, l1, c2}, g, F)):
  Rn.both.do(p, Fl.State{Fl.Code.push{f, l, c}, e, F}, Fl.State{Fl.Code.push{f, l1, c2}, g, F}, {==}, {==}, t => {==},
    t => Rn.with.old(p, Fl.Atom.vals(e, l), Fl.Atom.vals(e, l), {==}, w => Fl.Step.next{Fl.State{c, e, Con{Fl.Frame{f, w}, F}}}, Fl.Step.with(Fl.Atom.vals(g, l1), w => Fl.Step.next{Fl.State{c2, g, Con{Fl.Frame{f, w}, F}}}),
      +w => +q => (%Equal.sym(E.Mv(), Fl.Atom.vals(g, l1), Some{w}, E.vals.hold(l, e, l1, g, w, hl, q)) : Rn.Seg(p, St.At(c, e, Con{Fl.Frame{f, w}, F}), Fl.Step.with(_, w0 => Fl.Step.next{Fl.State{c2, g, Con{Fl.Frame{f, w0}, F}}}));
        ihc(e, g, Con{Fl.Frame{f, w}, F}, i))))
