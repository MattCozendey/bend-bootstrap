# recode: runs of old blocks and of new blocks
# ============================================
#
# From two steps that go together, both runs get to two steps that go together again, or the old
# run goes wrong. The new run has held no more words then.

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
import ../../Select/proofs/walk_flow.bend as Wf
import ../../Select/proofs/walk_wrong.bend as Wr
import ../../Select/proofs/join_env.bend as E
import ../../Select/proofs/join_sym.bend as Y
import ../../Select/proofs/join_got.bend as G
import ../../../Shared/proofs/arith.bend as A

def Bs() -> Data:
  List<&2, Fl.Block>

def Wrong(+p: Js.Twin, +s: Fl.Step) -> Data:
  Wr.Wrong(Js.Raw(p), s)

def At(+c: Fl.Code, +d: Fl.Code, +vs: Fl.Val, +F: Y.Frs(), +s: Fl.Step, +t: Fl.Step) -> Data:
  K.P2(Js.Good(c, d, Fl.Val.length(vs)), K.P2({s == Fl.Step.next{Fl.State{c, vs, F}} : Fl.Step}, {t == Fl.Step.next{Fl.State{d, vs, F}} : Fl.Step}))

def R(+p: Js.Twin, +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.Alt({s == t : Fl.Step}, Hp.Ex(Fl.Code, c => Hp.Ex(Fl.Code, d => Hp.Ex(Fl.Val, vs => Hp.Ex(Y.Frs(), F => At(c, d, vs, F, s, t))))))

def Less(+p: Js.Twin, +i: Nat, +s: Fl.Step, +j: Nat, +t: Fl.Step) -> Data:
  K.Yes(Nat.is_le(Fs.Run.words(1n+j, Js.Mid(p), t), Fs.Run.words(1n+i, Js.Raw(p), s)))

def Seg(+p: Js.Twin, +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.Alt(Wrong(p, s), Hp.Ex(Nat, +i => Hp.Ex(Nat, +j => K.P2(R(p, Fl.State.run(1n+i, Js.Raw(p), s), Fl.State.run(1n+j, Js.Mid(p), t)), Less(p, i, s, j, t)))))

# Numbers
# -------

def max.both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: K.Yes(Nat.is_le(a, c)), g: K.Yes(Nat.is_le(b, d))) -> K.Yes(Nat.is_le(Nat.max(a, b), Nat.max(c, d))):
  K.most_le(a, b, Nat.max(c, d), K.le.trans(a, c, Nat.max(c, d), h, A.max.l(c, d)), K.le.trans(b, d, Nat.max(c, d), g, A.max.r(c, d)))

# Steps
# -----

def seg.wrong(-p: Js.Twin, -t: Fl.Step) -> Seg(p, Fl.Step.wrong{}, t):
  Inl{(0n, {==})}

def seg.stuck(+p: Js.Twin) -> Seg(p, Fl.Step.stuck{}, Fl.Step.stuck{}):
  Inr{(0n, (0n, (Inl{{==}}, {==})))}

# the two last steps of a block
def Last(+p: Js.Twin, +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.Alt({s == Fl.Step.wrong{} : Fl.Step}, R(p, s, t))

# Fine steps
# ----------

def fine.step(+bs: Bs(), +u: Fl.State, f: K.Yes(Fl.State.is_fine(u))) -> {Fl.State.step.of(bs, u) == Fl.State.step(bs, u) : Fl.Step}:
  %Equal.sym(Bool, Fl.State.is_fine(u), True{}, f) : {Fl.State.step.of(bs, u) == Fl.State.step.if(_, bs, u) : Fl.Step}
  {==}

def bad(+p: Js.Twin, +u: Fl.State, +t: Fl.Step, f: K.No(Fl.State.is_fine(u))) -> Seg(p, Fl.Step.next{u}, t):
  Inl{(1n, (%Equal.sym(Bool, Fl.State.is_fine(u), False{}, f) : {Fl.State.step.if(_, Js.Raw(p), u) == Fl.Step.wrong{} : Fl.Step}; {==}))}

def old.do(+p: Js.Twin, +u: Fl.State, +t: Fl.Step, k: @+f: K.Yes(Fl.State.is_fine(u)) -> Seg(p, Fl.State.step.of(Js.Raw(p), u), t)) -> Seg(p, Fl.Step.next{u}, t):
  +t1 = Fl.State.step(Js.Raw(p), u)
  E.two(Fl.State.is_fine(u), Seg(p, Fl.Step.next{u}, t), +f => {\{Inl: \{Tuple: m => w => Inl{(1n+m, w)}; \{}}; \{Inr: \{Tuple: +i => \{Tuple: +j => \{Tuple: r => w => Inr{(1n+i, (j, (r, K.le.trans(Fs.Run.words(1n+j, Js.Mid(p), t), Fs.Run.words(1n+i, Js.Raw(p), t1), Fs.Run.words(2n+i, Js.Raw(p), Fl.Step.next{u}), w, A.max.r(Fs.State.words(u), Fs.Run.words(1n+i, Js.Raw(p), t1))))))}; \{}}; \{}}; \{}}; \{}}} : @k2: Seg(p, t1, t) -> Seg(p, Fl.Step.next{u}, t)}((%fine.step(Js.Raw(p), u, f) : Seg(p, _, t); k(f))), f => bad(p, u, t, f))

# the joined code takes one that is fine
def new.do(+p: Js.Twin, +s: Fl.Step, +u: Fl.State, z: {Fs.State.words(u) == 0n : Nat}, f: K.Yes(Fl.State.is_fine(u)), k: Seg(p, s, Fl.State.step.of(Js.Mid(p), u))) -> Seg(p, s, Fl.Step.next{u}):
  {\{Inl: w6 => Inl{w6}; \{Inr: \{Tuple: +i => \{Tuple: +j => \{Tuple: r => w => Inr{(i, (1n+j, (r, (%Equal.sym(Nat, Fs.State.words(u), 0n, z) : K.Yes(Nat.is_le(Nat.max(_, Fs.Run.words(1n+j, Js.Mid(p), Fl.State.step(Js.Mid(p), u))), Fs.Run.words(1n+i, Js.Raw(p), s))); w))))}; \{}}; \{}}; \{}}; \{}}} : @k2: Seg(p, s, Fl.State.step(Js.Mid(p), u)) -> Seg(p, s, Fl.Step.next{u})}((%fine.step(Js.Mid(p), u, f) : Seg(p, s, _); k))

def both.do(+p: Js.Twin, +u: Fl.State, +v: Fl.State, z: K.Yes(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), g: @f: K.Yes(Fl.State.is_fine(u)) -> K.Yes(Fl.State.is_fine(v)),
  k: @f: K.Yes(Fl.State.is_fine(u)) -> Seg(p, Fl.State.step.of(Js.Raw(p), u), Fl.State.step.of(Js.Mid(p), v))) -> Seg(p, Fl.Step.next{u}, Fl.Step.next{v}):
  -t2 = Seg(p, Fl.Step.next{u}, Fl.Step.next{v})
  +t1 = Fl.State.step(Js.Mid(p), v)
  E.two(Fl.State.is_fine(u), t2, +f => {\{Inl: \{Tuple: m => w => Inl{(1n+m, w)}; \{}}; \{Inr: \{Tuple: +i => \{Tuple: +j => \{Tuple: r => w => Inr{(1n+i, (1n+j, (r, max.both(Fs.State.words(v), Fs.Run.words(1n+j, Js.Mid(p), t1), Fs.State.words(u), Fs.Run.words(1n+i, Js.Raw(p), Fl.State.step(Js.Raw(p), u)), z, w))))}; \{}}; \{}}; \{}}; \{}}} : @k2: Seg(p, Fl.State.step(Js.Raw(p), u), t1) -> t2}((%fine.step(Js.Raw(p), u, f) : Seg(p, _, t1); %fine.step(Js.Mid(p), v, g(f)) : Seg(p, Fl.State.step.of(Js.Raw(p), u), _); k(f))), f => bad(p, u, Fl.Step.next{v}, f))

def last.do(+p: Js.Twin, +u: Fl.State, +v: Fl.State, z: K.Yes(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), g: @f: K.Yes(Fl.State.is_fine(u)) -> K.Yes(Fl.State.is_fine(v)),
  k: Last(p, Fl.State.step.of(Js.Raw(p), u), Fl.State.step.of(Js.Mid(p), v))) -> Seg(p, Fl.Step.next{u}, Fl.Step.next{v}):
  -t1 = Seg(p, Fl.Step.next{u}, Fl.Step.next{v})
  E.two(Fl.State.is_fine(u), t1, +f => {\{Inl: w => Inl{(1n, w)}; \{Inr: r => Inr{(0n, (0n, (r, max.both(Fs.State.words(v), 0n, Fs.State.words(u), 0n, z, {==}))))}; \{}}} : @k2: Last(p, Fl.State.step(Js.Raw(p), u), Fl.State.step(Js.Mid(p), v)) -> t1}((%fine.step(Js.Raw(p), u, f) : Last(p, _, Fl.State.step(Js.Mid(p), v)); %fine.step(Js.Mid(p), v, g(f)) : Last(p, Fl.State.step.of(Js.Raw(p), u), _); k)), f => bad(p, u, Fl.Step.next{v}, f))

# Values of atoms
# ---------------

def with.old(+p: Js.Twin, +m0: Maybe<&2, Fl.Val>, m: Maybe<&2, Fl.Val>, q: {m0 == m : E.Mv()}, -f: Fl.Val -> Fl.Step, +t: Fl.Step, k: @+v: Fl.Val -> @+e: {m0 == Some{v} : E.Mv()} -> Seg(p, f(v), t)) -> Seg(p, Fl.Step.with(m, f), t):
  match m:
    case Some{+v}:
      k(v, q)
    case None{}:
      seg.wrong(p, t)

def with.both(+p: Js.Twin, m: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, -f: Fl.Val -> Fl.Step, -f2: Fl.Val -> Fl.Step, h: E.Hold(m, g, b), k: @+v: Fl.Val -> Seg(p, f(v), f2(v))) -> Seg(p, Fl.Step.with(m, f), Fl.Step.with(Fl.Atom.val(g, b), f2)):
  match m:
    case Some{+v}:
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b), m, h) : Seg(p, f(v), Fl.Step.with(_, f2))
      k(v)
    case None{}:
      seg.wrong(p, Fl.Step.with(Fl.Atom.val(g, b), f2))

def with2.both(+p: Js.Twin, m: Maybe<&2, Fl.Val>, m2: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, +b2: Fl.Atom, -f: Fl.Val -> Fl.Val -> Fl.Step, -f2: Fl.Val -> Fl.Val -> Fl.Step, h: E.Hold(m, g, b), h2: E.Hold(m2, g, b2),
  k: @+v: Fl.Val -> @+w: Fl.Val -> Seg(p, f(v, w), f2(v, w))) -> Seg(p, Fl.Step.with2(m, m2, f), Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), f2)):
  match m m2:
    case Some{+v} Some{+w}:
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b), m, h) : Seg(p, f(v, w), Fl.Step.with2(_, Fl.Atom.val(g, b2), f2))
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), m2, h2) : Seg(p, f(v, w), Fl.Step.with2(m, _, f2))
      k(v, w)
    case Some{_} None{}:
      seg.wrong(p, Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), f2))
    case None{} +m3:
      seg.wrong(p, Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), f2))

def index.go(z: Bool, z2: Bool, +p: Js.Twin, +m: Maybe<&2, Fl.Val>, +m2: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, -s: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step, -t: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step,
  h: E.Hold(m, g, b), h2: E.Hold(m2, g, b2), e: {Fl.Atom.is_nil(b) == z2 : Bool}, y: K.Yes.of2(z, z2), w: {s(None{}) == Fl.Step.wrong{} : Fl.Step}, k: @+v: Maybe<&2, Maybe<&2, Fl.Val>> -> Seg(p, s(v), t(v))) ->
  Seg(p, Fl.Step.with2(m, m2, u => u2 => s(Fl.Val.index(z, x, u, u2, f))), Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(z2, x, u, u2, f)))):
  match z z2:
    case True{} True{}:
      with2.both(p, m, m2, g, b, b2, u => u2 => s(Fl.Val.index(z, x, u, u2, f)), u => u2 => t(Fl.Val.index(z, x, u, u2, f)), h, h2, u => u2 => k(Fl.Val.index(z, x, u, u2, f)))
    case False{} False{}:
      with2.both(p, m, m2, g, b, b2, u => u2 => s(Fl.Val.index(z, x, u, u2, f)), u => u2 => t(Fl.Val.index(z, x, u, u2, f)), h, h2, u => u2 => k(Fl.Val.index(z, x, u, u2, f)))
    case True{} False{}:
      K.ff(Seg(p, Fl.Step.with2(m, m2, u => u2 => s(Fl.Val.index(z, x, u, u2, f))), Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(z2, x, u, u2, f)))), y)
    case False{} True{}:
      match m m2:
        case Some{+u3} Some{+u22}:
          -t1 = Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(z2, x, u, u2, f)))
          %Equal.sym(Fl.Val, u3, Fl.Val.nil{}, E.val.at.nil(g, b, u3, h, e)) : Seg(p, s(Fl.Val.two_u32(_, u22, f)), t1)
          %Equal.sym(Fl.Step, s(None{}), Fl.Step.wrong{}, w) : Seg(p, _, t1)
          seg.wrong(p, t1)
        case Some{_} None{}:
          seg.wrong(p, Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(z2, x, u, u2, f))))
        case None{} _:
          seg.wrong(p, Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(z2, x, u, u2, f))))

# both codes take the element of the array x at the same index
def index.both(+p: Js.Twin, +a: Fl.Atom, +m: Maybe<&2, Fl.Val>, +m2: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, -s: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step, -t: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step,
  h: E.Hold(m, g, b), h2: E.Hold(m2, g, b2), y: E.Kept(a, b), w: {s(None{}) == Fl.Step.wrong{} : Fl.Step}, k: @+v: Maybe<&2, Maybe<&2, Fl.Val>> -> Seg(p, s(v), t(v))) ->
  Seg(p, Fl.Step.with2(m, m2, u => u2 => s(Fl.Val.index(Fl.Atom.is_nil(a), x, u, u2, f))), Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(Fl.Atom.is_nil(b), x, u, u2, f)))):
  index.go(Fl.Atom.is_nil(a), Fl.Atom.is_nil(b), p, m, m2, g, b, b2, x, f, s, t, h, h2, {==}, y, w, k)
