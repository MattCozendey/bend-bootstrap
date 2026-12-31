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
import ../../Select/proofs/sim_spec.bend as Ss
import ../../Select/proofs/join_tail.bend as Ta

def Bs() -> Data:
  List<&2, Fl.Block>

def Wrong(+p: Js.Twin, +s: Fl.Step) -> Data:
  Wr.Wrong(Js.Raw(p), s)

# Together
# --------

# s starts an old block and t the new one
def Entry(+s: Fl.Step, +t: Fl.Step) -> Data:
  Hp.Ex(Fl.Code, +c => Hp.Ex(Fl.Code, +d => Hp.Ex(Fl.Val, +vs => Hp.Ex(Y.Frs(), +F => At(c, d, vs, F, s, t)))))

def At(+c: Fl.Code, +d: Fl.Code, +vs: Fl.Val, +F: Y.Frs(), +s: Fl.Step, +t: Fl.Step) -> Data:
  K.P2(Js.Good(c, d, Fl.Val.length(vs)), K.P2({s == Fl.Step.next{Fl.State{c, vs, F}} : Fl.Step}, {t == Fl.Step.next{Fl.State{d, vs, F}} : Fl.Step}))

def R(+p: Js.Twin, +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.Alt({s == t : Fl.Step}, Entry(s, t))

def Less(+p: Js.Twin, +i: Nat, +s: Fl.Step, +j: Nat, +t: Fl.Step) -> Data:
  E.T(Nat.is_le(Fs.Run.words(1n+j, Js.Mid(p), t), Fs.Run.words(1n+i, Js.Raw(p), s)))

def Seg(+p: Js.Twin, +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.Alt(Wrong(p, s), Hp.Ex(Nat, +i => Hp.Ex(Nat, +j => K.P2(R(p, Fl.State.run(1n+i, Js.Raw(p), s), Fl.State.run(1n+j, Js.Mid(p), t)), K.P2(Less(p, i, s, j, t), Ta.Meet(i, Js.Raw(p), s, j, Js.Mid(p), t))))))

# Numbers
# -------

def le.max.l(a: Nat, b: Nat) -> E.T(Nat.is_le(a, Nat.max(a, b))):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+(+x) 0n:
      K.le.refl(1n+x)
    case 1n+x 1n+y:
      le.max.l(x, y)

def le.max.r(a: Nat, b: Nat) -> E.T(Nat.is_le(b, Nat.max(a, b))):
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+(+y):
      K.le.refl(1n+y)
    case 1n+x 1n+y:
      le.max.r(x, y)

def le.max(a: Nat, b: Nat, c: Nat, h: E.T(Nat.is_le(a, c)), g: E.T(Nat.is_le(b, c))) -> E.T(Nat.is_le(Nat.max(a, b), c)):
  match a b c:
    case 0n +b0 +c0:
      g
    case 1n+(+x) 0n +c0:
      h
    case 1n+(+x) 1n+(+y) 1n+(+z):
      le.max(x, y, z, h, g)
    case 1n+(+x) 1n+(+y) 0n:
      h

def max.both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: E.T(Nat.is_le(a, c)), g: E.T(Nat.is_le(b, d))) -> E.T(Nat.is_le(Nat.max(a, b), Nat.max(c, d))):
  le.max(a, b, Nat.max(c, d), K.le.trans(a, c, Nat.max(c, d), h, le.max.l(c, d)), K.le.trans(b, d, Nat.max(c, d), g, le.max.r(c, d)))

# Steps
# -----

def seg.wrong(-p: Js.Twin, -t: Fl.Step) -> Seg(p, Fl.Step.wrong{}, t):
  Inl{(0n, {==})}

def seg.stuck(+p: Js.Twin) -> Seg(p, Fl.Step.stuck{}, Fl.Step.stuck{}):
  Inr{(0n, (0n, (Inl{{==}}, ({==}, (Unit{}, {==})))))}

def seg.old(+p: Js.Twin, +u: Fl.State, +t: Fl.Step, k: Seg(p, Fl.State.step(Js.Raw(p), u), t)) -> Seg(p, Fl.Step.next{u}, t):
  match k:
    case Inl{Tuple{+m, w}}:
      Inl{(1n+m, w)}
    case Inr{Tuple{+i, Tuple{+j, Tuple{r, Tuple{w, Tuple{q, e}}}}}}:
      Inr{(1n+i, (j, (r, (K.le.trans(Fs.Run.words(1n+j, Js.Mid(p), t), Fs.Run.words(1n+i, Js.Raw(p), Fl.State.step(Js.Raw(p), u)), Fs.Run.words(2n+i, Js.Raw(p), Fl.Step.next{u}), w,
        le.max.r(Fs.State.words(u), Fs.Run.words(1n+i, Js.Raw(p), Fl.State.step(Js.Raw(p), u)))), (q, e)))))}

def seg.new(+p: Js.Twin, +s: Fl.Step, +u: Fl.State, l: {Ss.Tail.call(u) == None{} : Ta.MC()}, z: {Fs.State.words(u) == 0n : Nat}, k: Seg(p, s, Fl.State.step(Js.Mid(p), u))) -> Seg(p, s, Fl.Step.next{u}):
  match k:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+i, Tuple{+j, Tuple{r, Tuple{w, Tuple{q, e}}}}}}:
      Inr{(i, (1n+j, (r, ((%Equal.sym(Nat, Fs.State.words(u), 0n, z) : E.T(Nat.is_le(Nat.max(_, Fs.Run.words(1n+j, Js.Mid(p), Fl.State.step(Js.Mid(p), u))), Fs.Run.words(1n+i, Js.Raw(p), s))); w), ((l, q), e)))))}

def seg.both(+p: Js.Twin, +u: Fl.State, +v: Fl.State, l: {Ss.Tail.call(v) == None{} : Ta.MC()}, z: E.T(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), k: Seg(p, Fl.State.step(Js.Raw(p), u), Fl.State.step(Js.Mid(p), v))) -> Seg(p, Fl.Step.next{u}, Fl.Step.next{v}):
  match k:
    case Inl{Tuple{+m, w}}:
      Inl{(1n+m, w)}
    case Inr{Tuple{+i, Tuple{+j, Tuple{r, Tuple{w, Tuple{q, e}}}}}}:
      Inr{(1n+i, (1n+j, (r, (max.both(Fs.State.words(v), Fs.Run.words(1n+j, Js.Mid(p), Fl.State.step(Js.Mid(p), v)), Fs.State.words(u), Fs.Run.words(1n+i, Js.Raw(p), Fl.State.step(Js.Raw(p), u)), z, w), ((l, q), e)))))}

# the two last steps of a block
def Last(+p: Js.Twin, +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.Alt({s == Fl.Step.wrong{} : Fl.Step}, R(p, s, t))

def seg.last(+p: Js.Twin, +u: Fl.State, +v: Fl.State, l: {Ss.Tail.call(u) == Ss.Tail.call(v) : Ta.MC()}, z: E.T(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), k: Last(p, Fl.State.step(Js.Raw(p), u), Fl.State.step(Js.Mid(p), v))) -> Seg(p, Fl.Step.next{u}, Fl.Step.next{v}):
  match k:
    case Inl{w}:
      Inl{(1n, w)}
    case Inr{r}:
      Inr{(0n, (0n, (r, (max.both(Fs.State.words(v), 0n, Fs.State.words(u), 0n, z, {==}), (Unit{}, l)))))}

# Fine steps
# ----------

def fine.step(+bs: Bs(), +u: Fl.State, f: E.T(Fl.State.is_fine(u))) -> {Fl.State.step.of(bs, u) == Fl.State.step(bs, u) : Fl.Step}:
  %Equal.sym(Bool, Fl.State.is_fine(u), True{}, f) : {Fl.State.step.of(bs, u) == Fl.State.step.if(_, bs, u) : Fl.Step}
  {==}

def bad.step(+bs: Bs(), +u: Fl.State, f: {Fl.State.is_fine(u) == False{} : Bool}) -> {Fl.State.step(bs, u) == Fl.Step.wrong{} : Fl.Step}:
  %Equal.sym(Bool, Fl.State.is_fine(u), False{}, f) : {Fl.State.step.if(_, bs, u) == Fl.Step.wrong{} : Fl.Step}
  {==}

def bad(+p: Js.Twin, +u: Fl.State, +t: Fl.Step, f: {Fl.State.is_fine(u) == False{} : Bool}) -> Seg(p, Fl.Step.next{u}, t):
  Inl{(1n, bad.step(Js.Raw(p), u, f))}

# the old code takes a step
def old.go(+p: Js.Twin, +u: Fl.State, +t: Fl.Step, +f: E.T(Fl.State.is_fine(u)), k: @+f: E.T(Fl.State.is_fine(u)) -> Seg(p, Fl.State.step.of(Js.Raw(p), u), t)) -> Seg(p, Fl.Step.next{u}, t):
  seg.old(p, u, t, (%fine.step(Js.Raw(p), u, f) : Seg(p, _, t); k(f)))

def old.do(+p: Js.Twin, +u: Fl.State, +t: Fl.Step, k: @+f: E.T(Fl.State.is_fine(u)) -> Seg(p, Fl.State.step.of(Js.Raw(p), u), t)) -> Seg(p, Fl.Step.next{u}, t):
  E.two(Fl.State.is_fine(u), Seg(p, Fl.Step.next{u}, t), f => old.go(p, u, t, f, k), f => bad(p, u, t, f))

# the joined code takes one that is fine
def new.do(+p: Js.Twin, +s: Fl.Step, +u: Fl.State, l: {Ss.Tail.call(u) == None{} : Ta.MC()}, z: {Fs.State.words(u) == 0n : Nat}, f: E.T(Fl.State.is_fine(u)), k: Seg(p, s, Fl.State.step.of(Js.Mid(p), u))) -> Seg(p, s, Fl.Step.next{u}):
  seg.new(p, s, u, l, z, (%fine.step(Js.Mid(p), u, f) : Seg(p, s, _); k))

# both take one
def both.go(+p: Js.Twin, +u: Fl.State, +v: Fl.State, l: {Ss.Tail.call(v) == None{} : Ta.MC()}, z: E.T(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), +f: E.T(Fl.State.is_fine(u)), g: @f: E.T(Fl.State.is_fine(u)) -> E.T(Fl.State.is_fine(v)),
  k: @f: E.T(Fl.State.is_fine(u)) -> Seg(p, Fl.State.step.of(Js.Raw(p), u), Fl.State.step.of(Js.Mid(p), v))) -> Seg(p, Fl.Step.next{u}, Fl.Step.next{v}):
  seg.both(p, u, v, l, z, (%fine.step(Js.Raw(p), u, f) : Seg(p, _, Fl.State.step(Js.Mid(p), v)); %fine.step(Js.Mid(p), v, g(f)) : Seg(p, Fl.State.step.of(Js.Raw(p), u), _); k(f)))

def both.do(+p: Js.Twin, +u: Fl.State, +v: Fl.State, l: {Ss.Tail.call(v) == None{} : Ta.MC()}, z: E.T(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), g: @f: E.T(Fl.State.is_fine(u)) -> E.T(Fl.State.is_fine(v)),
  k: @f: E.T(Fl.State.is_fine(u)) -> Seg(p, Fl.State.step.of(Js.Raw(p), u), Fl.State.step.of(Js.Mid(p), v))) -> Seg(p, Fl.Step.next{u}, Fl.Step.next{v}):
  E.two(Fl.State.is_fine(u), Seg(p, Fl.Step.next{u}, Fl.Step.next{v}), f => both.go(p, u, v, l, z, f, g, k), f => bad(p, u, Fl.Step.next{v}, f))

def last.go(+p: Js.Twin, +u: Fl.State, +v: Fl.State, l: {Ss.Tail.call(u) == Ss.Tail.call(v) : Ta.MC()}, z: E.T(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), +f: E.T(Fl.State.is_fine(u)), g: @f: E.T(Fl.State.is_fine(u)) -> E.T(Fl.State.is_fine(v)),
  k: Last(p, Fl.State.step.of(Js.Raw(p), u), Fl.State.step.of(Js.Mid(p), v))) -> Seg(p, Fl.Step.next{u}, Fl.Step.next{v}):
  seg.last(p, u, v, l, z, (%fine.step(Js.Raw(p), u, f) : Last(p, _, Fl.State.step(Js.Mid(p), v)); %fine.step(Js.Mid(p), v, g(f)) : Last(p, Fl.State.step.of(Js.Raw(p), u), _); k))

def last.do(+p: Js.Twin, +u: Fl.State, +v: Fl.State, l: {Ss.Tail.call(u) == Ss.Tail.call(v) : Ta.MC()}, z: E.T(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), g: @f: E.T(Fl.State.is_fine(u)) -> E.T(Fl.State.is_fine(v)),
  k: Last(p, Fl.State.step.of(Js.Raw(p), u), Fl.State.step.of(Js.Mid(p), v))) -> Seg(p, Fl.Step.next{u}, Fl.Step.next{v}):
  E.two(Fl.State.is_fine(u), Seg(p, Fl.Step.next{u}, Fl.Step.next{v}), f => last.go(p, u, v, l, z, f, g, k), f => bad(p, u, Fl.Step.next{v}, f))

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
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, h) : Seg(p, f(v), Fl.Step.with(_, f2))
      k(v)
    case None{}:
      seg.wrong(p, Fl.Step.with(Fl.Atom.val(g, b), f2))

def with2.both(+p: Js.Twin, m: Maybe<&2, Fl.Val>, m2: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, +b2: Fl.Atom, -f: Fl.Val -> Fl.Val -> Fl.Step, -f2: Fl.Val -> Fl.Val -> Fl.Step, h: E.Hold(m, g, b), h2: E.Hold(m2, g, b2),
  k: @+v: Fl.Val -> @+w: Fl.Val -> Seg(p, f(v, w), f2(v, w))) -> Seg(p, Fl.Step.with2(m, m2, f), Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), f2)):
  match m m2:
    case Some{+v} Some{+w}:
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, h) : Seg(p, f(v, w), Fl.Step.with2(_, Fl.Atom.val(g, b2), f2))
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{w}, h2) : Seg(p, f(v, w), Fl.Step.with2(Some{v}, _, f2))
      k(v, w)
    case Some{+v} None{}:
      seg.wrong(p, Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), f2))
    case None{} +m3:
      seg.wrong(p, Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), f2))

# Arrays
# ------

# the old code has no number for the size: it goes wrong
def index.nil(m: Maybe<&2, Fl.Val>, m2: Maybe<&2, Fl.Val>, +p: Js.Twin, +g: Fl.Val, +b: Fl.Atom, +x: Fl.Val, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, -s: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step, -t: Fl.Step, h: E.Hold(m, g, b), e: {Fl.Atom.is_nil(b) == True{} : Bool}, w: {s(None{}) == Fl.Step.wrong{} : Fl.Step}) ->
  Seg(p, Fl.Step.with2(m, m2, u => u2 => s(Fl.Val.index(False{}, x, u, u2, f))), t):
  match m m2:
    case Some{+u} Some{+u2}:
      %Equal.sym(Fl.Val, u, Fl.Val.nil{}, E.val.at.nil(g, b, u, h, e)) : Seg(p, s(Fl.Val.two_u32(_, u2, f)), t)
      %Equal.sym(Fl.Step, s(None{}), Fl.Step.wrong{}, w) : Seg(p, _, t)
      seg.wrong(p, t)
    case Some{+u} None{}:
      seg.wrong(p, t)
    case None{} _:
      seg.wrong(p, t)

def index.go(z: Bool, z2: Bool, +p: Js.Twin, +m: Maybe<&2, Fl.Val>, +m2: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, -s: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step, -t: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step,
  h: E.Hold(m, g, b), h2: E.Hold(m2, g, b2), e: {Fl.Atom.is_nil(b) == z2 : Bool}, y: E.T(Bool.or(Bool.not(z), z2)), w: {s(None{}) == Fl.Step.wrong{} : Fl.Step}, k: @+v: Maybe<&2, Maybe<&2, Fl.Val>> -> Seg(p, s(v), t(v))) ->
  Seg(p, Fl.Step.with2(m, m2, u => u2 => s(Fl.Val.index(z, x, u, u2, f))), Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(z2, x, u, u2, f)))):
  match z z2:
    case True{} True{}:
      with2.both(p, m, m2, g, b, b2, u => u2 => s(Fl.Val.index(True{}, x, u, u2, f)), u => u2 => t(Fl.Val.index(True{}, x, u, u2, f)), h, h2, u => u2 => k(Fl.Val.index(True{}, x, u, u2, f)))
    case False{} False{}:
      with2.both(p, m, m2, g, b, b2, u => u2 => s(Fl.Val.index(False{}, x, u, u2, f)), u => u2 => t(Fl.Val.index(False{}, x, u, u2, f)), h, h2, u => u2 => k(Fl.Val.index(False{}, x, u, u2, f)))
    case True{} False{}:
      K.ff(Seg(p, Fl.Step.with2(m, m2, u => u2 => s(Fl.Val.index(True{}, x, u, u2, f))), Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(False{}, x, u, u2, f)))), y)
    case False{} True{}:
      index.nil(m, m2, p, g, b, x, f, s, Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(True{}, x, u, u2, f))), h, e, w)

# both codes take the element of the array x at the same index
def index.both(+p: Js.Twin, +a: Fl.Atom, +m: Maybe<&2, Fl.Val>, +m2: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, -s: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step, -t: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step,
  h: E.Hold(m, g, b), h2: E.Hold(m2, g, b2), y: E.Kept(a, b), w: {s(None{}) == Fl.Step.wrong{} : Fl.Step}, k: @+v: Maybe<&2, Maybe<&2, Fl.Val>> -> Seg(p, s(v), t(v))) ->
  Seg(p, Fl.Step.with2(m, m2, u => u2 => s(Fl.Val.index(Fl.Atom.is_nil(a), x, u, u2, f))), Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(Fl.Atom.is_nil(b), x, u, u2, f)))):
  index.go(Fl.Atom.is_nil(a), Fl.Atom.is_nil(b), p, m, m2, g, b, b2, x, f, s, t, h, h2, {==}, y, w, k)
