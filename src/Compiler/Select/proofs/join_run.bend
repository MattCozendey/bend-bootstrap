# selection: runs of blocks and of joined blocks
# ==============================================
#
# From two steps that go together, both runs get to two steps that go together again, or the old
# run goes wrong. The new run has held no more words then.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./join_spec.bend as Js
import ./walk_flow.bend as Wf
import ./walk_wrong.bend as Wr
import ./join_env.bend as E
import ./join_sym.bend as Y
import ./join_got.bend as G
import ../../Flow/proofs/view.bend as Fv
import ./sim_spec.bend as Ss
import ./join_tail.bend as Ta

def Bs() -> Data:
  List<&2, Fl.Block>

def Wrong(+p: Fs.Prog, +s: Fl.Step) -> Data:
  Wr.Wrong(Js.Raw(p), s)

# Together
# --------

# the code that joining gives the block
def Block.joined(~limits: Cfg.Limits, +h: Nt.Home, +all: Bs(), +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code) -> Fl.Code:
  Sl.Walk.code(Sl.Walk.of(h, all, Fl.Block{f, w, n, c}), Sl.Code.join(~limits, Cfg.limit(~Sl.Join.limit(limits)), c, n, Sl.Syms.atoms(Sl.Locs.from(n, 0n)), Nil{}, Nil{}, h, all))

def At(~limits: Cfg.Limits, +p: Fs.Prog, +h: Nt.Home, +all: Bs(), b: Fl.Block, +vs: Fl.Val, +F: Y.Frs(), +s: Fl.Step, +t: Fl.Step) -> Data:
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      K.P2(Js.In(p, h, all), K.P2({Fl.Block.find(Js.Raw(p), f) == Some{Fl.Block{f, w, n, c}} : Maybe<&2, Fl.Block>}, K.P2({n == Fl.Val.length(vs) : Nat},
        K.P2({s == Fl.Step.next{Fl.State{c, vs, F}} : Fl.Step}, {t == Fl.Step.next{Fl.State{Block.joined(~limits, h, all, f, w, n, c), vs, F}} : Fl.Step}))))

# s starts a block of p and t the same block joined
def Entry(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +t: Fl.Step) -> Data:
  Hp.Ex(Nt.Home, +h => Hp.Ex(Bs(), +all => Hp.Ex(Fl.Block, +b => Hp.Ex(Fl.Val, +vs => Hp.Ex(Y.Frs(), +F => At(~limits, p, h, all, b, vs, F, s, t))))))

def R(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.Alt({s == t : Fl.Step}, Entry(~limits, p, s, t))

def Less(~limits: Cfg.Limits, +p: Fs.Prog, +i: Nat, +s: Fl.Step, +j: Nat, +t: Fl.Step) -> Data:
  E.T(Nat.is_le(Fs.Run.words(1n+j, Js.Mid(~limits, p), t), Fs.Run.words(1n+i, Js.Raw(p), s)))

def Seg(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.Alt(Wrong(p, s), Hp.Ex(Nat, +i => Hp.Ex(Nat, +j => K.P2(R(~limits, p, Fl.State.run(1n+i, Js.Raw(p), s), Fl.State.run(1n+j, Js.Mid(~limits, p), t)), K.P2(Less(~limits, p, i, s, j, t), Ta.Meet(i, Js.Raw(p), s, j, Js.Mid(~limits, p), t))))))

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

def seg.wrong(~limits: Cfg.Limits, -p: Fs.Prog, -t: Fl.Step) -> Seg(~limits, p, Fl.Step.wrong{}, t):
  Inl{(0n, {==})}

def seg.stuck(~limits: Cfg.Limits, +p: Fs.Prog) -> Seg(~limits, p, Fl.Step.stuck{}, Fl.Step.stuck{}):
  Inr{(0n, (0n, (Inl{{==}}, ({==}, (Unit{}, {==})))))}

def seg.old(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +t: Fl.Step, k: Seg(~limits, p, Fl.State.step(Js.Raw(p), u), t)) -> Seg(~limits, p, Fl.Step.next{u}, t):
  match k:
    case Inl{Tuple{+m, w}}:
      Inl{(1n+m, w)}
    case Inr{Tuple{+i, Tuple{+j, Tuple{r, Tuple{w, Tuple{q, e}}}}}}:
      Inr{(1n+i, (j, (r, (K.le.trans(Fs.Run.words(1n+j, Js.Mid(~limits, p), t), Fs.Run.words(1n+i, Js.Raw(p), Fl.State.step(Js.Raw(p), u)), Fs.Run.words(2n+i, Js.Raw(p), Fl.Step.next{u}), w,
        le.max.r(Fs.State.words(u), Fs.Run.words(1n+i, Js.Raw(p), Fl.State.step(Js.Raw(p), u)))), (q, e)))))}

def seg.new(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +u: Fl.State, l: {Ss.Tail.call(u) == None{} : Ta.MC()}, z: {Fs.State.words(u) == 0n : Nat}, k: Seg(~limits, p, s, Fl.State.step(Js.Mid(~limits, p), u))) -> Seg(~limits, p, s, Fl.Step.next{u}):
  match k:
    case Inl{w}:
      Inl{w}
    case Inr{Tuple{+i, Tuple{+j, Tuple{r, Tuple{w, Tuple{q, e}}}}}}:
      Inr{(i, (1n+j, (r, ((%Equal.sym(Nat, Fs.State.words(u), 0n, z) : E.T(Nat.is_le(Nat.max(_, Fs.Run.words(1n+j, Js.Mid(~limits, p), Fl.State.step(Js.Mid(~limits, p), u))), Fs.Run.words(1n+i, Js.Raw(p), s))); w), ((l, q), e)))))}

def seg.both(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +v: Fl.State, l: {Ss.Tail.call(v) == None{} : Ta.MC()}, z: E.T(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), k: Seg(~limits, p, Fl.State.step(Js.Raw(p), u), Fl.State.step(Js.Mid(~limits, p), v))) -> Seg(~limits, p, Fl.Step.next{u}, Fl.Step.next{v}):
  match k:
    case Inl{Tuple{+m, w}}:
      Inl{(1n+m, w)}
    case Inr{Tuple{+i, Tuple{+j, Tuple{r, Tuple{w, Tuple{q, e}}}}}}:
      Inr{(1n+i, (1n+j, (r, (max.both(Fs.State.words(v), Fs.Run.words(1n+j, Js.Mid(~limits, p), Fl.State.step(Js.Mid(~limits, p), v)), Fs.State.words(u), Fs.Run.words(1n+i, Js.Raw(p), Fl.State.step(Js.Raw(p), u)), z, w), ((l, q), e)))))}

# the two last steps of a block
def Last(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +t: Fl.Step) -> Data:
  Gc.Alt({s == Fl.Step.wrong{} : Fl.Step}, R(~limits, p, s, t))

def seg.last(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +v: Fl.State, l: {Ss.Tail.call(u) == Ss.Tail.call(v) : Ta.MC()}, z: E.T(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), k: Last(~limits, p, Fl.State.step(Js.Raw(p), u), Fl.State.step(Js.Mid(~limits, p), v))) -> Seg(~limits, p, Fl.Step.next{u}, Fl.Step.next{v}):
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

def bad(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +t: Fl.Step, f: {Fl.State.is_fine(u) == False{} : Bool}) -> Seg(~limits, p, Fl.Step.next{u}, t):
  Inl{(1n, bad.step(Js.Raw(p), u, f))}

# the old code takes a step
def old.go(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +t: Fl.Step, +f: E.T(Fl.State.is_fine(u)), k: @+f: E.T(Fl.State.is_fine(u)) -> Seg(~limits, p, Fl.State.step.of(Js.Raw(p), u), t)) -> Seg(~limits, p, Fl.Step.next{u}, t):
  seg.old(~limits, p, u, t, (%fine.step(Js.Raw(p), u, f) : Seg(~limits, p, _, t); k(f)))

def old.do(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +t: Fl.Step, k: @+f: E.T(Fl.State.is_fine(u)) -> Seg(~limits, p, Fl.State.step.of(Js.Raw(p), u), t)) -> Seg(~limits, p, Fl.Step.next{u}, t):
  E.two(Fl.State.is_fine(u), Seg(~limits, p, Fl.Step.next{u}, t), f => old.go(~limits, p, u, t, f, k), f => bad(~limits, p, u, t, f))

# the joined code takes one that is fine
def new.do(~limits: Cfg.Limits, +p: Fs.Prog, +s: Fl.Step, +u: Fl.State, l: {Ss.Tail.call(u) == None{} : Ta.MC()}, z: {Fs.State.words(u) == 0n : Nat}, f: E.T(Fl.State.is_fine(u)), k: Seg(~limits, p, s, Fl.State.step.of(Js.Mid(~limits, p), u))) -> Seg(~limits, p, s, Fl.Step.next{u}):
  seg.new(~limits, p, s, u, l, z, (%fine.step(Js.Mid(~limits, p), u, f) : Seg(~limits, p, s, _); k))

# both take one
def both.go(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +v: Fl.State, l: {Ss.Tail.call(v) == None{} : Ta.MC()}, z: E.T(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), +f: E.T(Fl.State.is_fine(u)), g: @f: E.T(Fl.State.is_fine(u)) -> E.T(Fl.State.is_fine(v)),
  k: @f: E.T(Fl.State.is_fine(u)) -> Seg(~limits, p, Fl.State.step.of(Js.Raw(p), u), Fl.State.step.of(Js.Mid(~limits, p), v))) -> Seg(~limits, p, Fl.Step.next{u}, Fl.Step.next{v}):
  seg.both(~limits, p, u, v, l, z, (%fine.step(Js.Raw(p), u, f) : Seg(~limits, p, _, Fl.State.step(Js.Mid(~limits, p), v)); %fine.step(Js.Mid(~limits, p), v, g(f)) : Seg(~limits, p, Fl.State.step.of(Js.Raw(p), u), _); k(f)))

def both.do(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +v: Fl.State, l: {Ss.Tail.call(v) == None{} : Ta.MC()}, z: E.T(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), g: @f: E.T(Fl.State.is_fine(u)) -> E.T(Fl.State.is_fine(v)),
  k: @f: E.T(Fl.State.is_fine(u)) -> Seg(~limits, p, Fl.State.step.of(Js.Raw(p), u), Fl.State.step.of(Js.Mid(~limits, p), v))) -> Seg(~limits, p, Fl.Step.next{u}, Fl.Step.next{v}):
  E.two(Fl.State.is_fine(u), Seg(~limits, p, Fl.Step.next{u}, Fl.Step.next{v}), f => both.go(~limits, p, u, v, l, z, f, g, k), f => bad(~limits, p, u, Fl.Step.next{v}, f))

def last.go(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +v: Fl.State, l: {Ss.Tail.call(u) == Ss.Tail.call(v) : Ta.MC()}, z: E.T(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), +f: E.T(Fl.State.is_fine(u)), g: @f: E.T(Fl.State.is_fine(u)) -> E.T(Fl.State.is_fine(v)),
  k: Last(~limits, p, Fl.State.step.of(Js.Raw(p), u), Fl.State.step.of(Js.Mid(~limits, p), v))) -> Seg(~limits, p, Fl.Step.next{u}, Fl.Step.next{v}):
  seg.last(~limits, p, u, v, l, z, (%fine.step(Js.Raw(p), u, f) : Last(~limits, p, _, Fl.State.step(Js.Mid(~limits, p), v)); %fine.step(Js.Mid(~limits, p), v, g(f)) : Last(~limits, p, Fl.State.step.of(Js.Raw(p), u), _); k))

def last.do(~limits: Cfg.Limits, +p: Fs.Prog, +u: Fl.State, +v: Fl.State, l: {Ss.Tail.call(u) == Ss.Tail.call(v) : Ta.MC()}, z: E.T(Nat.is_le(Fs.State.words(v), Fs.State.words(u))), g: @f: E.T(Fl.State.is_fine(u)) -> E.T(Fl.State.is_fine(v)),
  k: Last(~limits, p, Fl.State.step.of(Js.Raw(p), u), Fl.State.step.of(Js.Mid(~limits, p), v))) -> Seg(~limits, p, Fl.Step.next{u}, Fl.Step.next{v}):
  E.two(Fl.State.is_fine(u), Seg(~limits, p, Fl.Step.next{u}, Fl.Step.next{v}), f => last.go(~limits, p, u, v, l, z, f, g, k), f => bad(~limits, p, u, Fl.Step.next{v}, f))

# Values of atoms
# ---------------

def with.old(~limits: Cfg.Limits, +p: Fs.Prog, +m0: Maybe<&2, Fl.Val>, m: Maybe<&2, Fl.Val>, q: {m0 == m : E.Mv()}, -f: Fl.Val -> Fl.Step, +t: Fl.Step, k: @+v: Fl.Val -> @+e: {m0 == Some{v} : E.Mv()} -> Seg(~limits, p, f(v), t)) -> Seg(~limits, p, Fl.Step.with(m, f), t):
  match m:
    case Some{+v}:
      k(v, q)
    case None{}:
      seg.wrong(~limits, p, t)

def with.both(~limits: Cfg.Limits, +p: Fs.Prog, m: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, -f: Fl.Val -> Fl.Step, -f2: Fl.Val -> Fl.Step, h: E.Hold(m, g, b), k: @+v: Fl.Val -> Seg(~limits, p, f(v), f2(v))) -> Seg(~limits, p, Fl.Step.with(m, f), Fl.Step.with(Fl.Atom.val(g, b), f2)):
  match m:
    case Some{+v}:
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, h) : Seg(~limits, p, f(v), Fl.Step.with(_, f2))
      k(v)
    case None{}:
      seg.wrong(~limits, p, Fl.Step.with(Fl.Atom.val(g, b), f2))

def with2.both(~limits: Cfg.Limits, +p: Fs.Prog, m: Maybe<&2, Fl.Val>, m2: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, +b2: Fl.Atom, -f: Fl.Val -> Fl.Val -> Fl.Step, -f2: Fl.Val -> Fl.Val -> Fl.Step, h: E.Hold(m, g, b), h2: E.Hold(m2, g, b2),
  k: @+v: Fl.Val -> @+w: Fl.Val -> Seg(~limits, p, f(v, w), f2(v, w))) -> Seg(~limits, p, Fl.Step.with2(m, m2, f), Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), f2)):
  match m m2:
    case Some{+v} Some{+w}:
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b), Some{v}, h) : Seg(~limits, p, f(v, w), Fl.Step.with2(_, Fl.Atom.val(g, b2), f2))
      %Equal.sym(E.Mv(), Fl.Atom.val(g, b2), Some{w}, h2) : Seg(~limits, p, f(v, w), Fl.Step.with2(Some{v}, _, f2))
      k(v, w)
    case Some{+v} None{}:
      seg.wrong(~limits, p, Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), f2))
    case None{} +m3:
      seg.wrong(~limits, p, Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), f2))

# Arrays
# ------

# the old code has no number for the size: it goes wrong
def index.nil(~limits: Cfg.Limits, m: Maybe<&2, Fl.Val>, m2: Maybe<&2, Fl.Val>, +p: Fs.Prog, +g: Fl.Val, +b: Fl.Atom, +x: Fl.Val, -f: Nat -> Nat -> Maybe<&2, Fl.Val>, -s: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step, -t: Fl.Step, h: E.Hold(m, g, b), e: {Fl.Atom.is_nil(b) == True{} : Bool}, w: {s(None{}) == Fl.Step.wrong{} : Fl.Step}) ->
  Seg(~limits, p, Fl.Step.with2(m, m2, u => u2 => s(Fl.Val.index(False{}, x, u, u2, f))), t):
  match m m2:
    case Some{+u} Some{+u2}:
      %Equal.sym(Fl.Val, u, Fl.Val.nil{}, E.val.at.nil(g, b, u, h, e)) : Seg(~limits, p, s(Fl.Val.two_u32(_, u2, f)), t)
      %Equal.sym(Fl.Step, s(None{}), Fl.Step.wrong{}, w) : Seg(~limits, p, _, t)
      seg.wrong(~limits, p, t)
    case Some{+u} None{}:
      seg.wrong(~limits, p, t)
    case None{} _:
      seg.wrong(~limits, p, t)

def index.go(~limits: Cfg.Limits, z: Bool, z2: Bool, +p: Fs.Prog, +m: Maybe<&2, Fl.Val>, +m2: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, -s: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step, -t: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step,
  h: E.Hold(m, g, b), h2: E.Hold(m2, g, b2), e: {Fl.Atom.is_nil(b) == z2 : Bool}, y: E.T(Bool.or(Bool.not(z), z2)), w: {s(None{}) == Fl.Step.wrong{} : Fl.Step}, k: @+v: Maybe<&2, Maybe<&2, Fl.Val>> -> Seg(~limits, p, s(v), t(v))) ->
  Seg(~limits, p, Fl.Step.with2(m, m2, u => u2 => s(Fl.Val.index(z, x, u, u2, f))), Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(z2, x, u, u2, f)))):
  match z z2:
    case True{} True{}:
      with2.both(~limits, p, m, m2, g, b, b2, u => u2 => s(Fl.Val.index(True{}, x, u, u2, f)), u => u2 => t(Fl.Val.index(True{}, x, u, u2, f)), h, h2, u => u2 => k(Fl.Val.index(True{}, x, u, u2, f)))
    case False{} False{}:
      with2.both(~limits, p, m, m2, g, b, b2, u => u2 => s(Fl.Val.index(False{}, x, u, u2, f)), u => u2 => t(Fl.Val.index(False{}, x, u, u2, f)), h, h2, u => u2 => k(Fl.Val.index(False{}, x, u, u2, f)))
    case True{} False{}:
      K.ff(Seg(~limits, p, Fl.Step.with2(m, m2, u => u2 => s(Fl.Val.index(True{}, x, u, u2, f))), Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(False{}, x, u, u2, f)))), y)
    case False{} True{}:
      index.nil(~limits, m, m2, p, g, b, x, f, s, Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(True{}, x, u, u2, f))), h, e, w)

# both codes take the element of the array x at the same index
def index.both(~limits: Cfg.Limits, +p: Fs.Prog, +a: Fl.Atom, +m: Maybe<&2, Fl.Val>, +m2: Maybe<&2, Fl.Val>, +g: Fl.Val, +b: Fl.Atom, +b2: Fl.Atom, +x: Fl.Val, f: Nat -> Nat -> Maybe<&2, Fl.Val>, -s: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step, -t: Maybe<&2, Maybe<&2, Fl.Val>> -> Fl.Step,
  h: E.Hold(m, g, b), h2: E.Hold(m2, g, b2), y: E.Kept(a, b), w: {s(None{}) == Fl.Step.wrong{} : Fl.Step}, k: @+v: Maybe<&2, Maybe<&2, Fl.Val>> -> Seg(~limits, p, s(v), t(v))) ->
  Seg(~limits, p, Fl.Step.with2(m, m2, u => u2 => s(Fl.Val.index(Fl.Atom.is_nil(a), x, u, u2, f))), Fl.Step.with2(Fl.Atom.val(g, b), Fl.Atom.val(g, b2), u => u2 => t(Fl.Val.index(Fl.Atom.is_nil(b), x, u, u2, f)))):
  index.go(~limits, Fl.Atom.is_nil(a), Fl.Atom.is_nil(b), p, m, m2, g, b, b2, x, f, s, t, h, h2, {==}, y, w, k)

# Cells
# -----

def ops.one(~limits: Cfg.Limits, o: Fl.Op, +p: Fs.Prog, +s: Fl.Step, +c: Fl.Code, +g: Fl.Val, +G: Y.Frs(), +v: Fl.Val, r: {Fl.Op.run(o, g) == Some{v} : E.Mv()}, f: E.T(Fl.Op.is_fine(o, g)), y: G.Is.ctor(o), k: Seg(~limits, p, s, Fl.Step.next{Fl.State{c, Fl.Val.snoc(g, v), G}})) -> Seg(~limits, p, s, Fl.Step.next{Fl.State{Fl.Code.op{o, c}, g, G}}):
  Fv.op.at.f(2n, Data, o,
    it => G.Is.ctor(it),
    _ => Empty,
    it => result => @r: {Fl.Op.run(it, g) == Some{v} : E.Mv()} -> @f: E.T(Fl.Op.is_fine(it, g)) -> @y: result -> @k: Seg(~limits, p, s, Fl.Step.next{Fl.State{c, Fl.Val.snoc(g, v), G}}) -> Seg(~limits, p, s, Fl.Step.next{Fl.State{Fl.Code.op{it, c}, g, G}}),
    +it => r => f => y => k => Empty.absurd(Seg(~limits, p, s, Fl.Step.next{Fl.State{Fl.Code.op{it, c}, g, G}}), y), {==},
    +x => +as => r => f => y => k => new.do(~limits, p, s, Fl.State{Fl.Code.op{Fl.Op.ctor{x, as}, c}, g, G}, {==}, {==}, f, (%Equal.sym(E.Mv(), Fl.Op.run(Fl.Op.ctor{x, as}, g), Some{v}, r) : Seg(~limits, p, s, Fl.Step.with(_, w => Fl.Step.next{Fl.State{c, Fl.Val.snoc(g, w), G}})); k)))(r, f, y, k)

def ops(~limits: Cfg.Limits, os: G.Oper(), +p: Fs.Prog, +s: Fl.Step, +c: Fl.Code, +g: Fl.Val, +G: Y.Frs(), +g1: Fl.Val, h: G.Ops(os, g, g1), k: Seg(~limits, p, s, Fl.Step.next{Fl.State{c, g1, G}})) -> Seg(~limits, p, s, Fl.Step.next{Fl.State{Sl.Ops.code(os, c), g, G}}):
  match os:
    case Nil{}:
      %Equal.sym(Fl.Val, g, g1, h) : Seg(~limits, p, s, Fl.Step.next{Fl.State{c, _, G}})
      k
    case Con{+o, +rest}:
      match h:
        case Tuple{+v, Tuple{r, Tuple{f, Tuple{y, h1}}}}:
          ops.one(~limits, o, p, s, Sl.Ops.code(rest, c), g, G, v, r, f, y, ops(~limits, rest, p, s, c, Fl.Val.snoc(g, v), G, g1, h1, k))

def got(~limits: Cfg.Limits, r: Sl.Got, +p: Fs.Prog, +s: Fl.Step, go: List<&2, Fl.Atom> -> Nat -> Fl.Code, +as: Y.Atms(), +e: Fl.Val, +g: Fl.Val, +G: Y.Frs(), h: G.Ok(r, as, e, g),
  k: @+g1: Fl.Val -> @+bs: Y.Atms() -> @+m: Nat -> @+x: E.Ext(g, g1) -> @+l: {Fl.Val.length(g1) == m : Nat} -> @+v: E.Vals(as, e, bs, g1) -> Seg(~limits, p, s, Fl.Step.next{Fl.State{go(bs, m), g1, G}})) -> Seg(~limits, p, s, Fl.Step.next{Fl.State{Sl.Got.code(r, go), g, G}}):
  match r:
    case Sl.Got{+bs, +os, +m}:
      match h:
        case Tuple{+g1, Tuple{o, Tuple{x, Tuple{l, v}}}}:
          ops(~limits, os, p, s, go(bs, m), g, G, g1, o, k(g1, bs, m, x, l, v))
