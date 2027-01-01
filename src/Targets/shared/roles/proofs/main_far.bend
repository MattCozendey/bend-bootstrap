# roles: how many stretches a step of a main has
# ================================================
#
# Far of steps.bend says how far a main is. Left is more than the number of stretches that can follow, when each turn of the source program ends in z steps
# of Flow. All is the number of steps of the low language for the whole chain.

import Base
import ../../target.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/role.bend as Ro
import ./state.bend as Sa
import ./value_flow.bend as Vf
import ./turns_flow.bend as Tf
import ./work_near.bend as Ne
import ./main_end_spec.bend as Me
import ./steps.bend as Sp

# The measure
# -----------

# the stretches that one turn can have
def Wide(+z: Nat) -> Nat:
  Nat.mul(1n+z, 6n)

# w: how many turns can come
def Left(+w: Nat, +z: Nat, a: Sp.Far) -> Nat:
  match a:
    case Sp.Far{t, m, k}: Nat.add(Nat.mul(Nat.sub(w, t), Wide(z)), Nat.add(Nat.mul(Nat.sub(z, m), 6n), Nat.sub(5n, k)))

# the places that a chain has
def Within(+w: Nat, +z: Nat, a: Sp.Far) -> Data:
  match a:
    case Sp.Far{t, m, k}: Gc.And(Gc.Le(t, w), Gc.And(Gc.Le(m, z), Gc.Le(k, 5n)))

# one more of c is gone
def drop(+c: Nat, +i: Nat, +j: Nat, +x: Nat, +lt: Gc.Lt(i, j), +le: Gc.Le(j, x)) -> Gc.Le(Nat.add(c, Nat.mul(Nat.sub(x, j), c)), Nat.mul(Nat.sub(x, i), c)):
  Ne.mul.up(1n+Nat.sub(x, j), Nat.sub(x, i), c, Ne.sub.less(x, i, j, K.lt.le.lt(i, j, x, lt, le), lt))

def rest.most(+z: Nat, +m: Nat, +k: Nat) -> Gc.Le(1n+Nat.add(Nat.mul(Nat.sub(z, m), 6n), Nat.sub(5n, k)), Wide(z)):
  L.lin([Nat.mul(Nat.sub(z, m), 6n), Nat.sub(5n, k), Nat.mul(z, 6n)], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.C{6n}, L.V{2n}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.C{5n}}],
    (Ne.mul.up(Nat.sub(z, m), z, 6n, K.sub.le(z, m)), (K.sub.le(5n, k), Unit{})), {==})

def turn.less(+c: Nat, +x: Nat, +y: Nat, +r: Nat, +s: Nat, +h: Gc.Le(Nat.add(c, x), y), +g: Gc.Le(1n+r, c)) -> Gc.Le(1n+Nat.add(x, r), Nat.add(y, s)):
  L.lin([c, x, y, r, s], L.P{L.C{1n}, L.P{L.V{1n}, L.V{3n}}}, L.P{L.V{2n}, L.V{4n}}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{0n}}], (h, (g, Unit{})), {==})

def step.less(+c: Nat, +x: Nat, +y: Nat, +r: Nat, +s: Nat, +h: Gc.Le(Nat.add(6n, x), y), +g: Gc.Le(r, 5n)) -> Gc.Le(1n+Nat.add(c, Nat.add(x, r)), Nat.add(c, Nat.add(y, s))):
  L.lin([c, x, y, r, s], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{3n}}}}, L.P{L.V{0n}, L.P{L.V{2n}, L.V{4n}}}, [L.F{L.P{L.C{6n}, L.V{1n}}, L.V{2n}}, L.F{L.V{3n}, L.C{5n}}], (h, (g, Unit{})), {==})

def kind.less(+c: Nat, +x: Nat, +r: Nat, +s: Nat, +h: Gc.Le(1n+r, s)) -> Gc.Le(1n+Nat.add(c, Nat.add(x, r)), Nat.add(c, Nat.add(x, s))):
  L.lin([c, x, r, s], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{3n}}}, [L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], (h, Unit{}), {==})

# FACT: a stretch leaves fewer of them
def left.less(+w: Nat, +z: Nat, a: Sp.Far, b: Sp.Far, p: Within(w, z, b), h: Sp.Far.less(a, b)) -> Gc.Le(1n+Left(w, z, b), Left(w, z, a)):
  match a b p h:
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Tuple{+pt, _} Inl{+lt}:
      turn.less(Wide(z), Nat.mul(Nat.sub(w, u), Wide(z)), Nat.mul(Nat.sub(w, t), Wide(z)), Nat.add(Nat.mul(Nat.sub(z, n), 6n), Nat.sub(5n, j)), Nat.add(Nat.mul(Nat.sub(z, m), 6n), Nat.sub(5n, k)), drop(Wide(z), t, u, w, lt, pt), rest.most(z, n, j))
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Tuple{_, Tuple{+pm, _}} Inr{Tuple{+e, Inl{+lt}}}:
      %e : Gc.Le(1n+Left(w, z, Sp.Far{_, n, j}), Left(w, z, Sp.Far{t, m, k}))
      step.less(Nat.mul(Nat.sub(w, t), Wide(z)), Nat.mul(Nat.sub(z, n), 6n), Nat.mul(Nat.sub(z, m), 6n), Nat.sub(5n, j), Nat.sub(5n, k), drop(6n, m, n, z, lt, pm), K.sub.le(5n, j))
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Tuple{_, Tuple{_, +pk}} Inr{Tuple{+e, Inr{Tuple{+f, +lt}}}}:
      %e : Gc.Le(1n+Left(w, z, Sp.Far{_, n, j}), Left(w, z, Sp.Far{t, m, k}))
      %f : Gc.Le(1n+Left(w, z, Sp.Far{t, _, j}), Left(w, z, Sp.Far{t, m, k}))
      kind.less(Nat.mul(Nat.sub(w, t), Wide(z)), Nat.mul(Nat.sub(z, m), 6n), Nat.sub(5n, j), Nat.sub(5n, k), Ne.sub.less(5n, k, j, K.lt.le.lt(k, j, 5n, lt, pk), lt))

# FACT: later than a later place
def less.trans(a: Sp.Far, b: Sp.Far, c: Sp.Far, h: Sp.Far.less(a, b), g: Sp.Far.less(b, c)) -> Sp.Far.less(a, c):
  match a b c h g:
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Sp.Far{+v, +o, +l} Inl{+x} Inl{+y}: Inl{K.lt.le.lt(t, u, v, x, K.le.trans(u, 1n+u, v, L.le.up(1n, u), K.lt.le(u, v, y)))}
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Sp.Far{+v, +o, +l} Inl{+x} Inr{Tuple{+e, _}}: Inl{(%e : Gc.Lt(t, _); x)}
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Sp.Far{+v, +o, +l} Inr{Tuple{+e, _}} Inl{+y}: Inl{(%Equal.sym(Nat, t, u, e) : Gc.Lt(_, v); y)}
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Sp.Far{+v, +o, +l} Inr{Tuple{+e, Inl{+x}}} Inr{Tuple{+f, Inl{+y}}}: Inr{(Equal.trans(Nat, t, u, v, e, f), Inl{K.lt.le.lt(m, n, o, x, K.le.trans(n, 1n+n, o, L.le.up(1n, n), K.lt.le(n, o, y)))})}
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Sp.Far{+v, +o, +l} Inr{Tuple{+e, Inl{+x}}} Inr{Tuple{+f, Inr{Tuple{+y, _}}}}: Inr{(Equal.trans(Nat, t, u, v, e, f), Inl{(%y : Gc.Lt(m, _); x)})}
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Sp.Far{+v, +o, +l} Inr{Tuple{+e, Inr{Tuple{+x, _}}}} Inr{Tuple{+f, Inl{+y}}}: Inr{(Equal.trans(Nat, t, u, v, e, f), Inl{(%Equal.sym(Nat, m, n, x) : Gc.Lt(_, o); y)})}
    case Sp.Far{+t, +m, +k} Sp.Far{+u, +n, +j} Sp.Far{+v, +o, +l} Inr{Tuple{+e, Inr{Tuple{+x, +p}}}} Inr{Tuple{+f, Inr{Tuple{+y, +q}}}}:
      Inr{(Equal.trans(Nat, t, u, v, e, f), Inr{(Equal.trans(Nat, m, n, o, x, y), K.lt.le.lt(k, j, l, p, K.le.trans(j, 1n+j, l, L.le.up(1n, j), K.lt.le(j, l, q))))})}

# The last stretch
# ----------------
#
# The turn ends with a value v, and the bound of Done.law is that of v. So the sum has one for each turn that the run can have.

def Last.val(s: Fl.Step) -> Fl.Val:
  match s:
    case Fl.Step.done{v}: v
    case _: Fl.Val.nil{}

def Turn.run(+z: Nat, +bs: Tf.Bls(), +k: Tf.Fn(), +j: T.Bytes()) -> Fl.Step:
  Fl.State.run(z, bs, Fl.Step.next{Fs.Turn.start(k, j)})

def Turn.cost(+z: Nat, +max: Nat, +bs: Tf.Bls(), +k: Tf.Fn(), +j: T.Bytes()) -> Nat:
  Me.End.steps(max, Last.val(Turn.run(z, bs, k, j)))

# those of the turns after one that ended with t, as Flow.turns goes over them
def Turns.cost(rs: Tf.Bs(), t: Fs.Turn, +z: Nat, +max: Nat, +bs: Tf.Bls()) -> Nat:
  match rs t:
    case Con{+r, rest} Fs.Turn.ask{_, +k}: Nat.add(Turn.cost(z, max, bs, Some{k}, r), Turns.cost(rest, Tf.Turn(z, bs, Some{k}, r), z, max, bs))
    case _ _: 0n

def Run.cost(+z: Nat, +max: Nat, +bs: Tf.Bls(), +k: Tf.Fn(), +j: T.Bytes(), +rs: Tf.Bs()) -> Nat:
  Nat.add(Turn.cost(z, max, bs, k, j), Turns.cost(rs, Tf.Turn(z, bs, k, j), z, max, bs))

def cost.next(+m: Nat, +z: Nat, +max: Nat, +bs: Tf.Bls(), +k0: Tf.Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: Tf.Bs(), +us: Tf.Bs(), +a: T.Bytes(), +more: Tf.Bs(), +k: Tf.Fn(), +j: T.Bytes(), h: Tf.Next(m, z, bs, k0, i0, r, rest, us, a, more, k, j),
  ih: @+f: Fl.Val -> Tf.At(m, z, bs, Some{f}, r, rest, us, more, k, j) -> Gc.Le(Turn.cost(z, max, bs, k, j), Run.cost(z, max, bs, Some{f}, r, rest))) -> Gc.Le(Turn.cost(z, max, bs, k, j), Run.cost(z, max, bs, k0, i0, Con{r, rest})):
  (+f, (+e, g)) = h
  +c = Run.cost(z, max, bs, Some{f}, r, rest)
  K.le.trans(Turn.cost(z, max, bs, k, j), c, Run.cost(z, max, bs, k0, i0, Con{r, rest}), ih(f)(g),
    (%Equal.sym(Fs.Turn, Tf.Turn(z, bs, k0, i0), Fs.Turn.ask{a, f}, e) : Gc.Le(c, Nat.add(Turn.cost(z, max, bs, k0, i0), Turns.cost(Con{r, rest}, _, z, max, bs))); L.le.up(Turn.cost(z, max, bs, k0, i0), c)))

# FACT: the turn at hand is one of them
def cost.at(t: Nat, +z: Nat, +max: Nat, +bs: Tf.Bls(), +k0: Tf.Fn(), +i0: T.Bytes(), rs: Tf.Bs(), +us: Tf.Bs(), asked: Tf.Bs(), +k: Tf.Fn(), +j: T.Bytes(), h: Tf.At(t, z, bs, k0, i0, rs, us, asked, k, j)) -> Gc.Le(Turn.cost(z, max, bs, k, j), Run.cost(z, max, bs, k0, i0, rs)):
  match t rs asked h:
    case 0n +rs1 Nil{} Tuple{+a, Tuple{+b, _}}:
      %a : Gc.Le(Turn.cost(z, max, bs, _, j), Run.cost(z, max, bs, k0, i0, rs1))
      %b : Gc.Le(Turn.cost(z, max, bs, k0, _), Run.cost(z, max, bs, k0, i0, rs1))
      K.le.add(Turn.cost(z, max, bs, k0, i0), Turns.cost(rs1, Tf.Turn(z, bs, k0, i0), z, max, bs))
    case 0n +rs1 Con{+a, +more} e: Empty.absurd(Gc.Le(Turn.cost(z, max, bs, k, j), Run.cost(z, max, bs, k0, i0, rs1)), e)
    case 1n+(+m) Nil{} +as e: Empty.absurd(Gc.Le(Turn.cost(z, max, bs, k, j), Run.cost(z, max, bs, k0, i0, Nil{})), e)
    case 1n+(+m) Con{+r, +rest} Nil{} e: Empty.absurd(Gc.Le(Turn.cost(z, max, bs, k, j), Run.cost(z, max, bs, k0, i0, Con{r, rest})), e)
    case 1n+(+m) Con{+r, +rest} Con{+a, +more} g: cost.next(m, z, max, bs, k0, i0, r, rest, us, a, more, k, j, g, +f => x => cost.at(m, z, max, bs, Some{f}, r, rest, us, more, k, j, x))

# each turn but the first one takes a response
def turns.few(t: Nat, +n: Nat, +bs: Tf.Bls(), +k0: Tf.Fn(), +i0: T.Bytes(), rs: Tf.Bs(), +us: Tf.Bs(), asked: Tf.Bs(), +k: Tf.Fn(), +j: T.Bytes(), h: Tf.At(t, n, bs, k0, i0, rs, us, asked, k, j)) -> Gc.Le(t, Tf.len(rs)):
  match t rs asked h:
    case 0n +rs1 +as _: K.le.of_zero(Tf.len(rs1))
    case 1n+(+m) Nil{} +as e: Empty.absurd(Gc.Le(1n+m, 0n), e)
    case 1n+(+m) Con{+r, +rest} Nil{} e: Empty.absurd(Gc.Le(1n+m, 1n+Tf.len(rest)), e)
    case 1n+(+m) Con{+r, +rest} Con{+a, +more} Tuple{+f, Tuple{_, g}}: turns.few(m, n, bs, Some{f}, r, rest, us, more, k, j, g)

# The run
# -------

# with z steps each turn of the run ends
def Over(+z: Nat, r: Ro.Run) -> Data:
  match r:
    case Ro.Run{+q, _, +i, +rs}: Tf.Ends(Fs.Flow.run.of(z, Fs.Prog.blocks(q), i, rs))

def Run.turns(r: Ro.Run) -> Nat:
  match r:
    case Ro.Run{_, _, _, rs}: Tf.len(rs)

# THE STEPS FOR THE CHAIN FROM a, when a stretch takes at most b, and the turns end in z steps of Flow
def Most(+w: Nat, +z: Nat, +b: Nat, +a: Sp.Far) -> Nat:
  Nat.mul(1n+Left(w, z, a), b)

def Ends.cost(+z: Nat, +max: Nat, r: Ro.Run) -> Nat:
  match r:
    case Ro.Run{+q, _, +i, +rs}: Run.cost(z, max, Fs.Prog.blocks(q), None{}, i, rs)

def All(+z: Nat, +max: Nat, +b: Nat, +run: Ro.Run, +a: Sp.Far) -> Nat:
  Nat.add(Most(Run.turns(run), z, b, a), Ends.cost(z, max, run))

# FACT: when they are not enough after a stretch, they were not before it
def all.back(+l: Nat, +k: Nat, +b: Nat, +c: Nat, +n: Nat, +m: Nat, +le: Gc.Le(1n+l, k), +fuel: Gc.Le(n, Nat.add(b, m)), +h: Gc.Lt(m, Nat.add(Nat.mul(1n+l, b), c))) -> Gc.Lt(n, Nat.add(Nat.mul(1n+k, b), c)):
  +u = {Ne.mul.up(1n+l, k, b, le) : Gc.Le(Nat.mul(1n+l, b), Nat.mul(k, b))}
  K.le.lt(n, Nat.add(Nat.mul(1n+k, b), c), L.lin([n, b, m, Nat.mul(1n+l, b), Nat.mul(k, b), c], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.V{1n}, L.V{4n}}, L.V{5n}}, [L.F{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.P{L.V{3n}, L.V{5n}}}, L.F{L.V{3n}, L.V{4n}}],
    (fuel, (K.lt.le(m, Nat.add(Nat.mul(1n+l, b), c), h), (u, Unit{}))), {==}))

# FACT: a place of the run is one of those that a chain has
def early(m: Nat, +z: Nat, +bs: Tf.Bls(), +s: Fl.Step, +ends: {Sp.Step.is_next(Fl.State.run(z, bs, s)) == False{} : Bool}, +real: {Sp.Step.is_next(Fl.State.run(Nat.sub(m, 1n), bs, s)) == True{} : Bool}) -> Gc.Le(m, z):
  match m real:
    case 0n _: K.le.of_zero(z)
    case 1n+(+p) +g: K.lt.le(p, z, Ne.early(Nat.is_lt(p, z), p, z, bs, s, Fl.State.run(p, bs, s), {==}, {==}, (%K.sub.zero(p) : {Sp.Step.is_next(Fl.State.run(_, bs, s)) == True{} : Bool}; g), ends))

# When the end is known
# ---------------------

# y: the steps of Flow that are enough for each turn, when they are known
def Known(y: Maybe<&2, Nat>, +run: Ro.Run) -> Data:
  match y:
    case None{}: Unit
    case Some{z}: Over(z, run)

def Short(y: Maybe<&2, Nat>, +max: Nat, +b: Nat, +run: Ro.Run, +a: Sp.Far, +n: Nat) -> Data:
  match y:
    case None{}: Unit
    case Some{z}: Gc.Lt(n, All(z, max, b, run, a))
