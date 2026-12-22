# Drive, codes: runs of K
# =======================
#
# What K does in some steps when it builds a constant (Code.lit) or runs a value that
# is Data (Code.eval): it ends with the same value, and holds its words at the end.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/lin.bend as Li
import ./den.bend as D
import ./rel.bend as R
import ./code_kit.bend as Ki

# Steps
# -----

def is_next(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.next{_}:
      True{}
    case _:
      False{}

def not.next(-G: Type, -s: Cd.Step, -t: Cd.State, e: {s == Cd.Step.next{t} : Cd.Step}, h: {is_next(s) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, is_next(s), False{}, Equal.sym(Bool, is_next(s), True{}, Equal.cong(Cd.Step, Bool, z => is_next(z), s, Cd.Step.next{t}, e)), h))

# one step more
def run.next(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +t: Cd.State, e: {Cd.State.run(n, kd, s) == Cd.Step.next{t} : Cd.Step}) -> {Cd.State.run(1n+n, kd, s) == Cd.State.step(kd, t) : Cd.Step}:
  match n s:
    case 0n +s0:
      %Equal.sym(Cd.Step, s0, Cd.Step.next{t}, e) : {Cd.State.run(1n, kd, _) == Cd.State.step(kd, t) : Cd.Step}
      {==}
    case 1n+p Cd.Step.next{+u}:
      run.next(p, kd, Cd.State.step(kd, u), t, e)
    case 1n+p Cd.Step.done{v}:
      not.next({Cd.State.run(2n+p, kd, Cd.Step.done{v}) == Cd.State.step(kd, t) : Cd.Step}, Cd.Step.done{v}, t, e, {==})
    case 1n+p Cd.Step.stuck{}:
      not.next({Cd.State.run(2n+p, kd, Cd.Step.stuck{}) == Cd.State.step(kd, t) : Cd.Step}, Cd.Step.stuck{}, t, e, {==})
    case 1n+p Cd.Step.wrong{}:
      not.next({Cd.State.run(2n+p, kd, Cd.Step.wrong{}) == Cd.State.step(kd, t) : Cd.Step}, Cd.Step.wrong{}, t, e, {==})

# the run from the state s gets to the state t
def Gets(-kd: List<&2, Cd.Def>, -s: Cd.State, -t: Cd.State) -> Data:
  Sigma<&2, &2, Nat, j => {Cd.State.run(j, kd, Cd.Step.next{s}) == Cd.Step.next{t} : Cd.Step}>

def gets.refl(-kd: List<&2, Cd.Def>, -s: Cd.State) -> Gets(kd, s, s):
  (0n, {==})

def gets.trans(+kd: List<&2, Cd.Def>, +a: Cd.State, -b: Cd.State, -c: Cd.State, h: Gets(kd, a, b), g: Gets(kd, b, c)) -> Gets(kd, a, c):
  (+i, e) = h
  (+j, f) = g
  (Nat.add(i, j), Equal.trans(Cd.Step, Cd.State.run(Nat.add(i, j), kd, Cd.Step.next{a}), Cd.State.run(j, kd, Cd.State.run(i, kd, Cd.Step.next{a})), Cd.Step.next{c},
    K.run_add(i, j, kd, Cd.Step.next{a}),
    (%Equal.sym(Cd.Step, Cd.State.run(i, kd, Cd.Step.next{a}), Cd.Step.next{b}, e) : {Cd.State.run(j, kd, _) == Cd.Step.next{c} : Cd.Step}; f)))

# the first step goes to b
def gets.step(+kd: List<&2, Cd.Def>, +a: Cd.State, -b: Cd.State, -c: Cd.State, e: {Cd.State.step(kd, a) == Cd.Step.next{b} : Cd.Step}, g: Gets(kd, b, c)) -> Gets(kd, a, c):
  (+j, f) = g
  (1n+j, (%Equal.sym(Cd.Step, Cd.State.step(kd, a), Cd.Step.next{b}, e) : {Cd.State.run(j, kd, _) == Cd.Step.next{c} : Cd.Step}; f))

# the run from the state s gets to a state that ends with the value v, and holds its
# words and those of the frames fs
def Ends(-kd: List<&2, Cd.Def>, -s: Cd.State, -v: Cd.Val, -fs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Cd.State, t => R.P3(Gets(kd, s, t), {Cd.State.step(kd, t) == Cd.Step.ret(v, fs) : Cd.Step}, {Sp.State.words(kd, t) == Some{R.Hands(v, fs)} : Maybe<&2, Nat>})>

def ends.step(+kd: List<&2, Cd.Def>, +a: Cd.State, -b: Cd.State, -v: Cd.Val, -fs: List<&2, Cd.Frame>, e: {Cd.State.step(kd, a) == Cd.Step.next{b} : Cd.Step}, h: Ends(kd, b, v, fs)) -> Ends(kd, a, v, fs):
  (+t, p) = h
  (g, q) = p
  (t, (gets.step(kd, a, b, t, e, g), q))

def ends.gets(+kd: List<&2, Cd.Def>, +a: Cd.State, -b: Cd.State, -v: Cd.Val, -fs: List<&2, Cd.Frame>, g: Gets(kd, a, b), h: Ends(kd, b, v, fs)) -> Ends(kd, a, v, fs):
  (+t, p) = h
  (f, q) = p
  (t, (gets.trans(kd, a, b, t, g, f), q))

# s ends with a value that a frame gets, which goes on with b
def ends.then(+kd: List<&2, Cd.Def>, +s: Cd.State, -u: Cd.Val, -gs: List<&2, Cd.Frame>, +b: Cd.State, -v: Cd.Val, -fs: List<&2, Cd.Frame>, h: Ends(kd, s, u, gs),
  e: {Cd.Step.ret(u, gs) == Cd.Step.next{b} : Cd.Step}, g: Ends(kd, b, v, fs)) -> Ends(kd, s, v, fs):
  Ki.sig.use(Cd.State, t => R.P3(Gets(kd, s, t), {Cd.State.step(kd, t) == Cd.Step.ret(u, gs) : Cd.Step}, {Sp.State.words(kd, t) == Some{R.Hands(u, gs)} : Maybe<&2, Nat>}), Ends(kd, s, v, fs), h,
    t => p => Ki.p3.use(Gets(kd, s, t), {Cd.State.step(kd, t) == Cd.Step.ret(u, gs) : Cd.Step}, {Sp.State.words(kd, t) == Some{R.Hands(u, gs)} : Maybe<&2, Nat>}, Ends(kd, s, v, fs), p,
      p1 => p2 => _ => ends.gets(kd, s, t, v, fs, p1, ends.step(kd, t, b, v, fs, Equal.trans(Cd.Step, Cd.State.step(kd, t), Cd.Step.ret(u, gs), Cd.Step.next{b}, p2, e), g))))

# Pairs
# -----

# the frame that has the first component a gets the second one, b
def pair.end(+kd: List<&2, Cd.Def>, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +fs: List<&2, Cd.Frame>) ->
  Ends(kd, Cd.State{Cd.Code.pair_b(q), Cd.Val.con{a, Cd.Val.con{b, Cd.Val.nil{}}}, fs}, Cd.Val.tup{q, a, b}, fs):
  +t = {Cd.State{Cd.Code.ret{Cd.Atom.loc{2n}}, Cd.Val.con{a, Cd.Val.con{b, Cd.Val.con{Cd.Val.tup{q, a, b}, Cd.Val.nil{}}}}, fs} : Cd.State}
  ends.step(kd, Cd.State{Cd.Code.pair_b(q), Cd.Val.con{a, Cd.Val.con{b, Cd.Val.nil{}}}, fs}, t, Cd.Val.tup{q, a, b}, fs, {==}, (t, (gets.refl(kd, t), ({==}, {==}))))

# Constants
# ---------

def lit.leaf(+kd: List<&2, Cd.Def>, +v: Cd.Val, +E: Cd.Val, +fs: List<&2, Cd.Frame>, e: {Cd.Step.lit(v, fs) == Cd.Step.ret(v, fs) : Cd.Step}) -> Ends(kd, Cd.State{Cd.Code.lit{v}, E, fs}, v, fs):
  (Cd.State{Cd.Code.lit{v}, E, fs}, (gets.refl(kd, Cd.State{Cd.Code.lit{v}, E, fs}), (e, {==})))

# K builds the constant v from its components
def lit.run(v: Cd.Val, +kd: List<&2, Cd.Def>, +E: Cd.Val, +fs: List<&2, Cd.Frame>) -> Ends(kd, Cd.State{Cd.Code.lit{v}, E, fs}, v, fs):
  match v:
    case Cd.Val.tup{+q, +a, +b}:
      +v0 = {Cd.Val.tup{q, a, b} : Cd.Val}
      +f1 = {Cd.Code.push{Cd.Code.pair_b(q), [Cd.Atom.loc{0n}], Cd.Code.lit{b}} : Cd.Code}
      +F1 = {Con{Cd.Frame{f1, Cd.Val.nil{}}, fs} : List<&2, Cd.Frame>}
      +ea = {Cd.Val.con{a, Cd.Val.nil{}} : Cd.Val}
      +F2 = {Con{Cd.Frame{Cd.Code.pair_b(q), ea}, fs} : List<&2, Cd.Frame>}
      +sa = {Cd.State{Cd.Code.lit{a}, Cd.Val.nil{}, F1} : Cd.State}
      +sf = {Cd.State{f1, ea, fs} : Cd.State}
      +sb = {Cd.State{Cd.Code.lit{b}, ea, F2} : Cd.State}
      +sp = {Cd.State{Cd.Code.pair_b(q), Cd.Val.con{a, Cd.Val.con{b, Cd.Val.nil{}}}, fs} : Cd.State}
      ends.step(kd, Cd.State{Cd.Code.lit{v0}, E, fs}, sa, v0, fs, {==},
        ends.then(kd, sa, a, F1, sf, v0, fs, lit.run(a, kd, Cd.Val.nil{}, F1), {==},
          ends.step(kd, sf, sb, v0, fs, {==},
            ends.then(kd, sb, b, F2, sp, v0, fs, lit.run(b, kd, ea, F2), {==}, pair.end(kd, q, a, b, fs)))))
    case Cd.Val.lab{+k}:
      lit.leaf(kd, Cd.Val.lab{k}, E, fs, {==})
    case Cd.Val.rfl{}:
      lit.leaf(kd, Cd.Val.rfl{}, E, fs, {==})
    case Cd.Val.opq{}:
      lit.leaf(kd, Cd.Val.opq{}, E, fs, {==})
    case Cd.Val.fun{+d, +f, +vs}:
      lit.leaf(kd, Cd.Val.fun{d, f, vs}, E, fs, {==})
    case Cd.Val.exp{+f, +vs}:
      lit.leaf(kd, Cd.Val.exp{f, vs}, E, fs, {==})
    case Cd.Val.pap{+k, +d, +vs}:
      lit.leaf(kd, Cd.Val.pap{k, d, vs}, E, fs, {==})
    case Cd.Val.nil{}:
      lit.leaf(kd, Cd.Val.nil{}, E, fs, {==})
    case Cd.Val.con{+a, +b}:
      lit.leaf(kd, Cd.Val.con{a, b}, E, fs, {==})

# Data
# ----

# the step of an eval of the value v
def eval.at(-kd: List<&2, Cd.Def>, -a: Cd.Atom, -E: Cd.Val, -fs: List<&2, Cd.Frame>, -v: Cd.Val, e: R.Is(Cd.Atom.val(kd, E, a), v)) ->
  {Cd.State.step(kd, Cd.State{Cd.Code.eval{a}, E, fs}) == Cd.Step.eval(v, fs) : Cd.Step}:
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, E, a), Some{v}, e) : {Cd.Step.with(_, x => Cd.Step.eval(x, fs)) == Cd.Step.eval(v, fs) : Cd.Step}
  {==}

# a value that is evaluated at once
def eval.leaf(+kd: List<&2, Cd.Def>, +a: Cd.Atom, +E: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +e: R.Is(Cd.Atom.val(kd, E, a), v), h: {Cd.Step.eval(v, fs) == Cd.Step.ret(v, fs) : Cd.Step}) ->
  Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs):
  +s = {Cd.State{Cd.Code.eval{a}, E, fs} : Cd.State}
  (s, (gets.refl(kd, s), (Equal.trans(Cd.Step, Cd.State.step(kd, s), Cd.Step.eval(v, fs), Cd.Step.ret(v, fs), eval.at(kd, a, E, fs, v, e), h),
    (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, E, a), Some{v}, e) : {Some{Nat.add(Sp.Maybe.words(_), Sp.Frames.words(fs))} == Some{R.Hands(v, fs)} : Maybe<&2, Nat>}; {==}))))

# the states on the way of a pair: its second component runs, and its frame waits
def second(+q: Bk.Quan, +a: Cd.Val, +E: Cd.Val, +fs: List<&2, Cd.Frame>) -> Cd.State:
  Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, E, Con{Cd.Frame{Cd.Code.pair_b(q), Cd.Val.con{a, Cd.Val.nil{}}}, fs}}

def first(+q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +fs: List<&2, Cd.Frame>) -> Cd.State:
  Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{a, Cd.Val.nil{}}, Con{Cd.Frame{Cd.Code.pair_a(q), Cd.Val.con{b, Cd.Val.nil{}}}, fs}}

def second.end(+kd: List<&2, Cd.Def>, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +E: Cd.Val, +fs: List<&2, Cd.Frame>, h: Ends(kd, second(q, a, E, fs), b, Con{Cd.Frame{Cd.Code.pair_b(q), Cd.Val.con{a, Cd.Val.nil{}}}, fs})) ->
  Ends(kd, second(q, a, E, fs), Cd.Val.tup{q, a, b}, fs):
  ends.then(kd, second(q, a, E, fs), b, Con{Cd.Frame{Cd.Code.pair_b(q), Cd.Val.con{a, Cd.Val.nil{}}}, fs}, Cd.State{Cd.Code.pair_b(q), Cd.Val.con{a, Cd.Val.con{b, Cd.Val.nil{}}}, fs}, Cd.Val.tup{q, a, b}, fs,
    h, {==}, pair.end(kd, q, a, b, fs))

def first.end(+kd: List<&2, Cd.Def>, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +fs: List<&2, Cd.Frame>, h: Ends(kd, first(q, a, b, fs), a, Con{Cd.Frame{Cd.Code.pair_a(q), Cd.Val.con{b, Cd.Val.nil{}}}, fs}),
  g: Ends(kd, second(q, a, Cd.Val.con{b, Cd.Val.con{a, Cd.Val.nil{}}}, fs), b, Con{Cd.Frame{Cd.Code.pair_b(q), Cd.Val.con{a, Cd.Val.nil{}}}, fs})) ->
  Ends(kd, first(q, a, b, fs), Cd.Val.tup{q, a, b}, fs):
  +ab = {Cd.Val.con{b, Cd.Val.con{a, Cd.Val.nil{}}} : Cd.Val}
  ends.then(kd, first(q, a, b, fs), a, Con{Cd.Frame{Cd.Code.pair_a(q), Cd.Val.con{b, Cd.Val.nil{}}}, fs}, Cd.State{Cd.Code.pair_a(q), ab, fs}, Cd.Val.tup{q, a, b}, fs, h, {==},
    ends.step(kd, Cd.State{Cd.Code.pair_a(q), ab, fs}, second(q, a, ab, fs), Cd.Val.tup{q, a, b}, fs, {==}, second.end(kd, q, a, b, ab, fs, g)))

# K runs the value v, which is Data
def eval.run(v: Cd.Val, +kd: List<&2, Cd.Def>, +a: Cd.Atom, +E: Cd.Val, +fs: List<&2, Cd.Frame>, +h: R.True(Cd.Val.is_data(v)), +e: R.Is(Cd.Atom.val(kd, E, a), v)) ->
  Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, v, fs):
  match v:
    case Cd.Val.lab{+k}:
      eval.leaf(kd, a, E, fs, Cd.Val.lab{k}, e, {==})
    case Cd.Val.rfl{}:
      eval.leaf(kd, a, E, fs, Cd.Val.rfl{}, e, {==})
    case Cd.Val.tup{Bk.Quan.Q0{}, +x, +y}:
      +v0 = {Cd.Val.tup{Bk.Quan.Q0{}, x, y} : Cd.Val}
      +ey = {Cd.Val.con{y, Cd.Val.nil{}} : Cd.Val}
      ends.step(kd, Cd.State{Cd.Code.eval{a}, E, fs}, second(Bk.Quan.Q0{}, x, ey, fs), v0, fs, eval.at(kd, a, E, fs, v0, e),
        second.end(kd, Bk.Quan.Q0{}, x, y, ey, fs, eval.run(y, kd, Cd.Atom.loc{0n}, ey, Con{Cd.Frame{Cd.Code.pair_b(Bk.Quan.Q0{}), Cd.Val.con{x, Cd.Val.nil{}}}, fs}, h, {==})))
    case Cd.Val.tup{Bk.Quan.Q1{}, +x, +y}:
      +q = {Bk.Quan.Q1{} : Bk.Quan}
      +v0 = {Cd.Val.tup{q, x, y} : Cd.Val}
      ends.step(kd, Cd.State{Cd.Code.eval{a}, E, fs}, first(q, x, y, fs), v0, fs, eval.at(kd, a, E, fs, v0, e),
        first.end(kd, q, x, y, fs, eval.run(x, kd, Cd.Atom.loc{0n}, Cd.Val.con{x, Cd.Val.nil{}}, Con{Cd.Frame{Cd.Code.pair_a(q), Cd.Val.con{y, Cd.Val.nil{}}}, fs}, K.and.l(Cd.Val.is_data(x), Cd.Val.is_data(y), h), {==}),
          eval.run(y, kd, Cd.Atom.loc{0n}, Cd.Val.con{y, Cd.Val.con{x, Cd.Val.nil{}}}, Con{Cd.Frame{Cd.Code.pair_b(q), Cd.Val.con{x, Cd.Val.nil{}}}, fs}, K.and.r(Cd.Val.is_data(x), Cd.Val.is_data(y), h), {==})))
    case Cd.Val.tup{Bk.Quan.Q2{}, +x, +y}:
      +q = {Bk.Quan.Q2{} : Bk.Quan}
      +v0 = {Cd.Val.tup{q, x, y} : Cd.Val}
      ends.step(kd, Cd.State{Cd.Code.eval{a}, E, fs}, first(q, x, y, fs), v0, fs, eval.at(kd, a, E, fs, v0, e),
        first.end(kd, q, x, y, fs, eval.run(x, kd, Cd.Atom.loc{0n}, Cd.Val.con{x, Cd.Val.nil{}}, Con{Cd.Frame{Cd.Code.pair_a(q), Cd.Val.con{y, Cd.Val.nil{}}}, fs}, K.and.l(Cd.Val.is_data(x), Cd.Val.is_data(y), h), {==}),
          eval.run(y, kd, Cd.Atom.loc{0n}, Cd.Val.con{y, Cd.Val.con{x, Cd.Val.nil{}}}, Con{Cd.Frame{Cd.Code.pair_b(q), Cd.Val.con{x, Cd.Val.nil{}}}, fs}, K.and.r(Cd.Val.is_data(x), Cd.Val.is_data(y), h), {==})))
    case Cd.Val.opq{}:
      K.ff(Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, Cd.Val.opq{}, fs), h)
    case Cd.Val.fun{+d, +f, +vs}:
      K.ff(Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, Cd.Val.fun{d, f, vs}, fs), h)
    case Cd.Val.exp{+f, +vs}:
      K.ff(Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, Cd.Val.exp{f, vs}, fs), h)
    case Cd.Val.pap{+k, +d, +vs}:
      K.ff(Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, Cd.Val.pap{k, d, vs}, fs), h)
    case Cd.Val.nil{}:
      K.ff(Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, Cd.Val.nil{}, fs), h)
    case Cd.Val.con{+x, +y}:
      K.ff(Ends(kd, Cd.State{Cd.Code.eval{a}, E, fs}, Cd.Val.con{x, y}, fs), h)

# The run at hand
# ---------------

def at.next(x: R.Cx, +n: Nat, +t: Cd.State, e: {R.Cx.at(x, n) == Cd.Step.next{t} : Cd.Step}) -> {R.Cx.at(x, 1n+n) == Cd.State.step(R.Cx.defs(x), t) : Cd.Step}:
  match x:
    case R.Cx{+E, +s0, _, _, _, _}:
      run.next(n, D.Env.defs(E), s0, t, e)

def run.gets(+kd: List<&2, Cd.Def>, +s0: Cd.Step, +n: Nat, +s: Cd.State, +t: Cd.State, e: {Cd.State.run(n, kd, s0) == Cd.Step.next{s} : Cd.Step}, g: Gets(kd, s, t)) ->
  Sigma<&2, &2, Nat, j => {Cd.State.run(Nat.add(n, j), kd, s0) == Cd.Step.next{t} : Cd.Step}>:
  (+j, f) = g
  (j, Equal.trans(Cd.Step, Cd.State.run(Nat.add(n, j), kd, s0), Cd.State.run(j, kd, Cd.State.run(n, kd, s0)), Cd.Step.next{t}, K.run_add(n, j, kd, s0),
    (%Equal.sym(Cd.Step, Cd.State.run(n, kd, s0), Cd.Step.next{s}, e) : {Cd.State.run(j, kd, _) == Cd.Step.next{t} : Cd.Step}; f)))

def at.gets(x: R.Cx, +n: Nat, +s: Cd.State, +t: Cd.State, e: {R.Cx.at(x, n) == Cd.Step.next{s} : Cd.Step}, g: Gets(R.Cx.defs(x), s, t)) ->
  Sigma<&2, &2, Nat, j => {R.Cx.at(x, Nat.add(n, j)) == Cd.Step.next{t} : Cd.Step}>:
  match x:
    case R.Cx{+E, +s0, _, _, _, _}:
      run.gets(D.Env.defs(E), s0, n, s, t, e, g)

# Memory
# ------

def held.later(-x: R.Cx, +n: Nat, -c: Nat, -w: Nat, h: R.Held(x, n, c, w)) -> R.Held(x, 1n+n, c, w):
  match h:
    case (True{}, p):
      (True{}, p)
    case (False{}, (u, ((+m, (t, (l, q))), le))):
      (False{}, (u, ((m, (t, (Ki.lt.up(m, n, l), q))), le)))

def held.less(-x: R.Cx, -n: Nat, +c: Nat, +w: Nat, +w2: Nat, h: R.Held(x, n, c, w), l: Ki.Le(w2, w)) -> R.Held(x, n, c, w2):
  match h:
    case (b, (+u, (a, le))):
      (b, (u, (a, Ki.le.trans(w2, w, Nat.add(c, u), l, le))))

# at most c more, or c + d
def held.more(-x: R.Cx, -n: Nat, +c: Nat, +d: Nat, +w: Nat, h: R.Held(x, n, c, w)) -> R.Held(x, n, Nat.add(d, c), w):
  match h:
    case (b, (+u, (a, le))):
      (b, (u, (a, Ki.le.trans(w, Nat.add(c, u), Nat.add(Nat.add(d, c), u), le, Ki.le.plus(c, Nat.add(d, c), u, u, Ki.le.after(d, c), Ki.le.refl(u))))))

# K holds the words w where a block ends
def held.now(-x: R.Cx, +n: Nat, +t: Cd.State, e: {R.Cx.at(x, n) == Cd.Step.next{t} : Cd.Step}, +w: Nat, m: {Sp.State.words(R.Cx.defs(x), t) == Some{w} : Maybe<&2, Nat>}) -> R.Held(x, 1n+n, 0n, w):
  (False{}, (w, ((n, (t, (Ki.lt.next(n), (e, m)))), Ki.le.refl(w))))

# the start of the run holds something
def ever.none(x: R.Cx) -> R.Ever(x, 0n):
  match x:
    case R.Cx{_, _, +w0, _, _, _}:
      (0n, (True{}, (w0, ({==}, {==}))))

# where a run from the state s ends with the value v: K gives v to the frames fs, and
# it held their words just before
def at.ends(+x: R.Cx, +n: Nat, +s: Cd.State, +v: Cd.Val, +fs: List<&2, Cd.Frame>, e: {R.Cx.at(x, n) == Cd.Step.next{s} : Cd.Step}, h: Ends(R.Cx.defs(x), s, v, fs)) ->
  Sigma<&2, &2, Nat, j => R.P2({R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, fs) : Cd.Step}, R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, fs)))>:
  Ki.sig.use(Cd.State, t => R.P3(Gets(R.Cx.defs(x), s, t), {Cd.State.step(R.Cx.defs(x), t) == Cd.Step.ret(v, fs) : Cd.Step}, {Sp.State.words(R.Cx.defs(x), t) == Some{R.Hands(v, fs)} : Maybe<&2, Nat>}),
    Sigma<&2, &2, Nat, j => R.P2({R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, fs) : Cd.Step}, R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, fs)))>, h,
    t => p => Ki.p3.use(Gets(R.Cx.defs(x), s, t), {Cd.State.step(R.Cx.defs(x), t) == Cd.Step.ret(v, fs) : Cd.Step}, {Sp.State.words(R.Cx.defs(x), t) == Some{R.Hands(v, fs)} : Maybe<&2, Nat>},
      Sigma<&2, &2, Nat, j => R.P2({R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, fs) : Cd.Step}, R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, fs)))>, p,
      g => k => m => Ki.sig.use(Nat, j => {R.Cx.at(x, Nat.add(n, j)) == Cd.Step.next{t} : Cd.Step},
        Sigma<&2, &2, Nat, j => R.P2({R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, fs) : Cd.Step}, R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, fs)))>, at.gets(x, n, s, t, e, g),
        j => f => (j, (Equal.trans(Cd.Step, R.Cx.at(x, 1n+Nat.add(n, j)), Cd.State.step(R.Cx.defs(x), t), Cd.Step.ret(v, fs), at.next(x, Nat.add(n, j), t, f), k),
          held.more(x, 1n+Nat.add(n, j), 0n, 4n, R.Hands(v, fs), held.now(x, Nat.add(n, j), t, f, R.Hands(v, fs), m)))))))

# w2 is at most one word more than w
def held.one(-x: R.Cx, -n: Nat, +c: Nat, +w: Nat, +w2: Nat, h: R.Held(x, n, c, w), l: Ki.Le(w2, 1n+w)) -> R.Held(x, n, 1n+c, w2):
  match h:
    case (b, (+u, (a, le))):
      (b, (u, (a, Ki.le.trans(w2, 1n+w, 1n+Nat.add(c, u), l, le))))
