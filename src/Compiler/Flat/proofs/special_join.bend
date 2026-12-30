# flat: the runtime joins two lists
# =================================
#
# Rt.spill takes the values of a list a one by one, and Rt.unspill puts them before those
# of a list t. All the time there is one cell at most for each value of both lists.

import Base
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_kit.bend as Rk
import ../../Drive/proofs/tab_nat.bend as T

# Lists
# -----

# the values of r, the last one first, then those of t
def rev(r: Fl.Val, t: Fl.Val) -> Fl.Val:
  match r:
    case Fl.Val.con{v, b}:
      rev(b, Fl.Val.con{v, t})
    case _:
      t

# a list of values of terms
def is_list(a: Fl.Val) -> Bool:
  match a:
    case Fl.Val.con{v, b}:
      Bool.and(Fl.Val.is_term(v), is_list(b))
    case Fl.Val.nil{}:
      True{}
    case _:
      False{}

# a cell for each value of a, and its words
def cells(a: Fl.Val) -> Nat:
  match a:
    case Fl.Val.con{v, b}:
      2n+Nat.add(Fs.Val.words(v, False{}), cells(b))
    case _:
      0n

def rev.rev(a: Fl.Val, +r: Fl.Val, +t: Fl.Val) -> {rev(rev(a, r), t) == rev(r, Fl.Val.append(a, t)) : Fl.Val}:
  match a:
    case Fl.Val.con{+v, +b}:
      rev.rev(b, Fl.Val.con{v, r}, t)
    case Fl.Val.lab{+r0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+r0, +r1, +r2}:
      {==}
    case Fl.Val.ctor{+r0, +r1}:
      {==}
    case Fl.Val.nat{+r0}:
      {==}
    case Fl.Val.u32{+r0}:
      {==}
    case Fl.Val.word{+r0, +r1}:
      {==}
    case Fl.Val.odd{+r0}:
      {==}
    case Fl.Val.fun{+r0, +r1}:
      {==}
    case Fl.Val.exp{+r0, +r1}:
      {==}
    case Fl.Val.nil{}:
      {==}

def rev.list(a: Fl.Val, +r: Fl.Val, +h: R.True(is_list(a)), +g: R.True(is_list(r))) -> R.True(is_list(rev(a, r))):
  match a:
    case Fl.Val.con{+v, +b}:
      rev.list(b, Fl.Val.con{v, r}, K.and.r(Fl.Val.is_term(v), is_list(b), h), K.and.i(Fl.Val.is_term(v), is_list(r), K.and.l(Fl.Val.is_term(v), is_list(b), h), g))
    case Fl.Val.nil{}:
      g
    case Fl.Val.lab{+r0}:
      K.ff(R.True(is_list(r)), h)
    case Fl.Val.rfl{}:
      K.ff(R.True(is_list(r)), h)
    case Fl.Val.opq{}:
      K.ff(R.True(is_list(r)), h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff(R.True(is_list(r)), h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff(R.True(is_list(r)), h)
    case Fl.Val.nat{+r0}:
      K.ff(R.True(is_list(r)), h)
    case Fl.Val.u32{+r0}:
      K.ff(R.True(is_list(r)), h)
    case Fl.Val.word{+r0, +r1}:
      K.ff(R.True(is_list(r)), h)
    case Fl.Val.odd{+r0}:
      K.ff(R.True(is_list(r)), h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff(R.True(is_list(r)), h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff(R.True(is_list(r)), h)

def move(+v: Nat, +b: Nat, +r: Nat, +c: Nat) -> {Nat.add(b, Nat.add(2n+Nat.add(v, r), c)) == Nat.add(2n+Nat.add(v, b), Nat.add(r, c)) : Nat}:
  Li.lineq([v, b, r, c], Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, {==})

def rev.cells(a: Fl.Val, +r: Fl.Val, +c: Nat) -> {Nat.add(cells(rev(a, r)), c) == Nat.add(cells(a), Nat.add(cells(r), c)) : Nat}:
  match a:
    case Fl.Val.con{+v, +b}:
      Equal.trans(Nat, Nat.add(cells(rev(b, Fl.Val.con{v, r})), c), Nat.add(cells(b), Nat.add(2n+Nat.add(Fs.Val.words(v, False{}), cells(r)), c)), Nat.add(2n+Nat.add(Fs.Val.words(v, False{}), cells(b)), Nat.add(cells(r), c)),
        rev.cells(b, Fl.Val.con{v, r}, c), move(Fs.Val.words(v, False{}), cells(b), cells(r), c))
    case Fl.Val.lab{+r0}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+r0, +r1, +r2}:
      {==}
    case Fl.Val.ctor{+r0, +r1}:
      {==}
    case Fl.Val.nat{+r0}:
      {==}
    case Fl.Val.u32{+r0}:
      {==}
    case Fl.Val.word{+r0, +r1}:
      {==}
    case Fl.Val.odd{+r0}:
      {==}
    case Fl.Val.fun{+r0, +r1}:
      {==}
    case Fl.Val.exp{+r0, +r1}:
      {==}
    case Fl.Val.nil{}:
      {==}

def list.words(+v: Nat, b: Fl.Val, h: T.Le(Fs.Val.words(b, False{}), cells(b))) -> T.Le(Fs.List.words(b, v, Fs.Val.words(b, False{})), 2n+Nat.add(v, cells(b))):
  match b:
    case Fl.Val.nil{}:
      Li.lin([v], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, {==}, {==})
    case Fl.Val.con{+x, +y}:
      T.le.add(v, v, Fs.Val.words(Fl.Val.con{x, y}, False{}), cells(Fl.Val.con{x, y}), T.le.refl(v), h)
    case Fl.Val.lab{+r0}:
      T.le.add(v, v, Fs.Val.words(Fl.Val.lab{r0}, False{}), cells(Fl.Val.lab{r0}), T.le.refl(v), h)
    case Fl.Val.rfl{}:
      T.le.add(v, v, Fs.Val.words(Fl.Val.rfl{}, False{}), cells(Fl.Val.rfl{}), T.le.refl(v), h)
    case Fl.Val.opq{}:
      T.le.add(v, v, Fs.Val.words(Fl.Val.opq{}, False{}), cells(Fl.Val.opq{}), T.le.refl(v), h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      T.le.add(v, v, Fs.Val.words(Fl.Val.tup{r0, r1, r2}, False{}), cells(Fl.Val.tup{r0, r1, r2}), T.le.refl(v), h)
    case Fl.Val.ctor{+r0, +r1}:
      T.le.add(v, v, Fs.Val.words(Fl.Val.ctor{r0, r1}, False{}), cells(Fl.Val.ctor{r0, r1}), T.le.refl(v), h)
    case Fl.Val.nat{+r0}:
      T.le.add(v, v, Fs.Val.words(Fl.Val.nat{r0}, False{}), cells(Fl.Val.nat{r0}), T.le.refl(v), h)
    case Fl.Val.u32{+r0}:
      T.le.add(v, v, Fs.Val.words(Fl.Val.u32{r0}, False{}), cells(Fl.Val.u32{r0}), T.le.refl(v), h)
    case Fl.Val.word{+r0, +r1}:
      T.le.add(v, v, Fs.Val.words(Fl.Val.word{r0, r1}, False{}), cells(Fl.Val.word{r0, r1}), T.le.refl(v), h)
    case Fl.Val.odd{+r0}:
      T.le.add(v, v, Fs.Val.words(Fl.Val.odd{r0}, False{}), cells(Fl.Val.odd{r0}), T.le.refl(v), h)
    case Fl.Val.fun{+r0, +r1}:
      T.le.add(v, v, Fs.Val.words(Fl.Val.fun{r0, r1}, False{}), cells(Fl.Val.fun{r0, r1}), T.le.refl(v), h)
    case Fl.Val.exp{+r0, +r1}:
      T.le.add(v, v, Fs.Val.words(Fl.Val.exp{r0, r1}, False{}), cells(Fl.Val.exp{r0, r1}), T.le.refl(v), h)

# the words of a list are at most those
def cells.le(a: Fl.Val, +h: R.True(is_list(a))) -> T.Le(Fs.Val.words(a, False{}), cells(a)):
  match a:
    case Fl.Val.con{+v, +b}:
      list.words(Fs.Val.words(v, False{}), b, cells.le(b, K.and.r(Fl.Val.is_term(v), is_list(b), h)))
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{+r0}:
      K.ff(T.Le(Fs.Val.words(Fl.Val.lab{r0}, False{}), cells(Fl.Val.lab{r0})), h)
    case Fl.Val.rfl{}:
      K.ff(T.Le(Fs.Val.words(Fl.Val.rfl{}, False{}), cells(Fl.Val.rfl{})), h)
    case Fl.Val.opq{}:
      K.ff(T.Le(Fs.Val.words(Fl.Val.opq{}, False{}), cells(Fl.Val.opq{})), h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff(T.Le(Fs.Val.words(Fl.Val.tup{r0, r1, r2}, False{}), cells(Fl.Val.tup{r0, r1, r2})), h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff(T.Le(Fs.Val.words(Fl.Val.ctor{r0, r1}, False{}), cells(Fl.Val.ctor{r0, r1})), h)
    case Fl.Val.nat{+r0}:
      K.ff(T.Le(Fs.Val.words(Fl.Val.nat{r0}, False{}), cells(Fl.Val.nat{r0})), h)
    case Fl.Val.u32{+r0}:
      K.ff(T.Le(Fs.Val.words(Fl.Val.u32{r0}, False{}), cells(Fl.Val.u32{r0})), h)
    case Fl.Val.word{+r0, +r1}:
      K.ff(T.Le(Fs.Val.words(Fl.Val.word{r0, r1}, False{}), cells(Fl.Val.word{r0, r1})), h)
    case Fl.Val.odd{+r0}:
      K.ff(T.Le(Fs.Val.words(Fl.Val.odd{r0}, False{}), cells(Fl.Val.odd{r0})), h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff(T.Le(Fs.Val.words(Fl.Val.fun{r0, r1}, False{}), cells(Fl.Val.fun{r0, r1})), h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff(T.Le(Fs.Val.words(Fl.Val.exp{r0, r1}, False{}), cells(Fl.Val.exp{r0, r1})), h)

# Blocks
# ------

def Spill() -> Fl.Code:
  Fl.Code.more{Fl.Atom.loc{0n}, Fl.Code.open{Fl.Atom.loc{0n}, Fl.Code.op{Fl.Op.con{Fl.Atom.loc{3n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{4n}, Fl.Atom.loc{5n}, Fl.Atom.loc{2n}]}}},
    Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{1n}, Fl.Atom.loc{2n}]}}

def Unspill() -> Fl.Code:
  Fl.Code.more{Fl.Atom.loc{0n}, Fl.Code.open{Fl.Atom.loc{0n}, Fl.Code.op{Fl.Op.con{Fl.Atom.loc{2n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{3n}, Fl.Atom.loc{4n}]}}}, Fl.Code.ret{Fl.Atom.loc{1n}}}

# each program has them
def spill.found(p: Fs.Prog) -> {Fl.Block.find(Fs.Prog.blocks(p), Fl.Rt.spill()) == Some{Fl.Block{Fl.Rt.spill(), Fl.Way.run{}, 3n, Spill()}} : Maybe<&2, Fl.Block>}:
  match p:
    case Fs.Prog{_, _}:
      {==}

def unspill.found(p: Fs.Prog) -> {Fl.Block.find(Fs.Prog.blocks(p), Fl.Rt.unspill()) == Some{Fl.Block{Fl.Rt.unspill(), Fl.Way.run{}, 2n, Unspill()}} : Maybe<&2, Fl.Block>}:
  match p:
    case Fs.Prog{_, _}:
      {==}

def two(a: Fl.Val, b: Fl.Val) -> Fl.Val:
  Fl.Val.con{a, Fl.Val.con{b, Fl.Val.nil{}}}

def spill.at(a: Fl.Val, r: Fl.Val, t: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Spill(), Fl.Val.con{a, two(r, t)}, fs}

def unspill.at(r: Fl.Val, t: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Unspill(), two(r, t), fs}

# the end: the list t goes to the frames
def joined.at(t: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Fl.Code.ret{Fl.Atom.loc{1n}}, two(Fl.Val.nil{}, t), fs}

def three.le(+a: Nat, +b: Nat, +c: Nat, +a2: Nat, +b2: Nat, +c2: Nat, +f: Nat, h: T.Le(a, a2), g: T.Le(b, b2), k: T.Le(c, c2)) -> T.Le(Nat.add(Nat.add(a, Nat.add(b, Nat.add(c, 0n))), f), Nat.add(a2, Nat.add(b2, Nat.add(c2, f)))):
  Li.lin([a, b, c, a2, b2, c2, f], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}}, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}}}, {==}, (h, (g, (k, {==}))))

def two.le(+a: Nat, +b: Nat, +a2: Nat, +b2: Nat, +f: Nat, h: T.Le(a, a2), g: T.Le(b, b2)) -> T.Le(Nat.add(Nat.add(a, Nat.add(b, 0n)), f), Nat.add(a2, Nat.add(b2, f))):
  Li.lin([a, b, a2, b2, f], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, {==}, (h, (g, {==})))

# Rounds
# ------

# one value goes from the first list to the second one
def spill.one(+p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +b: Fl.Val, +r: Fl.Val, +t: Fl.Val, +hv: R.True(Fl.Val.is_term(v)), w: R.Ever(x, Nat.add(Nat.add(Fs.Val.words(b, False{}), Nat.add(Fs.Val.words(Fl.Val.con{v, r}, False{}), Nat.add(Fs.Val.words(t, False{}), 0n))), Fs.Frames.words(fs))), k: N.Runs(p, x, n, q, spill.at(b, Fl.Val.con{v, r}, t, fs))) -> N.Runs(p, x, n, q, spill.at(Fl.Val.con{v, b}, r, t, fs)):
  Rk.step(p, x, n, q, spill.at(Fl.Val.con{v, b}, r, t, fs), Fl.State{Fl.Code.open{Fl.Atom.loc{0n}, Fl.Code.op{Fl.Op.con{Fl.Atom.loc{3n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{4n}, Fl.Atom.loc{5n}, Fl.Atom.loc{2n}]}}}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{r, Fl.Val.con{t, Fl.Val.nil{}}}}, fs}, {==}, Rk.ever.zero(x),
    Rk.step(p, x, n, q, Fl.State{Fl.Code.open{Fl.Atom.loc{0n}, Fl.Code.op{Fl.Op.con{Fl.Atom.loc{3n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{4n}, Fl.Atom.loc{5n}, Fl.Atom.loc{2n}]}}}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{r, Fl.Val.con{t, Fl.Val.nil{}}}}, fs}, Fl.State{Fl.Code.op{Fl.Op.con{Fl.Atom.loc{3n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{4n}, Fl.Atom.loc{5n}, Fl.Atom.loc{2n}]}}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{r, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.nil{}}}}}}, fs}, {==}, Rk.ever.zero(x),
      Rk.step(p, x, n, q, Fl.State{Fl.Code.op{Fl.Op.con{Fl.Atom.loc{3n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{4n}, Fl.Atom.loc{5n}, Fl.Atom.loc{2n}]}}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{r, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.nil{}}}}}}, fs}, Fl.State{Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{4n}, Fl.Atom.loc{5n}, Fl.Atom.loc{2n}]}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{r, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.con{Fl.Val.con{v, r}, Fl.Val.nil{}}}}}}}, fs}, (%Equal.sym(Bool, Fl.Val.is_term(v), True{}, hv) : {Fl.State.step.if(_, Fs.Prog.blocks(p), Fl.State{Fl.Code.op{Fl.Op.con{Fl.Atom.loc{3n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{4n}, Fl.Atom.loc{5n}, Fl.Atom.loc{2n}]}}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{r, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.nil{}}}}}}, fs}) == Fl.Step.next{Fl.State{Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{4n}, Fl.Atom.loc{5n}, Fl.Atom.loc{2n}]}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{r, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.con{Fl.Val.con{v, r}, Fl.Val.nil{}}}}}}}, fs}} : Fl.Step}; {==}), Rk.ever.zero(x),
        Rk.step(p, x, n, q, Fl.State{Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{4n}, Fl.Atom.loc{5n}, Fl.Atom.loc{2n}]}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{r, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.con{Fl.Val.con{v, r}, Fl.Val.nil{}}}}}}}, fs}, spill.at(b, Fl.Val.con{v, r}, t, fs), (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p), Fl.Rt.spill()), Some{Fl.Block{Fl.Rt.spill(), Fl.Way.run{}, 3n, Spill()}}, spill.found(p)) : {Fl.Step.enter(_, Fl.Way.run{}, Fl.Val.con{b, two(Fl.Val.con{v, r}, t)}, fs) == Fl.Step.next{spill.at(b, Fl.Val.con{v, r}, t, fs)} : Fl.Step}; {==}), w, k))))

# and back from the first list to t
def unspill.one(+p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +b: Fl.Val, +t: Fl.Val, +hv: R.True(Fl.Val.is_term(v)), w: R.Ever(x, Nat.add(Nat.add(Fs.Val.words(b, False{}), Nat.add(Fs.Val.words(Fl.Val.con{v, t}, False{}), 0n)), Fs.Frames.words(fs))), k: N.Runs(p, x, n, q, unspill.at(b, Fl.Val.con{v, t}, fs))) -> N.Runs(p, x, n, q, unspill.at(Fl.Val.con{v, b}, t, fs)):
  Rk.step(p, x, n, q, unspill.at(Fl.Val.con{v, b}, t, fs), Fl.State{Fl.Code.open{Fl.Atom.loc{0n}, Fl.Code.op{Fl.Op.con{Fl.Atom.loc{2n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{3n}, Fl.Atom.loc{4n}]}}}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{t, Fl.Val.nil{}}}, fs}, {==}, Rk.ever.zero(x),
    Rk.step(p, x, n, q, Fl.State{Fl.Code.open{Fl.Atom.loc{0n}, Fl.Code.op{Fl.Op.con{Fl.Atom.loc{2n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{3n}, Fl.Atom.loc{4n}]}}}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{t, Fl.Val.nil{}}}, fs}, Fl.State{Fl.Code.op{Fl.Op.con{Fl.Atom.loc{2n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{3n}, Fl.Atom.loc{4n}]}}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.nil{}}}}}, fs}, {==}, Rk.ever.zero(x),
      Rk.step(p, x, n, q, Fl.State{Fl.Code.op{Fl.Op.con{Fl.Atom.loc{2n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{3n}, Fl.Atom.loc{4n}]}}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.nil{}}}}}, fs}, Fl.State{Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{3n}, Fl.Atom.loc{4n}]}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.con{Fl.Val.con{v, t}, Fl.Val.nil{}}}}}}, fs}, (%Equal.sym(Bool, Fl.Val.is_term(v), True{}, hv) : {Fl.State.step.if(_, Fs.Prog.blocks(p), Fl.State{Fl.Code.op{Fl.Op.con{Fl.Atom.loc{2n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{3n}, Fl.Atom.loc{4n}]}}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.nil{}}}}}, fs}) == Fl.Step.next{Fl.State{Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{3n}, Fl.Atom.loc{4n}]}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.con{Fl.Val.con{v, t}, Fl.Val.nil{}}}}}}, fs}} : Fl.Step}; {==}), Rk.ever.zero(x),
        Rk.step(p, x, n, q, Fl.State{Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{3n}, Fl.Atom.loc{4n}]}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.con{Fl.Val.con{v, t}, Fl.Val.nil{}}}}}}, fs}, unspill.at(b, Fl.Val.con{v, t}, fs), (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p), Fl.Rt.unspill()), Some{Fl.Block{Fl.Rt.unspill(), Fl.Way.run{}, 2n, Unspill()}}, unspill.found(p)) : {Fl.Step.enter(_, Fl.Way.run{}, two(b, Fl.Val.con{v, t}), fs) == Fl.Step.next{unspill.at(b, Fl.Val.con{v, t}, fs)} : Fl.Step}; {==}), w, k))))

# the first list is empty: Rt.unspill starts
def spill.end(+p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +r: Fl.Val, +t: Fl.Val, w: R.Ever(x, Nat.add(Nat.add(Fs.Val.words(r, False{}), Nat.add(Fs.Val.words(t, False{}), 0n)), Fs.Frames.words(fs))), k: N.Runs(p, x, n, q, unspill.at(r, t, fs))) -> N.Runs(p, x, n, q, spill.at(Fl.Val.nil{}, r, t, fs)):
  Rk.step(p, x, n, q, spill.at(Fl.Val.nil{}, r, t, fs), Fl.State{Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{1n}, Fl.Atom.loc{2n}]}, Fl.Val.con{Fl.Val.nil{}, Fl.Val.con{r, Fl.Val.con{t, Fl.Val.nil{}}}}, fs}, {==}, Rk.ever.zero(x),
    Rk.step(p, x, n, q, Fl.State{Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{1n}, Fl.Atom.loc{2n}]}, Fl.Val.con{Fl.Val.nil{}, Fl.Val.con{r, Fl.Val.con{t, Fl.Val.nil{}}}}, fs}, unspill.at(r, t, fs), (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p), Fl.Rt.unspill()), Some{Fl.Block{Fl.Rt.unspill(), Fl.Way.run{}, 2n, Unspill()}}, unspill.found(p)) : {Fl.Step.enter(_, Fl.Way.run{}, two(r, t), fs) == Fl.Step.next{unspill.at(r, t, fs)} : Fl.Step}; {==}), w, k))

# All rounds
# ----------

def spill.runs(a: Fl.Val, +p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +r: Fl.Val, +t: Fl.Val, +h: R.True(is_list(a)), +hr: R.True(is_list(r)), +ht: R.True(is_list(t)), +w: R.Ever(x, Nat.add(cells(a), Nat.add(cells(r), Nat.add(cells(t), Fs.Frames.words(fs))))), k: N.Runs(p, x, n, q, spill.at(Fl.Val.nil{}, rev(a, r), t, fs))) -> N.Runs(p, x, n, q, spill.at(a, r, t, fs)):
  match a:
    case Fl.Val.con{+v, +b}:
      +hv = K.and.l(Fl.Val.is_term(v), is_list(b), h)
      +hb = K.and.r(Fl.Val.is_term(v), is_list(b), h)
      +hr2 = {K.and.i(Fl.Val.is_term(v), is_list(r), hv, hr) : R.True(is_list(Fl.Val.con{v, r}))}
      +w2 = {(%Equal.sym(Nat, Nat.add(cells(b), Nat.add(cells(Fl.Val.con{v, r}), Nat.add(cells(t), Fs.Frames.words(fs)))), Nat.add(cells(Fl.Val.con{v, b}), Nat.add(cells(r), Nat.add(cells(t), Fs.Frames.words(fs)))), move(Fs.Val.words(v, False{}), cells(b), cells(r), Nat.add(cells(t), Fs.Frames.words(fs)))) : R.Ever(x, _); w) : R.Ever(x, Nat.add(cells(b), Nat.add(cells(Fl.Val.con{v, r}), Nat.add(cells(t), Fs.Frames.words(fs)))))}
      spill.one(p, x, n, q, fs, v, b, r, t, hv, Rk.ever.le(x, Nat.add(Nat.add(Fs.Val.words(b, False{}), Nat.add(Fs.Val.words(Fl.Val.con{v, r}, False{}), Nat.add(Fs.Val.words(t, False{}), 0n))), Fs.Frames.words(fs)), Nat.add(cells(b), Nat.add(cells(Fl.Val.con{v, r}), Nat.add(cells(t), Fs.Frames.words(fs)))), three.le(Fs.Val.words(b, False{}), Fs.Val.words(Fl.Val.con{v, r}, False{}), Fs.Val.words(t, False{}), cells(b), cells(Fl.Val.con{v, r}), cells(t), Fs.Frames.words(fs), cells.le(b, hb), cells.le(Fl.Val.con{v, r}, hr2), cells.le(t, ht)), w2),
        spill.runs(b, p, x, n, q, fs, Fl.Val.con{v, r}, t, hb, hr2, ht, w2, k))
    case Fl.Val.nil{}:
      k
    case Fl.Val.lab{+r0}:
      K.ff(N.Runs(p, x, n, q, spill.at(Fl.Val.lab{r0}, r, t, fs)), h)
    case Fl.Val.rfl{}:
      K.ff(N.Runs(p, x, n, q, spill.at(Fl.Val.rfl{}, r, t, fs)), h)
    case Fl.Val.opq{}:
      K.ff(N.Runs(p, x, n, q, spill.at(Fl.Val.opq{}, r, t, fs)), h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff(N.Runs(p, x, n, q, spill.at(Fl.Val.tup{r0, r1, r2}, r, t, fs)), h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff(N.Runs(p, x, n, q, spill.at(Fl.Val.ctor{r0, r1}, r, t, fs)), h)
    case Fl.Val.nat{+r0}:
      K.ff(N.Runs(p, x, n, q, spill.at(Fl.Val.nat{r0}, r, t, fs)), h)
    case Fl.Val.u32{+r0}:
      K.ff(N.Runs(p, x, n, q, spill.at(Fl.Val.u32{r0}, r, t, fs)), h)
    case Fl.Val.word{+r0, +r1}:
      K.ff(N.Runs(p, x, n, q, spill.at(Fl.Val.word{r0, r1}, r, t, fs)), h)
    case Fl.Val.odd{+r0}:
      K.ff(N.Runs(p, x, n, q, spill.at(Fl.Val.odd{r0}, r, t, fs)), h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff(N.Runs(p, x, n, q, spill.at(Fl.Val.fun{r0, r1}, r, t, fs)), h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff(N.Runs(p, x, n, q, spill.at(Fl.Val.exp{r0, r1}, r, t, fs)), h)

def unspill.runs(r: Fl.Val, +p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +t: Fl.Val, +h: R.True(is_list(r)), +ht: R.True(is_list(t)), +w: R.Ever(x, Nat.add(cells(r), Nat.add(cells(t), Fs.Frames.words(fs)))), k: N.Runs(p, x, n, q, joined.at(rev(r, t), fs))) -> N.Runs(p, x, n, q, unspill.at(r, t, fs)):
  match r:
    case Fl.Val.con{+v, +b}:
      +hv = K.and.l(Fl.Val.is_term(v), is_list(b), h)
      +hb = K.and.r(Fl.Val.is_term(v), is_list(b), h)
      +ht2 = {K.and.i(Fl.Val.is_term(v), is_list(t), hv, ht) : R.True(is_list(Fl.Val.con{v, t}))}
      +w2 = {(%Equal.sym(Nat, Nat.add(cells(b), Nat.add(cells(Fl.Val.con{v, t}), Fs.Frames.words(fs))), Nat.add(cells(Fl.Val.con{v, b}), Nat.add(cells(t), Fs.Frames.words(fs))), move(Fs.Val.words(v, False{}), cells(b), cells(t), Fs.Frames.words(fs))) : R.Ever(x, _); w) : R.Ever(x, Nat.add(cells(b), Nat.add(cells(Fl.Val.con{v, t}), Fs.Frames.words(fs))))}
      unspill.one(p, x, n, q, fs, v, b, t, hv, Rk.ever.le(x, Nat.add(Nat.add(Fs.Val.words(b, False{}), Nat.add(Fs.Val.words(Fl.Val.con{v, t}, False{}), 0n)), Fs.Frames.words(fs)), Nat.add(cells(b), Nat.add(cells(Fl.Val.con{v, t}), Fs.Frames.words(fs))), two.le(Fs.Val.words(b, False{}), Fs.Val.words(Fl.Val.con{v, t}, False{}), cells(b), cells(Fl.Val.con{v, t}), Fs.Frames.words(fs), cells.le(b, hb), cells.le(Fl.Val.con{v, t}, ht2)), w2),
        unspill.runs(b, p, x, n, q, fs, Fl.Val.con{v, t}, hb, ht2, w2, k))
    case Fl.Val.nil{}:
      Rk.step(p, x, n, q, unspill.at(Fl.Val.nil{}, t, fs), joined.at(t, fs), {==}, Rk.ever.zero(x), k)
    case Fl.Val.lab{+r0}:
      K.ff(N.Runs(p, x, n, q, unspill.at(Fl.Val.lab{r0}, t, fs)), h)
    case Fl.Val.rfl{}:
      K.ff(N.Runs(p, x, n, q, unspill.at(Fl.Val.rfl{}, t, fs)), h)
    case Fl.Val.opq{}:
      K.ff(N.Runs(p, x, n, q, unspill.at(Fl.Val.opq{}, t, fs)), h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K.ff(N.Runs(p, x, n, q, unspill.at(Fl.Val.tup{r0, r1, r2}, t, fs)), h)
    case Fl.Val.ctor{+r0, +r1}:
      K.ff(N.Runs(p, x, n, q, unspill.at(Fl.Val.ctor{r0, r1}, t, fs)), h)
    case Fl.Val.nat{+r0}:
      K.ff(N.Runs(p, x, n, q, unspill.at(Fl.Val.nat{r0}, t, fs)), h)
    case Fl.Val.u32{+r0}:
      K.ff(N.Runs(p, x, n, q, unspill.at(Fl.Val.u32{r0}, t, fs)), h)
    case Fl.Val.word{+r0, +r1}:
      K.ff(N.Runs(p, x, n, q, unspill.at(Fl.Val.word{r0, r1}, t, fs)), h)
    case Fl.Val.odd{+r0}:
      K.ff(N.Runs(p, x, n, q, unspill.at(Fl.Val.odd{r0}, t, fs)), h)
    case Fl.Val.fun{+r0, +r1}:
      K.ff(N.Runs(p, x, n, q, unspill.at(Fl.Val.fun{r0, r1}, t, fs)), h)
    case Fl.Val.exp{+r0, +r1}:
      K.ff(N.Runs(p, x, n, q, unspill.at(Fl.Val.exp{r0, r1}, t, fs)), h)

# LEMMA: from Rt.spill on, the lists a and t come to the frames as one list. K held a cell
# for each of their values, and the frames
def join.runs(+a: Fl.Val, +p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +t: Fl.Val, +h: R.True(is_list(a)), +ht: R.True(is_list(t)), +w: R.Ever(x, Nat.add(cells(a), Nat.add(cells(t), Fs.Frames.words(fs)))), k: N.Runs(p, x, n, q, joined.at(Fl.Val.append(a, t), fs))) -> N.Runs(p, x, n, q, spill.at(a, Fl.Val.nil{}, t, fs)):
  +r = rev(a, Fl.Val.nil{})
  +hr = {rev.list(a, Fl.Val.nil{}, h, {==}) : R.True(is_list(r))}
  +w2 = {(%Equal.sym(Nat, Nat.add(cells(r), Nat.add(cells(t), Fs.Frames.words(fs))), Nat.add(cells(a), Nat.add(cells(t), Fs.Frames.words(fs))), rev.cells(a, Fl.Val.nil{}, Nat.add(cells(t), Fs.Frames.words(fs)))) : R.Ever(x, _); w) : R.Ever(x, Nat.add(cells(r), Nat.add(cells(t), Fs.Frames.words(fs))))}
  spill.runs(a, p, x, n, q, fs, Fl.Val.nil{}, t, h, {==}, ht, w,
    spill.end(p, x, n, q, fs, r, t, Rk.ever.le(x, Nat.add(Nat.add(Fs.Val.words(r, False{}), Nat.add(Fs.Val.words(t, False{}), 0n)), Fs.Frames.words(fs)), Nat.add(cells(r), Nat.add(cells(t), Fs.Frames.words(fs))), two.le(Fs.Val.words(r, False{}), Fs.Val.words(t, False{}), cells(r), cells(t), Fs.Frames.words(fs), cells.le(r, hr), cells.le(t, ht)), w2),
      unspill.runs(r, p, x, n, q, fs, t, hr, ht, w2, (%Equal.sym(Fl.Val, rev(r, t), Fl.Val.append(a, t), rev.rev(a, Fl.Val.nil{}, t)) : N.Runs(p, x, n, q, joined.at(_, fs)); k))))
