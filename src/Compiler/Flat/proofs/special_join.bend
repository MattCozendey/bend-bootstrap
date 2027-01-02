# flat: the runtime joins two lists
# =================================
#
# Rt.spill takes the values of a list a one by one, and Rt.unspill puts them before those
# of a list t. All the time there is one cell at most for each value of both lists.

import Base
import ../../../Shared/proofs/lin.bend as L
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_kit.bend as Rk
import ../../Drive/proofs/tab_nat.bend as T
import ../../../Shared/proofs/kit.bend as K1
import ../../Select/proofs/terms.bend as Te

# Lists
# -----

# the values of r, the last one first, then those of t
def op.loc() -> Fl.Code:
  Fl.Code.op{Fl.Op.con{Fl.Atom.loc{2n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{3n}, Fl.Atom.loc{4n}]}}

def op.con() -> Fl.Code:
  Fl.Code.op{Fl.Op.con{Fl.Atom.loc{3n}, Fl.Atom.loc{1n}}, Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{4n}, Fl.Atom.loc{5n}, Fl.Atom.loc{2n}]}}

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

def le.words(-b: Fl.Val) -> Data:
  T.Le(Fs.Val.words(b, False{}), cells(b))


def sum.words(+v: Nat, +b: Fl.Val, h: L.Le(Fs.Val.words(b, False{}), cells(b))) -> L.Le(Nat.add(v, ( Fs.Val.words(b, False{}))), Nat.add(( v), ( cells(b)))):
  L.le.sum(v, v, Fs.Val.words(b, False{}), cells(b), K1.le.refl(v), h)


def rev.rev(a: Fl.Val, +r: Fl.Val, +t: Fl.Val) -> {rev(rev(a, r), t) == rev(r, Fl.Val.append(a, t)) : Fl.Val}:
  match a:
    case Fl.Val.con{+v, +b}:
      rev.rev(b, Fl.Val.con{v, r}, t)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def rev.list(a: Fl.Val, +r: Fl.Val, +h: K1.Yes(is_list(a)), +g: K1.Yes(is_list(r))) -> K1.Yes(is_list(rev(a, r))):
  match a:
    case Fl.Val.con{+v, +b}:
      rev.list(b, Fl.Val.con{v, r}, K1.and.r(Fl.Val.is_term(v), is_list(b), h), K1.and.i(Fl.Val.is_term(v), is_list(r), K1.and.l(Fl.Val.is_term(v), is_list(b), h), g))
    case Fl.Val.nil{}:
      g
    case Fl.Val.lab{_}:
      K1.ff(K1.Yes(is_list(r)), h)
    case Fl.Val.rfl{}:
      K1.ff(K1.Yes(is_list(r)), h)
    case Fl.Val.opq{}:
      K1.ff(K1.Yes(is_list(r)), h)
    case Fl.Val.tup{_, _, _}:
      K1.ff(K1.Yes(is_list(r)), h)
    case Fl.Val.ctor{_, _}:
      K1.ff(K1.Yes(is_list(r)), h)
    case Fl.Val.nat{_}:
      K1.ff(K1.Yes(is_list(r)), h)
    case Fl.Val.u32{_}:
      K1.ff(K1.Yes(is_list(r)), h)
    case Fl.Val.word{_, _}:
      K1.ff(K1.Yes(is_list(r)), h)
    case Fl.Val.odd{_}:
      K1.ff(K1.Yes(is_list(r)), h)
    case Fl.Val.fun{_, _}:
      K1.ff(K1.Yes(is_list(r)), h)
    case Fl.Val.exp{_, _}:
      K1.ff(K1.Yes(is_list(r)), h)

def move(+v: Nat, +b: Nat, +r: Nat, +c: Nat) -> {Nat.add(b, Nat.add(2n+Nat.add(v, r), c)) == Nat.add(2n+Nat.add(v, b), Nat.add(r, c)) : Nat}:
  L.eq([v, b, r, c], [], L.P{L.V{1n}, L.P{L.P{L.C{2n}, L.P{L.V{0n}, L.V{2n}}}, L.V{3n}}}, L.P{L.p.C2(), L.P{L.V{2n}, L.V{3n}}}, {==})

def rev.cells(a: Fl.Val, +r: Fl.Val, +c: Nat) -> {Nat.add(cells(rev(a, r)), c) == Nat.add(cells(a), Nat.add(cells(r), c)) : Nat}:
  match a:
    case Fl.Val.con{+v, +b}:
      %move(Fs.Val.words(v, False{}), cells(b), cells(r), c) : {Nat.add(cells(rev(b, Fl.Val.con{v, r})), c) == _ : Nat}
      rev.cells(b, Fl.Val.con{v, r}, c)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def list.words(+v: Nat, b: Fl.Val, h: le.words(b)) -> T.Le(Fs.List.words(b, v, Fs.Val.words(b, False{})), 2n+Nat.add(v, cells(b))):
  match b:
    case Fl.Val.nil{}:
      L.le([v], Nil{}, L.V{0n}, L.P{L.C{2n}, L.P{L.V{0n}, L.C{0n}}}, {==})
    case Fl.Val.con{+x, +y}:
      sum.words(v, b, h)
    case Fl.Val.lab{+r0}:
      sum.words(v, b, h)
    case Fl.Val.rfl{}:
      sum.words(v, b, h)
    case Fl.Val.opq{}:
      sum.words(v, b, h)
    case Fl.Val.tup{+r0, +r1, +r2}:
      sum.words(v, b, h)
    case Fl.Val.ctor{+r0, +r1}:
      sum.words(v, b, h)
    case Fl.Val.nat{+r0}:
      sum.words(v, b, h)
    case Fl.Val.u32{+r0}:
      sum.words(v, b, h)
    case Fl.Val.word{+r0, +r1}:
      sum.words(v, b, h)
    case Fl.Val.odd{+r0}:
      sum.words(v, b, h)
    case Fl.Val.fun{+r0, +r1}:
      sum.words(v, b, h)
    case Fl.Val.exp{+r0, +r1}:
      sum.words(v, b, h)

# the words of a list are at most those
def cells.le(a: Fl.Val, +h: K1.Yes(is_list(a))) -> le.words(a):
  match a:
    case Fl.Val.con{+v, +b}:
      list.words(Fs.Val.words(v, False{}), b, cells.le(b, K1.and.r(Fl.Val.is_term(v), is_list(b), h)))
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{_}:
      K1.ff(le.words(a), h)
    case Fl.Val.rfl{}:
      K1.ff(le.words(a), h)
    case Fl.Val.opq{}:
      K1.ff(le.words(a), h)
    case Fl.Val.tup{_, _, _}:
      K1.ff(le.words(a), h)
    case Fl.Val.ctor{_, _}:
      K1.ff(le.words(a), h)
    case Fl.Val.nat{_}:
      K1.ff(le.words(a), h)
    case Fl.Val.u32{_}:
      K1.ff(le.words(a), h)
    case Fl.Val.word{_, _}:
      K1.ff(le.words(a), h)
    case Fl.Val.odd{_}:
      K1.ff(le.words(a), h)
    case Fl.Val.fun{_, _}:
      K1.ff(le.words(a), h)
    case Fl.Val.exp{_, _}:
      K1.ff(le.words(a), h)

# Blocks
# ------

def Spill() -> Fl.Code:
  Fl.Code.more{Fl.Atom.loc{0n}, Fl.Code.open{Fl.Atom.loc{0n}, op.con()},
    Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{1n}, Fl.Atom.loc{2n}]}}

def Unspill() -> Fl.Code:
  Fl.Code.more{Fl.Atom.loc{0n}, Fl.Code.open{Fl.Atom.loc{0n}, op.loc()}, Fl.Code.ret{Fl.Atom.loc{1n}}}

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
  Te.con.con(a, b)

def spill.at(a: Fl.Val, r: Fl.Val, t: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Spill(), Fl.Val.con{a, two(r, t)}, fs}

def unspill.at(r: Fl.Val, t: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Unspill(), two(r, t), fs}

# the end: the list t goes to the frames
def joined.at(t: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.State:
  Fl.State{Fl.Code.ret{Fl.Atom.loc{1n}}, two(Fl.Val.nil{}, t), fs}

def two.le(+a: Nat, +b: Nat, +a2: Nat, +b2: Nat, +f: Nat, h: T.Le(a, a2), g: T.Le(b, b2)) -> T.Le(Nat.add(Nat.add(a, Nat.add(b, 0n)), f), Nat.add(a2, Nat.add(b2, f))):
  L.le([a, b, a2, b2, f], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{3n}}], L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.C{0n}}}, L.V{4n}}, L.p.V6(), (h, (g, {==})))

# All rounds
# ----------

def spill.runs(a: Fl.Val, +p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +r: Fl.Val, +t: Fl.Val, +h: K1.Yes(is_list(a)), +hr: K1.Yes(is_list(r)), +ht: K1.Yes(is_list(t)), +w: R.Ever(x, Nat.add(cells(a), Nat.add(cells(r), Nat.add(cells(t), Fs.Frames.words(fs))))), k: N.Runs(p, x, n, q, spill.at(Fl.Val.nil{}, rev(a, r), t, fs))) -> N.Runs(p, x, n, q, spill.at(a, r, t, fs)):
  match a:
    case Fl.Val.con{+v, +b}:
      +t5 = Fl.Val.is_term(v)
      +t4: Fl.State = Fl.State{Fl.Code.open{Fl.Atom.loc{0n}, op.con()}, Fl.Val.con{Fl.Val.con{v, b}, Te.con.con(r, t)}, fs}
      +t3: Fl.Val = Fl.Val.con{v, r}
      +t2: Fl.State = Fl.State{op.con(), Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{r, Fl.Val.con{t, Te.con.con(v, b)}}}, fs}
      +t1: Fl.State = Fl.State{Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{4n}, Fl.Atom.loc{5n}, Fl.Atom.loc{2n}]}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{r, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.con{t3, Fl.Val.nil{}}}}}}}, fs}
      +hv = K1.and.l(t5, is_list(b), h)
      +hb = K1.and.r(t5, is_list(b), h)
      +hr2 = {K1.and.i(t5, is_list(r), hv, hr) : K1.Yes(is_list(t3))}
      +w2 = {(%Equal.sym(Nat, Nat.add(cells(b), Nat.add(cells(t3), Nat.add(cells(t), Fs.Frames.words(fs)))), Nat.add(cells(a), Nat.add(cells(r), Nat.add(cells(t), Fs.Frames.words(fs)))), move(Fs.Val.words(v, False{}), cells(b), cells(r), Nat.add(cells(t), Fs.Frames.words(fs)))) : R.Ever(x, _); w) : R.Ever(x, Nat.add(cells(b), Nat.add(cells(t3), Nat.add(cells(t), Fs.Frames.words(fs)))))}
      Rk.step(p, x, n, q, spill.at(Fl.Val.con{v, b}, r, t, fs), t4, {==}, Rk.ever.zero(x), Rk.step(p, x, n, q, t4, t2, {==}, Rk.ever.zero(x), Rk.step(p, x, n, q, t2, t1, (%Equal.sym(Bool, t5, True{}, hv) : {Fl.State.step.if(_, Fs.Prog.blocks(p), t2) == Fl.Step.next{t1} : Fl.Step}; {==}), Rk.ever.zero(x), Rk.step(p, x, n, q, t1, spill.at(b, t3, t, fs), (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p), Fl.Rt.spill()), Some{Fl.Block{Fl.Rt.spill(), Fl.Way.run{}, 3n, Spill()}}, spill.found(p)) : {Fl.Step.enter(_, Fl.Way.run{}, Fl.Val.con{b, two(t3, t)}, fs) == Fl.Step.next{spill.at(b, t3, t, fs)} : Fl.Step}; {==}), Rk.ever.le(x, Nat.add(Nat.add(Fs.Val.words(b, False{}), Nat.add(Fs.Val.words(t3, False{}), Nat.add(Fs.Val.words(t, False{}), 0n))), Fs.Frames.words(fs)), Nat.add(cells(b), Nat.add(cells(t3), Nat.add(cells(t), Fs.Frames.words(fs)))), L.le([Fs.Val.words(b, False{}), Fs.Val.words(t3, False{}), Fs.Val.words(t, False{}), cells(b), cells(t3), cells(t), Fs.Frames.words(fs)], [L.F{L.V{0n}, L.V{3n}}, L.F{L.V{1n}, L.V{4n}}, L.F{L.V{2n}, L.V{5n}}], L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.C{0n}}}}, L.V{6n}}, L.P{L.V{3n}, L.p.V5()}, (cells.le(b, hb), (cells.le(t3, hr2), (cells.le(t, ht), {==})))), w2), spill.runs(b, p, x, n, q, fs, t3, t, hb, hr2, ht, w2, k)))))
    case Fl.Val.nil{}:
      k
    case Fl.Val.lab{_}:
      K1.ff(N.Runs(p, x, n, q, spill.at(a, r, t, fs)), h)
    case Fl.Val.rfl{}:
      K1.ff(N.Runs(p, x, n, q, spill.at(a, r, t, fs)), h)
    case Fl.Val.opq{}:
      K1.ff(N.Runs(p, x, n, q, spill.at(a, r, t, fs)), h)
    case Fl.Val.tup{_, _, _}:
      K1.ff(N.Runs(p, x, n, q, spill.at(a, r, t, fs)), h)
    case Fl.Val.ctor{_, _}:
      K1.ff(N.Runs(p, x, n, q, spill.at(a, r, t, fs)), h)
    case Fl.Val.nat{_}:
      K1.ff(N.Runs(p, x, n, q, spill.at(a, r, t, fs)), h)
    case Fl.Val.u32{_}:
      K1.ff(N.Runs(p, x, n, q, spill.at(a, r, t, fs)), h)
    case Fl.Val.word{_, _}:
      K1.ff(N.Runs(p, x, n, q, spill.at(a, r, t, fs)), h)
    case Fl.Val.odd{_}:
      K1.ff(N.Runs(p, x, n, q, spill.at(a, r, t, fs)), h)
    case Fl.Val.fun{_, _}:
      K1.ff(N.Runs(p, x, n, q, spill.at(a, r, t, fs)), h)
    case Fl.Val.exp{_, _}:
      K1.ff(N.Runs(p, x, n, q, spill.at(a, r, t, fs)), h)

def unspill.runs(r: Fl.Val, +p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +t: Fl.Val, +h: K1.Yes(is_list(r)), +ht: K1.Yes(is_list(t)), +w: R.Ever(x, Nat.add(cells(r), Nat.add(cells(t), Fs.Frames.words(fs)))), k: N.Runs(p, x, n, q, joined.at(rev(r, t), fs))) -> N.Runs(p, x, n, q, unspill.at(r, t, fs)):
  match r:
    case Fl.Val.con{+v, +b}:
      +t5 = Fl.Val.is_term(v)
      +t4: Fl.State = Fl.State{Fl.Code.open{Fl.Atom.loc{0n}, op.loc()}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{t, Fl.Val.nil{}}}, fs}
      +t3: Fl.State = Fl.State{op.loc(), Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{t, Te.con.con(v, b)}}, fs}
      +t2: Fl.Val = Fl.Val.con{v, t}
      +t1: Fl.State = Fl.State{Fl.Code.jump{Fl.Rt.unspill(), [Fl.Atom.loc{3n}, Fl.Atom.loc{4n}]}, Fl.Val.con{Fl.Val.con{v, b}, Fl.Val.con{t, Fl.Val.con{v, Fl.Val.con{b, Fl.Val.con{t2, Fl.Val.nil{}}}}}}, fs}
      +hv = K1.and.l(t5, is_list(b), h)
      +hb = K1.and.r(t5, is_list(b), h)
      +ht2 = {K1.and.i(t5, is_list(t), hv, ht) : K1.Yes(is_list(t2))}
      +w2 = {(%Equal.sym(Nat, Nat.add(cells(b), Nat.add(cells(t2), Fs.Frames.words(fs))), Nat.add(cells(r), Nat.add(cells(t), Fs.Frames.words(fs))), move(Fs.Val.words(v, False{}), cells(b), cells(t), Fs.Frames.words(fs))) : R.Ever(x, _); w) : R.Ever(x, Nat.add(cells(b), Nat.add(cells(t2), Fs.Frames.words(fs))))}
      Rk.step(p, x, n, q, unspill.at(Fl.Val.con{v, b}, t, fs), t4, {==}, Rk.ever.zero(x), Rk.step(p, x, n, q, t4, t3, {==}, Rk.ever.zero(x), Rk.step(p, x, n, q, t3, t1, (%Equal.sym(Bool, t5, True{}, hv) : {Fl.State.step.if(_, Fs.Prog.blocks(p), t3) == Fl.Step.next{t1} : Fl.Step}; {==}), Rk.ever.zero(x), Rk.step(p, x, n, q, t1, unspill.at(b, t2, fs), (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p), Fl.Rt.unspill()), Some{Fl.Block{Fl.Rt.unspill(), Fl.Way.run{}, 2n, Unspill()}}, unspill.found(p)) : {Fl.Step.enter(_, Fl.Way.run{}, two(b, t2), fs) == Fl.Step.next{unspill.at(b, t2, fs)} : Fl.Step}; {==}), Rk.ever.le(x, Nat.add(Nat.add(Fs.Val.words(b, False{}), Nat.add(Fs.Val.words(t2, False{}), 0n)), Fs.Frames.words(fs)), Nat.add(cells(b), Nat.add(cells(t2), Fs.Frames.words(fs))), two.le(Fs.Val.words(b, False{}), Fs.Val.words(t2, False{}), cells(b), cells(t2), Fs.Frames.words(fs), cells.le(b, hb), cells.le(t2, ht2)), w2), unspill.runs(b, p, x, n, q, fs, t2, hb, ht2, w2, k)))))
    case Fl.Val.nil{}:
      Rk.step(p, x, n, q, unspill.at(r, t, fs), joined.at(t, fs), {==}, Rk.ever.zero(x), k)
    case Fl.Val.lab{_}:
      K1.ff(N.Runs(p, x, n, q, unspill.at(r, t, fs)), h)
    case Fl.Val.rfl{}:
      K1.ff(N.Runs(p, x, n, q, unspill.at(r, t, fs)), h)
    case Fl.Val.opq{}:
      K1.ff(N.Runs(p, x, n, q, unspill.at(r, t, fs)), h)
    case Fl.Val.tup{_, _, _}:
      K1.ff(N.Runs(p, x, n, q, unspill.at(r, t, fs)), h)
    case Fl.Val.ctor{_, _}:
      K1.ff(N.Runs(p, x, n, q, unspill.at(r, t, fs)), h)
    case Fl.Val.nat{_}:
      K1.ff(N.Runs(p, x, n, q, unspill.at(r, t, fs)), h)
    case Fl.Val.u32{_}:
      K1.ff(N.Runs(p, x, n, q, unspill.at(r, t, fs)), h)
    case Fl.Val.word{_, _}:
      K1.ff(N.Runs(p, x, n, q, unspill.at(r, t, fs)), h)
    case Fl.Val.odd{_}:
      K1.ff(N.Runs(p, x, n, q, unspill.at(r, t, fs)), h)
    case Fl.Val.fun{_, _}:
      K1.ff(N.Runs(p, x, n, q, unspill.at(r, t, fs)), h)
    case Fl.Val.exp{_, _}:
      K1.ff(N.Runs(p, x, n, q, unspill.at(r, t, fs)), h)
