# flat: a function that has a list of arguments gets one more
# ==========================================================
#
# Law pap.right. The block tree(k,1) or tree(k,2) makes a list of the argument and its
# label. Rt.spill and Rt.unspill put the list that it captured before this one
# (./special_join.bend), and the frame tree(k,3) gives the whole to the code of k.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../Naive/proofs/nodes.bend as No
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_kit.bend as Rk
import ../../Drive/proofs/val_spec.bend as V
import ../../Drive/proofs/code_kit.bend as Ki
import ../../Drive/proofs/code_sym.bend as Sy
import ../../Drive/proofs/call_words.bend as Wo
import ../../Drive/proofs/step_place.bend as Pl
import ../impl.bend as Fa
import ./run_spec.bend as Pr
import ./run_special.bend as S
import ./special_join.bend as J
import ./special_list.bend as L
import ./special_tree.bend as Tr
# the laws of other packages that the proofs use are filled in these files
import ../../Drive/proofs/val_den.bend as Vd
import ../../Drive/proofs/val_words.bend as Vw

# Words
# -----

def cells.con(b: Fl.Val, +v: Nat, h: Ki.Le(J.cells(b), 2n+Fs.Val.words(b, False{}))) -> Ki.Le(2n+Nat.add(v, J.cells(b)), 2n+Fs.List.words(b, v, Fs.Val.words(b, False{}))):
  match b:
    case Fl.Val.nil{}:
      Li.lin([v], Nil{}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, {==}, {==})
    case Fl.Val.con{+x, +z}:
      Li.lin([v, J.cells(Fl.Val.con{x, z}), Fs.Val.words(Fl.Val.con{x, z}, False{})], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))
    case Fl.Val.lab{+r0}:
      Li.lin([v, J.cells(Fl.Val.lab{r0}), Fs.Val.words(Fl.Val.lab{r0}, False{})], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))
    case Fl.Val.rfl{}:
      Li.lin([v, J.cells(Fl.Val.rfl{}), Fs.Val.words(Fl.Val.rfl{}, False{})], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))
    case Fl.Val.opq{}:
      Li.lin([v, J.cells(Fl.Val.opq{}), Fs.Val.words(Fl.Val.opq{}, False{})], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))
    case Fl.Val.tup{+r0, +r1, +r2}:
      Li.lin([v, J.cells(Fl.Val.tup{r0, r1, r2}), Fs.Val.words(Fl.Val.tup{r0, r1, r2}, False{})], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))
    case Fl.Val.ctor{+r0, +r1}:
      Li.lin([v, J.cells(Fl.Val.ctor{r0, r1}), Fs.Val.words(Fl.Val.ctor{r0, r1}, False{})], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))
    case Fl.Val.nat{+r0}:
      Li.lin([v, J.cells(Fl.Val.nat{r0}), Fs.Val.words(Fl.Val.nat{r0}, False{})], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))
    case Fl.Val.u32{+r0}:
      Li.lin([v, J.cells(Fl.Val.u32{r0}), Fs.Val.words(Fl.Val.u32{r0}, False{})], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))
    case Fl.Val.word{+r0, +r1}:
      Li.lin([v, J.cells(Fl.Val.word{r0, r1}), Fs.Val.words(Fl.Val.word{r0, r1}, False{})], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))
    case Fl.Val.odd{+r0}:
      Li.lin([v, J.cells(Fl.Val.odd{r0}), Fs.Val.words(Fl.Val.odd{r0}, False{})], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))
    case Fl.Val.fun{+r0, +r1}:
      Li.lin([v, J.cells(Fl.Val.fun{r0, r1}), Fs.Val.words(Fl.Val.fun{r0, r1}, False{})], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))
    case Fl.Val.exp{+r0, +r1}:
      Li.lin([v, J.cells(Fl.Val.exp{r0, r1}), Fs.Val.words(Fl.Val.exp{r0, r1}, False{})], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, {==}, (h, {==}))

# the values of a, and a cell for each of them
def cells.ge(a: Fl.Val, +h: R.True(J.is_list(a))) -> Ki.Le(J.cells(a), 2n+Fs.Val.words(a, False{})):
  match a:
    case Fl.Val.con{+v, +b}:
      cells.con(b, Fs.Val.words(v, False{}), cells.ge(b, K.and.r(Fl.Val.is_term(v), J.is_list(b), h)))
    case Fl.Val.nil{}:
      {==}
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

# the list xs of K, with a value, when another value holds it
def in.eq(xs: Cd.Val, h: R.True(D.Val.is_long(1n, xs))) -> {Wo.in(xs) == 2n+Wo.one(xs) : Nat}:
  match xs:
    case Cd.Val.con{+a, +b}:
      {==}
    case Cd.Val.nil{}:
      K.ff({Wo.in(Cd.Val.nil{}) == 2n+Wo.one(Cd.Val.nil{}) : Nat}, h)
    case Cd.Val.lab{+r0}:
      K.ff({Wo.in(Cd.Val.lab{r0}) == 2n+Wo.one(Cd.Val.lab{r0}) : Nat}, h)
    case Cd.Val.rfl{}:
      K.ff({Wo.in(Cd.Val.rfl{}) == 2n+Wo.one(Cd.Val.rfl{}) : Nat}, h)
    case Cd.Val.opq{}:
      K.ff({Wo.in(Cd.Val.opq{}) == 2n+Wo.one(Cd.Val.opq{}) : Nat}, h)
    case Cd.Val.tup{+r0, +r1, +r2}:
      K.ff({Wo.in(Cd.Val.tup{r0, r1, r2}) == 2n+Wo.one(Cd.Val.tup{r0, r1, r2}) : Nat}, h)
    case Cd.Val.fun{+r0, +r1, +r2}:
      K.ff({Wo.in(Cd.Val.fun{r0, r1, r2}) == 2n+Wo.one(Cd.Val.fun{r0, r1, r2}) : Nat}, h)
    case Cd.Val.exp{+r0, +r1}:
      K.ff({Wo.in(Cd.Val.exp{r0, r1}) == 2n+Wo.one(Cd.Val.exp{r0, r1}) : Nat}, h)
    case Cd.Val.pap{+r0, +r1, +r2}:
      K.ff({Wo.in(Cd.Val.pap{r0, r1, r2}) == 2n+Wo.one(Cd.Val.pap{r0, r1, r2}) : Nat}, h)

# all that the program has while it joins the lists: at most 4 words more than K's list and
# the frames
def join.words(+E: D.Env, +v: Fl.Val, +a: Fl.Val, +y: Cd.Val, +xs: Cd.Val, +k: List<&2, Word(8n)>, +on: Bool, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +dv: R.Is(D.Val.den(E, v), y), +da: R.Is(D.Val.den(E, a), xs), +lg: R.True(D.Val.is_long(1n, xs)),
  +ha: R.True(J.is_list(a)), f: Ki.Le(Fs.Frames.words(fs), Sp.Frames.words(kf))) -> Ki.Le(Nat.add(J.cells(a), Nat.add(J.cells(Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Fs.Frames.words(Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}))), 4n+R.Gives(Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), kf)):
  Li.lin([J.cells(a), Fs.Val.words(a, False{}), Wo.one(xs), Fs.Val.words(v, False{}), Wo.one(y), Fs.Frames.words(fs), Sp.Frames.words(kf), Wo.one(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), Wo.all(Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))))],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.v{6n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{4n}}}, Li.Ex.v{7n}}, Li.Hy{1n, Li.Ex.v{7n}, Li.Ex.v{8n}}],
    Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{5n}}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{8n}, Li.Ex.v{6n}}}, {==},
    (cells.ge(a, ha), (V.val.words(E, a, xs, da), (V.val.words(E, v, y, dv), (f, ((%in.eq(xs, lg) : Ki.Le(2n+Nat.add(_, Wo.one(y)), Wo.one(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{})))); Wo.snoc.ge(xs, L.terms.proper(xs, L.long.terms(xs, lg)), on, y)), (Wo.all.first(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{})), Cd.Val.nil{}), {==})))))))

# the joined list, which waits for its frame
def ret.words(+E: D.Env, +u: Fl.Val, +j: Cd.Val, +k: List<&2, Word(8n)>, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(E, u), j), f: Ki.Le(Fs.Frames.words(fs), Sp.Frames.words(kf))) -> Ki.Le(Nat.add(Fs.Val.words(u, False{}), Fs.Frames.words(Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs})), 4n+R.Gives(Tr.list(j), kf)):
  Li.lin([Fs.Val.words(u, False{}), Wo.one(j), Fs.Frames.words(fs), Sp.Frames.words(kf), Wo.all(Tr.list(j))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{4n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}}, {==},
    (V.val.words(E, u, j, d), (f, (Wo.all.first(j, Cd.Val.nil{}), {==}))))

def ever.four(-x: R.Cx, +n: Nat, +v: Nat, +w: Nat, l: Ki.Le(v, 4n+w), h: R.Held(x, n, 4n, w)) -> R.Ever(x, v):
  (n, Wo.held.by(x, n, 4n, w, 8n, v, h, Li.lin([v, w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{8n}}, {==}, (l, {==}))))

# The block
# ---------

def Give() -> Fl.Code:
  Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{1n}, Fl.Atom.imm{Fl.Val.nil{}}, Fl.Atom.loc{3n}]}

def Label(on: Bool) -> Fl.Code:
  Fl.Code.op{Fl.Op.con{Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(on)}}, Fl.Atom.loc{2n}}, Give()}

def Value(on: Bool) -> Fl.Code:
  Fl.Code.op{Fl.Op.con{Fl.Atom.loc{0n}, Fl.Atom.imm{Fl.Val.nil{}}}, Label(on)}

# the code of Fa.Block.pap(k, on)
def Pap(k: List<&2, Word(8n)>, on: Bool) -> Fl.Code:
  Fl.Code.push{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Nil{}, Value(on)}

# v: the argument, a: the list that the function has. fin: the frame tree(k,3) has them all
def pap.steps(+k: List<&2, Word(8n)>, +on: Bool, +p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +a: Fl.Val, jo: Pr.Joined.in(p, k), +hv: R.True(Fl.Val.is_term(v)), +ha: R.True(J.is_list(a)), +w: R.Ever(x, Nat.add(J.cells(a), Nat.add(J.cells(Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Fs.Frames.words(Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs})))), +w1: R.Ever(x, Nat.add(Fs.Val.words(Fl.Val.append(a, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), False{}), Fs.Frames.words(Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}))),
  fin: N.Runs(p, x, n, q, Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, Fl.Val.con{Fl.Val.append(a, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Fl.Val.nil{}}, fs})) -> N.Runs(p, x, n, q, Fl.State{Pap(k, on), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, fs}):
  +ht = {K.and.i(Fl.Val.is_term(v), True{}, hv, {==}) : R.True(J.is_list(Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}))}
  Rk.step(p, x, n, q, Fl.State{Pap(k, on), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, fs}, Fl.State{Value(on), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}}, {==}, Rk.ever.zero(x),
    Rk.step(p, x, n, q, Fl.State{Value(on), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}}, Fl.State{Label(on), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.con{Fl.Val.con{v, Fl.Val.nil{}}, Fl.Val.nil{}}}}, Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}}, (%Equal.sym(Bool, Fl.Val.is_term(v), True{}, hv) : {Fl.State.step.if(_, Fs.Prog.blocks(p), Fl.State{Value(on), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}}) == Fl.Step.next{Fl.State{Label(on), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.con{Fl.Val.con{v, Fl.Val.nil{}}, Fl.Val.nil{}}}}, Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}}} : Fl.Step}; {==}), Rk.ever.zero(x),
      Rk.step(p, x, n, q, Fl.State{Label(on), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.con{Fl.Val.con{v, Fl.Val.nil{}}, Fl.Val.nil{}}}}, Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}}, Fl.State{Give(), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.con{Fl.Val.con{v, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}, Fl.Val.nil{}}}}}, Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}}, {==}, Rk.ever.zero(x),
        Rk.step(p, x, n, q, Fl.State{Give(), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.con{Fl.Val.con{v, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}, Fl.Val.nil{}}}}}, Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}}, J.spill.at(a, Fl.Val.nil{}, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}, Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}),
          (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p), Fl.Rt.spill()), Some{Fl.Block{Fl.Rt.spill(), Fl.Way.run{}, 3n, J.Spill()}}, J.spill.found(p)) :
              {Fl.Step.enter(_, Fl.Way.run{}, Fl.Val.con{a, J.two(Fl.Val.nil{}, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}})}, Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}) == Fl.Step.next{J.spill.at(a, Fl.Val.nil{}, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}, Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs})} : Fl.Step};
            {==}),
          Rk.ever.le(x, Nat.add(Nat.add(Fs.Val.words(a, False{}), Nat.add(Fs.Val.words(Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}, False{}), 0n)), Fs.Frames.words(Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs})), Nat.add(J.cells(a), Nat.add(J.cells(Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Fs.Frames.words(Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}))),
            J.two.le(Fs.Val.words(a, False{}), Fs.Val.words(Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}, False{}), J.cells(a), J.cells(Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Fs.Frames.words(Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}), J.cells.le(a, ha), J.cells.le(Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}, ht)), w),
          J.join.runs(a, p, x, n, q, Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}, ha, ht, w,
            Rk.step(p, x, n, q, J.joined.at(Fl.Val.append(a, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}), Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, Fl.Val.con{Fl.Val.append(a, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Fl.Val.nil{}}, fs},
              (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p), Nt.Fn.def{Nt.Side.tree{}, k, 3n}), Some{Pr.Joined.block(k)}, jo) : {Fl.Step.enter(_, Fl.Way.frame{}, Fl.Val.con{Fl.Val.append(a, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Fl.Val.nil{}}, fs) == Fl.Step.next{Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, Fl.Val.con{Fl.Val.append(a, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Fl.Val.nil{}}, fs}} : Fl.Step}; {==}), w1, fin))))))

# K joins them in one step
def pap.pos(+k: List<&2, Word(8n)>, +on: Bool, +dead: Bool, +c: Cd.Code, +E: D.Env, +v: Fl.Val, +a: Fl.Val, +y: Cd.Val, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, fun: S.Fun.at(E, k, dead, c), dv: R.Is(D.Val.den(E, v), y), da: R.Is(D.Val.den(E, a), xs), ty: R.True(Ks.Val.is_term(y)),
  lg: R.True(D.Val.is_long(1n, xs))) -> {D.Tpl.pos.if(D.Fit.of{False{}, [1n]}, D.Tree.fun(k, on), E, Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, kf) == Some{Cd.Step.next{Cd.State{c, Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), kf}}} : Maybe<&2, Cd.Step>}:
  +b = {Dr.Body.pap{k, on, Dr.Sym.nam{1n}} : Dr.Body}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, v), Some{y}, dv) :
    {D.Tpl.pos.of(Cd.Atom.vals.con(_, Cd.Atom.vals.con(D.Val.den(E, a), Some{Cd.Val.nil{}})), D.Fit.of{False{}, [0n, 1n]}, b, Dr.Tab.args(2n), D.Env.defs(E), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, kf) == Some{Cd.Step.next{Cd.State{c, Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), kf}}} : Maybe<&2, Cd.Step>}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, a), Some{xs}, da) :
    {D.Tpl.pos.of(Cd.Atom.vals.con(Some{y}, Cd.Atom.vals.con(_, Some{Cd.Val.nil{}})), D.Fit.of{False{}, [0n, 1n]}, b, Dr.Tab.args(2n), D.Env.defs(E), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, kf) == Some{Cd.Step.next{Cd.State{c, Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), kf}}} : Maybe<&2, Cd.Step>}
  %Equal.sym(Bool, Ks.Val.is_term(y), True{}, ty) :
    {D.Step.when(Bool.and(Bool.and(_, Bool.and(D.Val.is_long(1n, xs), True{})), D.Tab.fits(False{}, Dr.Tab.args(2n), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}})), u => D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), Dr.Tab.args(2n), D.Rho.of(Cd.Val.con{y, Cd.Val.con{xs, Cd.Val.nil{}}})), kf)) == Some{Cd.Step.next{Cd.State{c, Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), kf}}} : Maybe<&2, Cd.Step>}
  %Equal.sym(Bool, D.Val.is_long(1n, xs), True{}, lg) :
    {D.Step.when(Bool.and(Bool.and(True{}, Bool.and(_, True{})), D.Tab.fits(False{}, Dr.Tab.args(2n), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}})), u => D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), Dr.Tab.args(2n), D.Rho.of(Cd.Val.con{y, Cd.Val.con{xs, Cd.Val.nil{}}})), kf)) == Some{Cd.Step.next{Cd.State{c, Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), kf}}} : Maybe<&2, Cd.Step>}
  %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(D.Env.defs(E), k), Some{Cd.Def.fun{k, dead, c}}, fun) : {Some{Cd.Step.call(_, Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{})), kf)} == Some{Cd.Step.next{Cd.State{c, Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), kf}}} : Maybe<&2, Cd.Step>}
  {==}

def pap.run(+k: List<&2, Word(8n)>, +on: Bool, +dead: Bool, +c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +n: Nat, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, fun: S.Fun.at(R.Cx.env(x), k, dead, c), t: Tr.Zero(R.Cx.env(x), k, c), jo: Pr.Joined.in(p, k), +b: N.Below(R.Cx.env(x), False{}, fs, kf),
  +v: Fl.Val, +a: Fl.Val, +y: Cd.Val, +xs: Cd.Val, +dv: R.Is(D.Val.den(R.Cx.env(x), v), y), +da: R.Is(D.Val.den(R.Cx.env(x), a), xs), +ty: R.True(Ks.Val.is_term(y)), +lg: R.True(D.Val.is_long(1n, xs)), at: {D.Tpl.pos.if(D.Fit.of{False{}, [1n]}, D.Tree.fun(k, on), R.Cx.env(x), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, h: R.Held(x, n, 4n, R.Step.size(R.Cx.at(x, n)))) ->
  N.Runs(p, x, n, N.Rank.of(Fa.Fn.pap(k, on), D.Tree.fun(k, on)), Fl.State{Pap(k, on), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, fs}):
  +e = {Ki.some.inj(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{c, Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), kf}}, Equal.trans(Maybe<&2, Cd.Step>, Some{R.Cx.at(x, n)}, D.Tpl.pos.if(D.Fit.of{False{}, [1n]}, D.Tree.fun(k, on), R.Cx.env(x), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, kf), Some{Cd.Step.next{Cd.State{c, Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), kf}}}, Equal.sym(Maybe<&2, Cd.Step>, D.Tpl.pos.if(D.Fit.of{False{}, [1n]}, D.Tree.fun(k, on), R.Cx.env(x), Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, kf), Some{R.Cx.at(x, n)}, at), pap.pos(k, on, dead, c, R.Cx.env(x), v, a, y, xs, kf, fun, dv, da, ty, lg))) :
    Tr.At.code(x, n, c, Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{})), kf)}
  +g = {(%e : R.Held(x, n, 4n, R.Step.size(_)); h) : R.Held(x, n, 4n, R.Gives(Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), kf))}
  +tx = {L.long.terms(xs, lg) : R.True(Ks.Val.are_terms(xs))}
  +ha = {L.list.of(a, R.Cx.env(x), xs, da, tx) : R.True(J.is_list(a))}
  +hv = {Equal.trans(Bool, Fl.Val.is_term(v), Ks.Val.is_term(y), True{}, V.val.term(R.Cx.env(x), v, y, dv), ty) : R.True(Fl.Val.is_term(v))}
  +dt = {Sy.con.mk(Some{Cd.Val.lab{Cd.Name.quan(on)}}, D.Val.den(R.Cx.env(x), Fl.Val.con{v, Fl.Val.nil{}}), Cd.Val.lab{Cd.Name.quan(on)}, Cd.Val.con{y, Cd.Val.nil{}}, {==}, Sy.con.mk(D.Val.den(R.Cx.env(x), v), Some{Cd.Val.nil{}}, y, Cd.Val.nil{}, dv, {==})) : R.Is(D.Val.den(R.Cx.env(x), Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), No.ar(on, y, Cd.Val.nil{}))}
  +du = {L.den.append(a, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}, R.Cx.env(x), xs, No.ar(on, y, Cd.Val.nil{}), da, tx, dt) : R.Is(D.Val.den(R.Cx.env(x), Fl.Val.append(a, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}})), Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{})))}
  +tt = {K.and.i(Ks.Val.is_term(y), True{}, ty, {==}) : R.True(Ks.Val.are_terms(No.ar(on, y, Cd.Val.nil{})))}
  +f = {V.stack.words(R.Cx.env(x), fs, kf, Ki.fst({D.Stack.den(R.Cx.env(x), fs) == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>}, R.True(N.Stack.takes(R.Cx.env(x), fs, False{})), b)) : Ki.Le(Fs.Frames.words(fs), Sp.Frames.words(kf))}
  pap.steps(k, on, p, x, n, N.Rank.of(Fa.Fn.pap(k, on), D.Tree.fun(k, on)), fs, v, a, jo, hv, ha, ever.four(x, n, Nat.add(J.cells(a), Nat.add(J.cells(Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Fs.Frames.words(Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs}))), R.Gives(Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), kf), join.words(R.Cx.env(x), v, a, y, xs, k, on, fs, kf, dv, da, lg, ha, f), g), ever.four(x, n, Nat.add(Fs.Val.words(Fl.Val.append(a, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), False{}), Fs.Frames.words(Con{Fl.Frame{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Val.nil{}}, fs})), R.Gives(Tr.list(Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{}))), kf), ret.words(R.Cx.env(x), Fl.Val.append(a, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{})), k, fs, kf, du, f), g),
    Tr.tree.end(k, c, p, x, n, N.Rank.of(Fa.Fn.pap(k, on), D.Tree.fun(k, on)), Fl.Val.con{Fl.Val.append(a, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Fl.Val.nil{}}, Fl.Atom.loc{0n}, fs, kf, Fl.Val.append(a, Fl.Val.con{Fl.Val.lab{Cd.Name.quan(on)}, Fl.Val.con{v, Fl.Val.nil{}}}), Cd.Val.append(xs, No.ar(on, y, Cd.Val.nil{})), t, b, du, L.long.append(xs, No.ar(on, y, Cd.Val.nil{}), lg, tt), e, g, {==}, {==}))

def pap.fits(+k: List<&2, Word(8n)>, +on: Bool, +dead: Bool, +c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +fun: S.Fun.at(R.Cx.env(x), k, dead, c), +t: Tr.Zero(R.Cx.env(x), k, c), +jo: Pr.Joined.in(p, k), +b: N.Below(R.Cx.env(x), False{}, fs, kf),
  pl: N.Place(D.Fit.of{False{}, [1n]}, D.Tree.fun(k, on), x, n, env, kf), h: R.Held(x, n, 4n, R.Step.size(R.Cx.at(x, n)))) -> N.Runs(p, x, n, N.Rank.of(Fa.Fn.pap(k, on), D.Tree.fun(k, on)), Fl.State{Pap(k, on), env, fs}):
  (+at, p1) = pl
  (_, p2) = p1
  (+ys, p3) = p2
  (+d, _) = p3
  +f = {Pl.fits(D.Tree.fun(k, on), D.Fit.of{False{}, [1n]}, R.Cx.env(x), env, kf, ys, R.Cx.at(x, n), d, at) : R.P2(R.True(D.Vals.fit.of([0n, 1n], ys)), {Fl.Val.length(env) == 2n : Nat})}
  Tr.two.use(env, ys, R.Cx.env(x), e => w => @at: {D.Tpl.pos.if(D.Fit.of{False{}, [1n]}, D.Tree.fun(k, on), R.Cx.env(x), e, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @h: R.Held(x, n, 4n, R.Step.size(R.Cx.at(x, n))) -> N.Runs(p, x, n, N.Rank.of(Fa.Fn.pap(k, on), D.Tree.fun(k, on)), Fl.State{Pap(k, on), e, fs}), d,
    Ki.fst(R.True(D.Vals.fit.of([0n, 1n], ys)), {Fl.Val.length(env) == 2n : Nat}, f), Ki.snd(R.True(D.Vals.fit.of([0n, 1n], ys)), {Fl.Val.length(env) == 2n : Nat}, f),
    v => a => y => xs => dv => da => ty => lg => at => h => pap.run(k, on, dead, c, p, x, n, fs, kf, fun, t, jo, b, v, a, y, xs, dv, da, ty, lg, at, h))(at, h)

def pap.open(+k: List<&2, Word(8n)>, +on: Bool, +dead: Bool, +c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, fun: S.Fun.at(R.Cx.env(x), k, dead, c), t: Tr.Zero(R.Cx.env(x), k, c), jo: Pr.Joined.in(p, k), o: R.P3({D.Spec.at(R.Cx.env(x), Fa.Fn.pap(k, on)) == Some{D.Tree.fun(k, on)} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(R.Cx.env(x), Fa.Fn.pap(k, on)) == D.Fit.of{False{}, [1n]} : D.Fit}, {N.Fn.gives(R.Cx.env(x), Fa.Fn.pap(k, on)) == False{} : Bool}),
  bl: N.Below(R.Cx.env(x), N.Fn.gives(R.Cx.env(x), Fa.Fn.pap(k, on)), fs, kf), pl: N.Place(D.Fn.gets(R.Cx.env(x), Fa.Fn.pap(k, on)), D.Tree.fun(k, on), x, n, env, kf), h: R.Held(x, n, 4n, R.Step.size(R.Cx.at(x, n)))) -> N.Runs(p, x, n, N.Rank.of(Fa.Fn.pap(k, on), D.Tree.fun(k, on)), Fl.State{Pap(k, on), env, fs}):
  (_, o1) = o
  (gets, gives) = o1
  pap.fits(k, on, dead, c, p, x, n, env, fs, kf, fun, t, jo, (%gives : N.Below(R.Cx.env(x), _, fs, kf); bl), (%gets : N.Place(_, D.Tree.fun(k, on), x, n, env, kf); pl), h)

def pap.pick(-E: D.Env, +k: List<&2, Word(8n)>, on: Bool, a: Tr.One(E, Nt.Fn.def{Nt.Side.tree{}, k, 1n}, D.Tree.fun(k, False{}), D.Fit.of{False{}, [1n]}, False{}), b: Tr.One(E, Nt.Fn.def{Nt.Side.tree{}, k, 2n}, D.Tree.fun(k, True{}), D.Fit.of{False{}, [1n]}, False{})) ->
  Tr.One(E, Fa.Fn.pap(k, on), D.Tree.fun(k, on), D.Fit.of{False{}, [1n]}, False{}):
  match on:
    case False{}:
      a
    case True{}:
      b

def pap.of(-E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, h: S.Fun.tree(E, k, dead, c), on: Bool) ->
  R.P3({D.Spec.at(E, Fa.Fn.pap(k, on)) == Some{D.Tree.fun(k, on)} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(E, Fa.Fn.pap(k, on)) == D.Fit.of{False{}, [1n]} : D.Fit}, {N.Fn.gives(E, Fa.Fn.pap(k, on)) == False{} : Bool}):
  (_, h1) = h
  (a, h2) = h1
  (b, _) = h2
  pap.pick(E, k, on, a, b)

def pap.begins(+E: D.Env, +k: List<&2, Word(8n)>, +on: Bool, +dead: Bool, +c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +e: {R.Cx.env(x) == E : D.Env}, fun: S.Fun.at(E, k, dead, c), tree: S.Fun.tree(E, k, dead, c), jo: Pr.Joined.in(p, k),
  b: N.Begins(Fa.Fn.pap(k, on), D.Tree.fun(k, on), x, n, env, fs, kf)) -> N.Runs(p, x, n, N.Rank.of(Fa.Fn.pap(k, on), D.Tree.fun(k, on)), Fl.State{Pap(k, on), env, fs}):
  (_, b1) = b
  (bl, b2) = b1
  (pl, h) = b2
  +t = {(%Equal.sym(D.Env, R.Cx.env(x), E, e) : S.Fun.tree(_, k, dead, c); tree) : S.Fun.tree(R.Cx.env(x), k, dead, c)}
  pap.open(k, on, dead, c, p, x, n, env, fs, kf, (%Equal.sym(D.Env, R.Cx.env(x), E, e) : S.Fun.at(_, k, dead, c); fun), Tr.zero.of(R.Cx.env(x), k, dead, c, t), jo, pap.of(R.Cx.env(x), k, dead, c, t, on), bl, pl, h)

def S.pap.right(E, k, dead, c, fun, tree, p, joined, on):
  x => n => env => fs => kf => e => b => real => pap.begins(E, k, on, dead, c, p, x, n, env, fs, kf, e, fun, tree, joined, b)
