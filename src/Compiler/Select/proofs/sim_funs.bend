# selection: the functions of arrays in a program
# ===============================================
#
# Each one is found by its place in the list and by the names up to there, so that Bend does not
# unfold their codes: these count the words of a page.

import Base
import ../../Flow/impl.bend as Fl
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Sl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/arr_node.bend as An
import ../../Runtime/proofs/arr_cell.bend as Ace
import ../../Runtime/proofs/arr_set.bend as As2
import ../../Runtime/proofs/arr_new.bend as Aw
import ./find.bend as F
import ./sim_spec.bend as Ss
import ../../../Shared/proofs/split.bend as By

# the function at the place n
def Nth(n: Nat, fs: List<&2, Nt.Fun>) -> Maybe<&2, Nt.Fun>:
  match n fs:
    case 0n Con{d, _}:
      Some{d}
    case 1n+p Con{_, rest}:
      Nth(p, rest)
    case _ Nil{}:
      None{}

# whether the first n functions have other names than k
def Others(n: Nat, fs: List<&2, Nt.Fun>, +k: Nt.Fn) -> Bool:
  match n fs:
    case 1n+p Con{d, rest}:
      Bool.not(Nt.Fun.is_at(d, k)) && Others(p, rest, k)
    case _ _:
      True{}

def nth.found(n: Nat, fs: List<&2, Nt.Fun>, +k: Nt.Fn, +d: Nt.Fun, h: {Others(n, fs, k) == True{} : Bool}, at: {Nth(n, fs) == Some{d} : Maybe<&2, Nt.Fun>}, +name: {Nt.Fun.is_at(d, k) == True{} : Bool}) -> {Nt.Fun.find(fs, k) == Some{d} : Maybe<&2, Nt.Fun>}:
  match n fs:
    case 0n Con{+c, +rest}:
      %Equal.sym(Nt.Fun, c, d, K.some.inj(Nt.Fun, c, d, at)) : {Nt.Fun.find.if(Nt.Fun.is_at(_, k), _, u => Nt.Fun.find(rest, k)) == Some{d} : Maybe<&2, Nt.Fun>}
      %Equal.sym(Bool, Nt.Fun.is_at(d, k), True{}, name) : {Nt.Fun.find.if(_, d, u => Nt.Fun.find(rest, k)) == Some{d} : Maybe<&2, Nt.Fun>}
      {==}
    case 1n+(+p) Con{+c, +rest}:
      By.bool(Nt.Fun.is_at(c, k), b => @h2: {(Bool.not(b) && Others(p, rest, k)) == True{} : Bool} -> {Nt.Fun.find.if(b, c, u2 => Nt.Fun.find(rest, k)) == Some{d} : Maybe<&2, Nt.Fun>}, h2 => K.ff({Some{c} == Some{d} : Maybe<&2, Nt.Fun>}, h2), h2 => nth.found(p, rest, k, d, h2, at, name))(h)
    case 0n Nil{}:
      at
    case 1n+p Nil{}:
      at

def get.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.array.get()}) == Some{Rt.Fun.array.get()} : Maybe<&2, Nt.Fun>}:
  nth.found(73n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.array.get()}, Rt.Fun.array.get(), {==}, {==}, {==})

def old.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.old()}) == Some{Rt.Fun.array.old()} : Maybe<&2, Nt.Fun>}:
  nth.found(74n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.old()}, Rt.Fun.array.old(), {==}, {==}, {==})

def room.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.room()}) == Some{Rt.Fun.array.room()} : Maybe<&2, Nt.Fun>}:
  nth.found(76n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.room()}, Rt.Fun.array.room(), {==}, {==}, {==})

def all.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.all()}) == Some{Rt.Fun.array.all()} : Maybe<&2, Nt.Fun>}:
  nth.found(78n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.all()}, Rt.Fun.array.all(), {==}, {==}, {==})

def seal.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.seal()}) == Some{Rt.Fun.array.seal()} : Maybe<&2, Nt.Fun>}:
  nth.found(79n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.seal()}, Rt.Fun.array.seal(), {==}, {==}, {==})

def find.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}:
  nth.found(84n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.find()}, Rt.Fun.array.find(), {==}, {==}, {==})

def cell.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.cell()}) == Some{Rt.Fun.array.cell()} : Maybe<&2, Nt.Fun>}:
  nth.found(85n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.cell()}, Rt.Fun.array.cell(), {==}, {==}, {==})

def fine.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.fine()}) == Some{Rt.Fun.array.fine()} : Maybe<&2, Nt.Fun>}:
  nth.found(86n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.fine()}, Rt.Fun.array.fine(), {==}, {==}, {==})

def put.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.put()}) == Some{Rt.Fun.array.put()} : Maybe<&2, Nt.Fun>}:
  nth.found(87n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.put()}, Rt.Fun.array.put(), {==}, {==}, {==})

def move.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.move()}) == Some{Rt.Fun.array.move()} : Maybe<&2, Nt.Fun>}:
  nth.found(88n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.move()}, Rt.Fun.array.move(), {==}, {==}, {==})

def shape.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}:
  nth.found(89n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.shape()}, Rt.Fun.array.shape(), {==}, {==}, {==})

def high.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.high()}) == Some{Rt.Fun.array.high()} : Maybe<&2, Nt.Fun>}:
  nth.found(90n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.high()}, Rt.Fun.array.high(), {==}, {==}, {==})

def gap.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.find.gap()}) == Some{Rt.Fun.array.find.gap()} : Maybe<&2, Nt.Fun>}:
  nth.found(91n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.find.gap()}, Rt.Fun.array.find.gap(), {==}, {==}, {==})

def next.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.tidy.next()}) == Some{Rt.Fun.tidy.next()} : Maybe<&2, Nt.Fun>}:
  nth.found(96n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.tidy.next()}, Rt.Fun.tidy.next(), {==}, {==}, {==})

def take.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.take()}) == Some{Rt.Fun.array.take()} : Maybe<&2, Nt.Fun>}:
  nth.found(99n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.take()}, Rt.Fun.array.take(), {==}, {==}, {==})

def found(x: Ss.Fix) -> An.Node.found(Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      (nth.found(81n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.node()}, Rt.Fun.node(), {==}, {==}, {==}), (nth.found(82n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.join()}, Rt.Fun.array.join(), {==}, {==}, {==}), ((room.at(y, st, ps), (gap.at(y, st, ps), (next.at(y, st, ps), high.at(y, st, ps)))), ((all.at(y, st, ps), ((find.at(y, st, ps), old.at(y, st, ps)), move.at(y, st, ps))), (seal.at(y, st, ps), take.at(y, st, ps))))))

def leaf.found(x: Ss.Fix) -> An.Leaf.found(Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      (nth.found(72n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.leaf()}, Rt.Fun.leaf(), {==}, {==}, {==}), (get.at(y, st, ps), ((find.at(y, st, ps), old.at(y, st, ps)), cell.at(y, st, ps))))

def get.found(x: Ss.Fix) -> Ace.Get.found(Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      (get.at(y, st, ps), ((find.at(y, st, ps), old.at(y, st, ps)), cell.at(y, st, ps)))

def set.found(x: Ss.Fix) -> As2.Set.found(Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      (nth.found(75n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.array.set()}, Rt.Fun.array.set(), {==}, {==}, {==}), ((shape.at(y, st, ps), fine.at(y, st, ps)), ((nth.found(77n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.copy()}, Rt.Fun.array.copy(), {==}, {==}, {==}), ((room.at(y, st, ps), (gap.at(y, st, ps), (next.at(y, st, ps), high.at(y, st, ps)))), ((all.at(y, st, ps), ((find.at(y, st, ps), old.at(y, st, ps)), move.at(y, st, ps))), (put.at(y, st, ps), (seal.at(y, st, ps), take.at(y, st, ps)))))), (nth.found(100n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.log()}, Rt.Fun.array.log(), {==}, {==}, {==}), (nth.found(102n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.chunk()}, Rt.Fun.array.chunk(), {==}, {==}, {==}), ((room.at(y, st, ps), (gap.at(y, st, ps), (next.at(y, st, ps), high.at(y, st, ps)))), take.at(y, st, ps)))))))

def new.found(x: Ss.Fix) -> Aw.New.found(Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      (nth.found(80n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.array.new()}, Rt.Fun.array.new(), {==}, {==}, {==}), ((shape.at(y, st, ps), fine.at(y, st, ps)), ((room.at(y, st, ps), (gap.at(y, st, ps), (next.at(y, st, ps), high.at(y, st, ps)))), ((nth.found(83n, F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.fill()}, Rt.Fun.array.fill(), {==}, {==}, {==}), put.at(y, st, ps)), (seal.at(y, st, ps), take.at(y, st, ps))))))
