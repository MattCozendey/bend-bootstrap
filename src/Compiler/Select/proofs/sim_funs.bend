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
import ../../../Shared/proofs/nums.bend as Nu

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

def skipped(b: Bool, -d: Nt.Fun, -rest: List<&2, Nt.Fun>, -k: Nt.Fn, -o: Bool, -r: Maybe<&2, Nt.Fun>, h: {(Bool.not(b) && o) == True{} : Bool}, go: @x: {o == True{} : Bool} -> {Nt.Fun.find(rest, k) == r : Maybe<&2, Nt.Fun>}) ->
  {Nt.Fun.find.if(b, d, u => Nt.Fun.find(rest, k)) == r : Maybe<&2, Nt.Fun>}:
  match b:
    case True{}:
      K.ff({Some{d} == r : Maybe<&2, Nt.Fun>}, h)
    case False{}:
      go(h)

def nth.found(n: Nat, fs: List<&2, Nt.Fun>, +k: Nt.Fn, +d: Nt.Fun, h: {Others(n, fs, k) == True{} : Bool}, at: {Nth(n, fs) == Some{d} : Maybe<&2, Nt.Fun>}, +name: {Nt.Fun.is_at(d, k) == True{} : Bool}) -> {Nt.Fun.find(fs, k) == Some{d} : Maybe<&2, Nt.Fun>}:
  match n fs:
    case 0n Con{+c, +rest}:
      %Equal.sym(Nt.Fun, c, d, K.some.inj(Nt.Fun, c, d, at)) : {Nt.Fun.find.if(Nt.Fun.is_at(_, k), _, u => Nt.Fun.find(rest, k)) == Some{d} : Maybe<&2, Nt.Fun>}
      %Equal.sym(Bool, Nt.Fun.is_at(d, k), True{}, name) : {Nt.Fun.find.if(_, d, u => Nt.Fun.find(rest, k)) == Some{d} : Maybe<&2, Nt.Fun>}
      {==}
    case 1n+(+p) Con{+c, +rest}:
      skipped(Nt.Fun.is_at(c, k), c, rest, k, Others(p, rest, k), Some{d}, h, x => nth.found(p, rest, k, d, x, at, name))
    case 0n Nil{}:
      at
    case 1n+p Nil{}:
      at

def leaf.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.leaf()}) == Some{Rt.Fun.leaf()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n72(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.leaf()}, Rt.Fun.leaf(), {==}, {==}, {==})

def get.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.array.get()}) == Some{Rt.Fun.array.get()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n73(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.array.get()}, Rt.Fun.array.get(), {==}, {==}, {==})

def old.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.old()}) == Some{Rt.Fun.array.old()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n74(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.old()}, Rt.Fun.array.old(), {==}, {==}, {==})

def set.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.array.set()}) == Some{Rt.Fun.array.set()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n75(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.array.set()}, Rt.Fun.array.set(), {==}, {==}, {==})

def room.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.room()}) == Some{Rt.Fun.array.room()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n76(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.room()}, Rt.Fun.array.room(), {==}, {==}, {==})

def copy.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.copy()}) == Some{Rt.Fun.array.copy()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n77(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.copy()}, Rt.Fun.array.copy(), {==}, {==}, {==})

def all.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.all()}) == Some{Rt.Fun.array.all()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n78(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.all()}, Rt.Fun.array.all(), {==}, {==}, {==})

def seal.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.seal()}) == Some{Rt.Fun.array.seal()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n79(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.seal()}, Rt.Fun.array.seal(), {==}, {==}, {==})

def new.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.array.new()}) == Some{Rt.Fun.array.new()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n80(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.array.new()}, Rt.Fun.array.new(), {==}, {==}, {==})

def node.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.node()}) == Some{Rt.Fun.node()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n81(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Sl.Rt.node()}, Rt.Fun.node(), {==}, {==}, {==})

def join.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.join()}) == Some{Rt.Fun.array.join()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n82(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.join()}, Rt.Fun.array.join(), {==}, {==}, {==})

def fill.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.fill()}) == Some{Rt.Fun.array.fill()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n83(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.fill()}, Rt.Fun.array.fill(), {==}, {==}, {==})

def find.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.find()}) == Some{Rt.Fun.array.find()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n84(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.find()}, Rt.Fun.array.find(), {==}, {==}, {==})

def cell.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.cell()}) == Some{Rt.Fun.array.cell()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n85(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.cell()}, Rt.Fun.array.cell(), {==}, {==}, {==})

def fine.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.fine()}) == Some{Rt.Fun.array.fine()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n86(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.fine()}, Rt.Fun.array.fine(), {==}, {==}, {==})

def put.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.put()}) == Some{Rt.Fun.array.put()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n87(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.put()}, Rt.Fun.array.put(), {==}, {==}, {==})

def move.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.move()}) == Some{Rt.Fun.array.move()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n88(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.move()}, Rt.Fun.array.move(), {==}, {==}, {==})

def shape.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.shape()}) == Some{Rt.Fun.array.shape()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n89(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.shape()}, Rt.Fun.array.shape(), {==}, {==}, {==})

def high.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.high()}) == Some{Rt.Fun.array.high()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n90(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.high()}, Rt.Fun.array.high(), {==}, {==}, {==})

def gap.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.find.gap()}) == Some{Rt.Fun.array.find.gap()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n91(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.find.gap()}, Rt.Fun.array.find.gap(), {==}, {==}, {==})

def next.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.tidy.next()}) == Some{Rt.Fun.tidy.next()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n96(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.tidy.next()}, Rt.Fun.tidy.next(), {==}, {==}, {==})

def chunk.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.chunk()}) == Some{Rt.Fun.array.chunk()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n102(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.chunk()}, Rt.Fun.array.chunk(), {==}, {==}, {==})

def log.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.log()}) == Some{Rt.Fun.array.log()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n100(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.log()}, Rt.Fun.array.log(), {==}, {==}, {==})

def take.at(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Nt.Fun.find(F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.take()}) == Some{Rt.Fun.array.take()} : Maybe<&2, Nt.Fun>}:
  nth.found(Nu.n99(), F.Prog.funs(y, st, ps), Nt.Fn.rt{Rt.Rt.array.take()}, Rt.Fun.array.take(), {==}, {==}, {==})

def found(x: Ss.Fix) -> An.Node.found(Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      (node.at(y, st, ps), (join.at(y, st, ps), ((room.at(y, st, ps), (gap.at(y, st, ps), (next.at(y, st, ps), high.at(y, st, ps)))), ((all.at(y, st, ps), ((find.at(y, st, ps), old.at(y, st, ps)), move.at(y, st, ps))), (seal.at(y, st, ps), take.at(y, st, ps))))))

def leaf.found(x: Ss.Fix) -> An.Leaf.found(Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      (leaf.at(y, st, ps), (get.at(y, st, ps), ((find.at(y, st, ps), old.at(y, st, ps)), cell.at(y, st, ps))))

def get.found(x: Ss.Fix) -> Ace.Get.found(Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      (get.at(y, st, ps), ((find.at(y, st, ps), old.at(y, st, ps)), cell.at(y, st, ps)))

def set.found(x: Ss.Fix) -> As2.Set.found(Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      (set.at(y, st, ps), ((shape.at(y, st, ps), fine.at(y, st, ps)), ((copy.at(y, st, ps), ((room.at(y, st, ps), (gap.at(y, st, ps), (next.at(y, st, ps), high.at(y, st, ps)))), ((all.at(y, st, ps), ((find.at(y, st, ps), old.at(y, st, ps)), move.at(y, st, ps))), (put.at(y, st, ps), (seal.at(y, st, ps), take.at(y, st, ps)))))), (log.at(y, st, ps), (chunk.at(y, st, ps), ((room.at(y, st, ps), (gap.at(y, st, ps), (next.at(y, st, ps), high.at(y, st, ps)))), take.at(y, st, ps)))))))

def new.found(x: Ss.Fix) -> Aw.New.found(Ss.Fix.fs(x)):
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      (new.at(y, st, ps), ((shape.at(y, st, ps), fine.at(y, st, ps)), ((room.at(y, st, ps), (gap.at(y, st, ps), (next.at(y, st, ps), high.at(y, st, ps)))), ((fill.at(y, st, ps), put.at(y, st, ps)), (seal.at(y, st, ps), take.at(y, st, ps))))))
