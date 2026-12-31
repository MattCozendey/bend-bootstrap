# The program of a pair is a program of its book
# ==============================================
#
# ../make.bend takes the homes that the walk of the module has. They are there once, and with the start they have each home that they name:
# so what the compiler proves of Build's program (Homes.are_ok) holds for the program of the roles, for every book.

import Base
import ../../Wasm/tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../shared/walk.bend as Wk
import ../../shared/proofs/walk_homes.bend as H
import ../../shared/proofs/walk_ok.bend as O
import ../../shared/proofs/walk_prog.bend as P
import ../../shared/proofs/walk_book.bend as Swb
import ../../Wasm/Object/impl.bend as Ob
import ../../Wasm/Link/impl.bend as Lk
import ../../Wasm/Build/impl.bend as Bui
import ../../Wasm/Build/proofs/walk_book.bend as Wb
import ../../Wasm/Build/proofs/walk_prog.bend as W
import ../make.bend as M

def Kn(+n: Nat, +ds: List<&2, Bk.Def>) -> Bd.Known:
  Bd.Known.of(~Tune.limits(), n, ds)

def The.walk(+n: Nat, +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>) -> Wk.Walk<Bd.Book, Ob.Obj>:
  Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Defs.of(ds), ss, Bd.Book{Bd.Defs.of(ds), Kn(n, ds)})

def Same.book(+n: Nat, +ds: List<&2, Bk.Def>, y: Bd.Book, q: List<&2, H.Item<Ob.Obj>>) -> Data:
  {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)} : Bd.Book}

def Ended(+n: Nat, +ds: List<&2, Bk.Def>, +rt: Ob.Obj, +w: Wk.Walk<Bd.Book, Ob.Obj>, +qs: List<&2, H.Item<Ob.Obj>>) -> Data:
  O.Ended(Ob.Obj, Bui.Obj.homes, Bd.Book, w, W.Start.homes(rt, Kn(n, ds)), g => W.The.obj(n, ds, g), y => q => Same.book(n, ds, y, q), qs)

# the homes that came are those of the items
def ended.homes(+n: Nat, +ds: List<&2, Bk.Def>, +rt: Ob.Obj, w: Wk.Walk<Bd.Book, Ob.Obj>, +qs: List<&2, H.Item<Ob.Obj>>, h: Ended(n, ds, rt, w, qs)) -> {M.Walk.homes(w) == H.Items.homes(Ob.Obj, qs) : List<&2, Nt.Home>}:
  match w h:
    case Wk.Walk{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{e, _}}}:
      e

def items.ok(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +qs: List<&2, H.Item<Ob.Obj>>, f: O.Facts(Ob.Obj, Bui.Obj.homes, qs, W.Start.homes(rt, Kn(n, ds)), g => W.The.obj(n, ds, g))) -> Bp.Homes.are_ok(~Tune.limits(), n, ds, H.Items.homes(Ob.Obj, qs)):
  P.new.ok(~Tune.limits(), ~Ob.Obj, ~Bui.Obj.homes, ~Ob.Obj.of, ~W.names, qs, n, ds, W.Start.homes(rt, Kn(n, ds)), P.start.named(~Tune.limits(), ~Ob.Obj, ~W.Start.of, ~W.start.names, rt, n, ds), f)

def walked.ok(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +w: Wk.Walk<Bd.Book, Ob.Obj>, h: O.Walked(Ob.Obj, Bui.Obj.homes, Bd.Book, w, W.Start.homes(rt, Kn(n, ds)), g => W.The.obj(n, ds, g), y => q => Same.book(n, ds, y, q))) -> Bp.Homes.are_ok(~Tune.limits(), n, ds, M.Walk.homes(w)):
  (+qs, +x) = h
  %Equal.sym(List<&2, Nt.Home>, M.Walk.homes(w), H.Items.homes(Ob.Obj, qs), ended.homes(n, ds, rt, w, qs, x)) : Bp.Homes.are_ok(~Tune.limits(), n, ds, _)
  items.ok(rt, n, ds, qs, Swb.ended.facts(Ob.Obj, Bui.Obj.homes, Bd.Book, w, W.Start.homes(rt, Kn(n, ds)), g => W.The.obj(n, ds, g), y => q => Same.book(n, ds, y, q), qs, x))

# a walk from the runtime rt, which Bend must not evaluate, with the functions that start the program
def walk.ok(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> Bp.Homes.are_ok(~Tune.limits(), n, ds, M.Walk.homes(The.walk(n, ds, W.Start.homes(rt, Kn(n, ds))))):
  walked.ok(rt, n, ds, The.walk(n, ds, W.Start.homes(rt, Kn(n, ds))),
    (%W.obj.is(n, ds) : O.Walked(Ob.Obj, Bui.Obj.homes, Bd.Book, The.walk(n, ds, W.Start.homes(rt, Kn(n, ds))), W.Start.homes(rt, Kn(n, ds)), g => _(g), y => q => Same.book(n, ds, y, q));
      Wb.defs.walk(Bd.Defs.of(ds), Kn(n, ds), W.Start.homes(rt, Kn(n, ds)))))

def From(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Nt.Home>:
  M.Walk.homes(The.walk(n, ds, Bui.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(Kn(n, ds))))))

def from.ok(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> Bp.Homes.are_ok(~Tune.limits(), n, ds, From(rt, n, ds)):
  %Equal.sym(List<&2, Nt.Fun>, Bd.Start.funs(Kn(n, ds)), Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Kn(n, ds))), P.start.same(~Tune.limits(), Kn(n, ds))) :
    Bp.Homes.are_ok(~Tune.limits(), n, ds, M.Walk.homes(The.walk(n, ds, Bui.Obj.homes(Lk.Runtime.with(rt, _)))))
  walk.ok(rt, n, ds)

# the homes of the pair
def The.homes(+n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Nt.Home>:
  M.Book.homes(Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds))

# LAW: they are a program of the book, whatever the book is
def book.ok(+n: Nat, +ds: List<&2, Bk.Def>) -> Bp.Homes.are_ok(~Tune.limits(), n, ds, The.homes(n, ds)):
  from.ok(Bui.Own.runtime(Bd.Own{}), n, ds)

# LAW: the program of the pair is Build's program with these homes
def book.prog(+n: Nat, +ds: List<&2, Bk.Def>) -> {M.Book.prog(n, ds) == Bp.Book.prog(~Tune.limits(), n, ds, The.homes(n, ds)) : Fs.Prog}:
  {==}
