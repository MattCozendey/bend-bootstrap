# The homes of a pair are those of a program of its book
# ======================================================
#
# The program of a pair has the homes of the walk of its book (Walk.homes and Book.homes of ../make.bend). FACT ok: they are homes of a program of this
# book (Homes.are_ok). FACT is_ok: so this program is well formed, when the bytes of the book are read and are few, as the laws of the build of the
# WASM module ask (../../Wasm/proof.bend). rt: the object of the runtime; it can be any one here.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Select/impl.bend as Sl
import ../../Wasm/tuning.bend as Tune
import ../../Wasm/Build/impl.bend as Bui
import ../../Wasm/Build/proofs/walk_book.bend as Wb
import ../../Wasm/Build/proofs/walk_prog.bend as Wp
import ../../Wasm/Link/impl.bend as Lk
import ../../Wasm/Object/impl.bend as Ob
import ../../shared/walk.bend as Wk
import ../../shared/proofs/build.bend as Sb
import ../../shared/proofs/walk_homes.bend as H
import ../../shared/proofs/walk_ok.bend as O
import ../../shared/proofs/walk_prog.bend as P

def Hs() -> Data:
  List<&2, Nt.Home>

def Known(+n: Nat, +ds: List<&2, Bk.Def>) -> Bd.Known:
  Bd.Known.of(~Tune.limits(), n, ds)

def Walk.homes(w: Wk.Walk<Bd.Book, Ob.Obj>) -> Hs():
  match w:
    case Wk.Walk{_, _, _, ts, _}:
      ts

# the walk of ../make.bend. ss: the homes that start it
def The.walk(+ss: Hs(), +n: Nat, +ds: List<&2, Bk.Def>) -> Wk.Walk<Bd.Book, Ob.Obj>:
  Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Defs.of(ds), ss, Bd.Book{Bd.Defs.of(ds), Known(n, ds)})

# Book.homes of ../make.bend
def Book.homes(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> Hs():
  Walk.homes(The.walk(Bui.Obj.homes(Lk.Runtime.with(rt, Bd.Start.funs(Known(n, ds)))), n, ds))

# the walk ended with the items qs
def ended(w: Wk.Walk<Bd.Book, Ob.Obj>, +rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +qs: List<&2, H.Item<Ob.Obj>>,
  h: O.Ended(Ob.Obj, Bui.Obj.homes, Bd.Book, w, Wp.Start.homes(rt, Known(n, ds)), g => Wp.The.obj(n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Known(n, ds)} : Bd.Book}, qs)) -> Bp.Homes.are_ok(~Tune.limits(), n, ds, Walk.homes(w)):
  match w:
    case Wk.Walk{ns, hs, k, +ts, st}:
      (_, (_, (e, (_, f)))) = h
      %Equal.sym(Hs(), ts, H.Items.homes(Ob.Obj, qs), e) : Bp.Homes.are_ok(~Tune.limits(), n, ds, _)
      P.new.ok(~Tune.limits(), ~Ob.Obj, ~Bui.Obj.homes, ~Ob.Obj.of, ~Wp.names, qs, n, ds, Wp.Start.homes(rt, Known(n, ds)), P.start.named(~Tune.limits(), ~Ob.Obj, ~Wp.Start.of, ~Wp.start.names, rt, n, ds), f)

def walked(+w: Wk.Walk<Bd.Book, Ob.Obj>, +rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>,
  h: O.Walked(Ob.Obj, Bui.Obj.homes, Bd.Book, w, Wp.Start.homes(rt, Known(n, ds)), g => Wp.The.obj(n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Known(n, ds)} : Bd.Book})) -> Bp.Homes.are_ok(~Tune.limits(), n, ds, Walk.homes(w)):
  (+qs, x) = h
  ended(w, rt, n, ds, qs, x)

# FACT
def ok(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>) -> Bp.Homes.are_ok(~Tune.limits(), n, ds, Book.homes(rt, n, ds)):
  +w = {The.walk(Wp.Start.homes(rt, Known(n, ds)), n, ds) : Wk.Walk<Bd.Book, Ob.Obj>}
  %Equal.sym(List<&2, Nt.Fun>, Bd.Start.funs(Known(n, ds)), Sl.Home.funs(~Tune.limits(), Bp.Start.blocks(~Tune.limits(), Known(n, ds))), P.start.same(~Tune.limits(), Known(n, ds))) :
    Bp.Homes.are_ok(~Tune.limits(), n, ds, Walk.homes(The.walk(Bui.Obj.homes(Lk.Runtime.with(rt, _)), n, ds)))
  walked(w, rt, n, ds,
    (%Wp.obj.is(n, ds) : O.Walked(Ob.Obj, Bui.Obj.homes, Bd.Book, w, Wp.Start.homes(rt, Known(n, ds)), g => _(g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Known(n, ds)} : Bd.Book});
      Wb.defs.walk(Bd.Defs.of(ds), Known(n, ds), Wp.Start.homes(rt, Known(n, ds)))))

# FACT. Bp.Book.prog with these homes is Book.prog of ../make.bend
def is_ok(+rt: Ob.Obj, +n: Nat, +ds: List<&2, Bk.Def>, +p: List<&2, Word(8n)>, read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, few: {Bd.Bytes.are_few(p, 0) == True{} : Bool}) ->
  {Fs.Prog.is_ok(Bp.Book.prog(~Tune.limits(), n, ds, Book.homes(rt, n, ds))) == True{} : Bool}:
  Bp.prog.is_ok(~Tune.limits(), n, ds, Sb.small(p, ds, read, few), Book.homes(rt, n, ds), ok(rt, n, ds))
