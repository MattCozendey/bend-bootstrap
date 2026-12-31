# The bodies of a book for many lanes are those of its homes
# ==========================================================
#
# As walk_prog.bend says it for ../impl.bend: the walk takes the newest home first, and behind all homes stand the runtime and the start.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bp
import ../../../shared/walk.bend as Wk
import ../../../shared/homes.bend as Wl
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_step.bend as S
import ../../../shared/proofs/walk_ok.bend as O
import ../../../shared/proofs/walk_book.bend as Wb
import ../../../shared/proofs/walk_prog.bend as P
import ../../Code/impl.bend as Cd
import ../impl.bend as Bui
import ../group.bend as Bg
import ./walk_prog.bend as Wp
import ./lanes_made.bend as M

def Bs() -> Data:
  List<&2, Cd.Body>

# the objects of the parts ps, and then r
def Parts.objs(ps: List<&2, Fs.Part>, r: Bs()) -> Bs():
  match ps:
    case Nil{}:
      r
    case Con{Fs.Part{_, bs}, rest}:
      List.append(&2, Cd.Body, Bg.Obj.of(bs), Parts.objs(rest, r))

def Homes.parts(+hs: List<&2, Nt.Home>, +n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fs.Part>:
  Bp.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds))

def part.bodies(m: Maybe<&2, Bk.Def>, +s: Nt.Side, +k: List<&2, Word(8n)>, +kn: Bd.Known, +o: Bs(), +ps: List<&2, Fs.Part>, +r: Bs(), e: {M.Def.obj(kn, s, m) == Some{o} : Maybe<&2, Bs()>}) ->
  {List.append(&2, Cd.Body, o, Parts.objs(ps, r)) == Parts.objs(Bp.Part.con(~Tune.limits(), m, Nt.Home.def{s, k}, s, kn, ps), r) : Bs()}:
  match m:
    case Some{+d}:
      %Equal.sym(Bs(), o, Bg.Obj.of(Bp.Def.blocks(~Tune.limits(), kn, s, d)), M.obj.blocks(kn, s, d, o, e)) : {List.append(&2, Cd.Body, _, Parts.objs(ps, r)) == List.append(&2, Cd.Body, Bg.Obj.of(Bp.Def.blocks(~Tune.limits(), kn, s, d)), Parts.objs(ps, r)) : Bs()}
      {==}
    case None{}:
      K.none.some(Bs(), {List.append(&2, Cd.Body, o, Parts.objs(ps, r)) == Parts.objs(Bp.Part.con(~Tune.limits(), None{}, Nt.Home.def{s, k}, s, kn, ps), r) : Bs()}, o, e)

# the bodies of the items qs are those of their homes
def items.bodies(qs: List<&2, H.Item<Bs()>>, +all: List<&2, H.Item<Bs()>>, +n: Nat, +ds: List<&2, Bk.Def>, +r: Bs(), -ss: List<&2, Nt.Home>, h: S.Items.ok(Bs(), b => Bui.Bodies.homes(b), qs, ss, g => M.The(n, ds, g)), f: Wb.Found(Bs(), qs, all)) ->
  {Bui.Homes.bodies(H.Items.homes(Bs(), qs), H.Items.table(Bs(), all), r) == Parts.objs(Homes.parts(H.Items.homes(Bs(), qs), n, ds), r) : Bs()}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      (a, b) = f
      +g = {Nt.Home.def{s, k} : Nt.Home}
      +hs = H.Items.homes(Bs(), rest)
      +t = H.Items.table(Bs(), all)
      %Equal.sym(Maybe<&2, Wk.Seen<Bs()>>, Wl.Homes.get(Wk.Seen<Bs()>, g, t), Some{v}, Equal.trans(Maybe<&2, Wk.Seen<Bs()>>, Wl.Homes.get(Wk.Seen<Bs()>, g, t), H.Items.find(Bs(), all, g), Some{v}, H.table.find(Bs(), all, g), a)) :
        {List.append(&2, Cd.Body, Maybe.default(&2, Bs(), Wk.Seen.obj(Bs(), _), Nil{}), Bui.Homes.bodies(hs, t, r)) == Parts.objs(Homes.parts(Con{g, hs}, n, ds), r) : Bs()}
      %Equal.sym(Bs(), Maybe.default(&2, Bs(), Wk.Seen.obj(Bs(), Some{v}), Nil{}), S.Seen.obj(Bs(), v), Wp.seen.or(v)) : {List.append(&2, Cd.Body, _, Bui.Homes.bodies(hs, t, r)) == Parts.objs(Homes.parts(Con{g, hs}, n, ds), r) : Bs()}
      %Equal.sym(Bs(), Bui.Homes.bodies(hs, t, r), Parts.objs(Homes.parts(hs, n, ds), r), items.bodies(rest, all, n, ds, r, ss, o, b)) : {List.append(&2, Cd.Body, S.Seen.obj(Bs(), v), _) == Parts.objs(Homes.parts(Con{g, hs}, n, ds), r) : Bs()}
      part.bodies(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), s, k, Bd.Known.of(~Tune.limits(), n, ds), S.Seen.obj(Bs(), v), Homes.parts(hs, n, ds), r, e)

def walk.bodies(w: Wk.Walk<Bd.Book, Bs()>, +qs: List<&2, H.Item<Bs()>>, +n: Nat, +ds: List<&2, Bk.Def>, +r: Bs(), +ss: List<&2, Nt.Home>, -I: Bd.Book -> List<&2, H.Item<Bs()>> -> Data, h: O.Ended(Bs(), b => Bui.Bodies.homes(b), Bd.Book, w, ss, g => M.The(n, ds, g), I, qs)) ->
  {Bui.Walk.bodies(w, r) == Parts.objs(Homes.parts(H.Items.homes(Bs(), qs), n, ds), r) : Bs()}:
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +st}:
      (e1, (_, (e3, (_, (+io, _))))) = h
      %Equal.sym(Wl.Homes<Wk.Seen<Bs()>>, hs, H.Items.table(Bs(), qs), e1) : {Bui.Homes.bodies(ts, _, r) == Parts.objs(Homes.parts(H.Items.homes(Bs(), qs), n, ds), r) : Bs()}
      %Equal.sym(List<&2, Nt.Home>, ts, H.Items.homes(Bs(), qs), e3) : {Bui.Homes.bodies(_, H.Items.table(Bs(), qs), r) == Parts.objs(Homes.parts(H.Items.homes(Bs(), qs), n, ds), r) : Bs()}
      items.bodies(qs, qs, n, ds, r, ss, io, Wb.found.all(Bs(), b => Bui.Bodies.homes(b), qs, ss, g => M.The(n, ds, g), io))

# The program
# -----------

def Start(+n: Nat, +ds: List<&2, Bk.Def>) -> List<&2, Fl.Block>:
  Bp.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), n, ds))

# the bodies of the lane compiler are those of the homes hs, and hs is a program of the book
def Walked(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> Data:
  Sigma<&2, &2, List<&2, Nt.Home>, hs => K.P2(Bp.Homes.are_ok(~Tune.limits(), n, ds, hs),
    {Bg.Book.bodies(rt, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)) == Parts.objs(Homes.parts(hs, n, ds), Wp.Start.of(rt, Start(n, ds))) : Bs()})>

def walked.from(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>, +w: Wk.Walk<Bd.Book, Bs()>,
  h: O.Walked(Bs(), b => Bui.Bodies.homes(b), Bd.Book, w, Bui.Bodies.homes(Wp.Start.of(rt, Start(n, ds))), g => M.The(n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)} : Bd.Book})) ->
  Sigma<&2, &2, List<&2, Nt.Home>, hs => K.P2(Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), {Bui.Walk.bodies(w, Wp.Start.of(rt, Start(n, ds))) == Parts.objs(Homes.parts(hs, n, ds), Wp.Start.of(rt, Start(n, ds))) : Bs()})>:
  (+qs, +e) = h
  +st = Start(n, ds)
  +ss = Bui.Bodies.homes(Wp.Start.of(rt, st))
  (H.Items.homes(Bs(), qs), (M.new.ok(qs, n, ds, ss,
      P.start.named(~Tune.limits(), ~List<&2, Nt.Fun>, ~(x => fs => Bui.Bodies.homes(Bui.Funs.bodies(x, Bui.Funs.bodies(fs, Nil{})))), ~(+x => +fs => +s => +k => Wp.start.names(x, fs, s, k)), rt, n, ds),
      Wb.ended.facts(Bs(), b => Bui.Bodies.homes(b), Bd.Book, w, ss, g => M.The(n, ds, g), y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)} : Bd.Book}, qs, e)),
    walk.bodies(w, qs, n, ds, Wp.Start.of(rt, st), ss, y => q => {y == Bd.Book{Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), n, ds)} : Bd.Book}, e)))

# LAW: the walk of the lane compiler. rt stays abstract here, so that nobody evaluates the runtime
def walked(+rt: List<&2, Nt.Fun>, +n: Nat, +ds: List<&2, Bk.Def>) -> Walked(rt, n, ds):
  +kn = Bd.Known.of(~Tune.limits(), n, ds)
  +b = {Bd.Book{Bd.Defs.of(ds), kn} : Bd.Book}
  %Equal.sym(List<&2, Nt.Fun>, Bd.Start.funs(kn), Sl.Home.funs(~Tune.limits(), Start(n, ds)), P.start.same(~Tune.limits(), kn)) :
    Sigma<&2, &2, List<&2, Nt.Home>, hs => K.P2(Bp.Homes.are_ok(~Tune.limits(), n, ds, hs), {Bg.Start.bodies(Bui.Funs.bodies(rt, Bui.Funs.bodies(_, Nil{})), b) == Parts.objs(Homes.parts(hs, n, ds), Wp.Start.of(rt, Start(n, ds))) : Bs()})>
  walked.from(rt, n, ds, Wk.Program.walk(~Bd.Book, ~List<&2, Cd.Body>, ~Bui.Bodies.homes, ~Bg.Book.get, Bd.Defs.of(ds), Bui.Bodies.homes(Wp.Start.of(rt, Start(n, ds))), b), M.book.walk(b, Bui.Bodies.homes(Wp.Start.of(rt, Start(n, ds)))))
