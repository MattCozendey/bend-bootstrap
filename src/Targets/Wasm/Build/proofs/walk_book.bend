# Build: the walk of a book, and what it links
# ============================================
#
# The walk with Book.get (../impl.bend). Its items, the oldest first, are the parts of the
# program that Walk.linked links (Nu.Parts.linked).

import Base
import ../../tuning.bend as Tune
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../../shared/homes.bend as Hm
import ../../../shared/label.bend as Lb
import ../../Link/numbers.bend as Nu
import ../../../../Compiler/Build/impl.bend as Bd
import ../spec.bend as Sp
import ../../../../Compiler/Build/program.bend as Bp
import ../../../../Compiler/Build/proofs/kit.bend as K
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_step.bend as S
import ../../../shared/proofs/walk_go.bend as G
import ../../../shared/proofs/walk_ok.bend as O
import ../impl.bend as Bui
import ../../../shared/walk.bend as Wk
import ../../../shared/proofs/walk_book.bend as Swb
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../shared/parts.bend as Pt
import ../../../shared/backend.bend as Be

# Objects
# -------

# the object that the book b has for the home h
def Obj(b: Bd.Book, h: Nt.Home) -> Maybe<&2, Ob.Obj>:
  Swb.Obj(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, b, h)

def def.obj.eq(+kn: Bd.Known, +s: Nt.Side, d: Maybe<&2, Bk.Def>) -> {Swb.Def.obj(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, kn, s, d) == Sp.Def.obj(kn, s, d) : Maybe<&2, Ob.Obj>}:
  match d:
    case Some{+d0}:
      {==}
    case None{}:
      {==}

# FACT: what the walk of the book b from the homes ss gives (walk_ok.bend)
def book.walk(+b: Bd.Book, +ss: List<&2, Nt.Home>) -> O.Walked(Ob.Obj, Bui.Obj.homes, Bd.Book, Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, Bd.Book.defs(b), ss, b), ss, g => Obj(b, g), y => q => {y == b : Bd.Book}):
  O.walk.ok(~Ob.Obj, ~Bui.Obj.homes, ~Bd.Book, ~Bd.Book, ~Bui.Book.get, ~(x => st => q => {st == x : Bd.Book}),
    ~(x => h => Obj(x, h)), ~(x => Bd.Book.defs(x)),
    ~(+x => +st => +h => +p => +qs => i => Swb.get.right(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, x, st, h, p, qs, i)),
    ~(+x => +h => S.known.or(Ob.Obj, Obj(x, h), Bp.Home.is_known(h, Bd.Book.defs(x)), +o => e => Swb.known.of(~Tune.limits(), ~Ob.Obj, ~Ob.Obj.of, x, h, o, e))),
    b, ss, b, {==})

# the same with the parts of the book
def defs.walk(+t: Nm.Trie<Bk.Def>, +kn: Bd.Known, +ss: List<&2, Nt.Home>) -> O.Walked(Ob.Obj, Bui.Obj.homes, Bd.Book, Wk.Program.walk(~Bd.Book, ~Ob.Obj, ~Bui.Obj.homes, ~Bui.Book.get, t, ss, Bd.Book{t, kn}), ss, g => Obj(Bd.Book{t, kn}, g), y => q => {y == Bd.Book{t, kn} : Bd.Book}):
  book.walk(Bd.Book{t, kn}, ss)

# Parts
# -----

# the items qs as parts, the oldest first, then r
def Items.parts(qs: List<&2, H.Item<Ob.Obj>>, r: List<&2, Nu.Part>) -> List<&2, Nu.Part>:
  match qs:
    case Nil{}:
      r
    case Con{H.Item{s, k, v}, rest}:
      Items.parts(rest, Con{Pt.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)}, r})

def edits.same(qs: List<&2, H.Item<Ob.Obj>>, +all: List<&2, H.Item<Ob.Obj>>, +r: List<&2, Nu.Part>, f: Swb.Found(Ob.Obj, qs, all)) -> {Bui.Edits.new(H.Items.homes(Ob.Obj, qs), H.Items.table(Ob.Obj, all), Nu.Parts.edits(r)) == Nu.Parts.edits(Items.parts(qs, r)) : List<&2, Be.Edit<Ob.Obj>>}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, Wk.Seen{+o, +j, +p}}, +rest}:
      (a, b) = f
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +e = {Equal.trans(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, all)), H.Items.find(Ob.Obj, all, h), Some{Wk.Seen{o, j, p}}, H.table.find(Ob.Obj, all, h), a) : {Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, all)) == Some{Wk.Seen{o, j, p}} : Maybe<&2, Wk.Seen<Ob.Obj>>}}
      %Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, H.Items.table(Ob.Obj, all)), Some{Wk.Seen{o, j, p}}, e) :
        {Bui.Edits.new(H.Items.homes(Ob.Obj, rest), H.Items.table(Ob.Obj, all), Con{Be.Edit{h, None{}, Wk.Seen.obj(Ob.Obj, _)}, Nu.Parts.edits(r)}) == Nu.Parts.edits(Items.parts(rest, Con{Pt.Part{h, o}, r})) : List<&2, Be.Edit<Ob.Obj>>}
      edits.same(rest, all, Con{Pt.Part{h, o}, r}, b)

def edits.all(+qs: List<&2, H.Item<Ob.Obj>>, f: Swb.Found(Ob.Obj, qs, qs)) -> {Bui.Edits.new(H.Items.homes(Ob.Obj, qs), H.Items.table(Ob.Obj, qs), Nil{}) == Nu.Parts.edits(Items.parts(qs, Nil{})) : List<&2, Be.Edit<Ob.Obj>>}:
  edits.same(qs, qs, Nil{}, f)

# Bend would evaluate the linker to compare two forms of a program. So the two are taken
# apart, and Bend finds that their parts are written alike
def Linked.same(c: Lk.Linked, d: Lk.Linked) -> Data:
  match c d:
    case Lk.Linked{+a1, +a2, +a3, +a4, +a5} Lk.Linked{+b1, +b2, +b3, +b4, +b5}:
      H.P5({a1 == b1 : Ob.Obj}, {a2 == b2 : Hm.Homes<Lk.Member>}, {a3 == b3 : Lb.Labels}, {a4 == b4 : Nat}, {a5 == b5 : Lk.Pages})

def linked.eq(c: Lk.Linked, d: Lk.Linked, h: Linked.same(c, d)) -> {c == d : Lk.Linked}:
  match c d:
    case Lk.Linked{+a1, +a2, +a3, +a4, +a5} Lk.Linked{+b1, +b2, +b3, +b4, +b5}:
      (e1, (e2, (e3, (e4, e5)))) = h
      %e1 : {Lk.Linked{a1, a2, a3, a4, a5} == Lk.Linked{_, b2, b3, b4, b5} : Lk.Linked}
      %e2 : {Lk.Linked{a1, a2, a3, a4, a5} == Lk.Linked{a1, _, b3, b4, b5} : Lk.Linked}
      %e3 : {Lk.Linked{a1, a2, a3, a4, a5} == Lk.Linked{a1, a2, _, b4, b5} : Lk.Linked}
      %e4 : {Lk.Linked{a1, a2, a3, a4, a5} == Lk.Linked{a1, a2, a3, _, b5} : Lk.Linked}
      %e5 : {Lk.Linked{a1, a2, a3, a4, a5} == Lk.Linked{a1, a2, a3, a4, _} : Lk.Linked}
      {==}

# what the linker makes of the edits es, from nothing
def Made(rt: Ob.Obj, es: List<&2, Be.Edit<Ob.Obj>>) -> Lk.Linked:
  Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, es))

def walk.made(+ns: List<&2, Bd.Want>, +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +k: Nat, +ts: List<&2, Nt.Home>, +st: Bd.Book, +rt: Ob.Obj) -> {Made(rt, Bui.Edits.new(ts, hs, Nil{})) == Bui.Walk.linked(Wk.Walk{ns, hs, k, ts, st}, rt) : Lk.Linked}:
  linked.eq(Made(rt, Bui.Edits.new(ts, hs, Nil{})), Bui.Walk.linked(Wk.Walk{ns, hs, k, ts, st}, rt), ({==}, ({==}, ({==}, ({==}, {==})))))

def parts.made(+rt: Ob.Obj, +ps: List<&2, Nu.Part>) -> {Made(rt, Nu.Parts.edits(ps)) == Nu.Parts.linked(rt, ps) : Lk.Linked}:
  linked.eq(Made(rt, Nu.Parts.edits(ps)), Nu.Parts.linked(rt, ps), ({==}, ({==}, ({==}, ({==}, {==})))))

# FACT: the walk links the program of its items
def linked.same(w: Wk.Walk<Bd.Book, Ob.Obj>, +rt: Ob.Obj, +qs: List<&2, H.Item<Ob.Obj>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: Bd.Book -> List<&2, H.Item<Ob.Obj>> -> Data, h: O.Ended(Ob.Obj, Bui.Obj.homes, Bd.Book, w, ss, obj, I, qs)) -> {Bui.Walk.linked(w, rt) == Nu.Parts.linked(rt, Items.parts(qs, Nil{})) : Lk.Linked}:
  match w:
    case Wk.Walk{+ns, +hs, +k, +ts, +st}:
      (e1, (_, (e3, (_, (io, _))))) = h
      %parts.made(rt, Items.parts(qs, Nil{})) : {Bui.Walk.linked(Wk.Walk{ns, hs, k, ts, st}, rt) == _ : Lk.Linked}
      %walk.made(ns, hs, k, ts, st, rt) : {_ == Made(rt, Nu.Parts.edits(Items.parts(qs, Nil{}))) : Lk.Linked}
      %Equal.sym(Hm.Homes<Wk.Seen<Ob.Obj>>, hs, H.Items.table(Ob.Obj, qs), e1) : {Made(rt, Bui.Edits.new(ts, _, Nil{})) == Made(rt, Nu.Parts.edits(Items.parts(qs, Nil{}))) : Lk.Linked}
      %Equal.sym(List<&2, Nt.Home>, ts, H.Items.homes(Ob.Obj, qs), e3) : {Made(rt, Bui.Edits.new(_, H.Items.table(Ob.Obj, qs), Nil{})) == Made(rt, Nu.Parts.edits(Items.parts(qs, Nil{}))) : Lk.Linked}
      %edits.all(qs, Swb.found.all(Ob.Obj, Bui.Obj.homes, qs, ss, obj, io)) : {Made(rt, Bui.Edits.new(H.Items.homes(Ob.Obj, qs), H.Items.table(Ob.Obj, qs), Nil{})) == Made(rt, _) : Lk.Linked}
      {==}
