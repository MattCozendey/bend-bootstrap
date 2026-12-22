# Build: the walk of a book, and what it links
# ============================================
#
# The walk with Book.get (../impl.bend). Its items, the oldest first, are the parts of the
# program that Walk.linked links (Nu.Parts.linked).

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../impl.bend as Bd
import ../spec.bend as Sp
import ../program.bend as Bp
import ./kit.bend as K
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ./walk_go.bend as G
import ./walk_ok.bend as O

# Objects
# -------

def Book.kn(b: Bd.Book) -> Bd.Known:
  match b:
    case Bd.Book{_, kn}:
      kn

# the object that the book b has for the home h
def Obj(b: Bd.Book, h: Nt.Home) -> Maybe<&2, Ob.Obj>:
  match b:
    case Bd.Book{ds, kn}:
      Sp.Made.obj(Sp.Made.book{kn}, h, ds)

def out.right(o: Bd.Out, +st: Bd.Book, -h: Nt.Home, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: Bd.Book -> Data, e: {obj(h) == Some{Bd.Out.obj(o)} : Maybe<&2, Ob.Obj>}, i: I(st)) -> G.Right(Bd.Book, Bd.Got{Some{o}, st}, h, obj, I):
  match o:
    case Bd.Out{_, _, _}:
      (e, i)

def made.right(m: Maybe<&2, Bk.Def>, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +s: Nt.Side, +k: List<&2, Word(8n)>, e: {Nm.Trie.get(Bk.Def, k, ds) == m : Maybe<&2, Bk.Def>}) ->
  G.Right(Bd.Book, Bd.Got{Bd.Known.made(m, kn, s), Bd.Book{ds, kn}}, Nt.Home.def{s, k}, g => Obj(Bd.Book{ds, kn}, g), y => {y == Bd.Book{ds, kn} : Bd.Book}):
  match m:
    case Some{+d}:
      out.right(Bd.Known.out(kn, s, d), Bd.Book{ds, kn}, Nt.Home.def{s, k}, g => Obj(Bd.Book{ds, kn}, g), y => {y == Bd.Book{ds, kn} : Bd.Book},
        (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, ds), Some{d}, e) : {Sp.Def.obj(kn, s, _) == Some{Bd.Out.obj(Bd.Known.out(kn, s, d))} : Maybe<&2, Ob.Obj>}; {==}), {==})
    case None{}:
      ((%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, ds), None{}, e) : {Sp.Def.obj(kn, s, _) == None{} : Maybe<&2, Ob.Obj>}; {==}), {==})

def get.of(x: Bd.Book, h: Nt.Home) -> G.Right(Bd.Book, Bd.Book.get(x, h), h, g => Obj(x, g), y => {y == x : Bd.Book}):
  match x h:
    case Bd.Book{+ds, +kn} Nt.Home.def{+s, +k}:
      made.right(Nm.Trie.get(Bk.Def, k, ds), ds, kn, s, k, {==})
    case Bd.Book{_, _} Nt.Home.rt{}:
      ({==}, {==})

# Book.get gives the object of a home, and leaves the book as it is
def get.right(+x: Bd.Book, +st: Bd.Book, +h: Nt.Home, i: {st == x : Bd.Book}) -> G.Right(Bd.Book, Bd.Book.get(st, h), h, g => Obj(x, g), y => {y == x : Bd.Book}):
  %Equal.sym(Bd.Book, st, x, i) : G.Right(Bd.Book, Bd.Book.get(_, h), h, g => Obj(x, g), y => {y == x : Bd.Book})
  get.of(x, h)

def known.if(m: Maybe<&2, Bk.Def>, -kn: Bd.Known, -s: Nt.Side, -o: Ob.Obj, e: {Sp.Def.obj(kn, s, m) == Some{o} : Maybe<&2, Ob.Obj>}) -> H.True(Maybe.is_some(&2, Bk.Def, m)):
  match m:
    case None{}:
      Empty.absurd(H.True(Maybe.is_some(&2, Bk.Def, None{})), {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, Ob.Obj> -> Type}(_); Unit{}) : Empty})
    case Some{value}:
      {==}

# a home with an object is a side of a def
def known.of(x: Bd.Book, h: Nt.Home, -o: Ob.Obj, e: {Obj(x, h) == Some{o} : Maybe<&2, Ob.Obj>}) -> H.True(Bp.Home.is_known(h, Bd.Book.defs(x))):
  match x:
    case Bd.Book{ds, kn}:
      match h:
        case Nt.Home.def{s, k}:
          +k = k
          known.if(Nm.Trie.find(Bk.Def, ds, U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), k), kn, s, o, e)
        case Nt.Home.rt{}:
          Empty.absurd(H.True(Bp.Home.is_known(Nt.Home.rt{}, Bd.Book.defs(Bd.Book{ds, kn}))), {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, Ob.Obj> -> Type}(_); Unit{}) : Empty})

# FACT: what the walk of the book b from the homes ss gives (walk_ok.bend)
def book.walk(+b: Bd.Book, +ss: List<&2, Nt.Home>) -> O.Walked(Bd.Book, Bd.Program.walk(~Bd.Book, ~Bd.Book.get, Bd.Book.defs(b), ss, b), ss, g => Obj(b, g), y => {y == b : Bd.Book}):
  O.walk.ok(~Bd.Book, ~Bd.Book, ~Bd.Book.get, ~(x => st => {st == x : Bd.Book}), ~(x => h => Obj(x, h)), ~(x => Bd.Book.defs(x)), ~(+x => +st => +h => i => get.right(x, st, h, i)), ~(+x => +h => +o => e => known.of(x, h, o, e)), b, ss, b, {==})

# Parts
# -----

# the items qs as parts, the oldest first, then r
def Items.parts(qs: List<&2, H.Item>, r: List<&2, Nu.Part>) -> List<&2, Nu.Part>:
  match qs:
    case Nil{}:
      r
    case Con{H.Item{s, k, v}, rest}:
      Items.parts(rest, Con{Nu.Part{Nt.Home.def{s, k}, S.Seen.obj(v)}, r})

# each item of ms is in qs
def Found(ms: List<&2, H.Item>, -qs: List<&2, H.Item>) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, v}, rest}:
      K.P2({H.Items.find(qs, Nt.Home.def{s, k}) == Some{v} : Maybe<&2, Bd.Seen>}, Found(rest, qs))

def found.keep(ms: List<&2, H.Item>, +new: List<&2, H.Item>, +qs: List<&2, H.Item>, +f: S.Fresh(new, qs), h: Found(ms, qs)) -> Found(ms, S.more(new, qs)):
  match ms:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      match head:
        case H.Item{s, k, v}:
          match h:
            case Tuple{fst, snd}:
              Tuple{S.find.keep(new, qs, Nt.Home.def{s, k}, v, f, fst), found.keep(tail, new, qs, f, snd)}

def found.all(qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, h: S.Items.ok(qs, ss, obj)) -> Found(qs, qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (_, (n, (_, (_, o)))) = h
      (G.item.found(s, k, v, rest), found.keep(rest, [H.Item{s, k, v}], rest, (n, Unit{}), found.all(rest, ss, obj, o)))

def edits.same(qs: List<&2, H.Item>, +all: List<&2, H.Item>, +r: List<&2, Nu.Part>, f: Found(qs, all)) -> {Bd.Edits.new(H.Items.homes(qs), H.Items.table(all), Nu.Parts.edits(r)) == Nu.Parts.edits(Items.parts(qs, r)) : List<&2, Lk.Edit>}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, Bd.Seen{+o, +j, +p}}, +rest}:
      (a, b) = f
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +e = {Equal.trans(Maybe<&2, Bd.Seen>, Lk.Homes.get(Bd.Seen, h, H.Items.table(all)), H.Items.find(all, h), Some{Bd.Seen{o, j, p}}, H.table.find(all, h), a) : {Lk.Homes.get(Bd.Seen, h, H.Items.table(all)) == Some{Bd.Seen{o, j, p}} : Maybe<&2, Bd.Seen>}}
      %Equal.sym(Maybe<&2, Bd.Seen>, Lk.Homes.get(Bd.Seen, h, H.Items.table(all)), Some{Bd.Seen{o, j, p}}, e) :
        {Bd.Edits.new(H.Items.homes(rest), H.Items.table(all), Con{Lk.Edit{h, None{}, Bd.Seen.obj(_)}, Nu.Parts.edits(r)}) == Nu.Parts.edits(Items.parts(rest, Con{Nu.Part{h, o}, r})) : List<&2, Lk.Edit>}
      edits.same(rest, all, Con{Nu.Part{h, o}, r}, b)

def step.same(s: Lk.Step) -> {Bd.Step.linked(s) == Nu.Step.linked(s) : Lk.Linked}:
  match s:
    case Lk.Step{l, ps, fs, bs, over, all}:
      {==}

# FACT: the walk links the program of its items
def linked.same(w: Bd.Walk<Bd.Book>, +rt: Ob.Obj, +qs: List<&2, H.Item>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, Ob.Obj>, -I: Bd.Book -> Data, h: O.Ended(Bd.Book, w, ss, obj, I, qs)) -> {Bd.Walk.linked(w, rt) == Nu.Parts.linked(rt, Items.parts(qs, Nil{})) : Lk.Linked}:
  match w:
    case Bd.Walk{+ns, +hs, +k, +ts, +st}:
      (e1, (_, (e3, (_, (io, _))))) = h
      +es = Nu.Parts.edits(Items.parts(qs, Nil{}))
      %Equal.sym(Lk.Homes<Bd.Seen>, hs, H.Items.table(qs), e1) : {Bd.Walk.linked(Bd.Walk{ns, _, k, ts, st}, rt) == Nu.Parts.linked(rt, Items.parts(qs, Nil{})) : Lk.Linked}
      %Equal.sym(List<&2, Nt.Home>, ts, H.Items.homes(qs), e3) : {Bd.Walk.linked(Bd.Walk{ns, H.Items.table(qs), k, _, st}, rt) == Nu.Parts.linked(rt, Items.parts(qs, Nil{})) : Lk.Linked}
      %Equal.sym(List<&2, Lk.Edit>, Bd.Edits.new(H.Items.homes(qs), H.Items.table(qs), Nil{}), es, edits.same(qs, qs, Nil{}, found.all(qs, ss, obj, io))) : {Bd.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, _)) == Nu.Parts.linked(rt, Items.parts(qs, Nil{})) : Lk.Linked}
      step.same(Lk.Linked.step(Lk.Linked.empty(), rt, es))
