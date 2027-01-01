# Build: the walk of a book
# =========================
#
# The walk with Book.get (../walk.bend), for any target: what it has of a home is the object of
# the blocks of its def (Bp.Def.blocks).

import Base
import ../../../Compiler/shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Drive/impl.bend as Dr
import ../../../Compiler/Select/impl.bend as Sl
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/program.bend as Bp
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Shared/proofs/kit.bend as Sk
import ../../../Shared/proofs/bools.bend as Boo
import ../walk.bend as Wk
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ./walk_go.bend as G
import ./walk_ok.bend as O

# Objects
# -------

# the object of the side s of a def of which kn is known
def Def.obj(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, kn: Bd.Known, s: Nt.Side, d: Maybe<&2, Bk.Def>) -> Maybe<&2, O>:
  match d:
    case Some{+d0}:
      Some{Wk.Out.obj(O, Wk.Known.out(~limits, ~O, ~of, kn, s, d0))}
    case None{}:
      None{}

# the object that the book b has for the home h
def Obj(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, b: Bd.Book, h: Nt.Home) -> Maybe<&2, O>:
  match b h:
    case Bd.Book{ds, kn} Nt.Home.def{s, k}:
      Def.obj(~limits, ~O, ~of, kn, s, Nm.Trie.get(Bk.Def, k, ds))
    case Bd.Book{_, _} Nt.Home.rt{}:
      None{}

def opt.blocks(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, o: Dr.Opt, -ks: List<&2, List<&2, Word(8n)>>) -> {Wk.Out.obj(O, Wk.Out.of(~limits, ~O, ~of, o, ks)) == of(Sl.Home.funs(~limits, Bp.Opt.blocks(o))) : O}:
  match o:
    case Dr.Opt{_, _}:
      {==}

def out.blocks(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, kn: Bd.Known, +s: Nt.Side, +d: Bk.Def) -> {Wk.Out.obj(O, Wk.Known.out(~limits, ~O, ~of, kn, s, d)) == of(Sl.Home.funs(~limits, Bp.Def.blocks(~limits, kn, s, d))) : O}:
  match kn:
    case Bd.Known{+n, +sg, +ifs, +fd}:
      opt.blocks(~limits, ~O, ~of, Bd.Def.opt(~limits, s, n, fd, sg, Bd.Scope.of(~limits, Bd.Def.names(d), ifs), Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), ifs)), d), Bd.Scope.names(Bd.Scope.of(~limits, Bd.Def.names(d), ifs)))

# FACT: the object o of a home is made of the blocks of its def
def obj.blocks(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, +kn: Bd.Known, +s: Nt.Side, +d: Bk.Def, +o: O, e: {Def.obj(~limits, ~O, ~of, kn, s, Some{d}) == Some{o} : Maybe<&2, O>}) -> {o == of(Sl.Home.funs(~limits, Bp.Def.blocks(~limits, kn, s, d))) : O}:
  %Sk.some.inj(O, Wk.Out.obj(O, Wk.Known.out(~limits, ~O, ~of, kn, s, d)), o, e) : {_ == of(Sl.Home.funs(~limits, Bp.Def.blocks(~limits, kn, s, d))) : O}
  out.blocks(~limits, ~O, ~of, kn, s, d)

# The walk
# --------

def out.right(-O: Data, o: Wk.Out<O>, +st: Bd.Book, -s: Nt.Side, -k: List<&2, Word(8n)>, -p: Maybe<&2, Nt.Home>, -qs: List<&2, H.Item<O>>, -obj: Nt.Home -> Maybe<&2, O>, -I: Bd.Book -> Data, e: {obj(Nt.Home.def{s, k}) == Some{Wk.Out.obj(O, o)} : Maybe<&2, O>}, i: I(st)) ->
  G.Right(O, Bd.Book, Wk.Got{Some{o}, st}, Nt.Home.def{s, k}, p, qs, obj, y => q => I(y)):
  match o:
    case Wk.Out{_, _, _}:
      (e, i)

def made.right(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, m: Maybe<&2, Bk.Def>, +ds: Nm.Trie<Bk.Def>, +kn: Bd.Known, +s: Nt.Side, +k: List<&2, Word(8n)>, -p: Maybe<&2, Nt.Home>, -qs: List<&2, H.Item<O>>, e: {Nm.Trie.get(Bk.Def, k, ds) == m : Maybe<&2, Bk.Def>}) ->
  G.Right(O, Bd.Book, Wk.Got{Wk.Known.made(~limits, ~O, ~of, m, kn, s), Bd.Book{ds, kn}}, Nt.Home.def{s, k}, p, qs, g => Obj(~limits, ~O, ~of, Bd.Book{ds, kn}, g), y => q => {y == Bd.Book{ds, kn} : Bd.Book}):
  match m:
    case Some{+d}:
      out.right(O, Wk.Known.out(~limits, ~O, ~of, kn, s, d), Bd.Book{ds, kn}, s, k, p, qs, g => Obj(~limits, ~O, ~of, Bd.Book{ds, kn}, g), y => {y == Bd.Book{ds, kn} : Bd.Book},
        (%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, ds), Some{d}, e) : {Def.obj(~limits, ~O, ~of, kn, s, _) == Some{Wk.Out.obj(O, Wk.Known.out(~limits, ~O, ~of, kn, s, d))} : Maybe<&2, O>}; {==}), {==})
    case None{}:
      ((%Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, ds), None{}, e) : {Def.obj(~limits, ~O, ~of, kn, s, _) == None{} : Maybe<&2, O>}; {==}), {==})

def get.of(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, x: Bd.Book, h: Nt.Home, -p: Maybe<&2, Nt.Home>, -qs: List<&2, H.Item<O>>) -> G.Right(O, Bd.Book, Wk.Book.get(~limits, ~O, ~of, x, h), h, p, qs, g => Obj(~limits, ~O, ~of, x, g), y => q => {y == x : Bd.Book}):
  match x h:
    case Bd.Book{+ds, +kn} Nt.Home.def{+s, +k}:
      made.right(~limits, ~O, ~of, Nm.Trie.get(Bk.Def, k, ds), ds, kn, s, k, p, qs, {==})
    case Bd.Book{_, _} Nt.Home.rt{}:
      ({==}, {==})

# Book.get gives the object of a home, and leaves the book as it is. This is an argument of a
# template, and such a term goes to the kernel in its normal form. There a rewrite has lost the
# type of its evidence. So the home is taken apart first: then this stays a call
def get.right(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, +x: Bd.Book, +st: Bd.Book, h: Nt.Home, -p: Maybe<&2, Nt.Home>, -qs: List<&2, H.Item<O>>, i: {st == x : Bd.Book}) -> G.Right(O, Bd.Book, Wk.Book.get(~limits, ~O, ~of, st, h), h, p, qs, g => Obj(~limits, ~O, ~of, x, g), y => q => {y == x : Bd.Book}):
  match h:
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Bd.Book, st, x, i) : G.Right(O, Bd.Book, Wk.Book.get(~limits, ~O, ~of, _, Nt.Home.def{s, k}), Nt.Home.def{s, k}, p, qs, g => Obj(~limits, ~O, ~of, x, g), y => q => {y == x : Bd.Book})
      get.of(~limits, ~O, ~of, x, Nt.Home.def{s, k}, p, qs)
    case Nt.Home.rt{}:
      %Equal.sym(Bd.Book, st, x, i) : G.Right(O, Bd.Book, Wk.Book.get(~limits, ~O, ~of, _, Nt.Home.rt{}), Nt.Home.rt{}, p, qs, g => Obj(~limits, ~O, ~of, x, g), y => q => {y == x : Bd.Book})
      get.of(~limits, ~O, ~of, x, Nt.Home.rt{}, p, qs)

def known.if(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, m: Maybe<&2, Bk.Def>, -kn: Bd.Known, -s: Nt.Side, -o: O, e: {Def.obj(~limits, ~O, ~of, kn, s, m) == Some{o} : Maybe<&2, O>}) -> Boo.True(Maybe.is_some(&2, Bk.Def, m)):
  match m:
    case None{}:
      Sk.none.some(O, Boo.True(Maybe.is_some(&2, Bk.Def, None{})), o, e)
    case Some{value}:
      {==}

# a home with an object is a side of a def
def known.of(~limits: Cfg.Limits, ~O: Data, ~of: List<&2, Nt.Fun> -> O, x: Bd.Book, h: Nt.Home, -o: O, e: {Obj(~limits, ~O, ~of, x, h) == Some{o} : Maybe<&2, O>}) -> Boo.True(Bp.Home.is_known(h, Bd.Book.defs(x))):
  match x h:
    case Bd.Book{ds, kn} Nt.Home.def{s, +k}:
      known.if(~limits, ~O, ~of, Nm.Trie.get(Bk.Def, k, ds), kn, s, o, e)
    case Bd.Book{ds, kn} Nt.Home.rt{}:
      Sk.none.some(O, Boo.True(Bp.Home.is_known(Nt.Home.rt{}, Bd.Book.defs(Bd.Book{ds, kn}))), o, e)

# FACT: what the walk of the book b from the homes ss gives (walk_ok.bend)
def book.walk(~limits: Cfg.Limits, ~O: Data, ~homes: O -> List<&2, Nt.Home>, ~of: List<&2, Nt.Fun> -> O, +b: Bd.Book, +ss: List<&2, Nt.Home>) ->
  O.Walked(O, homes, Bd.Book, Wk.Program.walk(~Bd.Book, ~O, ~homes, ~(st => h => Wk.Book.get(~limits, ~O, ~of, st, h)), Bd.Book.defs(b), ss, b), ss, g => Obj(~limits, ~O, ~of, b, g), y => q => {y == b : Bd.Book}):
  O.walk.ok(~O, ~homes, ~Bd.Book, ~Bd.Book, ~(st => h => Wk.Book.get(~limits, ~O, ~of, st, h)), ~(x => st => q => {st == x : Bd.Book}), ~(x => h => Obj(~limits, ~O, ~of, x, h)), ~(x => Bd.Book.defs(x)), ~(+x => +st => +h => +p => +qs => i => get.right(~limits, ~O, ~of, x, st, h, p, qs, i)),
    ~(+x => +h => S.known.or(O, Obj(~limits, ~O, ~of, x, h), Bp.Home.is_known(h, Bd.Book.defs(x)), +o => e => known.of(~limits, ~O, ~of, x, h, o, e))), b, ss, b, {==})

def ended.facts(-O: Data, -homes: O -> List<&2, Nt.Home>, -T: Data, w: Wk.Walk<T, O>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, -I: T -> List<&2, H.Item<O>> -> Data, -qs: List<&2, H.Item<O>>, h: O.Ended(O, homes, T, w, ss, obj, I, qs)) -> O.Facts(O, homes, qs, ss, obj):
  match w:
    case Wk.Walk{_, _, _, _, _}:
      (_, (_, (_, (_, f)))) = h
      f

# Items that are there
# --------------------

# each item of ms is in qs
def Found(-O: Data, ms: List<&2, H.Item<O>>, -qs: List<&2, H.Item<O>>) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{H.Item{s, k, v}, rest}:
      K.P2({H.Items.find(O, qs, Nt.Home.def{s, k}) == Some{v} : Maybe<&2, Wk.Seen<O>>}, Found(O, rest, qs))

def found.keep(-O: Data, ms: List<&2, H.Item<O>>, +new: List<&2, H.Item<O>>, +qs: List<&2, H.Item<O>>, +f: S.Fresh(O, new, qs), h: Found(O, ms, qs)) -> Found(O, ms, S.more(O, new, qs)):
  match ms:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (a, b) = h
      (S.find.keep(O, new, qs, Nt.Home.def{s, k}, v, f, a), found.keep(O, rest, new, qs, f, b))

def found.all(-O: Data, -homes: O -> List<&2, Nt.Home>, qs: List<&2, H.Item<O>>, -ss: List<&2, Nt.Home>, -obj: Nt.Home -> Maybe<&2, O>, h: S.Items.ok(O, homes, qs, ss, obj)) -> Found(O, qs, qs):
  match qs:
    case Nil{}:
      Unit{}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (_, (n, (_, (_, o)))) = h
      (G.item.found(O, s, k, v, rest), found.keep(O, rest, [H.Item{s, k, v}], rest, (n, Unit{}), found.all(O, homes, rest, ss, obj, o)))
