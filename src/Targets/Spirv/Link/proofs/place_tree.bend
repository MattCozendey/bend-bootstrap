import Base
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../shared/place.bend as Pl
import ../../../shared/proofs/place_names.bend as Pn
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk

# The places of the functions, from the tree of their sizes
# =========================================================

# reference sequential placement (used by proofs to reason about Bodies.places via tree.is)
def Places.of(bs: List<&2, Cd.Body>, +at: U32, t: Nm.Trie<U32>) -> Nm.Trie<U32>:
  match bs:
    case Nil{}:
      t
    case Con{Cd.Body{f, _, n, _}, rest}:
      Places.of(rest, U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t))

def run.same(bs: List<&2, Cd.Body>, +at: U32, +t: Nm.Trie<U32>) -> {Pn.Run(Lk.Bodies.parts(bs), at, t) == Places.of(bs, at, t) : Nm.Trie<U32>}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, _, +n, _}, +rest}:
      run.same(rest, U32.add(at, n), Nm.Trie.set(U32, Lk.Fn.key(f), Some{at}, t))

# LAW: the tree gives each function the place that sequential placement gives it
def tree.is(+bs: List<&2, Cd.Body>, +at: U32, +k: List<&2, Word(8n)>) ->
  {Pl.Places.get(Lk.Bodies.places(bs), k, at) == Nm.Trie.get(U32, k, Places.of(bs, at, Nm.Trie.empty{})) : Maybe<&2, U32>}:
  %run.same(bs, at, Nm.Trie.empty{}) : {Pl.Places.get(Lk.Bodies.places(bs), k, at) == Nm.Trie.get(U32, k, _) : Maybe<&2, U32>}
  Pn.run.is(Lk.Bodies.parts(bs), at, k)

# reference sequential lack check
def Words.lack(ws: List<&2, Cd.Word32>, +ps: Nm.Trie<U32>) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case Con{Cd.Word32.fn{f}, rest}:
      Maybe.is_none(&2, U32, Nm.Trie.get(U32, Lk.Fn.key(f), ps)) || Words.lack(rest, ps)
    case Con{_, rest}:
      Words.lack(rest, ps)

def Bodies.lack(bs: List<&2, Cd.Body>, +ps: Nm.Trie<U32>) -> Bool:
  match bs:
    case Nil{}:
      False{}
    case Con{Cd.Body{_, _, _, ws}, rest}:
      Words.lack(ws, ps) || Bodies.lack(rest, ps)

# Relate short-circuit validation to the sequential specification.
def words.lack.fn(+f: Nt.Fn, +ws: List<&2, Cd.Word32>, +ps: Pl.Places) ->
  {Lk.Words.lack(Con{Cd.Word32.fn{f}, ws}, ps) ==
   Bool.or(Maybe.is_none(&2, U32, Pl.Places.get(ps, Lk.Fn.key(f), 5)), Lk.Words.lack(ws, ps)) : Bool}:
  %Pn.slot.none(ps, Lk.Fn.key(f), 5) :
    {Lk.Words.lack(Con{Cd.Word32.fn{f}, ws}, ps) == Bool.or(_, Lk.Words.lack(ws, ps)) : Bool}
  Boo.or.then.eq(Maybe.is_none(&2, Nat, Pl.Places.slot(ps, Lk.Fn.key(f))), Lk.Words.lack(ws, ps))

def words.lack.eq(ws: List<&2, Cd.Word32>, +all: List<&2, Cd.Body>) ->
  {Lk.Words.lack(ws, Lk.Bodies.places(all)) == Words.lack(ws, Places.of(all, 5, Nm.Trie.empty{})) : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{+f}, +rest}:
      +ps = Lk.Bodies.places(all)
      %Equal.sym(Bool, Lk.Words.lack(Con{Cd.Word32.fn{f}, rest}, ps),
        Bool.or(Maybe.is_none(&2, U32, Pl.Places.get(ps, Lk.Fn.key(f), 5)), Lk.Words.lack(rest, ps)), words.lack.fn(f, rest, ps)) :
        {_ == Words.lack(Con{Cd.Word32.fn{f}, rest}, Places.of(all, 5, Nm.Trie.empty{})) : Bool}
      %Equal.sym(Maybe<&2, U32>, Pl.Places.get(Lk.Bodies.places(all), Lk.Fn.key(f), 5),
        Nm.Trie.get(U32, Lk.Fn.key(f), Places.of(all, 5, Nm.Trie.empty{})), tree.is(all, 5, Lk.Fn.key(f))) :
        {Bool.or(Maybe.is_none(&2, U32, _), Lk.Words.lack(rest, Lk.Bodies.places(all))) ==
         Bool.or(Maybe.is_none(&2, U32, Nm.Trie.get(U32, Lk.Fn.key(f), Places.of(all, 5, Nm.Trie.empty{}))), Words.lack(rest, Places.of(all, 5, Nm.Trie.empty{}))) : Bool}
      Equal.cong(Bool, Bool, b => Bool.or(Maybe.is_none(&2, U32, Nm.Trie.get(U32, Lk.Fn.key(f), Places.of(all, 5, Nm.Trie.empty{}))), b),
        Lk.Words.lack(rest, Lk.Bodies.places(all)), Words.lack(rest, Places.of(all, 5, Nm.Trie.empty{})), words.lack.eq(rest, all))
    case Con{Cd.Word32.k{_}, +rest}:
      words.lack.eq(rest, all)
    case Con{Cd.Word32.label{_}, +rest}:
      words.lack.eq(rest, all)
    case Con{Cd.Word32.high{_, _}, +rest}:
      words.lack.eq(rest, all)

def bodies.lack.eq(bs: List<&2, Cd.Body>, +all: List<&2, Cd.Body>) ->
  {Lk.Bodies.lack(bs, Lk.Bodies.places(all)) == Bodies.lack(bs, Places.of(all, 5, Nm.Trie.empty{})) : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, +ws}, +rest}:
      +w = Lk.Words.lack(ws, Lk.Bodies.places(all))
      +b = Lk.Bodies.lack(rest, Lk.Bodies.places(all))
      %Equal.sym(Bool, Ct.Or.then(w, u => b), Bool.or(w, b), Boo.or.then.eq(w, b)) :
        {_ == Bool.or(Words.lack(ws, Places.of(all, 5, Nm.Trie.empty{})), Bodies.lack(rest, Places.of(all, 5, Nm.Trie.empty{}))) : Bool}
      %Equal.sym(Bool, Lk.Words.lack(ws, Lk.Bodies.places(all)), Words.lack(ws, Places.of(all, 5, Nm.Trie.empty{})), words.lack.eq(ws, all)) :
        {Bool.or(_, Lk.Bodies.lack(rest, Lk.Bodies.places(all))) ==
         Bool.or(Words.lack(ws, Places.of(all, 5, Nm.Trie.empty{})), Bodies.lack(rest, Places.of(all, 5, Nm.Trie.empty{}))) : Bool}
      Equal.cong(Bool, Bool, b => Bool.or(Words.lack(ws, Places.of(all, 5, Nm.Trie.empty{})), b),
        Lk.Bodies.lack(rest, Lk.Bodies.places(all)), Bodies.lack(rest, Places.of(all, 5, Nm.Trie.empty{})), bodies.lack.eq(rest, all))
