# Facts: the laws of %fast
# ========================
#
# When the solver finds the book of the walk from main and the laws js (Laws.are_found), it
# checked a book es: each of its defs is good, it gives the def of the source for each name of the
# walk, that has the names of these defs and main and the laws.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Build/proofs/kit.bend as BK
import ../impl.bend as F
import ./links.bend as Li
import ./used_names.bend as N
import ./used_walk.bend as W

# what the walk from the names ks found: the defs o put down, each the first of its name in ds,
# with all their names among those of o, which has ks too
def from.whole(+ds: List<&2, Bk.Def>, -s: Nm.Trie<Unit>, +o: List<&2, Bk.Def>, -mo: List<&2, List<&2, Word(8n)>>, -b: Bool, +w: F.Walk,
  g: W.Ended<ds, w, F.Walk{s, o, mo, b}, Nil{}>) -> BK.P2({N.sub(W.Walk.more(w), W.names(o)) == True{} : Bool}, W.Wholes(o, ds, W.names(o))):
  match g:
    case W.Ended{+L, W.Inv{sv, +lo, +es}, up, +all, +no}:
      +a = {N.sub.trans(L, N.app(W.names(o), Nil{}), W.names(o), lo, N.app.sub(W.names(o), Nil{}, W.names(o), N.sub.refl(W.names(o)), {==})) : {N.sub(L, W.names(o)) == True{} : Bool}}
      Tuple{N.sub.trans(W.Walk.more(w), L, W.names(o), all, a),
        W.wholes(o, ds, L, W.names(o), (%no : W.Entries(o, ds, L, N.app(_, Nil{})); es), a)}

# FACT: the same as W.whole.used, for the walk from the names ks
def from.used(+n: Nat, +ds: List<&2, Bk.Def>, -s: Nm.Trie<Unit>, +o: List<&2, Bk.Def>, -mo: List<&2, List<&2, Word(8n)>>, +ks: List<&2, List<&2, Word(8n)>>,
  +e: {F.Used.walk.from(n, F.Defs.of(ds), ks) == F.Walk{s, o, mo, True{}} : F.Walk}) -> BK.P2({N.sub(ks, W.names(o)) == True{} : Bool}, W.Wholes(o, ds, W.names(o))):
  +w = {F.Walk{Nm.Trie.empty{}, Nil{}, ks, True{}} : F.Walk}
  from.whole(ds, s, o, mo, True{}, w,
    (%e : W.Ended<ds, w, _, Nil{}>; W.rounds(n, n, ds, w, Nil{}, W.Inv{{==}, {==}, Unit{}}, (%Equal.sym(F.Walk, F.Used.walk.from(n, F.Defs.of(ds), ks), F.Walk{s, o, mo, True{}}, e) : {W.Walk.ok(_) == True{} : Bool}; {==}))))

# FACT: the walk on the links of the defs t is the walk on t, from any names
def links.from(+n: Nat, +t: Nm.Trie<Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>) -> {F.Links.walk.from(n, F.Trie.links(t), ks) == F.Used.walk.from(n, t, ks) : F.Walk}:
  Li.rounds(n, n, t, F.Walk{Nm.Trie.empty{}, Nil{}, ks, True{}})
