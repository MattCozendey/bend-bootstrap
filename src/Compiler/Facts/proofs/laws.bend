# Facts: the laws of %fast
# ========================
#
# When the solver finds the book of the walk from main and the laws js (Laws.are_found), it
# checked a book es: each of its defs is good, it gives the def of the source for each name of the
# walk, that has the names of these defs and main and the laws.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../Build/proofs/kit.bend as BK
import ../impl.bend as F
import ./ask.bend as As
import ./links.bend as Li
import ./used_names.bend as N
import ./used_run.bend as R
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

# what the solver checked for the defs ds and the laws js: the book es that it found good, which
# agrees with ds on the names N of the walk; N has main and the laws
type Lawful<-ds: List<&2, Bk.Def>, -js: List<&2, List<&2, Word(8n)>>> is Type:
  Lawful{
    es: List<&2, Bk.Def>,
    N: List<&2, List<&2, Word(8n)>>,
    good: As.Good(es),
    agree: R.Agree(N, N, ds, es),
    main: {N.has(N, Pg.Program.name.main()) == True{} : Bool},
    laws: {N.sub(js, N) == True{} : Bool}}

def used.lawful(+k: U32, +ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +T: Bk.Term, +out: List<&2, Bk.Def>, +ls: F.Links,
  wh: BK.P2({N.sub(Con{Pg.Program.name.main(), js}, W.names(out)) == True{} : Bool}, W.Wholes(out, ds, W.names(out))),
  h: {F.Defs.are_found(k, F.Used.book(T, out), ls) == True{} : Bool}) -> Lawful<ds, js>:
  match wh:
    case Tuple{+sub, +all}:
      Lawful{F.Used.book(T, out), W.names(out),
        As.found.good(F.Used.book(T, out), k, ls, h),
        W.agree(out, out, F.Start.defs(T), ds, all, all, N.sub.refl(W.names(out))),
        N.sub.at(Con{Pg.Program.name.main(), js}, W.names(out), Pg.Program.name.main(), sub, {==}),
        Np.and.r(N.has(W.names(out), Pg.Program.name.main()), N.sub(js, W.names(out)), sub)}

def walk.lawful(w: F.Walk, +k: U32, +n: Nat, +ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +T: Bk.Term,
  ew: {F.Used.walk.from(n, F.Defs.of(ds), Con{Pg.Program.name.main(), js}) == w : F.Walk}, +ls: F.Links,
  h: {F.Question.is_found(k, F.Walk.question(T, w, ls)) == True{} : Bool}) -> Lawful<ds, js>:
  match w:
    case F.Walk{+seen, +out, +more, True{}}:
      used.lawful(k, ds, js, T, out, ls, from.used(n, ds, seen, out, more, Con{Pg.Program.name.main(), js}, ew), h)
    case F.Walk{_, _, _, False{}}:
      K.ff(Lawful<ds, js>, h)

def main.lawful(m: Maybe<&2, F.Link>, +k: U32, +ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +on: F.Links,
  h: {F.Question.is_found(k, F.Laws.question.of(m, F.Trie.links(F.Defs.of(ds)), js, on)) == True{} : Bool}) -> Lawful<ds, js>:
  match m:
    case None{}:
      K.ff(Lawful<ds, js>, h)
    case Some{F.Link{Bk.Def{_, +T, _, _}, _, _, _, _, _, _, _}}:
      +ks = {Con{Pg.Program.name.main(), js} : List<&2, List<&2, Word(8n)>>}
      walk.lawful(F.Used.walk.from(F.Walk.room(), F.Defs.of(ds), ks), k, F.Walk.room(), ds, js, T, {==}, on,
        (%links.from(F.Walk.room(), F.Defs.of(ds), ks) : {F.Question.is_found(k, F.Walk.question(T, _, on)) == True{} : Bool}; h))

# FACT: when the solver finds the book of the defs ds with the laws js, with any work k, it checked a
# book es that agrees with ds on main, on the laws, and on all that these use
def laws.lawful(+k: Nat, +ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, h: {F.Laws.are_found(k, ds, js) == True{} : Bool}) -> Lawful<ds, js>:
  match k:
    case 0n:
      K.ff(Lawful<ds, js>, h)
    case 1n++p:
      +t = F.Trie.links(F.Defs.of(ds))
      +m = Nm.Trie.get(F.Link, Pg.Program.name.main(), t)
      main.lawful(m, U32.from_nat(1n+p), ds, js, F.Links.on(F.Link.starts(m), t), h)

def Lawful.book(-ds: List<&2, Bk.Def>, -js: List<&2, List<&2, Word(8n)>>, l: Lawful<ds, js>) -> List<&2, Bk.Def>:
  match l:
    case Lawful{es, _, _, _, _, _}:
      es

def Lawful.names(-ds: List<&2, Bk.Def>, -js: List<&2, List<&2, Word(8n)>>, l: Lawful<ds, js>) -> List<&2, List<&2, Word(8n)>>:
  match l:
    case Lawful{_, N, _, _, _, _}:
      N
