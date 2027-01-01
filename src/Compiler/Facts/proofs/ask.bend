# Facts: what a found book is
# ===========================
#
# When the solver finds each def of a book, each def is typed and live, and no name is there twice. The solver finds
# a def in a small book, and by its laws the def is then good in the whole one (Law.Made of
# src/Solver/Core/proofs/small_made.bend).

import Base
import ../../../Shared/proofs/list.bend as Ls
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/live.bend as Lv
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Nn
import ../../../Solver/spec.bend as D
import ../../../Solver/Core/impl.bend as C
import ../../../Solver/Core/laws.bend as La
import ../../../Solver/Core/write.bend as Wr
import ../../../Solver/Core/shelf.bend as Sh
import ../../../Solver/Core/small.bend as Sb
import ../../../Solver/Core/proofs/write.bend as Wp
import ../../../Solver/Core/proofs/laws.bend as Lp
import ../../../Solver/Core/proofs/small_made.bend as Sm
import ../../../Solver/Core/proofs/shelf_tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../impl.bend as F
import ./feed.bend as Fe
import ./groups.bend as G
import ../../../Shared/proofs/nums.bend as Nu

def Bs() -> Data:
  List<&2, Word(8n)>

# The answer
# ----------

def drop.at(m: Nat, bs: Bs(), +j: Nat) -> {La.Bytes.at(List.drop(&2, Word(8n), bs, m), j) == La.Bytes.at(bs, Nat.add(m, j)) : Maybe<&2, Word(8n)>}:
  match m bs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n++p Nil{}:
      {==}
    case 1n++p Con{_, +rest}:
      drop.at(p, rest, j)

def byte.back(b: Word(8n)) -> {Sd.Byte.from_u32(Sd.Byte.to_u32(b)) == b : Word(8n)}:
  match b:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      {==}

def byte.one(+b: Word(8n), h: {U32.is_eq(Sd.Byte.to_u32(b), 49) == True{} : Bool}) -> {b == Sd.Byte.from_u32(49) : Word(8n)}:
  %Q.eq.of(Sd.Byte.to_u32(b), 49, h) : {b == Sd.Byte.from_u32(_) : Word(8n)}
  Equal.sym(Word(8n), Sd.Byte.from_u32(Sd.Byte.to_u32(b)), b, byte.back(b))

def marks.at(n: Nat, +bs: Bs(), +j: Nat, h: {F.Marks.are_found(n, bs) == True{} : Bool}, l: {Nat.is_lt(j, n) == True{} : Bool}) -> {La.Bytes.at(bs, j) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}:
  match n bs j:
    case 0n _ _:
      K.lt.zero({La.Bytes.at(bs, j) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}, j, l)
    case 1n+p Nil{} _:
      K.ff({La.Bytes.at(Nil{}, j) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}, h)
    case 1n+p Con{+b, +rest} 0n:
      %Equal.sym(Word(8n), b, Sd.Byte.from_u32(49), byte.one(b, K.and.l(U32.is_eq(Sd.Byte.to_u32(b), 49), F.Marks.are_found(p, rest), h))) : {Some{_} == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}
      {==}
    case 1n+p Con{+b, +rest} 1n+i:
      marks.at(p, rest, i, K.and.r(U32.is_eq(Sd.Byte.to_u32(b), 49), F.Marks.are_found(p, rest), h), l)

# One def
# -------

def fits.of(+n: Nat, h: {Nat.is_eq(U32.to_nat(U32.from_nat(n)), n) == True{} : Bool}) -> {N.fits(Nu.n32(), n) == True{} : Bool}:
  %N.u32.from(n) : {Nat.is_eq(U32.to_nat(_), n) == True{} : Bool}
  h

def place(+a: Nat, +q: Nat, +f: {N.fits(Nu.n32(), Nat.add(a, q)) == True{} : Bool}) -> {Nat.add(a, q) == U32.to_nat(U32.add(U32.from_nat(a), U32.from_nat(q))) : Nat}:
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(Nu.n32(), a)}, N.u32.from(a)) : {Nat.add(a, q) == U32.to_nat(U32.add(_, U32.from_nat(q))) : Nat}
  %Equal.sym(U32, U32.from_nat(q), U32{N.from(Nu.n32(), q)}, N.u32.from(q)) : {Nat.add(a, q) == U32.to_nat(U32.add(U32{N.from(Nu.n32(), a)}, _)) : Nat}
  %Equal.sym(Word(Nu.n32()), Word.add(Nu.n32(), N.from(Nu.n32(), a), N.from(Nu.n32(), q)), N.from(Nu.n32(), Nat.add(a, q)), N.add(a, q, Nu.n32())) : {Nat.add(a, q) == U32.to_nat(U32{_}) : Nat}
  Equal.sym(Nat, N.to(Nu.n32(), N.from(Nu.n32(), Nat.add(a, q))), Nat.add(a, q), N.fits.eq(Nu.n32(), Nat.add(a, q), f))

# the answer for the n defs of S from the place a on
def Answer(rows: U32, e: U32, S: Tr.Defs(), a: Nat, n: Nat) -> Bs():
  F.Book.marks(rows, e, S, U32.from_nat(a), U32.from_nat(n))

# the q-th def of those that were asked is found
def one(+S: Tr.Defs(), +rows: U32, +e: U32, +a: Nat, +n: Nat, +q: Nat, m: {F.Marks.are_found(n, Answer(rows, e, S, a, n)) == True{} : Bool}, +f: {N.fits(Nu.n32(), Nat.add(a, q)) == True{} : Bool}, l: {Nat.is_lt(q, n) == True{} : Bool}) -> La.Found<S, Nat.add(a, q)>:
  +cs = Fe.Commands(rows, e, S)
  +w = La.Command.ask(U32.from_nat(a), U32.from_nat(n))
  La.Found{cs, U32.from_nat(a), U32.from_nat(n), q,
    (%Equal.sym(Bs(), La.Commands.book(cs, Nil{}), Wr.Write.book(S), Fe.book(rows, e, S)) : {Bk.Book.read(_) == Some{S} : Maybe<List<&2, Bk.Def>>}; Wp.read_write(S)),
    place(a, q, f),
    (%Fe.core(rows, e, S, C.Core.first()) : {La.Bytes.at(La.Reply.bytes(C.Core.run(w, _)), Nat.add(12n, q)) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>};
      (%drop.at(12n, La.Reply.bytes(C.Core.run(w, F.Book.core(rows, e, S, C.Core.first()))), q) : {_ == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>};
        marks.at(n, Answer(rows, e, S, a, n), q, m, l)))}

# The defs of a group
# -------------------

# each of the names has a def in the small book S, and the solver found it
def Placed(ks: Tr.Names(), -S: Tr.Defs()) -> Type:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<Sigma<&2, &1, Nat, i => Sigma<La.Found<S, i>, _ => {Lv.Book.index(S, k) == Some{i} : Maybe<&2, Nat>}>>, _ => Placed(rest, S)>

def named.at(+S: Tr.Defs(), +i: Nat, -d: Bk.Def, +k: Tr.Name(), g: {List.get(&2, Bk.Def, S, i) == Some{d} : Maybe<&2, Bk.Def>}, ek: {La.Def.name(d) == k : Tr.Name()}, +f: La.Found<S, i>) -> Sigma<&2, &1, Nat, i => Sigma<La.Found<S, i>, _ => {Lv.Book.index(S, k) == Some{i} : Maybe<&2, Nat>}>>:
  (i, (f, (%ek : {Lv.Book.index(S, _) == Some{i} : Maybe<&2, Nat>}; Lp.first_of(S, i, d, g, Lp.found_good(S, i, f)))))

def less(+q: Nat, +l: Nat, +n: Nat, e: {Nat.add(q, 1n+l) == n : Nat}) -> {Nat.is_lt(q, n) == True{} : Bool}:
  %e : {Nat.is_lt(q, _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(q, 1n+l), 1n+Nat.add(q, l), K.add.succ(q, l)) : {Nat.is_lt(q, _) == True{} : Bool}
  K.le.lt(q, 1n+Nat.add(q, l), K.le.add(q, l))

# d and more: the book S from the place of the name k on
def placed.con(+S: Tr.Defs(), +rows: U32, +e: U32, +a: Nat, +n: Nat, +q: Nat, +l: Nat, +k: Tr.Name(), +d: Bk.Def, -more: Tr.Defs(), m: {F.Marks.are_found(n, Answer(rows, e, S, a, n)) == True{} : Bool}, +f: {N.fits(Nu.n32(), List.length(&2, Bk.Def, S)) == True{} : Bool},
  en: {Nat.add(q, 1n+l) == n : Nat}, es: {Lp.drop(Nat.add(a, q), S) == Con{d, more} : Tr.Defs()}, ek: {La.Def.name(d) == k : Tr.Name()}) -> Sigma<&2, &1, Nat, i => Sigma<La.Found<S, i>, _ => {Lv.Book.index(S, k) == Some{i} : Maybe<&2, Nat>}>>:
  +i = Nat.add(a, q)
  +g = K.p2.fst({List.get(&2, Bk.Def, S, i) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+i, S) == more : Tr.Defs()}, G.get.drop(i, S, d, more, es))
  named.at(S, i, d, k, g, ek, one(S, rows, e, a, n, q, m,
    N.fits.le(Nu.n32(), i, List.length(&2, Bk.Def, S), K.lt.weak(i, List.length(&2, Bk.Def, S), Ls.get.lt(Bk.Def, S, i, d, g)), f), less(q, l, n, en)))

def placed(js: Tr.Names(), rest: Tr.Defs(), +S: Tr.Defs(), +rows: U32, +e: U32, +a: Nat, +n: Nat, +q: Nat, +m: {F.Marks.are_found(n, Answer(rows, e, S, a, n)) == True{} : Bool}, +f: {N.fits(Nu.n32(), List.length(&2, Bk.Def, S)) == True{} : Bool},
  +en: {Nat.add(q, List.length(&2, Tr.Name(), js)) == n : Nat}, +es: {Lp.drop(Nat.add(a, q), S) == rest : Tr.Defs()}, h: {F.Defs.begin(js, rest) == True{} : Bool}) -> Placed(js, S):
  match js rest:
    case Nil{} _:
      Unit{}
    case Con{+k, +ks} Nil{}:
      K.ff(Placed(Con{k, ks}, S), h)
    case Con{+k, +ks} Con{Bk.Def{+j, +T, +v, +o}, +more}:
      G.and.then(Sd.Name.same(j, k), u => F.Defs.begin(ks, more), Placed(Con{k, ks}, S), s => b =>
        (placed.con(S, rows, e, a, n, q, List.length(&2, Tr.Name(), ks), k, Bk.Def{j, T, v, o}, more, m, f, en, es, Nn.same.eq(j, k, s)),
          placed(ks, more, S, rows, e, a, n, 1n+q, m, f, Equal.trans(Nat, 1n+Nat.add(q, List.length(&2, Tr.Name(), ks)), Nat.add(q, 1n+List.length(&2, Tr.Name(), ks)), n, Equal.sym(Nat, Nat.add(q, 1n+List.length(&2, Tr.Name(), ks)), 1n+Nat.add(q, List.length(&2, Tr.Name(), ks)), K.add.succ(q, List.length(&2, Tr.Name(), ks))), en),
            (%Equal.sym(Nat, Nat.add(a, 1n+q), 1n+Nat.add(a, q), K.add.succ(a, q)) : {Lp.drop(_, S) == more : Tr.Defs()};
              K.p2.snd({List.get(&2, Bk.Def, S, Nat.add(a, q)) == Some{Bk.Def{j, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+Nat.add(a, q), S) == more : Tr.Defs()}, G.get.drop(Nat.add(a, q), S, Bk.Def{j, T, v, o}, more, es))), b)), h)

# The tries
# ---------

def try.if(found: Bool, short: Bool, -next: Bool, -G: Type, y: {found == True{} : Bool} -> G, g: {next == True{} : Bool} -> G, h: {F.Try.if(found, short, u => next) == True{} : Bool}) -> G:
  match found short:
    case True{} _:
      y({==})
    case False{} True{}:
      g(h)
    case False{} False{}:
      K.ff(G, h)

# a run that found them
type Ran<-S: Tr.Defs(), -a: Nat, -n: Nat> is Data:
  Ran{rows: U32, e: U32, m: {F.Marks.are_found(n, Answer(rows, e, S, a, n)) == True{} : Bool}}

def try.good(m: Nat, +rows: U32, +e: U32, +S: Tr.Defs(), +a: Nat, +n: Nat, h: {F.Book.try(m, rows, e, S, a, n) == True{} : Bool}) -> Ran<S, a, n>:
  match m:
    case 0n:
      Ran{rows, e, h}
    case 1n++p:
      +r = Answer(rows, e, S, a, n)
      try.if(F.Marks.are_found(n, r), F.Marks.are_short(r), F.Book.try(p, U32.add(rows, 2), U32.add(e, 2), S, a, n), Ran<S, a, n>,
        x => Ran{rows, e, x}, x => try.good(p, U32.add(rows, 2), U32.add(e, 2), S, a, n, x), h)

# Where the names are
# -------------------

def At(-S: Tr.Defs(), -js: Tr.Names(), -a: Nat) -> Data:
  {F.Defs.begin(js, Lp.drop(a, S)) == True{} : Bool}

def at.if(b: Bool, +l: Tr.Defs(), +S: Tr.Defs(), +js: Tr.Names(), +p: Nat, +a: Nat, eb: {F.Defs.begin(js, l) == b : Bool}, es: {Lp.drop(p, S) == l : Tr.Defs()}, -r: Unit -> Maybe<&2, Nat>, k: {r(Unit{}) == Some{a} : Maybe<&2, Nat>} -> At(S, js, a), h: {F.At.if(b, p, r) == Some{a} : Maybe<&2, Nat>}) -> At(S, js, a):
  match b:
    case True{}:
      %K.some.inj(Nat, p, a, h) : At(S, js, _)
      %Equal.sym(Tr.Defs(), Lp.drop(p, S), l, es) : {F.Defs.begin(js, _) == True{} : Bool}
      eb
    case False{}:
      k(h)

def at.of(l: Tr.Defs(), +S: Tr.Defs(), +js: Tr.Names(), +p: Nat, +a: Nat, +es: {Lp.drop(p, S) == l : Tr.Defs()}, h: {F.Defs.at(l, js, p) == Some{a} : Maybe<&2, Nat>}) -> At(S, js, a):
  match l:
    case Nil{}:
      K.none.some(Nat, At(S, js, a), a, h)
    case Con{+d, +t}:
      at.if(F.Defs.begin(js, Con{d, t}), Con{d, t}, S, js, p, a, {==}, es, u => F.Defs.at(t, js, 1n+p),
        x => at.of(t, S, js, 1n+p, a, K.p2.snd({List.get(&2, Bk.Def, S, p) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, S) == t : Tr.Defs()}, G.get.drop(p, S, d, t, es)), x), h)

def tried(+k: U32, +e: U32, +S: Tr.Defs(), +a: Nat, +n: Nat, h: {F.Defs.try(k, e, S, a, n) == True{} : Bool}) -> Ran<S, a, n>:
  +rows = U32.sub(U32.max(e, 14), 4)
  try.good(U32.to_nat(U32.shr(U32.sub(U32.max(k, rows), rows))), rows, e, S, a, n, h)

def ran.placed(+S: Tr.Defs(), +js: Tr.Names(), +a: Nat, +f: {N.fits(Nu.n32(), List.length(&2, Bk.Def, S)) == True{} : Bool}, b: At(S, js, a), r: Ran<S, a, List.length(&2, Tr.Name(), js)>) -> Placed(js, S):
  match r:
    case Ran{+rows, +e, +m}:
      placed(js, Lp.drop(Nat.add(a, 0n), S), S, rows, e, a, List.length(&2, Tr.Name(), js), 0n, m, f, {==}, {==},
        (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : {F.Defs.begin(js, Lp.drop(_, S)) == True{} : Bool}; b))

# the solver finds the defs js in the small book S
def asked(m: Maybe<&2, Nat>, +k: U32, +S: Tr.Defs(), +js: Tr.Names(), em: {F.Defs.at(S, js, 0n) == m : Maybe<&2, Nat>}, h: {F.Asked.is_found(k, m, S, List.length(&2, Tr.Name(), js)) == True{} : Bool}) -> Placed(js, S):
  match m:
    case None{}:
      K.ff(Placed(js, S), h)
    case Some{+a}:
      +c = List.length(&2, Bk.Def, S)
      G.and.then(Nat.is_eq(U32.to_nat(U32.from_nat(c)), c), u => F.Defs.try(k, F.Defs.log(S), S, a, List.length(&2, Tr.Name(), js)), Placed(js, S),
        f => t => ran.placed(S, js, a, fits.of(c, f), at.of(S, S, js, 0n, a, {==}, em), tried(k, F.Defs.log(S), S, a, List.length(&2, Tr.Name(), js), t)), h)

# The groups
# ----------

def Kept(ds: Tr.Defs(), ks: Tr.Names(), real: Nm.Trie<Bool>) -> Tr.Defs():
  Sb.Defs.made(D.Defs.keep(ds, ks), real)

def held(js: Tr.Names(), +ds: Tr.Defs(), +ks: Tr.Names(), +real: Nm.Trie<Bool>, p: Placed(js, Kept(ds, ks, real))) -> G.All(js, ds):
  match js:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (x, p) = p
      (+i, x) = x
      (f, at) = x
      (Sm.law_made()(ds, ks, real, k, i, f, at), held(rest, ds, ks, real, p))

def need.good(need: F.Need, +k: U32, +ds: Tr.Defs(), +js: Tr.Names(), h: {F.Need.is_found(k, F.Defs.shelf(ds), js, need) == True{} : Bool}) -> G.All(js, ds):
  match need:
    case F.Need{+ks, +real, _}:
      held(js, ds, ks, real, asked(F.Defs.at(Kept(ds, ks, real), js, 0n), k, Kept(ds, ks, real), js, {==},
        (%Sm.book_is(ds, ks, real) : {F.Small.is_found(k, js, _) == True{} : Bool}; h)))

# in one of its small books
def widths.good(ws: List<&2, F.Width>, +js: Tr.Names(), +k: U32, +ds: Tr.Defs(), +ls: F.Links, h: {F.Widths.are_found(ws, k, F.Defs.shelf(ds), js, ls) == True{} : Bool}) -> G.All(js, ds):
  match ws:
    case Nil{}:
      K.ff(G.All(js, ds), h)
    case Con{+w, +rest}:
      +n = F.Need.group(js, ls, w)
      G.or.else(F.Need.is_found(k, F.Defs.shelf(ds), js, n), u => F.Widths.are_found(rest, k, F.Defs.shelf(ds), js, ls), G.All(js, ds), y => need.good(n, k, ds, js, y), z => widths.good(rest, js, k, ds, ls, z), h)

def groups.good(gs: List<&2, F.Group>, +k: U32, +ds: Tr.Defs(), +ls: F.Links, h: {F.Groups.are_found(k, gs, F.Defs.shelf(ds), ls) == True{} : Bool}) -> G.All(G.Named(gs), ds):
  match gs:
    case Nil{}:
      Unit{}
    case Con{F.Group{_, +js}, +rest}:
      G.and.then(F.Group.is_found(k, F.Defs.shelf(ds), js, ls), u => F.Groups.are_found(k, rest, F.Defs.shelf(ds), ls), G.All(List.append(&2, Tr.Name(), js, G.Named(rest)), ds),
        g => r => G.all.join(js, G.Named(rest), ds, widths.good(F.Widths.for(js), js, k, ds, ls, g), groups.good(rest, k, ds, ls, r)), h)

def Good(+ds: Tr.Defs()) -> Type:
  G.Good(ds)

def shelf.good(+ds: Tr.Defs(), +k: U32, +ls: F.Links, +n: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}, h: {F.Groups.are_found(k, F.Groups.of(ds), F.Defs.shelf(ds), ls) == True{} : Bool}) -> Good(ds):
  G.book.good(ds, n, groups.good(F.Groups.of(ds), k, ds, ls, h))

# FACT: when the solver finds each def of ds, each one is typed and live, and no name is there twice
def found.good(+ds: List<&2, Bk.Def>, +k: U32, +ls: F.Links, h: {F.Defs.are_found(k, ds, ls) == True{} : Bool}) -> Good(ds):
  G.and.then(F.Defs.are_new(ds, Nm.Trie.empty{}), u => F.Groups.are_found(k, F.Groups.of(ds), F.Defs.shelf(ds), ls), Good(ds), n => s => shelf.good(ds, k, ls, n, s), h)
