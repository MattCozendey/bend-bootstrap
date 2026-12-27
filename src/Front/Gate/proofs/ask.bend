import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/live.bend as Lv
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Nn
import ../../../Compiler/Facts/impl.bend as F
import ../../../Compiler/Facts/proofs/ask.bend as As
import ../../../Compiler/Facts/proofs/feed.bend as Fe
import ../../../Compiler/Facts/proofs/groups.bend as Gr
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Solver/Core/impl.bend as C
import ../../../Solver/Core/laws.bend as La
import ../../../Solver/Core/write.bend as Wr
import ../../../Solver/Core/small.bend as Sb
import ../../../Solver/Core/solver_laws.bend as Sl
import ../../../Solver/Core/proofs/laws.bend as Lp
import ../../../Solver/Core/proofs/shelf_tree.bend as Tr
import ../../../Solver/Core/proofs/small_made.bend as Sm
import ../../../Solver/Core/proofs/small.bend as Sp
import ../../../Solver/Core/proofs/seal_small.bend as Ss
import ../../../Solver/Core/proofs/heads_typed.bend as Hd
import ../../../Solver/spec.bend as D
import ../../../Compiler/Facts/proofs/seals.bend as Fs
import ../../../Solver/Core/proofs/write.bend as Wp
import ../../Text/impl.bend as X
import ../ask.bend as A

# Gate: what the solver does not leave is good
# ============================================

def Bs() -> Data:
  List<&2, Word(8n)>

# One def
# -------

# the q-th def after the place a has the mark 1
def one(+S: Tr.Defs(), +rows: U32, +e: U32, +a: Nat, +n: Nat, +q: Nat, +f: {N.fits(32n, Nat.add(a, q)) == True{} : Bool}, m: {La.Bytes.at(As.Answer(rows, e, S, a, n), q) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}) -> La.Found<S, Nat.add(a, q)>:
  +cs = Fe.Commands(rows, e, S)
  +w = La.Command.ask(U32.from_nat(a), U32.from_nat(n))
  La.Found{cs, U32.from_nat(a), U32.from_nat(n), q,
    (%Equal.sym(Bs(), La.Commands.book(cs, Nil{}), Wr.Write.book(S), Fe.book(rows, e, S)) : {Bk.Book.read(_) == Some{S} : Maybe<List<&2, Bk.Def>>}; Wp.read_write(S)),
    As.place(a, q, f),
    (%Fe.core(rows, e, S, C.Core.first()) : {La.Bytes.at(La.Reply.bytes(C.Core.run(w, _)), Nat.add(12n, q)) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>};
      (%As.drop.at(12n, La.Reply.bytes(C.Core.run(w, F.Book.core(rows, e, S, C.Core.first()))), q) : {_ == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>};
        m))}

def tail(bs: Bs()) -> Bs():
  match bs:
    case Nil{}:
      Nil{}
    case Con{_, t}:
      t

# what comes after a mark
def mark.drop(p: Nat, bs: Bs(), -b: Word(8n), -t: Bs(), h: {List.drop(&2, Word(8n), bs, p) == Con{b, t} : Bs()}) -> K.P2({La.Bytes.at(bs, p) == Some{b} : Maybe<&2, Word(8n)>}, {List.drop(&2, Word(8n), bs, 1n+p) == t : Bs()}):
  match p bs:
    case 0n Nil{}:
      K.none.some(Word(8n), K.P2({La.Bytes.at(Nil{}, 0n) == Some{b} : Maybe<&2, Word(8n)>}, {List.drop(&2, Word(8n), Nil{}, 1n) == t : Bs()}), b, Equal.cong(Bs(), Maybe<&2, Word(8n)>, l => La.Bytes.at(l, 0n), Nil{}, Con{b, t}, h))
    case 1n++p Nil{}:
      K.none.some(Word(8n), K.P2({La.Bytes.at(Nil{}, 1n+p) == Some{b} : Maybe<&2, Word(8n)>}, {List.drop(&2, Word(8n), Nil{}, 2n+p) == t : Bs()}), b, Equal.cong(Bs(), Maybe<&2, Word(8n)>, l => La.Bytes.at(l, 0n), Nil{}, Con{b, t}, h))
    case 0n Con{+x, Nil{}}:
      +h = h
      (Equal.cong(Bs(), Maybe<&2, Word(8n)>, l => La.Bytes.at(l, 0n), Con{x, Nil{}}, Con{b, t}, h), Equal.cong(Bs(), Bs(), l => tail(l), Con{x, Nil{}}, Con{b, t}, h))
    case 0n Con{+x, Con{+y, +r}}:
      +h = h
      (Equal.cong(Bs(), Maybe<&2, Word(8n)>, l => La.Bytes.at(l, 0n), Con{x, Con{y, r}}, Con{b, t}, h), Equal.cong(Bs(), Bs(), l => tail(l), Con{x, Con{y, r}}, Con{b, t}, h))
    case 1n+p Con{_, r}:
      mark.drop(p, r, b, t, h)

# The defs of a small book
# ------------------------

# the small book for ks, where the names of real keep their bodies
def Kept(ds: Tr.Defs(), ks: A.Names(), real: Nm.Trie<Bool>) -> Tr.Defs():
  As.Kept(ds, ks, real)

# the def at a place with the mark 1 is good in each book es that has these defs, with any bodies for the heads
def held(+ds: Tr.Defs(), +ks: A.Names(), +real: Nm.Trie<Bool>, +es: Tr.Defs(), +hd: Hd.Heads(Kept(ds, ks, real), D.Defs.keep(es, ks)), +rows: U32, +e: U32, +a: Nat, +n: Nat, +q: Nat, +k: Tr.Name(), -d: Bk.Def, +f: {N.fits(32n, List.length(&2, Bk.Def, Kept(ds, ks, real))) == True{} : Bool},
  +g: {List.get(&2, Bk.Def, Kept(ds, ks, real), Nat.add(a, q)) == Some{d} : Maybe<&2, Bk.Def>}, ek: {La.Def.name(d) == k : Tr.Name()}, m: {La.Bytes.at(As.Answer(rows, e, Kept(ds, ks, real), a, n), q) == Some{Sd.Byte.from_u32(49)} : Maybe<&2, Word(8n)>}) -> Gr.Held(es, k):
  +S = Kept(ds, ks, real)
  +i = Nat.add(a, q)
  +w = one(S, rows, e, a, n, q, N.fits.le(32n, i, List.length(&2, Bk.Def, S), K.lt.weak(i, List.length(&2, Bk.Def, S), Lp.get_lt(Bk.Def, S, i, d, g)), f), m)
  Sp.kept_go(S, i, es, ks, k, w, hd, (%ek : {Lv.Book.index(S, _) == Some{i} : Maybe<&2, Nat>}; Lp.first_of(S, i, d, g, Lp.found_good(S, i, w))))

# js: the names that are asked for. When the ones that are left are good, all are
def put.good(same: Bool, one: Bool, +k: Tr.Name(), +r: A.Names(), -ds: Tr.Defs(), -out: A.Names() -> A.Names(), y: {same == True{} : Bool} -> {one == True{} : Bool} -> Gr.Held(ds, k),
  g: @js: A.Names() -> Gr.All(out(js), ds) -> Gr.All(js, ds), a: Gr.All(A.Left.put(Bool.and(same, Bool.not(one)), k, out(A.Left.rest(same, Con{k, r}))), ds)) -> Gr.All(Con{k, r}, ds):
  match same one:
    case True{} True{}:
      (y({==}, {==}), g(r, a))
    case True{} False{}:
      (h, a) = a
      (h, g(r, a))
    case False{} _:
      g(Con{k, r}, a)

def step.at(+a: Nat, +q: Nat, -S: Tr.Defs(), -t: Tr.Defs(), h: {Lp.drop(1n+Nat.add(a, q), S) == t : Tr.Defs()}) -> {Lp.drop(Nat.add(a, 1n+q), S) == t : Tr.Defs()}:
  %Equal.sym(Nat, Nat.add(a, 1n+q), 1n+Nat.add(a, q), K.add.succ(a, q)) : {Lp.drop(_, S) == t : Tr.Defs()}
  h

# rest: the defs of the small book from the place a + q on. bs: their marks
def left.good(rest: Tr.Defs(), +ds: Tr.Defs(), +ks: A.Names(), +real: Nm.Trie<Bool>, +es: Tr.Defs(), +hd: Hd.Heads(Kept(ds, ks, real), D.Defs.keep(es, ks)), +rows: U32, +e: U32, +a: Nat, +n: Nat, +q: Nat, +f: {N.fits(32n, List.length(&2, Bk.Def, Kept(ds, ks, real))) == True{} : Bool}, js: A.Names(), bs: Bs(),
  +er: {Lp.drop(Nat.add(a, q), Kept(ds, ks, real)) == rest : Tr.Defs()}, +eb: {List.drop(&2, Word(8n), As.Answer(rows, e, Kept(ds, ks, real), a, n), q) == bs : Bs()}, al: Gr.All(A.Names.left(rest, js, bs), es)) -> Gr.All(js, es):
  match rest js bs:
    case Nil{} _ _:
      al
    case Con{Bk.Def{_, _, _, _}, _} Nil{} _:
      Unit{}
    case Con{Bk.Def{_, _, _, _}, _} Con{_, _} Nil{}:
      al
    case Con{Bk.Def{+j, +T, +v, +o}, +more} Con{+k, +r} Con{+b, +s}:
      +S = Kept(ds, ks, real)
      +d = {Bk.Def{j, T, v, o} : Bk.Def}
      +i = Nat.add(a, q)
      +w = As.Answer(rows, e, S, a, n)
      +gd = Gr.get.drop(i, S, d, more, er)
      +gb = mark.drop(q, w, b, s, eb)
      put.good(Nm.Name.same(j, k), U32.is_eq(Sd.Byte.to_u32(b), 49), k, r, es, l => A.Names.left(more, l, s),
        x => y => held(ds, ks, real, es, hd, rows, e, a, n, q, k, d, f, K.p2.fst({List.get(&2, Bk.Def, S, i) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+i, S) == more : Tr.Defs()}, gd), Nn.same.eq(j, k, x),
          (%As.byte.one(b, y) : {La.Bytes.at(w, q) == Some{_} : Maybe<&2, Word(8n)>}; K.p2.fst({La.Bytes.at(w, q) == Some{b} : Maybe<&2, Word(8n)>}, {List.drop(&2, Word(8n), w, 1n+q) == s : Bs()}, gb))),
        l => z => left.good(more, ds, ks, real, es, hd, rows, e, a, n, 1n+q, f, l, s, step.at(a, q, S, more, K.p2.snd({List.get(&2, Bk.Def, S, i) == Some{d} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+i, S) == more : Tr.Defs()}, gd)),
          K.p2.snd({La.Bytes.at(w, q) == Some{b} : Maybe<&2, Word(8n)>}, {List.drop(&2, Word(8n), w, 1n+q) == s : Bs()}, gb), z), al)

# Small books
# -----------

def drop.same(a: Nat, ds: Tr.Defs()) -> {Lp.drop(a, ds) == List.drop(&2, Bk.Def, ds, a) : Tr.Defs()}:
  match a ds:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+p Con{_, t}:
      drop.same(p, t)

def drop.none(bs: Bs()) -> {List.drop(&2, Word(8n), bs, 0n) == bs : Bs()}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def Left.js(l: A.Left) -> A.Names():
  match l:
    case A.Left{js, _}:
      js

def ask.kept(b: Bool, +rows: U32, +e: U32, +js: A.Names(), +ds: Tr.Defs(), +ks: A.Names(), +real: Nm.Trie<Bool>, +es: Tr.Defs(), +hd: Hd.Heads(Kept(ds, ks, real), D.Defs.keep(es, ks)), +a: Nat, +n: Nat, +eb: {Nat.is_eq(U32.to_nat(U32.from_nat(List.length(&2, Bk.Def, Kept(ds, ks, real)))), List.length(&2, Bk.Def, Kept(ds, ks, real))) == b : Bool},
  al: Gr.All(Left.js(A.Small.ask(b, rows, e, js, Kept(ds, ks, real), a, n)), es)) -> Gr.All(js, es):
  match b:
    case False{}:
      al
    case True{}:
      +S = Kept(ds, ks, real)
      +w = As.Answer(rows, e, S, a, n)
      left.good(List.drop(&2, Bk.Def, S, a), ds, ks, real, es, hd, rows, e, a, n, 0n, As.fits.of(List.length(&2, Bk.Def, S), eb), js, w,
        (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : {Lp.drop(_, S) == List.drop(&2, Bk.Def, S, a) : Tr.Defs()}; drop.same(a, S)), drop.none(w), al)

def ask.good(b: Bool, +rows: U32, +e: U32, +js: A.Names(), +ds: Tr.Defs(), +ks: A.Names(), +real: Nm.Trie<Bool>, +es: Tr.Defs(), +hd: Hd.Heads(Kept(ds, ks, real), D.Defs.keep(es, ks)), +S: Tr.Defs(), +eS: {S == Kept(ds, ks, real) : Tr.Defs()}, +a: Nat, +n: Nat,
  eb: {Nat.is_eq(U32.to_nat(U32.from_nat(List.length(&2, Bk.Def, S))), List.length(&2, Bk.Def, S)) == b : Bool}, al: Gr.All(Left.js(A.Small.ask(b, rows, e, js, S, a, n)), es)) -> Gr.All(js, es):
  ask.kept(b, rows, e, js, ds, ks, real, es, hd, a, n, (%eS : {Nat.is_eq(U32.to_nat(U32.from_nat(List.length(&2, Bk.Def, _))), List.length(&2, Bk.Def, _)) == b : Bool}; eb),
    (%eS : Gr.All(Left.js(A.Small.ask(b, rows, e, js, _, a, n)), es); al))

# the small book S is a variable here, and not the call that makes it: the kernel then has nothing to compute in it
def small.good(+S: Tr.Defs(), +more: U32, +js: A.Names(), +ds: Tr.Defs(), +ks: A.Names(), +real: Nm.Trie<Bool>, +es: Tr.Defs(), +hd: Hd.Heads(Kept(ds, ks, real), D.Defs.keep(es, ks)), eS: {S == Kept(ds, ks, real) : Tr.Defs()},
  al: Gr.All(Left.js(A.Small.left(more, js, S)), es)) -> Gr.All(js, es):
  +c = List.length(&2, Bk.Def, S)
  +at = A.Defs.place(S, A.Names.last(List.take(&2, Tr.Name(), js, 1n), Nil{}), 0n)
  ask.good(Nat.is_eq(U32.to_nat(U32.from_nat(c)), c), A.Store.rows(S, more), A.Store.names(S, more), js, ds, ks, real, es, hd, S, eS, at,
    1n+Nat.sub(A.Defs.place(S, A.Names.last(js, Nil{}), 0n), at), {==}, al)

# the small book that need says has heads for the bodies that es has not from ds
def Need.for(need: F.Need, +ds: Tr.Defs(), +es: Tr.Defs()) -> Data:
  match need:
    case F.Need{+ks, real, _}:
      Hd.Heads(Kept(ds, ks, real), D.Defs.keep(es, ks))

def need.good(need: F.Need, +more: U32, +js: A.Names(), +ds: Tr.Defs(), +es: Tr.Defs(), hd: Need.for(need, ds, es), al: Gr.All(Left.js(A.Need.left(more, js, F.Defs.shelf(ds), need)), es)) -> Gr.All(js, es):
  match need:
    case F.Need{+ks, +real, _}:
      small.good(Sb.Small.book(ks, real, F.Defs.shelf(ds)), more, js, ds, ks, real, es, hd, Sm.book_is(ds, ks, real), al)

# Which other bodies the book es may have
type Mode<-ds: Tr.Defs(), -es: Tr.Defs(), -sealed: Bool, -ls: F.Links> is Data:
  # none
  Mode.same{e: {es == ds : Tr.Defs()}}
  # those of the opaque defs, when the solver is asked for the others
  Mode.seals{eb: {sealed == False{} : Bool}, r: La.Defs.Resealed(ds, es), n: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}, el: {ls == F.Links.on(ds, Nm.Trie.empty{}) : F.Links}}

def need.same(need: F.Need, +ds: Tr.Defs()) -> Need.for(need, ds, ds):
  match need:
    case F.Need{+ks, +real, _}:
      Sm.made_heads(D.Defs.keep(ds, ks), real, Sb.Defs.is_open(D.Defs.keep(ds, ks), real))

def need.seals(need: F.Need, +ds: Tr.Defs(), +es: Tr.Defs(), r: La.Defs.Resealed(ds, es), +n: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}) -> Need.for(F.Need.sealed(False{}, need, F.Links.on(ds, Nm.Trie.empty{})), ds, es):
  match need:
    case F.Need{+ks, +real, _}:
      +m = F.Marks.sealed(ks, F.Links.on(ds, Nm.Trie.empty{}), real)
      Ss.heads(D.Defs.keep(ds, ks), D.Defs.keep(es, ks), m, Sb.Defs.is_open(D.Defs.keep(ds, ks), m), Ss.kept(ds, es, ks, r), Fs.not_open(ds, ks, real, n))

def mode.need(+ds: Tr.Defs(), +es: Tr.Defs(), +sealed: Bool, +ls: F.Links, +need: F.Need, m: Mode<ds, es, sealed, ls>) -> Need.for(F.Need.sealed(sealed, need, ls), ds, es):
  match m:
    case Mode.same{e}:
      %Equal.sym(Tr.Defs(), es, ds, e) : Need.for(F.Need.sealed(sealed, need, ls), ds, _)
      need.same(F.Need.sealed(sealed, need, ls), ds)
    case Mode.seals{eb, r, n, el}:
      %Equal.sym(Bool, sealed, False{}, eb) : Need.for(F.Need.sealed(_, need, ls), ds, es)
      %Equal.sym(F.Links, ls, F.Links.on(ds, Nm.Trie.empty{}), el) : Need.for(F.Need.sealed(False{}, need, _), ds, es)
      need.seals(need, ds, es, r, n)

def try.good(+t: A.Try, +sealed: Bool, +js: A.Names(), +ds: Tr.Defs(), +es: Tr.Defs(), +ls: F.Links, m: Mode<ds, es, sealed, ls>, al: Gr.All(Left.js(A.Try.left(t, sealed, js, F.Defs.shelf(ds), ls)), es)) -> Gr.All(js, es):
  match t:
    case A.Try{+n, +more}:
      need.good(A.Need.of(n, sealed, js, ls), more, js, ds, es, mode.need(ds, es, sealed, ls, A.Need.number(n, js, ls), m), al)

def then.good(l: A.Left, -next: A.Names() -> Bool -> A.Names(), -ds: Tr.Defs(), e: {A.Left.then(l, next) == Nil{} : A.Names()}, g: @js: A.Names() -> @b: Bool -> {next(js, b) == Nil{} : A.Names()} -> Gr.All(js, ds)) -> Gr.All(Left.js(l), ds):
  match l:
    case A.Left{js, short}:
      g(js, short, e)

def go.good(m: Nat, +t: A.Try, +sealed: Bool, js: A.Names(), +ds: Tr.Defs(), +es: Tr.Defs(), +ls: F.Links, +o: Mode<ds, es, sealed, ls>, e: {A.Names.go(m, t, sealed, js, F.Defs.shelf(ds), ls) == Nil{} : A.Names()}) -> Gr.All(js, es):
  match m js:
    case _ Nil{}:
      Unit{}
    case 0n Con{+k, +r}:
      %Equal.sym(A.Names(), Con{k, r}, Nil{}, e) : Gr.All(_, es)
      Unit{}
    case 1n+p Con{+k, +r}:
      +x = F.Defs.shelf(ds)
      try.good(t, sealed, Con{k, r}, ds, es, ls, o, then.good(A.Try.left(t, sealed, Con{k, r}, x, ls), l => b => A.Names.go(p, A.Try.next(t, b), sealed, l, x, ls), es, e,
        l => +b => z => go.good(p, A.Try.next(t, b), sealed, l, ds, es, ls, o, z)))

# The book
# --------

def is_nil(js: A.Names()) -> Bool:
  match js:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def if.good(js: A.Names(), -rest: A.Names(), -X: Type, -Y: Type, e: {A.Groups.if(js, u => rest) == Nil{} : A.Names()}, a: {js == Nil{} : A.Names()} -> X, b: {rest == Nil{} : A.Names()} -> Y) -> Sigma<X, _ => Y>:
  match js:
    case Nil{}:
      (a({==}), b(e))
    case Con{+k, +r}:
      K.ff(Sigma<X, _ => Y>, Equal.cong(A.Names(), Bool, l => is_nil(l), Con{k, r}, Nil{}, e))

# the names of the groups
def Named(gs: List<&2, A.Names()>) -> A.Names():
  match gs:
    case Nil{}:
      Nil{}
    case Con{js, rest}:
      List.append(&2, Tr.Name(), js, Named(rest))

# the names that are sealed and those that are not are all names
def keep.good(b: Bool, +k: Tr.Name(), -js: A.Names(), -ks: A.Names(), -rest: A.Names(), -ds: Tr.Defs(), g: Gr.All(js, ds) -> Gr.All(ks, ds) -> Gr.All(rest, ds),
  x: Gr.All(A.Names.keep(b, False{}, k, js), ds), y: Gr.All(A.Names.keep(b, True{}, k, ks), ds)) -> Gr.All(Con{k, rest}, ds):
  match b:
    case True{}:
      (h, y) = y
      (h, g(x, y))
    case False{}:
      (h, x) = x
      (h, g(x, y))

def part.good(js: A.Names(), +ls: F.Links, -ds: Tr.Defs(), x: Gr.All(A.Names.part(js, False{}, ls), ds), y: Gr.All(A.Names.part(js, True{}, ls), ds)) -> Gr.All(js, ds):
  match js:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      keep.good(F.Link.is_sealed(F.Links.get(k, ls)), k, A.Names.part(rest, False{}, ls), A.Names.part(rest, True{}, ls), rest, ds, a => b => part.good(rest, ls, ds, a, b), x, y)

def parts.join(+js: A.Names(), -ks: A.Names(), +ls: F.Links, -ds: Tr.Defs(),
  p: Sigma<Gr.All(A.Names.part(js, False{}, ls), ds), _ => Sigma<Gr.All(A.Names.part(js, True{}, ls), ds), _ => Gr.All(ks, ds)>>) -> Gr.All(List.append(&2, Tr.Name(), js, ks), ds):
  (a, p) = p
  (b, c) = p
  Gr.all.join(js, ks, ds, part.good(js, ls, ds, a, b), c)

def groups.good(gs: List<&2, A.Names()>, +ds: Tr.Defs(), +ls: F.Links, e: {A.Groups.left(gs, F.Defs.shelf(ds), ls) == Nil{} : A.Names()}) -> Gr.All(Named(gs), ds):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+js, +rest}:
      +x = F.Defs.shelf(ds)
      +no = A.Names.part(js, False{}, ls)
      +ye = A.Names.part(js, True{}, ls)
      parts.join(js, Named(rest), ls, ds, if.good(A.Part.left(False{}, js, x, ls), A.Groups.if(A.Part.left(True{}, js, x, ls), u => A.Groups.left(rest, x, ls)), Gr.All(no, ds), Sigma<Gr.All(ye, ds), _ => Gr.All(Named(rest), ds)>, e,
        y => go.good(6n, A.Try{0n, 0}, False{}, no, ds, ds, ls, Mode.same{{==}}, y),
        z => if.good(A.Part.left(True{}, js, x, ls), A.Groups.left(rest, x, ls), Gr.All(ye, ds), Gr.All(Named(rest), ds), z,
          y => go.good(6n, A.Try{0n, 0}, True{}, ye, ds, ds, ls, Mode.same{{==}}, y), w => groups.good(rest, ds, ls, w))))

def named.put(ends: Bool, -k: Tr.Name(), gs: List<&2, A.Names()>) -> {Named(A.Groups.put(ends, k, gs)) == Con{k, Named(gs)} : A.Names()}:
  match ends gs:
    case True{} _:
      {==}
    case False{} Nil{}:
      {==}
    case False{} Con{_, _}:
      {==}

def named(ds: Tr.Defs()) -> {Named(A.Groups.of(ds)) == Sl.Defs.names(ds) : A.Names()}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, _, _, _}, +rest}:
      Equal.trans(A.Names(), Named(A.Groups.put(A.Name.ends(k), k, A.Groups.of(rest))), Con{k, Named(A.Groups.of(rest))}, Con{k, Sl.Defs.names(rest)},
        named.put(A.Name.ends(k), k, A.Groups.of(rest)), Equal.cong(A.Names(), A.Names(), l => Con{k, l}, Named(A.Groups.of(rest)), Sl.Defs.names(rest), named(rest)))

def new.good(b: Bool, +ds: Tr.Defs(), +ls: F.Links, +n: {F.Defs.are_new(ds, Nm.Trie.empty{}) == b : Bool}, e: {A.Book.if(b, u => A.Groups.left(A.Groups.of(ds), F.Defs.shelf(ds), ls)) == Nil{} : A.Names()}) -> Gr.Good(ds):
  match b:
    case True{}:
      (Gr.good.go(ds, ds, 0n, n, {==}, (%named(ds) : Gr.All(_, ds); groups.good(A.Groups.of(ds), ds, ls, e))), Gr.distinct(ds, n))
    case False{}:
      K.ff(Gr.Good(ds), Equal.cong(A.Names(), Bool, l => is_nil(l), [X.Bytes.of("two defs of one name")], Nil{}, e))

# FACT: when the solver leaves nothing of ds, each def is typed and live, and no name is there twice
def book.good(+ds: Tr.Defs(), e: {A.Book.left(ds) == Nil{} : A.Names()}) -> Gr.Good(ds):
  new.good(F.Defs.are_new(ds, Nm.Trie.empty{}), ds, F.Links.on(ds, Nm.Trie.empty{}), {==}, e)
