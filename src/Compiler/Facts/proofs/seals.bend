import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Solver/spec.bend as D
import ../../../Solver/Core/rest.bend as Y
import ../../../Solver/Core/small.bend as Sb
import ../../../Solver/Core/proofs/shelf_tree.bend as Tr
import ../../shared/wasm/kit.bend as K
import ../impl.bend as F
import ../../../Solver/Core/proofs/laws.bend as Lp
import ./groups.bend as Gr

# Facts: no opaque def has its body in a small book for the others
# ================================================================

def No(-k: Tr.Name(), -real: Nm.Trie<Bool>) -> Data:
  {Y.Marks.has(k, real) == False{} : Bool}

# Taking a mark away
# ------------------

def less(b: Bool, +j: Tr.Name(), +k: Tr.Name(), +real: Nm.Trie<Bool>, h: {Bool.and(Bool.not(b), Y.Marks.has(k, real)) == False{} : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}) -> No(k, Nm.Trie.set(Bool, j, None{}, real)):
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : No(_, Nm.Trie.set(Bool, j, None{}, real))
      Equal.cong(Maybe<&2, Bool>, Bool, m => Tr.is_marked(m), Nm.Trie.get(Bool, j, Nm.Trie.set(Bool, j, None{}, real)), None{}, Np.get.same(Bool, j, None{}, real))
    case False{}:
      Equal.trans(Bool, Y.Marks.has(k, Nm.Trie.set(Bool, j, None{}, real)), Y.Marks.has(k, real), False{},
        Equal.cong(Maybe<&2, Bool>, Bool, m => Tr.is_marked(m), Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, j, None{}, real)), Nm.Trie.get(Bool, k, real),
          Np.get.other(Bool, k, j, None{}, real, Np.name.sym(j, k, e))), h)

def Pick(b: Bool, +j: Tr.Name(), +real: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  Bool.pick(Unit -> Nm.Trie<Bool>, b, u => Nm.Trie.set(Bool, j, None{}, real), u => real)(Unit{})

def still(b: Bool, +j: Tr.Name(), +k: Tr.Name(), +real: Nm.Trie<Bool>, +h: No(k, real)) -> No(k, Pick(b, j, real)):
  match b:
    case True{}:
      less(Sd.Name.is_eq(j, k), j, k, real, (%Equal.sym(Bool, Y.Marks.has(k, real), False{}, h) : {Bool.and(Bool.not(Sd.Name.is_eq(j, k)), _) == False{} : Bool}; K.and.f(Bool.not(Sd.Name.is_eq(j, k)))), {==})
    case False{}:
      h

def stays(ks: Tr.Names(), +ls: F.Links, +k: Tr.Name(), +real: Nm.Trie<Bool>, h: No(k, real)) -> No(k, F.Marks.sealed(ks, ls, real)):
  match ks:
    case Nil{}:
      h
    case Con{+j, +rest}:
      stays(rest, ls, k, Pick(F.Link.is_sealed(F.Links.get(j, ls)), j, real), still(F.Link.is_sealed(F.Links.get(j, ls)), j, k, real, h))

def here(b: Bool, +rest: Tr.Names(), +ls: F.Links, +j: Tr.Name(), +k: Tr.Name(), +real: Nm.Trie<Bool>, +s: {F.Link.is_sealed(F.Links.get(k, ls)) == True{} : Bool}, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Bool.or(b, Th.Names.has(rest, k)) == True{} : Bool},
  go: @+r: Nm.Trie<Bool> -> {Th.Names.has(rest, k) == True{} : Bool} -> No(k, F.Marks.sealed(rest, ls, r))) -> No(k, F.Marks.sealed(rest, ls, Pick(F.Link.is_sealed(F.Links.get(j, ls)), j, real))):
  match b:
    case True{}:
      +ej = Np.name.eq(j, k, e)
      stays(rest, ls, k, Pick(F.Link.is_sealed(F.Links.get(j, ls)), j, real),
        (%Equal.sym(Tr.Name(), j, k, ej) : No(k, Pick(F.Link.is_sealed(F.Links.get(_, ls)), _, real)); %Equal.sym(Bool, F.Link.is_sealed(F.Links.get(k, ls)), True{}, s) : No(k, Pick(_, k, real));
          Equal.cong(Maybe<&2, Bool>, Bool, m => Tr.is_marked(m), Nm.Trie.get(Bool, k, Nm.Trie.set(Bool, k, None{}, real)), None{}, Np.get.same(Bool, k, None{}, real))))
    case False{}:
      go(Pick(F.Link.is_sealed(F.Links.get(j, ls)), j, real), h)

# a name of ks that is opaque has no mark
def gone(ks: Tr.Names(), +ls: F.Links, +k: Tr.Name(), +real: Nm.Trie<Bool>, +s: {F.Link.is_sealed(F.Links.get(k, ls)) == True{} : Bool}, h: {Th.Names.has(ks, k) == True{} : Bool}) -> No(k, F.Marks.sealed(ks, ls, real)):
  match ks:
    case Nil{}:
      K.ff(No(k, real), h)
    case Con{+j, +rest}:
      here(Sd.Name.is_eq(j, k), rest, ls, j, k, real, s, {==}, h, +r => g => gone(rest, ls, k, r, s, g))

# The link of a def
# -----------------

def Links.at(-ds: Tr.Defs(), +k: Tr.Name(), +o: Bool) -> Data:
  {F.Link.is_sealed(Nm.Trie.get(F.Link, k, F.Links.put(ds, Nm.Trie.empty{}))) == o : Bool}

def link_if(b: Bool, +j: Tr.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +rest: Tr.Defs(), +k: Tr.Name(), +p: Bool, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Bool.or(b, False{}) == False{} : Bool}, x: Links.at(rest, k, p)) -> Links.at(Con{Bk.Def{j, T, v, o}, rest}, k, p):
  match b:
    case True{}:
      K.ft(Links.at(Con{Bk.Def{j, T, v, o}, rest}, k, p), h)
    case False{}:
      %Equal.sym(Maybe<&2, F.Link>, Nm.Trie.get(F.Link, k, F.Links.put(Con{Bk.Def{j, T, v, o}, rest}, Nm.Trie.empty{})), Nm.Trie.get(F.Link, k, F.Links.put(rest, Nm.Trie.empty{})),
        Np.get.other(F.Link, k, j, Some{F.Link.of(Bk.Def{j, T, v, o})}, F.Links.put(rest, Nm.Trie.empty{}), Np.name.sym(j, k, e))) : {F.Link.is_sealed(_) == p : Bool}
      x

def is_later(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case Some{1n+_}:
      False{}
    case _:
      True{}

def less_one(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case Some{1n+i}:
      Some{i}
    case _:
      None{}

def index_head(b: Bool, -m: Maybe<&2, Nat>, -q: Nat, h: {Lv.Book.index.if(b, m) == Some{1n+q} : Maybe<&2, Nat>}) -> {Bool.or(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      Equal.cong(Maybe<&2, Nat>, Bool, x => is_later(x), Some{0n}, Some{1n+q}, h)
    case False{}:
      {==}

def index_tail(b: Bool, m: Maybe<&2, Nat>, -q: Nat, h: {Lv.Book.index.if(b, m) == Some{1n+q} : Maybe<&2, Nat>}) -> {m == Some{q} : Maybe<&2, Nat>}:
  match b m:
    case True{} +m:
      K.ft({m == Some{q} : Maybe<&2, Nat>}, Equal.cong(Maybe<&2, Nat>, Bool, x => is_later(x), Some{0n}, Some{1n+q}, h))
    case False{} None{}:
      K.none.some(Nat, {None{} == Some{q} : Maybe<&2, Nat>}, 1n+q, h)
    case False{} Some{+i}:
      Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, x => less_one(x), Some{1n+i}, Some{1n+q}, h)

# the first def of its name is the one that the link tells of
def link(ds: Tr.Defs(), p: Nat, +k: Tr.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, h: {List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, +i: {Lv.Book.index(ds, k) == Some{p} : Maybe<&2, Nat>}) -> Links.at(ds, k, o):
  match ds p:
    case Nil{} p:
      K.none.some(Bk.Def, Links.at(Nil{}, k, o), Bk.Def{k, T, v, o}, h)
    case Con{+d, +rest} 0n:
      %Equal.sym(Bk.Def, d, Bk.Def{k, T, v, o}, K.some.inj(Bk.Def, d, Bk.Def{k, T, v, o}, h)) : Links.at(Con{_, rest}, k, o)
      %Equal.sym(Maybe<&2, F.Link>, Nm.Trie.get(F.Link, k, F.Links.put(Con{Bk.Def{k, T, v, o}, rest}, Nm.Trie.empty{})), Some{F.Link.of(Bk.Def{k, T, v, o})},
        Np.get.same(F.Link, k, Some{F.Link.of(Bk.Def{k, T, v, o})}, F.Links.put(rest, Nm.Trie.empty{}))) : {F.Link.is_sealed(_) == o : Bool}
      {==}
    case Con{Bk.Def{+j, +U, +w, +q}, +rest} 1n++r:
      link_if(Sd.Name.is_eq(j, k), j, U, w, q, rest, k, o, {==}, index_head(Sd.Name.is_eq(j, k), Lv.Book.index(rest, k), r, i),
        link(rest, r, k, T, v, o, h, index_tail(Sd.Name.is_eq(j, k), Lv.Book.index(rest, k), r, i)))

# with distinct names, the link tells of each def
def link_new(+ds: Tr.Defs(), +n: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}, +p: Nat, +k: Tr.Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +h: {List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}) -> Links.at(ds, k, o):
  link(ds, p, k, T, v, o, h, Gr.distinct(ds, n)(p, Bk.Def{k, T, v, o}, h))

# No body
# -------

def open_if(b: Bool, +k: Tr.Name(), +T: Bk.Term, +v: Bk.Term, o: Bool, +rest: Tr.Defs(), +real: Nm.Trie<Bool>, x: {b == True{} : Bool} -> {o == True{} : Bool} -> No(k, real), h: {Sb.Defs.is_open(rest, real) == False{} : Bool}) ->
  {Sb.Defs.is_open(D.Defs.keep.if(b, Bk.Def{k, T, v, o}, rest), real) == False{} : Bool}:
  match b o:
    case False{} _:
      h
    case True{} False{}:
      h
    case True{} True{}:
      %Equal.sym(Bool, Y.Marks.has(k, real), False{}, x({==}, {==})) : {Bool.or(_, Sb.Defs.is_open(rest, real)) == False{} : Bool}
      h

def open_go(rest: Tr.Defs(), +ds: Tr.Defs(), +p: Nat, +ks: Tr.Names(), +real: Nm.Trie<Bool>, +n: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}, +e: {Lp.drop(p, ds) == rest : Tr.Defs()}) ->
  {Sb.Defs.is_open(D.Defs.keep(rest, ks), F.Marks.sealed(ks, F.Links.on(ds, Nm.Trie.empty{}), real)) == False{} : Bool}:
  match rest:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, +o}, +t}:
      +m = F.Marks.sealed(ks, F.Links.on(ds, Nm.Trie.empty{}), real)
      +z = Gr.get.drop(p, ds, Bk.Def{k, T, v, o}, t, e)
      open_if(Th.Names.has(ks, k), k, T, v, o, D.Defs.keep(t, ks), m,
        hk => ho => gone(ks, F.Links.on(ds, Nm.Trie.empty{}), k, real,
          (%ho : Links.at(ds, k, _); link_new(ds, n, p, k, T, v, o, K.p2.fst({List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == t : Tr.Defs()}, z))), hk),
        open_go(t, ds, 1n+p, ks, real, n, K.p2.snd({List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == t : Tr.Defs()}, z)))

# FACT: in a small book with these marks no opaque def has its body
def not_open(+ds: Tr.Defs(), +ks: Tr.Names(), +real: Nm.Trie<Bool>, +n: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}) -> {Sb.Defs.is_open(D.Defs.keep(ds, ks), F.Marks.sealed(ks, F.Links.on(ds, Nm.Trie.empty{}), real)) == False{} : Bool}:
  open_go(ds, ds, 0n, ks, real, n, {==})
