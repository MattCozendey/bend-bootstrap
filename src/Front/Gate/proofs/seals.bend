import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/live.bend as Lv
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Facts/impl.bend as F
import ../../../Compiler/Facts/proofs/groups.bend as Gr
import ../../../Compiler/Facts/proofs/seals.bend as Fs
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Solver/spec.bend as D
import ../../../Solver/Core/laws.bend as La
import ../../../Solver/Core/rest.bend as Y
import ../../../Solver/Core/solver_laws.bend as Sl
import ../../../Solver/Core/proofs/laws.bend as Lp
import ../../../Solver/Core/proofs/shelf_tree.bend as Tr
import ../../Text/impl.bend as X
import ../ask.bend as A
import ../spec.bend as S
import ./ask.bend as As

# Gate: a def that is not opaque does not rest on opaque bodies
# =============================================================

# The names that are not opaque
# -----------------------------

def Held.if(is_sealed: Bool, -es: Tr.Defs(), -k: Tr.Name()) -> Type:
  match is_sealed:
    case True{}:
      Unit
    case False{}:
      Gr.Held(es, k)

# each name of ks that is not opaque has a good def in es
def All(ks: Tr.Names(), +ls: F.Links, -es: Tr.Defs()) -> Type:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      Sigma<Held.if(F.Link.is_sealed(F.Links.get(k, ls)), es, k), _ => All(rest, ls, es)>

def keep.good(b: Bool, +k: Tr.Name(), -js: A.Names(), -rest: A.Names(), +ls: F.Links, -es: Tr.Defs(), g: Gr.All(js, es) -> All(rest, ls, es), x: Gr.All(A.Names.keep(b, False{}, k, js), es)) -> Sigma<Held.if(b, es, k), _ => All(rest, ls, es)>:
  match b:
    case True{}:
      (Unit{}, g(x))
    case False{}:
      (h, x) = x
      (h, g(x))

def part.good(js: A.Names(), +ls: F.Links, -es: Tr.Defs(), x: Gr.All(A.Names.part(js, False{}, ls), es)) -> All(js, ls, es):
  match js:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      keep.good(F.Link.is_sealed(F.Links.get(k, ls)), k, A.Names.part(rest, False{}, ls), rest, ls, es, a => part.good(rest, ls, es, a), x)

def all.join(js: Tr.Names(), -ks: Tr.Names(), +ls: F.Links, -es: Tr.Defs(), a: All(js, ls, es), b: All(ks, ls, es)) -> All(List.append(&2, Tr.Name(), js, ks), ls, es):
  match js:
    case Nil{}:
      b
    case Con{+k, +rest}:
      (x, a) = a
      (x, all.join(rest, ks, ls, es, a, b))

def parts.join(+js: A.Names(), -ks: A.Names(), +ls: F.Links, -es: Tr.Defs(), p: Sigma<Gr.All(A.Names.part(js, False{}, ls), es), _ => Sigma<Unit, _ => All(ks, ls, es)>>) -> All(List.append(&2, Tr.Name(), js, ks), ls, es):
  (a, p) = p
  (_, c) = p
  all.join(js, ks, ls, es, part.good(js, ls, es, a), c)

def groups.good(gs: List<&2, A.Names()>, +ds: Tr.Defs(), +es: Tr.Defs(), +ls: F.Links, +o: As.Mode<ds, es, False{}, ls>, e: {A.Groups.left(gs, F.Defs.shelf(ds), ls) == Nil{} : A.Names()}) -> All(As.Named(gs), ls, es):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+js, +rest}:
      +x = F.Defs.shelf(ds)
      +no = A.Names.part(js, False{}, ls)
      parts.join(js, As.Named(rest), ls, es, As.if.good(A.Part.left(False{}, js, x, ls), A.Groups.if(A.Part.left(True{}, js, x, ls), u => A.Groups.left(rest, x, ls)), Gr.All(no, es), Sigma<Unit, _ => All(As.Named(rest), ls, es)>, e,
        y => As.go.good(6n, A.Try{0n, 0}, False{}, no, ds, es, ls, o, y),
        z => As.if.good(A.Part.left(True{}, js, x, ls), A.Groups.left(rest, x, ls), Unit, All(As.Named(rest), ls, es), z, y => Unit{}, w => groups.good(rest, ds, es, ls, o, w))))

# With the opaque ones
# --------------------

def new.then(a: Bool, -x: Bool, -y: Bool, e: {x == y : Bool}) -> {F.And.then(a, u => x) == F.And.then(a, u => y) : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      {==}

def new.same(ds: Tr.Defs(), es: Tr.Defs(), +s: Nm.Trie<Bool>, r: La.Defs.Resealed(ds, es)) -> {F.Defs.are_new(ds, s) == F.Defs.are_new(es, s) : Bool}:
  match ds es r:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{d, more} r:
      Empty.absurd({F.Defs.are_new(Nil{}, s) == F.Defs.are_new(Con{d, more}, s) : Bool}, r)
    case Con{d, rest} Nil{} r:
      Empty.absurd({F.Defs.are_new(Con{d, rest}, s) == F.Defs.are_new(Nil{}, s) : Bool}, r)
    case Con{Bk.Def{+k, _, _, _}, +rest} Con{Bk.Def{+j, _, _, _}, +more} Tuple{ek, Tuple{_, Tuple{_, Tuple{_, r}}}}:
      %ek : {F.And.then(Bool.not(Y.Marks.has(k, s)), u => F.Defs.are_new(rest, Y.Marks.put(k, s))) == F.And.then(Bool.not(Y.Marks.has(_, s)), u => F.Defs.are_new(more, Y.Marks.put(_, s))) : Bool}
      new.then(Bool.not(Y.Marks.has(k, s)), F.Defs.are_new(rest, Y.Marks.put(k, s)), F.Defs.are_new(more, Y.Marks.put(k, s)), new.same(rest, more, Y.Marks.put(k, s), r))

# a good def of its own name
def one.good(o: Bool, b: Bool, +es: Tr.Defs(), +p: Nat, +k: Tr.Name(), +T: Bk.Term, +v: Bk.Term, eb: {b == o : Bool}, at: {List.get(&2, Bk.Def, es, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, +i: {Lv.Book.index(es, k) == Some{p} : Maybe<&2, Nat>},
  h: Held.if(b, es, k), g: S.Opaque.Good(o, es, p, Bk.Def{k, T, v, o})) -> La.Good<es, p>:
  match o b:
    case True{} _:
      La.Good{Bk.Def{k, T, v, True{}}, at, g, i}
    case False{} False{}:
      Gr.held.at(es, p, k, i, h)
    case False{} True{}:
      K.ft(La.Good<es, p>, eb)

def merge(rd: Tr.Defs(), re: Tr.Defs(), +ds: Tr.Defs(), +es: Tr.Defs(), +p: Nat, +nd: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}, +ne: {F.Defs.are_new(es, Nm.Trie.empty{}) == True{} : Bool}, r: La.Defs.Resealed(rd, re),
  +ed: {Lp.drop(p, ds) == rd : Tr.Defs()}, +ee: {Lp.drop(p, es) == re : Tr.Defs()}, a: All(Sl.Defs.names(rd), F.Links.on(ds, Nm.Trie.empty{}), es), b: S.Opaques.Good(es, p, re)) -> D.Defs.Good(es, p, Lp.drop(p, es)):
  match rd re r:
    case Nil{} Nil{} _:
      %Equal.sym(Tr.Defs(), Lp.drop(p, es), Nil{}, ee) : D.Defs.Good(es, p, _)
      Unit{}
    case Nil{} Con{d, more} r:
      Empty.absurd(D.Defs.Good(es, p, Lp.drop(p, es)), r)
    case Con{d, rest} Nil{} r:
      Empty.absurd(D.Defs.Good(es, p, Lp.drop(p, es)), r)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Con{Bk.Def{+j, +U, +w, +q}, +more} Tuple{+ek, Tuple{eT, Tuple{+eo, Tuple{_, r}}}}:
      (h, a) = a
      (g, b) = b
      +zd = Gr.get.drop(p, ds, Bk.Def{k, T, v, o}, rest, ed)
      +ze = Gr.get.drop(p, es, Bk.Def{j, U, w, q}, more, ee)
      +gd = K.p2.fst({List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == rest : Tr.Defs()}, zd)
      +ge = K.p2.fst({List.get(&2, Bk.Def, es, p) == Some{Bk.Def{j, U, w, q}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, es) == more : Tr.Defs()}, ze)
      +b0 = F.Link.is_sealed(F.Links.get(k, F.Links.on(ds, Nm.Trie.empty{})))
      Lp.defs_next(es, p,
        one.good(q, b0, es, p, j, U, w, (%eo : {b0 == _ : Bool}; Fs.link_new(ds, nd, p, k, T, v, o, gd)), ge, Gr.distinct(es, ne)(p, Bk.Def{j, U, w, q}, ge), (%ek : Held.if(b0, es, _); h), g),
        merge(rest, more, ds, es, 1n+p, nd, ne, r, K.p2.snd({List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == rest : Tr.Defs()}, zd),
          K.p2.snd({List.get(&2, Bk.Def, es, p) == Some{Bk.Def{j, U, w, q}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, es) == more : Tr.Defs()}, ze), a, b))

def new.good(b: Bool, +ds: Tr.Defs(), +es: Tr.Defs(), +r: La.Defs.Resealed(ds, es), +n: {F.Defs.are_new(ds, Nm.Trie.empty{}) == b : Bool},
  e: {A.Book.if(b, u => A.Groups.left(A.Groups.of(ds), F.Defs.shelf(ds), F.Links.on(ds, Nm.Trie.empty{}))) == Nil{} : A.Names()}, o: S.Opaques.Good(es, 0n, es)) -> D.Defs.Good(es, 0n, es):
  match b:
    case True{}:
      +ls = F.Links.on(ds, Nm.Trie.empty{})
      merge(ds, es, ds, es, 0n, n, (%new.same(ds, es, Nm.Trie.empty{}, r) : {_ == True{} : Bool}; n), r, {==}, {==},
        (%As.named(ds) : All(_, ls, es); groups.good(A.Groups.of(ds), ds, es, ls, As.Mode.seals{{==}, r, n, {==}}, e)), o)
    case False{}:
      K.ff(D.Defs.Good(es, 0n, es), Equal.cong(A.Names(), Bool, l => As.is_nil(l), [X.Bytes.of("two defs of one name")], Nil{}, e))

# FACT: when the solver leaves nothing of ds, the book es with other good bodies for the opaque defs of ds is good
def book.good(+ds: Tr.Defs(), +es: Tr.Defs(), r: La.Defs.Resealed(ds, es), e: {A.Book.left(ds) == Nil{} : A.Names()}, o: S.Opaques.Good(es, 0n, es)) -> D.Defs.Good(es, 0n, es):
  new.good(F.Defs.are_new(ds, Nm.Trie.empty{}), ds, es, r, {==}, e, o)
