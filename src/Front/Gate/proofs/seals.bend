import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/live.bend as Lv
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Facts/impl.bend as F
import ../../../Compiler/Facts/proofs/groups.bend as Gr
import ../../../Compiler/Facts/proofs/seals.bend as Fs
import ../../../Shared/proofs/kit.bend as K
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
import ../../../Shared/proofs/split.bend as By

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

def new.same(ds: Tr.Defs(), es: Tr.Defs(), +s: Nm.Trie<Bool>, r: La.Defs.Resealed(ds, es)) -> {F.Defs.are_new(ds, s) == F.Defs.are_new(es, s) : Bool}:
  match ds es r:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{_, _} r:
      Empty.absurd({F.Defs.are_new(ds, s) == F.Defs.are_new(es, s) : Bool}, r)
    case Con{_, _} Nil{} r:
      Empty.absurd({F.Defs.are_new(ds, s) == F.Defs.are_new(es, s) : Bool}, r)
    case Con{Bk.Def{+k, _, _, _}, +rest} Con{Bk.Def{_, _, _, _}, +more} Tuple{ek, Tuple{_, Tuple{_, Tuple{_, r}}}}:
      %ek : {F.And.then(Bool.not(Y.Marks.has(k, s)), u => F.Defs.are_new(rest, Y.Marks.put(k, s))) == F.And.then(Bool.not(Y.Marks.has(_, s)), u => F.Defs.are_new(more, Y.Marks.put(_, s))) : Bool}
      By.bool(Bool.not(Y.Marks.has(k, s)), a => {F.And.then(a, u2 => F.Defs.are_new(rest, Y.Marks.put(k, s))) == F.And.then(a, u2 => F.Defs.are_new(more, Y.Marks.put(k, s))) : Bool}, new.same(rest, more, Y.Marks.put(k, s), r), {==})

def merge(rd: Tr.Defs(), re: Tr.Defs(), +ds: Tr.Defs(), +es: Tr.Defs(), +p: Nat, +nd: {F.Defs.are_new(ds, Nm.Trie.empty{}) == True{} : Bool}, +ne: {F.Defs.are_new(es, Nm.Trie.empty{}) == True{} : Bool}, r: La.Defs.Resealed(rd, re),
  +ed: {Lp.drop(p, ds) == rd : Tr.Defs()}, +ee: {Lp.drop(p, es) == re : Tr.Defs()}, a: All(Sl.Defs.names(rd), F.Links.on(ds, Nm.Trie.empty{}), es), b: S.Opaques.Good(es, p, re)) -> D.Defs.Good(es, p, Lp.drop(p, es)):
  match rd re r:
    case Nil{} Nil{} _:
      %Equal.sym(Tr.Defs(), Lp.drop(p, es), rd, ee) : D.Defs.Good(es, p, _)
      Unit{}
    case Nil{} Con{_, _} r:
      Empty.absurd(D.Defs.Good(es, p, Lp.drop(p, es)), r)
    case Con{_, _} Nil{} r:
      Empty.absurd(D.Defs.Good(es, p, Lp.drop(p, es)), r)
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Con{Bk.Def{+j, +U, +w, +q}, +more} Tuple{+ek, Tuple{_, Tuple{+eo, Tuple{_, r}}}}:
      (h, a) = a
      (g, b) = b
      +zd = Gr.get.drop(p, ds, Bk.Def{k, T, v, o}, rest, ed)
      +ze = Gr.get.drop(p, es, Bk.Def{j, U, w, q}, more, ee)
      +gd = K.p2.fst({List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == rest : Tr.Defs()}, zd)
      +ge = K.p2.fst({List.get(&2, Bk.Def, es, p) == Some{Bk.Def{j, U, w, q}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, es) == more : Tr.Defs()}, ze)
      +b0 = F.Link.is_sealed(F.Links.get(k, F.Links.on(ds, Nm.Trie.empty{})))
      Lp.defs_next(es, p,
        {\{True: _ => eb2 => at2 => h2 => g2 => La.Good{Bk.Def{j, U, w, True{}}, at2, g2, Gr.distinct(es, ne)(p, Bk.Def{j, U, w, q}, ge)}; \{False: \{False: eb2 => at2 => h2 => g2 => Gr.held.at(es, p, j, Gr.distinct(es, ne)(p, Bk.Def{j, U, w, q}, ge), h2); \{True: eb2 => at2 => h2 => g2 => K.ft(La.Good<es, p>, eb2); \{}}}; \{}}} : @o2: Bool -> @b2: Bool -> @eb2: {b2 == o2 : Bool} -> @at2: {List.get(&2, Bk.Def, es, p) == Some{Bk.Def{j, U, w, o2}} : Maybe<&2, Bk.Def>} -> @h2: Held.if(b2, es, j) -> @g2: S.Opaque.Good(o2, es, p, Bk.Def{j, U, w, o2}) -> La.Good<es, p>}(q, b0, (%eo : {b0 == _ : Bool}; Fs.link_new(ds, nd, p, k, T, v, o, gd)), ge, (%ek : Held.if(b0, es, _); h), g),
        merge(rest, more, ds, es, 1n+p, nd, ne, r, K.p2.snd({List.get(&2, Bk.Def, ds, p) == Some{Bk.Def{k, T, v, o}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, ds) == rest : Tr.Defs()}, zd),
          K.p2.snd({List.get(&2, Bk.Def, es, p) == Some{Bk.Def{j, U, w, q}} : Maybe<&2, Bk.Def>}, {Lp.drop(1n+p, es) == more : Tr.Defs()}, ze), a, b))

# FACT: when the solver leaves nothing of ds, the book es with other good bodies for the opaque defs of ds is good
def book.good(+ds: Tr.Defs(), +es: Tr.Defs(), +r: La.Defs.Resealed(ds, es), e: {A.Book.left(ds) == Nil{} : A.Names()}, o: S.Opaques.Good(es, 0n, es)) -> D.Defs.Good(es, 0n, es):
  By.bool.of(F.Defs.are_new(ds, Nm.Trie.empty{}), b => @e2: {A.Book.if(b, u => A.Parts.left(A.Defs.names(ds), F.Defs.shelf(ds), F.Links.on(ds, Nm.Trie.empty{}))) == Nil{} : A.Names()} -> D.Defs.Good(es, 0n, es), +n => e2 => (+ls = F.Links.on(ds, Nm.Trie.empty{}); merge(ds, es, ds, es, 0n, n, (%new.same(ds, es, Nm.Trie.empty{}, r) : {_ == True{} : Bool}; n), r, {==}, {==}, (%As.names(ds) : All(_, ls, es); (+x = F.Defs.shelf(ds); +no = A.Names.part(A.Defs.names(ds), False{}, ls); {\{Tuple: a => _ => part.good(A.Defs.names(ds), ls, es, a); \{}} : @p2: Sigma<Gr.All(A.Names.part(A.Defs.names(ds), False{}, ls), es), _2 => Unit> -> All(A.Defs.names(ds), ls, es)}(As.if.good(A.Part.left(False{}, A.Defs.names(ds), x, ls, A.Need.whole(A.Defs.names(ds))), A.Part.left(True{}, A.Defs.names(ds), x, ls, A.Need.whole(A.Defs.names(ds))), Gr.All(no, es), Unit, e2, y => As.go.good(6n, A.Try{0n, 0, A.Need.whole(A.Defs.names(ds))}, False{}, no, ds, es, ls, As.Mode.seals{{==}, r, n, {==}}, y), y => Unit{})))), o)), +n => e2 => K.ff(D.Defs.Good(es, 0n, es), Equal.cong(A.Names(), Bool, l => As.is_nil(l), [X.Bytes.of("two defs of one name")], Nil{}, e2)))(e)
