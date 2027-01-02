import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../ones.bend as On
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./solver_check.bend as Ck
import ./solver_failed.bend as Fd
import ./solver_hints.bend as H
import ./solver_limit.bend as Li
import ./solver_out.bend as O
import ./solver_part.bend as Pt
import ./solver_rest.bend as R
import ./solver_told.bend as To
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# What is known of each hint of a question
# ========================================

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def Defs() -> Data:
  List<&2, Bk.Def>

def Hints() -> Data:
  List<&2, Sl.Hint>

def Has(ks: Names(), k: Name()) -> Data:
  K.Yes(Th.Names.has(ks, k))


# ks: the names that the question asks for. left: the fuel that is left
type Tells<-i: D.Instance, -ks: Names(), -left: U32, -h: Sl.Hint> is Data:
  Tells.ok{x: Sp.Hint.Ok(i, h)}
  Tells.twice{k: Name(), eh: {h == Sl.Hint.twice{None{}, k} : Sl.Hint}, hk: Has(ks, k), hc: K.Yes(Nat.is_gt(Sl.Defs.count(Sl.Instance.book(i), k), 1n))}
  Tells.fuel{k: Name(), n: U32, eh: {h == Sl.Hint.fuel{k, n} : Sl.Hint}, hk: Has(Sl.Defs.names(Sl.Instance.book(i)), k), z: K.Yes(U32.is_zero(left))}
  Tells.best{x: Sp.Partial.Of<i, ks, h>}
  Tells.self{eh: {h == Sl.Hint.partial{Nil{}, i} : Sl.Hint}, hw: O.In(Sl.Instance.open(i), Sl.Defs.names(Sl.Instance.book(i))), hk: O.In(ks, Sl.Instance.open(i))}

def All(-i: D.Instance, -ks: Names(), -left: U32, hs: Hints()) -> Data:
  Sp.Every(Sl.Hint, hs, h => Tells<i, ks, left, h>)

def of_ok(hs: Hints(), +i: D.Instance, -ks: Names(), -left: U32, h: H.Listed(i, hs)) -> All(i, ks, left, hs):
  match hs h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Sp.And{a, b}:
      Sp.And{Tells.ok{a}, of_ok(rest, i, ks, left, b)}

def join(a: Hints(), -i: D.Instance, -ks: Names(), -left: U32, -b: Hints(), ha: All(i, ks, left, a), hb: All(i, ks, left, b)) -> All(i, ks, left, Te.append.of2(a, b)):
  match a ha:
    case Nil{} _:
      hb
    case Con{_, rest} Sp.And{x, y}:
      Sp.And{x, join(rest, i, ks, left, b, y, hb)}

# A name that has two defs
# ------------------------

type Twin<-ks: Names(), -book: Defs(), -m: V.Misnamed> is Data:
  Twin{k: Name(), em: {V.Misnamed{True{}, k} == m : V.Misnamed}, hk: Has(ks, k), hc: K.Yes(Nat.is_gt(Sl.Defs.count(book, k), 1n))}

def twin_next(+j: Name(), +rest: Names(), -book: Defs(), -m: V.Misnamed, x: Twin<rest, book, m>) -> Twin<Con{j, rest}, book, m>:
  match x:
    case Twin{+k, em, hk, hc}:
      Twin{k, em, Bo.or.r(Sd.Name.is_eq(j, k), Th.Names.has(rest, k), hk), hc}

def twin(ks: Names(), +book: Defs(), +m: V.Misnamed, e: {V.Names.twice(ks, H.Known(book)) == Some{m} : To.Bad()}) -> Twin<ks, book, m>:
  match ks:
    case Nil{}:
      K.ff(Twin<ks, book, m>, Equal.cong(To.Bad(), Bool, y => Maybe.is_some(&2, V.Misnamed, y), None{}, Some{m}, e))
    case Con{+k, +rest}:
      {\{Some: \{True: ex2 => e2 => Twin{k, Equal.cong(To.Bad(), V.Misnamed, y2 => {\{Some: m2 => m2; \{None: m; \{}}} : @m3: To.Bad() -> V.Misnamed}(y2), Some{V.Misnamed{True{}, k}}, Some{m}, e2), Bo.or.l(Sd.Name.is_eq(k, k), Th.Names.has(rest, k), Np.name.refl(k)), H.count_twice(Sl.Defs.count(book, k), (%H.counted(book, k) : {_ == Some{True{}} : Maybe<&2, Bool>}; ex2))}; \{False: ex2 => e2 => twin_next(k, rest, book, m, twin(rest, book, m, e2)); \{}}}; \{None: ex2 => e2 => twin_next(k, rest, book, m, twin(rest, book, m, e2)); \{}}} : @x2: Maybe<&2, Bool> -> @ex2: {Nm.Trie.get(Bool, k, H.Known(book)) == x2 : Maybe<&2, Bool>} -> @e2: {V.Name.twice(x2, k, V.Names.twice(rest, H.Known(book))) == Some{m} : To.Bad()} -> Twin<Con{k, rest}, book, m>}(Nm.Trie.get(Bool, k, H.Known(book)), {==}, e)

def none_r(a: Hints(), -b: Hints(), h: {Te.append.of2(a, b) == Nil{} : Hints()}) -> {b == Nil{} : Hints()}:
  match a:
    case Nil{}:
      h
    case Con{+x, +rest}:
      K.ft({b == Nil{} : Hints()}, (%h : {To.Hinted(Con{x, Te.append.of2(rest, b)}) == To.Hinted(_) : Bool}; {==}))

def less(hs: Hints(), +a: Names(), +b: Names(), +hi: O.In(a, b), h: K.No(To.Hinted(V.Hints.within(hs, V.Marks.of(b))))) -> K.No(To.Hinted(V.Hints.within(hs, V.Marks.of(a)))):
  match hs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      -t1 = V.Hints.within(rest, V.Marks.of(a))
      +k = V.Hint.name(x)
      {\{False: \{True: hab2 => h2 => K.ft(K.No(To.Hinted(t1)), h2); \{False: hab2 => h2 => less(rest, a, b, hi, h2); \{}}}; \{True: \{True: hab2 => h2 => h2; \{False: hab2 => h2 => K.ff(K.No(To.Hinted(V.Hint.put(False{}, x, t1))), hab2({==})); \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @hab2: (K.Yes(a2) -> K.Yes(b2)) -> @h2: K.No(To.Hinted(V.Hint.put(Bool.not(b2), x, V.Hints.within(rest, V.Marks.of(b))))) -> K.No(To.Hinted(V.Hint.put(Bool.not(a2), x, t1)))}(Y.Marks.has(k, V.Marks.of(a)), Y.Marks.has(k, V.Marks.of(b)), y => (%O.has_in(a, b, k, hi, (%Ck.marks(a, k) : {_ == True{} : Bool}; y)) : {Y.Marks.has(k, V.Marks.of(b)) == _ : Bool}; Ck.marks(b, k)), h)

def first_in(ks: Names(), +js: Names(), hn: K.Yes(Li.Some_(Name(), ks)), h: O.In(ks, js)) -> Has(js, V.Name.first(ks)):
  match ks:
    case Nil{}:
      K.ff(Has(js, V.Name.first(ks)), hn)
    case Con{+k, +rest}:
      K.and.l(Th.Names.has(js, k), Th.Names.within(rest, js), h)

def fuel_if(told: Bool, hs: Hints(), -i: D.Instance, -ks: Names(), -left: U32, -limit: Unit -> Hints(), +k: Name(), +n: U32, ha: All(i, ks, left, hs), hl: K.Yes(told) -> {hs == Nil{} : Hints()} -> All(i, ks, left, limit(Unit{})), hk: Has(Te.names.book(i), k), hz: K.No(told) -> K.Yes(U32.is_zero(left))) ->
  All(i, ks, left, V.Fuel.if(told, hs, limit, u => Sl.Hint.fuel{k, n})):
  match told hs:
    case True{} Con{_, _}:
      ha
    case True{} Nil{}:
      hl({==}, {==})
    case False{} hs:
      Sp.And{Tells.fuel{k, n, {==}, hk, hz({==})}, ha}
