import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/impl.bend as C
import ../../Compiler/Facts/impl.bend as F
import ../../Compiler/Facts/proofs/ask.bend as As
import ../../Compiler/Facts/proofs/groups.bend as Gr
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/shared/wasm/num.bend as N
import ../../Solver/spec.bend as D
import ../../Solver/Core/laws.bend as La
import ../../Solver/Core/proofs/laws.bend as Lp
import ../Text/impl.bend as X
import ./impl.bend as G
import ./spec.bend as S

# Gate: the proof of its law
# ==========================

def Bs() -> Data:
  List<&2, Word(8n)>

# the solver found the first n defs of the ones that it was asked for
def founds(n: Nat, +ds: List<&2, Bk.Def>, +rows: U32, +e: U32, +c: Nat, +m: {F.Marks.are_found(c, As.Answer(rows, e, ds, 0n, c)) == True{} : Bool}, +f: {N.fits(32n, c) == True{} : Bool}, +l: {Nat.is_le(n, c) == True{} : Bool}) -> La.Founds(ds, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +i = K.le.lt(p, c, l)
      +w = K.lt.weak(p, c, i)
      (As.one(ds, rows, e, 0n, c, p, m, N.fits.le(32n, p, c, w, f), i), founds(p, ds, rows, e, c, m, f, w))

def ran.good(+ds: List<&2, Bk.Def>, +f: {N.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool}, r: As.Ran<ds, 0n, List.length(&2, Bk.Def, ds)>) -> Gr.Good(ds):
  match r:
    case As.Ran{+rows, +e, +m}:
      +c = List.length(&2, Bk.Def, ds)
      Lp.Law.Book()(ds, founds(c, ds, rows, e, c, m, f, K.le.refl(c)))

def found.good(+ds: List<&2, Bk.Def>, h: {G.Book.is_found(ds) == True{} : Bool}) -> Gr.Good(ds):
  +n = List.length(&2, Bk.Def, ds)
  Gr.and.then(Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), u => F.Defs.try(G.Store.most, F.Defs.log(ds), ds, 0n, n), Gr.Good(ds),
    a => b => ran.good(ds, As.fits.of(n, a), As.tried(G.Store.most, F.Defs.log(ds), ds, 0n, n, b)), h)

# The result
# ----------

def Gave(p: Bs(), m: Bs(), ds: List<&2, Bk.Def>) -> Type:
  {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>} & D.Defs.Good(ds, 0n, ds) & La.Defs.Distinct(ds) & {m == C.Compiler.compile(p) : Bs()}

# an error is no module
def error.no(-X: Type, -r: Bs(), -m: Bs(), e: {G.Error.of(r) == m : Bs()}, no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> X:
  K.ff(X, Equal.sym(Bool, True{}, False{}, (%Equal.sym(Bs(), G.Error.of(r), m, e) : {S.Bytes.begin(X.Bytes.of("Error: "), _) == False{} : Bool}; no)))

def gave(+p: Bs(), +m: Bs(), +ds: List<&2, Bk.Def>, r: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, g: Gr.Good(ds), e: {m == C.Compiler.compile(p) : Bs()}) -> Gave(p, m, ds):
  (a, b) = g
  (r, (a, (b, e)))

def if.good(b: Bool, +ds: List<&2, Bk.Def>, +p: Bs(), +m: Bs(), r: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, i: {G.Book.is_found(ds) == b : Bool}, e: {G.Module.if(b, True{}, ds, p) == m : Bs()}, no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> Gave(p, m, ds):
  match b:
    case True{}:
      gave(p, m, ds, r, found.good(ds, i), Equal.sym(Bs(), C.Compiler.compile(p), m, e))
    case False{}:
      +l = U32.max(F.Defs.log(ds), 16)
      error.no(Gave(p, m, ds), X.Bytes.cat(G.Marks.first(ds, F.Book.marks(l, l, ds, 0, U32.from_nat(List.length(&2, Bk.Def, ds)))), X.Bytes.of(": expected a def that the solver finds")), m, e, no)

def read.good(o: Maybe<List<&2, Bk.Def>>, +p: Bs(), +m: Bs(), r: {Bk.Book.read(p) == o : Maybe<List<&2, Bk.Def>>}, e: {G.Module.read(o, True{}, p) == m : Bs()}, no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> Sigma<List<&2, Bk.Def>, ds => Gave(p, m, ds)>:
  match o:
    case Some{+ds}:
      (ds, if.good(G.Book.is_found(ds), ds, p, m, r, {==}, e, no))
    case None{}:
      error.no(Sigma<List<&2, Bk.Def>, ds => Gave(p, m, ds)>, X.Bytes.of("the bytes of the book are no book"), m, e, no)

def Whole(w: G.Written, m: Bs()) -> Type:
  Sigma<Bs(), p => Sigma<List<&2, Bk.Def>, ds => {w == G.Written.book{p} : G.Written} & Gave(p, m, ds)>>

def whole(+p: Bs(), -m: Bs(), g: Sigma<List<&2, Bk.Def>, ds => Gave(p, m, ds)>) -> Whole(G.Written.book{p}, m):
  (ds, h) = g
  (p, (ds, ({==}, h)))

def of.good(w: G.Written, +m: Bs(), e: {G.Module.of(w, True{}) == m : Bs()}, no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> Whole(w, m):
  match w:
    case G.Written.book{+p}:
      whole(p, m, read.good(Bk.Book.read(p), p, m, {==}, e, no))
    case G.Written.refused{+why}:
      error.no(Whole(G.Written.refused{why}, m), why, m, e, no)

def S.a_module_comes_from_a_good_book(write, files, m, e, no):
  of.good(write(files), m, e, no)
