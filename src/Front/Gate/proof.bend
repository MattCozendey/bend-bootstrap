import Base
import ../../Book/impl.bend as Bk
import ../../Compiler/Wasm/impl.bend as C
import ../../Compiler/Spirv/impl.bend as Cs
import ../../Compiler/Spirv/Link/impl.bend as Slk
import ../../Compiler/Spirv/Build/impl.bend as Sb
import ../../Compiler/Spirv/proofs/build.bend as Sbu
import ../../Compiler/Build/impl.bend as Bd
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Facts/proofs/groups.bend as Gr
import ../../Compiler/Wasm/proofs/build.bend as Bu
import ../../Shared/proofs/kit.bend as K
import ../../Program/impl.bend as Pg
import ../../Solver/spec.bend as D
import ../../Solver/Core/laws.bend as La
import ../../Solver/Core/proofs/write.bend as Wp
import ../../Solver/Core/write.bend as Wr
import ../../Theory/impl.bend as Th
import ../Text/impl.bend as X
import ./ask.bend as A
import ./fast.bend as Fa
import ./impl.bend as G
import ./part.bend as P
import ./proofs/ask.bend as As
import ./proofs/fast.bend as Fst
import ./proofs/part.bend as Pp
import ./proofs/seals.bend as Se
import ./proofs/size.bend as Sz
import ./spec.bend as S
import ../../Compiler/Wasm/Build/impl.bend as Bui

# Gate: the proof of its law
# ==========================

def Bs() -> Data:
  List<&2, Word(8n)>

# The result
# ----------

# the gate gives the module of the bytes that it does not write
def build.same(+ds: List<&2, Bk.Def>) -> {G.Module.build(ds) == C.Compiler.compile(Wr.Write.book(ds)) : Bs()}:
  +p = Wr.Write.book(ds)
  +n = C.Compiler.fuel()
  %Bu.form.build(n, p) : {G.Module.build(ds) == _ : Bs()}
  %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, Wp.read_write(ds)) : {G.Module.build(ds) == Bui.Bytes.build.of(Bd.Own{}, Bd.Bytes.are_few(p, 0), n, _) : Bs()}
  %Sz.is_under_right(ds) : {G.Module.build(ds) == Bui.Bytes.build.of(Bd.Own{}, _, n, Some{ds}) : Bs()}
  {==}

def Whole(w: G.Written, m: Bs()) -> Type:
  Sigma<Bs(), p => Sigma<List<&2, Bk.Def>, ds => Sigma<List<&2, Bs()>, js => {w == G.Written.book{ds} : G.Written} &
    D.Defs.Good(S.Defs.without(ds, js), 0n, S.Defs.without(ds, js)) & La.Defs.Distinct(S.Defs.without(ds, js)) & {S.Defs.miss(S.Defs.without(ds, js), js) == True{} : Bool} &
    {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool} & {Bk.Book.read(p) == Some{S.Defs.without(ds, js)} : Maybe<List<&2, Bk.Def>>} & {m == C.Compiler.compile(p) : Bs()}>>>

# an error is no module
def error.no(-X: Type, -r: Bs(), -m: Bs(), e: {G.Error.of(r) == m : Bs()}, no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> X:
  K.ff(X, Equal.sym(Bool, True{}, False{}, (%Equal.sym(Bs(), G.Error.of(r), m, e) : {S.Bytes.begin(X.Bytes.of("Error: "), _) == False{} : Bool}; no)))

# q: the defs that the solver checks and the compiler gets, which are ds without js
def gave.of(+m: Bs(), +ds: List<&2, Bk.Def>, +q: List<&2, Bk.Def>, +js: List<&2, Bs()>, g: Gr.Good(q), x: {S.Defs.miss(q, js) == True{} : Bool}, y: {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool},
  +z: {q == S.Defs.without(ds, js) : List<&2, Bk.Def>}, e: {G.Module.build(q) == m : Bs()}) -> Whole(G.Written.book{ds}, m):
  (a, b) = g
  +p = Wr.Write.book(q)
  (p, (ds, (js, ({==}, ((%z : D.Defs.Good(_, 0n, _); a), ((%z : La.Defs.Distinct(_); b), ((%z : {S.Defs.miss(_, js) == True{} : Bool}; x), (y, ((%z : {Bk.Book.read(p) == Some{_} : Maybe<List<&2, Bk.Def>>}; Wp.read_write(q)),
    (%e : {_ == C.Compiler.compile(p) : Bs()}; build.same(q)))))))))))

def gave(+m: Bs(), +ds: List<&2, Bk.Def>, +q: List<&2, Bk.Def>, g: Gr.Good(q), w: Pp.Part(ds, q), e: {G.Module.build(q) == m : Bs()}) -> Whole(G.Written.book{ds}, m):
  match w:
    case (+js, (x, (y, z))):
      gave.of(m, ds, q, js, g, x, y, z, e)

def if.good(js: A.Names(), +ds: List<&2, Bk.Def>, +m: Bs(), i: {A.Book.left(P.Book.part(ds)) == js : A.Names()}, e: {G.Module.if(js, True{}, P.Book.part(ds)) == m : Bs()}, no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> Whole(G.Written.book{ds}, m):
  match js:
    case Nil{}:
      gave(m, ds, P.Book.part(ds), As.book.good(P.Book.part(ds), i), Pp.part_right(ds), e)
    case Con{+k, _}:
      error.no(Whole(G.Written.book{ds}, m), X.Bytes.cat(k, X.Bytes.of(": expected a def that the solver finds")), m, e, no)

def fast.good(ok: Bool, +ds: List<&2, Bk.Def>, +m: Bs(), +t: Nm.Trie<Bk.Def>,
  et: {t == Bd.Defs.of(P.Book.part(ds)) : Nm.Trie<Bk.Def>},
  +eo: {Fa.Book.fast(Bd.Known.work(t), P.Book.part(ds)) == ok : Bool},
  e: {G.Module.fast(ok, P.Book.part(ds), t) == m : Bs()},
  no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> Whole(G.Written.book{ds}, m):
  match ok:
    case True{}:
      +q = P.Book.part(ds)
      gave(m, ds, q, Fst.fast_good(Bd.Known.work(t), q, eo), Pp.part_right(ds),
        Equal.trans(Bs(), G.Module.build(q), G.Module.build.in(q, t, True{}), m,
          Equal.sym(Bs(), G.Module.build.in(q, t, True{}), G.Module.build(q), Fst.fast_build(q, t, et, eo)), e))
    case False{}:
      if.good(A.Book.left(P.Book.part(ds)), ds, m, {==}, e, no)

def of.good(w: G.Written, +m: Bs(), e: {G.Module.of(w, True{}) == m : Bs()}, no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> Whole(w, m):
  match w:
    case G.Written.book{+ds}:
      +q = P.Book.part(ds)
      +t = Bd.Defs.of(q)
      fast.good(Fa.Book.fast(Bd.Known.work(t), q), ds, m, t, {==}, {==}, e, no)
    case G.Written.refused{+why}:
      error.no(Whole(G.Written.refused{why}, m), why, m, e, no)
    case G.Written.short{+bs}:
      error.no(Whole(G.Written.short{bs}, m), X.Bytes.of("a book that the solver can judge"), m, e, no)

def S.a_module_comes_from_a_good_part(write, files, m, e, no):
  of.good(write(files), m, e, no)

# Other bodies for opaque defs
# ----------------------------

# what Law.Module.Seals says of the book ds and the module m
def Sealed(ds: List<&2, Bk.Def>, m: Bs()) -> Type:
  Sigma<Bs(), p => Sigma<List<&2, Bs()>, js =>
    {S.Defs.miss(S.Defs.without(ds, js), js) == True{} : Bool} & {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool} &
    {Bk.Book.read(p) == Some{S.Defs.without(ds, js)} : Maybe<List<&2, Bk.Def>>} & {m == C.Compiler.compile(p) : Bs()} &
    (@+es: List<&2, Bk.Def> -> La.Defs.Resealed(S.Defs.without(ds, js), es) -> S.Opaques.Good(es, 0n, es) -> D.Defs.Good(es, 0n, es))>>

# q: the part, which the solver checks and the compiler gets
def sealed.of(+m: Bs(), +ds: List<&2, Bk.Def>, +q: List<&2, Bk.Def>, +js: List<&2, Bs()>, x: {S.Defs.miss(q, js) == True{} : Bool}, y: {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool},
  +z: {q == S.Defs.without(ds, js) : List<&2, Bk.Def>}, e: {G.Module.build(q) == m : Bs()}, i: {A.Book.left(q) == Nil{} : A.Names()}) -> Sealed(ds, m):
  +p = Wr.Write.book(q)
  (p, (js, ((%z : {S.Defs.miss(_, js) == True{} : Bool}; x), (y, ((%z : {Bk.Book.read(p) == Some{_} : Maybe<List<&2, Bk.Def>>}; Wp.read_write(q)),
    ((%e : {_ == C.Compiler.compile(p) : Bs()}; build.same(q)),
      +es => r => o => Se.book.good(q, es, (%Equal.sym(List<&2, Bk.Def>, q, S.Defs.without(ds, js), z) : La.Defs.Resealed(_, es); r), i, o)))))))

def sealed(+m: Bs(), +ds: List<&2, Bk.Def>, +q: List<&2, Bk.Def>, w: Pp.Part(ds, q), e: {G.Module.build(q) == m : Bs()}, i: {A.Book.left(q) == Nil{} : A.Names()}) -> Sealed(ds, m):
  match w:
    case (+js, (x, (y, z))):
      sealed.of(m, ds, q, js, x, y, z, e, i)

def if.seals(js: A.Names(), +ds: List<&2, Bk.Def>, +m: Bs(), i: {A.Book.left(P.Book.part(ds)) == js : A.Names()}, e: {G.Module.if(js, True{}, P.Book.part(ds)) == m : Bs()}, no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> Sealed(ds, m):
  match js:
    case Nil{}:
      sealed(m, ds, P.Book.part(ds), Pp.part_right(ds), e, i)
    case Con{+k, _}:
      error.no(Sealed(ds, m), X.Bytes.cat(k, X.Bytes.of(": expected a def that the solver finds")), m, e, no)

def sealed.fast.of(+m: Bs(), +ds: List<&2, Bk.Def>, +q: List<&2, Bk.Def>, +js: List<&2, Bs()>, +k: Nat,
  x: {S.Defs.miss(q, js) == True{} : Bool}, y: {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool},
  +z: {q == S.Defs.without(ds, js) : List<&2, Bk.Def>}, e: {G.Module.build(q) == m : Bs()},
  +h: {Fa.Book.fast(k, q) == True{} : Bool}) -> Sealed(ds, m):
  +p = Wr.Write.book(q)
  (p, (js, ((%z : {S.Defs.miss(_, js) == True{} : Bool}; x), (y, ((%z : {Bk.Book.read(p) == Some{_} : Maybe<List<&2, Bk.Def>>}; Wp.read_write(q)),
    ((%e : {_ == C.Compiler.compile(p) : Bs()}; build.same(q)),
      +es => r => o => Fst.fast_seals(k, q, es, (%Equal.sym(List<&2, Bk.Def>, q, S.Defs.without(ds, js), z) : La.Defs.Resealed(_, es); r), h, o)))))))

def sealed.fast(+m: Bs(), +ds: List<&2, Bk.Def>, +q: List<&2, Bk.Def>, +k: Nat, w: Pp.Part(ds, q),
  e: {G.Module.build(q) == m : Bs()}, h: {Fa.Book.fast(k, q) == True{} : Bool}) -> Sealed(ds, m):
  match w:
    case (+js, (x, (y, z))):
      sealed.fast.of(m, ds, q, js, k, x, y, z, e, h)

def fast.seals(ok: Bool, +ds: List<&2, Bk.Def>, +m: Bs(), +t: Nm.Trie<Bk.Def>,
  et: {t == Bd.Defs.of(P.Book.part(ds)) : Nm.Trie<Bk.Def>},
  +eo: {Fa.Book.fast(Bd.Known.work(t), P.Book.part(ds)) == ok : Bool},
  e: {G.Module.fast(ok, P.Book.part(ds), t) == m : Bs()},
  no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> Sealed(ds, m):
  match ok:
    case True{}:
      +q = P.Book.part(ds)
      sealed.fast(m, ds, q, Bd.Known.work(t), Pp.part_right(ds),
        Equal.trans(Bs(), G.Module.build(q), G.Module.build.in(q, t, True{}), m,
          Equal.sym(Bs(), G.Module.build.in(q, t, True{}), G.Module.build(q), Fst.fast_build(q, t, et, eo)), e), eo)
    case False{}:
      if.seals(A.Book.left(P.Book.part(ds)), ds, m, {==}, e, no)

def of.seals(w: G.Written, +ds: List<&2, Bk.Def>, +m: Bs(), e: {G.Module.of(w, True{}) == m : Bs()}, no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}, +ew: {w == G.Written.book{ds} : G.Written}) -> Sealed(ds, m):
  +q = P.Book.part(ds)
  +t = Bd.Defs.of(q)
  fast.seals(Fa.Book.fast(Bd.Known.work(t), q), ds, m, t, {==}, {==}, (%ew : {G.Module.of(_, True{}) == m : Bs()}; e), no)

def Law.Module.Seals() -> S.Law.Module.Seals():
  write => files => +m => e => no => +ds => ew => of.seals(write(files), ds, m, e, no, ew)

# SPIR-V
# ------

# the gate gives the SPIR-V program of the bytes that it does not write
def spirv.build.same(+ds: List<&2, Bk.Def>) -> {G.Spirv.build(ds) == Cs.Compiler.compile(Wr.Write.book(ds)) : Bs()}:
  +p = Wr.Write.book(ds)
  +n = Cs.Compiler.fuel()
  %Sbu.form.build(n, p) : {G.Spirv.build(ds) == _ : Bs()}
  %Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, Wp.read_write(ds)) : {G.Spirv.build(ds) == Sb.Bytes.build.of(Slk.Box{}, Bd.Own{}, Bd.Bytes.are_few(p, 0), n, _) : Bs()}
  %Sz.is_under_right(ds) : {G.Spirv.build(ds) == Sb.Bytes.build.of(Slk.Box{}, Bd.Own{}, _, n, Some{ds}) : Bs()}
  {==}

def SpirvWhole(w: G.Written, m: Bs()) -> Type:
  Sigma<Bs(), p => Sigma<List<&2, Bk.Def>, ds => Sigma<List<&2, Bs()>, js => {w == G.Written.book{ds} : G.Written} &
    D.Defs.Good(S.Defs.without(ds, js), 0n, S.Defs.without(ds, js)) & La.Defs.Distinct(S.Defs.without(ds, js)) & {S.Defs.miss(S.Defs.without(ds, js), js) == True{} : Bool} &
    {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool} & {Bk.Book.read(p) == Some{S.Defs.without(ds, js)} : Maybe<List<&2, Bk.Def>>} & {m == Cs.Compiler.compile(p) : Bs()}>>>

def spirv.gave.of(+m: Bs(), +ds: List<&2, Bk.Def>, +q: List<&2, Bk.Def>, +js: List<&2, Bs()>, g: Gr.Good(q), x: {S.Defs.miss(q, js) == True{} : Bool}, y: {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool},
  +z: {q == S.Defs.without(ds, js) : List<&2, Bk.Def>}, e: {G.Spirv.build(q) == m : Bs()}) -> SpirvWhole(G.Written.book{ds}, m):
  (a, b) = g
  +p = Wr.Write.book(q)
  (p, (ds, (js, ({==}, ((%z : D.Defs.Good(_, 0n, _); a), ((%z : La.Defs.Distinct(_); b), ((%z : {S.Defs.miss(_, js) == True{} : Bool}; x), (y, ((%z : {Bk.Book.read(p) == Some{_} : Maybe<List<&2, Bk.Def>>}; Wp.read_write(q)),
    (%e : {_ == Cs.Compiler.compile(p) : Bs()}; spirv.build.same(q)))))))))))

def spirv.gave(+m: Bs(), +ds: List<&2, Bk.Def>, +q: List<&2, Bk.Def>, g: Gr.Good(q), w: Pp.Part(ds, q), e: {G.Spirv.build(q) == m : Bs()}) -> SpirvWhole(G.Written.book{ds}, m):
  match w:
    case (+js, (x, (y, z))):
      spirv.gave.of(m, ds, q, js, g, x, y, z, e)

def spirv.if.good(js: A.Names(), +ds: List<&2, Bk.Def>, +m: Bs(), i: {A.Book.left(P.Book.part(ds)) == js : A.Names()}, e: {G.Spirv.if(js, P.Book.part(ds)) == m : Bs()}, no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> SpirvWhole(G.Written.book{ds}, m):
  match js:
    case Nil{}:
      spirv.gave(m, ds, P.Book.part(ds), As.book.good(P.Book.part(ds), i), Pp.part_right(ds), e)
    case Con{+k, _}:
      error.no(SpirvWhole(G.Written.book{ds}, m), X.Bytes.cat(k, X.Bytes.of(": expected a def that the solver finds")), m, e, no)

def spirv.fast.good(ok: Bool, +ds: List<&2, Bk.Def>, +m: Bs(), +t: Nm.Trie<Bk.Def>,
  et: {t == Bd.Defs.of(P.Book.part(ds)) : Nm.Trie<Bk.Def>},
  +eo: {Fa.Book.fast(Bd.Known.work(t), P.Book.part(ds)) == ok : Bool},
  e: {G.Spirv.fast(ok, P.Book.part(ds), t) == m : Bs()},
  no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> SpirvWhole(G.Written.book{ds}, m):
  match ok:
    case True{}:
      +q = P.Book.part(ds)
      spirv.gave(m, ds, q, Fst.fast_good(Bd.Known.work(t), q, eo), Pp.part_right(ds),
        Equal.trans(Bs(), G.Spirv.build(q), G.Spirv.build.in(q, t, True{}), m,
          Equal.sym(Bs(), G.Spirv.build.in(q, t, True{}), G.Spirv.build(q), Fst.fast_spirv_build(q, t, et, eo)), e))
    case False{}:
      spirv.if.good(A.Book.left(P.Book.part(ds)), ds, m, {==}, e, no)

def spirv.of.good(w: G.Written, +m: Bs(), e: {G.Spirv.of(w) == m : Bs()}, no: {S.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}) -> SpirvWhole(w, m):
  match w:
    case G.Written.book{+ds}:
      +q = P.Book.part(ds)
      +t = Bd.Defs.of(q)
      spirv.fast.good(Fa.Book.fast(Bd.Known.work(t), q), ds, m, t, {==}, {==}, e, no)
    case G.Written.refused{+why}:
      error.no(SpirvWhole(G.Written.refused{why}, m), why, m, e, no)
    case G.Written.short{+bs}:
      error.no(SpirvWhole(G.Written.short{bs}, m), X.Bytes.of("a book that the solver can judge"), m, e, no)

def S.a_spirv_comes_from_a_good_part(write, files, m, e, no):
  spirv.of.good(write(files), m, e, no)
