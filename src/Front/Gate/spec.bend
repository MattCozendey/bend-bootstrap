import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Wasm/impl.bend as C
import ../../Compiler/Spirv/impl.bend as Cs
import ../../Program/impl.bend as Pg
import ../../Solver/spec.bend as D
import ../../Solver/Core/laws.bend as La
import ../../Theory/impl.bend as Th
import ../Text/impl.bend as X
import ./impl.bend as G

# Gate: its law
# =============
#
# The kernel has no syntax of a source, so no law can say that a front end reads a source right. This one holds for
# each front end, right or wrong.

# whether bs begins with the bytes as
def Bytes.begin(as: List<&2, Word(8n)>, bs: List<&2, Word(8n)>) -> Bool:
  match as bs:
    case Nil{} _:
      True{}
    case Con{_, _} Nil{}:
      False{}
    case Con{a, r} Con{b, s}:
      Bool.and(U32.is_eq(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), Bytes.begin(r, s))

# the command that asks for the module of the program with these source files
def Command.module(files: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(77), files}

# the defs of ds with no name in js, in the same order
def Defs.without(ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      D.Defs.keep.if(Bool.not(Th.Names.has(js, k)), Bk.Def{k, T, v, o}, Defs.without(rest, js))

# whether t names none of js
def Term.miss(t: Bk.Term, +js: List<&2, List<&2, Word(8n)>>) -> Bool:
  match t:
    case Bk.Term.Ref{k}:
      Bool.not(Th.Names.has(js, k))
    case Bk.Term.Ann{x, T}:
      Bool.and(Term.miss(x, js), Term.miss(T, js))
    case Bk.Term.Let{_, v, f}:
      Bool.and(Term.miss(v, js), Term.miss(f, js))
    case Bk.Term.Typ{q}:
      Term.miss(q, js)
    case Bk.Term.Min{a, b}:
      Bool.and(Term.miss(a, js), Term.miss(b, js))
    case Bk.Term.All{_, A, B}:
      Bool.and(Term.miss(A, js), Term.miss(B, js))
    case Bk.Term.Lam{_, f}:
      Term.miss(f, js)
    case Bk.Term.App{_, f, x}:
      Bool.and(Term.miss(f, js), Term.miss(x, js))
    case Bk.Term.Sig{_, A, B}:
      Bool.and(Term.miss(A, js), Term.miss(B, js))
    case Bk.Term.Tup{_, a, b}:
      Bool.and(Term.miss(a, js), Term.miss(b, js))
    case Bk.Term.Prj{h}:
      Term.miss(h, js)
    case Bk.Term.Mat{_, h, m}:
      Bool.and(Term.miss(h, js), Term.miss(m, js))
    case Bk.Term.Eql{a, b, T}:
      Bool.and(Term.miss(a, js), Bool.and(Term.miss(b, js), Term.miss(T, js)))
    case Bk.Term.Rwt{e, P, f}:
      Bool.and(Term.miss(e, js), Bool.and(Term.miss(P, js), Term.miss(f, js)))
    case _:
      True{}

# whether no def of ds names one of js, in its type or its body
def Defs.miss(ds: List<&2, Bk.Def>, +js: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{_, T, v, _}, rest}:
      Bool.and(Bool.and(Term.miss(T, js), Term.miss(v, js)), Defs.miss(rest, js))

# LAW, a module comes from a good part: whatever the front end write is, when the program answers m and that is no
# error, then write gave the defs ds of a book for these files, and the part of ds without the defs js is well typed
# and live in itself, and no name is there twice. m is what our compiler gives for the bytes p, which our reader reads
# as that part. No def of the part names one of js, and main is not one of them: the program never uses what is left out
law a_module_comes_from_a_good_part:
  for write: List<&2, Word(8n)> -> G.Written
  for +files: List<&2, Word(8n)>
  for +m: List<&2, Word(8n)>
  for e: {G.Gate.main(write, Command.module(files)) == m : List<&2, Word(8n)>}
  for no: {Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}
  exs p: List<&2, Word(8n)>
  exs ds: List<&2, Bk.Def>
  exs js: List<&2, List<&2, Word(8n)>>
  {write(files) == G.Written.book{ds} : G.Written} &
    D.Defs.Good(Defs.without(ds, js), 0n, Defs.without(ds, js)) &
    La.Defs.Distinct(Defs.without(ds, js)) &
    {Defs.miss(Defs.without(ds, js), js) == True{} : Bool} &
    {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool} &
    {Bk.Book.read(p) == Some{Defs.without(ds, js)} : Maybe<List<&2, Bk.Def>>} &
    {m == C.Compiler.compile(p) : List<&2, Word(8n)>}

# Other bodies for opaque defs
# ----------------------------

def Opaque.Good(o: Bool, es: List<&2, Bk.Def>, i: Nat, d: Bk.Def) -> Type:
  match o:
    case True{}:
      D.Def.Good(es, i, d)
    case False{}:
      Unit

# each opaque def of rest, from the index i on, is typed and live in the book es
def Opaques.Good(+es: List<&2, Bk.Def>, +i: Nat, rest: List<&2, Bk.Def>) -> Type:
  match rest:
    case Nil{}:
      Unit
    case Con{Bk.Def{k, T, v, +o}, tail}:
      Sigma<Opaque.Good(o, es, i, Bk.Def{k, T, v, o}), _ => Opaques.Good(es, 1n+i, tail)>

# LAW, as a_module_comes_from_a_good_part, for other proofs: when the front end's book ds gives a module m, then m is what
# our compiler gives for the bytes p, which our reader reads as the part of ds without the defs js; no def of the part names
# one of js, and main is not one of them. And each def of a book es is typed and live in es, where es is the part with other
# bodies for its opaque defs, and these are typed and live in es
def Law.Module.Seals() -> Type:
  @write: (List<&2, Word(8n)> -> G.Written) -> @files: List<&2, Word(8n)> -> @m: List<&2, Word(8n)> ->
    {G.Gate.main(write, Command.module(files)) == m : List<&2, Word(8n)>} -> {Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool} ->
      @ds: List<&2, Bk.Def> -> {write(files) == G.Written.book{ds} : G.Written} ->
        Sigma<List<&2, Word(8n)>, p => Sigma<List<&2, List<&2, Word(8n)>>, js =>
          {Defs.miss(Defs.without(ds, js), js) == True{} : Bool} & {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool} &
          {Bk.Book.read(p) == Some{Defs.without(ds, js)} : Maybe<List<&2, Bk.Def>>} & {m == C.Compiler.compile(p) : List<&2, Word(8n)>} &
          (@+es: List<&2, Bk.Def> -> La.Defs.Resealed(Defs.without(ds, js), es) -> Opaques.Good(es, 0n, es) -> D.Defs.Good(es, 0n, es))>>

# SPIR-V
# ------

# the command that asks for the SPIR-V program of the program with these source files
def Command.spirv(files: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(83), files}

# LAW, a SPIR-V program comes from a good part: twin of a_module_comes_from_a_good_part for the SPIR-V compiler
law a_spirv_comes_from_a_good_part:
  for write: List<&2, Word(8n)> -> G.Written
  for +files: List<&2, Word(8n)>
  for +m: List<&2, Word(8n)>
  for e: {G.Gate.main(write, Command.spirv(files)) == m : List<&2, Word(8n)>}
  for no: {Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}
  exs p: List<&2, Word(8n)>
  exs ds: List<&2, Bk.Def>
  exs js: List<&2, List<&2, Word(8n)>>
  {write(files) == G.Written.book{ds} : G.Written} &
    D.Defs.Good(Defs.without(ds, js), 0n, Defs.without(ds, js)) &
    La.Defs.Distinct(Defs.without(ds, js)) &
    {Defs.miss(Defs.without(ds, js), js) == True{} : Bool} &
    {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool} &
    {Bk.Book.read(p) == Some{Defs.without(ds, js)} : Maybe<List<&2, Bk.Def>>} &
    {m == Cs.Compiler.compile(p) : List<&2, Word(8n)>}
