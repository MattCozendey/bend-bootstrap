import Base
import ../../../src/Book/impl.bend as Bk
import ../../../src/Targets/Wasm/impl.bend as C
import ../../../src/Targets/Spirv/impl.bend as Cs
import ../../../src/Program/impl.bend as Pg
import ../../../src/Solver/spec.bend as D
import ../../../src/Solver/Core/laws.bend as La
import ../../../src/Theory/impl.bend as Th
import ../../../src/Front/Text/impl.bend as X
import ../../../src/Front/Gate/impl.bend as G
import ../../../src/Front/Gate/spec.bend as Sp

def Law.Module.Seals() -> Type:
  @write: (List<&2, Word(8n)> -> G.Written) -> @files: List<&2, Word(8n)> -> @m: List<&2, Word(8n)> ->
    {G.Gate.main(write, Sp.Command.module(files)) == m : List<&2, Word(8n)>} -> {Sp.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool} ->
      @ds: List<&2, Bk.Def> -> {write(files) == G.Written.book{ds} : G.Written} ->
        Sigma<List<&2, Word(8n)>, p => Sigma<List<&2, List<&2, Word(8n)>>, js =>
          {Sp.Defs.miss(Sp.Defs.without(ds, js), js) == True{} : Bool} & {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool} &
          {Bk.Book.read(p) == Some{Sp.Defs.without(ds, js)} : Maybe<List<&2, Bk.Def>>} & {m == C.Compiler.compile(p) : List<&2, Word(8n)>} &
          (@+es: List<&2, Bk.Def> -> La.Defs.Resealed(Sp.Defs.without(ds, js), es) -> Sp.Opaques.Good(es, 0n, es) -> D.Defs.Good(es, 0n, es))>>

law a_spirv_comes_from_a_good_part:
  for write: List<&2, Word(8n)> -> G.Written
  for +files: List<&2, Word(8n)>
  for +m: List<&2, Word(8n)>
  for e: {G.Gate.main(write, Sp.Command.spirv(files)) == m : List<&2, Word(8n)>}
  for no: {Sp.Bytes.begin(X.Bytes.of("Error: "), m) == False{} : Bool}
  exs p: List<&2, Word(8n)>
  exs ds: List<&2, Bk.Def>
  exs js: List<&2, List<&2, Word(8n)>>
  {write(files) == G.Written.book{ds} : G.Written} &
    D.Defs.Good(Sp.Defs.without(ds, js), 0n, Sp.Defs.without(ds, js)) &
    La.Defs.Distinct(Sp.Defs.without(ds, js)) &
    {Sp.Defs.miss(Sp.Defs.without(ds, js), js) == True{} : Bool} &
    {Th.Names.has(js, Pg.Program.name.main()) == False{} : Bool} &
    {Bk.Book.read(p) == Some{Sp.Defs.without(ds, js)} : Maybe<List<&2, Bk.Def>>} &
    {m == Cs.Compiler.compile(p) : List<&2, Word(8n)>}
