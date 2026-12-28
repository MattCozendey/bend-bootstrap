import Base
import ../Session/Demand/inspect.bend as In
import ../demand.bend as Full
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Book/Same/impl.bend as Sm
import ../Compiler/impl.bend as C
import ../Compiler/Names/impl.bend as Nm
import ../Compiler/Native/impl.bend as Nt
import ../Compiler/Drive/impl.bend as Dr
import ../Compiler/Link/impl.bend as Lk
import ../Compiler/Build/impl.bend as Bd
import ../Compiler/Facts/impl.bend as Fx
import ../Incremental/impl.bend as Inc
import ../Incremental/Engine/impl.bend as En
import ../Session/Server/impl.bend as Sv
import ../Front/Term/impl.bend as T
import ../Front/Text/impl.bend as X
import ../Front/Parse/state.bend as Ps
import ../Front/Load/index.bend as I
import ../Front/Load/reach.bend as R
import ../Front/Load/impl.bend as L
import ../Front/Emit/kernel.bend as Kr
import ../Front/Emit/state.bend as Es
import ../Front/Emit/laws.bend as La
import ../Front/Emit/items.bend as Ei
import ../Front/Emit/solve.bend as Q
import ../Front/Emit/impl.bend as E
import ../Front/Gate/ask.bend as Ga
import ../Front/Gate/part.bend as Gp
import ../solver_contract/spec.bend as Contract
import ../Solver/spec.bend as D
import ../Solver/Core/solver_laws.bend as Sl
import ../Solver/Core/solver.bend as V
import ../Solver/Core/search.bend as F
import ../Solver/Core/search_book.bend as B
import ../Solver/Core/propose.bend as Pr
import ../Solver/Core/write.bend as Wr
import ../Theory/suggest.bend as Sg
import ./graph.bend as G
import ./diagnose.bend as Dg

# On-demand supercompiler server
# ==============================
#
# Unified Bend2 session holding ONE integrated incremental state:
#   kept    incremental front/parser state (Front/Load/impl.bend)
#   solver  kept proven solver session (Solver/Core/search.bend) + per-def step costs and hints
#   engine  incremental compiler engine (Session/Server/impl.bend + Incremental/Engine)
#   rev     revision counter (incremented on load and edit)
#   cursor  resumable fuel continuation for compile patches, check, synth, and suggest

# Types
# -----

def Name() -> Data:
  List<&2, Word(8n)>

type Scope is Data:
  Scope.def{}
  Scope.file{}
  Scope.cone{}
  Scope.all{}

type Cmd is Data:
  Cmd.load{bundle: X.Bytes}
  Cmd.edit{path: X.Bytes, bs: X.Bytes}
  Cmd.compile{entry: X.Bytes, fuel: U32}
  Cmd.check{scope: Scope, target: X.Bytes, fuel: U32}
  Cmd.synth{target: X.Bytes, fuel: U32}
  Cmd.holes{entry: Maybe<&2, X.Bytes>}
  Cmd.diagnose{path: X.Bytes}
  Cmd.cost{target: X.Bytes, top_k: U32}
  Cmd.hubs{entry: X.Bytes, top_k: U32}
  Cmd.why{def_name: X.Bytes, entry: X.Bytes}
  Cmd.suggest{root: X.Bytes, fuel: U32}
  Cmd.next{fuel: Maybe<&2, U32>}
  Cmd.status{}
  Cmd.halt{}
  Cmd.bad{}

# Copyable (Data) portion of the integrated server state
type KernelIndex is Data:
  KernelIndex{defs: Nm.Trie<Bk.Def>, copies: Nm.Trie<List<&2, X.Bytes>>}

type Meta is Data:
  Meta{
    program: L.Kept,
    kept: L.Kept,
    solver_defs: List<&2, Bk.Def>,
    solver_trie: KernelIndex,
    solver_open: List<&2, X.Bytes>,
    solver_rev: U32,
    solver_hints: Nm.Trie<List<&2, Sl.Hint>>,
    costs: Nm.Trie<U32>,
    cost_names: List<&2, X.Bytes>,
    engine: Sv.Server,
    engine_defs: List<&2, Bk.Def>,
    engine_trie: Nm.Trie<Bk.Def>,
    engine_loaded: Bool,
    rev: U32}

# Resumable fuel continuation for N (next)
type Cursor is Type:
  Cursor.none{}
  Cursor.compile{entry: X.Bytes}
  Cursor.gate{em: Emitted, is_main: Bool}
  Cursor.whole{}
  Cursor.check{sess: F.Session<B.Kept>, names: List<&2, X.Bytes>, target: X.Bytes, is_synth: Bool, fuel: U32}
  Cursor.suggest{search: Sg.Search, fuel: U32}

# Full integrated server state (linear because solver and cursor hold linear arrays)
type Demand is Type:
  Demand{meta: Meta, solver: Maybe<&1, F.Kept<B.Kept>>, cursor: Cursor}

type Turn is Type:
  Turn.halt{r: X.Bytes, meta: Meta}
  Turn.do{r: X.Bytes, next: Demand}

# Projections
# -----------

def Meta.rev(m: Meta) -> U32:
  match m:
    case Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, rev}:
      rev

def Meta.kept(m: Meta) -> L.Kept:
  match m:
    case Meta{_, kept, _, _, _, _, _, _, _, _, _, _, _, _}:
      kept

def Meta.costs(m: Meta) -> Nm.Trie<U32>:
  match m:
    case Meta{_, _, _, _, _, _, _, costs, _, _, _, _, _, _}:
      costs

def Meta.program(m: Meta) -> L.Kept:
  match m:
    case Meta{program, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      program

def Meta.with_program(m: Meta, program: L.Kept) -> Meta:
  match m:
    case Meta{_, k, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}:
      Meta{program, k, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}

def Meta.with_kept(m: Meta, k: L.Kept) -> Meta:
  match m:
    case Meta{program, _, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}:
      Meta{program, k, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}

def Meta.with_engine(m: Meta, en: Sv.Server, ed: List<&2, Bk.Def>, et: Nm.Trie<Bk.Def>, el: Bool) -> Meta:
  match m:
    case Meta{program, k, sd, st, so, sr, sh, cs, cn, _, _, _, _, rev}:
      Meta{program, k, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}

def Meta.with_engine_sv(m: Meta, en: Sv.Server) -> Meta:
  match m:
    case Meta{program, k, sd, st, so, sr, sh, cs, cn, _, ed, et, el, rev}:
      Meta{program, k, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}

def Meta.with_solver(m: Meta, sd: List<&2, Bk.Def>, st: KernelIndex, so: List<&2, X.Bytes>, sr: U32) -> Meta:
  match m:
    case Meta{program, k, _, _, _, _, sh, cs, cn, en, ed, et, el, rev}:
      Meta{program, k, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}

def Meta.with_costs_hints(m: Meta, sh: Nm.Trie<List<&2, Sl.Hint>>, cs: Nm.Trie<U32>, cn: List<&2, X.Bytes>) -> Meta:
  match m:
    case Meta{program, k, sd, st, so, sr, _, _, _, en, ed, et, el, rev}:
      Meta{program, k, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}

def Demand.meta(d: Demand) -> Meta:
  match d:
    case Demand{meta, _, _}:
      meta

def Turn.meta(t: Turn) -> Meta:
  match t:
    case Turn.halt{_, meta}:
      meta
    case Turn.do{_, next}:
      Demand.meta(next)

def Meta.open() -> Meta:
  Meta{
    L.Kept.first(Nil{}), L.Kept.first(Nil{}),
    Nil{}, KernelIndex{Nm.Trie.empty{}, Nm.Trie.empty{}}, Nil{}, 0, Nm.Trie.empty{},
    Nm.Trie.empty{}, Nil{},
    Sv.Server.open(Bd.Own{}, C.Compiler.fuel()), Nil{}, Nm.Trie.empty{}, False{},
    0}

def Demand.open() -> Demand:
  Demand{Meta.open(), None{}, Cursor.none{}}

# Cost accounting
# ---------------

def Cost.get(costs: Nm.Trie<U32>, k: X.Bytes) -> U32:
  Maybe.default(&2, U32, Nm.Trie.get(U32, k, costs), 0)

# record steps spent (given - left) for target def k, accumulating onto any previous count
def Cost.record(+costs: Nm.Trie<U32>, +k: X.Bytes, +given: U32, +left: U32) -> Nm.Trie<U32>:
  +spent = Bool.pick(U32, U32.is_ge(given, left), U32.sub(given, left), 0)
  Nm.Trie.set(U32, k, Some{U32.add(Cost.get(costs, k), spent)}, costs)

def Cost.add_name(had: Bool, k: X.Bytes, names: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match had:
    case True{}:
      names
    case False{}:
      Con{k, names}

type CostPair is Data:
  CostPair{costs: Nm.Trie<U32>, names: List<&2, X.Bytes>}

def Cost.track(+costs: Nm.Trie<U32>, names: List<&2, X.Bytes>, +k: X.Bytes, given: U32, left: U32) -> CostPair:
  +had = Maybe.is_some(&2, U32, Nm.Trie.get(U32, k, costs))
  CostPair{Cost.record(costs, k, given, left), Cost.add_name(had, k, names)}

# Binary encoding / decoding
# --------------------------

def Put(b: U32, r: X.Bytes) -> X.Bytes:
  Con{Sd.Byte.from_u32(b), r}

def Put.u32(+x: U32, r: X.Bytes) -> X.Bytes:
  Put(x, Put(U32.shrn(x, 8n), Put(U32.shrn(x, 16n), Put(U32.shrn(x, 24n), r))))

def Put.lp(+bs: X.Bytes, r: X.Bytes) -> X.Bytes:
  Put.u32(U32.from_nat(List.length(&2, Word(8n), bs)), List.append(&2, Word(8n), bs, r))

def Put.bool(b: Bool, r: X.Bytes) -> X.Bytes:
  Put(Bool.pick(U32, b, 1, 0), r)

def Put.err(why: X.Bytes) -> X.Bytes:
  Put(88, why)

type RdU32 is Data:
  RdU32{val: U32, rest: X.Bytes}

def Read.u32(bs: X.Bytes) -> Maybe<&2, RdU32>:
  match bs:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      Some{RdU32{X.Bytes.four(a, b, c, d), rest}}
    case _:
      None{}

type RdBytes is Data:
  RdBytes{bs: X.Bytes, rest: X.Bytes}

def Bytes.take_drop(n: Nat, bs: X.Bytes, acc: X.Bytes) -> RdBytes:
  match n bs:
    case 0n rest:
      RdBytes{List.reverse(&2, Word(8n), acc), rest}
    case 1n+p Con{b, rest}:
      Bytes.take_drop(p, rest, Con{b, acc})
    case 1n+_ Nil{}:
      RdBytes{List.reverse(&2, Word(8n), acc), Nil{}}

def Read.lp.of(m: Maybe<&2, RdU32>) -> Maybe<&2, RdBytes>:
  match m:
    case None{}:
      None{}
    case Some{RdU32{len, rest}}:
      Some{Bytes.take_drop(U32.to_nat(len), rest, Nil{})}

def Read.lp(bs: X.Bytes) -> Maybe<&2, RdBytes>:
  Read.lp.of(Read.u32(bs))

def NonEmpty.or(bs: X.Bytes, fallback: X.Bytes) -> X.Bytes:
  match bs:
    case Nil{}:
      fallback
    case Con{b, r}:
      Con{b, r}

def Scope.of(+b: U32) -> Maybe<&2, Scope>:
  Bool.pick(Maybe<&2, Scope>, U32.is_eq(b, 0), Some{Scope.def{}},
    Bool.pick(Maybe<&2, Scope>, U32.is_eq(b, 1), Some{Scope.file{}},
      Bool.pick(Maybe<&2, Scope>, U32.is_eq(b, 2), Some{Scope.cone{}},
        Bool.pick(Maybe<&2, Scope>, U32.is_eq(b, 3), Some{Scope.all{}}, None{}))))

def Cmd.read.edit2(path: X.Bytes, m: Maybe<&2, RdBytes>) -> Cmd:
  match m:
    case Some{RdBytes{bs, _}}:
      Cmd.edit{path, bs}
    case None{}:
      Cmd.bad{}

def Cmd.read.edit(m: Maybe<&2, RdBytes>) -> Cmd:
  match m:
    case Some{RdBytes{path, rest}}:
      Cmd.read.edit2(path, Read.lp(rest))
    case None{}:
      Cmd.bad{}

def Cmd.read.u32_lp2(f: U32 -> X.Bytes -> Cmd, x: U32, m: Maybe<&2, RdBytes>) -> Cmd:
  match m:
    case Some{RdBytes{bs, _}}:
      f(x, bs)
    case None{}:
      Cmd.bad{}

def Cmd.read.u32_lp(f: U32 -> X.Bytes -> Cmd, m: Maybe<&2, RdU32>) -> Cmd:
  match m:
    case Some{RdU32{x, rest}}:
      Cmd.read.u32_lp2(f, x, Read.lp(rest))
    case None{}:
      Cmd.bad{}

def Cmd.read.check2(sc: Maybe<&2, Scope>, rest: X.Bytes) -> Cmd:
  match sc:
    case Some{s}:
      Cmd.read.u32_lp(fuel => target => Cmd.check{s, target, fuel}, Read.u32(rest))
    case None{}:
      Cmd.bad{}

def Cmd.read.check(bs: X.Bytes) -> Cmd:
  match bs:
    case Con{b, rest}:
      Cmd.read.check2(Scope.of(Sd.Byte.to_u32(b)), rest)
    case Nil{}:
      Cmd.bad{}

def Cmd.read.lp1(f: X.Bytes -> Cmd, m: Maybe<&2, RdBytes>) -> Cmd:
  match m:
    case Some{RdBytes{bs, _}}:
      f(bs)
    case None{}:
      Cmd.bad{}

def Cmd.read.holes_of(bs: X.Bytes) -> Cmd:
  match bs:
    case Nil{}:
      Cmd.holes{None{}}
    case Con{b, r}:
      Cmd.holes{Some{Con{b, r}}}

def Cmd.read.why2(def_name: X.Bytes, m: Maybe<&2, RdBytes>) -> Cmd:
  match m:
    case Some{RdBytes{entry, _}}:
      Cmd.why{def_name, NonEmpty.or(entry, X.Bytes.of("main"))}
    case None{}:
      Cmd.bad{}

def Cmd.read.why(m: Maybe<&2, RdBytes>) -> Cmd:
  match m:
    case Some{RdBytes{def_name, rest}}:
      Cmd.read.why2(def_name, Read.lp(rest))
    case None{}:
      Cmd.bad{}

def Cmd.read.next(m: Maybe<&2, RdU32>) -> Cmd:
  match m:
    case Some{RdU32{fuel, _}}:
      Cmd.next{Some{fuel}}
    case None{}:
      Cmd.next{None{}}

def Cmd.if(hit: Bool, yes: Unit -> Cmd, no: Unit -> Cmd) -> Cmd:
  match hit:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

def Cmd.of(+b: U32, +p: X.Bytes) -> Cmd:
  Cmd.if(U32.is_eq(b, 76), u => Cmd.load{p}, u =>
    Cmd.if(U32.is_eq(b, 69), u => Cmd.read.edit(Read.lp(p)), u =>
      Cmd.if(U32.is_eq(b, 67), u => Cmd.read.u32_lp(fuel => entry => Cmd.compile{NonEmpty.or(entry, X.Bytes.of("main")), fuel}, Read.u32(p)), u =>
        Cmd.if(U32.is_eq(b, 75), u => Cmd.read.check(p), u =>
          Cmd.if(U32.is_eq(b, 83), u => Cmd.read.u32_lp(fuel => target => Cmd.synth{target, fuel}, Read.u32(p)), u =>
            Cmd.if(U32.is_eq(b, 72), u => Cmd.read.lp1(Cmd.read.holes_of, Read.lp(p)), u =>
              Cmd.if(U32.is_eq(b, 68), u => Cmd.read.lp1(path => Cmd.diagnose{path}, Read.lp(p)), u =>
                Cmd.if(U32.is_eq(b, 84), u => Cmd.read.u32_lp(top_k => target => Cmd.cost{target, top_k}, Read.u32(p)), u =>
                  Cmd.if(U32.is_eq(b, 85), u => Cmd.read.u32_lp(top_k => entry => Cmd.hubs{NonEmpty.or(entry, X.Bytes.of("main")), top_k}, Read.u32(p)), u =>
                    Cmd.if(U32.is_eq(b, 87), u => Cmd.read.why(Read.lp(p)), u =>
                      Cmd.if(U32.is_eq(b, 71), u => Cmd.read.u32_lp(fuel => root => Cmd.suggest{NonEmpty.or(root, X.Bytes.of("main")), fuel}, Read.u32(p)), u =>
                        Cmd.if(U32.is_eq(b, 78), u => Cmd.read.next(Read.u32(p)), u =>
                          Cmd.if(U32.is_eq(b, 81), u => Cmd.halt{}, u => Cmd.if(U32.is_eq(b, 90), u => Cmd.status{}, u => Cmd.bad{}))))))))))))))

def Cmd.read(p: X.Bytes) -> Cmd:
  match p:
    case Con{b, rest}:
      Cmd.of(Sd.Byte.to_u32(b), rest)
    case Nil{}:
      Cmd.bad{}

# Front emission helpers
# ----------------------

type Emitted is Data:
  Emitted.ok{ds: List<&2, Bk.Def>, copies: Nm.Trie<List<&2, X.Bytes>>}
  Emitted.err{why: X.Bytes}

# A template can have many kernel names and no unspecialized body.
# Collect only emitted items, using the emitter's owner for each copy.
def Copies.add(o: Maybe<&2, Q.Own>, n: U32, +ns: X.Names, +index: Nm.Trie<List<&2, X.Bytes>>) -> Nm.Trie<List<&2, X.Bytes>>:
  match o:
    case Some{Q.Own.item{k, False{}, T.Arg{_, _}}}:
      +src = X.Names.text(ns, k)
      +prev = Maybe.default(&2, List<&2, X.Bytes>, Nm.Trie.get(List<&2, X.Bytes>, src, index), Nil{})
      Nm.Trie.set(List<&2, X.Bytes>, src, Some{Con{X.Names.text(ns, n), prev}}, index)
    case _:
      index

def Copies.of(ds: List<&2, Kr.Def>, +ns: X.Names, +owners: T.Tab<Q.Own>, acc: Nm.Trie<List<&2, X.Bytes>>) -> Nm.Trie<List<&2, X.Bytes>>:
  match ds:
    case Nil{}:
      acc
    case Con{Kr.Def{+n, _, _, _}, rest}:
      Copies.of(rest, ns, owners, Copies.add(T.Tab.get(Q.Own, owners, n), n, ns, acc))

def Copies.for(check: Bool, ds: List<&2, Kr.Def>, ns: X.Names, owners: T.Tab<Q.Own>) -> Nm.Trie<List<&2, X.Bytes>>:
  match check:
    case False{}:
      Nm.Trie.empty{}
    case True{}:
      Copies.of(ds, ns, owners, Nm.Trie.empty{})

def Emitted.of(check: Bool, r: Es.Out<List<&2, Kr.Def>>) -> Emitted:
  match r:
    case Es.Got{Es.Run{+s, Q.Ses{_, owners, _}}, +ds}:
      Emitted.ok{Kr.Defs.book(ds, Es.St.names(s), Nil{}), Copies.for(check, ds, Es.St.names(s), owners)}
    case Es.Exc{Es.Run{s, _}, Es.Exn.bad{k, why}}:
      Emitted.err{X.Bytes.cat(X.Names.text(Es.St.names(s), k), X.Bytes.cat(X.Bytes.of(": expected "), X.Bytes.of(why)))}
    case Es.Exc{_, Es.Exn.out{_, why}}:
      Emitted.err{X.Bytes.cat(X.Bytes.of("the kernel cannot say this program: "), X.Bytes.of(why))}
    case Es.Exc{Es.Run{s, _}, Es.Exn.model{k}}:
      Emitted.err{X.Bytes.cat(X.Bytes.of("the kernel cannot say this program: no term was found for the type of "), X.Names.text(Es.St.names(s), k))}
    case Es.Exc{_, _}:
      Emitted.err{X.Bytes.of("a circle of defs")}

# for synth on an unfilled law, supply a neutral placeholder model so Emit outputs its exact type
def World.stub_law_tld(t: Maybe<&2, T.Tld>, +k: U32, bk: T.Book) -> T.Book:
  match t:
    case Some{T.Def{n, x, ks, A, _, u, False{}, False{}, at, _}}:
      T.Book.put(bk, k, T.Def{n, x, ks, A, None{}, u, False{}, False{}, at, Some{T.Rfl{}}})
    case _:
      bk

def World.stub_law_id(id: Maybe<&2, U32>, +w: Ps.World) -> Ps.World:
  match id:
    case Some{+k}:
      +bk = Ps.World.book(w)
      Ps.World.rebook(w, World.stub_law_tld(T.Book.tld(bk, k), k, bk))
    case None{}:
      w

def World.stub_law(w: Ps.World, target: Maybe<&2, X.Bytes>) -> Ps.World:
  match target:
    case None{}:
      w
    case Some{name}:
      +w0 = w
      World.stub_law_id(X.Names.find(Ps.World.names(w0), name), w0)

def Load.emit(r: L.Res, +module: Bool, +check_laws: Bool, stub: Maybe<&2, X.Bytes>) -> Emitted:
  match r:
    case L.Res.bad{path, at, why}:
      Emitted.err{X.Bytes.cat(path, X.Bytes.cat(X.Bytes.of(":"), X.Bytes.cat(X.Bytes.num(at), X.Bytes.cat(X.Bytes.of(": expected "), why))))}
    case L.Res.ok{l}:
      +w = World.stub_law(L.Load.program(l), stub)
      Emitted.of(Bool.and(check_laws, Bool.not(module)), Es.C.bind(Unit, List<&2, Kr.Def>,
        Es.C.if(Unit, check_laws, u => La.Book.laws(), u => Es.C.pure(Unit, Unit{})),
        u => do Es.C<List<&2, Kr.Def>>:
          +ds : List<&2, Kr.Def> <- E.Book.emit()
          Es.C.if(Unit, module, u => Es.C.bind(Unit, Unit, La.Book.no_bare(ds), u => La.Book.runs()), u => Es.C.pure(Unit, Unit{}))
          return ds)(Es.Run{Es.St.first(Ps.World.book(w), Ps.World.names(w), True{}), Q.Ses.first}))

# Book diffing for incremental Solver and Engine
# ----------------------------------------------

def Defs.trie(ds: List<&2, Bk.Def>, t: Nm.Trie<Bk.Def>) -> Nm.Trie<Bk.Def>:
  match ds:
    case Nil{}:
      t
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Defs.trie(rest, Nm.Trie.set(Bk.Def, k, Some{Bk.Def{k, T, v, o}}, t))

def Defs.all_in(ks: List<&2, X.Bytes>, +t: Nm.Trie<Bk.Def>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Bool.and(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, t)), Defs.all_in(rest, t))

def Defs.upserts_diff(new_ds: List<&2, Bk.Def>, +old_t: Nm.Trie<Bk.Def>, +acc: List<&2, Inc.DefDelta>) -> List<&2, Inc.DefDelta>:
  match new_ds:
    case Nil{}:
      acc
    case Con{Bk.Def{+k, +T, +v, +o}, rest}:
      +d : Bk.Def = Bk.Def{k, T, v, o}
      +acc1 = Bool.pick(List<&2, Inc.DefDelta>, En.Def.same(Nm.Trie.get(Bk.Def, k, old_t), Some{d}), acc, Con{Inc.DefDelta.upsert{d}, acc})
      Defs.upserts_diff(rest, old_t, acc1)

def Defs.removes_diff(old_ds: List<&2, Bk.Def>, +new_t: Nm.Trie<Bk.Def>, +acc: List<&2, Inc.DefDelta>) -> List<&2, Inc.DefDelta>:
  match old_ds:
    case Nil{}:
      acc
    case Con{Bk.Def{+k, _, _, _}, rest}:
      +acc1 = Bool.pick(List<&2, Inc.DefDelta>, Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, new_t)), acc, Con{Inc.DefDelta.remove{k}, acc})
      Defs.removes_diff(rest, new_t, acc1)

def Engine.diff(old_ds: List<&2, Bk.Def>, old_t: Nm.Trie<Bk.Def>, new_ds: List<&2, Bk.Def>, new_t: Nm.Trie<Bk.Def>) -> List<&2, Inc.DefDelta>:
  Defs.removes_diff(old_ds, new_t, Defs.upserts_diff(new_ds, old_t, Nil{}))

def Solver.puts_diff(new_ds: List<&2, Bk.Def>, +old_t: Nm.Trie<Bk.Def>, +acc: List<&2, Sl.Change>) -> List<&2, Sl.Change>:
  match new_ds:
    case Nil{}:
      acc
    case Con{Bk.Def{+k, +T, +v, +o}, rest}:
      +d : Bk.Def = Bk.Def{k, T, v, o}
      +acc1 = Bool.pick(List<&2, Sl.Change>, En.Def.same(Nm.Trie.get(Bk.Def, k, old_t), Some{d}), acc, Con{Sl.Change.put{d, False{}}, acc})
      Solver.puts_diff(rest, old_t, acc1)

def Solver.drops_diff(old_ds: List<&2, Bk.Def>, +new_t: Nm.Trie<Bk.Def>, +acc: List<&2, Sl.Change>) -> List<&2, Sl.Change>:
  match old_ds:
    case Nil{}:
      acc
    case Con{Bk.Def{+k, _, _, _}, rest}:
      +acc1 = Bool.pick(List<&2, Sl.Change>, Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, new_t)), acc, Con{Sl.Change.drop{k}, acc})
      Solver.drops_diff(rest, new_t, acc1)

def Solver.diff(old_ds: List<&2, Bk.Def>, old_t: Nm.Trie<Bk.Def>, new_ds: List<&2, Bk.Def>, new_t: Nm.Trie<Bk.Def>) -> List<&2, Sl.Change>:
  Solver.drops_diff(old_ds, new_t, Solver.puts_diff(new_ds, old_t, Nil{}))

def Solver.apply_changes(cs: List<&2, Sl.Change>, sk: F.Kept<B.Kept>) -> F.Kept<B.Kept>:
  match cs:
    case Nil{}:
      sk
    case Con{c, rest}:
      Solver.apply_changes(rest, F.Solver.edit(~B.Kept, ~Pr.Propose.edit, sk, c))

# Proven solver wrappers (referenced by spec.bend / proof.bend)
# -------------------------------------------------------------

def Check.compile(i: D.Instance, fuel: U32) -> F.Kept<B.Kept> & U32:
  F.Solver.compile(~B.Kept, i, fuel)

def Check.start(kept: F.Kept<B.Kept>, batch: List<&2, D.Question>) -> F.Session<B.Kept>:
  F.Solver.start(~B.Kept, kept, batch, Contract.ImpliedVerdict.Nothing{})

def Check.page(s: F.Session<B.Kept>, fuel: U32, limits: Contract.Limits) -> Contract.Solved<V.Page, F.Session<B.Kept>>:
  F.Solver.page(~B.Kept, ~Pr.Propose.make, ~Pr.Propose.edit, ~Pr.Propose, ~Pr.Propose.steps, s, fuel, limits)

def Check.end(s: F.Session<B.Kept>) -> F.Kept<B.Kept> & List<&2, D.Question>:
  F.Solver.end(~B.Kept, s)

def Check.question(k: X.Bytes) -> D.Question:
  D.Question{[D.Asked{D.Position{k, D.Claim.Proven{}}, Contract.Obey{}}], Contract.Ignore{}}

def Check.batch(ks: List<&2, X.Bytes>) -> List<&2, D.Question>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Check.question(k), Check.batch(rest)}

def Check.end_kept(p: F.Kept<B.Kept> & List<&2, D.Question>) -> F.Kept<B.Kept>:
  (sk, _) = p
  sk

def Check.compile_kept(p: F.Kept<B.Kept> & U32) -> F.Kept<B.Kept>:
  (sk, _) = p
  sk

# Reclaiming linear solver from cursor
# ------------------------------------

def Cursor.reclaim(c: Cursor, s: Maybe<&1, F.Kept<B.Kept>>) -> Maybe<&1, F.Kept<B.Kept>>:
  match c s:
    case Cursor.check{sess, _, _, _, _} _:
      Some{Check.end_kept(Check.end(sess))}
    case _ s0:
      s0

# Formatting hints and replies
# ----------------------------

def Hint.format(h: Sl.Hint) -> X.Bytes:
  match h:
    case Sl.Hint.refused{_, k, b}:
      X.Bytes.cat(X.Bytes.of("refused "), X.Bytes.cat(k, X.Bytes.cat(X.Bytes.of(" ("), Con{b, X.Bytes.of(")")})))
    case Sl.Hint.gave_up{_, k, b}:
      X.Bytes.cat(X.Bytes.of("gave_up "), X.Bytes.cat(k, X.Bytes.cat(X.Bytes.of(" ("), Con{b, X.Bytes.of(")")})))
    case Sl.Hint.headed{_, _, k, b}:
      X.Bytes.cat(X.Bytes.of("headed "), X.Bytes.cat(k, X.Bytes.cat(X.Bytes.of(" ("), Con{b, X.Bytes.of(")")})))
    case Sl.Hint.missing{_, k}:
      X.Bytes.cat(X.Bytes.of("missing "), k)
    case Sl.Hint.twice{_, k}:
      X.Bytes.cat(X.Bytes.of("twice "), k)
    case Sl.Hint.fuel{k, units}:
      X.Bytes.cat(X.Bytes.of("fuel "), X.Bytes.cat(k, X.Bytes.cat(X.Bytes.of(" (need "), X.Bytes.cat(X.Bytes.num(units), X.Bytes.of(")")))))
    case Sl.Hint.partial{filled, _}:
      X.Bytes.cat(X.Bytes.of("partial ("), X.Bytes.cat(X.Bytes.num(U32.from_nat(List.length(&2, Name(), filled))), X.Bytes.of(" filled)")))
    case Sl.Hint.fix{changed, _}:
      X.Bytes.cat(X.Bytes.of("fix ("), X.Bytes.cat(X.Bytes.num(U32.from_nat(List.length(&2, Name(), changed))), X.Bytes.of(" changed)")))
    case Sl.Hint.cut{_}:
      X.Bytes.of("cut")
    case Sl.Hint.open{D.Position{k, _}, _}:
      X.Bytes.cat(X.Bytes.of("open "), k)
    case Sl.Hint.guess{chance, _, _}:
      X.Bytes.cat(X.Bytes.of("guess ("), X.Bytes.cat(X.Bytes.num(chance), X.Bytes.of("%)")))

def Hint.cons(d: Maybe<&2, Bk.Def>, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match d:
    case Some{x}: Con{x, rest}
    case None{}: rest

def Hint.fills(ks: List<&2, X.Bytes>, +ds: Nm.Trie<Bk.Def>) -> List<&2, Bk.Def>:
  match ks:
    case Nil{}: Nil{}
    case Con{k, rest}:
      Hint.cons(Nm.Trie.get(Bk.Def, k, ds), Hint.fills(rest, ds))

def Hint.bytes(h: Sl.Hint) -> X.Bytes:
  match h:
    case Sl.Hint.partial{ks, D.Instance{ds, _}}:
      Put(0, Wr.Write.book(Hint.fills(ks, Defs.trie(ds, Nm.Trie.empty{}))))
    case other:
      Hint.format(other)

def Put.hints.go(hs: List<&2, Sl.Hint>, r: X.Bytes) -> X.Bytes:
  match hs:
    case Nil{}:
      r
    case Con{h, rest}:
      Put.lp(Hint.bytes(h), Put.hints.go(rest, r))

def Put.hints(+hs: List<&2, Sl.Hint>, r: X.Bytes) -> X.Bytes:
  Put.u32(U32.from_nat(List.length(&2, Sl.Hint, hs)), Put.hints.go(hs, r))

def Verdict.char(v: Contract.Verdict) -> U32:
  match v:
    case Contract.Verdict.Found{}:
      49
    case Contract.Verdict.None{}:
      48
    case Contract.Verdict.Unknown{}:
      63

def Name.nth(ks: List<&2, X.Bytes>, n: Nat) -> X.Bytes:
  match ks n:
    case Con{k, _} 0n:
      k
    case Con{_, r} 1n+p:
      Name.nth(r, p)
    case Nil{} _:
      Nil{}

def Put.rows.go(rows: List<&2, Sl.Row>, +names: List<&2, X.Bytes>, r: X.Bytes) -> X.Bytes:
  match rows:
    case Nil{}:
      r
    case Con{Sl.Row{at, v, _, hs}, rest}:
      Put(Verdict.char(v), Put.lp(Name.nth(names, at), Put.hints(hs, Put.rows.go(rest, names, r))))

def Hints.store(rows: List<&2, Sl.Row>, +names: List<&2, X.Bytes>, sh: Nm.Trie<List<&2, Sl.Hint>>) -> Nm.Trie<List<&2, Sl.Hint>>:
  match rows:
    case Nil{}:
      sh
    case Con{Sl.Row{at, Contract.Verdict.Found{}, _, _}, rest}:
      Hints.store(rest, names, Nm.Trie.set(List<&2, Sl.Hint>, Name.nth(names, at), None{}, sh))
    case Con{Sl.Row{at, _, _, hs}, rest}:
      Hints.store(rest, names, Nm.Trie.set(List<&2, Sl.Hint>, Name.nth(names, at), Some{hs}, sh))

def Synth.body(ws: List<&2, List<&2, Bk.Term>>) -> Maybe<&2, X.Bytes>:
  match ws:
    case Con{Con{body, _}, _}:
      Some{Wr.Write.term(body, Nil{})}
    case _:
      None{}

def Put.synth.body(m: Maybe<&2, X.Bytes>, r: X.Bytes) -> X.Bytes:
  match m:
    case Some{bs}:
      Put(1, Put.lp(bs, r))
    case None{}:
      Put(0, Put.lp(Nil{}, r))

def Put.synth.row(rows: List<&2, Sl.Row>, +target: X.Bytes, done: Bool, left: U32, spent: U32) -> X.Bytes:
  match rows:
    case Con{Sl.Row{_, v, ws, hs}, _}:
      Put(89, Put.bool(done, Put.u32(left, Put.u32(spent, Put(Verdict.char(v), Put.lp(target, Put.synth.body(Synth.body(ws), Put.hints(hs, Nil{}))))))))
    case Nil{}:
      Put(89, Put.bool(done, Put.u32(left, Put.u32(spent, Put(63, Put.lp(target, Put.synth.body(None{}, Put.hints(Nil{}, Nil{}))))))))

# Scope resolution for check
# --------------------------

def Scan.decl_add(d: Maybe<&2, X.Bytes>, ns: X.Bytes, rest: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match d:
    case Some{k}:
      Con{R.Qual(ns, k), rest}
    case None{}:
      rest

def Scan.decl_names(xs: List<&2, I.Item>, +ns: X.Bytes) -> List<&2, X.Bytes>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{I.Item{_, ds}, rest}:
      Scan.decl_add(G.Item.first_decl(ds), ns, Scan.decl_names(rest, ns))

def Scans.file_decls.if(hit: Bool, xs: List<&2, I.Item>, ns: X.Bytes, more: Unit -> List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match hit:
    case True{}:
      Scan.decl_names(xs, ns)
    case False{}:
      more(Unit{})

def Scans.file_decls(fs: List<&2, R.Scan>, +path: X.Bytes) -> List<&2, X.Bytes>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{R.Scan{+p, ns, _, xs, _}, rest}:
      Scans.file_decls.if(Sd.Name.is_eq(p, path), xs, ns, u => Scans.file_decls(rest, path))

type Resolved is Data:
  Resolved{kept: L.Kept, roots: List<&2, X.Bytes>, targets: List<&2, X.Bytes>}

def Scope.cone_loc(l: G.Loc, m: R.Memo, i: U32, +rest: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match l:
    case G.Loc{path, _, _}:
      Bool.pick(List<&2, X.Bytes>, L.Path.is_base(path), rest, Con{G.Item.name(m, i), rest})

def Scope.cone_names(+m: R.Memo, ids: List<&2, U32>, +texts: Nm.Trie<X.Pack>) -> List<&2, X.Bytes>:
  match ids:
    case Nil{}:
      Nil{}
    case Con{+i, rest}:
      Scope.cone_loc(G.Item.loc(m, texts, i), m, i, Scope.cone_names(m, rest, texts))

def Scope.cone_of(cr: G.ConeRes, k: L.Kept, texts: Nm.Trie<X.Pack>, target: X.Bytes) -> Resolved:
  match cr:
    case G.ConeRes{+m1, G.Cone{_, _, items}}:
      Resolved{G.Memo.with(k, m1), [target], Scope.cone_names(m1, items, texts)}

def Scope.resolve_memo(mm: Maybe<&2, R.Memo>, sc: Scope, +target: X.Bytes, +k: L.Kept) -> Resolved:
  match mm sc:
    case _ Scope.def{}:
      Resolved{k, [target], [target]}
    case None{} _:
      Resolved{k, [target], [target]}
    case Some{+m} Scope.file{}:
      +ns = Scans.file_decls(G.Memo.scans(m), target)
      Resolved{G.Memo.with(k, m), ns, ns}
    case Some{m} Scope.cone{}:
      +texts = L.Files.all(L.Kept.f(k))
      Scope.cone_of(G.Reach.cone(m, texts, target), k, texts, target)
    case Some{+m} Scope.all{}:
      Resolved{k, Nil{}, Nil{}}

def Scope.resolve(sc: Scope, target: X.Bytes, +k: L.Kept) -> Resolved:
  Scope.resolve_memo(G.Memo.ensure(k), sc, target, k)

# Check & Synth execution
# -----------------------

def Hints.short(hs: List<&2, Sl.Hint>) -> Bool:
  match hs:
    case Nil{}: False{}
    case Con{Sl.Hint.fuel{_, _}, _}: True{}
    case Con{_, rest}: Hints.short(rest)

def Rows.short(rows: List<&2, Sl.Row>) -> Bool:
  match rows:
    case Nil{}: False{}
    case Con{Sl.Row{_, _, _, hs}, rest}: Hints.short(hs) || Rows.short(rest)

# A fuel refusal is a final solver page. Preserve the checked store and
# reopen its batch for the next budget instead of polling an ended page.
def Check.reopen(short: Bool, sess: F.Session<B.Kept>, names: List<&2, X.Bytes>) -> F.Session<B.Kept>:
  match short:
    case True{}: Check.start(Check.end_kept(Check.end(sess)), Check.batch(names))
    case False{}: sess

def Check.finish_done(
  done: Bool,
  reply: X.Bytes,
  meta1: Meta,
  sess: F.Session<B.Kept>,
  names: List<&2, X.Bytes>,
  target: X.Bytes,
  is_synth: Bool,
  given: U32
) -> Turn:
  match done:
    case True{}:
      Turn.do{reply, Demand{meta1, Some{Check.end_kept(Check.end(sess))}, Cursor.none{}}}
    case False{}:
      Turn.do{reply, Demand{meta1, None{}, Cursor.check{sess, names, target, is_synth, given}}}

def Check.finish_cost(
  cp: CostPair,
  meta: Meta,
  sh1: Nm.Trie<List<&2, Sl.Hint>>,
  sess: F.Session<B.Kept>,
  +rows: List<&2, Sl.Row>,
  +names: List<&2, X.Bytes>,
  +target: X.Bytes,
  +is_synth: Bool,
  +given: U32,
  +left: U32,
  +spent: U32,
  +done: Bool
) -> Turn:
  match cp meta:
    case CostPair{cs1, cn1} Meta{program, k, sd, st, so, sr, _, _, _, en, ed, et, el, rev}:
      +meta1 : Meta = Meta{program, k, sd, st, so, sr, sh1, cs1, cn1, en, ed, et, el, rev}
      +reply = Bool.pick(X.Bytes, is_synth,
        Put.synth.row(rows, target, done, left, spent),
        Put(82, Put.bool(done, Put.u32(left, Put.u32(spent, Put.u32(U32.from_nat(List.length(&2, Sl.Row, rows)), Put.rows.go(rows, names, Nil{})))))))
      Check.finish_done(done, reply, meta1, sess, names, target, is_synth, given)

def Check.finish(
  solved: Contract.Solved<V.Page, F.Session<B.Kept>>,
  +meta: Meta,
  +names: List<&2, X.Bytes>,
  +target: X.Bytes,
  +is_synth: Bool,
  +given: U32
) -> Turn:
  match solved meta:
    case Contract.Solved{page, sess, +left, +done} Meta{program, k, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}:
      +rows = V.Page.rows(page)
      +retry = done && Rows.short(rows)
      +spent = Bool.pick(U32, U32.is_ge(given, left), U32.sub(given, left), 0)
      +sh1 = Hints.store(rows, names, sh)
      Check.finish_cost(Cost.track(cs, cn, Bool.pick(X.Bytes, is_synth, X.Bytes.cat(X.Bytes.of("synth "), target), target), given, left), Meta{program, k, sd, st, so, sr, sh1, cs, cn, en, ed, et, el, rev}, sh1, Check.reopen(retry, sess, names), rows, names, target, is_synth, given, left, spent, done && Bool.not(retry))

def Rows.has_found(rows: List<&2, Sl.Row>) -> Bool:
  match rows:
    case Con{Sl.Row{_, Contract.Verdict.Found{}, _, _}, _}:
      True{}
    case _:
      False{}

def Check.synth_step(
  go_more: Bool,
  solved: Contract.Solved<V.Page, F.Session<B.Kept>>,
  limits: Contract.Limits
) -> Contract.Solved<V.Page, F.Session<B.Kept>>:
  match go_more solved:
    case True{} Contract.Solved{_, sess, left, _}:
      Check.page(sess, left, limits)
    case False{} s0:
      s0

def Check.synth_page2(
  is_synth: Bool,
  solved: Contract.Solved<V.Page, F.Session<B.Kept>>,
  limits: Contract.Limits
) -> Contract.Solved<V.Page, F.Session<B.Kept>>:
  match is_synth solved:
    case True{} Contract.Solved{+page, sess, +left, done}:
      +more = Bool.and(Bool.not(Rows.has_found(V.Page.rows(page))), U32.is_gt(left, 0))
      Check.synth_step(more, Contract.Solved{page, sess, left, done}, limits)
    case False{} s0:
      s0

def Check.run_on(sk: F.Kept<B.Kept>, meta: Meta, +names: List<&2, X.Bytes>, target: X.Bytes, +is_synth: Bool, +fuel: U32) -> Turn:
  +limits : Contract.Limits = Contract.Limits{U32.max(U32.from_nat(List.length(&2, X.Bytes, names)), 1), Bool.pick(U32, is_synth, 1, 0), 0, 0}
  Check.finish(Check.synth_page2(is_synth, Check.page(Check.start(sk, Check.batch(names)), fuel, limits), limits), meta, names, target, is_synth, fuel)

# Change.put replaces in place or appends. If the order of declarations
# changed, even a complete set of puts could build a different instance.
def Solver.same_order(old: List<&2, Bk.Def>, fresh: List<&2, Bk.Def>) -> Bool:
  match old fresh:
    case Nil{} Nil{}:
      True{}
    case Con{Bk.Def{k, _, _, _}, ds} Con{Bk.Def{j, _, _, _}, fs}:
      Sd.Name.is_eq(k, j) && Solver.same_order(ds, fs)
    case _ _:
      False{}

# A small diff is only a candidate. Reuse it when the actual edited
# instance matches the new book in full, including declaration order.
def Solver.same_defs(old: List<&2, Bk.Def>, fresh: List<&2, Bk.Def>) -> Bool:
  match old fresh:
    case Nil{} Nil{}:
      True{}
    case Con{d, ds} Con{e, es}:
      Bool.and(En.Def.same(Some{d}, Some{e}), Solver.same_defs(ds, es))
    case _ _:
      False{}

def Solver.same_instance(old: D.Instance, fresh: D.Instance) -> Bool:
  match old fresh:
    case D.Instance{ds, ks} D.Instance{es, js}:
      Bool.and(Sm.Names.same(ks, js), Solver.same_defs(ds, es))

def Solver.choose(ok: Bool, sk: F.Kept<B.Kept>, fresh: D.Instance, fuel: U32) -> F.Kept<B.Kept>:
  match ok:
    case True{}:
      sk
    case False{}:
      Check.compile_kept(Check.compile(fresh, fuel))

def Solver.validate(sk: F.Kept<B.Kept>, +fresh: D.Instance, fuel: U32) -> F.Kept<B.Kept>:
  match sk:
    case F.Kept{+c, held, st}:
      Solver.choose(Solver.same_instance(V.Compiled.i(c), fresh), F.Kept{c, held, st}, fresh, fuel)

def Solver.sync(
  can_edit: Bool,
  changes: List<&2, Sl.Change>,
  sk_opt: Maybe<&1, F.Kept<B.Kept>>,
  ds: List<&2, Bk.Def>,
  open: List<&2, X.Bytes>,
  fuel: U32
) -> F.Kept<B.Kept>:
  match can_edit sk_opt:
    case True{} Some{sk}:
      Solver.validate(Solver.apply_changes(changes, sk), D.Instance{ds, open}, fuel)
    case _ _:
      Check.compile_kept(Check.compile(D.Instance{ds, open}, fuel))

def Kernel.name(+k: X.Bytes, +t: Nm.Trie<Bk.Def>) -> X.Bytes:
  Bool.pick(X.Bytes, Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, t)), k, Ei.Bytes.tt(k, True{}))

def Kernel.names(ks: List<&2, X.Bytes>, +t: Nm.Trie<Bk.Def>) -> List<&2, X.Bytes>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Kernel.name(k, t), Kernel.names(rest, t)}

def Kernel.expand(found: Maybe<&2, List<&2, X.Bytes>>, k: X.Bytes, t: Nm.Trie<Bk.Def>, rest: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match found:
    case Some{copies}:
      List.append(&2, X.Bytes, copies, rest)
    case None{}:
      Con{Kernel.name(k, t), rest}

def Kernel.targets(ks: List<&2, X.Bytes>, +t: Nm.Trie<Bk.Def>, +copies: Nm.Trie<List<&2, X.Bytes>>) -> List<&2, X.Bytes>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Kernel.expand(Nm.Trie.get(List<&2, X.Bytes>, k, copies), k, t, Kernel.targets(rest, t, copies))

def Check.with_emitted(
  em: Emitted,
  meta: Meta,
  sk_opt: Maybe<&1, F.Kept<B.Kept>>,
  +names: List<&2, X.Bytes>,
  +target: X.Bytes,
  +is_synth: Bool,
  +open: List<&2, X.Bytes>,
  +fuel: U32
) -> Turn:
  match em meta:
    case Emitted.err{why} m0:
      Turn.do{Put.err(why), Demand{m0, sk_opt, Cursor.none{}}}
    case Emitted.ok{+ds, +copies} Meta{program, k, +old_ds, KernelIndex{old_t, _}, +old_open, _, sh, cs, cn, en, ed, et, el, +rev}:
      +new_t = Defs.trie(ds, Nm.Trie.empty{})
      +knames = Kernel.targets(names, new_t, copies)
      +kopen = Kernel.names(open, new_t)
      +same_open = Bool.and(Bool.not(is_synth), List.is_empty(&2, X.Bytes, old_open))
      +changes = Solver.diff(old_ds, old_t, ds, new_t)
      +can_edit = same_open && Solver.same_order(old_ds, ds) && Nat.is_le(List.length(&2, Sl.Change, changes), 64n)
      sk1 = Solver.sync(can_edit, changes, sk_opt, ds, kopen, fuel)
      +meta1 : Meta = Meta{program, k, ds, KernelIndex{new_t, copies}, kopen, rev, sh, cs, cn, en, ed, et, el, rev}
      Check.run_on(sk1, meta1, knames, target, is_synth, fuel)

def Check.after_ask(
  asked: L.Asked,
  meta: Meta,
  sk_opt: Maybe<&1, F.Kept<B.Kept>>,
  names: List<&2, X.Bytes>,
  +target: X.Bytes,
  +is_synth: Bool,
  open: List<&2, X.Bytes>,
  fuel: U32
) -> Turn:
  match asked:
    case L.Asked{k1, r}:
      +stub = Bool.pick(Maybe<&2, X.Bytes>, is_synth, Some{target}, None{})
      Check.with_emitted(Load.emit(r, False{}, Bool.not(is_synth), stub), Meta.with_kept(meta, k1), sk_opt, names, target, is_synth, open, fuel)

def Check.dispatch(
  fast: Bool,
  +meta: Meta,
  sk_opt: Maybe<&1, F.Kept<B.Kept>>,
  roots: List<&2, X.Bytes>,
  names: List<&2, X.Bytes>,
  target: X.Bytes,
  +is_synth: Bool,
  open: List<&2, X.Bytes>,
  fuel: U32
) -> Turn:
  match fast sk_opt:
    case True{} Some{sk}:
      Check.run_on(sk, meta, names, target, is_synth, fuel)
    case _ sk0:
      Check.after_ask(L.Front.ask(Meta.kept(meta), roots), meta, sk0, names, target, is_synth, open, fuel)

def Check.resolved(res: Resolved, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, target: X.Bytes, fuel: U32) -> Turn:
  match res meta:
    case Resolved{_, _, Nil{}} m:
      Turn.do{Put.err(X.Bytes.cat(X.Bytes.of("no declarations for "), target)), Demand{m, sk_opt, Cursor.none{}}}
    case Resolved{k1, roots, +names} Meta{program, _, sd, KernelIndex{+st, +copies}, +so, +sr, sh, cs, cn, en, ed, et, el, +rev}:
      +knames = Kernel.targets(names, st, copies)
      +fast = Bool.and(U32.is_eq(sr, rev), Bool.and(List.is_empty(&2, X.Bytes, so), Defs.all_in(knames, st)))
      Check.dispatch(fast, Meta{program, k1, sd, KernelIndex{st, copies}, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk_opt, roots, Bool.pick(List<&2, X.Bytes>, fast, knames, names), target, False{}, Nil{}, fuel)

def Handle.whole(+meta: Meta, sk: Maybe<&1, F.Kept<B.Kept>>, fuel: Nat) -> Turn:
  match fuel:
    case 0n:
      Turn.do{Put(80, Nil{}), Demand{meta, sk, Cursor.whole{}}}
    case 1n+_:
      +r = Full.Check.of(L.Load.first(L.Kept.f(Meta.kept(meta)), L.Ix.none{}))
      Turn.do{Put(66, r), Demand{meta, sk, Cursor.none{}}}

def Scope.key(sc: Scope, target: X.Bytes) -> X.Bytes:
  match sc:
    case Scope.file{}:
      X.Bytes.cat(X.Bytes.of("file "), target)
    case Scope.cone{}:
      X.Bytes.cat(X.Bytes.of("cone "), target)
    case _:
      target

def Handle.check(+meta: Meta, sk: Maybe<&1, F.Kept<B.Kept>>, sc: Scope, +target: X.Bytes, fuel: U32) -> Turn:
  match sc:
    case Scope.all{}:
      Handle.whole(meta, sk, U32.to_nat(fuel))
    case +scope:
      Check.resolved(Scope.resolve(scope, target, Meta.kept(meta)), meta, sk, Scope.key(scope, target), fuel)

# Only a missing body or a parsed hole can become an open solver goal.
# A recovery parse never replaces the real loader or the checking view.
def Synth.open(t: Maybe<&2, T.Tld>) -> Bool:
  match t:
    case Some{T.Def{_, _, _, _, None{}, _, False{}, False{}, _, _}}:
      True{}
    case Some{T.Def{_, _, _, _, Some{v}, _, False{}, False{}, _, _}}:
      In.Term.hole(v)
    case _:
      False{}

def Synth.allowed(id: Maybe<&2, U32>, bk: T.Book) -> Bool:
  match id:
    case None{}:
      False{}
    case Some{k}:
      Synth.open(T.Book.tld(bk, k))

def Synth.ask(ok: Bool, r: L.Res, +meta: Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, fuel: U32) -> Turn:
  match ok:
    case False{}:
      Turn.do{Put.err(X.Bytes.of("expected an open law or a definition with a hole")), Demand{meta, sk, Cursor.none{}}}
    case True{}:
      Check.after_ask(L.Asked{Meta.kept(meta), r}, meta, sk, [target], target, True{}, [target], fuel)

def Synth.replace(ok: Bool, book: L.Kept, path: X.Bytes, +bs: X.Bytes, pos: Nat, end: Nat) -> Maybe<&2, L.Kept>:
  match ok:
    case False{}:
      None{}
    case True{}:
      +text = X.Bytes.cat(List.take(&2, Word(8n), bs, pos), X.Bytes.cat(X.Bytes.of("?help"), List.drop(&2, Word(8n), bs, end)))
      Some{L.Kept.edit(book, path, text)}

def Synth.recover(+book: L.Kept, +path: X.Bytes, at: U32, why: X.Bytes) -> Maybe<&2, L.Kept>:
  +pack = Maybe.default(&2, X.Pack, Nm.Trie.get(X.Pack, path, L.Files.all(L.Kept.f(book))), X.Pack.end{})
  +bs = X.Pack.bytes(pack, Nil{})
  +end = U32.to_nat(at)
  +pos = Nat.sub(end, 5n)
  +word = List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, pos), 5n)
  +ok = Sd.Name.is_eq(why, X.Bytes.of("a body in the place of ?TODO")) && Sd.Name.is_eq(word, X.Bytes.of("?TODO"))
  Synth.replace(ok, book, path, bs, pos, end)

def Synth.result(r: L.Res, meta: Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, fuel: U32) -> Turn:
  match r:
    case L.Res.ok{+l}:
      +w = L.Load.program(l)
      +ok = Synth.allowed(X.Names.find(Ps.World.names(w), target), Ps.World.book(w))
      Synth.ask(ok, L.Res.ok{l}, meta, sk, target, fuel)
    case bad:
      Synth.ask(True{}, bad, meta, sk, target, fuel)

def Synth.more(copy: Maybe<&2, L.Kept>, bad: L.Res, +target: X.Bytes, step: L.Kept -> L.Res -> L.Res) -> L.Res:
  match copy:
    case Some{+k}:
      step(k, In.Inspect.read(k, target))
    case None{}:
      bad

def Synth.read(n: Nat, +book: L.Kept, r: L.Res, +target: X.Bytes) -> L.Res:
  match n r:
    case 1n+p L.Res.bad{+path, +at, +why}:
      Synth.more(Synth.recover(book, path, at, why), L.Res.bad{path, at, why}, target, k => next => Synth.read(p, k, next, target))
    case _ result:
      result

def Handle.synth(+meta: Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, fuel: U32) -> Turn:
  +k = Meta.kept(meta)
  Synth.result(Synth.read(64n, k, In.Inspect.read(k, target), target), meta, sk, target, fuel)

# Compile execution (reach-only Front + reach gate + incremental Engine)
# ----------------------------------------------------------------------

# Return the retained linker's module directly. The plain fallback has
# no retained link, so use the same size check as Compiled.plain.
def Engine.bytes(plain: Bool, +st: En.Engine) -> X.Bytes:
  match plain:
    case False{}:
      Lk.Linked.bytes(En.Last.linked(En.Engine.last(st)))
    case True{}:
      +rt = En.Engine.runtime(st)
      Bd.Module.first(Bd.Book.module(rt, En.Engine.defs(st), Bd.Known.plain(En.Engine.known(st))), u => Bd.Status.module(rt, Nt.Status.memory()))

def Server.turn_out(t: En.Compiled, +meta: Meta, sk: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match t:
    case En.Compiled{_, +st, _}:
      +en : Sv.Server = Sv.Server{st, Meta.rev(meta), Nil{}}
      Turn.do{Put(77, Engine.bytes(En.Engine.is_plain(st), st)), Demand{Meta.with_engine_sv(meta, en), sk, Cursor.none{}}}

def Engine.compile_sync(
  loaded: Bool,
  old_ds: List<&2, Bk.Def>,
  old_t: Nm.Trie<Bk.Def>,
  +part: List<&2, Bk.Def>,
  +new_t: Nm.Trie<Bk.Def>,
  sv: Sv.Server
) -> En.Compiled:
  match loaded sv:
    case False{} Sv.Server{st, rev, ps}:
      En.Engine.compile(En.Engine.load(part, st))
    case True{} Sv.Server{st, rev, ps}:
      +deltas = Engine.diff(old_ds, old_t, part, new_t)
      En.Engine.compile(En.Engine.edit(deltas, st))

def Compile.gated(left: Ga.Names(), +part: List<&2, Bk.Def>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match left meta:
    case Con{k, _} m0:
      Turn.do{Put.err(X.Bytes.cat(k, X.Bytes.of(": expected a def that the solver finds"))), Demand{m0, sk_opt, Cursor.none{}}}
    case Nil{} Meta{program, k, sd, st, so, sr, sh, cs, cn, +en, old_ds, old_t, loaded, rev}:
      +new_t = Defs.trie(part, Nm.Trie.empty{})
      +m1 : Meta = Meta{program, k, sd, st, so, sr, sh, cs, cn, en, part, new_t, True{}, rev}
      Server.turn_out(Engine.compile_sync(loaded, old_ds, old_t, part, new_t, en), m1, sk_opt)

def Compile.emitted(em: Emitted, is_main: Bool, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match em:
    case Emitted.err{why}:
      Turn.do{Put.err(why), Demand{meta, sk_opt, Cursor.none{}}}
    case Emitted.ok{+ds, _}:
      +part = Bool.pick(List<&2, Bk.Def>, is_main, Gp.Book.part(ds), ds)
      Compile.gated(Ga.Book.left(part), part, meta, sk_opt)

# Compilation fuel counts the two indivisible stages. A pause holds the
# emitted definitions, never a half-applied engine edit or a partial patch.
def Compile.gate(ready: Bool, em: Emitted, is_main: Bool, meta: Meta, sk: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match ready:
    case False{}:
      Turn.do{Put(80, Nil{}), Demand{meta, sk, Cursor.gate{em, is_main}}}
    case True{}:
      Compile.emitted(em, is_main, meta, sk)

def Compile.asked(asked: L.Asked, ready: Bool, is_main: Bool, meta: Meta, sk: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match asked:
    case L.Asked{k1, r}:
      Compile.gate(ready, Load.emit(r, True{}, True{}, None{}), is_main, Meta.with_program(meta, k1), sk)

def Handle.compile(meta: Meta, sk: Maybe<&1, F.Kept<B.Kept>>, +entry: X.Bytes, fuel: Nat) -> Turn:
  match fuel:
    case 0n:
      Turn.do{Put(80, Nil{}), Demand{meta, sk, Cursor.compile{entry}}}
    case 1n+p:
      +m = meta
      Compile.asked(L.Front.ask(Meta.program(m), [entry]), Nat.is_le(1n, p), Sd.Name.is_eq(entry, X.Bytes.of("main")), m, sk)

# Graph & diagnostics handlers: holes, diagnose, cost, hubs, why, suggest
# -----------------------------------------------------------------------

def HoleKind.byte(hk: G.HoleKind) -> U32:
  match hk:
    case G.HoleKind.todo{}:
      84
    case G.HoleKind.named{}:
      78
    case G.HoleKind.law{}:
      76

def Put.holes.go(hs: List<&2, G.Hole>, r: X.Bytes) -> X.Bytes:
  match hs:
    case Nil{}:
      r
    case Con{G.Hole{name, path, at, kind, rev, cdefs}, rest}:
      Put(HoleKind.byte(kind), Put.lp(name, Put.lp(path, Put.u32(at, Put.u32(rev, Put.u32(cdefs, Put.holes.go(rest, r)))))))

def Handle.holes.res(hr: G.HolesRes, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match hr:
    case G.HolesRes{m1, +hs}:
      +m0 = meta
      +meta1 = Meta.with_kept(m0, G.Memo.with(Meta.kept(m0), m1))
      Turn.do{Put(72, Put.u32(U32.from_nat(List.length(&2, G.Hole, hs)), Put.holes.go(hs, Nil{}))), Demand{meta1, sk_opt, Cursor.none{}}}

def Handle.holes.memo(mm: Maybe<&2, R.Memo>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, entry: Maybe<&2, X.Bytes>) -> Turn:
  match mm:
    case None{}:
      Turn.do{Put(72, Put.u32(0, Nil{})), Demand{meta, sk_opt, Cursor.none{}}}
    case Some{m}:
      +m0 = meta
      Handle.holes.res(G.Reach.holes(m, L.Files.all(L.Kept.f(Meta.kept(m0))), entry), m0, sk_opt)

def Handle.holes(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, entry: Maybe<&2, X.Bytes>) -> Turn:
  +m0 = meta
  Handle.holes.memo(G.Memo.ensure(Meta.kept(m0)), m0, sk_opt, entry)

def Put.diags.go(ds: List<&2, Dg.Diag>, r: X.Bytes) -> X.Bytes:
  match ds:
    case Nil{}:
      r
    case Con{Dg.Diag{_, at, why}, rest}:
      Put.u32(at, Put.lp(why, Put.diags.go(rest, r)))

def Handle.diagnose(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, path: X.Bytes) -> Turn:
  +m0 = meta
  +ds = Dg.Diagnose.file(L.Kept.f(Meta.kept(m0)), path)
  Turn.do{Put(68, Put.u32(U32.from_nat(List.length(&2, Dg.Diag, ds)), Put.diags.go(ds, Nil{}))), Demand{m0, sk_opt, Cursor.none{}}}

# Cost entry sorting and serialization
type CostRow is Data:
  CostRow{name: X.Bytes, steps: U32}

def CostRow.insert.if(gt: Bool, x: CostRow, y: CostRow, r: List<&2, CostRow>, more: Unit -> List<&2, CostRow>) -> List<&2, CostRow>:
  match gt:
    case True{}:
      Con{x, Con{y, r}}
    case False{}:
      Con{y, more(Unit{})}

def CostRow.gt(a: CostRow, b: CostRow) -> Bool:
  match a b:
    case CostRow{_, s1} CostRow{_, s2}:
      U32.is_gt(s1, s2)

def CostRow.insert(+x: CostRow, xs: List<&2, CostRow>) -> List<&2, CostRow>:
  match xs:
    case Nil{}:
      [x]
    case Con{+y, +r}:
      CostRow.insert.if(CostRow.gt(x, y), x, y, r, u => CostRow.insert(x, r))

def Costs.top(names: List<&2, X.Bytes>, +costs: Nm.Trie<U32>, acc: List<&2, CostRow>) -> List<&2, CostRow>:
  match names:
    case Nil{}:
      acc
    case Con{+k, rest}:
      Costs.top(rest, costs, CostRow.insert(CostRow{k, Cost.get(costs, k)}, acc))

def Put.cost_rows(rs: List<&2, CostRow>, r: X.Bytes) -> X.Bytes:
  match rs:
    case Nil{}:
      r
    case Con{CostRow{k, s}, rest}:
      Put.lp(k, Put.u32(s, Put.cost_rows(rest, r)))

def Made.filter.go(ms: List<&2, Sv.Made>, +target: X.Bytes, +ktarget: X.Bytes) -> List<&2, Sv.Made>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{Sv.Made{s, +k, n, sz, cs}, rest}:
      +tail = Made.filter.go(rest, target, ktarget)
      +hit = Bool.or(List.is_empty(&2, Word(8n), target), Bool.or(Sd.Name.is_eq(k, target), Sd.Name.is_eq(k, ktarget)))
      Bool.pick(List<&2, Sv.Made>, hit, Con{Sv.Made{s, k, n, sz, cs}, tail}, tail)

def Made.filter(ms: List<&2, Sv.Made>, +target: X.Bytes) -> List<&2, Sv.Made>:
  Made.filter.go(ms, target, Ei.Bytes.tt(target, True{}))

def Put.mades.go(ms: List<&2, Sv.Made>, r: X.Bytes) -> X.Bytes:
  match ms:
    case Nil{}:
      r
    case Con{Sv.Made{s, k, n, sz, cs}, rest}:
      Put(Sv.Side.byte(s), Put.u32(U32.from_nat(n), Put.u32(U32.from_nat(sz), Put.u32(U32.from_nat(cs), Put.lp(k, Put.mades.go(rest, r))))))

def Server.engine_st(sv: Sv.Server) -> En.Engine:
  match sv:
    case Sv.Server{st, _, _}:
      st

def Handle.cost.reply(cdefs: U32, cbytes: U32, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, +top_k: U32) -> Turn:
  match meta:
    case Meta{program, k, sd, st, so, sr, sh, +cs, +cn, +en, ed, et, el, rev}:
      +cone = Cost.get(cs, Scope.key(Scope.cone{}, target))
      +own = Cost.get(cs, target)
      +limit = U32.to_nat(Bool.pick(U32, U32.is_zero(top_k), 20, top_k))
      +top_cs = List.take(&2, CostRow, Costs.top(cn, cs, Nil{}), limit)
      +mades = List.take(&2, Sv.Made, Made.filter(Sv.Engine.made(Server.engine_st(en)), target), limit)
      +reply = Put(79, Put.u32(own, Put.u32(cone, Put.u32(cdefs, Put.u32(cbytes,
        Put.u32(U32.from_nat(List.length(&2, CostRow, top_cs)), Put.cost_rows(top_cs,
          Put.u32(U32.from_nat(List.length(&2, Sv.Made, mades)), Put.mades.go(mades, Nil{})))))))))
      Turn.do{reply, Demand{Meta{program, k, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk_opt, Cursor.none{}}}

def Handle.cost.cone(cr: G.ConeRes, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, target: X.Bytes, top_k: U32) -> Turn:
  match cr:
    case G.ConeRes{m1, G.Cone{cdefs, cbytes, _}}:
      +m0 = meta
      Handle.cost.reply(cdefs, cbytes, Meta.with_kept(m0, G.Memo.with(Meta.kept(m0), m1)), sk_opt, target, top_k)

def Handle.cost.memo(mm: Maybe<&2, R.Memo>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, top_k: U32) -> Turn:
  match mm target:
    case None{} _:
      Handle.cost.reply(0, 0, meta, sk_opt, target, top_k)
    case Some{_} Nil{}:
      Handle.cost.reply(0, 0, meta, sk_opt, target, top_k)
    case Some{m} Con{b, r}:
      +m0 = meta
      Handle.cost.cone(G.Reach.cone(m, L.Files.all(L.Kept.f(Meta.kept(m0))), Con{b, r}), m0, sk_opt, Con{b, r}, top_k)

def Handle.cost(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, target: X.Bytes, top_k: U32) -> Turn:
  +m0 = meta
  Handle.cost.memo(G.Memo.ensure(Meta.kept(m0)), m0, sk_opt, target, top_k)

# Hubs
def Put.hubs.go(hs: List<&2, G.Hub>, r: X.Bytes) -> X.Bytes:
  match hs:
    case Nil{}:
      r
    case Con{G.Hub{name, rev, dom, callers}, rest}:
      Put.lp(name, Put.u32(rev, Put.u32(dom, Put.u32(callers, Put.hubs.go(rest, r)))))

def Handle.hubs.res(hr: G.HubsRes, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match hr:
    case G.HubsRes{m1, +hs}:
      +m0 = meta
      +meta1 = Meta.with_kept(m0, G.Memo.with(Meta.kept(m0), m1))
      Turn.do{Put(85, Put.u32(U32.from_nat(List.length(&2, G.Hub, hs)), Put.hubs.go(hs, Nil{}))), Demand{meta1, sk_opt, Cursor.none{}}}

def Handle.hubs.memo(mm: Maybe<&2, R.Memo>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, entry: X.Bytes, +top_k: U32) -> Turn:
  match mm:
    case None{}:
      Turn.do{Put(85, Put.u32(0, Nil{})), Demand{meta, sk_opt, Cursor.none{}}}
    case Some{m}:
      +m0 = meta
      Handle.hubs.res(G.Reach.hubs(m, L.Files.all(L.Kept.f(Meta.kept(m0))), entry, Bool.pick(U32, U32.is_zero(top_k), 20, top_k)), m0, sk_opt)

def Handle.hubs(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, entry: X.Bytes, top_k: U32) -> Turn:
  +m0 = meta
  Handle.hubs.memo(G.Memo.ensure(Meta.kept(m0)), m0, sk_opt, entry, top_k)

# Why
def Put.names.go(ns: List<&2, X.Bytes>, r: X.Bytes) -> X.Bytes:
  match ns:
    case Nil{}:
      r
    case Con{k, rest}:
      Put.lp(k, Put.names.go(rest, r))

def Put.path(p: Maybe<&2, List<&2, X.Bytes>>, r: X.Bytes) -> X.Bytes:
  match p:
    case None{}:
      Put(0, Put.u32(0, r))
    case Some{+ns}:
      Put(1, Put.u32(U32.from_nat(List.length(&2, X.Bytes, ns)), Put.names.go(ns, r)))

def Log.choices(lg: Maybe<&2, Maybe<&2, List<&2, Dr.Choice>>>) -> List<&2, Dr.Choice>:
  match lg:
    case Some{Some{cs}}:
      cs
    case _:
      Nil{}

def Put.choices.go(cs: List<&2, Dr.Choice>, r: X.Bytes) -> X.Bytes:
  match cs:
    case Nil{}:
      r
    case Con{Dr.Choice{k, inlined}, rest}:
      Put.bool(inlined, Put.lp(k, Put.choices.go(rest, r)))

def Put.choices(+cs: List<&2, Dr.Choice>, r: X.Bytes) -> X.Bytes:
  Put.u32(U32.from_nat(List.length(&2, Dr.Choice, cs)), Put.choices.go(cs, r))

def Maybe.or_else(A: Data, a: Maybe<&2, A>, b: Maybe<&2, A>) -> Maybe<&2, A>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b

def Handle.why.reply(path: Maybe<&2, List<&2, X.Bytes>>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +def_name: X.Bytes) -> Turn:
  match meta:
    case Meta{program, k, sd, st, so, sr, +sh, cs, cn, +en, ed, et, el, rev}:
      +kdef = Ei.Bytes.tt(def_name, True{})
      +hs = Maybe.default(&2, List<&2, Sl.Hint>, Maybe.or_else(List<&2, Sl.Hint>, Nm.Trie.get(List<&2, Sl.Hint>, def_name, sh), Nm.Trie.get(List<&2, Sl.Hint>, kdef, sh)), Nil{})
      +est = Server.engine_st(en)
      +cc = Log.choices(Maybe.or_else(Maybe<&2, List<&2, Dr.Choice>>, En.Engine.log(est, Nt.Side.call{}, def_name), En.Engine.log(est, Nt.Side.call{}, kdef)))
      +vc = Log.choices(Maybe.or_else(Maybe<&2, List<&2, Dr.Choice>>, En.Engine.log(est, Nt.Side.value{}, def_name), En.Engine.log(est, Nt.Side.value{}, kdef)))
      +reply = Put(87, Put.path(path, Put.hints(hs, Put.choices(cc, Put.choices(vc, Nil{})))))
      Turn.do{reply, Demand{Meta{program, k, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk_opt, Cursor.none{}}}

def Handle.why.res(pr: G.PathRes, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, def_name: X.Bytes) -> Turn:
  match pr:
    case G.PathRes{m1, path}:
      +m0 = meta
      Handle.why.reply(path, Meta.with_kept(m0, G.Memo.with(Meta.kept(m0), m1)), sk_opt, def_name)

def Handle.why.memo(mm: Maybe<&2, R.Memo>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +def_name: X.Bytes, entry: X.Bytes) -> Turn:
  match mm:
    case None{}:
      Handle.why.reply(None{}, meta, sk_opt, def_name)
    case Some{m}:
      +m0 = meta
      Handle.why.res(G.Reach.path(m, L.Files.all(L.Kept.f(Meta.kept(m0))), entry, def_name), m0, sk_opt, def_name)

def Handle.why(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, def_name: X.Bytes, entry: X.Bytes) -> Turn:
  +m0 = meta
  Handle.why.memo(G.Memo.ensure(Meta.kept(m0)), m0, sk_opt, def_name, entry)

# Suggest (resumable via src/Theory/suggest.bend)
def Suggest.is_done(s: Sg.Search) -> Bool:
  match s:
    case Sg.Search{_, Nil{}, _, _}:
      True{}
    case _:
      False{}

def Suggest.step.done(done: Bool, text: X.Bytes, s1: Sg.Search, fuel: U32, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match done:
    case True{}:
      Turn.do{Put(71, Put(1, Put.lp(text, Nil{}))), Demand{meta, sk_opt, Cursor.none{}}}
    case False{}:
      Turn.do{Put(71, Put(0, Put.lp(text, Nil{}))), Demand{meta, sk_opt, Cursor.suggest{s1, fuel}}}

def Suggest.step(s: Sg.Search, +fuel: U32, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  +s1 = Sg.Search.resume(U32.to_nat(Bool.pick(U32, U32.is_zero(fuel), 16, fuel)), s)
  Suggest.step.done(Suggest.is_done(s1), Sg.Offers.put(Sg.Search.results(s1)), s1, fuel, meta, sk_opt)

def Suggest.emitted(em: Emitted, root: X.Bytes, fuel: U32, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match em:
    case Emitted.err{why}:
      Turn.do{Put.err(why), Demand{meta, sk_opt, Cursor.none{}}}
    case Emitted.ok{+ds, _}:
      +kroot = Kernel.name(root, Defs.trie(ds, Nm.Trie.empty{}))
      Suggest.step(Sg.Search.start(ds, Fx.Defs.of(ds), kroot), fuel, meta, sk_opt)

def Suggest.asked(asked: L.Asked, root: X.Bytes, fuel: U32, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match asked:
    case L.Asked{k1, r}:
      Suggest.emitted(Load.emit(r, False{}, True{}, None{}), root, fuel, Meta.with_kept(meta, k1), sk_opt)

def Handle.suggest(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +root: X.Bytes, fuel: U32) -> Turn:
  +m0 = meta
  Suggest.asked(L.Front.ask(Meta.kept(m0), [root]), root, fuel, m0, sk_opt)

# Resume (N)
def Handle.next(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, cur: Cursor, fuel_opt: Maybe<&2, U32>) -> Turn:
  match meta cur:
    case m0 Cursor.whole{}:
      Handle.whole(m0, sk_opt, U32.to_nat(Maybe.default(&2, U32, fuel_opt, 1)))
    case m0 Cursor.compile{entry}:
      Handle.compile(m0, sk_opt, entry, U32.to_nat(Maybe.default(&2, U32, fuel_opt, 2)))
    case m0 Cursor.gate{em, is_main}:
      Compile.gate(U32.is_gt(Maybe.default(&2, U32, fuel_opt, 1), 0), em, is_main, m0, sk_opt)
    case m0 Cursor.none{}:
      Turn.do{Put(69, Nil{}), Demand{m0, sk_opt, Cursor.none{}}}
    case m0 Cursor.check{sess, +names, target, +is_synth, saved_fuel}:
      +f = Maybe.default(&2, U32, fuel_opt, saved_fuel)
      +limits : Contract.Limits = Contract.Limits{U32.max(U32.from_nat(List.length(&2, X.Bytes, names)), 1), Bool.pick(U32, is_synth, 1, 0), 0, 0}
      Check.finish(Check.synth_page2(is_synth, Check.page(sess, f, limits), limits), m0, names, target, is_synth, f)
    case m0 Cursor.suggest{search, saved_fuel}:
      +f = Maybe.default(&2, U32, fuel_opt, saved_fuel)
      Suggest.step(search, f, m0, sk_opt)

# Load & Edit
# -----------

# Only a module may override the declarations of Base with host bodies.
def Checking.view(program: L.Kept) -> L.Kept:
  match program:
    case L.Kept{L.Files{entry, all, fixes}, _, _}:
      L.Kept{L.Files{entry, Nm.Trie.set(X.Pack, L.Path.host, None{}, all), Nm.Trie.set(L.Fix, L.Path.host, None{}, fixes)}, None{}, None{}}

def Handle.load(meta: Meta, bundle: X.Bytes) -> Turn:
  match meta:
    case Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, +rev}:
      +rev1 = U32.inc(rev)
      +program = L.Kept.first(bundle)
      +m1 : Meta = Meta{
        program, Checking.view(program),
        Nil{}, KernelIndex{Nm.Trie.empty{}, Nm.Trie.empty{}}, Nil{}, 0, Nm.Trie.empty{},
        Nm.Trie.empty{}, Nil{},
        Sv.Server.open(Bd.Own{}, C.Compiler.fuel()), Nil{}, Nm.Trie.empty{}, False{},
        rev1}
      Turn.do{Put(65, Put.u32(rev1, Nil{})), Demand{m1, None{}, Cursor.none{}}}

def Handle.edit(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +path: X.Bytes, +bs: X.Bytes) -> Turn:
  match meta:
    case Meta{program, kept, sd, st, so, sr, sh, cs, cn, en, ed, et, el, +rev}:
      +rev1 = U32.inc(rev)
      +m1 : Meta = Meta{L.Kept.edit(program, path, bs), L.Kept.edit(kept, path, bs), sd, st, so, sr, Nm.Trie.empty{}, Nm.Trie.empty{}, Nil{}, en, ed, et, el, rev1}
      Turn.do{Put(65, Put.u32(rev1, Nil{})), Demand{m1, sk_opt, Cursor.none{}}}

# Top-level server step
# ---------------------

def Status.entry(f: L.Files) -> X.Bytes:
  match f:
    case L.Files{entry, _, _}:
      entry

def Server.step(d: Demand, c: Cmd) -> Turn:
  match d c:
    case Demand{meta, _, _} Cmd.load{bundle}:
      Handle.load(meta, bundle)
    case Demand{meta, sk, cur} Cmd.edit{path, bs}:
      Handle.edit(meta, Cursor.reclaim(cur, sk), path, bs)
    case Demand{meta, sk, cur} Cmd.compile{entry, fuel}:
      Handle.compile(meta, Cursor.reclaim(cur, sk), entry, U32.to_nat(fuel))
    case Demand{meta, sk, cur} Cmd.check{sc, target, fuel}:
      Handle.check(meta, Cursor.reclaim(cur, sk), sc, target, fuel)
    case Demand{meta, sk, cur} Cmd.synth{target, fuel}:
      Handle.synth(meta, Cursor.reclaim(cur, sk), target, fuel)
    case Demand{meta, sk, cur} Cmd.holes{entry}:
      Handle.holes(meta, Cursor.reclaim(cur, sk), entry)
    case Demand{meta, sk, cur} Cmd.diagnose{path}:
      Handle.diagnose(meta, Cursor.reclaim(cur, sk), path)
    case Demand{meta, sk, cur} Cmd.cost{target, top_k}:
      Handle.cost(meta, Cursor.reclaim(cur, sk), target, top_k)
    case Demand{meta, sk, cur} Cmd.hubs{entry, top_k}:
      Handle.hubs(meta, Cursor.reclaim(cur, sk), entry, top_k)
    case Demand{meta, sk, cur} Cmd.why{def_name, entry}:
      Handle.why(meta, Cursor.reclaim(cur, sk), def_name, entry)
    case Demand{meta, sk, cur} Cmd.suggest{root, fuel}:
      Handle.suggest(meta, Cursor.reclaim(cur, sk), root, fuel)
    case Demand{meta, sk, cur} Cmd.next{fuel_opt}:
      Handle.next(meta, sk, cur, fuel_opt)
    case Demand{+meta, sk, cur} Cmd.status{}:
      Turn.do{Put(65, Put.u32(Meta.rev(meta), Status.entry(L.Kept.f(Meta.kept(meta))))), Demand{meta, sk, cur}}
    case Demand{+meta, _, _} Cmd.halt{}:
      Turn.halt{Put(65, Put.u32(Meta.rev(meta), Nil{})), meta}
    case Demand{meta, sk, cur} Cmd.bad{}:
      Turn.do{Put(69, Nil{}), Demand{meta, sk, cur}}

# Session runner
# --------------

# A paused check owns its linear solver arrays. Resume with their matching
# dictionary, but retain other clients' engine edits, costs and hints.
type Waiting is Type:
  Empty{}
  Paused{client: X.Bytes, meta: Meta, cursor: Cursor, more: Waiting}

type Selected is Type:
  Selected{active: Demand, rest: Waiting}

def Selected.push(id: X.Bytes, m: Meta, c: Cursor, s: Selected) -> Selected:
  match s:
    case Selected{d, rest}:
      Selected{d, Paused{id, m, c, rest}}

def Selected.restore(old: Meta, cur: Cursor, d: Demand, rest: Waiting) -> Selected:
  match old cur d:
    case Meta{_, _, sd, st, so, sr, _, _, _, _, _, _, _, _} Cursor.check{s, ns, t, syn, fuel} Demand{m, _, _}:
      Selected{Demand{Meta.with_solver(m, sd, st, so, sr), None{}, Cursor.check{s, ns, t, syn, fuel}}, rest}
    case _ c Demand{m, sk, _}:
      Selected{Demand{m, sk, c}, rest}

def Selected.pick(hit: Bool, id: X.Bytes, m: Meta, cur: Cursor, d: Demand, rest: Waiting, more: Demand -> Waiting -> Selected) -> Selected:
  match hit:
    case True{}:
      Selected.restore(m, cur, d, rest)
    case False{}:
      Selected.push(id, m, cur, more(d, rest))

def Waiting.take(n: Nat, xs: Waiting, +client: X.Bytes, d: Demand) -> Selected:
  match n xs:
    case 0n _:
      Selected{d, Empty{}}
    case 1n+_ Empty{}:
      Selected{d, Empty{}}
    case 1n+p Paused{+id, m, cur, rest}:
      Selected.pick(Sd.Name.is_eq(id, client), id, m, cur, d, rest, a => r => Waiting.take(p, r, client, a))

# Load and edit advance the shared revision. No prior continuation or
# cached full verdict survives even if an edit changes only whitespace.
type Clients is Type:
  Clients{active: Demand, waiting: Waiting, whole: Maybe<&2, X.Bytes>}

def Clients.open() -> Clients:
  Clients{Demand.open(), Empty{}, None{}}

def Clients.save(d: Demand, xs: Waiting, id: X.Bytes, whole: Maybe<&2, X.Bytes>) -> Clients:
  match d:
    case Demand{m, sk, Cursor.none{}}:
      Clients{Demand{m, sk, Cursor.none{}}, xs, whole}
    case Demand{+m, sk, cur}:
      Clients{Demand{m, sk, Cursor.none{}}, Paused{id, m, cur, xs}, whole}

def Clients.cache(r: X.Bytes, old: Maybe<&2, X.Bytes>) -> Maybe<&2, X.Bytes>:
  match r:
    case Con{+b, bs}:
      Bool.pick(Maybe<&2, X.Bytes>, U32.is_eq(Sd.Byte.to_u32(b), 66), Some{Con{b, bs}}, old)
    case Nil{}:
      old

def Clients.turn(~L: Type, ~ask: X.Bytes -> (X.Bytes -> L) -> L, ~end: L, t: Turn, xs: Waiting, id: X.Bytes, whole: Maybe<&2, X.Bytes>, go: Clients -> X.Bytes -> L) -> L:
  match t:
    case Turn.halt{r, _}:
      ask(r, q => end)
    case Turn.do{+r, next}:
      ask(r, go(Clients.save(next, xs, id, Clients.cache(r, whole))))

def Clients.run(~L: Type, ~ask: X.Bytes -> (X.Bytes -> L) -> L, ~end: L, s: Selected, id: X.Bytes, c: Cmd, whole: Maybe<&2, X.Bytes>, go: Clients -> X.Bytes -> L) -> L:
  match s c whole:
    case Selected{d, _} Cmd.load{bs} _:
      Clients.turn(~L, ~ask, ~end, Server.step(d, Cmd.load{bs}), Empty{}, id, None{}, go)
    case Selected{d, _} Cmd.edit{path, bs} _:
      Clients.turn(~L, ~ask, ~end, Server.step(d, Cmd.edit{path, bs}), Empty{}, id, None{}, go)
    case Selected{Demand{m, sk, cur}, xs} Cmd.check{Scope.all{}, _, _} Some{+r}:
      ask(r, go(Clients{Demand{m, Cursor.reclaim(cur, sk), Cursor.none{}}, xs, Some{r}}))
    case Selected{d, xs} cmd cached:
      Clients.turn(~L, ~ask, ~end, Server.step(d, cmd), xs, id, cached, go)

def Clients.read(~L: Type, ~ask: X.Bytes -> (X.Bytes -> L) -> L, ~end: L, cs: Clients, msg: Maybe<&2, RdBytes>, go: Clients -> X.Bytes -> L) -> L:
  match cs msg:
    case Clients{d, xs, whole} Some{RdBytes{+id, body}}:
      Clients.run(~L, ~ask, ~end, Waiting.take(1000000000n, xs, id, d), id, Cmd.read(body), whole, go)
    case state None{}:
      ask(Put.err(X.Bytes.of("missing client id")), go(state))

def Server.session(~L: Type, ~ask: X.Bytes -> (X.Bytes -> L) -> L, ~end: L, n: Nat, cs: Clients, q: X.Bytes) -> L:
  match n:
    case 0n:
      end
    case 1n+m:
      Clients.read(~L, ~ask, ~end, cs, Read.lp(q), next => r => Server.session(~L, ~ask, ~end, m, next, r))
