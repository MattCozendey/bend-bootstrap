import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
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
import ../Solver/Core/rest.bend as Y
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

# what the kept book is a book of. stale: of no files, or of files that changed since. roots: of the files as they are, from
# some roots. all: of the files as they are, from each source declaration
type From is Data:
  From.stale{}
  From.roots{}
  From.all{}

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
  Cmd.status{}
  Cmd.next{fuel: Maybe<&2, U32>}
  Cmd.halt{}
  Cmd.bad{}

# Copyable (Data) portion of the integrated server state
type Meta is Data:
  Meta{
    kept: L.Kept,
    kept_plain: L.Kept,
    solver_defs: List<&2, Bk.Def>,
    solver_trie: Nm.Trie<Bk.Def>,
    solver_open: List<&2, X.Bytes>,
    solver_from: From,
    solver_hints: Nm.Trie<List<&2, Sl.Hint>>,
    costs: Nm.Trie<U32>,
    cost_names: List<&2, X.Bytes>,
    engine: En.Engine,
    engine_defs: List<&2, Bk.Def>,
    engine_trie: Nm.Trie<Bk.Def>,
    engine_loaded: Bool,
    rev: U32}

# Resumable fuel continuation for N (next)
type Cursor is Type:
  Cursor.none{}
  Cursor.check{sess: F.Session<B.Kept>, names: List<&2, X.Bytes>, target: X.Bytes, is_synth: Bool, fuel: U32}
  Cursor.suggest{search: Sg.Search, fuel: U32}

# Full integrated server state (linear because solver and cursor hold linear arrays)
type Demand is Type:
  Demand{meta: Meta, solver: Maybe<&1, F.Kept<B.Kept>>, cursor: Cursor}

type Turn is Type:
  Turn.halt{r: X.Bytes, meta: Meta}
  Turn.do{r: X.Bytes, next: Demand}

# Projections & host-free kept helpers
# ------------------------------------

def Files.first(f: L.Files) -> X.Bytes:
  match f:
    case L.Files{first, _, _}:
      first

def Path.in_list(+p: X.Bytes, ps: List<&2, X.Bytes>) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{h, rest}:
      Bool.or(Sd.Name.is_eq(p, h), Path.in_list(p, rest))

def Trie.drop_paths(~A: Data, ps: List<&2, X.Bytes>, t: Nm.Trie<A>) -> Nm.Trie<A>:
  match ps:
    case Nil{}:
      t
    case Con{p, rest}:
      Trie.drop_paths(~A, rest, Nm.Trie.set(A, p, None{}, t))

def Files.no_host(f: L.Files) -> L.Files:
  match f:
    case L.Files{first, all, fixes}:
      L.Files{first, Trie.drop_paths(~X.Pack, L.Path.hosts(), all), Trie.drop_paths(~L.Fix, L.Path.hosts(), fixes)}

def Kept.no_host(k: L.Kept) -> L.Kept:
  match k:
    case L.Kept{f, _, _}:
      L.Kept{Files.no_host(f), None{}, None{}}

def Kept.edit_plain(+k: L.Kept, +path: X.Bytes, bs: X.Bytes) -> L.Kept:
  Bool.pick(Unit -> L.Kept, Path.in_list(path, L.Path.hosts()), u => k, u => L.Kept.edit(k, path, bs))(Unit{})

def Meta.rev(m: Meta) -> U32:
  match m:
    case Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, rev}:
      rev

def Meta.kept(m: Meta) -> L.Kept:
  match m:
    case Meta{kept, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      kept

def Meta.kept_plain(m: Meta) -> L.Kept:
  match m:
    case Meta{_, kp, _, _, _, _, _, _, _, _, _, _, _, _}:
      kp

def Meta.costs(m: Meta) -> Nm.Trie<U32>:
  match m:
    case Meta{_, _, _, _, _, _, _, costs, _, _, _, _, _, _}:
      costs

def Meta.with_kept(m: Meta, k: L.Kept) -> Meta:
  match m:
    case Meta{_, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}:
      Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}

def Meta.with_kept_plain(m: Meta, kp: L.Kept) -> Meta:
  match m:
    case Meta{k, _, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}:
      Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}

def Meta.with_engine_st(m: Meta, en: En.Engine) -> Meta:
  match m:
    case Meta{k, kp, sd, st, so, sr, sh, cs, cn, _, ed, et, el, rev}:
      Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}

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
  +k0 = L.Kept.first(Nil{})
  Meta{
    k0, Kept.no_host(k0),
    Nil{}, Nm.Trie.empty{}, Nil{}, From.stale{}, Nm.Trie.empty{},
    Nm.Trie.empty{}, Nil{},
    En.Engine.open(Bd.Own.runtime(Bd.Own{}), C.Compiler.fuel()), Nil{}, Nm.Trie.empty{}, False{},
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
                        Cmd.if(U32.is_eq(b, 73), u => Cmd.status{}, u =>
                          Cmd.if(U32.is_eq(b, 78), u => Cmd.read.next(Read.u32(p)), u =>
                            Cmd.if(U32.is_eq(b, 81), u => Cmd.halt{}, u => Cmd.bad{}))))))))))))))

def Cmd.read(p: X.Bytes) -> Cmd:
  match p:
    case Con{b, rest}:
      Cmd.of(Sd.Byte.to_u32(b), rest)
    case Nil{}:
      Cmd.bad{}

# Front emission helpers
# ----------------------

type Emitted is Data:
  Emitted.ok{ds: List<&2, Bk.Def>}
  Emitted.err{why: X.Bytes}

def Emitted.of(r: Es.Out<List<&2, Kr.Def>>) -> Emitted:
  match r:
    case Es.Got{Es.Run{s, _}, ds}:
      Emitted.ok{Kr.Defs.book(ds, Es.St.names(s), Nil{})}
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
    case Some{T.Def{n, x, ks, A, None{}, u, f, b, at, None{}}}:
      T.Book.put(bk, k, T.Def{n, x, ks, A, None{}, u, f, b, at, Some{T.Rfl{}}})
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
      Emitted.of(Es.C.bind(Unit, List<&2, Kr.Def>,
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

def NameSeq.same(a: List<&2, Bk.Def>, b: List<&2, Bk.Def>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{Bk.Def{k1, _, _, _}, r1} Con{Bk.Def{k2, _, _, _}, r2}:
      Bool.and(Sd.Name.is_eq(k1, k2), NameSeq.same(r1, r2))
    case _ _:
      False{}

def Defs.unique_step(hit: Bool, more: Unit -> Bool) -> Bool:
  match hit:
    case True{}:
      False{}
    case False{}:
      more(Unit{})

def Defs.unique_from(ds: List<&2, Bk.Def>, +seen: Nm.Trie<Unit>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{+k, _, _, _}, rest}:
      Defs.unique_step(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, seen)), u => Defs.unique_from(rest, Nm.Trie.set(Unit, k, Some{Unit{}}, seen)))

def Defs.unique(ds: List<&2, Bk.Def>) -> Bool:
  Defs.unique_from(ds, Nm.Trie.empty{})

def Solver.diff_ordered(old_ds: List<&2, Bk.Def>, new_ds: List<&2, Bk.Def>) -> List<&2, Sl.Change>:
  match old_ds new_ds:
    case Con{+d1, r1} Con{+d2, r2}:
      +tail = Solver.diff_ordered(r1, r2)
      Bool.pick(List<&2, Sl.Change>,
        En.Def.same(Some{d1}, Some{d2}),
        tail,
        Con{Sl.Change.put{d2, False{}}, tail})
    case _ _:
      Nil{}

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
      Solver.apply_changes(changes, sk)
    case _ _:
      Check.compile_kept(Check.compile(D.Instance{ds, open}, fuel))

# Order-preserving incremental solver sync: only applies Change.put in place when the
# ordered def-name sequence is identical and unique; otherwise rebuilds fresh.
def Solver.sync_book(
  +old_ds: List<&2, Bk.Def>,
  +old_open: List<&2, X.Bytes>,
  sk_opt: Maybe<&1, F.Kept<B.Kept>>,
  +new_ds: List<&2, Bk.Def>,
  +new_open: List<&2, X.Bytes>,
  +fuel: U32
) -> F.Kept<B.Kept>:
  +same_seq = Bool.and(List.is_empty(&2, X.Bytes, old_open),
    Bool.and(List.is_empty(&2, X.Bytes, new_open),
      Bool.and(Bool.not(List.is_empty(&2, Bk.Def, old_ds)),
        Bool.and(Defs.unique(old_ds), NameSeq.same(old_ds, new_ds)))))
  +changes = Bool.pick(List<&2, Sl.Change>, same_seq, Solver.diff_ordered(old_ds, new_ds), Nil{})
  +can_edit = Bool.and(same_seq, Nat.is_le(List.length(&2, Sl.Change, changes), 64n))
  Solver.sync(can_edit, changes, sk_opt, new_ds, new_open, fuel)

# Edit-sequence model for kept-vs-fresh equivalence (spec.bend)
# -------------------------------------------------------------

type EditStep is Data:
  EditStep{path: X.Bytes, bs: X.Bytes, roots: List<&2, X.Bytes>}

type KeptState is Type:
  KeptState{kept: L.Kept, ds: List<&2, Bk.Def>, open: List<&2, X.Bytes>, sk: Maybe<&1, F.Kept<B.Kept>>}

def KeptState.after_emit(em: Emitted, k1: L.Kept, old_ds: List<&2, Bk.Def>, old_open: List<&2, X.Bytes>, sk: Maybe<&1, F.Kept<B.Kept>>, fuel: U32) -> KeptState:
  match em:
    case Emitted.ok{+ds}:
      KeptState{k1, ds, Nil{}, Some{Solver.sync_book(old_ds, old_open, sk, ds, Nil{}, fuel)}}
    case Emitted.err{_}:
      KeptState{k1, old_ds, old_open, sk}

def KeptState.after_ask(a: L.Asked, old_ds: List<&2, Bk.Def>, old_open: List<&2, X.Bytes>, sk: Maybe<&1, F.Kept<B.Kept>>, fuel: U32) -> KeptState:
  match a:
    case L.Asked{k1, r}:
      KeptState.after_emit(Load.emit(r, False{}, True{}, None{}), k1, old_ds, old_open, sk, fuel)

def KeptState.sync(st: KeptState, +roots: List<&2, X.Bytes>, +fuel: U32) -> KeptState:
  match st:
    case KeptState{k, old_ds, old_open, sk}:
      KeptState.after_ask(L.Front.ask(k, roots), old_ds, old_open, sk, fuel)

def KeptState.apply_edit(st: KeptState, e: EditStep, fuel: U32) -> KeptState:
  match st e:
    case KeptState{k, old_ds, old_open, sk} EditStep{path, bs, roots}:
      KeptState.sync(KeptState{L.Kept.edit(k, path, bs), old_ds, old_open, sk}, roots, fuel)

def KeptState.replay(es: List<&2, EditStep>, st: KeptState, +fuel: U32) -> KeptState:
  match es:
    case Nil{}:
      st
    case Con{e, rest}:
      KeptState.replay(rest, KeptState.apply_edit(st, e, fuel), fuel)

def Files.apply_edits(es: List<&2, EditStep>, f: L.Files) -> L.Files:
  match es:
    case Nil{}:
      f
    case Con{EditStep{path, bs, _}, rest}:
      Files.apply_edits(rest, L.Kept.f(L.Kept.edit(L.Kept{f, None{}, None{}}, path, bs)))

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

def Put.hints.go(hs: List<&2, Sl.Hint>, r: X.Bytes) -> X.Bytes:
  match hs:
    case Nil{}:
      r
    case Con{h, rest}:
      Put.lp(Hint.format(h), Put.hints.go(rest, r))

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

def Names.head(ks: List<&2, X.Bytes>) -> X.Bytes:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, _}:
      k

def Names.tail(ks: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# the name of the position of each row. rest: the names from the position i on, so rows in the order of their positions
# walk the names once
def Rows.names(rows: List<&2, Sl.Row>, +names: List<&2, X.Bytes>, +i: Nat, +rest: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match rows:
    case Nil{}:
      Nil{}
    case Con{Sl.Row{+at, _, _, _}, more}:
      +from = Bool.pick(List<&2, X.Bytes>, Nat.is_le(i, at),
        List.drop(&2, X.Bytes, rest, Nat.sub(at, i)),
        List.drop(&2, X.Bytes, names, at))
      Con{Names.head(from), Rows.names(more, names, at, from)}

def Put.rows.go(rows: List<&2, Sl.Row>, +keys: List<&2, X.Bytes>, r: X.Bytes) -> X.Bytes:
  match rows:
    case Nil{}:
      r
    case Con{Sl.Row{_, v, _, hs}, rest}:
      Put(Verdict.char(v), Put.lp(Names.head(keys), Put.hints(hs, Put.rows.go(rest, Names.tail(keys), r))))

def Hints.store(rows: List<&2, Sl.Row>, +keys: List<&2, X.Bytes>, sh: Nm.Trie<List<&2, Sl.Hint>>) -> Nm.Trie<List<&2, Sl.Hint>>:
  match rows:
    case Nil{}:
      sh
    case Con{Sl.Row{_, Contract.Verdict.Found{}, _, _}, rest}:
      Hints.store(rest, Names.tail(keys), Nm.Trie.set(List<&2, Sl.Hint>, Names.head(keys), None{}, sh))
    case Con{Sl.Row{_, _, _, hs}, rest}:
      Hints.store(rest, Names.tail(keys), Nm.Trie.set(List<&2, Sl.Hint>, Names.head(keys), Some{hs}, sh))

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

def Names.dedup_step(hit: Bool, +k: X.Bytes, more: Nm.Trie<Unit> -> List<&2, X.Bytes>, seen: Nm.Trie<Unit>) -> List<&2, X.Bytes>:
  match hit:
    case True{}:
      more(seen)
    case False{}:
      Con{k, more(Nm.Trie.set(Unit, k, Some{Unit{}}, seen))}

def Names.dedup_go(ks: List<&2, X.Bytes>, +seen: Nm.Trie<Unit>) -> List<&2, X.Bytes>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Names.dedup_step(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, seen)), k, s => Names.dedup_go(rest, s), seen)

def Names.dedup(ks: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  Names.dedup_go(ks, Nm.Trie.empty{})

def Scan.decl_name(al: List<&2, Ps.Alias>, ns: X.Bytes, +k: X.Bytes) -> X.Bytes:
  Maybe.default(&2, X.Bytes, R.Aliased(al, k), R.Qual(ns, k))

def Scan.decl_add(d: Maybe<&2, X.Bytes>, al: List<&2, Ps.Alias>, ns: X.Bytes, rest: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match d:
    case Some{k}:
      Con{Scan.decl_name(al, ns, k), rest}
    case None{}:
      rest

def Scan.decl_names(xs: List<&2, I.Item>, +al: List<&2, Ps.Alias>, +ns: X.Bytes) -> List<&2, X.Bytes>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{I.Item{_, ds}, rest}:
      Scan.decl_add(G.Item.first_decl(ds), al, ns, Scan.decl_names(rest, al, ns))

def Scans.file_decls.if(hit: Bool, xs: List<&2, I.Item>, al: List<&2, Ps.Alias>, ns: X.Bytes, more: Unit -> List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match hit:
    case True{}:
      Scan.decl_names(xs, al, ns)
    case False{}:
      more(Unit{})

def Scans.file_decls(fs: List<&2, R.Scan>, +path: X.Bytes) -> List<&2, X.Bytes>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{R.Scan{+p, ns, al, xs, _}, rest}:
      Scans.file_decls.if(Sd.Name.is_eq(p, path), xs, al, ns, u => Scans.file_decls(rest, path))

def Scans.all_decls.if(is_base: Bool, xs: List<&2, I.Item>, al: List<&2, Ps.Alias>, ns: X.Bytes, rest: List<&2, X.Bytes>) -> List<&2, X.Bytes>:
  match is_base:
    case True{}:
      rest
    case False{}:
      List.append(&2, X.Bytes, Scan.decl_names(xs, al, ns), rest)

def Scans.all_decls(fs: List<&2, R.Scan>) -> List<&2, X.Bytes>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{R.Scan{+p, ns, al, xs, _}, rest}:
      Scans.all_decls.if(L.Path.is_base(p), xs, al, ns, Scans.all_decls(rest))

def Scope.def_has(d: Maybe<&2, List<&2, U32>>) -> Bool:
  match d:
    case Some{Con{_, _}}:
      True{}
    case _:
      False{}

# the names that a check of this scope is about: none when there is nothing to check
def Scope.resolve_memo(mm: Maybe<&2, R.Memo>, sc: Scope, +target: X.Bytes) -> List<&2, X.Bytes>:
  match mm sc:
    case None{} _:
      Nil{}
    case Some{+m} Scope.file{}:
      Names.dedup(Scans.file_decls(G.Memo.scans(m), target))
    case Some{+m} Scope.all{}:
      Names.dedup(Scans.all_decls(G.Memo.scans(m)))
    case Some{m} _:
      Bool.pick(List<&2, X.Bytes>, Scope.def_has(Nm.Trie.get(List<&2, U32>, target, R.Known.decls(G.Memo.known(m)))), [target], Nil{})

def Scope.resolve(sc: Scope, target: X.Bytes, k: L.Kept) -> List<&2, X.Bytes>:
  Scope.resolve_memo(G.Memo.ensure(k), sc, target)

def Scope.missing_msg(sc: Scope, target: X.Bytes) -> X.Bytes:
  match sc:
    case Scope.def{}:
      X.Bytes.cat(X.Bytes.of("no declarations for def "), target)
    case Scope.file{}:
      X.Bytes.cat(X.Bytes.of("no declarations for file "), target)
    case Scope.cone{}:
      X.Bytes.cat(X.Bytes.of("no declarations for cone "), target)
    case Scope.all{}:
      X.Bytes.of("no declarations in program")

# Check & Synth execution
# -----------------------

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
  +keys: List<&2, X.Bytes>,
  +names: List<&2, X.Bytes>,
  +target: X.Bytes,
  +is_synth: Bool,
  +given: U32,
  +left: U32,
  +spent: U32,
  +done: Bool
) -> Turn:
  match cp meta:
    case CostPair{cs1, cn1} Meta{k, kp, sd, st, so, sr, _, _, _, en, ed, et, el, rev}:
      +meta1 : Meta = Meta{k, kp, sd, st, so, sr, sh1, cs1, cn1, en, ed, et, el, rev}
      +reply = Bool.pick(X.Bytes, is_synth,
        Put.synth.row(rows, target, done, left, spent),
        Put(82, Put.bool(done, Put.u32(left, Put.u32(spent, Put.u32(U32.from_nat(List.length(&2, Sl.Row, rows)), Put.rows.go(rows, keys, Nil{})))))))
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
    case Contract.Solved{page, sess, +left, +done} Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}:
      +rows = V.Page.rows(page)
      +spent = Bool.pick(U32, U32.is_ge(given, left), U32.sub(given, left), 0)
      +keys = Rows.names(rows, names, 0n, names)
      +sh1 = Hints.store(rows, keys, sh)
      Check.finish_cost(Cost.track(cs, cn, target, given, left), Meta{k, kp, sd, st, so, sr, sh1, cs, cn, en, ed, et, el, rev}, sh1, sess, rows, keys, names, target, is_synth, given, left, spent, done)

def Rows.has_found(rows: List<&2, Sl.Row>) -> Bool:
  match rows:
    case Con{Sl.Row{_, Contract.Verdict.Found{}, _, _}, _}:
      True{}
    case _:
      False{}

def Rows.has_unknown(rows: List<&2, Sl.Row>) -> Bool:
  match rows:
    case Nil{}:
      False{}
    case Con{Sl.Row{_, Contract.Verdict.Unknown{}, _, _}, _}:
      True{}
    case Con{_, rest}:
      Rows.has_unknown(rest)

def Check.next_page(
  go_more: Bool,
  solved: Contract.Solved<V.Page, F.Session<B.Kept>>,
  limits: Contract.Limits,
  more: Contract.Solved<V.Page, F.Session<B.Kept>> -> Contract.Solved<V.Page, F.Session<B.Kept>>
) -> Contract.Solved<V.Page, F.Session<B.Kept>>:
  match go_more solved:
    case True{} Contract.Solved{_, sess, left, _}:
      more(Check.page(sess, left, limits))
    case False{} s0:
      s0

# Advance up to 2 extra pages when fuel remains and rows are undecided (Law.Checks 3-page completeness & synth proposer).
# Only a page that is done: after it the next one lists each question again, so no row is lost
def Check.more_pages(
  rem: Nat,
  +is_synth: Bool,
  solved: Contract.Solved<V.Page, F.Session<B.Kept>>,
  +limits: Contract.Limits
) -> Contract.Solved<V.Page, F.Session<B.Kept>>:
  match rem solved:
    case 0n s0:
      s0
    case 1n+p Contract.Solved{+page, sess, +left, +done}:
      +rows = V.Page.rows(page)
      +need = Bool.pick(Bool, is_synth, Bool.not(Rows.has_found(rows)), Rows.has_unknown(rows))
      Check.next_page(Bool.and(done, Bool.and(need, U32.is_gt(left, 0))), Contract.Solved{page, sess, left, done}, limits, s => Check.more_pages(p, is_synth, s, limits))

def Check.run_on(sk: F.Kept<B.Kept>, meta: Meta, +names: List<&2, X.Bytes>, target: X.Bytes, +is_synth: Bool, +fuel: U32) -> Turn:
  +limits : Contract.Limits = Contract.Limits{U32.max(U32.from_nat(List.length(&2, X.Bytes, names)), 1), Bool.pick(U32, is_synth, 1, 0), 0, 0}
  Check.finish(Check.more_pages(2n, is_synth, Check.page(Check.start(sk, Check.batch(names)), fuel, limits), limits), meta, names, target, is_synth, fuel)

def Kernel.name(+k: X.Bytes, +t: Nm.Trie<Bk.Def>) -> X.Bytes:
  Bool.pick(X.Bytes, Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, t)), k, Ei.Bytes.tt(k, True{}))

def Kernel.names(ks: List<&2, X.Bytes>, +t: Nm.Trie<Bk.Def>) -> List<&2, X.Bytes>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Kernel.name(k, t), Kernel.names(rest, t)}

def Kernel.present(ks: List<&2, X.Bytes>, +t: Nm.Trie<Bk.Def>) -> List<&2, X.Bytes>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      +kn = Kernel.name(k, t)
      +tail = Kernel.present(rest, t)
      Bool.pick(List<&2, X.Bytes>, Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, kn, t)), Con{kn, tail}, tail)

# whether t names only names of s
def Term.inside(t: Bk.Term, +s: Nm.Trie<Bool>) -> Bool:
  match t:
    case Bk.Term.Ref{k}:
      Y.Marks.has(k, s)
    case Bk.Term.Ann{x, T}:
      Bool.and(Term.inside(x, s), Term.inside(T, s))
    case Bk.Term.Let{_, v, f}:
      Bool.and(Term.inside(v, s), Term.inside(f, s))
    case Bk.Term.Typ{q}:
      Term.inside(q, s)
    case Bk.Term.Min{a, b}:
      Bool.and(Term.inside(a, s), Term.inside(b, s))
    case Bk.Term.All{_, A, B}:
      Bool.and(Term.inside(A, s), Term.inside(B, s))
    case Bk.Term.Lam{_, f}:
      Term.inside(f, s)
    case Bk.Term.App{_, f, x}:
      Bool.and(Term.inside(f, s), Term.inside(x, s))
    case Bk.Term.Sig{_, A, B}:
      Bool.and(Term.inside(A, s), Term.inside(B, s))
    case Bk.Term.Tup{_, a, b}:
      Bool.and(Term.inside(a, s), Term.inside(b, s))
    case Bk.Term.Prj{h}:
      Term.inside(h, s)
    case Bk.Term.Mat{_, h, m}:
      Bool.and(Term.inside(h, s), Term.inside(m, s))
    case Bk.Term.Eql{a, b, T}:
      Bool.and(Term.inside(a, s), Bool.and(Term.inside(b, s), Term.inside(T, s)))
    case Bk.Term.Rwt{e, P, f}:
      Bool.and(Term.inside(e, s), Bool.and(Term.inside(P, s), Term.inside(f, s)))
    case _:
      True{}

# whether each def of ds that has a name of s names only names of s
def Defs.closed(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Bk.Def{k, T, v, _}, rest}:
      Bool.and(Bool.or(Bool.not(Y.Marks.has(k, s)), Bool.and(Term.inside(T, s), Term.inside(v, s))), Defs.closed(rest, s))

# names of ds that the def root does not reach, by the walk that finds the part of a book for main (Gp.Book.spare). t: the
# defs of ds by name
def Cone.spare(+root: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>) -> List<&2, X.Bytes>:
  Gp.Defs.rest(ds, Gp.Met.all(1n+List.length(&2, Bk.Def, ds), Gp.Met.names([root], Gp.Met{Nil{}, Nm.Trie.empty{}}), t))

def Cone.check(+ks: List<&2, X.Bytes>, +root: X.Bytes, ds: List<&2, Bk.Def>) -> Maybe<&2, List<&2, X.Bytes>>:
  +s = V.Marks.of(ks)
  Bool.pick(Maybe<&2, List<&2, X.Bytes>>, Bool.and(Y.Marks.has(root, s), Defs.closed(ds, s)), Some{ks}, None{})

# the names of the defs of ds that root reaches, in the order of ds. None: root is no def of ds, or they name a def that ds
# does not have. t: the defs of ds by name
def Cone.names(+root: X.Bytes, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>) -> Maybe<&2, List<&2, X.Bytes>>:
  Cone.check(Sl.Defs.names(Gp.Defs.out(ds, V.Marks.of(Cone.spare(root, ds, t)))), root, ds)

# the names that a check asks of the book ds
def Check.names(sc: Scope, +roots: List<&2, X.Bytes>, +ds: List<&2, Bk.Def>, +t: Nm.Trie<Bk.Def>, +target: X.Bytes) -> Maybe<&2, List<&2, X.Bytes>>:
  match sc:
    case Scope.def{}:
      Some{Kernel.names(roots, t)}
    case Scope.file{}:
      Some{Kernel.present(roots, t)}
    case Scope.cone{}:
      Cone.names(Kernel.name(target, t), ds, t)
    case Scope.all{}:
      Some{Sl.Defs.names(ds)}

def Check.ask(asked: Maybe<&2, List<&2, X.Bytes>>, sk: F.Kept<B.Kept>, meta: Meta, +target: X.Bytes, +is_synth: Bool, fuel: U32) -> Turn:
  match asked:
    case Some{names}:
      Check.run_on(sk, meta, names, target, is_synth, fuel)
    case None{}:
      Turn.do{Put.err(X.Bytes.cat(target, X.Bytes.of(": expected a def of the book, and each def that it names"))), Demand{meta, Some{sk}, Cursor.none{}}}

def From.of(sc: Scope, is_synth: Bool) -> From:
  match sc is_synth:
    case _ True{}:
      From.stale{}
    case Scope.all{} False{}:
      From.all{}
    case _ False{}:
      From.roots{}

def Check.with_emitted(
  em: Emitted,
  meta: Meta,
  sk_opt: Maybe<&1, F.Kept<B.Kept>>,
  +roots: List<&2, X.Bytes>,
  +target: X.Bytes,
  +is_synth: Bool,
  +sc: Scope,
  +open: List<&2, X.Bytes>,
  +fuel: U32
) -> Turn:
  match em meta:
    case Emitted.err{why} m0:
      Turn.do{Put.err(why), Demand{m0, sk_opt, Cursor.none{}}}
    case Emitted.ok{+ds} Meta{k, kp, +old_ds, _, +old_open, _, sh, cs, cn, en, ed, et, el, +rev}:
      +new_t = Defs.trie(ds, Nm.Trie.empty{})
      +kopen = Kernel.names(open, new_t)
      sk1 = Solver.sync_book(old_ds, old_open, sk_opt, ds, kopen, fuel)
      +meta1 : Meta = Meta{k, kp, ds, new_t, kopen, From.of(sc, is_synth), sh, cs, cn, en, ed, et, el, rev}
      Check.ask(Check.names(sc, roots, ds, new_t, target), sk1, meta1, target, is_synth, fuel)

# Foreign code. A foreign def has a model for its body in the book, so check all cannot say that its code is right
# -------------------------------------------------------------------------------------------------------------------

# whether the declaration is a foreign def of a file that is not Base
def Foreign.is(t: Maybe<&2, T.Tld>) -> Bool:
  match t:
    case Some{T.Def{_, _, _, _, _, _, True{}, False{}, _, _}}:
      True{}
    case _:
      False{}

def Foreign.next(hit: Bool, +k: U32, more: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match hit:
    case True{}:
      Some{k}
    case False{}:
      more(Unit{})

# the first foreign def of the names ks
def Foreign.find(ks: List<&2, U32>, +bk: T.Book) -> Maybe<&2, U32>:
  match ks:
    case Nil{}:
      None{}
    case Con{+k, rest}:
      Foreign.next(Foreign.is(T.Book.tld(bk, k)), k, u => Foreign.find(rest, bk))

# where an item of xs that declares name begins
def Foreign.item(xs: List<&2, I.Item>, +al: List<&2, Ps.Alias>, +ns: X.Bytes, +name: X.Bytes) -> Maybe<&2, U32>:
  match xs:
    case Nil{}:
      None{}
    case Con{I.Item{at, Con{I.Decl{+k, _}, _}}, rest}:
      Bool.pick(Unit -> Maybe<&2, U32>, Sd.Name.is_eq(Maybe.default(&2, X.Bytes, R.Aliased(al, k), R.Qual(ns, k)), name), u => Some{at}, u => Foreign.item(rest, al, ns, name))(Unit{})
    case Con{_, rest}:
      Foreign.item(rest, al, ns, name)

def Foreign.place.or(m: Maybe<&2, U32>, p: X.Bytes, more: Unit -> X.Bytes) -> X.Bytes:
  match m:
    case Some{at}:
      X.Bytes.cat(p, X.Bytes.cat(X.Bytes.of(":"), X.Bytes.num(at)))
    case None{}:
      more(Unit{})

# file:byte of the declaration of name
def Foreign.place(fs: List<&2, R.Scan>, +name: X.Bytes) -> X.Bytes:
  match fs:
    case Nil{}:
      Nil{}
    case Con{R.Scan{p, ns, al, xs, _}, rest}:
      Foreign.place.or(Foreign.item(xs, al, ns, name), p, u => Foreign.place(rest, name))

def Foreign.scans(m: Maybe<&2, List<&2, L.Step>>) -> List<&2, R.Scan>:
  match m:
    case Some{ss}:
      L.Steps.scans(ss)
    case None{}:
      Nil{}

def Foreign.why(k: U32, +w: Ps.World, files: L.Files) -> X.Bytes:
  +name = X.Names.text(Ps.World.names(w), k)
  X.Bytes.cat(Foreign.place(Foreign.scans(L.Files.scans(files)), name), X.Bytes.cat(X.Bytes.of(": expected no foreign def, not "), name))

def Foreign.said(m: Maybe<&2, U32>, +w: Ps.World, files: L.Files) -> Maybe<&2, X.Bytes>:
  match m:
    case Some{k}:
      Some{Foreign.why(k, w, files)}
    case None{}:
      None{}

# why check all gives no rows for what the front read, when a file that is not Base has a foreign def
def Foreign.of(r: L.Res, sc: Scope, files: L.Files) -> Maybe<&2, X.Bytes>:
  match r sc:
    case L.Res.ok{l} Scope.all{}:
      +w = L.Load.program(l)
      Foreign.said(Foreign.find(T.Book.names(Ps.World.book(w)), Ps.World.book(w)), w, files)
    case _ _:
      None{}

# go on with the check, or say why not
def Check.refused(why: Maybe<&2, X.Bytes>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, go: Meta -> Maybe<&1, F.Kept<B.Kept>> -> Turn) -> Turn:
  match why:
    case Some{w}:
      Turn.do{Put.err(w), Demand{meta, sk_opt, Cursor.none{}}}
    case None{}:
      go(meta, sk_opt)

def Check.after_ask(
  asked: L.Asked,
  meta: Meta,
  sk_opt: Maybe<&1, F.Kept<B.Kept>>,
  roots: List<&2, X.Bytes>,
  +target: X.Bytes,
  +is_synth: Bool,
  +sc: Scope,
  open: List<&2, X.Bytes>,
  fuel: U32
) -> Turn:
  match asked:
    case L.Asked{+kp1, +r}:
      +stub = Bool.pick(Maybe<&2, X.Bytes>, is_synth, Some{target}, None{})
      Check.refused(Foreign.of(r, sc, L.Kept.f(kp1)), Meta.with_kept_plain(meta, kp1), sk_opt,
        m => sk => Check.with_emitted(Load.emit(r, False{}, Bool.not(is_synth), stub), m, sk, roots, target, is_synth, sc, open, fuel))

# fast: the kept book, of the files as they are, has what this check asks about
def Check.dispatch(
  fast: Bool,
  +meta: Meta,
  sk_opt: Maybe<&1, F.Kept<B.Kept>>,
  +roots: List<&2, X.Bytes>,
  +target: X.Bytes,
  +is_synth: Bool,
  +sc: Scope,
  open: List<&2, X.Bytes>,
  fuel: U32
) -> Turn:
  match fast meta sk_opt:
    case True{} Meta{k, kp, +sd, +st, so, sr, sh, cs, cn, en, ed, et, el, rev} Some{sk}:
      Check.ask(Check.names(sc, roots, sd, st, target), sk, Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, target, is_synth, fuel)
    case _ m0 sk0:
      Check.after_ask(L.Front.ask(Meta.kept_plain(m0), roots), m0, sk0, roots, target, is_synth, sc, open, fuel)

def From.serves(f: From, sc: Scope, +target: X.Bytes, +roots: List<&2, X.Bytes>, +st: Nm.Trie<Bk.Def>) -> Bool:
  match f sc:
    case From.stale{} _:
      False{}
    case From.all{} Scope.all{}:
      True{}
    case From.roots{} Scope.all{}:
      False{}
    case _ Scope.cone{}:
      Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, Kernel.name(target, st), st))
    case _ _:
      Defs.all_in(Kernel.names(roots, st), st)

def Check.resolved(roots: List<&2, X.Bytes>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +sc: Scope, +target: X.Bytes, fuel: U32) -> Turn:
  match roots meta:
    case Nil{} m0:
      Turn.do{Put.err(Scope.missing_msg(sc, target)), Demand{m0, sk_opt, Cursor.none{}}}
    case Con{+n0, +ns} Meta{k, kp, sd, +st, so, +sr, sh, cs, cn, en, ed, et, el, rev}:
      +all : List<&2, X.Bytes> = Con{n0, ns}
      Check.dispatch(From.serves(sr, sc, target, all, st), Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk_opt, all, target, False{}, sc, Nil{}, fuel)

def Handle.check(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +sc: Scope, +target: X.Bytes, fuel: U32) -> Turn:
  +m0 = meta
  Check.resolved(Scope.resolve(sc, target, Meta.kept_plain(m0)), m0, sk_opt, sc, target, fuel)

def Handle.synth(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, fuel: U32) -> Turn:
  Check.dispatch(False{}, meta, sk_opt, [target], target, True{}, Scope.def{}, [target], fuel)

# Compile execution (reach-only Front + reach gate + incremental Engine -> full WASM bytes)
# -----------------------------------------------------------------------------------------

def Compile.plain_bytes(m: Maybe<&2, X.Bytes>, +st: En.Engine) -> X.Bytes:
  match m:
    case Some{bs}:
      bs
    case None{}:
      Lk.Linked.bytes(Lk.Step.linked(Bd.Status.step(En.Engine.runtime(st), Nt.Status.memory())))

def Compile.module_bytes(is_plain: Bool, +st: En.Engine) -> X.Bytes:
  match is_plain:
    case False{}:
      Lk.Linked.bytes(En.Last.linked(En.Engine.last(st)))
    case True{}:
      Compile.plain_bytes(Lk.Linked.module(Lk.Step.linked(Bd.Book.step(En.Engine.runtime(st), En.Engine.defs(st), Bd.Known.plain(En.Engine.known(st))))), st)

def Compile.compiled(c: En.Compiled, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match c:
    case En.Compiled{_, +st1, _}:
      +wasm = Compile.module_bytes(En.Engine.is_plain(st1), st1)
      Turn.do{Put(77, wasm), Demand{Meta.with_engine_st(meta, st1), sk_opt, Cursor.none{}}}

def Engine.compile_sync(
  loaded: Bool,
  old_ds: List<&2, Bk.Def>,
  old_t: Nm.Trie<Bk.Def>,
  +part: List<&2, Bk.Def>,
  +new_t: Nm.Trie<Bk.Def>,
  en: En.Engine
) -> En.Compiled:
  match loaded:
    case False{}:
      En.Engine.compile(En.Engine.load(part, en))
    case True{}:
      +deltas = Engine.diff(old_ds, old_t, part, new_t)
      En.Engine.compile(En.Engine.edit(deltas, en))

def Compile.gated(left: Ga.Names(), +part: List<&2, Bk.Def>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match left meta:
    case Con{k, _} m0:
      Turn.do{Put.err(X.Bytes.cat(k, X.Bytes.of(": expected a def that the solver finds"))), Demand{m0, sk_opt, Cursor.none{}}}
    case Nil{} Meta{k, kp, sd, st, so, sr, sh, cs, cn, +en, old_ds, old_t, loaded, rev}:
      +new_t = Defs.trie(part, Nm.Trie.empty{})
      +m1 : Meta = Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, part, new_t, True{}, rev}
      Compile.compiled(Engine.compile_sync(loaded, old_ds, old_t, part, new_t, en), m1, sk_opt)

def Compile.emitted(em: Emitted, is_main: Bool, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match em:
    case Emitted.err{why}:
      Turn.do{Put.err(why), Demand{meta, sk_opt, Cursor.none{}}}
    case Emitted.ok{+ds}:
      +part = Bool.pick(List<&2, Bk.Def>, is_main, Gp.Book.part(ds), ds)
      Compile.gated(Ga.Book.left(part), part, meta, sk_opt)

def Compile.asked(asked: L.Asked, is_main: Bool, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match asked:
    case L.Asked{k1, r}:
      Compile.emitted(Load.emit(r, True{}, True{}, None{}), is_main, Meta.with_kept(meta, k1), sk_opt)

def Handle.compile(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +entry: X.Bytes) -> Turn:
  +m0 = meta
  Compile.asked(L.Front.ask(Meta.kept(m0), [entry]), Sd.Name.is_eq(entry, X.Bytes.of("main")), m0, sk_opt)

# Graph & diagnostics handlers: holes, diagnose, cost, hubs, why, suggest
# -----------------------------------------------------------------------

def HoleKind.byte(hk: G.HoleKind) -> U32:
  match hk:
    case G.HoleKind.todo{}:
      84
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
      +meta1 = Meta.with_kept_plain(m0, G.Memo.with(Meta.kept_plain(m0), m1))
      Turn.do{Put(72, Put.u32(U32.from_nat(List.length(&2, G.Hole, hs)), Put.holes.go(hs, Nil{}))), Demand{meta1, sk_opt, Cursor.none{}}}

def Handle.holes.memo(mm: Maybe<&2, R.Memo>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, entry: Maybe<&2, X.Bytes>) -> Turn:
  match mm:
    case None{}:
      Turn.do{Put(72, Put.u32(0, Nil{})), Demand{meta, sk_opt, Cursor.none{}}}
    case Some{m}:
      +m0 = meta
      Handle.holes.res(G.Reach.holes(m, L.Files.all(L.Kept.f(Meta.kept_plain(m0))), entry), m0, sk_opt)

def Handle.holes(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, entry: Maybe<&2, X.Bytes>) -> Turn:
  +m0 = meta
  Handle.holes.memo(G.Memo.ensure(Meta.kept_plain(m0)), m0, sk_opt, entry)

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

def Handle.cost.reply(cdefs: U32, cbytes: U32, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, +top_k: U32) -> Turn:
  match meta:
    case Meta{k, kp, sd, st, so, sr, sh, +cs, +cn, +en, ed, et, el, rev}:
      +own = Cost.get(cs, target)
      +limit = U32.to_nat(Bool.pick(U32, U32.is_zero(top_k), 20, top_k))
      +top_cs = List.take(&2, CostRow, Costs.top(cn, cs, Nil{}), limit)
      +mades = List.take(&2, Sv.Made, Made.filter(Sv.Engine.made(en), target), limit)
      +reply = Put(79, Put.u32(own, Put.u32(cdefs, Put.u32(cbytes,
        Put.u32(U32.from_nat(List.length(&2, CostRow, top_cs)), Put.cost_rows(top_cs,
          Put.u32(U32.from_nat(List.length(&2, Sv.Made, mades)), Put.mades.go(mades, Nil{}))))))))
      Turn.do{reply, Demand{Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk_opt, Cursor.none{}}}

def Handle.cost.cone(cr: G.ConeRes, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, target: X.Bytes, top_k: U32) -> Turn:
  match cr:
    case G.ConeRes{m1, G.Cone{cdefs, cbytes, _}}:
      +m0 = meta
      Handle.cost.reply(cdefs, cbytes, Meta.with_kept_plain(m0, G.Memo.with(Meta.kept_plain(m0), m1)), sk_opt, target, top_k)

def Handle.cost.memo(mm: Maybe<&2, R.Memo>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +target: X.Bytes, top_k: U32) -> Turn:
  match mm target:
    case None{} _:
      Handle.cost.reply(0, 0, meta, sk_opt, target, top_k)
    case Some{_} Nil{}:
      Handle.cost.reply(0, 0, meta, sk_opt, target, top_k)
    case Some{m} Con{b, r}:
      +m0 = meta
      Handle.cost.cone(G.Reach.cone(m, L.Files.all(L.Kept.f(Meta.kept_plain(m0))), Con{b, r}), m0, sk_opt, Con{b, r}, top_k)

def Handle.cost(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, target: X.Bytes, top_k: U32) -> Turn:
  +m0 = meta
  Handle.cost.memo(G.Memo.ensure(Meta.kept_plain(m0)), m0, sk_opt, target, top_k)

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
      +meta1 = Meta.with_kept_plain(m0, G.Memo.with(Meta.kept_plain(m0), m1))
      Turn.do{Put(85, Put.u32(U32.from_nat(List.length(&2, G.Hub, hs)), Put.hubs.go(hs, Nil{}))), Demand{meta1, sk_opt, Cursor.none{}}}

def Handle.hubs.memo(mm: Maybe<&2, R.Memo>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, entry: X.Bytes, +top_k: U32) -> Turn:
  match mm:
    case None{}:
      Turn.do{Put(85, Put.u32(0, Nil{})), Demand{meta, sk_opt, Cursor.none{}}}
    case Some{m}:
      +m0 = meta
      Handle.hubs.res(G.Reach.hubs(m, L.Files.all(L.Kept.f(Meta.kept_plain(m0))), entry, Bool.pick(U32, U32.is_zero(top_k), 20, top_k)), m0, sk_opt)

def Handle.hubs(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, entry: X.Bytes, top_k: U32) -> Turn:
  +m0 = meta
  Handle.hubs.memo(G.Memo.ensure(Meta.kept_plain(m0)), m0, sk_opt, entry, top_k)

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
    case Meta{k, kp, sd, st, so, sr, +sh, cs, cn, +en, ed, et, el, rev}:
      +kdef = Ei.Bytes.tt(def_name, True{})
      +hs = Maybe.default(&2, List<&2, Sl.Hint>, Maybe.or_else(List<&2, Sl.Hint>, Nm.Trie.get(List<&2, Sl.Hint>, def_name, sh), Nm.Trie.get(List<&2, Sl.Hint>, kdef, sh)), Nil{})
      +cc = Log.choices(Maybe.or_else(Maybe<&2, List<&2, Dr.Choice>>, En.Engine.log(en, Nt.Side.call{}, def_name), En.Engine.log(en, Nt.Side.call{}, kdef)))
      +vc = Log.choices(Maybe.or_else(Maybe<&2, List<&2, Dr.Choice>>, En.Engine.log(en, Nt.Side.value{}, def_name), En.Engine.log(en, Nt.Side.value{}, kdef)))
      +reply = Put(87, Put.path(path, Put.hints(hs, Put.choices(cc, Put.choices(vc, Nil{})))))
      Turn.do{reply, Demand{Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk_opt, Cursor.none{}}}

def Handle.why.res(pr: G.PathRes, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, def_name: X.Bytes) -> Turn:
  match pr:
    case G.PathRes{m1, path}:
      +m0 = meta
      Handle.why.reply(path, Meta.with_kept_plain(m0, G.Memo.with(Meta.kept_plain(m0), m1)), sk_opt, def_name)

def Handle.why.memo(mm: Maybe<&2, R.Memo>, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +def_name: X.Bytes, entry: X.Bytes) -> Turn:
  match mm:
    case None{}:
      Handle.why.reply(None{}, meta, sk_opt, def_name)
    case Some{m}:
      +m0 = meta
      Handle.why.res(G.Reach.path(m, L.Files.all(L.Kept.f(Meta.kept_plain(m0))), entry, def_name), m0, sk_opt, def_name)

def Handle.why(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, def_name: X.Bytes, entry: X.Bytes) -> Turn:
  +m0 = meta
  Handle.why.memo(G.Memo.ensure(Meta.kept_plain(m0)), m0, sk_opt, def_name, entry)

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
    case Emitted.ok{+ds}:
      +kroot = Kernel.name(root, Defs.trie(ds, Nm.Trie.empty{}))
      Suggest.step(Sg.Search.start(ds, Fx.Defs.of(ds), kroot), fuel, meta, sk_opt)

def Suggest.asked(asked: L.Asked, root: X.Bytes, fuel: U32, meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>) -> Turn:
  match asked:
    case L.Asked{kp1, r}:
      Suggest.emitted(Load.emit(r, False{}, True{}, None{}), root, fuel, Meta.with_kept_plain(meta, kp1), sk_opt)

def Handle.suggest(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +root: X.Bytes, fuel: U32) -> Turn:
  +m0 = meta
  Suggest.asked(L.Front.ask(Meta.kept_plain(m0), [root]), root, fuel, m0, sk_opt)

# Status (I): all kept server state reported directly by Bend
def Handle.status(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, cur: Cursor) -> Turn:
  match meta:
    case Meta{+k, kp, sd, st, so, sr, sh, cs, +cn, en, ed, et, +el, +rev}:
      +entry = Files.first(L.Kept.f(k))
      +checked = U32.from_nat(List.length(&2, X.Bytes, cn))
      +reply = Put(73, Put.u32(rev, Put.lp(entry, Put.u32(checked, Put.bool(el, Nil{})))))
      Turn.do{reply, Demand{Meta{k, kp, sd, st, so, sr, sh, cs, cn, en, ed, et, el, rev}, sk_opt, cur}}

# Resume (N)
def Handle.next(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, cur: Cursor, fuel_opt: Maybe<&2, U32>) -> Turn:
  match meta cur:
    case m0 Cursor.none{}:
      Turn.do{Put(69, Nil{}), Demand{m0, sk_opt, Cursor.none{}}}
    case m0 Cursor.check{sess, +names, target, +is_synth, saved_fuel}:
      +f = Maybe.default(&2, U32, fuel_opt, saved_fuel)
      +limits : Contract.Limits = Contract.Limits{U32.max(U32.from_nat(List.length(&2, X.Bytes, names)), 1), Bool.pick(U32, is_synth, 1, 0), 0, 0}
      Check.finish(Check.page(sess, f, limits), m0, names, target, is_synth, f)
    case m0 Cursor.suggest{search, saved_fuel}:
      +f = Maybe.default(&2, U32, fuel_opt, saved_fuel)
      Suggest.step(search, f, m0, sk_opt)

# Load & Edit
# -----------

def Handle.load(meta: Meta, bundle: X.Bytes) -> Turn:
  match meta:
    case Meta{_, _, _, _, _, _, _, _, _, _, _, _, _, +rev}:
      +rev1 = U32.inc(rev)
      +k0 = L.Kept.first(bundle)
      +m1 : Meta = Meta{
        k0, Kept.no_host(k0),
        Nil{}, Nm.Trie.empty{}, Nil{}, From.stale{}, Nm.Trie.empty{},
        Nm.Trie.empty{}, Nil{},
        En.Engine.open(Bd.Own.runtime(Bd.Own{}), C.Compiler.fuel()), Nil{}, Nm.Trie.empty{}, False{},
        rev1}
      Turn.do{Put(65, Put.u32(rev1, Nil{})), Demand{m1, None{}, Cursor.none{}}}

def Handle.edit(meta: Meta, sk_opt: Maybe<&1, F.Kept<B.Kept>>, +path: X.Bytes, +bs: X.Bytes) -> Turn:
  match meta:
    case Meta{kept, kp, sd, st, so, _, sh, cs, cn, en, ed, et, el, +rev}:
      +rev1 = U32.inc(rev)
      +m1 : Meta = Meta{L.Kept.edit(kept, path, bs), Kept.edit_plain(kp, path, bs), sd, st, so, From.stale{}, sh, cs, cn, en, ed, et, el, rev1}
      Turn.do{Put(65, Put.u32(rev1, Nil{})), Demand{m1, sk_opt, Cursor.none{}}}

# Top-level server step
# ---------------------

def Server.step(d: Demand, c: Cmd) -> Turn:
  match d c:
    case Demand{meta, _, _} Cmd.load{bundle}:
      Handle.load(meta, bundle)
    case Demand{meta, sk, cur} Cmd.edit{path, bs}:
      Handle.edit(meta, Cursor.reclaim(cur, sk), path, bs)
    case Demand{meta, sk, cur} Cmd.compile{entry, _}:
      Handle.compile(meta, Cursor.reclaim(cur, sk), entry)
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
    case Demand{meta, sk, cur} Cmd.status{}:
      Handle.status(meta, sk, cur)
    case Demand{meta, sk, cur} Cmd.next{fuel_opt}:
      Handle.next(meta, sk, cur, fuel_opt)
    case Demand{+meta, _, _} Cmd.halt{}:
      Turn.halt{Put(65, Put.u32(Meta.rev(meta), Nil{})), meta}
    case Demand{meta, sk, cur} Cmd.bad{}:
      Turn.do{Put(69, Nil{}), Demand{meta, sk, cur}}

# Session runner
# --------------

def Turn.session(~L: Type, ~ask: X.Bytes -> (X.Bytes -> L) -> L, ~end: L, t: Turn, go: Demand -> X.Bytes -> L) -> L:
  match t:
    case Turn.halt{r, _}:
      ask(r, q => end)
    case Turn.do{r, next}:
      ask(r, go(next))

def Server.session(~L: Type, ~ask: X.Bytes -> (X.Bytes -> L) -> L, ~end: L, n: Nat, d: Demand, q: X.Bytes) -> L:
  match n:
    case 0n:
      end
    case 1n+m:
      Turn.session(~L, ~ask, ~end, Server.step(d, Cmd.read(q)), next => r => Server.session(~L, ~ask, ~end, m, next, r))
