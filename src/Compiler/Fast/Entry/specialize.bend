import Base
import ./finish.bend as Finish
import ./budget.bend as Budget
import ./schema.bend as ABI
import ../../Cir/runs_as_cir.bend as Run
import ../../../Book/impl.bend as B
import ../../../Wasm/impl.bend as W
import ../../impl.bend as C
import ../../Machine/impl.bend as M
import ../../Cir/more_fuel.bend as Fuel
import ../../Cir/simulation_steps.bend as S
import ../../Codegen/impl.bend as G
import ../../Codegen/spec.bend as GS
import ../../Codegen/proof.bend as P
import ../../Codegen/size.bend as Size
import ../../Codegen/valid.bend as V
import ./loaded.bend as L
import ./link.bend as Link
import ./geometry.bend as Geo
import ../../Cir/impl.bend as Cr
import ./install.bend as Inst
import ./deploy.bend as D
import ../impl.bend as F

def bridge(+prog: Cr.Cir.Stmt, +fs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>,
  eq: {w == C.Compiler.module.of(prog, M.Mach.regs(), fs, cells) : List<&2, Word(8n)>},
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  read: {W.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, M.Mach.regs(), fs, cells))) ==
    Some{Cr.Cir.module.with(prog, M.Mach.regs(), fs, cells)} : Maybe<&2, W.Wasm.Module>},
  valid: {W.Wasm.valid.module(Cr.Cir.module.with(prog, M.Mach.regs(), fs, cells)) == True{} : Bool},
  loaded: {W.Wasm.instantiate(Link.main(w), m, gs) ==
    W.Wasm.instantiate.sized(W.Wasm.memory.of(Some{W.Wasm.Limits{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))}}, m, gs),
      Some{W.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, Inst.install(Cr.Cir.module.with(prog, M.Mach.regs(), fs, cells))) : W.Wasm.Made},
  ended: {Fuel.done(Geo.outcome(Link.main(w), i, f, m, gs)) == True{} : Bool}) ->
  Geo.same(w, i, f, m, gs):
  Geo.run(w, i, f, m, gs, L.types(fs), 6n+M.Mach.regs(),
    L.body(prog, M.Mach.regs(), Geo.key(cells)), L.helpers(fs), cells, small,
    (%Equal.sym(List<&2, Word(8n)>, w, C.Compiler.module.of(prog, M.Mach.regs(), fs, cells), eq) :
      {W.Wasm.decode.module(_) == Some{Cr.Cir.module.with(prog, M.Mach.regs(), fs, cells)} : Maybe<&2, W.Wasm.Module>}; read),
    valid, loaded, ended)

def init(+r: G.Cg.Result, +m: U32, +gs: List<&2, Bool>) ->
  {L.initialized(r, m, gs) ==
    W.Wasm.instantiate.sized(W.Wasm.memory.of(Some{W.Wasm.Limits{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, GS.Result.cells(r))))}}, m, gs),
      Some{W.Wasm.Segment{16, Cr.Cir.bytes(GS.Result.cells(r))}}, Inst.install(Cr.Cir.module.with(M.Mach.code(), M.Mach.regs(), GS.Result.funcs(r), GS.Result.cells(r)))) : W.Wasm.Made}:
  {==}

# A compiler specialization is valid only for the compiler. For an arbitrary
# Book the hit returns the compiler answer, which need not be that Book's.
def run(+p: List<&2, Word(8n)>, +ds: List<&2, B.Def>,
  +rd: {B.Book.read(p) == Some{ds} : Maybe<List<&2, B.Def>>},
  +small: {M.Img.small(p, 0) == True{} : Bool},
  +input: List<&2, Word(8n)>, +fuel: Nat, +pages: U32, +gs: List<&2, Bool>,
  ended: {Fuel.done(Geo.outcome(Link.main(C.Compiler.reference(ds)), input, fuel, pages, gs)) == True{} : Bool}) ->
  Geo.same(C.Compiler.reference(ds), input, fuel, pages, gs):
  +r = G.Cg.compile(ds)
  bridge(M.Mach.code(), GS.Result.funcs(r), GS.Result.cells(r), C.Compiler.reference(ds), input, fuel, pages, gs,
    Run.u.cg.mod.eq(r), P.cg.img.small(p, ds, rd, small),
    V.cg.round.of_size(p, ds, rd, small, Size.cg.with.size(ds)), V.cg.valid.module(ds), Equal.trans(W.Wasm.Made,
      W.Wasm.instantiate(Link.main(C.Compiler.reference(ds)), pages, gs), L.initialized(r, pages, gs),
      W.Wasm.instantiate.sized(W.Wasm.memory.of(Some{W.Wasm.Limits{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, GS.Result.cells(r))))}}, pages, gs),
        Some{W.Wasm.Segment{16, Cr.Cir.bytes(GS.Result.cells(r))}}, Inst.install(Cr.Cir.module.with(M.Mach.code(), M.Mach.regs(), GS.Result.funcs(r), GS.Result.cells(r)))),
      L.cg(p, ds, rd, small, pages, gs), init(r, pages, gs)), ended)

def promise(+old: List<&2, Word(8n)>, +new: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>) -> Type:
  {Fuel.done(Geo.outcome(new, i, f, m, gs)) == True{} : Bool} ->
  Geo.agrees(Geo.outcome(old, i, f, m, gs), Geo.outcome(new, i, f, m, gs), i)

def unchanged(+x: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>) ->
  promise(x, x, i, f, m, gs):
  _ => Inl{{==}}

def chosen(+p: List<&2, Word(8n)>, +ds: List<&2, B.Def>,
  rd: {B.Book.read(p) == Some{ds} : Maybe<List<&2, B.Def>>},
  small: {M.Img.small(p, 0) == True{} : Bool},
  candidate: Maybe<&2, List<&2, Word(8n)>>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>) ->
  promise(C.Compiler.choose(ds, candidate), D.chosen(ds, candidate), i, f, m, gs):
  match candidate:
    case Some{+w}: unchanged(w, i, f, m, gs)
    case None{}: run(p, ds, rd, small, i, f, m, gs)

def equal(+x: List<&2, Word(8n)>, +y: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>,
  eq: {x == y : List<&2, Word(8n)>}) -> promise(x, y, i, f, m, gs):
  %eq : promise(x, _, i, f, m, gs)
  unchanged(x, i, f, m, gs)

def cases(+p: List<&2, Word(8n)>, small: Bool, r: Maybe<List<&2, B.Def>>,
  +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>) ->
  {M.Img.small(p, 0) == small : Bool} -> {B.Book.read(p) == r : Maybe<List<&2, B.Def>>} ->
  promise(C.Compiler.fueled(C.Compiler.budget(p), small, r), D.emit(C.Compiler.budget(p), small, r), i, f, m, gs):
  match small r:
    case False{} None{}: _ => _ => equal(C.Compiler.fueled(C.Compiler.budget(p), False{}, None{}), D.emit(C.Compiler.budget(p), False{}, None{}), i, f, m, gs, {==})
    case False{} Some{+ds}: _ => _ => equal(C.Compiler.fueled(C.Compiler.budget(p), False{}, Some{ds}), D.emit(C.Compiler.budget(p), False{}, Some{ds}), i, f, m, gs, {==})
    case True{} None{}: _ => _ => equal(C.Compiler.fueled(C.Compiler.budget(p), True{}, None{}), D.emit(C.Compiler.budget(p), True{}, None{}), i, f, m, gs, {==})
    case True{} Some{+ds}: sm => rd => chosen(p, ds, rd, sm, F.Fast.probe(C.Compiler.budget(p), ds), i, f, m, gs)

def complete(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>) ->
  promise(C.Compiler.compile(p), D.main(p), i, f, m, gs):
  cases(p, M.Img.small(p, 0), B.Book.read(p), i, f, m, gs, {==}, {==})

# Completion at a fixed extra budget, uniform across engines.
def finish.bridge(+prog: Cr.Cir.Stmt, +fs: List<&2, Cr.Cir.Func>, +cells: List<&2, Cr.Cir.Cell>,
  +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>,
  eq: {w == C.Compiler.module.of(prog, M.Mach.regs(), fs, cells) : List<&2, Word(8n)>},
  small: {Nat.is_lt(List.length(&2, Cr.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  read: {W.Wasm.decode.module(Cr.Wasm.encode(Cr.Cir.module.with(prog, M.Mach.regs(), fs, cells))) ==
    Some{Cr.Cir.module.with(prog, M.Mach.regs(), fs, cells)} : Maybe<&2, W.Wasm.Module>},
  valid: {W.Wasm.valid.module(Cr.Cir.module.with(prog, M.Mach.regs(), fs, cells)) == True{} : Bool},
  loaded: {W.Wasm.instantiate(Link.main(w), m, gs) ==
    W.Wasm.instantiate.sized(W.Wasm.memory.of(Some{W.Wasm.Limits{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)))}}, m, gs),
      Some{W.Wasm.Segment{16, Cr.Cir.bytes(cells)}}, Inst.install(Cr.Cir.module.with(prog, M.Mach.regs(), fs, cells))) : W.Wasm.Made},
  ended: {Fuel.done(Geo.outcome(w, i, f, m, gs)) == True{} : Bool}) ->
  Geo.compare(w, i, f, Finish.extra(f), m, gs):
  Geo.finish(w, i, f, m, gs, L.types(fs), 6n+M.Mach.regs(),
    L.body(prog, M.Mach.regs(), Geo.key(cells)), L.helpers(fs), cells, small,
    (%Equal.sym(List<&2, Word(8n)>, w, C.Compiler.module.of(prog, M.Mach.regs(), fs, cells), eq) :
      {W.Wasm.decode.module(_) == Some{Cr.Cir.module.with(prog, M.Mach.regs(), fs, cells)} : Maybe<&2, W.Wasm.Module>}; read),
    valid, loaded, ended)

def finish.run(+p: List<&2, Word(8n)>, +ds: List<&2, B.Def>,
  +rd: {B.Book.read(p) == Some{ds} : Maybe<List<&2, B.Def>>},
  +small: {M.Img.small(p, 0) == True{} : Bool},
  +input: List<&2, Word(8n)>, +fuel: Nat, +pages: U32, +gs: List<&2, Bool>,
  ended: {Fuel.done(Geo.outcome(C.Compiler.reference(ds), input, fuel, pages, gs)) == True{} : Bool}) ->
  Geo.compare(C.Compiler.reference(ds), input, fuel, Finish.extra(fuel), pages, gs):
  +r = G.Cg.compile(ds)
  finish.bridge(M.Mach.code(), GS.Result.funcs(r), GS.Result.cells(r), C.Compiler.reference(ds), input, fuel, pages, gs,
    Run.u.cg.mod.eq(r), P.cg.img.small(p, ds, rd, small),
    V.cg.round.of_size(p, ds, rd, small, Size.cg.with.size(ds)), V.cg.valid.module(ds), Equal.trans(W.Wasm.Made,
      W.Wasm.instantiate(Link.main(C.Compiler.reference(ds)), pages, gs), L.initialized(r, pages, gs),
      W.Wasm.instantiate.sized(W.Wasm.memory.of(Some{W.Wasm.Limits{Cr.Cir.pages(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, GS.Result.cells(r))))}}, pages, gs),
        Some{W.Wasm.Segment{16, Cr.Cir.bytes(GS.Result.cells(r))}}, Inst.install(Cr.Cir.module.with(M.Mach.code(), M.Mach.regs(), GS.Result.funcs(r), GS.Result.cells(r)))),
      L.cg(p, ds, rd, small, pages, gs), init(r, pages, gs)), ended)

def finish.promise(+old: List<&2, Word(8n)>, +new: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>) -> Type:
  {Fuel.done(Geo.outcome(old, i, f, m, gs)) == True{} : Bool} ->
  Geo.agrees(Geo.outcome(old, i, f, m, gs), Geo.outcome(new, i, Finish.extra(f), m, gs), i)

def finish.unchanged(+x: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>) ->
  finish.promise(x, x, i, f, m, gs):
  end =>
    +e : W.Wasm.Engine = W.Wasm.Engine{m, gs}
    +old = Geo.outcome(x, i, f, m, gs)
    +new = Geo.outcome(x, i, Finish.extra(f), m, gs)
    Inl{Equal.sym(W.Wasm.Outcome, new, old, Fuel.OM.use(old, new, end,
      Fuel.run.om(f, Nat.add(Budget.bound(ABI.empty()), 128n), x, i, e)))}

def finish.chosen(+p: List<&2, Word(8n)>, +ds: List<&2, B.Def>,
  rd: {B.Book.read(p) == Some{ds} : Maybe<List<&2, B.Def>>},
  small: {M.Img.small(p, 0) == True{} : Bool},
  candidate: Maybe<&2, List<&2, Word(8n)>>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>) ->
  finish.promise(C.Compiler.choose(ds, candidate), D.chosen(ds, candidate), i, f, m, gs):
  match candidate:
    case Some{+w}: finish.unchanged(w, i, f, m, gs)
    case None{}: finish.run(p, ds, rd, small, i, f, m, gs)

def finish.equal(+x: List<&2, Word(8n)>, +y: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>,
  eq: {x == y : List<&2, Word(8n)>}) -> finish.promise(x, y, i, f, m, gs):
  %eq : finish.promise(x, _, i, f, m, gs)
  finish.unchanged(x, i, f, m, gs)

def finish.cases(+p: List<&2, Word(8n)>, small: Bool, r: Maybe<List<&2, B.Def>>,
  +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>) ->
  {M.Img.small(p, 0) == small : Bool} -> {B.Book.read(p) == r : Maybe<List<&2, B.Def>>} ->
  finish.promise(C.Compiler.fueled(C.Compiler.budget(p), small, r), D.emit(C.Compiler.budget(p), small, r), i, f, m, gs):
  match small r:
    case False{} None{}: _ => _ => finish.equal(C.Compiler.fueled(C.Compiler.budget(p), False{}, None{}), D.emit(C.Compiler.budget(p), False{}, None{}), i, f, m, gs, {==})
    case False{} Some{+ds}: _ => _ => finish.equal(C.Compiler.fueled(C.Compiler.budget(p), False{}, Some{ds}), D.emit(C.Compiler.budget(p), False{}, Some{ds}), i, f, m, gs, {==})
    case True{} None{}: _ => _ => finish.equal(C.Compiler.fueled(C.Compiler.budget(p), True{}, None{}), D.emit(C.Compiler.budget(p), True{}, None{}), i, f, m, gs, {==})
    case True{} Some{+ds}: sm => rd => finish.chosen(p, ds, rd, sm, F.Fast.probe(C.Compiler.budget(p), ds), i, f, m, gs)

def finish(+p: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +f: Nat, +m: U32, +gs: List<&2, Bool>) ->
  finish.promise(C.Compiler.compile(p), D.main(p), i, f, m, gs):
  finish.cases(p, M.Img.small(p, 0), B.Book.read(p), i, f, m, gs, {==}, {==})
