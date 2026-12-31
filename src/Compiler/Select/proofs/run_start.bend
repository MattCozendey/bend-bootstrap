# selection: the start of a module
# ================================
#
# The program of a module and its first state, as the laws on a session take them. Bend must not
# count the numbers of the layout (source.bend, start.bend), so the defs here are for any
# layout, and the facts on this one come from those two files.

import Base
import ./layout.bend as Lm
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./raw_spec.bend as Raw
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_start.bend as Gs
import ../../Runtime/proofs/gc_cells.bend as Gx
import ./spec.bend as Sp
import ./source.bend as So
import ./start.bend as St
import ./find.bend as F
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./run_open.bend as Op
import ./run_input.bend as Ri
import ../../Runtime/program.bend as Rup
import ../../../Shared/proofs/nums.bend as Nu

# The first state
# ---------------

# a heap that is the state s, where no function waits
def Start(+x: Ss.Fix, +s: Nt.State) -> Data:
  Hp.Ex(Ss.Here, h => Gc.And({s == Ss.Here.state(h) : Nt.State}, Ri.Ready(x, h, None{})))

def pages.some(p: Nat, +old: Nat, some: Gc.Le(1n, old), le: Gc.Le(old, Nat.mul(p, Nt.Page.words()))) -> Gc.Le(1n, p):
  match p:
    case 0n:
      K.le.trans(1n, old, 0n, some, le)
    case 1n+(+q):
      K.le.of_zero(q)

# at the start there is no flat array
def start.flats(+y: Rt.Layout, fine: Gc.Layout.fine(y), +max: Nat, few: Gc.Le(Rt.Layout.pages(y), max)) -> Ah.Flats(Nil{}, max):
  (+low, (_, (_, (+le, _)))) = fine
  +one = {pages.some(Rt.Layout.pages(y), Rt.Layout.old(y), K.le.trans(1n, Nu.n32(), Rt.Layout.old(y), {==}, K.le.trans(Nu.n32(), Rt.Layout.start(y), Rt.Layout.old(y), low, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))), le) : Gc.Le(1n, Rt.Layout.pages(y))}
  (Nil{}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, (K.le.of_zero(Nt.Page.words()), ({==}, K.le.trans(1n, Rt.Layout.pages(y), max, one, few)))))))

def start.at(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +oks: List<&2, Bool>, +flats: Ah.Flats(Nil{}, max), +g: Hp.Eng, e: {Gc.Start.state(y, max, oks) == Hp.State.of(Nil{}, Gc.Start.regs(y), g) : Nt.State}, live: Hp.Live(y, q, max, Gc.Start.regs(y), g, Nil{}, Nil{})) -> Start(Ss.Fix{y, q, max, st, ps}, Gc.Start.state(y, max, oks)):
  (Ss.Here{Nil{}, Gc.Start.regs(y), g, Nil{}, Nil{}}, (e, (Sh.live.in(y, q, max, st, ps, Nil{}, Gc.Start.regs(y), g, Nil{}, Nil{}, live, flats), (Inl{({==}, {==})}, {==}))))

def start.state(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +oks: List<&2, Bool>, flats: Ah.Flats(Nil{}, max), s: Sigma<&1, &1, Hp.Eng, g => Gc.And({Gc.Start.state(y, max, oks) == Hp.State.of(Gc.State.mem(Gc.Start.state(y, max, oks)), Gc.Start.regs(y), g) : Nt.State}, Hp.Live(y, q, Gc.State.max(Gc.Start.state(y, max, oks)), Gc.Start.regs(y), g, Nil{}, Nil{}))>) -> Start(Ss.Fix{y, q, max, st, ps}, Gc.Start.state(y, max, oks)):
  match s:
    case Tuple{+g, Tuple{e, live}}:
      start.at(y, q, max, st, ps, oks, flats, g, e, live)

def start.heap(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +oks: List<&2, Bool>, flats: Ah.Flats(Nil{}, max), h: Gc.And(Gc.Heap(y, Gc.Start.state(y, max, oks), Gc.Start.regs(y), Nil{}, Nil{}), Gc.Lim.fits(y, q, Gc.Start.state(y, max, oks), Gc.Start.regs(y)))) -> Start(Ss.Fix{y, q, max, st, ps}, Gc.Start.state(y, max, oks)):
  match h:
    case Tuple{heap, fits}:
      start.state(y, q, max, st, ps, oks, flats, Hp.state(y, q, Gc.Start.state(y, max, oks), Gc.Start.regs(y), Nil{}, Nil{}, heap, fits))

# LAW: before the first turn the heap is live and Reg.next is nil
def start(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +oks: List<&2, Bool>, +few: Gc.Le(Rt.Layout.pages(y), max), most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), grants: Gc.Lim.grants(y, q, max, oks)) -> Start(Ss.Fix{y, q, max, st, ps}, Gc.Start.state(y, max, oks)):
  start.heap(y, q, max, st, ps, oks, start.flats(y, fine, max, few), Gc.start(y, fine, max, oks, few, most, q, grants))

# The program
# -----------

def program.parts(~memory: Rt.Layout, +rs0: List<&2, Nt.Fun>, +ss0: List<&2, Nt.Fun>, +ps0: List<&2, Nt.Part>) -> {Rup.Source.program(~memory, Rup.Source{rs0, ss0, ps0}) == Nt.Program{Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs0, ss0)}, ps0}, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~memory), Rt.Start.pages(~memory)} : Nt.Program}:
  {==}

def source.parts(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {So.Source.of(y, st, ps) == Rup.Source{Rt.Runtime.funs.of(y), Sl.Blocks.sel(st), Raw.Parts.sel(ps)} : Rup.Source}:
  {==}

def low.parts(~memory: Rt.Layout, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> {Rup.Source.program(~memory, So.Source.of(y, st, ps)) == Nt.Program{Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.sel(st))}, Raw.Parts.sel(ps)}, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~memory), Rt.Start.pages(~memory)} : Nt.Program}:
  %Equal.sym(Rup.Source, So.Source.of(y, st, ps), Rup.Source{Rt.Runtime.funs.of(y), Sl.Blocks.sel(st), Raw.Parts.sel(ps)}, source.parts(y, st, ps)) : {Rup.Source.program(~memory, _) == Nt.Program{Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.sel(st))}, Raw.Parts.sel(ps)}, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~memory), Rt.Start.pages(~memory)} : Nt.Program}
  program.parts(~memory, Rt.Runtime.funs.of(y), Sl.Blocks.sel(st), Raw.Parts.sel(ps))

# the memory that a module starts with must be there
def Run.if(b: Bool, e: Nt.End) -> Nt.End:
  match b:
    case True{}:
      e
    case False{}:
      Nt.End.memory{}

def run.if(b: Bool, +e: Nt.End) -> {Nt.Program.run.if(b, _ => e) == Run.if(b, e) : Nt.End}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def run.parts(+qs: List<&2, Nt.Part>, +a: Nat, +b: Nat, +gs: List<&2, Nt.Wd>, +pages: Nat, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>) -> {Nt.Program.run(n, Nt.Program{qs, a, b, gs, pages}, i, rs, max, oks) == Run.if(Nat.is_le(pages, max), Nt.Program.turns(rs, Nt.Program.turn(n, Nt.Program{qs, a, b, gs, pages}, i, Nt.State{Nil{}, gs, pages, max, oks}), n, Nt.Program{qs, a, b, gs, pages})) : Nt.End}:
  run.if(Nat.is_le(pages, max), Nt.Program.turns(rs, Nt.Program.turn(n, Nt.Program{qs, a, b, gs, pages}, i, Nt.State{Nil{}, gs, pages, max, oks}), n, Nt.Program{qs, a, b, gs, pages}))

def run.of(+p: Nt.Program, +qs: List<&2, Nt.Part>, +a: Nat, +b: Nat, +gs: List<&2, Nt.Wd>, +pages: Nat, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>, e: {p == Nt.Program{qs, a, b, gs, pages} : Nt.Program}) -> {Nt.Program.run(n, p, i, rs, max, oks) == Run.if(Nat.is_le(pages, max), Nt.Program.turns(rs, Nt.Program.turn(n, p, i, Nt.State{Nil{}, gs, pages, max, oks}), n, p)) : Nt.End}:
  %Equal.sym(Nt.Program, p, Nt.Program{qs, a, b, gs, pages}, e) : {Nt.Program.run(n, _, i, rs, max, oks) == Run.if(Nat.is_le(pages, max), Nt.Program.turns(rs, Nt.Program.turn(n, _, i, Nt.State{Nil{}, gs, pages, max, oks}), n, _)) : Nt.End}
  run.parts(qs, a, b, gs, pages, n, i, rs, max, oks)

def low.run(~memory: Rt.Layout, +y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>) -> {Nt.Program.run(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, rs, max, oks) == Run.if(Nat.is_le(Rt.Start.pages(~memory), max), Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Nt.State{Nil{}, Rup.Start.regs(~memory), Rt.Start.pages(~memory), max, oks}), n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))) : Nt.End}:
  run.of(Rup.Source.program(~memory, So.Source.of(y, st, ps)), Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), Sl.Blocks.sel(st))}, Raw.Parts.sel(ps)}, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~memory), Rt.Start.pages(~memory), n, i, rs, max, oks, low.parts(~memory, y, st, ps))

# The layout of a module
# ----------------------

def state.parts(+y: Rt.Layout, +max: Nat, +oks: List<&2, Bool>) -> {Nt.State{Nil{}, Gc.Regs.words(Gc.Start.regs(y)), Rt.Layout.pages(y), max, oks} == Gc.Start.state(y, max, oks) : Nt.State}:
  {==}

def pages.main(~memory: Rt.Layout) -> {Rt.Start.pages(~memory) == Rt.Layout.pages(memory) : Nat}:
  {==}

def state.main(~memory: Rt.Layout, +max: Nat, +oks: List<&2, Bool>) -> {Nt.State{Nil{}, Rup.Start.regs(~memory), Rt.Start.pages(~memory), max, oks} == Gc.Start.state(memory, max, oks) : Nt.State}:
  %Equal.sym(List<&2, Nt.Wd>, Rup.Start.regs(~memory), Gc.Regs.words(Gc.Start.regs(memory)), St.regs.main(~memory)) : {Nt.State{Nil{}, _, Rt.Start.pages(~memory), max, oks} == Gc.Start.state(memory, max, oks) : Nt.State}
  %Equal.sym(Nat, Rt.Start.pages(~memory), Rt.Layout.pages(memory), pages.main(~memory)) : {Nt.State{Nil{}, Gc.Regs.words(Gc.Start.regs(memory)), _, max, oks} == Gc.Start.state(memory, max, oks) : Nt.State}
  state.parts(memory, max, oks)

# LAW: the run of the program of a module is a session from its first state, when the engine
# gives the memory that it starts with
def main.run(~memory: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>) -> {Nt.Program.run(n, Rup.Source.program(~memory, Raw.Prog.sel(~memory, Fs.Prog{st, ps})), i, rs, max, oks) == Run.if(Nat.is_le(Rt.Start.pages(~memory), max), Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(memory, st, ps)), i, Gc.Start.state(memory, max, oks)), n, Rup.Source.program(~memory, So.Source.of(memory, st, ps)))) : Nt.End}:
  %Equal.sym(Rup.Source, Raw.Prog.sel(~memory, Fs.Prog{st, ps}), So.Source.of(memory, st, ps), So.source.eq(~memory, st, ps)) : {Nt.Program.run(n, Rup.Source.program(~memory, _), i, rs, max, oks) == Run.if(Nat.is_le(Rt.Start.pages(~memory), max), Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(memory, st, ps)), i, Gc.Start.state(memory, max, oks)), n, Rup.Source.program(~memory, So.Source.of(memory, st, ps)))) : Nt.End}
  %state.main(~memory, max, oks) : {Nt.Program.run(n, Rup.Source.program(~memory, So.Source.of(memory, st, ps)), i, rs, max, oks) == Run.if(Nat.is_le(Rt.Start.pages(~memory), max), Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(memory, st, ps)), i, _), n, Rup.Source.program(~memory, So.Source.of(memory, st, ps)))) : Nt.End}
  low.run(~memory, memory, st, ps, n, i, rs, max, oks)

# the same for a layout y in another spelling. A checker then compares two layouts, and not two programs
def main.run.at(~memory: Rt.Layout, +y: Rt.Layout, +ey: {memory == y : Rt.Layout}, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>) -> {Nt.Program.run(n, Rup.Source.program(~memory, Raw.Prog.sel(~memory, Fs.Prog{st, ps})), i, rs, max, oks) == Run.if(Nat.is_le(Rt.Start.pages(~memory), max), Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(y, st, ps)), i, Gc.Start.state(y, max, oks)), n, Rup.Source.program(~memory, So.Source.of(y, st, ps)))) : Nt.End}:
  %ey : {Nt.Program.run(n, Rup.Source.program(~memory, Raw.Prog.sel(~memory, Fs.Prog{st, ps})), i, rs, max, oks) == Run.if(Nat.is_le(Rt.Start.pages(~memory), max), Nt.Program.turns(rs, Nt.Program.turn(n, Rup.Source.program(~memory, So.Source.of(_, st, ps)), i, Gc.Start.state(_, max, oks)), n, Rup.Source.program(~memory, So.Source.of(_, st, ps)))) : Nt.End}
  main.run(~memory, st, ps, n, i, rs, max, oks)

# LAW: a well formed program is one that the laws are about
def main.fine(~memory: Unit -> Lm.Memory, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: {Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}) -> Ss.Fix.fine(Ss.Fix{Lm.Memory.layout(memory(Unit{})), q, max, st, ps}):
  +h4 = {ok : Ss.T(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()) && Fs.Parts.are_named(ps) && Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fn.rt{Fs.Prog.start()}), 1n) && Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps})))}
  +h2 = K.and.l(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()) && Fs.Parts.are_named(ps), Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fn.rt{Fs.Prog.start()}), 1n), K.and.l(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()) && Fs.Parts.are_named(ps) && Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fn.rt{Fs.Prog.start()}), 1n), Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps})), h4))
  (Lm.Memory.fine(memory(Unit{})), ((K.and.l(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(ps), h2), K.and.r(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()), Fs.Parts.are_named(ps), h2)), K.and.r(Fs.Blocks.are_of(st, Nt.Home.rt{}, Fs.Prog.start()) && Fs.Parts.are_named(ps) && Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fn.rt{Fs.Prog.start()}), 1n), Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps})), h4)))
