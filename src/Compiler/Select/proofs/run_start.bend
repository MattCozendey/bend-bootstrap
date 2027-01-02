# selection: the start of a module
# ================================
#
# The program of a module and its first state, as the laws on a session take them. Bend must not
# count the numbers of Rt.Layout.main() (source.bend, start.bend), so the defs here are for any
# layout, and the facts on this one come from those two files.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./raw_spec.bend as Raw
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_layout.bend as Gl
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
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# The first state
# ---------------

# a heap that is the state s, where no function waits
def Start(+x: Ss.Fix, +s: Nt.State) -> Data:
  Hp.Ex(Ss.Here, h => Gc.And({s == Ss.Here.state(h) : Nt.State}, Ri.Ready(x, h, None{})))

# at the start there is no flat array
def start.flats(+y: Rt.Layout, fine: Gc.Layout.fine(y), +max: Nat, few: Gc.Le(Rt.Layout.pages(y), max)) -> Ah.Flats(Nil{}, max):
  (+low, (_, (_, (+le, _)))) = fine
  +one = {By.nat(Rt.Layout.pages(y), p => @le2: Gc.Le(Rt.Layout.old(y), Nat.mul(p, Nt.Page.words())) -> Gc.Le(1n, p), le2 => K.le.trans(1n, Rt.Layout.old(y), 0n, K.le.trans(1n, 32n, Rt.Layout.old(y), {==}, K.le.trans(32n, Rt.Layout.start(y), Rt.Layout.old(y), low, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))), le2), q => le2 => K.le.of_zero(q))(le) : Gc.Le(1n, Rt.Layout.pages(y))}
  (Nil{}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, (K.le.of_zero(Nt.Page.words()), ({==}, K.le.trans(1n, Rt.Layout.pages(y), max, one, few)))))))

# LAW: before the first turn the heap is live and Reg.next is nil
def start(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +oks: List<&2, Bool>, +few: Gc.Le(Rt.Layout.pages(y), max), most: Gc.le.most(max), grants: Gc.Lim.grants(y, q, max, oks)) -> Start(Ss.Fix{y, q, max, st, ps}, Gc.Start.state(y, max, oks)):
  +t2 = Gc.Start.regs(y)
  +t1 = Gc.Start.state(y, max, oks)
  {\{Tuple: heap => fits => {\{Tuple: +g => \{Tuple: e => live => (Ss.Here{Nil{}, t2, g, Nil{}, Nil{}}, (e, (Sh.live.in(y, q, max, st, ps, Nil{}, t2, g, Nil{}, Nil{}, live, start.flats(y, fine, max, few)), (Inl{({==}, {==})}, {==})))); \{}}; \{}} : @s2: Sigma<&1, &1, Hp.Eng, g2 => Gc.And({t1 == Hp.State.of(Gc.State.mem(t1), t2, g2) : Nt.State}, Hp.Live(y, q, Gc.State.max(t1), t2, g2, Nil{}, Nil{}))> -> Start(Ss.Fix{y, q, max, st, ps}, t1)}(Hp.state(y, q, t1, t2, Nil{}, Nil{}, heap, fits)); \{}} : @h2: Gc.And(Gc.Heap(y, t1, t2, Nil{}, Nil{}), Gc.Lim.fits(y, q, t1, t2)) -> Start(Ss.Fix{y, q, max, st, ps}, t1)}(Gc.start(y, fine, max, oks, few, most, q, grants))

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

def pages.main() -> {Rt.Start.pages() == Rt.Layout.pages(Rt.Layout.main()) : Nat}:
  {==}

# LAW: the run of the program of a module is a session from its first state, when the engine
# gives the memory that it starts with
def main.run(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +n: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +max: Nat, +oks: List<&2, Bool>) -> {Nt.Program.run(n, Rup.Source.program(Raw.Prog.sel(Fs.Prog{st, ps})), i, rs, max, oks) == Run.if(Te.is_le.of3(max), Nt.Program.turns(rs, Nt.Program.turn(n, So.program.main(st, ps), i, Gc.state.main(max, oks)), n, So.program.main(st, ps))) : Nt.End}:
  +t8 = Te.State.regs(max, oks)
  +t7 = Te.is_le.of3(max)
  +t6 = Rup.Start.regs()
  -t5 = Rt.Layout.main()
  +t4 = Raw.Parts.sel(ps)
  -t3 = Gc.state.main(max, oks)
  -t2 = So.program.main(st, ps)
  +t1: Nt.Part = Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, Te.of.main(), Sl.Blocks.sel(st))}
  %Equal.sym(Rup.Source, Raw.Prog.sel(Fs.Prog{st, ps}), So.Source.of(t5, st, ps), So.source.eq(st, ps)) : {Nt.Program.run(n, Rup.Source.program(_), i, rs, max, oks) == Run.if(t7, Nt.Program.turns(rs, Nt.Program.turn(n, t2, i, t3), n, t2)) : Nt.End}
  %{(%Equal.sym(List<&2, Nt.Wd>, t6, Gc.Regs.words(Gc.Start.regs(t5)), St.regs.main()) : {Nt.State{Nil{}, _, Rt.Start.pages(), max, oks} == t3 : Nt.State}; %Equal.sym(Nat, Rt.Start.pages(), Rt.Layout.pages(t5), pages.main()) : {Nt.State{Nil{}, Gc.Regs.words(Gc.Start.regs(t5)), _, max, oks} == t3 : Nt.State}; {==}) : {t8 == t3 : Nt.State}} : {Nt.Program.run(n, t2, i, rs, max, oks) == Run.if(t7, Nt.Program.turns(rs, Nt.Program.turn(n, t2, i, _), n, t2)) : Nt.End}
  %Equal.sym(Nt.Program, t2, Nt.Program{Con{t1, t4}, Rt.Rt.alloc(), Rt.Rt.run(), t6, Rt.Start.pages()}, (%Equal.sym(Rup.Source, So.Source.of(t5, st, ps), Rup.Source{Te.of.main(), Sl.Blocks.sel(st), t4}, {==}) : {Rup.Source.program(_) == Nt.Program{Con{t1, t4}, Rt.Rt.alloc(), Rt.Rt.run(), t6, Rt.Start.pages()} : Nt.Program}; {==})) : {Nt.Program.run(n, _, i, rs, max, oks) == Run.if(t7, Nt.Program.turns(rs, Nt.Program.turn(n, _, i, t8), n, _)) : Nt.End}
  run.if(t7, Nt.Program.turns(rs, Nt.Program.turn(n, Nt.Program{Con{t1, t4}, Rt.Rt.alloc(), Rt.Rt.run(), t6, Rt.Start.pages()}, i, t8), n, Nt.Program{Con{t1, t4}, Rt.Rt.alloc(), Rt.Rt.run(), t6, Rt.Start.pages()}))

# LAW: a well formed program is one that the laws are about
def main.fine(+q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, ok: K.Yes(Fs.Prog.is_ok(Fs.Prog{st, ps}))) -> Ss.Fix.fine(Ss.Fix{Rt.Layout.main(), q, max, st, ps}):
  +t4 = Te.are_of.rt(st)
  +t3 = Fs.Parts.are_named(ps)
  -t2 = Fs.Blocks.are_ok(Te.append.of2(st, ps), Fs.Prog.blocks(Fs.Prog{st, ps}))
  +t1 = Fs.Block.takes(Fl.Block.find(Fs.Prog.blocks(Fs.Prog{st, ps}), Nt.Fn.rt{Fs.Prog.start()}), 1n)
  +h4 = {ok : K.Yes(t4 && t3 && t1 && t2)}
  +h2 = K.and.l(t4 && t3, t1, K.and.l(t4 && t3 && t1, t2, h4))
  (Gl.fine.main(), ((K.and.l(t4, t3, h2), K.and.r(t4, t3, h2)), K.and.r(t4 && t3 && t1, t2, h4)))
