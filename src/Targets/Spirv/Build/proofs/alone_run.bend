# The run of one lane
# ===================
#
# From the start of a lane, with the registers of the runtime for lanes, a run of the linked program says what Flow says of the blocks (../../../../Compiler/Select/proofs/run_proof.bend says it for a run of the other machines).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/nums.bend as Nu
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./alone_spec.bend as As
import ./alone_ends.bend as Ae
import ./lane_funs.bend as Lf
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/run_start.bend as Rq
import ../../../../Compiler/Select/proofs/run_answers.bend as An
import ../../../../Compiler/Select/proofs/run_goes.bend as Rg
import ../../../../Compiler/Select/proofs/spec.bend as Sp
import ./lanes_program.bend as Pr
import ./alone_more.bend as Mr
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../tuning.bend as Tune
import ../../proofs/layout_proof.bend as Lyt
import ./alone_wider.bend as Wi
import ./lanes_few.bend as Few
import ./alone_start.bend as St
import ./lanes_boot_zero.bend as Lz
import ./lane_named.bend as Ld
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/find.bend as F
import ../../../../Compiler/Select/proofs/run_proof.bend as Pf
import ../../../../Compiler/Select/proofs/run_mono.bend as Mo
import ../../../../Compiler/Select/proofs/run_memory.bend as Rm
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../Link/spec.bend as Lk
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Compiler/Select/proofs/layout.bend as Lm0

def Y() -> Rt.Layout:
  Tune.layout()

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def In() -> Data:
  List<&2, Word(8n)>

def Oks() -> Data:
  List<&2, Bool>

# the program of the linker, and the one with the functions of Select only
def Prog(+st: Bls(), +ps: Pts()) -> Nt.Program:
  Rp.Source.program(~Tune.layout(), Pr.Source(Y(), st, ps))

def Old(+st: Bls(), +ps: Pts()) -> Nt.Program:
  Wi.Old(~Tune.layout(), st, ps)

def State(+max: Nat, +oks: Oks()) -> Nt.State:
  St.State(Lz.Mem(), Y(), max, oks)

def Turns(+n: Nat, +pr: Nt.Program, +i: In(), +rs: List<&2, In()>, +max: Nat, +oks: Oks()) -> Nt.End:
  Nt.Program.turns(rs, Nt.Program.turn(n, pr, i, State(max, oks)), n, pr)

# the run of one lane: the memory and the registers are those of the start of a lane
def Run(+n: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>, +max: Nat, +oks: Oks()) -> Nt.End:
  Nt.Program.run.if(Nat.is_le(Rt.Start.pages(~Tune.layout()), max), _ => Turns(n, Prog(st, ps), i, rs, max, oks))

# what Flow says
def Flow(+m: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>) -> Nt.End:
  Fs.Flow.run(m, Fs.Prog{st, ps}, i, rs)

# What is fine
# ------------

def parts(ps: Pts(), +n: F.T(Fs.Parts.are_named(ps))) -> F.T(Ld.Parts.named(ps)):
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+h, +bs}, +rest}:
      +t1 = Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{}))
      +t2 = Bool.not(Fs.Parts.has(rest, h))
      K.and.i(t1 && t2 && Ld.Held(bs, h), Ld.Parts.named(rest), K.and.i(t1 && t2, Ld.Held(bs, h), K.and.i(t1, t2, Fo.named.rt(h, bs, rest, n), Fo.named.no(h, bs, rest, n)), Ld.held(bs, h, 0n, Fo.named.of(h, bs, rest, n))), parts(rest, Fo.named.rest(h, bs, rest, n)))

def fine.of(+q: Gc.Lim, +max: Nat, +st: Bls(), +ps: Pts(), +d: Nu.DistinctKeys(Lk.Source.bodies(Pr.Source(Y(), st, ps))), h: Ss.Fix.fine(Ss.Fix{Y(), q, max, st, ps})) -> Ae.Fine(As.Lone{Ss.Fix{Y(), q, max, st, ps}, R.Places.of(Y()), St.Us(Y()), 64n}):
  (+la, ((+s, +n), +j)) = h
  (((la, ((s, parts(ps, n)), j)), (({==}, ({==}, Few.few(Y(), st, ps, s, d))), ({==}, ({==}, {==})))), {==})

def Good(+st: Bls(), +ps: Pts()) -> Data:
  Gc.And({Fs.Prog.is_ok(Fs.Prog{st, ps}) == True{} : Bool}, Nu.DistinctKeys(Lk.Source.bodies(Pr.Source(Y(), st, ps))))

def fine(+q: Gc.Lim, +max: Nat, +st: Bls(), +ps: Pts(), g: Good(st, ps)) -> Ae.Fine(As.Lone{Ss.Fix{Y(), q, max, st, ps}, R.Places.of(Y()), St.Us(Y()), 64n}):
  (+ok, +d) = g
  fine.of(q, max, st, ps, d, Rq.main.fine(~Lyt.memory, q, max, st, ps, ok))

def flats(+max: Nat, +some: Gc.Le(1n, max)) -> Ah.Flats(Lz.Mem(), max):
  (Nil{}, (Unit{}, ((Inl{({==}, {==})}, (Inl{({==}, {==})}, ((0n, ({==}, {==})), ((Inl{{==}}, (Unit{}, {==})), (0n, ({==}, {==})))))), (Inl{({==}, {==})}, ({==}, ({==}, some))))))

def under() -> St.Under(Y(), 64n):
  ({==}, {==})

def some(+max: Nat, +few: Gc.Le(Rt.Layout.pages(Y()), max)) -> Gc.Le(1n, max):
  K.le.trans(1n, Rt.Layout.pages(Y()), max, {==}, few)

def wider(+st: Bls(), +ps: Pts(), g: Good(st, ps)) -> Mr.Wider(Old(st, ps), Prog(st, ps)):
  (_, +d) = g
  Wi.wider(~Tune.layout(), st, ps, d)

def same(+n: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>, +max: Nat, +oks: Oks(), +g: Good(st, ps)) -> Mr.Ends(Turns(n, Old(st, ps), i, rs, max, oks), Turns(n, Prog(st, ps), i, rs, max, oks)):
  +w = {wider(st, ps, g) : Mr.Wider(Old(st, ps), Prog(st, ps))}
  Mr.turns(rs, Nt.Program.turn(n, Old(st, ps), i, State(max, oks)), Nt.Program.turn(n, Prog(st, ps), i, State(max, oks)), n, Old(st, ps), Prog(st, ps), w, Mr.turn(n, Old(st, ps), Prog(st, ps), i, State(max, oks), w))

# What the run says, Flow says
# ----------------------------

def is_wrong(e: Nt.End) -> Bool:
  match e:
    case Nt.End.wrong{}:
      True{}
    case _:
      False{}

def says.wrong(+bs: Bls(), +i: In(), +rs: List<&2, In()>, +e: Nt.End, h: An.Says(bs, rs, None{}, i, Nt.End.wrong{})) -> An.Says(bs, rs, None{}, i, e):
  match h:
    case Inl{+w}:
      Inl{w}
    case Inr{Inl{x}}:
      K.ft(An.Says(bs, rs, None{}, i, e), Equal.cong(Nt.End, Bool, y => is_wrong(y), Nt.End.wrong{}, Nt.End.more{}, x))
    case Inr{Inr{Inl{x}}}:
      K.ft(An.Says(bs, rs, None{}, i, e), Equal.cong(Nt.End, Bool, y => is_wrong(y), Nt.End.wrong{}, Nt.End.memory{}, x))
    case Inr{Inr{Inr{Tuple{_, Tuple{_, x}}}}}:
      K.ff(An.Says(bs, rs, None{}, i, e), x)

def says.more(+bs: Bls(), +i: In(), +rs: List<&2, In()>, a: Nt.End, +b: Nt.End, h: Mr.Ends(a, b), s: An.Says(bs, rs, None{}, i, a)) -> An.Says(bs, rs, None{}, i, b):
  match a h s:
    case Nt.End.wrong{} _ x:
      says.wrong(bs, i, rs, b, x)
    case Nt.End.halt{+x, +t} e s1:
      %e : An.Says(bs, rs, None{}, i, _)
      s1
    case Nt.End.yield{+x} e s1:
      %e : An.Says(bs, rs, None{}, i, _)
      s1
    case Nt.End.memory{} e s1:
      %e : An.Says(bs, rs, None{}, i, _)
      s1
    case Nt.End.none{} e s1:
      %e : An.Says(bs, rs, None{}, i, _)
      s1
    case Nt.End.trap{} e s1:
      %e : An.Says(bs, rs, None{}, i, _)
      s1
    case Nt.End.more{} e s1:
      %e : An.Says(bs, rs, None{}, i, _)
      s1

def goes.wrong(+q: Gc.Lim, +z: Nt.End, +e: Nt.End, +n: Nat, +b: Nat, +said: {Sp.End.is_said(z) == True{} : Bool}, h: An.Goes(q, z, Nt.End.wrong{}, n, b)) -> An.Goes(q, z, e, n, b):
  match h:
    case Inl{Tuple{x, _}}:
      K.ft(An.Goes(q, z, e, n, b), Equal.cong(Nt.End, Bool, y => is_wrong(y), Nt.End.wrong{}, Nt.End.more{}, x))
    case Inr{Inl{Tuple{x, _}}}:
      K.ft(An.Goes(q, z, e, n, b), Equal.cong(Nt.End, Bool, y => is_wrong(y), Nt.End.wrong{}, Nt.End.memory{}, x))
    case Inr{Inr{x}}:
      K.ff(An.Goes(q, z, e, n, b), (%Equal.sym(Nt.End, Sp.End.said(Nt.End.wrong{}), z, x) : {Sp.End.is_said(_) == True{} : Bool}; said))

def goes.more(+q: Gc.Lim, +z: Nt.End, a: Nt.End, +e: Nt.End, +n: Nat, +b: Nat, +said: {Sp.End.is_said(z) == True{} : Bool}, h: Mr.Ends(a, e), s: An.Goes(q, z, a, n, b)) -> An.Goes(q, z, e, n, b):
  match a h s:
    case Nt.End.wrong{} _ x:
      goes.wrong(q, z, e, n, b, said, x)
    case Nt.End.halt{+x, +t} e s1:
      %e : An.Goes(q, z, _, n, b)
      s1
    case Nt.End.yield{+x} e s1:
      %e : An.Goes(q, z, _, n, b)
      s1
    case Nt.End.memory{} e s1:
      %e : An.Goes(q, z, _, n, b)
      s1
    case Nt.End.none{} e s1:
      %e : An.Goes(q, z, _, n, b)
      s1
    case Nt.End.trap{} e s1:
      %e : An.Goes(q, z, _, n, b)
      s1
    case Nt.End.more{} e s1:
      %e : An.Goes(q, z, _, n, b)
      s1

def says.at(+n: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>, +max: Nat, +oks: Oks(), +g: Good(st, ps), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +few: Gc.Le(Rt.Layout.pages(Y()), max)) -> An.Says(Lf.Blocks(st, ps), rs, None{}, i, Turns(n, Prog(st, ps), i, rs, max, oks)):
  says.more(Lf.Blocks(st, ps), i, rs, Turns(n, Old(st, ps), i, rs, max, oks), Turns(n, Prog(st, ps), i, rs, max, oks), same(n, st, ps, i, rs, max, oks, g),
    St.says(Old(st, ps), Y(), max, st, ps, 64n, under(), Lz.Mem(), ({==}, {==}), flats(max, some(max, few)), Lm0.Memory.fine(Lyt.memory(Unit{})), fine(Gc.Lim.none{}, max, st, ps, g), Wi.old.is(~Tune.layout(), st, ps), few, most, n, i, rs, oks))

def says.if(b: Bool, +n: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>, +max: Nat, +oks: Oks(), +g: Good(st, ps), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), few: {Nat.is_le(Rt.Layout.pages(Y()), max) == b : Bool}) -> An.Says(Lf.Blocks(st, ps), rs, None{}, i, Nt.Program.run.if(b, _ => Turns(n, Prog(st, ps), i, rs, max, oks))):
  match b few:
    case True{} +f:
      says.at(n, st, ps, i, rs, max, oks, g, most, f)
    case False{} _:
      Inr{Inr{Inl{{==}}}}

# LEMMA
def says(+n: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>, +max: Nat, +oks: Oks(), +g: Good(st, ps), +fit: Sp.Pages.fit(max)) -> An.Says(Lf.Blocks(st, ps), rs, None{}, i, Run(n, st, ps, i, rs, max, oks)):
  says.if(Nat.is_le(Rt.Layout.pages(Y()), max), n, st, ps, i, rs, max, oks, g, Pf.most.of(max, fit), {==})

# What Flow says, the run says
# ----------------------------

def Bound(+q: Gc.Lim, +max: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>, +m: Nat) -> Nat:
  Nat.add(An.Turn.bound(Ss.Fix{Y(), q, max, st, ps}, None{}, i, m), An.Turns.bound(rs, Fs.Flow.turn(m, Lf.Blocks(st, ps), None{}, i), Ss.Fix{Y(), q, max, st, ps}, m))

def goes(+q: Gc.Lim, +n: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>, +max: Nat, +oks: Oks(), +g: Good(st, ps), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +few: Gc.Le(Rt.Layout.pages(Y()), max), +grants: Gc.Lim.grants(Y(), q, max, oks),
  +v: Nat, +lim: Rg.Lim.room(Ss.Fix{Y(), q, max, st, ps}, v), +j: Nat, +known: An.Known(q, v, Con{i, rs}), +ww: Gc.Le(Fs.Turn.words(1n+j, Lf.Blocks(st, ps), None{}, i), v), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Lf.Blocks(st, ps), None{}, i), 1n+j, Lf.Blocks(st, ps)), v), +said: {Sp.End.is_said(Flow(1n+j, st, ps, i, rs)) == True{} : Bool}) -> An.Goes(q, Flow(1n+j, st, ps, i, rs), Turns(n, Prog(st, ps), i, rs, max, oks), n, Bound(q, max, st, ps, i, rs, 1n+j)):
  goes.more(q, Flow(1n+j, st, ps, i, rs), Turns(n, Old(st, ps), i, rs, max, oks), Turns(n, Prog(st, ps), i, rs, max, oks), n, Bound(q, max, st, ps, i, rs, 1n+j), said, same(n, st, ps, i, rs, max, oks, g),
    St.goes(Old(st, ps), Y(), q, max, st, ps, 64n, under(), Lz.Mem(), ({==}, {==}), flats(max, some(max, few)), Lm0.Memory.fine(Lyt.memory(Unit{})), fine(q, max, st, ps, g), Wi.old.is(~Tune.layout(), st, ps), few, most, oks, grants, v, lim, n, i, rs, j, known, ww, wr, said))

# the run e says z, or has no memory
def Told(+e: Nt.End, +z: Nt.End) -> Data:
  Gc.Alt({Sp.End.said(e) == z : Nt.End}, {e == Nt.End.memory{} : Nt.End})

def told.of(-A: Data, -B: Data, h: A | B) -> Gc.Alt(A, B):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{b}

def flow.at(+n: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>, +max: Nat, +oks: Oks(), +g: Good(st, ps), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +few: Gc.Le(Rt.Layout.pages(Y()), max), +j: Nat, +said: {Sp.End.is_said(Flow(1n+j, st, ps, i, rs)) == True{} : Bool}, +le: Gc.Le(Bound(Gc.Lim.none{}, max, st, ps, i, rs, 1n+j), n)) -> Told(Turns(n, Prog(st, ps), i, rs, max, oks), Flow(1n+j, st, ps, i, rs)):
  +a = Fs.Turn.words(1n+j, Lf.Blocks(st, ps), None{}, i)
  +b = Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Lf.Blocks(st, ps), None{}, i), 1n+j, Lf.Blocks(st, ps))
  told.of({Sp.End.said(Turns(n, Prog(st, ps), i, rs, max, oks)) == Flow(1n+j, st, ps, i, rs) : Nt.End}, {Turns(n, Prog(st, ps), i, rs, max, oks) == Nt.End.memory{} : Nt.End}, Pf.flow.law(Turns(n, Prog(st, ps), i, rs, max, oks), Flow(1n+j, st, ps, i, rs), n, Bound(Gc.Lim.none{}, max, st, ps, i, rs, 1n+j), le,
    goes(Gc.Lim.none{}, n, st, ps, i, rs, max, oks, g, most, few, Unit{}, Nat.max(a, b), Unit{}, j, Unit{}, Rf.max.l(a, b), Rf.max.r(a, b), said)))

def flow.if(c: Bool, +n: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>, +max: Nat, +oks: Oks(), +g: Good(st, ps), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), few: {Nat.is_le(Rt.Layout.pages(Y()), max) == c : Bool}, +j: Nat, +said: {Sp.End.is_said(Flow(1n+j, st, ps, i, rs)) == True{} : Bool}, +le: Gc.Le(Bound(Gc.Lim.none{}, max, st, ps, i, rs, 1n+j), n)) -> Told(Nt.Program.run.if(c, _ => Turns(n, Prog(st, ps), i, rs, max, oks)), Flow(1n+j, st, ps, i, rs)):
  match c few:
    case True{} +f:
      flow.at(n, st, ps, i, rs, max, oks, g, most, f, j, said, le)
    case False{} _:
      Inr{{==}}

# the steps that are enough, whatever the memory is
def Steps(m: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>) -> Nat:
  Bound(Gc.Lim.none{}, Nms.n65536(), st, ps, i, rs, m)

def flow.zero(-G: Type, rs: List<&2, In()>, +st: Bls(), +ps: Pts(), +i: In(), h: {Sp.End.is_said(Flow(0n, st, ps, i, rs)) == True{} : Bool}) -> G:
  Pf.zero.said(G, rs, Lf.Blocks(st, ps), h)

# LEMMA
def flow(m: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>, +g: Good(st, ps), said: {Sp.End.is_said(Flow(m, st, ps, i, rs)) == True{} : Bool}, +max: Nat, +fit: Sp.Pages.fit(max), +oks: Oks()) -> Told(Run(Steps(m, st, ps, i, rs), st, ps, i, rs, max, oks), Flow(m, st, ps, i, rs)):
  match m said:
    case 0n h:
      flow.zero(Told(Run(Steps(0n, st, ps, i, rs), st, ps, i, rs, max, oks), Flow(0n, st, ps, i, rs)), rs, st, ps, i, h)
    case 1n+(+j) +h:
      flow.if(Nat.is_le(Rt.Layout.pages(Y()), max), Steps(1n+j, st, ps, i, rs), st, ps, i, rs, max, oks, g, Pf.most.of(max, fit), {==}, j, h, Mo.bound(Y(), Gc.Lim.none{}, max, st, ps, Nms.n65536(), fit, None{}, i, rs, 1n+j))

# Enough memory
# -------------

def Big(+w: Nat, +r: Nat, +max: Nat) -> Data:
  Gc.Le(Sp.Need.words(w, r, U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words()))

def enough.at(+n: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>, +max: Nat, +g: Good(st, ps), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +few: Gc.Le(Rt.Layout.pages(Y()), max), +w: Nat, +r: Nat, +big: Big(w, r, max), +j: Nat, +said: {Sp.End.is_said(Flow(1n+j, st, ps, i, rs)) == True{} : Bool},
  +ww: Gc.Le(Fs.Turn.words(1n+j, Lf.Blocks(st, ps), None{}, i), w), +wr: Gc.Le(Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Lf.Blocks(st, ps), None{}, i), 1n+j, Lf.Blocks(st, ps)), w), +rb: Gc.Le(Fs.Blocks.room(Fs.Prog.blocks(Fs.Prog{st, ps})), r), +ri: Gc.Le(Fs.Inputs.room(Con{i, rs}), r)) -> {Pf.is_memory(Turns(n, Prog(st, ps), i, rs, max, Nil{})) == False{} : Bool}:
  +q = Rm.Bounds(w, r)
  +top = Nat.mul(max, Nt.Page.words())
  Pf.memory.law(q, Turns(n, Prog(st, ps), i, rs, max, Nil{}), Flow(1n+j, st, ps, i, rs), n, Bound(q, max, st, ps, i, rs, 1n+j), {==}, said,
    goes(q, n, st, ps, i, rs, max, Nil{}, g, most, few, Rm.grants(~Lyt.memory, w, r, max, big), w, Rm.room(Y(), w, r, max, st, ps, rb, Rm.part.fits(w, max, most, Rm.part.w(w, r, U32.to_nat(1051000), top, big))), j,
      Rm.known(w, r, Con{i, rs}, ri, Rm.part.fits(Fs.Inputs.room(Con{i, rs}), max, most, K.le.trans(Fs.Inputs.room(Con{i, rs}), r, top, ri, Rm.part.r(w, r, U32.to_nat(1051000), top, big)))), ww, wr, said))

def run.true(b: Bool, -f: Unit -> Nt.End, e: {b == True{} : Bool}, h: {Pf.is_memory(f(Unit{})) == False{} : Bool}) -> {Pf.is_memory(Nt.Program.run.if(b, f)) == False{} : Bool}:
  match b e:
    case True{} _:
      h
    case False{} x:
      K.ff({Pf.is_memory(Nt.End.memory{}) == False{} : Bool}, x)

# LEMMA
def enough(m: Nat, +n: Nat, +st: Bls(), +ps: Pts(), +i: In(), +rs: List<&2, In()>, +g: Good(st, ps), said: {Sp.End.is_said(Flow(m, st, ps, i, rs)) == True{} : Bool}, +max: Nat, +fit: Sp.Pages.fit(max), +big: Big(Fs.Flow.words(m, Fs.Prog{st, ps}, i, rs), Fs.Prog.room(Fs.Prog{st, ps}, i, rs), max)) -> {Pf.is_memory(Run(n, st, ps, i, rs, max, Nil{})) == False{} : Bool}:
  match m said big:
    case 0n h _:
      flow.zero({Pf.is_memory(Run(n, st, ps, i, rs, max, Nil{})) == False{} : Bool}, rs, st, ps, i, h)
    case 1n+(+j) +h +b1:
      +w = Fs.Flow.words(1n+j, Fs.Prog{st, ps}, i, rs)
      +r = Fs.Prog.room(Fs.Prog{st, ps}, i, rs)
      +few = {Rm.pages(Lyt.memory(Unit{}), w, r, max, b1) : Gc.Le(Rt.Layout.pages(Y()), max)}
      +a = Fs.Turn.words(1n+j, Lf.Blocks(st, ps), None{}, i)
      +b = Fs.Flow.turns.words(rs, Fs.Flow.turn(1n+j, Lf.Blocks(st, ps), None{}, i), 1n+j, Lf.Blocks(st, ps))
      run.true(Nat.is_le(Rt.Start.pages(~Tune.layout()), max), _ => Turns(n, Prog(st, ps), i, rs, max, Nil{}), few,
        enough.at(n, st, ps, i, rs, max, g, Pf.most.of(max, fit), few, w, r, b1, j, h, Rf.max.l(a, b), Rf.max.r(a, b), Rf.max.l(Fs.Blocks.room(Lf.Blocks(st, ps)), Fs.Inputs.room(Con{i, rs})), Rf.max.r(Fs.Blocks.room(Lf.Blocks(st, ps)), Fs.Inputs.room(Con{i, rs}))))
