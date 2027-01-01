# Link: the two laws of sessions
# ==============================
#
# module: on any engine, a session of the module of a linked program ends as the program does.
# only, when: what the two laws of ../spec.bend say of it.

import Base
import ../../tuning.bend as Tune
import ../../../shared/outcome.bend as Oc
import ../../Model/shared/shared/memory.bend as Mm
import ../../Model/shared/exec.bend as Ex
import ../../Model/impl.bend as Wm
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Module/proof.bend as Mp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/module.bend as M
import ../../shared/proofs/inst.bend as In
import ../../shared/proofs/grow.bend as Gw
import ../spec.bend as Ls
import ./nums.bend as Nu
import ./slots.bend as Sl
import ./world.bend as Wl
import ./does.bend as Do
import ./host.bend as Ho
import ./subset.bend as Su
import ./fine.bend as Fn
import ./source.bend as So
import ./world_of.bend as Wo
import ./turn.bend as Tu
import ./session.bend as Se
import ./start.bend as St
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Shared/proofs/nums.bend as Nms

def Bs() -> Data:
  List<&2, Word(8n)>

# The first turn
# --------------

# the turns of the program q from the state s, when l says that the engine gives as many pages
# as the memory starts with. Bend would count the numbers of q and s to compare two of these
# with other names for them; so each fact here is for any q and s
def Run(l: Bool, +k: Nat, +q: Nt.Program, i: Bs(), as: List<&2, Bs()>, s: Nt.State) -> Nt.End:
  Nt.Program.run.if(l, u => Nt.Program.turns(as, Nt.Program.turn(k, q, i, s), k, q))

def run.on(+k: Nat, +q: Nt.Program, +i: Bs(), +as: List<&2, Bs()>, +s: Nt.State) -> {Run(True{}, k, q, i, as, s) == Nt.Program.turns(as, Nt.Program.turn(k, q, i, s), k, q) : Nt.End}:
  {==}

def run.off(+k: Nat, +q: Nt.Program, +i: Bs(), +as: List<&2, Bs()>, +s: Nt.State) -> {Run(False{}, k, q, i, as, s) == Nt.End.memory{} : Nt.End}:
  {==}

# the session of the instance that the module m makes
def opened(+g: Nat, +m: M.Mod, +i: Bs(), +as: List<&2, Bs()>, +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +a: U32, +r: U32, h: Ho.Host(In.Fx(m, lim, bits), a, r), +hf: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(Nms.n32(), In.Mod.count(m)) == True{} : Bool}, +e: {In.Allows(lim, m) == True{} : Bool}) ->
  {Wm.Wasm.run_session(g, M.Mod.bytes(m), i, as, Wm.Wasm.Engine{lim, oks, True{}, cs, bits}) == Wm.Wasm.run_session.turn(as, Wm.Wasm.turn(g, Wm.Wasm.Instance{In.Fx(m, lim, bits), In.Start(m, oks, bits), cs}, i)) : Se.Out()}:
  +inst = {Wm.Wasm.Instance{In.Fx(m, lim, bits), In.Start(m, oks, bits), cs} : Wm.Wasm.Instance}
  +x = Wm.Wasm.run_session.turn(as, Wm.Wasm.turn(g, inst, i))
  %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate(g, M.Mod.bytes(m), Wm.Wasm.Engine{lim, oks, True{}, cs, bits}), Wm.Wasm.Made.instance{inst, 0n}, In.started(g, m, lim, oks, cs, bits, hf, hn, e)) : {Wm.Wasm.run_session.made(g, _, i, as) == x : Se.Out()}
  %Equal.sym(Bool, Wm.Wasm.run.is_host(inst), True{}, Ho.is_host(In.Fx(m, lim, bits), a, r, h, In.Start(m, oks, bits), cs)) : {Wm.Wasm.run_session.instance(_, Nat.sub(g, 0n), inst, i, as) == x : Se.Out()}
  %Equal.sym(Nat, Nat.sub(g, 0n), g, K.sub.zero(g)) : {Wm.Wasm.run_session.turn(as, Wm.Wasm.turn(_, inst, i)) == x : Se.Out()}
  {==}

def closed(+g: Nat, +m: M.Mod, +i: Bs(), +as: List<&2, Bs()>, +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +hf: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(Nms.n32(), In.Mod.count(m)) == True{} : Bool}, +e: {In.Allows(lim, m) == False{} : Bool}) ->
  {Wm.Wasm.run_session(g, M.Mod.bytes(m), i, as, Wm.Wasm.Engine{lim, oks, True{}, cs, bits}) == Ls.End.session(Nt.End.memory{}) : Se.Out()}:
  +en = {Wm.Wasm.Engine{lim, oks, True{}, cs, bits} : Wm.Wasm.Engine}
  %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate(g, M.Mod.bytes(m), en), Wm.Wasm.instantiate.valid(True{}, g, M.Mod.module(m), en), Su.looked(g, m, en, hf, hn)) : {Wm.Wasm.run_session.made(g, _, i, as) == Ls.End.session(Nt.End.memory{}) : Se.Out()}
  %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate.accepted(True{}, g, M.Mod.module(m), lim, oks, cs, bits), Wm.Wasm.Made.out_of_memory{}, Su.crowded(g, m, lim, oks, cs, bits, e)) : {Wm.Wasm.run_session.made(g, _, i, as) == Ls.End.session(Nt.End.memory{}) : Se.Out()}
  {==}

# the engine does not accept the module
def refused(+g: Nat, +m: M.Mod, +i: Bs(), +as: List<&2, Bs()>, +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +hf: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(Nms.n32(), In.Mod.count(m)) == True{} : Bool}) ->
  {Wm.Wasm.run_session(g, M.Mod.bytes(m), i, as, Wm.Wasm.Engine{lim, oks, False{}, cs, bits}) == Oc.Outcome.refused{} : Se.Out()}:
  +en = {Wm.Wasm.Engine{lim, oks, False{}, cs, bits} : Wm.Wasm.Engine}
  %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate(g, M.Mod.bytes(m), en), Wm.Wasm.instantiate.valid(True{}, g, M.Mod.module(m), en), Su.looked(g, m, en, hf, hn)) : {Wm.Wasm.run_session.made(g, _, i, as) == Oc.Outcome.refused{} : Se.Out()}
  {==}

# the store at the start is that of the program's state
def store(+w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +bits: List<&2, Bool>, +oks: List<&2, Bool>, +max: Nat) ->
  {In.Start(Mp.Mod(w, gs, a, r, ns), oks, bits) == Do.Store(In.Out(Mp.Mod(w, gs, a, r, ns), bits), In.Gls.values(In.Mod.gs(Mp.Mod(w, gs, a, r, ns))), In.Zero(), St.State(max, oks)) : Ex.Wasm.Store}:
  {==}

# an engine that accepts the module. l: whether it gives the pages
def accepted(l: Bool, +k: Nat, +g: Nat, +i: Bs(), +as: List<&2, Bs()>, +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>, +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums, +max: Nat, +em: {max == Gw.Limit(lim) : Nat},
  +h: Ho.Host(In.Fx(Mp.Mod(w, gs, a, r, ns), lim, bits), U32.from_nat(a), U32.from_nat(r)), +hf: {In.Mod.fine(Mp.Mod(w, gs, a, r, ns)) == True{} : Bool}, +hn: {N.fits(Nms.n32(), In.Mod.count(Mp.Mod(w, gs, a, r, ns))) == True{} : Bool},
  +wo: Wl.World(Nt.Parts.funs(ps), In.Fx(Mp.Mod(w, gs, a, r, ns), lim, bits), In.Out(Mp.Mod(w, gs, a, r, ns), bits), n, Nt.Parts.funs(ps), ds), +ea: {In.Allows(lim, Mp.Mod(w, gs, a, r, ns)) == l : Bool}, +el: {Nat.is_le(Rt.Start.pages(~Tune.layout()), max) == l : Bool},
  +md: Nu.Made(n)) ->
  Se.Ended(Run(l, k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout())}, i, as, St.State(max, oks)), k, g, Se.Total(as, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session(g, M.Mod.bytes(Mp.Mod(w, gs, a, r, ns)), i, as, Wm.Wasm.Engine{lim, oks, True{}, cs, bits})):
  match l:
    case False{}:
      +m = Mp.Mod(w, gs, a, r, ns)
      +q = {Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout())} : Nt.Program}
      %Equal.sym(Nt.End, Run(False{}, k, q, i, as, St.State(max, oks)), Nt.End.memory{}, run.off(k, q, i, as, St.State(max, oks))) :
        Se.Ended(_, k, g, Se.Total(as, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session(g, M.Mod.bytes(m), i, as, Wm.Wasm.Engine{lim, oks, True{}, cs, bits}))
      Inr{Inr{closed(g, m, i, as, lim, oks, cs, bits, hf, hn, ea)}}
    case True{}:
      +m = Mp.Mod(w, gs, a, r, ns)
      +fx = In.Fx(m, lim, bits)
      +q = {Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout())} : Nt.Program}
      %Equal.sym(Nt.End, Run(True{}, k, q, i, as, St.State(max, oks)), Nt.Program.turns(as, Nt.Program.turn(k, q, i, St.State(max, oks)), k, q), run.on(k, q, i, as, St.State(max, oks))) :
        Se.Ended(_, k, g, Se.Total(as, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session(g, M.Mod.bytes(m), i, as, Wm.Wasm.Engine{lim, oks, True{}, cs, bits}))
      %Equal.sym(Se.Out(), Wm.Wasm.run_session(g, M.Mod.bytes(m), i, as, Wm.Wasm.Engine{lim, oks, True{}, cs, bits}), Wm.Wasm.run_session.turn(as, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, In.Start(m, oks, bits), cs}, i)),
        opened(g, m, i, as, lim, oks, cs, bits, U32.from_nat(a), U32.from_nat(r), h, hf, hn, ea)) :
        Se.Ended(Nt.Program.turns(as, Nt.Program.turn(k, q, i, St.State(max, oks)), k, q), k, g, Se.Total(as, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, _)
      %Equal.sym(Ex.Wasm.Store, In.Start(m, oks, bits), Do.Store(In.Out(m, bits), In.Gls.values(In.Mod.gs(m)), In.Zero(), St.State(max, oks)), store(w, gs, a, r, ns, bits, oks, max)) :
        Se.Ended(Nt.Program.turns(as, Nt.Program.turn(k, q, i, St.State(max, oks)), k, q), k, g, Se.Total(as, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session.turn(as, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, _, cs}, i)))
      Se.session(k, g, i, as, ps, Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout()), St.State(max, oks), fx, U32.from_nat(a), U32.from_nat(r), h, In.Out(m, bits), n, ds, wo, In.Gls.values(In.Mod.gs(m)), In.Zero(), cs, St.glob(w, gs, a, r, ns, lim, bits, n, max, oks, em, el), md)

# The laws
# --------

def Not(+acc: Bool, -x: Se.Out()) -> Data:
  K.P2({acc == False{} : Bool}, {x == Oc.Outcome.refused{} : Se.Out()})

# the outcome x of the module on an engine that accepts it when acc is True
def Final(+e: Nt.End, +k: Nat, +g: Nat, +b: Nat, +acc: Bool, +cs: Do.Asks(), -x: Se.Out()) -> Data:
  Either<&2, &2, Not(acc, x), Se.Ended(e, k, g, b, cs, x)>

# the first law, with the same fuel for both
def Only(-e: Nt.End, -x: Se.Out()) -> Type:
  {e == Nt.End.wrong{} : Nt.End} | {x == Ls.End.session(e) : Se.Out()} | {x == Oc.Outcome.not_done{} : Se.Out()} | {x == Oc.Outcome.out_of_stack{} : Se.Out()} | {x == Oc.Outcome.refused{} : Se.Out()}

def only.known(-e: Nt.End, -g: Nat, -b: Nat, -cs: Do.Asks(), -x: Se.Out(), h: Se.Known(e, g, b, cs, x)) -> Only(e, x):
  match h:
    case Inl{z}:
      (d, _) = z
      Inr{Inr{Inl{d}}}
    case Inr{Inl{z}}:
      (_, d) = z
      Inr{Inr{Inr{Inl{d}}}}
    case Inr{Inr{z}}:
      Inr{Inl{z}}

def only.ended(e: Nt.End, +k: Nat, -b: Nat, -cs: Do.Asks(), -x: Se.Out(), h: Se.Ended(e, k, k, b, cs, x)) -> Only(e, x):
  match e:
    case Nt.End.halt{+reqs, +out}:
      only.known(Nt.End.halt{reqs, out}, k, b, cs, x, h)
    case Nt.End.yield{+reqs}:
      only.known(Nt.End.yield{reqs}, k, b, cs, x, h)
    case Nt.End.memory{}:
      only.known(Nt.End.memory{}, k, b, cs, x, h)
    case Nt.End.none{}:
      only.known(Nt.End.none{}, k, b, cs, x, h)
    case Nt.End.trap{}:
      only.known(Nt.End.trap{}, k, b, cs, x, h)
    case Nt.End.wrong{}:
      Inl{{==}}
    case Nt.End.more{}:
      match h:
        case Inl{z}:
          K.ft(Only(Nt.End.more{}, x), Equal.trans(Bool, True{}, Nat.is_le(k, k), False{}, Equal.sym(Bool, Nat.is_le(k, k), True{}, K.le.refl(k)), z))
        case Inr{Inl{z}}:
          (_, d) = z
          Inr{Inr{Inr{Inl{d}}}}
        case Inr{Inr{z}}:
          Inr{Inr{Inl{z}}}

def only(+e: Nt.End, +k: Nat, -b: Nat, -acc: Bool, -cs: Do.Asks(), -x: Se.Out(), h: Final(e, k, k, b, acc, cs, x)) -> Only(e, x):
  match h:
    case Inl{z}:
      (_, d) = z
      Inr{Inr{Inr{Inr{d}}}}
    case Inr{z}:
      only.ended(e, k, b, cs, x, z)

# the second law, with enough fuel for the module
def When(-e: Nt.End, -acc: Bool, -cs: Do.Asks(), -x: Se.Out()) -> Type:
  {x == Ls.End.session(e) : Se.Out()} | ({acc == False{} : Bool} & {x == Oc.Outcome.refused{} : Se.Out()}) | ({Wm.Wasm.holds(cs, Pg.Program.frames()) == False{} : Bool} & {x == Oc.Outcome.out_of_stack{} : Se.Out()})

def not.less(-X: Type, +b: Nat, h: {Nat.is_lt(b, b) == True{} : Bool}) -> X:
  K.ff(X, Equal.trans(Bool, False{}, Nat.is_eq(b, b), True{}, Equal.sym(Bool, Nat.is_eq(b, b), False{}, K.lt.ne(b, b, h)), K.eq.refl(b)))

def when.known(-e: Nt.End, +b: Nat, -acc: Bool, -cs: Do.Asks(), -x: Se.Out(), h: Se.Known(e, b, b, cs, x)) -> When(e, acc, cs, x):
  match h:
    case Inl{z}:
      (_, l) = z
      not.less(When(e, acc, cs, x), b, l)
    case Inr{Inl{z}}:
      (d, u) = z
      Inr{Inr{(d, u)}}
    case Inr{Inr{z}}:
      Inl{z}

def when.ended(e: Nt.End, -k: Nat, +b: Nat, -acc: Bool, -cs: Do.Asks(), -x: Se.Out(), kn: {Ls.End.is_known(e) == True{} : Bool}, h: Se.Ended(e, k, b, b, cs, x)) -> When(e, acc, cs, x):
  match e:
    case Nt.End.halt{+reqs, +out}:
      when.known(Nt.End.halt{reqs, out}, b, acc, cs, x, h)
    case Nt.End.yield{+reqs}:
      when.known(Nt.End.yield{reqs}, b, acc, cs, x, h)
    case Nt.End.memory{}:
      when.known(Nt.End.memory{}, b, acc, cs, x, h)
    case Nt.End.none{}:
      when.known(Nt.End.none{}, b, acc, cs, x, h)
    case Nt.End.trap{}:
      when.known(Nt.End.trap{}, b, acc, cs, x, h)
    case Nt.End.wrong{}:
      K.ff(When(Nt.End.wrong{}, acc, cs, x), kn)
    case Nt.End.more{}:
      K.ff(When(Nt.End.more{}, acc, cs, x), kn)

def when(+e: Nt.End, -k: Nat, +b: Nat, -acc: Bool, -cs: Do.Asks(), -x: Se.Out(), kn: {Ls.End.is_known(e) == True{} : Bool}, h: Final(e, k, b, b, acc, cs, x)) -> When(e, acc, cs, x):
  match h:
    case Inl{z}:
      (d, u) = z
      Inr{Inl{(d, u)}}
    case Inr{z}:
      when.ended(e, k, b, acc, cs, x, kn, z)

# The module of a linked program
# ------------------------------

# the most pages that the engine gives a memory with the page limit lim
def Most(lim: Word(Nms.n64())) -> Nat:
  Nat.min(Word.to_nat(Nms.n64(), lim), Nms.n65536())

# the two names of the module and of its numbers. Bend compares only these here
def nums(+ss: Ho.Ss(), +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs()) -> {n == Wo.Nums(Sl.Linked{ss, n, w, a, r, ns}) : Nu.Nums}:
  {==}

def mod(+ss: Ho.Ss(), +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs()) -> {Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns) == Sl.Linked.mod(Sl.Linked{ss, n, w, a, r, ns}) : M.Mod}:
  Sl.mod.is(ss, n, w, a, r, ns)

# acc: whether the engine accepts the module
def module.of(acc: Bool, +ss: Ho.Ss(), +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(), +k: Nat, +g: Nat, +i: Bs(), +as: List<&2, Bs()>, +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>, +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>,
  +h: Sl.Good(Sl.Linked{ss, n, w, a, r, ns}, Nt.Parts.funs(ps)), +v: Fn.Valid(Nt.Parts.funs(ps), ds), lb: Wo.Labs(Nt.Parts.funs(ps), n)) ->
  Final(Run(Nat.is_le(Rt.Start.pages(~Tune.layout()), Most(lim)), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout())}, i, as, St.State(Most(lim), oks)), k, g, Se.Total(as, Tu.Cost(k, Nt.Parts.funs(ps), n)), acc, cs,
    Wm.Wasm.run_session(g, M.Mod.bytes(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)), i, as, Wm.Wasm.Engine{lim, oks, acc, cs, bits})):
  match acc:
    case True{}:
      (+h1, k2) = h
      (_, k3) = k2
      (_, k4) = k3
      (+h4, k5) = k4
      (+h5, k6) = k5
      (+h6, _) = k6
      +fs = Nt.Parts.funs(ps)
      +t = {Sl.Linked{ss, n, w, a, r, ns} : Sl.Linked}
      Inr{accepted(Nat.is_le(Rt.Start.pages(~Tune.layout()), Most(lim)), k, g, i, as, ps, ds, lim, oks, cs, bits, w, Sl.Slots.fns(ss, n), a, r, ns, n, Most(lim), St.limit(lim),
        Ho.host(w, ss, n, a, r, ns, lim, bits, Su.number.fits(ss, a, Sl.Slot.alloc{}, h6, h4), Su.number.fits(ss, r, Sl.Slot.run{}, h6, h5), h4, h5), (%Equal.sym(M.Mod, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), Sl.Linked.mod(t), Sl.mod.is(ss, n, w, a, r, ns)) : {In.Mod.fine(_) == True{} : Bool}; Fn.fine(t, fs, ds, h, v)), Su.count(w, ss, n, a, r, ns, h6),
        Wo.linked(t, fs, ds, lim, bits, h, v, lb), St.allows(w, Sl.Slots.fns(ss, n), a, r, ns, lim), {==}, h1)}
    case False{}:
      (_, k2) = h
      (_, k3) = k2
      (_, k4) = k3
      (_, k5) = k4
      (_, k6) = k5
      (+h6, _) = k6
      Inl{({==}, refused(g, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), i, as, lim, oks, cs, bits, (%Equal.sym(M.Mod, Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), Sl.Linked.mod(Sl.Linked{ss, n, w, a, r, ns}), Sl.mod.is(ss, n, w, a, r, ns)) : {In.Mod.fine(_) == True{} : Bool}; Fn.fine(Sl.Linked{ss, n, w, a, r, ns}, Nt.Parts.funs(ps), ds, h, v)), Su.count(w, ss, n, a, r, ns, h6)))}

def module(l: Sl.Linked, +acc: Bool, +k: Nat, +g: Nat, +i: Bs(), +as: List<&2, Bs()>, +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>, +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +h: Sl.Good(l, Nt.Parts.funs(ps)), +v: Fn.Valid(Nt.Parts.funs(ps), ds), lb: Wo.Labs(Nt.Parts.funs(ps), Wo.Nums(l))) ->
  Final(Run(Nat.is_le(Rt.Start.pages(~Tune.layout()), Most(lim)), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout())}, i, as, St.State(Most(lim), oks)), k, g, Se.Total(as, Tu.Cost(k, Nt.Parts.funs(ps), Wo.Nums(l))), acc, cs,
    Wm.Wasm.run_session(g, M.Mod.bytes(Sl.Linked.mod(l)), i, as, Wm.Wasm.Engine{lim, oks, acc, cs, bits})):
  match l:
    case Sl.Linked{+ss, +n, +w, +a, +r, +ns}:
      +q = {Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout())} : Nt.Program}
      %nums(ss, n, w, a, r, ns) : Final(Run(Nat.is_le(Rt.Start.pages(~Tune.layout()), Most(lim)), k, q, i, as, St.State(Most(lim), oks)), k, g, Se.Total(as, Tu.Cost(k, Nt.Parts.funs(ps), _)), acc, cs,
        Wm.Wasm.run_session(g, M.Mod.bytes(Sl.Linked.mod(Sl.Linked{ss, n, w, a, r, ns})), i, as, Wm.Wasm.Engine{lim, oks, acc, cs, bits}))
      %mod(ss, n, w, a, r, ns) : Final(Run(Nat.is_le(Rt.Start.pages(~Tune.layout()), Most(lim)), k, q, i, as, St.State(Most(lim), oks)), k, g, Se.Total(as, Tu.Cost(k, Nt.Parts.funs(ps), n)), acc, cs,
        Wm.Wasm.run_session(g, M.Mod.bytes(_), i, as, Wm.Wasm.Engine{lim, oks, acc, cs, bits}))
      module.of(acc, ss, n, w, a, r, ns, k, g, i, as, ps, ds, lim, oks, cs, bits, h, v, lb)

# The program of a source
# -----------------------

def Parts(c: Rup.Source) -> List<&2, Nt.Part>:
  match c:
    case Rup.Source{rs, ss, ps}:
      Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps}

def funs(c: Rup.Source) -> {So.Funs(c) == Nt.Parts.funs(Parts(c)) : List<&2, Nt.Fun>}:
  match c:
    case Rup.Source{_, _, _}:
      {==}

def program(c: Rup.Source) -> {Rup.Source.program(~Tune.layout(), c) == Nt.Program{Parts(c), Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout())} : Nt.Program}:
  match c:
    case Rup.Source{_, _, _}:
      {==}

def run.of(+k: Nat, +c: Rup.Source, +i: Bs(), +as: List<&2, Bs()>, +lim: Word(Nms.n64()), +oks: List<&2, Bool>) -> {Rup.Source.run(~Tune.layout(), k, c, i, as, lim, oks) == Nt.Program.run(k, Rup.Source.program(~Tune.layout(), c), i, as, Most(lim), oks) : Nt.End}:
  {==}

def run.start(+k: Nat, +ps: List<&2, Nt.Part>, +al: Nat, +ru: Nat, +r0: List<&2, Nt.Wd>, +pages: Nat, +i: Bs(), +as: List<&2, Bs()>, +max: Nat, +oks: List<&2, Bool>) ->
  {Nt.Program.run(k, Nt.Program{ps, al, ru, r0, pages}, i, as, max, oks) == Run(Nat.is_le(pages, max), k, Nt.Program{ps, al, ru, r0, pages}, i, as, Nt.State{Nil{}, r0, pages, max, oks}) : Nt.End}:
  {==}

def state(+max: Nat, +oks: List<&2, Bool>) -> {Nt.State{Nil{}, Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout()), max, oks} == St.State(max, oks) : Nt.State}:
  {==}

def source.run(+k: Nat, +c: Rup.Source, +i: Bs(), +as: List<&2, Bs()>, +lim: Word(Nms.n64()), +oks: List<&2, Bool>) ->
  {Rup.Source.run(~Tune.layout(), k, c, i, as, lim, oks) == Run(Nat.is_le(Rt.Start.pages(~Tune.layout()), Most(lim)), k, Nt.Program{Parts(c), Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout())}, i, as, St.State(Most(lim), oks)) : Nt.End}:
  +max = Most(lim)
  +q = {Nt.Program{Parts(c), Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout())} : Nt.Program}
  %state(max, oks) : {Rup.Source.run(~Tune.layout(), k, c, i, as, lim, oks) == Run(Nat.is_le(Rt.Start.pages(~Tune.layout()), max), k, q, i, as, _) : Nt.End}
  Equal.trans(Nt.End, Rup.Source.run(~Tune.layout(), k, c, i, as, lim, oks), Nt.Program.run(k, Rup.Source.program(~Tune.layout(), c), i, as, max, oks), Run(Nat.is_le(Rt.Start.pages(~Tune.layout()), max), k, q, i, as, Nt.State{Nil{}, Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout()), max, oks}), run.of(k, c, i, as, lim, oks),
    (%Equal.sym(Nt.Program, Rup.Source.program(~Tune.layout(), c), q, program(c)) : {Nt.Program.run(k, _, i, as, max, oks) == Run(Nat.is_le(Rt.Start.pages(~Tune.layout()), max), k, q, i, as, Nt.State{Nil{}, Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout()), max, oks}) : Nt.End};
     run.start(k, Parts(c), Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout()), i, as, max, oks)
     : {Nt.Program.run(k, Rup.Source.program(~Tune.layout(), c), i, as, max, oks) == Run(Nat.is_le(Rt.Start.pages(~Tune.layout()), max), k, q, i, as, Nt.State{Nil{}, Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout()), max, oks}) : Nt.End}))

# What the laws say
# -----------------

# a session of the module of c, with the fuel k for c and g for the module
def source(+l: Sl.Linked, +c: Rup.Source, +ds: List<&2, Nat>, +valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, h: Sl.Good(l, So.Funs(c)), lb: Wo.Labs(So.Funs(c), Wo.Nums(l)), +k: Nat, +g: Nat, +i: Bs(), +as: List<&2, Bs()>, +lim: Word(Nms.n64()), +oks: List<&2, Bool>, +acc: Bool, +cs: Do.Asks(), +bits: List<&2, Bool>) ->
  Final(Rup.Source.run(~Tune.layout(), k, c, i, as, lim, oks), k, g, Se.Total(as, Tu.Cost(k, So.Funs(c), Wo.Nums(l))), acc, cs, Wm.Wasm.run_session(g, M.Mod.bytes(Sl.Linked.mod(l)), i, as, Wm.Wasm.Engine{lim, oks, acc, cs, bits})):
  +x = Wm.Wasm.run_session(g, M.Mod.bytes(Sl.Linked.mod(l)), i, as, Wm.Wasm.Engine{lim, oks, acc, cs, bits})
  +e = {Run(Nat.is_le(Rt.Start.pages(~Tune.layout()), Most(lim)), k, Nt.Program{Parts(c), Rt.Rt.alloc(), Rt.Rt.run(), Rup.Start.regs(~Tune.layout()), Rt.Start.pages(~Tune.layout())}, i, as, St.State(Most(lim), oks)) : Nt.End}
  %Equal.sym(Nt.End, Rup.Source.run(~Tune.layout(), k, c, i, as, lim, oks), e, source.run(k, c, i, as, lim, oks)) : Final(_, k, g, Se.Total(as, Tu.Cost(k, So.Funs(c), Wo.Nums(l))), acc, cs, x)
  %Equal.sym(List<&2, Nt.Fun>, So.Funs(c), Nt.Parts.funs(Parts(c)), funs(c)) : Final(e, k, g, Se.Total(as, Tu.Cost(k, _, Wo.Nums(l))), acc, cs, x)
  module(l, acc, k, g, i, as, Parts(c), ds, lim, oks, cs, bits, (%funs(c) : Sl.Good(l, _); h : Sl.Good(l, Nt.Parts.funs(Parts(c)))), (%funs(c) : Fn.Valid(_, ds); So.valid(c, ds, valid) : Fn.Valid(Nt.Parts.funs(Parts(c)), ds)),
    (%funs(c) : Wo.Labs(_, Wo.Nums(l)); lb : Wo.Labs(Nt.Parts.funs(Parts(c)), Wo.Nums(l))))

# a_session_ends_only_as_its_program_does
def ends_only(+c: Rup.Source, +ds: List<&2, Nat>, +w: Bs(), +valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, o: So.Of(c, w), +f: Nat, +i: Bs(), +as: List<&2, Bs()>, +m: Word(Nms.n64()), +gs: List<&2, Bool>, +a: Bool, +cs: List<&2, Nat>, +x: List<&2, Bool>) ->
  {Rup.Source.run(~Tune.layout(), f, c, i, as, m, gs) == Nt.End.wrong{} : Nt.End} |
    {Wm.Wasm.run_session(f, w, i, as, Wm.Wasm.Engine{m, gs, a, cs, x}) == Ls.End.session(Rup.Source.run(~Tune.layout(), f, c, i, as, m, gs)) : Oc.Outcome} |
    {Wm.Wasm.run_session(f, w, i, as, Wm.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.not_done{} : Oc.Outcome} |
    {Wm.Wasm.run_session(f, w, i, as, Wm.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.out_of_stack{} : Oc.Outcome} |
    {Wm.Wasm.run_session(f, w, i, as, Wm.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.refused{} : Oc.Outcome}:
  (+l, p) = o
  (h, q) = p
  (lb, e) = q
  %Equal.sym(Bs(), w, M.Mod.bytes(Sl.Linked.mod(l)), e) : Only(Rup.Source.run(~Tune.layout(), f, c, i, as, m, gs), Wm.Wasm.run_session(f, _, i, as, Wm.Wasm.Engine{m, gs, a, cs, x}))
  only(Rup.Source.run(~Tune.layout(), f, c, i, as, m, gs), f, Se.Total(as, Tu.Cost(f, So.Funs(c), Wo.Nums(l))), a, cs, Wm.Wasm.run_session(f, M.Mod.bytes(Sl.Linked.mod(l)), i, as, Wm.Wasm.Engine{m, gs, a, cs, x}), source(l, c, ds, valid, h, lb, f, f, i, as, m, gs, a, cs, x))

def when.source(+l: Sl.Linked, +c: Rup.Source, +ds: List<&2, Nat>, +w: Bs(), +valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, +h: Sl.Good(l, So.Funs(c)), +lb: Wo.Labs(So.Funs(c), Wo.Nums(l)), +e: {w == M.Mod.bytes(Sl.Linked.mod(l)) : Bs()}, +n: Nat, +as: List<&2, Bs()>) ->
  &f: Nat -> @+i: Bs() -> @+m: Word(Nms.n64()) -> @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> @known: {Ls.End.is_known(Rup.Source.run(~Tune.layout(), n, c, i, as, m, gs)) == True{} : Bool} ->
  When(Rup.Source.run(~Tune.layout(), n, c, i, as, m, gs), a, cs, Wm.Wasm.run_session(f, w, i, as, Wm.Wasm.Engine{m, gs, a, cs, x})):
  +b = Se.Total(as, Tu.Cost(n, So.Funs(c), Wo.Nums(l)))
  (b, i => m => gs => a => cs => x => known =>
    (%Equal.sym(Bs(), w, M.Mod.bytes(Sl.Linked.mod(l)), e) : When(Rup.Source.run(~Tune.layout(), n, c, i, as, m, gs), a, cs, Wm.Wasm.run_session(b, _, i, as, Wm.Wasm.Engine{m, gs, a, cs, x}));
     when(Rup.Source.run(~Tune.layout(), n, c, i, as, m, gs), n, b, a, cs, Wm.Wasm.run_session(b, M.Mod.bytes(Sl.Linked.mod(l)), i, as, Wm.Wasm.Engine{m, gs, a, cs, x}), known, source(l, c, ds, valid, h, lb, n, b, i, as, m, gs, a, cs, x))
     : When(Rup.Source.run(~Tune.layout(), n, c, i, as, m, gs), a, cs, Wm.Wasm.run_session(b, w, i, as, Wm.Wasm.Engine{m, gs, a, cs, x}))))

# a_session_ends_when_its_program_does
def ends_when(+c: Rup.Source, +ds: List<&2, Nat>, +w: Bs(), +valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}, o: So.Of(c, w), +n: Nat, +as: List<&2, Bs()>) ->
  &f: Nat -> @+i: Bs() -> @+m: Word(Nms.n64()) -> @+gs: List<&2, Bool> -> @+a: Bool -> @+cs: List<&2, Nat> -> @+x: List<&2, Bool> -> @known: {Ls.End.is_known(Rup.Source.run(~Tune.layout(), n, c, i, as, m, gs)) == True{} : Bool} ->
  {Wm.Wasm.run_session(f, w, i, as, Wm.Wasm.Engine{m, gs, a, cs, x}) == Ls.End.session(Rup.Source.run(~Tune.layout(), n, c, i, as, m, gs)) : Oc.Outcome} |
    ({a == False{} : Bool} & {Wm.Wasm.run_session(f, w, i, as, Wm.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.refused{} : Oc.Outcome}) |
    ({Wm.Wasm.holds(cs, Pg.Program.frames()) == False{} : Bool} & {Wm.Wasm.run_session(f, w, i, as, Wm.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.out_of_stack{} : Oc.Outcome}):
  (+l, p) = o
  (h, q) = p
  (lb, e) = q
  when.source(l, c, ds, w, valid, h, lb, e, n, as)
