# Link: the two laws of sessions
# ==============================
#
# module: on any engine, a session of the module of a linked program ends as the program does.
# only, when: what the two laws of ../spec.bend say of it.

import Base
import ../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Wasm/shared/exec.bend as Ex
import ../../../Wasm/impl.bend as Wm
import ../../../Program/impl.bend as Pg
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Module/proof.bend as Mp
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/func.bend as F
import ../../shared/wasm/module.bend as M
import ../../shared/wasm/inst.bend as In
import ../../shared/wasm/grow.bend as Gw
import ../spec.bend as Ls
import ./nums.bend as Nu
import ./slots.bend as Sl
import ./world.bend as Wl
import ./does.bend as Do
import ./host.bend as Ho
import ./subset.bend as Su
import ./turn.bend as Tu
import ./session.bend as Se
import ./start.bend as St

def Bs() -> Data:
  List<&2, Word(8n)>

# The first turn
# --------------

# the run of the program of the functions of ps. l: whether the engine gives as many pages
# as the memory starts with
def Run(l: Bool, +k: Nat, +ps: List<&2, Nt.Part>, i: Bs(), as: List<&2, Bs()>, max: Nat, oks: List<&2, Bool>) -> Nt.End:
  Nt.Program.run.if(l, u => Nt.Program.turns(as, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Ls.Start.regs(), Rt.Start.pages()}, i, St.State(max, oks)), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Ls.Start.regs(), Rt.Start.pages()}))

# the session of the instance that the module m makes
def opened(+g: Nat, +m: M.Mod, +i: Bs(), +as: List<&2, Bs()>, +lim: Word(64n), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +a: U32, +r: U32, h: Ho.Host(In.Fx(m, lim, bits), a, r), +hf: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(32n, In.Mod.count(m)) == True{} : Bool}, +e: {In.Allows(lim, m) == True{} : Bool}) ->
  {Wm.Wasm.run_session(g, M.Mod.bytes(m), i, as, Wm.Wasm.Engine{lim, oks, True{}, cs, bits}) == Wm.Wasm.run_session.turn(as, Wm.Wasm.turn(g, Wm.Wasm.Instance{In.Fx(m, lim, bits), In.Start(m, oks, bits), cs}, i)) : Se.Out()}:
  +inst = {Wm.Wasm.Instance{In.Fx(m, lim, bits), In.Start(m, oks, bits), cs} : Wm.Wasm.Instance}
  +x = Wm.Wasm.run_session.turn(as, Wm.Wasm.turn(g, inst, i))
  %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate(g, M.Mod.bytes(m), Wm.Wasm.Engine{lim, oks, True{}, cs, bits}), Wm.Wasm.Made.instance{inst, 0n}, In.started(g, m, lim, oks, cs, bits, hf, hn, e)) : {Wm.Wasm.run_session.made(g, _, i, as) == x : Se.Out()}
  %Equal.sym(Bool, Wm.Wasm.run.is_host(inst), True{}, Ho.is_host(In.Fx(m, lim, bits), a, r, h, In.Start(m, oks, bits), cs)) : {Wm.Wasm.run_session.instance(_, Nat.sub(g, 0n), inst, i, as) == x : Se.Out()}
  %Equal.sym(Nat, Nat.sub(g, 0n), g, K.sub.zero(g)) : {Wm.Wasm.run_session.turn(as, Wm.Wasm.turn(_, inst, i)) == x : Se.Out()}
  {==}

def closed(+g: Nat, +m: M.Mod, +i: Bs(), +as: List<&2, Bs()>, +lim: Word(64n), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +hf: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(32n, In.Mod.count(m)) == True{} : Bool}, +e: {In.Allows(lim, m) == False{} : Bool}) ->
  {Wm.Wasm.run_session(g, M.Mod.bytes(m), i, as, Wm.Wasm.Engine{lim, oks, True{}, cs, bits}) == Wm.Wasm.SessionOutcome.out_of_memory{} : Se.Out()}:
  +en = {Wm.Wasm.Engine{lim, oks, True{}, cs, bits} : Wm.Wasm.Engine}
  %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate(g, M.Mod.bytes(m), en), Wm.Wasm.instantiate.valid(True{}, g, M.Mod.module(m), en), Su.looked(g, m, en, hf, hn)) : {Wm.Wasm.run_session.made(g, _, i, as) == Wm.Wasm.SessionOutcome.out_of_memory{} : Se.Out()}
  %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate.accepted(True{}, g, M.Mod.module(m), lim, oks, cs, bits), Wm.Wasm.Made.out_of_memory{}, Su.crowded(g, m, lim, oks, cs, bits, e)) : {Wm.Wasm.run_session.made(g, _, i, as) == Wm.Wasm.SessionOutcome.out_of_memory{} : Se.Out()}
  {==}

# the engine does not accept the module
def refused(+g: Nat, +m: M.Mod, +i: Bs(), +as: List<&2, Bs()>, +lim: Word(64n), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +hf: {In.Mod.fine(m) == True{} : Bool}, +hn: {N.fits(32n, In.Mod.count(m)) == True{} : Bool}) ->
  {Wm.Wasm.run_session(g, M.Mod.bytes(m), i, as, Wm.Wasm.Engine{lim, oks, False{}, cs, bits}) == Wm.Wasm.SessionOutcome.refused{} : Se.Out()}:
  +en = {Wm.Wasm.Engine{lim, oks, False{}, cs, bits} : Wm.Wasm.Engine}
  %Equal.sym(Wm.Wasm.Made, Wm.Wasm.instantiate(g, M.Mod.bytes(m), en), Wm.Wasm.instantiate.valid(True{}, g, M.Mod.module(m), en), Su.looked(g, m, en, hf, hn)) : {Wm.Wasm.run_session.made(g, _, i, as) == Wm.Wasm.SessionOutcome.refused{} : Se.Out()}
  {==}

# an engine that accepts the module. l: whether it gives the pages
def accepted(l: Bool, +k: Nat, +g: Nat, +i: Bs(), +as: List<&2, Bs()>, +ps: List<&2, Nt.Part>, +ds: List<&2, Nat>, +lim: Word(64n), +oks: List<&2, Bool>, +cs: Do.Asks(), +bits: List<&2, Bool>, +w: Nat, +gs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums,
  +h: Ho.Host(In.Fx(Mp.Mod(w, gs, a, r, ns), lim, bits), U32.from_nat(a), U32.from_nat(r)), +hf: {In.Mod.fine(Mp.Mod(w, gs, a, r, ns)) == True{} : Bool}, +hn: {N.fits(32n, In.Mod.count(Mp.Mod(w, gs, a, r, ns))) == True{} : Bool},
  +wo: Wl.World(Nt.Parts.funs(ps), In.Fx(Mp.Mod(w, gs, a, r, ns), lim, bits), In.Out(Mp.Mod(w, gs, a, r, ns), bits), n, Nt.Parts.funs(ps), ds), +el: {Nat.is_le(Rt.Start.pages(), Nat.min(Word.to_nat(64n, lim), 65536n)) == l : Bool},
  cal: Se.Many(1n+List.length(&2, Bs(), as), k, In.Fx(Mp.Mod(w, gs, a, r, ns), lim, bits), In.Out(Mp.Mod(w, gs, a, r, ns), bits), n, Nt.Parts.funs(ps), ds)) ->
  Se.Ended(Run(l, k, ps, i, as, Nat.min(Word.to_nat(64n, lim), 65536n), oks), k, g, Se.Total(as, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, Wm.Wasm.run_session(g, M.Mod.bytes(Mp.Mod(w, gs, a, r, ns)), i, as, Wm.Wasm.Engine{lim, oks, True{}, cs, bits})):
  match l:
    case False{}:
      +m = Mp.Mod(w, gs, a, r, ns)
      Inr{Inr{closed(g, m, i, as, lim, oks, cs, bits, hf, hn, Equal.trans(Bool, In.Allows(lim, m), Nat.is_le(Rt.Start.pages(), Nat.min(Word.to_nat(64n, lim), 65536n)), False{}, St.allows(w, gs, a, r, ns, lim), el))}}
    case True{}:
      +m = Mp.Mod(w, gs, a, r, ns)
      +max = Nat.min(Word.to_nat(64n, lim), 65536n)
      +fx = In.Fx(m, lim, bits)
      %Equal.sym(Se.Out(), Wm.Wasm.run_session(g, M.Mod.bytes(m), i, as, Wm.Wasm.Engine{lim, oks, True{}, cs, bits}), Wm.Wasm.run_session.turn(as, Wm.Wasm.turn(g, Wm.Wasm.Instance{fx, In.Start(m, oks, bits), cs}, i)),
        opened(g, m, i, as, lim, oks, cs, bits, U32.from_nat(a), U32.from_nat(r), h, hf, hn, Equal.trans(Bool, In.Allows(lim, m), Nat.is_le(Rt.Start.pages(), max), True{}, St.allows(w, gs, a, r, ns, lim), el))) :
        Se.Ended(Run(True{}, k, ps, i, as, max, oks), k, g, Se.Total(as, Tu.Cost(k, Nt.Parts.funs(ps), n)), cs, _)
      Se.session(k, g, i, as, ps, Ls.Start.regs(), Rt.Start.pages(), St.State(max, oks), fx, U32.from_nat(a), U32.from_nat(r), h, In.Out(m, bits), n, ds, wo, In.Gls.values(In.Mod.gs(m)), Mm.Wasm.Bytes.zero{}, cs, St.glob(w, gs, a, r, ns, lim, bits, n, max, oks, St.limit(lim), el), cal)

# The laws
# --------

def Not(+acc: Bool, -x: Se.Out()) -> Data:
  K.P2({acc == False{} : Bool}, {x == Wm.Wasm.SessionOutcome.refused{} : Se.Out()})

# the outcome x of the module on an engine that accepts it when acc is True
def Final(+e: Nt.End, +k: Nat, +g: Nat, +b: Nat, +acc: Bool, +cs: Do.Asks(), -x: Se.Out()) -> Data:
  Either<&2, &2, Not(acc, x), Se.Ended(e, k, g, b, cs, x)>

# the first law, with the same fuel for both
def Only(-e: Nt.End, -x: Se.Out()) -> Data:
  Either<&2, &2, {e == Nt.End.wrong{} : Nt.End}, Either<&2, &2, {x == Ls.End.session(e) : Se.Out()}, Either<&2, &2, {x == Wm.Wasm.SessionOutcome.not_done{} : Se.Out()}, Either<&2, &2, {x == Wm.Wasm.SessionOutcome.out_of_stack{} : Se.Out()}, {x == Wm.Wasm.SessionOutcome.refused{} : Se.Out()}>>>>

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
def When(-e: Nt.End, -acc: Bool, -cs: Do.Asks(), -x: Se.Out()) -> Data:
  Either<&2, &2, {x == Ls.End.session(e) : Se.Out()}, Either<&2, &2, Not(acc, x), Se.Refused(cs, x)>>

def not.less(-X: Data, +b: Nat, h: {Nat.is_lt(b, b) == True{} : Bool}) -> X:
  K.ff(X, Equal.trans(Bool, False{}, Nat.is_eq(b, b), True{}, Equal.sym(Bool, Nat.is_eq(b, b), False{}, K.lt.ne(b, b, h)), K.eq.refl(b)))

def when.known(-e: Nt.End, +b: Nat, -acc: Bool, -cs: Do.Asks(), -x: Se.Out(), h: Se.Known(e, b, b, cs, x)) -> When(e, acc, cs, x):
  match h:
    case Inl{z}:
      (_, l) = z
      not.less(When(e, acc, cs, x), b, l)
    case Inr{Inl{z}}:
      Inr{Inr{z}}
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
      Inr{Inl{z}}
    case Inr{z}:
      when.ended(e, k, b, acc, cs, x, kn, z)

def t2(+k: Nat, +ps: List<&2, Nt.Part>, +i: Bs(), +as: List<&2, Bs()>, +max: Nat, +oks: List<&2, Bool>) -> {Run(True{}, k, ps, i, as, max, oks) == Nt.Program.turns(as, Nt.Program.turn(k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Ls.Start.regs(), Rt.Start.pages()}, i, St.State(max, oks)), k, Nt.Program{ps, Rt.Rt.alloc(), Rt.Rt.run(), Ls.Start.regs(), Rt.Start.pages()}) : Nt.End}:
  {==}
