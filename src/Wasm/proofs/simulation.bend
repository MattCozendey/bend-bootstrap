import Base
import ../shared/shared/syntax.bend as Sx
import ../shared/decode.bend as Dc
import ../shared/valid.bend as Vd
import ../impl.bend as Wa
import ../i32/impl.bend as Old
import ../spec.bend as WS
import ./down.bend as Dn
import ./run_rel.bend as R
import ./run_host.bend as H
import ./run_inst.bend as In
import ./run_bridge.bend as Br
import ./valid_sim.bend as Vs
import ./run_nat.bend as Nt
import ./decode_module.bend as Dm
import ./decode_len.bend as Dl
import ./run_write.bend as Wr

# Simulation
# ==========
#
# The claim simulation of spec.bend, from the facts that it rests on: the
# decoders (D) and the validators (V) agree on the old model's subset
# (Dn.module), a module that Dn.module takes is in the subset of the run
# (B), and the three facts of numbers of run_inst.bend.

# The facts
# ---------

# (D) a module that the old model decodes, the model decodes to a module of
# the old one
def D.T() -> Type:
  @w: List<&2, Word(8n)> -> @o: Old.Wasm.Module -> @h: {Old.Wasm.decode.module(w) == Some{o} : Maybe<&2, Old.Wasm.Module>} ->
  {Maybe.bind(&2, Sx.Wasm.Module, Old.Wasm.Module, Dc.Wasm.decode.module(w), m => Dn.module(m)) == Some{o} : Maybe<&2, Old.Wasm.Module>}

# (V) a module whose old module is valid is valid
def V.T() -> Type:
  @n: Sx.Wasm.Module -> @o: Old.Wasm.Module -> @h: {Dn.module(n) == Some{o} : Maybe<&2, Old.Wasm.Module>} ->
  @hv: {Old.Wasm.valid.module(o) == True{} : Bool} -> {Vd.Wasm.valid.module(n) == True{} : Bool}

# (B) a module of an old module is in the subset of the run, and the old
# module is its old module
def B.T() -> Type:
  @n: Sx.Wasm.Module -> @o: Old.Wasm.Module -> @h: {Dn.module(n) == Some{o} : Maybe<&2, Old.Wasm.Module>} ->
  R.Both({H.old.module(n) == o : Old.Wasm.Module}, In.ok.module(n))

# The glue
# --------

def has(-A: Data, m: Maybe<&2, A>) -> Data:
  match m:
    case None{}:
      Empty
    case Some{_}:
      Unit

def none.some(-A: Data, +x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  %Equal.sym(Maybe<&2, A>, None{}, Some{x}, h) : has(A, _)
  Unit{}

def g.acc(
  +f: Nat, +i: List<&2, Word(8n)>, +n: Sx.Wasm.Module, +pages: Word(64n), +grows: List<&2, Bool>, a: Bool, +cs: List<&2, Nat>, +bits: List<&2, Bool>,
  hn: In.ok.module(n), +ho: {Old.Wasm.valid.module(H.old.module(n)) == True{} : Bool},
  nu: {Old.Wasm.run.made(f, Old.Wasm.instantiate.accepted(a, H.old.module(n), WS.Sim.pages(pages), grows, cs), i) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome},
  hl: In.ok.len(H.old.module(n)), mle: In.mem.le.T(), mlim: In.mem.lim.T(), dw: In.data.write.T()
) -> {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.accepted(a, f, n, pages, grows, cs, bits), i) ==
    WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.accepted(a, H.old.module(n), WS.Sim.pages(pages), grows, cs), i)) : Wa.Wasm.Outcome}:
  match a:
    case False{}:
      {==}
    case True{}:
      In.acc.sim(f, i, n, pages, grows, cs, bits, hn, ho, nu, hl, mle, mlim, dw)

def g.eng(
  +f: Nat, +i: List<&2, Word(8n)>, +n: Sx.Wasm.Module, e: Wa.Wasm.Engine,
  hn: In.ok.module(n), +ho: {Old.Wasm.valid.module(H.old.module(n)) == True{} : Bool},
  nu: {Old.Wasm.run.made(f, Old.Wasm.instantiate.valid(True{}, H.old.module(n), WS.Sim.engine(e)), i) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome},
  hl: In.ok.len(H.old.module(n)), mle: In.mem.le.T(), mlim: In.mem.lim.T(), dw: In.data.write.T()
) -> {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.valid(True{}, f, n, e), i) ==
    WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.valid(True{}, H.old.module(n), WS.Sim.engine(e)), i)) : Wa.Wasm.Outcome}:
  match e:
    case Wa.Wasm.Engine{+pages, grows, a, cs, bits}:
      g.acc(f, i, n, pages, grows, a, cs, bits, hn, ho, nu, hl, mle, mlim, dw)

def g.valid(
  vo: Bool, +f: Nat, +i: List<&2, Word(8n)>, +n: Sx.Wasm.Module, +e: Wa.Wasm.Engine,
  +evo: {Old.Wasm.valid.module(H.old.module(n)) == vo : Bool},
  hvn: @h: {Old.Wasm.valid.module(H.old.module(n)) == True{} : Bool} -> {Vd.Wasm.valid.module(n) == True{} : Bool},
  hn: In.ok.module(n),
  nu: {Old.Wasm.run.made(f, Old.Wasm.instantiate.valid(vo, H.old.module(n), WS.Sim.engine(e)), i) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome},
  hl: In.ok.len(H.old.module(n)), mle: In.mem.le.T(), mlim: In.mem.lim.T(), dw: In.data.write.T()
) -> {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.valid(Vd.Wasm.valid.module(n), f, n, e), i) ==
    WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.valid(vo, H.old.module(n), WS.Sim.engine(e)), i)) : Wa.Wasm.Outcome}:
  match vo:
    case False{}:
      Empty.absurd({Wa.Wasm.run.made(f, Wa.Wasm.instantiate.valid(Vd.Wasm.valid.module(n), f, n, e), i) ==
        WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.valid(False{}, H.old.module(n), WS.Sim.engine(e)), i)) : Wa.Wasm.Outcome}, nu({==}))
    case True{}:
      %Equal.sym(Bool, Vd.Wasm.valid.module(n), True{}, hvn(evo)) :
        {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.valid(_, f, n, e), i) ==
          WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.valid(True{}, H.old.module(n), WS.Sim.engine(e)), i)) : Wa.Wasm.Outcome}
      g.eng(f, i, n, e, hn, evo, nu, hl, mle, mlim, dw)

def g.bridge(
  +f: Nat, +i: List<&2, Word(8n)>, +n: Sx.Wasm.Module, +o: Old.Wasm.Module, +e: Wa.Wasm.Engine,
  bb: R.Both({H.old.module(n) == o : Old.Wasm.Module}, In.ok.module(n)),
  hvn: @h: {Old.Wasm.valid.module(o) == True{} : Bool} -> {Vd.Wasm.valid.module(n) == True{} : Bool},
  nu: {Old.Wasm.run.made(f, Old.Wasm.instantiate.decoded(Some{o}, WS.Sim.engine(e)), i) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome},
  hl: In.ok.len(o), mle: In.mem.le.T(), mlim: In.mem.lim.T(), dw: In.data.write.T()
) -> {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.decoded(f, Some{n}, e), i) ==
    WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.decoded(Some{o}, WS.Sim.engine(e)), i)) : Wa.Wasm.Outcome}:
  (+eon, hn) = bb
  +on = H.old.module(n)
  %eon : {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.decoded(f, Some{n}, e), i) ==
    WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.decoded(Some{_}, WS.Sim.engine(e)), i)) : Wa.Wasm.Outcome}
  g.valid(Old.Wasm.valid.module(on), f, i, n, e, {==},
    h => hvn((%eon : {Old.Wasm.valid.module(_) == True{} : Bool}
      h)),
    hn,
    (%Equal.sym(Old.Wasm.Module, on, o, eon) :
       {Old.Wasm.run.made(f, Old.Wasm.instantiate.decoded(Some{_}, WS.Sim.engine(e)), i) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome}
     nu),
    (%Equal.sym(Old.Wasm.Module, on, o, eon) : In.ok.len(_)
     hl),
    mle, mlim, dw)

def g.dec(
  nd: Maybe<&2, Sx.Wasm.Module>, +f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: Wa.Wasm.Engine, +o: Old.Wasm.Module,
  +en: {Dc.Wasm.decode.module(w) == nd : Maybe<&2, Sx.Wasm.Module>},
  d: {Maybe.bind(&2, Sx.Wasm.Module, Old.Wasm.Module, Dc.Wasm.decode.module(w), m => Dn.module(m)) == Some{o} : Maybe<&2, Old.Wasm.Module>},
  nu: {Old.Wasm.run.made(f, Old.Wasm.instantiate.decoded(Some{o}, WS.Sim.engine(e)), i) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome},
  hl: In.ok.len(o), V: V.T(), B: B.T(), mle: In.mem.le.T(), mlim: In.mem.lim.T(), dw: In.data.write.T()
) -> {Wa.Wasm.run.made(f, Wa.Wasm.instantiate.decoded(f, nd, e), i) ==
    WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.decoded(Some{o}, WS.Sim.engine(e)), i)) : Wa.Wasm.Outcome}:
  match nd:
    case None{}:
      Empty.absurd({Wa.Wasm.run.made(f, Wa.Wasm.instantiate.decoded(f, None{}, e), i) ==
        WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.decoded(Some{o}, WS.Sim.engine(e)), i)) : Wa.Wasm.Outcome},
        none.some(Old.Wasm.Module, o,
          (%en : {Maybe.bind(&2, Sx.Wasm.Module, Old.Wasm.Module, _, m => Dn.module(m)) == Some{o} : Maybe<&2, Old.Wasm.Module>}
           d)))
    case Some{+n}:
      +dn : {Dn.module(n) == Some{o} : Maybe<&2, Old.Wasm.Module>} =
        (%en : {Maybe.bind(&2, Sx.Wasm.Module, Old.Wasm.Module, _, m => Dn.module(m)) == Some{o} : Maybe<&2, Old.Wasm.Module>}
         d)
      g.bridge(f, i, n, o, e, B(n, o, dn), hv => V(n, o, dn, hv), nu, hl, mle, mlim, dw)

def g.old(
  od: Maybe<&2, Old.Wasm.Module>, +f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: Wa.Wasm.Engine,
  +eo: {Old.Wasm.decode.module(w) == od : Maybe<&2, Old.Wasm.Module>},
  ok: {Old.Wasm.run(f, w, i, WS.Sim.engine(e)) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome},
  D: D.T(), V: V.T(), B: B.T(), mle: In.mem.le.T(), mlim: In.mem.lim.T(), dw: In.data.write.T()
) -> {Wa.Wasm.run(f, w, i, e) == WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.decoded(od, WS.Sim.engine(e)), i)) : Wa.Wasm.Outcome}:
  match od:
    case None{}:
      Empty.absurd({Wa.Wasm.run(f, w, i, e) == WS.Sim.outcome(Old.Wasm.run.made(f, Old.Wasm.instantiate.decoded(None{}, WS.Sim.engine(e)), i)) : Wa.Wasm.Outcome},
        ok((%Equal.sym(Maybe<&2, Old.Wasm.Module>, Old.Wasm.decode.module(w), None{}, eo) :
              {Old.Wasm.run.made(f, Old.Wasm.instantiate.decoded(_, WS.Sim.engine(e)), i) == Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome}
            {==})))
    case Some{+o}:
      g.dec(Dc.Wasm.decode.module(w), f, w, i, e, o, {==}, D(w, o, eo),
        (%eo : {Old.Wasm.run.made(f, Old.Wasm.instantiate.decoded(_, WS.Sim.engine(e)), i) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome}
         ok),
        Dl.len(w, o, eo), V, B, mle, mlim, dw)

# simulation, from its facts
def simulation.of(
  +f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: Wa.Wasm.Engine,
  ok: {Old.Wasm.run(f, w, i, WS.Sim.engine(e)) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome},
  D: D.T(), V: V.T(), B: B.T(), mle: In.mem.le.T(), mlim: In.mem.lim.T(), dw: In.data.write.T()
) -> {Wa.Wasm.run(f, w, i, e) == WS.Sim.outcome(Old.Wasm.run(f, w, i, WS.Sim.engine(e))) : Wa.Wasm.Outcome}:
  g.old(Old.Wasm.decode.module(w), f, w, i, e, {==}, ok, D, V, B, mle, mlim, dw)

# simulation, from (D) and the three facts of numbers: (V) is valid_sim.bend's
# valid_module, (B) run_bridge.bend's module.inv
def simulation.with(
  +f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: Wa.Wasm.Engine,
  ok: {Old.Wasm.run(f, w, i, WS.Sim.engine(e)) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome},
  D: D.T(), mle: In.mem.le.T(), mlim: In.mem.lim.T(), dw: In.data.write.T()
) -> {Wa.Wasm.run(f, w, i, e) == WS.Sim.outcome(Old.Wasm.run(f, w, i, WS.Sim.engine(e))) : Wa.Wasm.Outcome}:
  simulation.of(f, w, i, e, ok, D, n => o => h => hv => Vs.valid_module(n, o, h, hv), n => o => h => Br.module.inv(n, o, h), mle, mlim, dw)

# simulation, from (D) and the data segment's write: the facts of the
# memory's size and limit are run_nat.bend's
def simulation.from(
  +f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: Wa.Wasm.Engine,
  ok: {Old.Wasm.run(f, w, i, WS.Sim.engine(e)) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome},
  D: D.T(), dw: In.data.write.T()
) -> {Wa.Wasm.run(f, w, i, e) == WS.Sim.outcome(Old.Wasm.run(f, w, i, WS.Sim.engine(e))) : Wa.Wasm.Outcome}:
  simulation.with(f, w, i, e, ok, D, min => p => h1 => h2 => Nt.mem.le(min, p, h1, h2), p => Nt.mem.lim(p), dw)

# simulation, from the data segment's write: (D) is decode_module.bend's decode
def simulation.dw(
  +f: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +e: Wa.Wasm.Engine,
  ok: {Old.Wasm.run(f, w, i, WS.Sim.engine(e)) != Old.Wasm.Outcome.unsupported{} : Old.Wasm.Outcome},
  dw: In.data.write.T()
) -> {Wa.Wasm.run(f, w, i, e) == WS.Sim.outcome(Old.Wasm.run(f, w, i, WS.Sim.engine(e))) : Wa.Wasm.Outcome}:
  simulation.from(f, w, i, e, ok, w2 => o => h => Dm.decode(w2, o, h), dw)

# CLAIM simulation (spec.bend): the data segment's write is run_write.bend's
def WS.simulation(f, w, i, e, ok):
  simulation.dw(f, w, i, e, ok, min => k => bs => lim => gs => h1 => h2 => n => hn => Wr.data.write(min, k, bs, lim, gs, h1, h2, n, hn))
