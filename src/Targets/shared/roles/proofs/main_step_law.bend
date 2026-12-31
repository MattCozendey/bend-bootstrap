# roles: Main.step.law of steps.bend
# ==================================
#
# A step of a main, for both targets. What is open is a premise (Wasm.Open, Spirv.Open): the law of a call of the program, and Turns.live, the fact of the source
# program that an offer needs. bk: the steps of the first, ct: those of a cut.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Shared/proofs/kit.bend as K
import ../../target.bend as T
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Tus
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./talk_held.bend as Th
import ../main.bend as Ma
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./state.bend as Sa
import ./steps.bend as Sp
import ./next_later.bend as Nl
import ./main_wrap.bend as Wr
import ./offer_right.bend as Or
import ./done_law.bend as Dn
import ./main_end_spec.bend as Me
import ./main_far.bend as Fa
import ./main_paid.bend as Pd
import ./main_pulse.bend as Pu
import ./main_chain.bend as Ch
import ./main_step.bend as Mt
import ./ends_law.bend as El
import ./cut_step.bend as Cs
import ./cut_done.bend as Cd
import ./enter_main.bend as Em
import ./run_safe.bend as Rs
import ./never_live.bend as Nv
import ./kinds_live.bend as Kl

# One bound for all stretches
# ---------------------------

def Big(~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat) -> Sa.Role -> Nat:
  +r => Nat.add(bk(r), Nat.add(ct(r), Nat.add(Wr.Act.count(r), Nat.add(Wr.Join.count(r), Or.Offer.count(r)))))

def in.one(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat) -> Gc.Le(a, Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(d, e))))):
  K.le.add(a, Nat.add(b, Nat.add(c, Nat.add(d, e))))

def in.two(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat) -> Gc.Le(b, Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(d, e))))):
  L.lin([a, b, c, d, e], L.V{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{4n}}}}}, [], Unit{}, {==})

def in.three(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat) -> Gc.Le(c, Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(d, e))))):
  L.lin([a, b, c, d, e], L.V{2n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{4n}}}}}, [], Unit{}, {==})

def in.four(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat) -> Gc.Le(d, Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(d, e))))):
  L.lin([a, b, c, d, e], L.V{3n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{4n}}}}}, [], Unit{}, {==})

def in.five(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat) -> Gc.Le(e, Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(d, e))))):
  L.lin([a, b, c, d, e], L.V{4n}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{4n}}}}}, [], Unit{}, {==})

def offers.up(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, +up: Gc.Le(b, c), h: Sp.Main.offers(names, r, run, t, a, b, n, e)) -> Sp.Main.offers(names, r, run, t, a, c, n, e):
  (+p, (+d, (+f, (+rs, (+path, (+j, (+o, (+ls, (+g, (+m, (+k, (+ee, (+len, (+fu, more)))))))))))))) = h
  (p, (d, (f, (rs, (path, (j, (o, (ls, (g, (m, (k, (ee, (len, (Nl.fuel(b, c, 0n, n, m, up, fu), more))))))))))))))

def both.up(+names: B.Names, +r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +b: Nat, +c: Nat, +n: Nat, +e: Nt.Res, +up: Gc.Le(b, c), h: Either<Sp.Main.next(names, r, run, t, a, b, n, e), Sp.Main.offers(names, r, run, t, a, b, n, e)>) -> Either<Sp.Main.next(names, r, run, t, a, c, n, e), Sp.Main.offers(names, r, run, t, a, c, n, e)>:
  match h:
    case Inl{x}: Inl{Nl.later(names, r, run, t, a, b, c, 0n, n, e, up, x)}
    case Inr{x}: Inr{offers.up(names, r, run, t, a, b, c, n, e, up, x)}

# The laws with that bound
# ------------------------

def block(~memory: Rt.Layout, ~limits: Cfg.Limits, ~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, law_: Sp.Main.block.law(~memory, ~limits, ~bk)) -> Sp.Main.block.law(~memory, ~limits, ~Big(~bk, ~ct)):
  +src => +max => +names => +r => +run => of => +t => +p => +c => +rs => +own => +o => +ws => +h => runs => mr => +n =>
    both.up(names, r, run, t, Sp.Runs.far(p, c, rs), bk(r), Big(~bk, ~ct)(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r)), in.one(bk(r), ct(r), Wr.Act.count(r), Wr.Join.count(r), Or.Offer.count(r)), law_(src)(max)(names)(r)(run)(of)(t)(p)(c)(rs)(own)(o)(ws)(h)(runs)(mr)(n))

def cut(~memory: Rt.Layout, ~limits: Cfg.Limits, ~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, law_: Sp.Cut.law(~memory, ~limits, ~ct)) -> Sp.Cut.law(~memory, ~limits, ~Big(~bk, ~ct)):
  +src => +max => +names => +r => +run => of => +t => +p => +v => +y => +f => +j => +rs => +o => +ws => +h => runs => mr => +n =>
    Nl.later(names, r, run, t, Sp.Cuts.far(p), ct(r), Big(~bk, ~ct)(r), 0n, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r)), in.two(bk(r), ct(r), Wr.Act.count(r), Wr.Join.count(r), Or.Offer.count(r)), law_(src)(max)(names)(r)(run)(of)(t)(p)(v)(y)(f)(j)(rs)(o)(ws)(h)(runs)(mr)(n))

def act(~memory: Rt.Layout, ~limits: Cfg.Limits, ~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, law_: Sp.Act.law(~memory, ~limits, ~(r => Wr.Act.count(r)))) -> Sp.Act.law(~memory, ~limits, ~Big(~bk, ~ct)):
  +src => +max => +names => +r => +run => of => +t => +p => +s => +rs => +i => +h => +k => acts => mr => +n =>
    Nl.later(names, r, run, t, Sp.Rests.far(p, s), Wr.Act.count(r), Big(~bk, ~ct)(r), 0n, n, Sp.Role.call(r, b => Ma.Code.act(b), n, Nil{}, k), in.three(bk(r), ct(r), Wr.Act.count(r), Wr.Join.count(r), Or.Offer.count(r)), law_(src)(max)(names)(r)(run)(of)(t)(p)(s)(rs)(i)(h)(k)(acts)(mr)(n))

def join(~memory: Rt.Layout, ~limits: Cfg.Limits, ~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, law_: Sp.Join.law(~memory, ~limits, ~(r => Wr.Join.count(r)))) -> Sp.Join.law(~memory, ~limits, ~Big(~bk, ~ct)):
  +src => +max => +names => +r => +run => of => +t => +p => +v => +f => +j => +rs => +o => +ws => +h => runs => mr => +n =>
    Nl.later(names, r, run, t, Sp.Runs.far(p, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}), Wr.Join.count(r), Big(~bk, ~ct)(r), 0n, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r)), in.four(bk(r), ct(r), Wr.Act.count(r), Wr.Join.count(r), Or.Offer.count(r)), law_(src)(max)(names)(r)(run)(of)(t)(p)(v)(f)(j)(rs)(o)(ws)(h)(runs)(mr)(n))

def offer(~memory: Rt.Layout, ~limits: Cfg.Limits, ~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, law_: Sp.Offer.law(~memory, ~limits, ~(r => Or.Offer.count(r)))) -> Sp.Offer.law(~memory, ~limits, ~Big(~bk, ~ct)):
  +src => +max => +names => +r => +run => of => +t => +p => +d => +f => +rs => +path => +j => +o => +ls => +h => +k => +len => at => mr => +n =>
    Nl.later(names, r, run, t, Sp.Offers.far(p), Or.Offer.count(r), Big(~bk, ~ct)(r), 0n, n, Sp.Offer.run(run, r, k, n, ls, h), in.five(bk(r), ct(r), Wr.Act.count(r), Wr.Join.count(r), Or.Offer.count(r)), law_(src)(max)(names)(r)(run)(of)(t)(p)(d)(f)(rs)(path)(j)(o)(ls)(h)(k)(len)(at)(mr)(n))

# the laws of a stretch, with that bound
def laws(~memory: Rt.Layout, ~limits: Cfg.Limits, ~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, b: Sp.Main.block.law(~memory, ~limits, ~bk), c: Sp.Cut.law(~memory, ~limits, ~ct), o: Sp.Offer.law(~memory, ~limits, ~(r => Or.Offer.count(r))),
  j: Sp.Join.law(~memory, ~limits, ~(r => Wr.Join.count(r))), d: Sp.Done.law(~memory, ~limits)) -> Ch.Laws(~memory, ~limits, ~Big(~bk, ~ct)):
  (block(~memory, ~limits, ~bk, ~ct, b), (cut(~memory, ~limits, ~bk, ~ct, c), (offer(~memory, ~limits, ~bk, ~ct, o), (join(~memory, ~limits, ~bk, ~ct, j), d))))

def Most(r: Sa.Role) -> Nat:
  Pu.Most(Me.Role.max(r))

# THE STEPS OF A MAIN for a row of long bytes, when each turn of the run ends in z steps of Flow
def Steps(~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat) -> Sa.Role -> Ro.Run -> Nat -> Nat -> Nat:
  Pd.Steps(~Mt.Row(~(r => Em.Steps(r))), ~Big(~bk, ~ct))

# In the memory of the WASM target
# ----------------------------

# WHAT IS OPEN, n times, since a function can be used only once
def Wasm.Open(~bk: Sa.Role -> Nat, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: (Sp.Main.block.law(~Tune.layout(), ~Tune.limits(), ~bk) & Nv.Turns.live(~Tune.limits(), True{}) & Nv.Turns.live(~Tune.limits(), False{}) & Nv.Turns.live(~Tune.limits(), True{})) & Wasm.Open(~bk, m)

def Wasm.many(~bk: Sa.Role -> Nat, n: Nat, o: Wasm.Open(~bk, n)) -> Ch.Many(~Tune.layout(), ~Tune.limits(), ~Big(~bk, ~(r => Cs.Big(r))), n):
  match n o:
    case 0n _: Unit{}
    case 1n+(+m) Tuple{Tuple{b, Tuple{x, Tuple{y, z}}}, more}: (laws(~Tune.layout(), ~Tune.limits(), ~bk, ~(r => Cs.Big(r)), b, Cd.wasm(), Or.wasm(Kl.wasm.kinds(x, y, z), Rs.wasm()), Wr.join.wasm(), Dn.done.wasm()), Wasm.many(~bk, m, more))

def Wasm.paid(~bk: Sa.Role -> Nat, open: (@+m: Nat -> Wasm.Open(~bk, m)),
  +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State, before: Sp.Main.before(~Tune.layout(), r, run, t, p, s, rs, st), mr: Th.Mines.right(run, Sa.Rows.mines(rs)),
  +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, True{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(run, cl), +due: Ro.Due, +f: Nat,
  h: Hp.Ex(Maybe<&2, Nat>, y => Gc.And(Fa.Known(y, run), Gc.And(Pd.Enough(~Mt.Row(~(x => Em.Steps(x))), ~Big(~bk, ~(r => Cs.Big(r))), y, due, r, run, Ro.size(Ro.Says.bytes(ss)), f), Pd.Fits(due, Most(r)))))) ->
  Pu.Right(~Tune.layout(), names, r, run, u, Sp.Rests.far(p, s), due, Mt.Prog(~Tune.layout(), src), st, Nt.Program.turn(f, Mt.Prog(~Tune.layout(), src), Ro.Says.bytes(ss), st)):
  match h:
    case Tuple{+y, Tuple{+kn, Tuple{+enough, +fits}}}:
      Mt.step(~Tune.layout(), ~Tune.limits(), ~Big(~bk, ~(r => Cs.Big(r))), ~(x => Em.Steps(x)), Em.wasm(), act(~Tune.layout(), ~Tune.limits(), ~bk, ~(r => Cs.Big(r)), Wr.act.wasm()), +m => Wasm.many(~bk, m, open(m)), Rs.wasm(), src, max, names, r, run, of, t, u, p, s, rs, st, before, mr, ss, cl, hear, hold, due, y, kn, f, enough, fits)

def Wasm.turns() -> Pd.Turns.law(~Tune.limits(), ~El.bound(~Tune.limits())):
  +q => +p => +i => +rs => +good => +ns => +tr => +gives => El.run(~Tune.limits(), q, p, i, rs, good, ns, tr, gives)

# FACT: Main.step.law, from what is open
def Wasm.step.law(~bk: Sa.Role -> Nat, open: (@+m: Nat -> Wasm.Open(~bk, m))) -> Sp.Main.step.law(~Tune.layout(), ~Tune.limits(), ~El.bound(~Tune.limits()), ~Steps(~bk, ~(r => Cs.Big(r))), ~Most):
  +src => +max => +names => +r => +run => +of => +t => +p => +s => +rs => +st => before => mr => +ss => +u => +cl => +hear => hold => +due => +f => paid =>
    Wasm.paid(~bk, open, src, max, names, r, run, of, t, u, p, s, rs, st, before, mr, ss, cl, hear, hold, due, f, Pd.paid(~El.bound(~Tune.limits()), ~Mt.Row(~(x => Em.Steps(x))), ~Big(~bk, ~(r => Cs.Big(r))), ~Most, Wasm.turns(), due, r, run, Ro.size(Ro.Says.bytes(ss)), f, paid))

# written out: the solver takes no template that nothing uses. Here with one step for each stretch
def wasm(open: (@+m: Nat -> Wasm.Open(~Sp.One, m))) -> Sp.Main.step.law(~Tune.layout(), ~Tune.limits(), ~El.bound(~Tune.limits()), ~Steps(~Sp.One, ~(r => Cs.Big(r))), ~Most):
  Wasm.step.law(~Sp.One, open)

# In the memory of the SPIR-V target
# ------------------------------

# WHAT IS OPEN, n times, since a function can be used only once
def Spirv.Open(~bk: Sa.Role -> Nat, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: (Sp.Main.block.law(~Tus.layout(), ~Tus.limits(), ~bk) & Nv.Turns.live(~Tus.limits(), True{}) & Nv.Turns.live(~Tus.limits(), False{}) & Nv.Turns.live(~Tus.limits(), True{})) & Spirv.Open(~bk, m)

def Spirv.many(~bk: Sa.Role -> Nat, n: Nat, o: Spirv.Open(~bk, n)) -> Ch.Many(~Tus.layout(), ~Tus.limits(), ~Big(~bk, ~(r => Cs.Big(r))), n):
  match n o:
    case 0n _: Unit{}
    case 1n+(+m) Tuple{Tuple{b, Tuple{x, Tuple{y, z}}}, more}: (laws(~Tus.layout(), ~Tus.limits(), ~bk, ~(r => Cs.Big(r)), b, Cd.spirv(), Or.spirv(Kl.spirv.kinds(x, y, z), Rs.spirv()), Wr.join.spirv(), Dn.done.spirv()), Spirv.many(~bk, m, more))

def Spirv.paid(~bk: Sa.Role -> Nat, open: (@+m: Nat -> Spirv.Open(~bk, m)),
  +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~Tus.layout(), ~Tus.limits(), src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State, before: Sp.Main.before(~Tus.layout(), r, run, t, p, s, rs, st), mr: Th.Mines.right(run, Sa.Rows.mines(rs)),
  +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, True{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(run, cl), +due: Ro.Due, +f: Nat,
  h: Hp.Ex(Maybe<&2, Nat>, y => Gc.And(Fa.Known(y, run), Gc.And(Pd.Enough(~Mt.Row(~(x => Em.Steps(x))), ~Big(~bk, ~(r => Cs.Big(r))), y, due, r, run, Ro.size(Ro.Says.bytes(ss)), f), Pd.Fits(due, Most(r)))))) ->
  Pu.Right(~Tus.layout(), names, r, run, u, Sp.Rests.far(p, s), due, Mt.Prog(~Tus.layout(), src), st, Nt.Program.turn(f, Mt.Prog(~Tus.layout(), src), Ro.Says.bytes(ss), st)):
  match h:
    case Tuple{+y, Tuple{+kn, Tuple{+enough, +fits}}}:
      Mt.step(~Tus.layout(), ~Tus.limits(), ~Big(~bk, ~(r => Cs.Big(r))), ~(x => Em.Steps(x)), Em.spirv(), act(~Tus.layout(), ~Tus.limits(), ~bk, ~(r => Cs.Big(r)), Wr.act.spirv()), +m => Spirv.many(~bk, m, open(m)), Rs.spirv(), src, max, names, r, run, of, t, u, p, s, rs, st, before, mr, ss, cl, hear, hold, due, y, kn, f, enough, fits)

def Spirv.turns() -> Pd.Turns.law(~Tus.limits(), ~El.bound(~Tus.limits())):
  +q => +p => +i => +rs => +good => +ns => +tr => +gives => El.run(~Tus.limits(), q, p, i, rs, good, ns, tr, gives)

# FACT: Main.step.law, from what is open
def Spirv.step.law(~bk: Sa.Role -> Nat, open: (@+m: Nat -> Spirv.Open(~bk, m))) -> Sp.Main.step.law(~Tus.layout(), ~Tus.limits(), ~El.bound(~Tus.limits()), ~Steps(~bk, ~(r => Cs.Big(r))), ~Most):
  +src => +max => +names => +r => +run => +of => +t => +p => +s => +rs => +st => before => mr => +ss => +u => +cl => +hear => hold => +due => +f => paid =>
    Spirv.paid(~bk, open, src, max, names, r, run, of, t, u, p, s, rs, st, before, mr, ss, cl, hear, hold, due, f, Pd.paid.spirv(~El.bound(~Tus.limits()), ~Mt.Row(~(x => Em.Steps(x))), ~Big(~bk, ~(r => Cs.Big(r))), ~Most, Spirv.turns(), due, r, run, Ro.size(Ro.Says.bytes(ss)), f, paid))

# written out: the solver takes no template that nothing uses. Here with one step for each stretch
def spirv(open: (@+m: Nat -> Spirv.Open(~Sp.One, m))) -> Sp.Main.step.law(~Tus.layout(), ~Tus.limits(), ~El.bound(~Tus.limits()), ~Steps(~Sp.One, ~(r => Cs.Big(r))), ~Most):
  Spirv.step.law(~Sp.One, open)
