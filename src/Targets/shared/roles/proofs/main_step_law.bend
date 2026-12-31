# roles: Main.step.law of steps.bend
# ==================================
#
# A step of a main in the memory of the WASM target. Act.law, Join.law, Offer.law and Done.law are filled in. What is open is a premise: Open has the laws of a call of
# the program and of a cut, and the facts of the source program that an offer needs. bk, ct: the steps of the first two, en: those up to Rt.run.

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

def block(~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, law_: Sp.Main.block.law(~Tune.layout(), ~Tune.limits(), ~bk)) -> Sp.Main.block.law(~Tune.layout(), ~Tune.limits(), ~Big(~bk, ~ct)):
  +src => +max => +names => +r => +run => of => +t => +p => +c => +rs => +own => +o => +ws => +h => runs => mr => +n =>
    both.up(names, r, run, t, Sp.Runs.far(p, c, rs), bk(r), Big(~bk, ~ct)(r), n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r)), in.one(bk(r), ct(r), Wr.Act.count(r), Wr.Join.count(r), Or.Offer.count(r)), law_(src)(max)(names)(r)(run)(of)(t)(p)(c)(rs)(own)(o)(ws)(h)(runs)(mr)(n))

def cut(~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, law_: Sp.Cut.law(~Tune.layout(), ~Tune.limits(), ~ct)) -> Sp.Cut.law(~Tune.layout(), ~Tune.limits(), ~Big(~bk, ~ct)):
  +src => +max => +names => +r => +run => of => +t => +p => +v => +y => +f => +j => +rs => +o => +ws => +h => runs => mr => +n =>
    Nl.later(names, r, run, t, Sp.Cuts.far(p), ct(r), Big(~bk, ~ct)(r), 0n, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r)), in.two(bk(r), ct(r), Wr.Act.count(r), Wr.Join.count(r), Or.Offer.count(r)), law_(src)(max)(names)(r)(run)(of)(t)(p)(v)(y)(f)(j)(rs)(o)(ws)(h)(runs)(mr)(n))

def act(~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat) -> Sp.Act.law(~Tune.layout(), ~Tune.limits(), ~Big(~bk, ~ct)):
  +src => +max => +names => +r => +run => of => +t => +p => +s => +rs => +i => +h => +k => acts => mr => +n =>
    Nl.later(names, r, run, t, Sp.Rests.far(p, s), Wr.Act.count(r), Big(~bk, ~ct)(r), 0n, n, Sp.Role.call(r, b => Ma.Code.act(b), n, Nil{}, k), in.three(bk(r), ct(r), Wr.Act.count(r), Wr.Join.count(r), Or.Offer.count(r)), Wr.act.wasm()(src)(max)(names)(r)(run)(of)(t)(p)(s)(rs)(i)(h)(k)(acts)(mr)(n))

def join(~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat) -> Sp.Join.law(~Tune.layout(), ~Tune.limits(), ~Big(~bk, ~ct)):
  +src => +max => +names => +r => +run => of => +t => +p => +v => +f => +j => +rs => +o => +ws => +h => runs => mr => +n =>
    Nl.later(names, r, run, t, Sp.Runs.far(p, Sa.Now.give{v}, Con{Sa.Row{f, Some{j}}, rs}), Wr.Join.count(r), Big(~bk, ~ct)(r), 0n, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Me.Role.funs(r)), in.four(bk(r), ct(r), Wr.Act.count(r), Wr.Join.count(r), Or.Offer.count(r)), Wr.join.wasm()(src)(max)(names)(r)(run)(of)(t)(p)(v)(f)(j)(rs)(o)(ws)(h)(runs)(mr)(n))

def offer(~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, kinds: Sp.Kinds.law(~Tune.limits()), safe: Sp.Safe.law(~Tune.limits())) -> Sp.Offer.law(~Tune.layout(), ~Tune.limits(), ~Big(~bk, ~ct)):
  +src => +max => +names => +r => +run => of => +t => +p => +d => +f => +rs => +path => +j => +o => +ls => +h => +k => +len => at => mr => +n =>
    Nl.later(names, r, run, t, Sp.Offers.far(p), Or.Offer.count(r), Big(~bk, ~ct)(r), 0n, n, Sp.Offer.run(run, r, k, n, ls, h), in.five(bk(r), ct(r), Wr.Act.count(r), Wr.Join.count(r), Or.Offer.count(r)), Or.wasm(kinds, safe)(src)(max)(names)(r)(run)(of)(t)(p)(d)(f)(rs)(path)(j)(o)(ls)(h)(k)(len)(at)(mr)(n))

# WHAT IS OPEN, n times, since a function can be used only once
def Open(~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: (Sp.Main.block.law(~Tune.layout(), ~Tune.limits(), ~bk) & Sp.Cut.law(~Tune.layout(), ~Tune.limits(), ~ct) & Sp.Kinds.law(~Tune.limits()) & Sp.Safe.law(~Tune.limits())) & Open(~bk, ~ct, m)

def many(~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, n: Nat, o: Open(~bk, ~ct, n)) -> Ch.Many(~Tune.layout(), ~Tune.limits(), ~Big(~bk, ~ct), n):
  match n o:
    case 0n _: Unit{}
    case 1n+(+m) Tuple{Tuple{b, Tuple{c, Tuple{ks, sf}}}, more}: ((block(~bk, ~ct, b), (cut(~bk, ~ct, c), (offer(~bk, ~ct, ks, sf), (join(~bk, ~ct), Dn.done.wasm())))), many(~bk, ~ct, m, more))

# The law
# -------

def Most(r: Sa.Role) -> Nat:
  Pu.Most(Me.Role.max(r))

def Steps(~en: Sa.Role -> Nat -> Nat, ~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat) -> Sa.Role -> Ro.Run -> Nat -> Nat -> Nat:
  Pd.Steps(~Mt.Row(~en), ~Big(~bk, ~ct))

def paid.step(~en: Sa.Role -> Nat -> Nat, ~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, enter: Sp.Main.enter.law(~Tune.layout(), ~Tune.limits(), ~en), open: (@+m: Nat -> Open(~bk, ~ct, m)), safe: Sp.Safe.law(~Tune.limits()),
  +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Main.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, run), +t: Ro.Talk, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +st: Nt.State, before: Sp.Main.before(~Tune.layout(), r, run, t, p, s, rs, st), mr: Th.Mines.right(run, Sa.Rows.mines(rs)),
  +ss: List<&2, Ro.Say<T.Bytes()>>, +cl: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, True{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(run, cl), +due: Ro.Due, +f: Nat,
  h: Hp.Ex(Maybe<&2, Nat>, y => Gc.And(Fa.Known(y, run), Gc.And(Pd.Enough(~Mt.Row(~en), ~Big(~bk, ~ct), y, due, r, run, Ro.size(Ro.Says.bytes(ss)), f), Pd.Fits(due, Most(r)))))) ->
  Pu.Right(~Tune.layout(), names, r, run, u, Sp.Rests.far(p, s), due, Mt.Prog(~Tune.layout(), src), st, Nt.Program.turn(f, Mt.Prog(~Tune.layout(), src), Ro.Says.bytes(ss), st)):
  match h:
    case Tuple{+y, Tuple{+kn, Tuple{+enough, +fits}}}:
      Mt.step(~Tune.layout(), ~Tune.limits(), ~Big(~bk, ~ct), ~en, enter, act(~bk, ~ct), +m => many(~bk, ~ct, m, open(m)), safe, src, max, names, r, run, of, t, u, p, s, rs, st, before, mr, ss, cl, hear, hold, due, y, kn, f, enough, fits)

# FACT: Main.step.law, from what is open
def step.law(~bound: Sp.Bounds(~Tune.limits()), ~en: Sa.Role -> Nat -> Nat, ~bk: Sa.Role -> Nat, ~ct: Sa.Role -> Nat, turns: Pd.Turns.law(~Tune.limits(), ~bound), enter: Sp.Main.enter.law(~Tune.layout(), ~Tune.limits(), ~en), open: (@+m: Nat -> Open(~bk, ~ct, m)), safe: Sp.Safe.law(~Tune.limits())) ->
  Sp.Main.step.law(~Tune.layout(), ~Tune.limits(), ~bound, ~Steps(~en, ~bk, ~ct), ~Most):
  +src => +max => +names => +r => +run => +of => +t => +p => +s => +rs => +st => before => mr => +ss => +u => +cl => +hear => hold => +due => +f => paid =>
    paid.step(~en, ~bk, ~ct, enter, open, safe, src, max, names, r, run, of, t, u, p, s, rs, st, before, mr, ss, cl, hear, hold, due, f, Pd.paid(~bound, ~Mt.Row(~en), ~Big(~bk, ~ct), ~Most, turns, due, r, run, Ro.size(Ro.Says.bytes(ss)), f, paid))

# written out: the solver takes no template that nothing uses. Here with the bound 0, and one step for each stretch
def Wasm.step.law(turns: Pd.Turns.law(~Tune.limits(), ~Sp.None.bound()), enter: Sp.Main.enter.law(~Tune.layout(), ~Tune.limits(), ~Sp.Two), open: (@+m: Nat -> Open(~Sp.One, ~Sp.One, m)), safe: Sp.Safe.law(~Tune.limits())) ->
  Sp.Main.step.law(~Tune.layout(), ~Tune.limits(), ~Sp.None.bound(), ~Steps(~Sp.Two, ~Sp.One, ~Sp.One), ~Most):
  step.law(~Sp.None.bound(), ~Sp.Two, ~Sp.One, ~Sp.One, turns, enter, open, safe)
