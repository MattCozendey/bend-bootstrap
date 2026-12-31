# A helper is right in the low language
# =====================================
#
# LEMMA helper: Work.law of steps.bend, from what a step of a helper owes (Work.step.law) and from what its program is (Work.built.law). A function can be used
# only once, so the law of a step comes n times for each n (Many): a proof of it gives them by recursion on n.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../target.bend as T
import ../../reach.bend as R
import ../../../Pair/Model/host.bend as H
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Spirv
import ../names.bend as Nm
import ../worker.bend as Wo
import ../cut.bend as Cu
import ../slots.bend as Sl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./names_spec.bend as Ns
import ./role_fine.bend as Rf
import ./goes_map.bend as G
import ./paged.bend as Pd
import ./state.bend as Sa
import ./steps.bend as Sp
import ./role_answers.bend as An

def Bs() -> Data:
  List<&2, T.Bytes()>

# One step
# --------

def Rel(on: Bool, due: Bool, fx: Nat, fy: Nat, long: Nat, x: Sa.Cell, y: Sa.Cell) -> Data:
  {x == y : Sa.Cell}

def look.same(x: Sa.Cell, +a: Nat, +n: Nat) -> {Sa.Cell.read(x, a, n) == Pd.look(x, a, n) : Maybe<&2, T.Bytes()>}:
  match x:
    case Sa.Cell{_, Nt.State{_, _, _, _, _}}: {==}

def reads(+x: Sa.Cell, +y: Sa.Cell, w: {x == y : Sa.Cell}, +a: Nat, +n: Nat, +bs: T.Bytes(), h: {Sa.Cell.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Pd.look(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  %look.same(x, a, n) : {_ == Some{bs} : Maybe<&2, T.Bytes()>}
  %Equal.sym(Sa.Cell, x, y, w) : {Sa.Cell.read(_, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}
  h

def reads.at(+d: Bool, +a: Nat, +b: Nat, +l: Nat, +x: Sa.Cell, +y: Sa.Cell, w: Rel(True{}, d, a, b, l, x, y), +i: Nat, +n: Nat, +bs: T.Bytes(), e: {Sa.Cell.read(y, i, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Pd.look(x, i, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  reads(x, y, w, i, n, bs, e)

def same.self(m: Maybe<&2, H.Pulse<Sa.Cell>>, -due: Bool, -f: Nat, -long: Nat) -> G.Pulse.same(Sa.Cell, Sa.Cell, a => b => Rel(True{}, due, f, f, long, a, b), due, m, m):
  match m:
    case None{}: Unit{}
    case Some{H.Pulse.end{_, _}}: Inr{Inl{{==}}}
    case Some{H.Pulse.reply{_, _}}: ({==}, {==})

def swap(-p: Sa.Cell -> Ro.Talk -> Type, +a: Sa.Cell, +b: Sa.Cell, +v: Ro.Talk, w: {a == b : Sa.Cell}, g: p(b)(v)) -> p(a)(v):
  %Equal.sym(Sa.Cell, a, b, w) : p(_)(v)
  g

# a pulse that is right as state.bend reads it is right as paged.bend does, and what comes next can say less
def pulse.next(+m: Maybe<&2, H.Pulse<Sa.Cell>>, +run: Ro.Run, +main: Bool, +due: Bool, +fuel: Nat, +long: Nat, +most: Nat, +names: B.Names, +u: Ro.Talk, -p: Sa.Cell -> Ro.Talk -> Type, -q: Sa.Cell -> Ro.Talk -> Type,
  k: @+y: Sa.Cell -> @+v: Ro.Talk -> p(y)(v) -> q(y)(v), h: Ro.Pulse.is_right(~Sa.Cell, ~Sa.Cell.read, m, run, main, Ro.Due{due, fuel, long, most}, names, u, p)) ->
  Ro.Pulse.is_right(~Sa.Cell, ~Pd.look, m, run, main, Ro.Due{due, fuel, long, most}, names, u, q):
  G.pulse.map(~Sa.Cell, ~Sa.Cell, ~Rel, ~Pd.look, ~Sa.Cell.read, ~reads.at,
    due, fuel, fuel, long, most, m, m, run, main, names, u, p, q, +a => +b => +w => +v => g => k(a)(v)(swap(p, a, b, v, w, g)), same.self(m, due, fuel, long), h)

# The fuel for the rows of at most long bytes
# -------------------------------------------

def last.is(k: Nat, m: Nat, l: {Nat.is_le(k, 1n+m) == True{} : Bool}, e: {Nat.is_le(k, m) == False{} : Bool}) -> {1n+m == k : Nat}:
  match k m:
    case 0n +n: K.ft({1n+n == 0n : Nat}, (%K.le.of_zero(n) : {_ == False{} : Bool}; e))
    case 1n++j 0n: Equal.cong(Nat, Nat, x => 1n+x, 0n, j, Equal.sym(Nat, j, 0n, K.le.zero(j, l)))
    case 1n++j 1n++n: Equal.cong(Nat, Nat, x => 1n+x, 1n+n, j, last.is(j, n, l, e))

def Sum(~steps: Sa.Role -> Nat -> Nat -> Nat, +r: Sa.Role, +z: Nat, n: Nat) -> Nat:
  match n:
    case 0n: steps(r)(z)(0n)
    case 1n+(+m): Nat.add(steps(r)(z)(1n+m), Sum(~steps, r, z, m))

def sum.or(~steps: Sa.Role -> Nat -> Nat -> Nat, +r: Sa.Role, +z: Nat, +m: Nat, +k: Nat, b: Bool, +e: {Nat.is_le(k, m) == b : Bool}, +l: {Nat.is_le(k, 1n+m) == True{} : Bool},
  h: {Nat.is_le(k, m) == True{} : Bool} -> {Nat.is_le(steps(r)(z)(k), Sum(~steps, r, z, m)) == True{} : Bool}) -> {Nat.is_le(steps(r)(z)(k), Nat.add(steps(r)(z)(1n+m), Sum(~steps, r, z, m))) == True{} : Bool}:
  match b:
    case True{}: K.le.trans(steps(r)(z)(k), Sum(~steps, r, z, m), Nat.add(steps(r)(z)(1n+m), Sum(~steps, r, z, m)), h(e), K.le.right(steps(r)(z)(1n+m), Sum(~steps, r, z, m)))
    case False{}:
      %last.is(k, m, l, e) : {Nat.is_le(steps(r)(z)(_), Nat.add(steps(r)(z)(1n+m), Sum(~steps, r, z, m))) == True{} : Bool}
      K.le.add(steps(r)(z)(1n+m), Sum(~steps, r, z, m))

def sum.has(~steps: Sa.Role -> Nat -> Nat -> Nat, +r: Sa.Role, +z: Nat, n: Nat, +k: Nat, +l: {Nat.is_le(k, n) == True{} : Bool}) -> {Nat.is_le(steps(r)(z)(k), Sum(~steps, r, z, n)) == True{} : Bool}:
  match n:
    case 0n:
      %Equal.sym(Nat, k, 0n, K.le.zero(k, l)) : {Nat.is_le(steps(r)(z)(_), steps(r)(z)(0n)) == True{} : Bool}
      K.le.refl(steps(r)(z)(0n))
    case 1n+(+m): sum.or(~steps, r, z, m, k, Nat.is_le(k, m), {==}, l, l2 => sum.has(~steps, r, z, m, k, l2))

# The steps
# ---------

def Law(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat) -> Type:
  Sp.Work.step.law(~Tune.layout(), ~Tune.limits(), ~bound, ~steps, ~most)

def Many(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Law(~bound, ~steps, ~most) & Many(~bound, ~steps, ~most, m)

# whether the fuel and the bytes of a due role are enough
def Pays(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, due: Bool, +fuel: Nat, +long: Nat, +top: Nat, +r: Sa.Role, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs()) -> Data:
  match due:
    case False{}: Unit
    case True{}: Gc.And(Gc.Le(most(r), top), Hp.Ex(Sp.Run.good(~Tune.limits(), Ro.Run{q, p, i, rs}), good => Hp.Ex(List<&2, Nat>, ns => Hp.Ex(Sn.Session.Trace, tr => Hp.Ex({Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, g => Gc.Le(Sum(~steps, r, bound(q, p, i, rs, good, ns, tr, g), long), fuel))))))

def paid(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, due: Bool, +fuel: Nat, +long: Nat, +top: Nat, +r: Sa.Role, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +size: Nat, +f: Nat,
  h: Pays(~bound, ~steps, ~most, due, fuel, long, top, r, q, p, i, rs), m: Ro.Due.is_met(Ro.Due{due, fuel, long, top}, f, size)) -> Sp.Work.paid(~Tune.limits(), ~bound, ~steps, ~most, Ro.Due{due, fuel, long, top}, r, Ro.Run{q, p, i, rs}, size, f):
  match due h:
    case False{} _: Unit{}
    case True{} Tuple{a, Tuple{+good, Tuple{+ns, Tuple{+tr, Tuple{+g, +l}}}}}:
      +e = {m : {(Nat.is_le(fuel, f) && Nat.is_le(size, long)) == True{} : Bool}}
      +z = {bound(q, p, i, rs, good, ns, tr, g) : Nat}
      (a, (good, (ns, (tr, (g, K.le.trans(steps(r)(z)(size), Sum(~steps, r, z, long), f, sum.has(~steps, r, z, long, size, K.and.r(Nat.is_le(fuel, f), Nat.is_le(size, long), e)),
        K.le.trans(Sum(~steps, r, z, long), fuel, f, l, K.and.l(Nat.is_le(fuel, f), Nat.is_le(size, long), e))))))))

def next.of(+src: Rup.Source, +r: Sa.Role, +run: Ro.Run, +y: Sa.Cell, +v: Ro.Talk, -g: Sa.Cell -> Type,
  k: @+st: Nt.State -> Sa.Work.state(Tune.layout(), r, run, v, st) -> g(Sa.Cell{Rup.Source.program(~Tune.layout(), src), st}), h: Sp.Work.stays(~Tune.layout(), r, run, Rup.Source.program(~Tune.layout(), src))(y)(v)) -> g(y):
  (+st, h1) = h
  (e, a) = h1
  %Equal.sym(Sa.Cell, y, Sa.Cell{Rup.Source.program(~Tune.layout(), src), st}, e) : g(_)
  k(st)(a)

# LEMMA
def goes(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, n: Nat, laws: Many(~bound, ~steps, ~most, n), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +of: Sp.Work.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, Ro.Run{q, p, i, rs}), +open: An.Open(r), +due: Bool, +fuel: Nat, +long: Nat, +top: Nat, +pays: Pays(~bound, ~steps, ~most, due, fuel, long, top, r, q, p, i, rs), +t: Ro.Talk, +st: Nt.State, a: Sa.Work.state(Tune.layout(), r, Ro.Run{q, p, i, rs}, t, st)) ->
  Sp.Goes(n, Ro.Run{q, p, i, rs}, False{}, Ro.Due{due, fuel, long, top}, names, Sa.Cell{Rup.Source.program(~Tune.layout(), src), st}, t):
  match n laws:
    case 0n _: {==}
    case 1n+(+m) Tuple{law1, more}:
      +f => +live => +mapped => +ss => +u => +cs => heard => claims => met => fair => far =>
        +oks = {Pd.Answers(Pd.Live.slot(live)) : List<&2, Bool>}
        +now = {Pd.State.with(st, oks) : Nt.State}
        pulse.next(Sa.Turn.pulse(Nt.Program.turn(f, Rup.Source.program(~Tune.layout(), src), Ro.Says.bytes(ss), now), Sa.Cell{Rup.Source.program(~Tune.layout(), src), now}), Ro.Run{q, p, i, rs}, False{}, due, fuel, long, top, names, u,
          Sp.Work.stays(~Tune.layout(), r, Ro.Run{q, p, i, rs}, Rup.Source.program(~Tune.layout(), src)), y => v => Sp.Goes(m, Ro.Run{q, p, i, rs}, False{}, Ro.Due{due, fuel, long, top}, names, y, v),
          +y => +v => h => next.of(src, r, Ro.Run{q, p, i, rs}, y, v, c => Sp.Goes(m, Ro.Run{q, p, i, rs}, False{}, Ro.Due{due, fuel, long, top}, names, c, v),
            +st2 => b => goes(~bound, ~steps, ~most, m, more, src, max, names, r, q, p, i, rs, of, open, due, fuel, long, top, pays, v, st2, b), h),
          law1(src)(max)(names)(r)(Ro.Run{q, p, i, rs})(of)(t)(now)(An.work.any(Tune.layout(), r, Ro.Run{q, p, i, rs}, t, st, oks, open, a))(ss)(u)(cs)(heard)(claims)(Ro.Due{due, fuel, long, top})(f)(paid(~bound, ~steps, ~most, due, fuel, long, top, r, q, p, i, rs, Ro.size(Ro.Says.bytes(ss)), f, pays, met)))

# From the start
# --------------

def Role(+q: Fs.Prog, +src: Rup.Source, +max: Nat) -> Sa.Role:
  Rf.Work.role(~Tune.layout(), ~Tune.limits(), q, src, Gc.Lim.none{}, max)

def fix.open(p: Fs.Prog, +y: Rt.Layout, +max: Nat) -> {An.is_most(An.Fix.lim(Rf.Fix.of(y, Gc.Lim.none{}, max, p))) == False{} : Bool}:
  match p:
    case Fs.Prog{_, _}: {==}

def role.open(+q: Fs.Prog, +src: Rup.Source, +max: Nat) -> An.Open(Role(q, src, max)):
  fix.open(Rf.Flow(~Tune.limits(), q, Cu.End.call{}), Sl.Layout.role(Tune.layout()), max)

def fix.max(p: Fs.Prog, +y: Rt.Layout, +max: Nat) -> {Ss.Fix.max(Rf.Fix.of(y, Gc.Lim.none{}, max, p)) == max : Nat}:
  match p:
    case Fs.Prog{_, _}: {==}

def role.max(+q: Fs.Prog, +src: Rup.Source, +max: Nat) -> {Ss.Fix.max(Sa.Role.fix(Role(q, src, max))) == max : Nat}:
  fix.max(Rf.Flow(~Tune.limits(), q, Cu.End.call{}), Sl.Layout.role(Tune.layout()), max)

def starts(+src: Rup.Source, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +max: Nat, +oks: List<&2, Bool>, m: Sp.Max.fits(~Tune.layout(), max)) ->
  Sa.Work.state(Tune.layout(), Role(q, src, max), Ro.Run{q, p, i, rs}, Ro.Talk.new(False{}, rs), Gc.Start.state(Tune.layout(), max, oks)):
  Inl{(%Equal.sym(Nat, Ss.Fix.max(Sa.Role.fix(Role(q, src, max))), max, role.max(q, src, max)) : Sa.Role.starts(Tune.layout(), _, False{}, Ro.Run{q, p, i, rs}, Ro.Talk.new(False{}, rs), Gc.Start.state(Tune.layout(), max, oks)); ({==}, (oks, ({==}, m))))}

def good.with(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), h: Sp.Run.good(~Tune.limits(), Ro.Run{q, p, Nil{}, Nil{}})) -> Sp.Run.good(~Tune.limits(), Ro.Run{q, p, i, rs}):
  h

def Built() -> Type:
  Sp.Work.built.law(~Tune.layout(), ~Tune.limits())

def Names(q: Fs.Prog) -> B.Names:
  Ns.Names.law(Nm.Prog.names(q))

# LEMMA
def helper(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, laws: @+n: Nat -> Many(~bound, ~steps, ~most, n), laws2: @+n: Nat -> Many(~bound, ~steps, ~most, n), built: Built(), built2: Built()) -> Sp.Work.law(~Tune.layout(), ~Tune.limits()):
  +src => +q => +p => +good => +made =>
    (+i => +rs => +n => +max => +m => +oks =>
      goes(~bound, ~steps, ~most, n, laws(n), src, max, Names(q), Role(q, src, max), q, p, i, rs, built(src)(max)(q)(p)(i)(rs)(good.with(q, p, i, rs, good))(made), role.open(q, src, max),
        False{}, 0n, 0n, 0n, Unit{}, Ro.Talk.new(False{}, rs), Gc.Start.state(Tune.layout(), max, oks), starts(src, q, p, i, rs, max, oks, m)),
     +i => +rs => +ns => +tr => +max => +m => +g =>
      +r = {Role(q, src, max) : Sa.Role}
      +good1 = {good.with(q, p, i, rs, good) : Sp.Run.good(~Tune.limits(), Ro.Run{q, p, i, rs})}
      +z = {bound(q, p, i, rs, good1, ns, tr, g) : Nat}
      (0n, (most(r), +long => (Sum(~steps, r, z, long), +n => +oks => _ =>
        goes(~bound, ~steps, ~most, n, laws2(n), src, max, Names(q), r, q, p, i, rs, built2(src)(max)(q)(p)(i)(rs)(good1)(made), role.open(q, src, max),
          True{}, Sum(~steps, r, z, long), long, most(r), (K.le.refl(most(r)), (good1, (ns, (tr, (g, K.le.refl(Sum(~steps, r, z, long))))))), Ro.Talk.new(False{}, rs), Gc.Start.state(Tune.layout(), max, oks),
          starts(src, q, p, i, rs, max, oks, m))))))

# In the memory of the targets, since a template that nothing uses is not checked
def helper.here(laws: @+n: Nat -> Many(~Sp.None.bound(), ~Sp.Three, ~Sp.One, n), laws2: @+n: Nat -> Many(~Sp.None.bound(), ~Sp.Three, ~Sp.One, n),
  built: Built(), built2: Built()) -> Sp.Work.law(~Tune.layout(), ~Tune.limits()):
  helper(~Sp.None.bound(), ~Sp.Three, ~Sp.One, laws, laws2, built, built2)

# The helper on SPIR-V
# --------------------
#
# Both targets have the same layout and the same limits, so a law of the low language for one is that for the other: nothing about a role is proven twice.
# When one of the two tuning.bend changes, these two are refused

def spirv.step(~bound: Sp.Bounds(~Tune.limits()), ~steps: Sa.Role -> Nat -> Nat -> Nat, ~most: Sa.Role -> Nat, h: Sp.Work.step.law(~Tune.layout(), ~Tune.limits(), ~bound, ~steps, ~most)) -> Sp.Work.step.law(~Spirv.layout(), ~Spirv.limits(), ~bound, ~steps, ~most):
  h

def spirv.step.here(h: Sp.Work.step.law(~Tune.layout(), ~Tune.limits(), ~Sp.None.bound(), ~(r => Sp.Three(r)), ~(r => Sp.One(r)))) -> Sp.Work.step.law(~Spirv.layout(), ~Spirv.limits(), ~Sp.None.bound(), ~(r => Sp.Three(r)), ~(r => Sp.One(r))):
  spirv.step(~Sp.None.bound(), ~(r => Sp.Three(r)), ~(r => Sp.One(r)), h)

def spirv(h: Sp.Work.law(~Tune.layout(), ~Tune.limits())) -> Sp.Work.law(~Spirv.layout(), ~Spirv.limits()):
  h
