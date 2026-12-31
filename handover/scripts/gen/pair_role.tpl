# A pair is a role
# ================
#
# Written by mkpairstep.py. The law of the step gives Role.goes for each number of steps, and both roles start as the pair does. So a pair of two right roles is a right role (Pair.is_role of nest.bend).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/tree.bend as Tr
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Session/impl.bend as Sn
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as Rc
import ../../Model/host.bend as H
import ../../Model/impl.bend as F
import ../../Model/proofs/pack.bend as Pk
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./pair_state.bend as Ps
import ./pair_law.bend as Pl
import ./pair_parts.bend as Pp
import ./pair_talk.bend as Pt
import ./pair_step.bend as St

# For each number of steps
# ------------------------

def Goes($D, +n: Nat, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +x: Ne.Both<A, B>, +t: Ro.Talk) -> Type:
  Ro.Role.goes(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, n, r, main, Pl.free(), ns, x, t)

def goes.none(main: Bool, -t: Ro.Talk) -> {Bool.not(main) || Bool.not(Ro.Due.is_due(Pl.free())) || Ro.Talk.is_over(t) == True{} : Bool}:
  match main:
    case True{}:
      {==}
    case False{}:
      {==}

# LAW: a pair in a right state goes on for n steps
def goes($PD, n: Nat, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +x: Ne.Both<A, B>, +t: Ro.Talk, s: Pl.Stands($G, w => a => b => Ps.Start(w, a, b), n, n, r, main, Pl.free.all(0n), ns, x, t)) -> Goes($G, n, r, main, ns, x, t):
  match n:
    case 0n:
      goes.none(main, t)
    case 1n+(+m):
      +f => +live => +mapped => +ss => +u => +cs => +he => hc => hf => _ => _ =>
        Pt.pulse.map(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), Ne.Both.drive($G, live, mapped, f, x, Ro.Says.bytes(ss)), r, main, Pl.free(), ns, u, y => v => Pl.Stands($G, w => a => b => Ps.Start(w, a, b), m, m, r, main, Pl.free.all(0n), ns, y, v), y => v => Goes($G, m, r, main, ns, y, v),
          +y => +v => q => goes($PG, m, r, main, ns, y, v, q), St.step($PG)(m)(r)(main)(Pl.free.all(0n))(ns)(x)(t)(f)(live)(mapped)(ss)(u)(cs)(Tuple{Unit{}, Tuple{Unit{}, Unit{}}})(s)(he)(hc)(hf))

# The start
# ---------

def first.byte(main: Bool) -> {Nat.is_eq(Word.to_nat(8n, Sd.Word.from_nat(8n, Bool.pick(Nat, main, 1n, 0n))), 1n) == main : Bool}:
  match main:
    case True{}:
      {==}
    case False{}:
      {==}

def Begun($SD, d: Ne.Driver<Da, Db>, main: Bool, wa: T.Bytes(), wb: T.Bytes()) -> Ne.Both<A, B>:
  match d:
    case Ne.Driver{a, b, choices, cap, slots}:
      Ne.Both.new(~A, ~B, start_a(wa)(a), start_b(wb)(b), main, choices, cap, slots)

def start.is($SD, d: Ne.Driver<Da, Db>, +main: Bool, +wa: T.Bytes(), +wb: T.Bytes()) -> {Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b, Ne.Both.program(main, wa, wb), d) == Begun($SG, d, main, wa, wb) : Ne.Both<A, B>}:
  match d:
    case Ne.Driver{+a, +b, +choices, +cap, +slots}:
      %Equal.sym(Maybe<&2, F.Modules>, F.Bytes.unpack(F.Bytes.pack(wa, wb)), Some{F.Modules{wa, wb}}, Pk.unpack_after_pack(wa, wb)) :
        {Ne.Both.start.of(~Da, ~Db, ~A, ~B, ~start_a, ~start_b, _, Nat.is_eq(Word.to_nat(8n, Sd.Word.from_nat(8n, Bool.pick(Nat, main, 1n, 0n))), 1n), Ne.Driver{a, b, choices, cap, slots}) == Begun($SG, Ne.Driver{a, b, choices, cap, slots}, main, wa, wb) : Ne.Both<A, B>}
      %Equal.sym(Bool, Nat.is_eq(Word.to_nat(8n, Sd.Word.from_nat(8n, Bool.pick(Nat, main, 1n, 0n))), 1n), main, first.byte(main)) :
        {Ne.Both.start.of(~Da, ~Db, ~A, ~B, ~start_a, ~start_b, Some{F.Modules{wa, wb}}, _, Ne.Driver{a, b, choices, cap, slots}) == Begun($SG, Ne.Driver{a, b, choices, cap, slots}, main, wa, wb) : Ne.Both<A, B>}
      {==}

# without a due the cap does not matter
def begin.free(+r: Ro.Run, +main: Bool, +ns: Bo.Names, +cap: Nat, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b: Ro.Talk, g: Pp.Begin(Pp.Env{r, main, ns, Ps.Dues{Pl.free(), Pl.free(), Pl.free(), cap}}, t, l, h, a, b)) -> Pp.Begin(Pp.Env{r, main, ns, Pl.free.all(0n)}, t, l, h, a, b):
  match h g:
    case Ne.Heap{_, _} Tuple{+d, Tuple{+x, Tuple{+z, Tuple{+o, Tuple{s, _}}}}}:
      Tuple{d, Tuple{x, Tuple{z, Tuple{o, Tuple{s, Unit{}}}}}}

# LAW: the first state is right when both roles are right from their start on
def starts($D, +n: Nat, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +rs: List<&2, T.Bytes()>, +a: A, +b: B, +cap: Nat, +slots: U32, +cs: List<&2, Ne.Choice>, first: Pp.First(Unit{}),
  ga: Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, n, r, main, Pl.free(), ns, a, Ro.Talk.new(main, rs)), gb: Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, n, r, False{}, Pl.free(), ns, b, Ro.Talk.new(False{}, rs))) ->
  Pl.Stands($G, w => x => y => Ps.Start(w, x, y), n, n, r, main, Pl.free.all(0n), ns, Ne.Both.new(~A, ~B, a, b, main, cs, cap, slots), Ro.Talk.new(main, rs)):
  St.begun($G, n, Pp.Env{r, main, ns, Pl.free.all(0n)}, Ro.Talk.new(main, rs), a, b, L.Link.new(main, cap, slots), Ne.Heap{L.Supply.new(), Tr.Tree.none{}}, Ne.Held{Nil{}, Nil{}}, Ne.Held{Nil{}, Nil{}}, cs, Ro.Talk.new(main, rs), Ro.Talk.new(False{}, rs), begin.free(r, main, ns, cap, Ro.Talk.new(main, rs), L.Link.new(main, cap, slots), Ne.Heap{L.Supply.new(), Tr.Tree.none{}}, Ro.Talk.new(main, rs), Ro.Talk.new(False{}, rs), first(r)(main)(ns)(rs)(cap)(slots)(Pl.free())(Pl.free())(Pl.free())),
    Tuple{{==}, Tuple{n, Tuple{K.le.refl(n), ga}}}, Tuple{{==}, Tuple{n, Tuple{K.le.refl(n), gb}}})

# The role
# --------

# P3 and P4: the first half of Role.is_right
def Safe(~D: Data, ~X: Data, ~start: T.Bytes() -> D -> X, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach, ~names: Fs.Prog -> Bo.Names,
  +main: Bool, +w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>) -> Type:
  @+n: Nat -> @+d: D -> Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, n, Ro.Run{q, p, i, rs}, main, Ro.Due{False{}, 0n, 0n, 0n}, names(q), start(w)(d), Ro.Talk.new(main, rs))

# P5: the second half
def Comes(~D: Data, ~S: Data, ~X: Data, ~size: D -> S, ~start: T.Bytes() -> D -> X, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach, ~names: Fs.Prog -> Bo.Names,
  +main: Bool, +w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>) -> Type:
  @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: S -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
    Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> @+d: D -> {Nat.is_le(steps, n) == True{} : Bool} -> {size(d) == m : S} ->
      Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, n, Ro.Run{q, p, i, rs}, main, Ro.Due{True{}, fuel, long, most}, names(q), start(w)(d), Ro.Talk.new(main, rs))>>>

# with a trace the pair comes to its end when both roles do. It is the part of P5
def Ends($RD) -> Type:
  @+main: Bool -> @+q: Fs.Prog -> @+p: T.Bytes() -> @+wa: T.Bytes() -> @+wb: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> ->
    Comes(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p, i, rs) -> Comes(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs) ->
    Comes(~Ne.Driver<Da, Db>, ~Ne.Size<Sa, Sb>, ~Ne.Both<A, B>, ~Ne.Driver.size(~Da, ~Db, ~Sa, ~Sb, ~size_a, ~size_b), ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names,
      main, Ne.Both.program(main, wa, wb), q, p, i, rs)

def safe($SD, ~names: Fs.Prog -> Bo.Names, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, first: Pp.First(Unit{}),
  ha: Safe(~Da, ~A, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p, i, rs), hb: Safe(~Db, ~B, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs), +n: Nat, d: Ne.Driver<Da, Db>) ->
  Goes($G, n, Ro.Run{q, p, i, rs}, main, names(q), Begun($SG, d, main, wa, wb), Ro.Talk.new(main, rs)):
  match d:
    case Ne.Driver{+a, +b, +choices, +cap, +slots}:
      goes($PG, n, Ro.Run{q, p, i, rs}, main, names(q), Ne.Both.new(~A, ~B, start_a(wa)(a), start_b(wb)(b), main, choices, cap, slots), Ro.Talk.new(main, rs),
        starts($G, n, Ro.Run{q, p, i, rs}, main, names(q), rs, start_a(wa)(a), start_b(wb)(b), cap, slots, choices, first, ha(n)(a), hb(n)(b)))

def safe.start($SD, ~names: Fs.Prog -> Bo.Names, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, first: Pp.First(Unit{}),
  ha: Safe(~Da, ~A, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p, i, rs), hb: Safe(~Db, ~B, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs), +n: Nat, +d: Ne.Driver<Da, Db>) ->
  Goes($G, n, Ro.Run{q, p, i, rs}, main, names(q), Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b, Ne.Both.program(main, wa, wb), d), Ro.Talk.new(main, rs)):
  %Equal.sym(Ne.Both<A, B>, Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b, Ne.Both.program(main, wa, wb), d), Begun($SG, d, main, wa, wb), start.is($SG, d, main, wa, wb)) : Goes($G, n, Ro.Run{q, p, i, rs}, main, names(q), _, Ro.Talk.new(main, rs))
  safe($SG, ~names, ~ps, main, q, p, wa, wb, i, rs, first, ha, hb, n, d)

def safe.all($SD, ~names: Fs.Prog -> Bo.Names, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, first: Pp.First(Unit{}),
  ha: Safe(~Da, ~A, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p, i, rs), hb: Safe(~Db, ~B, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs)) ->
  Safe(~Ne.Driver<Da, Db>, ~Ne.Both<A, B>, ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names, main, Ne.Both.program(main, wa, wb), q, p, i, rs):
  +n => +d => safe.start($SG, ~names, ~ps, main, q, p, wa, wb, i, rs, first, ha, hb, n, d)

def p.first(~first: Pp.First(Unit{})) -> Pp.First(Unit{}):
  first

def p.ends($RD, ~ends: Ends($RG)) -> Ends($RG):
  ends

def halves($RD, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), ~first: Pp.First(Unit{}), ~ends: Ends($RG), +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>,
  ha: Safe(~Da, ~A, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p, i, rs) & Comes(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p, i, rs),
  hb: Safe(~Db, ~B, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs) & Comes(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs)) ->
  Safe(~Ne.Driver<Da, Db>, ~Ne.Both<A, B>, ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names, main, Ne.Both.program(main, wa, wb), q, p, i, rs) &
    Comes(~Ne.Driver<Da, Db>, ~Ne.Size<Sa, Sb>, ~Ne.Both<A, B>, ~Ne.Driver.size(~Da, ~Db, ~Sa, ~Sb, ~size_a, ~size_b), ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names,
      main, Ne.Both.program(main, wa, wb), q, p, i, rs):
  match ha hb:
    case Tuple{sa, ca} Tuple{sb, cb}:
      Tuple{safe.all($SG, ~names, ~ps, main, q, p, wa, wb, i, rs, p.first(~first), sa, sb),
        p.ends($RG, ~ends)(main)(q)(p)(wa)(wb)(i)(rs)(ca)(cb)}

# LAW: Pair.is_role of nest.bend, from the parts of a step, the first state and P5
def role($RD, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), ~first: Pp.First(Unit{}), ~ends: Ends($RG)) ->
  Ne.Pair.is_role(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~size_a, ~size_b, ~start_a, ~start_b, $H, ~names):
  +main => +q => +p => +wa => +wb => ha => hb => +i => +rs => halves($RG, ~ps, ~first, ~ends, main, q, p, wa, wb, i, rs, ha(i)(rs), hb(i)(rs))
