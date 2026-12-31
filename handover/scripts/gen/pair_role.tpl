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
import ../../../../Shared/proofs/max.bend as Mx
import ./dues.bend as Du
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
def goes($PD, n: Nat, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +x: Ne.Both<A, B>, +t: Ro.Talk, s: Pl.Stands($G, w => a => b => Ps.Start(w, a, b), n, n, None{}, r, main, Pl.free.all(0n), ns, x, t)) -> Goes($G, n, r, main, ns, x, t):
  match n:
    case 0n:
      goes.none(main, t)
    case 1n+(+m):
      +f => +live => +mapped => +ss => +u => +cs => +he => hc => hf => _ => _ =>
        Pt.pulse.map(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), Ne.Both.drive($G, live, mapped, f, x, Ro.Says.bytes(ss)), r, main, Pl.free(), ns, u, y => v => Pl.Stands($G, w => a => b => Ps.Start(w, a, b), m, m, None{}, r, main, Pl.free.all(0n), ns, y, v), y => v => Goes($G, m, r, main, ns, y, v),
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

def low.n(main: Bool, d: Ro.Due, +n: Nat) -> Ps.Le(Pl.low(main, d, n), n):
  match main d:
    case True{} Ro.Due{True{}, _, _, _}:
      K.le.of_zero(n)
    case True{} Ro.Due{False{}, _, _, _}:
      K.le.refl(n)
    case False{} Ro.Due{_, _, _, _}:
      K.le.refl(n)

# LAW: the first state is right when both roles are right from their start on
def starts($D, +n: Nat, +r: Ro.Run, +main: Bool, +ns: Bo.Names, +rs: List<&2, T.Bytes()>, +a: A, +b: B, +cap: Nat, +slots: U32, +cs: List<&2, Ne.Choice>, first: Pp.First(Unit{}),
  ga: Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, n, r, main, Pl.free(), ns, a, Ro.Talk.new(main, rs)), gb: Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, n, r, False{}, Pl.free(), ns, b, Ro.Talk.new(False{}, rs))) ->
  Pl.Stands($G, w => x => y => Ps.Start(w, x, y), n, n, None{}, r, main, Pl.free.all(0n), ns, Ne.Both.new(~A, ~B, a, b, main, cs, cap, slots), Ro.Talk.new(main, rs)):
  St.begun($G, n, None{}, Pp.Env{r, main, ns, Pl.free.all(0n)}, Ro.Talk.new(main, rs), a, b, L.Link.new(main, cap, slots), Ne.Heap{L.Supply.new(), Tr.Tree.none{}}, Ne.Held{Nil{}, Nil{}}, Ne.Held{Nil{}, Nil{}}, cs, Ro.Talk.new(main, rs), Ro.Talk.new(False{}, rs), begin.free(r, main, ns, cap, Ro.Talk.new(main, rs), L.Link.new(main, cap, slots), Ne.Heap{L.Supply.new(), Tr.Tree.none{}}, Ro.Talk.new(main, rs), Ro.Talk.new(False{}, rs), first(r)(main)(ns)(rs)(cap)(slots)(Pl.free())(Pl.free())(Pl.free())),
    Tuple{{==}, Tuple{n, Tuple{Tuple{low.n(main, Pl.free(), n), Unit{}}, ga}}}, Tuple{{==}, Tuple{n, Tuple{Tuple{K.le.refl(n), Unit{}}, gb}}})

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

# A pair that is a helper comes to its end
# ----------------------------------------
#
# A helper has no steps to count: Role.goes asks nothing of it after the last one. So P5 says only that no step comes short, and that no message is too long.

def goes.helper($PD, n: Nat, +r: Ro.Run, +dd: Ps.Dues, +cv: Ps.Covers(dd), +ns: Bo.Names, +x: Ne.Both<A, B>, +t: Ro.Talk, s: Pl.Stands($G, w => a => b => Ps.Start(w, a, b), n, n, None{}, r, False{}, dd, ns, x, t)) ->
  Ro.Role.goes(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, n, r, False{}, Ps.Dues.all(dd), ns, x, t):
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      +f => +live => +mapped => +ss => +u => +cs => +he => hc => hf => _ => _ =>
        Pt.pulse.map(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), Ne.Both.drive($G, live, mapped, f, x, Ro.Says.bytes(ss)), r, False{}, Ps.Dues.all(dd), ns, u, y => v => Pl.Stands($G, w => a => b => Ps.Start(w, a, b), m, m, None{}, r, False{}, dd, ns, y, v),
          y => v => Ro.Role.goes(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, m, r, False{}, Ps.Dues.all(dd), ns, y, v),
          +y => +v => q => goes.helper($PG, m, r, dd, cv, ns, y, v, q), St.step($PG)(m)(r)(False{})(dd)(ns)(x)(t)(f)(live)(mapped)(ss)(u)(cs)(cv)(s)(he)(hc)(hf))

# the due of the pair, and those that it gives its roles. la, lb: the longest messages of the roles
def dues(+cap: Nat, +long: Nat, +fa: Nat, +fb: Nat, +la: Nat, +lb: Nat) -> Ps.Dues:
  Ps.Dues{Ro.Due{True{}, Nat.max(fa, fb), long, Du.Said(cap, la)}, Ro.Due{True{}, fa, Du.Long(cap, long), la}, Ro.Due{True{}, fb, Du.Long(cap, long), lb}, cap}

def dues.cover(+cap: Nat, +long: Nat, +fa: Nat, +fb: Nat, +la: Nat, +lb: Nat) -> Ps.Covers(dues(cap, long, fa, fb, la, lb)):
  Tuple{Tuple{Mx.max.l(fa, fb), K.le.refl(Du.Long(cap, long))}, Tuple{Tuple{Mx.max.r(fa, fb), K.le.refl(Du.Long(cap, long))}, K.le.refl(Du.Said(cap, la))}}

# LAW: the first state is right, with a due
def starts.due($D, +n: Nat, +tp: Maybe<&2, Nat>, +na: Nat, +nb: Nat, +r: Ro.Run, +main: Bool, +all: Ro.Due, +da: Ro.Due, +db: Ro.Due, +ns: Bo.Names, +rs: List<&2, T.Bytes()>, +a: A, +b: B, +cap: Nat, +slots: U32, +cs: List<&2, Ne.Choice>, first: Pp.First(Unit{}), +la: Pl.In(Pl.low(main, da, n), tp, na), +lb: Ps.Le(n, nb),
  ga: Ro.Role.goes(~A, ~read_a, ~drive_a, ~gives_a, ~takes_a, na, r, main, da, ns, a, Ro.Talk.new(main, rs)), gb: Ro.Role.goes(~B, ~read_b, ~drive_b, ~gives_b, ~takes_b, nb, r, False{}, db, ns, b, Ro.Talk.new(False{}, rs))) ->
  Pl.Stands($G, w => x => y => Ps.Start(w, x, y), n, n, tp, r, main, Ps.Dues{all, da, db, cap}, ns, Ne.Both.new(~A, ~B, a, b, main, cs, cap, slots), Ro.Talk.new(main, rs)):
  St.begun($G, n, tp, Pp.Env{r, main, ns, Ps.Dues{all, da, db, cap}}, Ro.Talk.new(main, rs), a, b, L.Link.new(main, cap, slots), Ne.Heap{L.Supply.new(), Tr.Tree.none{}}, Ne.Held{Nil{}, Nil{}}, Ne.Held{Nil{}, Nil{}}, cs, Ro.Talk.new(main, rs), Ro.Talk.new(False{}, rs), first(r)(main)(ns)(rs)(cap)(slots)(all)(da)(db),
    Tuple{{==}, Tuple{na, Tuple{la, ga}}}, Tuple{{==}, Tuple{nb, Tuple{Tuple{lb, Unit{}}, gb}}})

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

# a role that comes to its end, for rows of at most long bytes. s: its steps, m: its size, most: its longest message
def Runs(~D: Data, ~S: Data, ~X: Data, ~size: D -> S, ~start: T.Bytes() -> D -> X, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~gives: Rc.Reach, ~takes: Rc.Reach, ~names: Fs.Prog -> Bo.Names,
  +main: Bool, +w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +m: S, +s: Nat, +most: Nat, +long: Nat, +fuel: Nat) -> Type:
  @+n: Nat -> @+d: D -> {Nat.is_le(s, n) == True{} : Bool} -> {size(d) == m : S} -> Ro.Role.goes(~X, ~read, ~drive, ~gives, ~takes, n, Ro.Run{q, p, i, rs}, main, Ro.Due{True{}, fuel, long, most}, names(q), start(w)(d), Ro.Talk.new(main, rs))

def Runs_a($RD, +main: Bool, +w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +m: Sa, +s: Nat, +most: Nat, +long: Nat, +fuel: Nat) -> Type:
  Runs(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, w, q, p, i, rs, m, s, most, long, fuel)

def Runs_b($RD, +w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +m: Sb, +s: Nat, +most: Nat, +long: Nat, +fuel: Nat) -> Type:
  Runs(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, w, q, p, i, rs, m, s, most, long, fuel)

def fst.of(-S: Data, -Z: Data, z: Ne.Size<S, Z>) -> S:
  match z:
    case Ne.Size{a, _, _, _}:
      a

def snd.of(-S: Data, -Z: Data, z: Ne.Size<S, Z>) -> Z:
  match z:
    case Ne.Size{_, b, _, _}:
      b

def cap.of(-S: Data, -Z: Data, z: Ne.Size<S, Z>) -> Nat:
  match z:
    case Ne.Size{_, _, _, c}:
      c

def size.one(-S: Data, -Z: Data, -a: S, -b: Z, -k: Nat, -c: Nat, -a2: S, -b2: Z, -k2: Nat, -c2: Nat, e: {Ne.Size{a, b, k, c} == Ne.Size{a2, b2, k2, c2} : Ne.Size<S, Z>}) -> {a == a2 : S}:
  Equal.cong(Ne.Size<S, Z>, S, z => fst.of(S, Z, z), Ne.Size{a, b, k, c}, Ne.Size{a2, b2, k2, c2}, e)

def size.two(-S: Data, -Z: Data, -a: S, -b: Z, -k: Nat, -c: Nat, -a2: S, -b2: Z, -k2: Nat, -c2: Nat, e: {Ne.Size{a, b, k, c} == Ne.Size{a2, b2, k2, c2} : Ne.Size<S, Z>}) -> {b == b2 : Z}:
  Equal.cong(Ne.Size<S, Z>, Z, z => snd.of(S, Z, z), Ne.Size{a, b, k, c}, Ne.Size{a2, b2, k2, c2}, e)

def size.cap(-S: Data, -Z: Data, -a: S, -b: Z, -k: Nat, -c: Nat, -a2: S, -b2: Z, -k2: Nat, -c2: Nat, e: {Ne.Size{a, b, k, c} == Ne.Size{a2, b2, k2, c2} : Ne.Size<S, Z>}) -> {c == c2 : Nat}:
  Equal.cong(Ne.Size<S, Z>, Nat, z => cap.of(S, Z, z), Ne.Size{a, b, k, c}, Ne.Size{a2, b2, k2, c2}, e)

# the first state of a pair of this size
def begins($RD, d: Ne.Driver<Da, Db>, +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ma: Sa, +mb: Sb, +mk: Nat, +cap: Nat, +long: Nat, +sa: Nat, +sb: Nat, +la: Nat, +lb: Nat, +fa: Nat, +fb: Nat, +n: Nat, +tp: Maybe<&2, Nat>, +na: Nat, +ha: Pl.In(Pl.low(main, Ro.Due{True{}, fa, Du.Long(cap, long), la}, n), tp, na), +hs: Ps.Le(sa, na), first: Pp.First(Unit{}),
  +e: {Ne.Driver.size(~Da, ~Db, ~Sa, ~Sb, ~size_a, ~size_b, d) == Ne.Size{ma, mb, mk, cap} : Ne.Size<Sa, Sb>}, ga: Runs_a($RG, main, wa, q, p, i, rs, ma, sa, la, Du.Long(cap, long), fa), gb: Runs_b($RG, wb, q, p, i, rs, mb, sb, lb, Du.Long(cap, long), fb)) ->
  Pl.Stands($G, w => x => y => Ps.Start(w, x, y), n, n, tp, Ro.Run{q, p, i, rs}, main, dues(cap, long, fa, fb, la, lb), names(q), Begun($SG, d, main, wa, wb), Ro.Talk.new(main, rs)):
  match d:
    case Ne.Driver{+a, +b, +choices, +c, +slots}:
      +k = {List.length(&2, Ne.Choice, choices) : Nat}
      %size.cap(Sa, Sb, size_a(a), size_b(b), k, c, ma, mb, mk, cap, e) : Pl.Stands($G, w => x => y => Ps.Start(w, x, y), n, n, tp, Ro.Run{q, p, i, rs}, main, Ps.Dues{Ro.Due{True{}, Nat.max(fa, fb), long, Du.Said(cap, la)}, Ro.Due{True{}, fa, Du.Long(cap, long), la}, Ro.Due{True{}, fb, Du.Long(cap, long), lb}, _},
        names(q), Ne.Both.new(~A, ~B, start_a(wa)(a), start_b(wb)(b), main, choices, c, slots), Ro.Talk.new(main, rs))
      starts.due($G, n, tp, na, Nat.max(n, sb), Ro.Run{q, p, i, rs}, main, Ro.Due{True{}, Nat.max(fa, fb), long, Du.Said(cap, la)}, Ro.Due{True{}, fa, Du.Long(cap, long), la}, Ro.Due{True{}, fb, Du.Long(cap, long), lb}, names(q), rs, start_a(wa)(a), start_b(wb)(b), c, slots, choices, first, ha, Mx.max.l(n, sb),
        ga(na)(a)(hs)(size.one(Sa, Sb, size_a(a), size_b(b), k, c, ma, mb, mk, cap, e)), gb(Nat.max(n, sb))(b)(Mx.max.r(n, sb))(size.two(Sa, Sb, size_a(a), size_b(b), k, c, ma, mb, mk, cap, e)))

def Pair_runs($RD, +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +m: Ne.Size<Sa, Sb>, +s: Nat, +most: Nat, +long: Nat, +fuel: Nat) -> Type:
  Runs(~Ne.Driver<Da, Db>, ~Ne.Size<Sa, Sb>, ~Ne.Both<A, B>, ~Ne.Driver.size(~Da, ~Db, ~Sa, ~Sb, ~size_a, ~size_b), ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names, main, Ne.Both.program(main, wa, wb), q, p, i, rs, m, s, most, long, fuel)

def helper.runs($RD, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), ~first: Pp.First(Unit{}), +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ma: Sa, +mb: Sb, +mk: Nat, +cap: Nat, +long: Nat, +sa: Nat, +sb: Nat, +la: Nat, +lb: Nat,
  ga: Sigma<Nat, fa => Runs_a($RG, False{}, wa, q, p, i, rs, ma, sa, la, Du.Long(cap, long), fa)>, gb: Sigma<Nat, fb => Runs_b($RG, wb, q, p, i, rs, mb, sb, lb, Du.Long(cap, long), fb)>) ->
  Sigma<Nat, fuel => Pair_runs($RG, False{}, q, p, wa, wb, i, rs, Ne.Size{ma, mb, mk, cap}, 0n, Du.Said(cap, la), long, fuel)>:
  match ga gb:
    case Tuple{+fa, ga1} Tuple{+fb, gb1}:
      Tuple{Nat.max(fa, fb), +n => +d => _ => e =>
        (%Equal.sym(Ne.Both<A, B>, Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b, Ne.Both.program(False{}, wa, wb), d), Begun($SG, d, False{}, wa, wb), start.is($SG, d, False{}, wa, wb)) :
            Ro.Role.goes(~Ne.Both<A, B>, ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, n, Ro.Run{q, p, i, rs}, False{}, Ro.Due{True{}, Nat.max(fa, fb), long, Du.Said(cap, la)}, names(q), _, Ro.Talk.new(False{}, rs));
          goes.helper($PG, n, Ro.Run{q, p, i, rs}, dues(cap, long, fa, fb, la, lb), dues.cover(cap, long, fa, fb, la, lb), names(q), Begun($SG, d, False{}, wa, wb), Ro.Talk.new(False{}, rs), begins($RG, d, False{}, q, p, wa, wb, i, rs, ma, mb, mk, cap, long, sa, sb, la, lb, fa, fb, n, None{}, Nat.max(n, sa), Tuple{Mx.max.l(n, sa), Unit{}}, Mx.max.r(n, sa), p.first(~first), e, ga1, gb1)))}

def helper.size($RD, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), ~first: Pp.First(Unit{}), +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ma: Sa, +mb: Sb, +mk: Nat, +cap: Nat,
  ga: Sigma<Nat, sa => Sigma<Nat, la => @+long: Nat -> Sigma<Nat, fa => Runs_a($RG, False{}, wa, q, p, i, rs, ma, sa, la, long, fa)>>>, gb: Sigma<Nat, sb => Sigma<Nat, lb => @+long: Nat -> Sigma<Nat, fb => Runs_b($RG, wb, q, p, i, rs, mb, sb, lb, long, fb)>>>) ->
  Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => Pair_runs($RG, False{}, q, p, wa, wb, i, rs, Ne.Size{ma, mb, mk, cap}, steps, most, long, fuel)>>>:
  match ga gb:
    case Tuple{+sa, Tuple{+la, ga1}} Tuple{+sb, Tuple{+lb, gb1}}:
      Tuple{0n, Tuple{Du.Said(cap, la), +long => helper.runs($RG, ~ps, ~first, q, p, wa, wb, i, rs, ma, mb, mk, cap, long, sa, sb, la, lb, ga1(Du.Long(cap, long)), gb1(Du.Long(cap, long)))}}

def helper.sized($RD, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), ~first: Pp.First(Unit{}), +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, ca: Comes(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, False{}, wa, q, p, i, rs), cb: Comes(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs), +nr: List<&2, Nat>, +tr: Sn.Session.Trace, m: Ne.Size<Sa, Sb>, +e: {Sn.Session.gives(p, i, rs, nr) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) ->
  Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => Pair_runs($RG, False{}, q, p, wa, wb, i, rs, m, steps, most, long, fuel)>>>:
  match m:
    case Ne.Size{+ma, +mb, +mk, +cap}:
      helper.size($RG, ~ps, ~first, q, p, wa, wb, i, rs, ma, mb, mk, cap, ca(nr)(tr)(ma)(e), cb(nr)(tr)(mb)(e))

# LAW: P5 for a pair that is a helper
def helper($RD, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), ~first: Pp.First(Unit{}), +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, ca: Comes(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, False{}, wa, q, p, i, rs), cb: Comes(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs)) ->
  Comes(~Ne.Driver<Da, Db>, ~Ne.Size<Sa, Sb>, ~Ne.Both<A, B>, ~Ne.Driver.size(~Da, ~Db, ~Sa, ~Sb, ~size_a, ~size_b), ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names,
      False{}, Ne.Both.program(False{}, wa, wb), q, p, i, rs):
  +nr => +tr => +m => +e => helper.sized($RG, ~ps, ~first, q, p, wa, wb, i, rs, ca, cb, nr, tr, m, e)

# with a trace a pair that is main comes to its end when both roles do. This is what is left of P5
def Ends($RD) -> Type:
  @+q: Fs.Prog -> @+p: T.Bytes() -> @+wa: T.Bytes() -> @+wb: T.Bytes() -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> ->
    Comes(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, True{}, wa, q, p, i, rs) -> Comes(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs) ->
    Comes(~Ne.Driver<Da, Db>, ~Ne.Size<Sa, Sb>, ~Ne.Both<A, B>, ~Ne.Driver.size(~Da, ~Db, ~Sa, ~Sb, ~size_a, ~size_b), ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names,
      True{}, Ne.Both.program(True{}, wa, wb), q, p, i, rs)

def p.ends($RD, ~ends: Ends($RG)) -> Ends($RG):
  ends

def ends.both($RD, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), ~first: Pp.First(Unit{}), ~ends: Ends($RG), main: Bool, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, ca: Comes(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p, i, rs), cb: Comes(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs)) ->
  Comes(~Ne.Driver<Da, Db>, ~Ne.Size<Sa, Sb>, ~Ne.Both<A, B>, ~Ne.Driver.size(~Da, ~Db, ~Sa, ~Sb, ~size_a, ~size_b), ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names,
      main, Ne.Both.program(main, wa, wb), q, p, i, rs):
  match main:
    case True{}:
      p.ends($RG, ~ends)(q)(p)(wa)(wb)(i)(rs)(ca)(cb)
    case False{}:
      helper($RG, ~ps, ~first, q, p, wa, wb, i, rs, ca, cb)

def halves($RD, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), ~first: Pp.First(Unit{}), ~ends: Ends($RG), +main: Bool, +q: Fs.Prog, +p: T.Bytes(), +wa: T.Bytes(), +wb: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>,
  ha: Safe(~Da, ~A, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p, i, rs) & Comes(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~gives_a, ~takes_a, ~names, main, wa, q, p, i, rs),
  hb: Safe(~Db, ~B, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs) & Comes(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~gives_b, ~takes_b, ~names, False{}, wb, q, p, i, rs)) ->
  Safe(~Ne.Driver<Da, Db>, ~Ne.Both<A, B>, ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names, main, Ne.Both.program(main, wa, wb), q, p, i, rs) &
    Comes(~Ne.Driver<Da, Db>, ~Ne.Size<Sa, Sb>, ~Ne.Both<A, B>, ~Ne.Driver.size(~Da, ~Db, ~Sa, ~Sb, ~size_a, ~size_b), ~Ne.Both.start(~Da, ~Db, ~A, ~B, ~start_a, ~start_b), ~Ne.Both.read(~A, ~B), ~Ne.Both.drive($G), ~Rc.Reach.never{}, ~Rc.Reach.always{}, ~names,
      main, Ne.Both.program(main, wa, wb), q, p, i, rs):
  match ha hb:
    case Tuple{sa, ca} Tuple{sb, cb}:
      Tuple{safe.all($SG, ~names, ~ps, main, q, p, wa, wb, i, rs, p.first(~first), sa, sb),
        ends.both($RG, ~ps, ~first, ~ends, main, q, p, wa, wb, i, rs, ca, cb)}

# LAW: Pair.is_role of nest.bend, from the parts of a step, the first state and P5
def role($RD, ~ps: St.Parts(~A, ~B, ~read_a, ~read_b), ~first: Pp.First(Unit{}), ~ends: Ends($RG)) ->
  Ne.Pair.is_role(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~size_a, ~size_b, ~start_a, ~start_b, $H, ~names):
  +main => +q => +p => +wa => +wb => ha => hb => +i => +rs => halves($RG, ~ps, ~first, ~ends, main, q, p, wa, wb, i, rs, ha(i)(rs), hb(i)(rs))
