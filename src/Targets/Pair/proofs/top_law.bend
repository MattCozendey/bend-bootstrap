# The coordinator over the slots does what the pair does, from the facts of the link
# ==================================================================================
#
# given is the law (top_exact.bend) with two things that the link still owes: Facts, and that the pair has F at its begin.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Flow/spec.bend as Fs
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../Model/raw_loop.bend as Rl
import ../Model/raw_fall.bend as Rfa
import ../body.bend as Bo
import ../instances.bend as I
import ../link.bend as L
import ../nest.bend as N
import ../role.bend as Ro
import ../steps.bend as St
import ../top.bend as To
import ./own_law.bend as Ow
import ./own_loop.bend as Ol
import ./own_links.bend as Re
import ./top_text.bend as X
import ./top_exact.bend as Ex
import ./top_mem.bend as M
import ./top_facts.bend as Fa
import ./top_loop.bend as Lo
import ./top_nest.bend as Ne
import ./top_sim.bend as Si
import ./top_main.bend as Ma
import ./top_begin.bend as Be
import ./top_into.bend as In

def Vs() -> Data:
  List<&2, Raw.Raw.Seen>

# The loop of the model, for any limits
# -------------------------------------

def loop(+cap: Nat, +slots: U32, +g: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +vs: Vs()) -> Oc.Outcome:
  Ol.by_loop(~To.Top, ~To.Top.next, g, X.roles(a, b), x, i, rs, To.Top.start(cap, slots), vs)

def sent(+cap: Nat, +slots: U32, +g: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +vs: Vs()) -> Si.Bytes():
  Rfa.sent(~I.X, Rfa.reached(~I.X, ~I.read, ~I.step, ~I.restore, ~To.Top, ~To.Top.next, g, X.roles(a, b), x, i, rs, Re.links(), To.Top.start(cap, slots), vs))

def loop.is(+cap: Nat, +slots: U32, +g: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +vs: Vs()) ->
  {Lo.run(g, Be.Hz(a, b, x, i, rs, Rl.Seen.fate(vs)), To.Top.start(cap, slots)) == Lo.Fin{loop(cap, slots, g, a, b, x, i, rs, vs), sent(cap, slots, g, a, b, x, i, rs, vs)} : Lo.Fin}:
  {==}

def fate.len(vs: Vs()) -> {List.length(&2, Bool, Rl.Seen.fate(vs)) == List.length(&2, Raw.Raw.Seen, vs) : Nat}:
  match vs:
    case Nil{}: {==}
    case Con{Raw.Raw.Seen{_, _}, +rest}: Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, Rl.Seen.fate(rest)), List.length(&2, Raw.Raw.Seen, rest), fate.len(rest))

# What the loop gives
# -------------------

def Fin.o(v: Lo.Fin) -> Oc.Outcome:
  match v:
    case Lo.Fin{o, _}: o

def Fin.qs(v: Lo.Fin) -> Si.Bytes():
  match v:
    case Lo.Fin{_, qs}: qs

def run.is(r: Ex.Run, +o: Oc.Outcome, +s: Si.Bytes(), +g: Nat, +n: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), h: Be.Is(r, Be.Fx(a, b, x, i, rs), Lo.Fin{o, s}, g, n)) -> Ex.Run.is(r, o, s, g, n, x, i, rs):
  match r h:
    case Ex.Run.end{+qs, +e} +h:
      +w: Oc.Outcome = Ex.End.outcome(e, qs, x, i, rs)
      +v: Lo.Fin = Lo.Fin{w, Ex.End.sent(w, qs)}
      +eo: {o == w : Oc.Outcome} = Equal.cong(Lo.Fin, Oc.Outcome, z => Fin.o(z), Lo.Fin{o, s}, v, h)
      (eo, (%Equal.sym(Oc.Outcome, o, w, eo) : {s == Ex.End.sent(_, qs) : Si.Bytes()}; Equal.cong(Lo.Fin, Si.Bytes(), z => Fin.qs(z), Lo.Fin{o, s}, v, h)))
    case Ex.Run.short{+qs} Tuple{+e, l}:
      (Equal.cong(Lo.Fin, Oc.Outcome, z => Fin.o(z), Lo.Fin{o, s}, Lo.Fin{Oc.Outcome.not_done{}, qs}, e), (Equal.cong(Lo.Fin, Si.Bytes(), z => Fin.qs(z), Lo.Fin{o, s}, Lo.Fin{Oc.Outcome.not_done{}, qs}, e), l))
    case Ex.Run.other{} no: no

# there are choices and steps of the pair for the loop with g requests. f: the fuel of each step of a role
def Exact(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), +cap: Nat, +slots: U32, +g: Nat, +f: Nat, +a: A, +b: B, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +vs: Vs()) -> Type:
  Sigma<List<&2, N.Choice>, cs => Sigma<Nat, n =>
    {Nat.is_le(List.length(&2, N.Choice, cs), Ex.Most(List.length(&2, Raw.Raw.Seen, vs), List.length(&2, T.Bytes(), rs))) == True{} : Bool} &
    Ex.Run.is(Ex.session(~N.Both<A, B>, ~N.Both.read(~A, ~B), ~N.Both.drive(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}), n, f, N.Both.new(~A, ~B, a, b, True{}, cs, cap, slots), [Ro.Say.begin{i}], rs, Nil{}),
      loop(cap, slots, g, into_a(f)(a), into_b(f)(b), x, i, rs, vs), sent(cap, slots, g, into_a(f)(a), into_b(f)(b), x, i, rs, vs), g, n, x, i, rs)>>

def exact.of(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), +cap: Nat, +slots: U32, +g: Nat, +f: Nat, +a: A, +b: B, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +vs: Vs(),
  h: Be.All(Be.Fx(into_a(f)(a), into_b(f)(b), x, i, rs), Lo.run(g, Be.Hz(into_a(f)(a), into_b(f)(b), x, i, rs, Rl.Seen.fate(vs)), To.Top.start(cap, slots)), g, Be.Cs1(rs, Rl.Seen.fate(vs)), Be.Y0(cap, slots, into_a(f)(a), into_b(f)(b)), [Ro.Say.begin{i}], rs)) ->
  Exact(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, cap, slots, g, f, a, b, x, i, rs, vs):
  match h:
    case Tuple{+cs, Tuple{+n, Tuple{l, is0}}}:
      +ia: I.X = into_a(f)(a)
      +ib: I.X = into_b(f)(b)
      +o: Oc.Outcome = loop(cap, slots, g, ia, ib, x, i, rs, vs)
      +s: Si.Bytes() = sent(cap, slots, g, ia, ib, x, i, rs, vs)
      +p: N.Both<A, B> = N.Both.new(~A, ~B, a, b, True{}, cs, cap, slots)
      +r: Ex.Run = Si.session(n, Ne.both(Be.Y0(cap, slots, ia, ib), cs), [Ro.Say.begin{i}], rs, Nil{})
      (cs, (n, ((%fate.len(vs) : Si.NLe(Si.len(cs), Nat.add(2n, Nat.double(Nat.add(_, Si.rslen(rs))))); l),
        (%In.session.is(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, n, f, p, [Ro.Say.begin{i}], rs, Nil{}) : Ex.Run.is(_, o, s, g, n, x, i, rs);
         run.is(r, o, s, g, n, ia, ib, x, i, rs, (%loop.is(cap, slots, g, ia, ib, x, i, rs, vs) : Be.Is(r, Be.Fx(ia, ib, x, i, rs), _, g, n); is0))))))

def begun(F: Si.Bytes() -> X.P() -> Type, +cap: Nat, +slots: U32, +a: I.X, +b: I.X, +i: T.Bytes(), +rs: Si.Bytes()) -> Type:
  F(rs)(Fa.heard(N.Both.new(~I.X, ~I.X, a, b, True{}, Nil{}, cap, slots), [Ro.Say.begin{i}], 0n, Nil{}))

# The law
# -------

# a pair of right roles has F at its begin
def Begins(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~size_a: Da -> Sa, ~size_b: Db -> Sb,
  ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~names: Fs.Prog -> Bo.Names, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type) -> Type:
  @+q: Fs.Prog -> @+p: T.Bytes() -> @+wa: T.Bytes() -> @+wb: T.Bytes() ->
  Ro.Role.is_right(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~R.Reach.never{}, ~R.Reach.never{}, ~names, True{}, wa, q, p) ->
  Ro.Role.is_right(~Db, ~Sb, ~B, ~size_b, ~start_b, ~read_b, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~names, False{}, wb, q, p) ->
  @+da: Da -> @+db: Db -> @+fa: Nat -> @+fb: Nat -> @+i: T.Bytes() -> @+rs: Si.Bytes() ->
  Sigma<Ctx, c => begun(F(c), St.cap(), St.slots(), into_a(fa)(start_a(wa)(da)), into_b(fb)(start_b(wb)(db)), i, rs)>

# for any limits
def exact(~A: Data, ~B: Data, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b),
  ~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +cap: Nat, +slots: U32, +g: Nat, +f: Nat, +a: A, +b: B, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +vs: Vs(), begin: Sigma<Ctx, c => begun(F(c), cap, slots, into_a(f)(a), into_b(f)(b), i, rs)>) -> Exact(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, cap, slots, g, f, a, b, x, i, rs, vs):
  (+c, h) = begin
  exact.of(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, cap, slots, g, f, a, b, x, i, rs, vs, Be.whole(~Ctx, ~F, ~facts, cap, slots, g, g, into_a(f)(a), into_b(f)(b), x, i, rs, Rl.Seen.fate(vs), c, h, Be.first(i))(K.le.refl(g)))

# LEMMA: the law, when the link gives what it owes
def given(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~size_a: Da -> Sa, ~size_b: Db -> Sb,
  ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~names: Fs.Prog -> Bo.Names, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X,
  ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), ~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F),
  begins: Begins(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~size_a, ~size_b, ~start_a, ~start_b, ~read_a, ~read_b, ~drive_a, ~drive_b, ~names, ~into_a, ~into_b, ~Ctx, ~F)) -> Ex.Coordinator.is_exact(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~size_a, ~size_b, ~start_a, ~start_b, ~read_a, ~read_b, ~drive_a, ~drive_b, ~names, ~into_a, ~into_b, ~is_a, ~is_b):
  +q => +p => +wa => +wb => ra => rb => +da => +db => +f => +x => +i => +rs => +vs => +g =>
    exact(~A, ~B, ~read_a, ~read_b, ~drive_a, ~drive_b, ~into_a, ~into_b, ~is_a, ~is_b, ~Ctx, ~F, ~facts, St.cap(), St.slots(), g, f, start_a(wa)(da), start_b(wb)(db), x, i, rs, vs, begins(q)(p)(wa)(wb)(ra)(rb)(da)(db)(f)(f)(i)(rs))

# A use with two WASM machines, since a template that nothing uses is not checked. This F holds of no pair
def use.given(begins: Begins(~W.Wasm.Engine, ~W.Wasm.Engine, ~Unit, ~Unit, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~X.use.size, ~X.use.size, ~Wh.Wasm.resident, ~Wh.Wasm.resident,
    ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~X.use.none,
    ~(f => w => I.X.wasm{f, w}), ~(f => w => I.X.wasm{f, w}), ~Unit, ~Si.use.F)) -> Ex.use.is_exact():
  given(~W.Wasm.Engine, ~W.Wasm.Engine, ~Unit, ~Unit, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~X.use.size, ~X.use.size, ~Wh.Wasm.resident, ~Wh.Wasm.resident,
    ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~X.use.none,
    ~(f => w => I.X.wasm{f, w}), ~(f => w => I.X.wasm{f, w}), ~X.use.into(), ~X.use.into(), ~Unit, ~Si.use.F, ~Ma.use.facts, begins)
