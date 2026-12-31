# The coordinator over the slots does what the pair does, from the facts of the link
# ==================================================================================
#
# given is the law (top_text.bend) with two things that the link still owes: Facts, and that the pair has F at its begin.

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
import ../body.bend as Bo
import ../instances.bend as I
import ../nest.bend as N
import ../role.bend as Ro
import ../steps.bend as St
import ../top.bend as To
import ./own_law.bend as Ow
import ./own_loop.bend as Ol
import ./top_text.bend as X
import ./top_facts.bend as Fa
import ./top_loop.bend as Lo
import ./top_nest.bend as Ne
import ./top_sim.bend as Si
import ./top_main.bend as Ma
import ./top_begin.bend as Be

def Vs() -> Data:
  List<&2, Raw.Raw.Seen>

# the loop of the model, for any limits
def loop(+cap: Nat, +slots: U32, +n: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +vs: Vs()) -> Oc.Outcome:
  Ol.by_loop(~To.Top, ~To.Top.next, n, X.roles(a, b), x, i, rs, To.Top.start(cap, slots), vs)

def loop.is(+cap: Nat, +slots: U32, +n: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +vs: Vs()) ->
  {loop(cap, slots, n, a, b, x, i, rs, vs) == Lo.run(n, Be.Hz(a, b, x, i, rs, Rl.Seen.fate(vs)), To.Top.start(cap, slots)) : Oc.Outcome}:
  {==}

# the pair ends as o says
def Ends(+cap: Nat, +slots: U32, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +o: Oc.Outcome) -> Type:
  Sigma<List<&2, N.Choice>, cs => Sigma<Nat, n => Sigma<X.End, e =>
    {X.session(n, N.Both.new(~I.X, ~I.X, a, b, True{}, cs, cap, slots), [Ro.Say.begin{i}], rs, Nil{}) == Some{e} : Maybe<&2, X.End>} & {o == X.End.outcome(e, x, i, rs) : Oc.Outcome}>>>

def ends.of(+cap: Nat, +slots: U32, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +o: Oc.Outcome, h: Si.Hears(Be.Fx(a, b, x, i, rs), o, Be.Y0(cap, slots, a, b), [Ro.Say.begin{i}], rs, Nil{})) -> Ends(cap, slots, a, b, x, i, rs, o):
  match h:
    case Tuple{+cs, Tuple{+n, Tuple{+e, Tuple{s, w}}}}: (cs, (n, (e, (s, w))))

def begun(F: Si.Bytes() -> X.P() -> Type, +cap: Nat, +slots: U32, +a: I.X, +b: I.X, +i: T.Bytes(), +rs: Si.Bytes()) -> Type:
  F(rs)(Fa.heard(N.Both.new(~I.X, ~I.X, a, b, True{}, Nil{}, cap, slots), [Ro.Say.begin{i}], 0n, Nil{}))

# for any limits
def ends(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +cap: Nat, +slots: U32, +n: Nat, +c: Ctx, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +vs: Vs(),
  begin: begun(F(c), cap, slots, a, b, i, rs), d: {Rl.is_done(loop(cap, slots, n, a, b, x, i, rs, vs)) == True{} : Bool}) -> Ends(cap, slots, a, b, x, i, rs, loop(cap, slots, n, a, b, x, i, rs, vs)):
  ends.of(cap, slots, a, b, x, i, rs, loop(cap, slots, n, a, b, x, i, rs, vs), Be.whole(~Ctx, ~F, ~facts, cap, slots, n, c, a, b, x, i, rs, Rl.Seen.fate(vs), begin, Be.first(i), d))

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

def with(~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F), +cap: Nat, +slots: U32, +n: Nat, +a: I.X, +b: I.X, +x: I.X, +i: T.Bytes(), +rs: Si.Bytes(), +vs: Vs(),
  begin: Sigma<Ctx, c => begun(F(c), cap, slots, a, b, i, rs)>, d: {Rl.is_done(loop(cap, slots, n, a, b, x, i, rs, vs)) == True{} : Bool}) -> Ends(cap, slots, a, b, x, i, rs, loop(cap, slots, n, a, b, x, i, rs, vs)):
  (+c, h) = begin
  ends(~Ctx, ~F, ~facts, cap, slots, n, c, a, b, x, i, rs, vs, h, d)

# LEMMA: the law, when the link gives what it owes
def given(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~size_a: Da -> Sa, ~size_b: Db -> Sb,
  ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~names: Fs.Prog -> Bo.Names, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X,
  ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b), ~Ctx: Data, ~F: Ctx -> Si.Bytes() -> X.P() -> Type, ~facts: Ma.FF(~Ctx, ~F),
  begins: Begins(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~size_a, ~size_b, ~start_a, ~start_b, ~read_a, ~read_b, ~drive_a, ~drive_b, ~names, ~into_a, ~into_b, ~Ctx, ~F)) -> X.Coordinator.is_link(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~size_a, ~size_b, ~start_a, ~start_b, ~read_a, ~read_b, ~drive_a, ~drive_b, ~names, ~into_a, ~into_b, ~is_a, ~is_b):
  +q => +p => +wa => +wb => ra => rb => +da => +db => +fa => +fb => +x => +i => +rs => +vs => +f => +done =>
    with(~Ctx, ~F, ~facts, St.cap(), St.slots(), f, into_a(fa)(start_a(wa)(da)), into_b(fb)(start_b(wb)(db)), x, i, rs, vs, begins(q)(p)(wa)(wb)(ra)(rb)(da)(db)(fa)(fb)(i)(rs), done)

# A use with two WASM machines, since a template that nothing uses is not checked. This F holds of no pair
def use.given(begins: Begins(~W.Wasm.Engine, ~W.Wasm.Engine, ~Unit, ~Unit, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~X.use.size, ~X.use.size, ~Wh.Wasm.resident, ~Wh.Wasm.resident,
    ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~X.use.none,
    ~(f => w => I.X.wasm{f, w}), ~(f => w => I.X.wasm{f, w}), ~Unit, ~Si.use.F)) -> X.use.is_link():
  given(~W.Wasm.Engine, ~W.Wasm.Engine, ~Unit, ~Unit, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~X.use.size, ~X.use.size, ~Wh.Wasm.resident, ~Wh.Wasm.resident,
    ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~X.use.none,
    ~(f => w => I.X.wasm{f, w}), ~(f => w => I.X.wasm{f, w}), ~X.use.into(), ~X.use.into(), ~Unit, ~Si.use.F, ~Ma.use.facts, begins)
