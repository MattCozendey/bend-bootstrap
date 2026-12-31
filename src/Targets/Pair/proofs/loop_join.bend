# The loop of a pair, from its two roles and the link
# ===================================================
#
# LEMMAS right, asks, ends: Loop.right, Loop.asks and Loop.ends of right_loop.bend. PREMISES: the pair of nest.bend is a right main (Whole, what Pair.is_role
# says of the two roles), and the loop does what this pair does with its user (Link). In between is user_right.bend.
#
# P5 of the pair has one fuel for each number of choices, and the link says only how many there are at most. So ends takes the most over all these numbers,
# and needs the pair once for each (Copies).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Book/impl.bend as Bk
import ../../../Session/impl.bend as Sn
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R0
import ../../Wasm/spec.bend as Ws
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../Model/host.bend as Hs
import ../Model/raw.bend as Raw
import ../Model/raw_loop.bend as Rl
import ../instances.bend as I
import ../steps.bend as St
import ../body.bend as Bo
import ../role.bend as Ro
import ../nest.bend as N
import ../names.bend as Na
import ../right.bend as Ri
import ./right_facts.bend as Rf
import ./right_loop.bend as L
import ./user_right.bend as U
import ./top_exact.bend as Te
import ./trace_asked.bend as Ta

def Le(+a: Nat, +b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Cs() -> Data:
  List<&2, N.Choice>

def Many(cs: Cs()) -> Nat:
  List.length(&2, N.Choice, cs)

def Seens(vs: List<&2, Raw.Raw.Seen>) -> Nat:
  List.length(&2, Raw.Raw.Seen, vs)

# The premises
# ------------

# PREMISE: the pair is a right main
def Whole(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes()) -> Type:
  Ro.Role.is_right(~N.Driver<W.Wasm.Engine, H>, ~N.Size<Word(64n), Z>, ~N.Both<Wh.Wasm.Resident, B>, ~N.Driver.size(~W.Wasm.Engine, ~H, ~Word(64n), ~Z, ~Ws.Engine.pages, ~size), ~N.Both.start(~W.Wasm.Engine, ~H, ~Wh.Wasm.Resident, ~B, ~Wh.Wasm.resident, ~start), ~N.Both.read(~Wh.Wasm.Resident, ~B), ~N.Both.drive(~Wh.Wasm.Resident, ~B, ~Wh.Wasm.read, ~read, ~Wh.Wasm.drive, ~drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}),
    ~R0.Reach.never{}, ~R0.Reach.always{}, ~names, True{}, N.Both.program(True{}, a, b), q, p)

def Copies(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Whole(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p) & Copies(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, m)

# the pair with its user, for n steps
def Ses(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +n: Nat, +f: Nat, +m: W.Wasm.Engine, +h: H, +cs: Cs()) -> Te.Run:
  Te.session(~N.Both<Wh.Wasm.Resident, B>, ~N.Both.read(~Wh.Wasm.Resident, ~B), ~N.Both.drive(~Wh.Wasm.Resident, ~B, ~Wh.Wasm.read, ~read, ~Wh.Wasm.drive, ~drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), n, f, N.Both.start(~W.Wasm.Engine, ~H, ~Wh.Wasm.Resident, ~B, ~Wh.Wasm.resident, ~start)(N.Both.program(True{}, a, b), N.Driver{m, h, cs, St.cap(), St.slots()}), U.row.first(i), rs, Nil{})

def Of(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +n: Nat, +f: Nat, d: Ri.Driver<H>, +cs: Cs()) -> Te.Run:
  match d:
    case Ri.Driver{_, +m, +h, _, _}: Ses(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, i, rs, n, f, m, h, cs)

# the ordinary program, for the requests of the pair
def Ord(+f: Nat, +w: T.Bytes(), +e: W.Wasm.Engine) -> I.X:
  L.Ordinary(f, w, e)

# PREMISE: for each run of the loop there are choices of the pair, and the pair does the same (Coordinator.is_exact of top_exact.bend says it, link.of)
def Link(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes()) -> Type:
  @+f: Nat -> @+g: Nat -> @+i: T.Bytes() -> @+rs: Rf.Bs() -> @+d: Ri.Driver<H> ->
    Sigma<Cs(), cs => Sigma<Nat, n => Le(Many(cs), Te.Most(Seens(Ri.Driver.seen(~H, d)), Rf.Len(rs))) &
      Te.Run.is(Of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, i, rs, n, f, d, cs), L.Loop(~H, ~machine, w, a, b, f, g, i, rs, d), L.Sent(~H, ~machine, w, a, b, f, g, i, rs, d), g, n, Ord(f, w, L.Engine.of(~H, d)), i, rs)>>

# P5 of the pair for the drivers of the size m
def Due(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +m: N.Size<Word(64n), Z>) -> Type:
  Sigma<Nat, steps => Sigma<Nat, most => @+long: Nat -> Sigma<Nat, fuel => @+n: Nat -> @+d: N.Driver<W.Wasm.Engine, H> -> {Nat.is_le(steps, n) == True{} : Bool} -> {N.Driver.size(~W.Wasm.Engine, ~H, ~Word(64n), ~Z, ~Ws.Engine.pages, ~size)(d) == m : N.Size<Word(64n), Z>} ->
    Ro.Role.goes(~N.Both<Wh.Wasm.Resident, B>, ~N.Both.read(~Wh.Wasm.Resident, ~B), ~N.Both.drive(~Wh.Wasm.Resident, ~B, ~Wh.Wasm.read, ~read, ~Wh.Wasm.drive, ~drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), ~R0.Reach.never{}, ~R0.Reach.always{}, n, Ro.Run{q, p, i, rs}, True{}, Ro.Due{True{}, fuel, long, most}, names(q), N.Both.start(~W.Wasm.Engine, ~H, ~Wh.Wasm.Resident, ~B, ~Wh.Wasm.resident, ~start)(N.Both.program(True{}, a, b), d), Ro.Talk.new(True{}, rs))>>>

def Parts(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs()) -> Type:
  (@+n: Nat -> @+d: N.Driver<W.Wasm.Engine, H> -> Ro.Role.goes(~N.Both<Wh.Wasm.Resident, B>, ~N.Both.read(~Wh.Wasm.Resident, ~B), ~N.Both.drive(~Wh.Wasm.Resident, ~B, ~Wh.Wasm.read, ~read, ~Wh.Wasm.drive, ~drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), ~R0.Reach.never{}, ~R0.Reach.always{}, n, Ro.Run{q, p, i, rs}, True{}, Ro.Due{False{}, 0n, 0n, 0n}, names(q), N.Both.start(~W.Wasm.Engine, ~H, ~Wh.Wasm.Resident, ~B, ~Wh.Wasm.resident, ~start)(N.Both.program(True{}, a, b), d), Ro.Talk.new(True{}, rs))) & (@+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: N.Size<Word(64n), Z> -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> Due(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, i, rs, m))

def part.safe(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), h: Parts(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, i, rs)) -> (@+n: Nat -> @+d: N.Driver<W.Wasm.Engine, H> -> Ro.Role.goes(~N.Both<Wh.Wasm.Resident, B>, ~N.Both.read(~Wh.Wasm.Resident, ~B), ~N.Both.drive(~Wh.Wasm.Resident, ~B, ~Wh.Wasm.read, ~read, ~Wh.Wasm.drive, ~drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), ~R0.Reach.never{}, ~R0.Reach.always{}, n, Ro.Run{q, p, i, rs}, True{}, Ro.Due{False{}, 0n, 0n, 0n}, names(q), N.Both.start(~W.Wasm.Engine, ~H, ~Wh.Wasm.Resident, ~B, ~Wh.Wasm.resident, ~start)(N.Both.program(True{}, a, b), d), Ro.Talk.new(True{}, rs))):
  (x, _) = h
  x

def part.due(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), h: Parts(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, i, rs)) -> (@+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: N.Size<Word(64n), Z> -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> Due(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, i, rs, m)):
  (_, y) = h
  y

# The loop is right
# -----------------

def told.of(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +n: Nat, +f: Nat, d: Ri.Driver<H>, +cs: Cs(), h: Whole(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p)) ->
  U.Told(p, i, rs, False{}, Of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, i, rs, n, f, d, cs)):
  match d:
    case Ri.Driver{_, +m, +h1, _, _}:
      U.user.safe(~N.Both<Wh.Wasm.Resident, B>, ~N.Both.read(~Wh.Wasm.Resident, ~B), ~N.Both.drive(~Wh.Wasm.Resident, ~B, ~Wh.Wasm.read, ~read, ~Wh.Wasm.drive, ~drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), ~R0.Reach.never{}, ~R0.Reach.always{}, n, f, q, p, i, rs, names(q), N.Both.start(~W.Wasm.Engine, ~H, ~Wh.Wasm.Resident, ~B, ~Wh.Wasm.resident, ~start)(N.Both.program(True{}, a, b), N.Driver{m, h1, cs, St.cap(), St.slots()}),
        part.safe(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, i, rs, h(i)(rs))(n)(N.Driver{m, h1, cs, St.cap(), St.slots()}))

def Good(+p: T.Bytes(), +w: T.Bytes(), +f: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +e: W.Wasm.Engine, +loop: Oc.Outcome) -> Type:
  Either<{loop == Oc.Outcome.not_done{} : Oc.Outcome}, Either<L.Trace(p, i, rs, loop), L.Replay(p, w, f, i, rs, e, loop)>>

def good.end(o: Oc.Outcome, +qs: Rf.Bs(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +w: T.Bytes(), +f: Nat, +e: W.Wasm.Engine, +loop: Oc.Outcome, x: {loop == Te.End.outcome(o, qs, Ord(f, w, e), i, rs) : Oc.Outcome}, a: Rf.Asked(p, i, rs, qs), t: U.Fate(p, i, rs, False{}, qs, o)) ->
  Good(p, w, f, i, rs, e, loop):
  match o:
    case Oc.Outcome.halt{_, +bs}: Inr{Inl{(Sn.Session.Trace.halt{qs, bs}, (x, t))}}
    case Oc.Outcome.yield{_}: Inr{Inl{(Sn.Session.Trace.yield{qs}, (x, t))}}
    case Oc.Outcome.not_done{}: Inl{x}
    case Oc.Outcome.out_of_memory{}: Inr{Inr{(qs, (x, (t, a)))}}
    case Oc.Outcome.out_of_stack{}: Inr{Inr{(qs, (x, (t, a)))}}
    case Oc.Outcome.refused{}: Inr{Inr{(qs, (x, (t, a)))}}
    case Oc.Outcome.no_result{}: Inr{Inr{(qs, (x, (t, a)))}}
    case Oc.Outcome.unsupported{}: Inr{Inr{(qs, (x, (t, a)))}}
    case Oc.Outcome.trap{}: Inr{Inr{(qs, (x, (t, a)))}}

def good.of(x: Te.Run, +n: Nat, +f: Nat, +g: Nat, +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +w: T.Bytes(), +e: W.Wasm.Engine, +loop: Oc.Outcome, +sent: Rf.Bs(), y: Te.Run.is(x, loop, sent, g, n, Ord(f, w, e), i, rs), t: U.Told(p, i, rs, False{}, x)) -> Good(p, w, f, i, rs, e, loop):
  match x y t:
    case Te.Run.end{+qs, +o} Tuple{z, _} Tuple{a, Tuple{_, u}}: good.end(o, qs, p, i, rs, w, f, e, loop, z, a, u)
    case Te.Run.short{_} Tuple{z, _} _: Inl{z}
    case Te.Run.other{} z _: Empty.absurd(Good(p, w, f, i, rs, e, loop), z)

def right.at(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: Ri.Driver<H>,
  link: Sigma<Cs(), cs => Sigma<Nat, n => Le(Many(cs), Te.Most(Seens(Ri.Driver.seen(~H, d)), Rf.Len(rs))) & Te.Run.is(Of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, i, rs, n, f, d, cs), L.Loop(~H, ~machine, w, a, b, f, g, i, rs, d), L.Sent(~H, ~machine, w, a, b, f, g, i, rs, d), g, n, Ord(f, w, L.Engine.of(~H, d)), i, rs)>>,
  whole: Whole(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p)) -> Good(p, w, f, i, rs, L.Engine.of(~H, d), L.Loop(~H, ~machine, w, a, b, f, g, i, rs, d)):
  (+cs, l1) = link
  (+n, l2) = l1
  (_, y) = l2
  good.of(Of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, i, rs, n, f, d, cs), n, f, g, p, i, rs, w, L.Engine.of(~H, d), L.Loop(~H, ~machine, w, a, b, f, g, i, rs, d), L.Sent(~H, ~machine, w, a, b, f, g, i, rs, d), y, told.of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, i, rs, n, f, d, cs, whole))

# LEMMA
def right(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), link: Link(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, w, a, b), whole: Whole(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p)) -> L.Loop.right(~H, ~machine, w, a, b, p):
  +f => +g => +i => +rs => +d => right.at(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, w, a, b, q, p, f, g, i, rs, d, link(f)(g)(i)(rs)(d), whole)

# The requests
# ------------

def Sees(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +sent: Rf.Bs()) -> Type:
  Rf.Yes(Nat.is_le(Rf.Len(sent), 1n+Rf.Len(rs))) & Rf.Asked(p, i, rs, sent)


def sees.trace(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Sn.Session.Trace, +g: Rf.Gives(p, i, rs, tr)) -> Sees(p, i, rs, Ta.Reqs(tr)):
  (Ta.short(p, i, rs, tr, g), Ta.asked(p, i, rs, tr, g))

def ran.of(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Sn.Session.Trace, h: Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>) -> Sees(p, i, rs, Ta.Reqs(tr)):
  (+ns, +g) = h
  sees.trace(p, i, rs, tr, (ns, g))

def ran(+f: Nat, +w: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +e: W.Wasm.Engine, +qs: Rf.Bs(), +l: Rf.Yes(Nat.is_le(Rf.Len(qs), Rf.Len(rs))), a: Rf.Asked(p, i, rs, qs), wrong: Rf.Right.wrong(w, p), wrong2: Rf.Right.wrong(w, p), +tr: Sn.Session.Trace,
  +v: {Wh.Wasm.restore(f, w, i, rs, e, qs) == T.Outcome.of(tr) : Oc.Outcome}) -> Sees(p, i, rs, Ta.Reqs(tr)):
  ran.of(p, i, rs, tr, wrong2(f)(i)(rs)(e)(tr)(Equal.trans(Oc.Outcome, W.Wasm.run_session(f, w, i, rs, e), Wh.Wasm.restore(f, w, i, rs, e, qs), T.Outcome.of(tr),
    Equal.sym(Oc.Outcome, Wh.Wasm.restore(f, w, i, rs, e, qs), W.Wasm.run_session(f, w, i, rs, e), Rf.replay(f, w, ds, p, known, i, rs, e, qs, l, a, wrong)), v)))

# v: what the ordinary program gives after the requests qs
def again(v: Oc.Outcome, +f: Nat, +w: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +e: W.Wasm.Engine, +qs: Rf.Bs(), +l: Rf.Yes(Nat.is_le(Rf.Len(qs), Rf.Len(rs))), a: Rf.Asked(p, i, rs, qs), wrong: Rf.Right.wrong(w, p), wrong2: Rf.Right.wrong(w, p),
  +ev: {Wh.Wasm.restore(f, w, i, rs, e, qs) == v : Oc.Outcome}) -> Sees(p, i, rs, Te.End.sent(v, qs)):
  match v:
    case Oc.Outcome.halt{+as, +out}: ran(f, w, p, i, rs, ds, known, e, qs, l, a, wrong, wrong2, Sn.Session.Trace.halt{as, out}, ev)
    case Oc.Outcome.yield{+as}: ran(f, w, p, i, rs, ds, known, e, qs, l, a, wrong, wrong2, Sn.Session.Trace.yield{as}, ev)
    case Oc.Outcome.out_of_memory{}: (K.le.succ(Rf.Len(qs), Rf.Len(rs), l), a)
    case Oc.Outcome.out_of_stack{}: (K.le.succ(Rf.Len(qs), Rf.Len(rs), l), a)
    case Oc.Outcome.refused{}: (K.le.succ(Rf.Len(qs), Rf.Len(rs), l), a)
    case Oc.Outcome.no_result{}: (K.le.succ(Rf.Len(qs), Rf.Len(rs), l), a)
    case Oc.Outcome.unsupported{}: (K.le.succ(Rf.Len(qs), Rf.Len(rs), l), a)
    case Oc.Outcome.trap{}: (K.le.succ(Rf.Len(qs), Rf.Len(rs), l), a)
    case Oc.Outcome.not_done{}: (K.le.succ(Rf.Len(qs), Rf.Len(rs), l), a)

def sees.end(o: Oc.Outcome, +f: Nat, +w: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +e: W.Wasm.Engine, +qs: Rf.Bs(), +l: Rf.Yes(Nat.is_le(Rf.Len(qs), 1n+Rf.Len(rs))), a: Rf.Asked(p, i, rs, qs), t: U.Fate(p, i, rs, False{}, qs, o), wrong: Rf.Right.wrong(w, p), wrong2: Rf.Right.wrong(w, p)) ->
  Sees(p, i, rs, Te.End.sent(Te.End.outcome(o, qs, Ord(f, w, e), i, rs), qs)):
  match o:
    case Oc.Outcome.halt{_, _}: (l, a)
    case Oc.Outcome.yield{_}: (l, a)
    case Oc.Outcome.not_done{}: (l, a)
    case Oc.Outcome.out_of_memory{}: again(Wh.Wasm.restore(f, w, i, rs, e, qs), f, w, p, i, rs, ds, known, e, qs, t, a, wrong, wrong2, {==})
    case Oc.Outcome.out_of_stack{}: again(Wh.Wasm.restore(f, w, i, rs, e, qs), f, w, p, i, rs, ds, known, e, qs, t, a, wrong, wrong2, {==})
    case Oc.Outcome.refused{}: again(Wh.Wasm.restore(f, w, i, rs, e, qs), f, w, p, i, rs, ds, known, e, qs, t, a, wrong, wrong2, {==})
    case Oc.Outcome.no_result{}: again(Wh.Wasm.restore(f, w, i, rs, e, qs), f, w, p, i, rs, ds, known, e, qs, t, a, wrong, wrong2, {==})
    case Oc.Outcome.unsupported{}: again(Wh.Wasm.restore(f, w, i, rs, e, qs), f, w, p, i, rs, ds, known, e, qs, t, a, wrong, wrong2, {==})
    case Oc.Outcome.trap{}: again(Wh.Wasm.restore(f, w, i, rs, e, qs), f, w, p, i, rs, ds, known, e, qs, t, a, wrong, wrong2, {==})

def sees.of(x: Te.Run, +n: Nat, +f: Nat, +g: Nat, +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +w: T.Bytes(), +e: W.Wasm.Engine, +loop: Oc.Outcome, +sent: Rf.Bs(), y: Te.Run.is(x, loop, sent, g, n, Ord(f, w, e), i, rs), t: U.Told(p, i, rs, False{}, x), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, wrong: Rf.Right.wrong(w, p), wrong2: Rf.Right.wrong(w, p)) -> Sees(p, i, rs, sent):
  match x y t:
    case Te.Run.end{+qs, +o} Tuple{+e1, +e2} Tuple{a, Tuple{+l, u}}:
      %Equal.sym(Rf.Bs(), sent, Te.End.sent(loop, qs), e2) : Sees(p, i, rs, _)
      %Equal.sym(Oc.Outcome, loop, Te.End.outcome(o, qs, Ord(f, w, e), i, rs), e1) : Sees(p, i, rs, Te.End.sent(_, qs))
      sees.end(o, f, w, p, i, rs, ds, known, e, qs, l, a, u, wrong, wrong2)
    case Te.Run.short{+qs} Tuple{_, Tuple{+e2, _}} Tuple{a, Tuple{l, _}}: %Equal.sym(Rf.Bs(), sent, qs, e2) : Sees(p, i, rs, _); (K.le.succ(Rf.Len(qs), Rf.Len(rs), l), a)
    case Te.Run.other{} z _: Empty.absurd(Sees(p, i, rs, sent), z)

def asks.at(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +f: Nat, +g: Nat, +i: T.Bytes(), +rs: Rf.Bs(), +d: Ri.Driver<H>,
  link: Sigma<Cs(), cs => Sigma<Nat, n => Le(Many(cs), Te.Most(Seens(Ri.Driver.seen(~H, d)), Rf.Len(rs))) & Te.Run.is(Of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, i, rs, n, f, d, cs), L.Loop(~H, ~machine, w, a, b, f, g, i, rs, d), L.Sent(~H, ~machine, w, a, b, f, g, i, rs, d), g, n, Ord(f, w, L.Engine.of(~H, d)), i, rs)>>,
  whole: Whole(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, wrong: Rf.Right.wrong(w, p), wrong2: Rf.Right.wrong(w, p)) -> Sees(p, i, rs, L.Sent(~H, ~machine, w, a, b, f, g, i, rs, d)):
  (+cs, l1) = link
  (+n, l2) = l1
  (_, y) = l2
  sees.of(Of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, i, rs, n, f, d, cs), n, f, g, p, i, rs, w, L.Engine.of(~H, d), L.Loop(~H, ~machine, w, a, b, f, g, i, rs, d), L.Sent(~H, ~machine, w, a, b, f, g, i, rs, d), y, told.of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, i, rs, n, f, d, cs, whole), ds, known, wrong, wrong2)

# LEMMA
def asks(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), link: Link(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, w, a, b), whole: Whole(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, wrong: Rf.Right.wrong(w, p), wrong2: Rf.Right.wrong(w, p)) -> L.Loop.asks(~H, ~machine, w, a, b, p):
  +f => +g => +i => +rs => +d => asks.at(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, w, a, b, q, p, f, g, i, rs, d, link(f)(g)(i)(rs)(d), whole, ds, known, wrong, wrong2)

# The end
# -------

# with k choices, n steps from steps on and a fuel from fuel on are enough
def Enough(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, +k: Nat, +steps: Nat, +fuel: Nat) -> Type:
  @+n: Nat -> @+f: Nat -> @+m: W.Wasm.Engine -> @+h: H -> @+cs: Cs() -> Le(steps, n) -> Le(fuel, f) -> {Ws.Engine.pages(m) == mo : Word(64n)} -> {size(h) == z : Z} -> {Many(cs) == k : Nat} ->
    U.Told(p, i, rs, True{}, Ses(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, i, rs, n, f, m, h, cs))

def sized(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +m: W.Wasm.Engine, +h: H, +cs: Cs(), +mo: Word(64n), +z: Z, +k: Nat, +e1: {Ws.Engine.pages(m) == mo : Word(64n)}, +e2: {size(h) == z : Z}, +e3: {Many(cs) == k : Nat}) ->
  {N.Driver.size(~W.Wasm.Engine, ~H, ~Word(64n), ~Z, ~Ws.Engine.pages, ~size)(N.Driver{m, h, cs, St.cap(), St.slots()}) == N.Size{mo, z, k, St.cap()} : N.Size<Word(64n), Z>}:
  %e1 : {N.Size{Ws.Engine.pages(m), size(h), Many(cs), St.cap()} == N.Size{_, z, k, St.cap()} : N.Size<Word(64n), Z>}
  %e2 : {N.Size{Ws.Engine.pages(m), size(h), Many(cs), St.cap()} == N.Size{Ws.Engine.pages(m), _, k, St.cap()} : N.Size<Word(64n), Z>}
  %e3 : {N.Size{Ws.Engine.pages(m), size(h), Many(cs), St.cap()} == N.Size{Ws.Engine.pages(m), size(h), _, St.cap()} : N.Size<Word(64n), Z>}
  {==}

def One(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, +k: Nat) -> Type:
  Sigma<Nat, steps => Sigma<Nat, fuel => Enough(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k, steps, fuel)>>

def Fueled(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, +q: Fs.Prog, +k: Nat, +steps: Nat, +most: Nat) -> Type:
  Sigma<Nat, fuel => @+n: Nat -> @+d: N.Driver<W.Wasm.Engine, H> -> Le(steps, n) -> {N.Driver.size(~W.Wasm.Engine, ~H, ~Word(64n), ~Z, ~Ws.Engine.pages, ~size)(d) == N.Size{mo, z, k, St.cap()} : N.Size<Word(64n), Z>} ->
    Ro.Role.goes(~N.Both<Wh.Wasm.Resident, B>, ~N.Both.read(~Wh.Wasm.Resident, ~B), ~N.Both.drive(~Wh.Wasm.Resident, ~B, ~Wh.Wasm.read, ~read, ~Wh.Wasm.drive, ~drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), ~R0.Reach.never{}, ~R0.Reach.always{}, n, Ro.Run{q, p, i, rs}, True{}, Ro.Due{True{}, fuel, U.Long(i, rs), most}, names(q), N.Both.start(~W.Wasm.Engine, ~H, ~Wh.Wasm.Resident, ~B, ~Wh.Wasm.resident, ~start)(N.Both.program(True{}, a, b), d), Ro.Talk.new(True{}, rs))>

def one.fuel(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, +q: Fs.Prog, +k: Nat, +steps: Nat, +most: Nat, h: Fueled(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, q, k, steps, most)) -> One(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k):
  (+fuel, go) = h
  (steps, (fuel, +n => +f => +m => +h1 => +cs => l1 => +l2 => +e1 => +e2 => +e3 =>
    U.user.ends(~N.Both<Wh.Wasm.Resident, B>, ~N.Both.read(~Wh.Wasm.Resident, ~B), ~N.Both.drive(~Wh.Wasm.Resident, ~B, ~Wh.Wasm.read, ~read, ~Wh.Wasm.drive, ~drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), ~R0.Reach.never{}, ~R0.Reach.always{}, n, f, q, p, i, rs, fuel, most, names(q), N.Both.start(~W.Wasm.Engine, ~H, ~Wh.Wasm.Resident, ~B, ~Wh.Wasm.resident, ~start)(N.Both.program(True{}, a, b), N.Driver{m, h1, cs, St.cap(), St.slots()}), l2,
      go(n)(N.Driver{m, h1, cs, St.cap(), St.slots()})(l1)(sized(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, m, h1, cs, mo, z, k, e1, e2, e3)))))

def one.due(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, +q: Fs.Prog, +k: Nat, h: Due(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, i, rs, N.Size{mo, z, k, St.cap()})) -> One(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k):
  (+steps, h1) = h
  (+most, h2) = h1
  one.fuel(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, q, k, steps, most, h2(U.Long(i, rs)))

def one.of(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, +q: Fs.Prog, +k: Nat, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +g: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, whole: Whole(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p)) -> One(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k):
  one.due(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, q, k, part.due(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, i, rs, whole(i)(rs))(ns)(tr)(N.Size{mo, z, k, St.cap()})(g))

def enough.up(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, +k: Nat, +s1: Nat, +f1: Nat, +s2: Nat, +f2: Nat, +ls: Le(s1, s2), +lf: Le(f1, f2), h: Enough(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k, s1, f1)) -> Enough(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k, s2, f2):
  +n => +f => +m => +h1 => +cs => l1 => l2 => e1 => e2 => e3 => h(n)(f)(m)(h1)(cs)(K.le.trans(s1, s2, n, ls, l1))(K.le.trans(f1, f2, f, lf, l2))(e1)(e2)(e3)

# for each number of choices up to k
def All(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, k: Nat, +steps: Nat, +fuel: Nat) -> Type:
  match k:
    case 0n: Enough(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, 0n, steps, fuel)
    case 1n+(+j): Enough(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, 1n+j, steps, fuel) & All(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, j, steps, fuel)

def all.up(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, k: Nat, +s1: Nat, +f1: Nat, +s2: Nat, +f2: Nat, +ls: Le(s1, s2), +lf: Le(f1, f2), h: All(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k, s1, f1)) -> All(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k, s2, f2):
  match k h:
    case 0n x: enough.up(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, 0n, s1, f1, s2, f2, ls, lf, x)
    case 1n+(+j) Tuple{x, y}: (enough.up(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, 1n+j, s1, f1, s2, f2, ls, lf, x), all.up(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, j, s1, f1, s2, f2, ls, lf, y))

def Most(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, +k: Nat) -> Type:
  Sigma<Nat, steps => Sigma<Nat, fuel => All(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k, steps, fuel)>>

def most.join(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, +j: Nat, x: One(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, 1n+j), y: Most(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, j)) -> Most(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, 1n+j):
  (+s1, x1) = x
  (+f1, x2) = x1
  (+s2, y1) = y
  (+f2, y2) = y1
  (Nat.add(s1, s2), (Nat.add(f1, f2), (enough.up(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, 1n+j, s1, f1, Nat.add(s1, s2), Nat.add(f1, f2), K.le.add(s1, s2), K.le.add(f1, f2), x2),
    all.up(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, j, s2, f2, Nat.add(s1, s2), Nat.add(f1, f2), K.le.right(s1, s2), K.le.right(f1, f2), y2))))

def most.of(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, +q: Fs.Prog, k: Nat, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +g: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, h: Copies(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, 1n+k)) -> Most(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k):
  match k h:
    case 0n Tuple{x, _}: one.of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, q, 0n, ns, tr, g, x)
    case 1n+(+j) Tuple{x, y}: most.join(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, j, one.of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, q, 1n+j, ns, tr, g, x), most.of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, q, j, ns, tr, g, y))

def last.is(k: Nat, m: Nat, l: Le(k, 1n+m), e: {Nat.is_le(k, m) == False{} : Bool}) -> {1n+m == k : Nat}:
  match k m:
    case 0n +n: K.ft({1n+n == 0n : Nat}, (%K.le.of_zero(n) : {_ == False{} : Bool}; e))
    case 1n++j 0n: Equal.cong(Nat, Nat, x => 1n+x, 0n, j, Equal.sym(Nat, j, 0n, K.le.zero(j, l)))
    case 1n++j 1n++n: Equal.cong(Nat, Nat, x => 1n+x, 1n+n, j, last.is(j, n, l, e))

def all.pick(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, small: Bool, +j: Nat, +steps: Nat, +fuel: Nat, +k: Nat, +l: Le(k, 1n+j), +e: {Nat.is_le(k, j) == small : Bool}, x: Enough(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, 1n+j, steps, fuel), y: Le(k, j) -> Enough(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k, steps, fuel)) ->
  Enough(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k, steps, fuel):
  match small:
    case True{}: y(e)
    case False{}: %last.is(k, j, l, e) : Enough(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, _, steps, fuel); x

def all.get(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, top: Nat, +steps: Nat, +fuel: Nat, h: All(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, top, steps, fuel), +k: Nat, +l: Le(k, top)) -> Enough(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, k, steps, fuel):
  match top h:
    case 0n x: %Equal.sym(Nat, k, 0n, K.le.zero(k, l)) : Enough(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, _, steps, fuel); x
    case 1n+(+j) Tuple{x, y}: all.pick(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, Nat.is_le(k, j), j, steps, fuel, k, l, {==}, x, l2 => all.get(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, j, steps, fuel, y, k, l2))

# at the end the loop is done, or the ordinary program goes on
def Over(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +w: T.Bytes(), +f: Nat, +e: W.Wasm.Engine, +loop: Oc.Outcome) -> Type:
  Either<Rf.Yes(Rl.is_done(loop)), L.Replay(p, w, f, i, rs, e, loop)>

def over.end(o: Oc.Outcome, +qs: Rf.Bs(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +w: T.Bytes(), +f: Nat, +e: W.Wasm.Engine, +loop: Oc.Outcome, x: {loop == Te.End.outcome(o, qs, Ord(f, w, e), i, rs) : Oc.Outcome}, a: Rf.Asked(p, i, rs, qs), t: U.Fate(p, i, rs, True{}, qs, o)) ->
  Over(p, i, rs, w, f, e, loop):
  match o:
    case Oc.Outcome.halt{_, +bs}: Inl{(%Equal.sym(Oc.Outcome, loop, Oc.Outcome.halt{qs, bs}, x) : Rf.Yes(Rl.is_done(_)); {==})}
    case Oc.Outcome.yield{_}: Inl{(%Equal.sym(Oc.Outcome, loop, Oc.Outcome.yield{qs}, x) : Rf.Yes(Rl.is_done(_)); {==})}
    case Oc.Outcome.not_done{}:
      (_, no) = t
      K.ft(Over(p, i, rs, w, f, e, loop), no)
    case Oc.Outcome.out_of_memory{}: Inr{(qs, (x, (t, a)))}
    case Oc.Outcome.out_of_stack{}: Inr{(qs, (x, (t, a)))}
    case Oc.Outcome.refused{}: Inr{(qs, (x, (t, a)))}
    case Oc.Outcome.no_result{}: Inr{(qs, (x, (t, a)))}
    case Oc.Outcome.unsupported{}: Inr{(qs, (x, (t, a)))}
    case Oc.Outcome.trap{}: Inr{(qs, (x, (t, a)))}

def add.back(a: Nat, +b: Nat, +c: Nat, h: Le(Nat.add(a, b), Nat.add(a, c))) -> Le(b, c):
  match a:
    case 0n: h
    case 1n++m: add.back(m, b, c, h)

def mul.lt(+c: Nat, a: Nat, b: Nat, h: Le(Nat.mul(a, 1n+c), Nat.mul(b, 1n+c))) -> Le(a, b):
  match a b:
    case 0n +n: K.le.of_zero(n)
    case 1n++m 0n: K.ff(Le(1n+m, 0n), h)
    case 1n++m 1n++n: mul.lt(c, m, n, add.back(1n+c, Nat.mul(m, 1n+c), Nat.mul(n, 1n+c), h))

def mul.back(+steps: Nat, +n: Nat, +l: Le(Nat.mul(2n+steps, Te.Cost()), Nat.mul(1n+n, Te.Cost()))) -> Le(steps, n):
  K.le.trans(steps, 1n+steps, n, K.le.succ(steps, steps, K.le.refl(steps)), mul.lt(Nat.sub(Te.Cost(), 1n), 2n+steps, 1n+n,
    l))

# too few requests of the loop for a pair that is not at its end
def few(+n: Nat, +steps: Nat, -G: Type, +l: Le(Nat.mul(2n+steps, Te.Cost()), Nat.mul(1n+n, Te.Cost())), h: {Nat.is_le(steps, n) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Nat.is_le(steps, n), False{}, Equal.sym(Bool, Nat.is_le(steps, n), True{}, mul.back(steps, n, l)), h))

def told.as(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), -a: Te.Run, -b: Te.Run, e: {a == b : Te.Run}, h: U.Told(p, i, rs, True{}, a)) -> U.Told(p, i, rs, True{}, b):
  %e : U.Told(p, i, rs, True{}, _)
  h

def due.short(+p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +qs: Rf.Bs(), -G: Type, h: U.Told(p, i, rs, True{}, Te.Run.short{qs})) -> G:
  (_, h1) = h
  (_, no) = h1
  K.ft(G, no)

def over.told(o: Oc.Outcome, +qs: Rf.Bs(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +w: T.Bytes(), +f: Nat, +e: W.Wasm.Engine, +loop: Oc.Outcome, z: {loop == Te.End.outcome(o, qs, Ord(f, w, e), i, rs) : Oc.Outcome}, t: U.Told(p, i, rs, True{}, Te.Run.end{qs, o})) -> Over(p, i, rs, w, f, e, loop):
  (a, t1) = t
  (_, u) = t1
  over.end(o, qs, p, i, rs, w, f, e, loop, z, a, u)

# x: the session after n steps, x2: after steps more
def over.of(x: Te.Run, small: Bool, -xs: Nat -> Te.Run, +steps: Nat, +n: Nat, +f: Nat, +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +w: T.Bytes(), +e: W.Wasm.Engine, +loop: Oc.Outcome, +sent: Rf.Bs(), y: Te.Run.is(x, loop, sent, Nat.mul(2n+steps, Te.Cost()), n, Ord(f, w, e), i, rs),
  +es: {Nat.is_le(steps, n) == small : Bool}, +ex: {xs(n) == x : Te.Run}, stays: U.Ends(x) -> {xs(Nat.add(n, steps)) == x : Te.Run}, told: @+n1: Nat -> Le(steps, n1) -> U.Told(p, i, rs, True{}, xs(n1))) -> Over(p, i, rs, w, f, e, loop):
  match x small y:
    case Te.Run.end{+qs, +o} _ Tuple{z, _}:
      over.told(o, qs, p, i, rs, w, f, e, loop, z, told.as(p, i, rs, xs(Nat.add(n, steps)), Te.Run.end{qs, o}, stays({==}), told(Nat.add(n, steps))(K.le.right(n, steps))))
    case Te.Run.short{+qs} True{} _: due.short(p, i, rs, qs, Over(p, i, rs, w, f, e, loop), told.as(p, i, rs, xs(n), Te.Run.short{qs}, ex, told(n)(es)))
    case Te.Run.short{_} False{} Tuple{_, Tuple{_, l}}: few(n, steps, Over(p, i, rs, w, f, e, loop), l, es)
    case Te.Run.other{} _ z: Empty.absurd(Over(p, i, rs, w, f, e, loop), z)

def Size.main(~Z: Data, s: Ri.Size<Z>) -> Word(64n):
  match s:
    case Ri.Size{_, m, _, _}: m

def Size.helper(~Z: Data, s: Ri.Size<Z>) -> Z:
  match s:
    case Ri.Size{_, _, z, _}: z

def Size.seen(~Z: Data, s: Ri.Size<Z>) -> Nat:
  match s:
    case Ri.Size{_, _, _, n}: n

# the same function of the pair says what it does after n steps, and after steps more. Only one of the two is asked for
def two.runs(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +mo: Word(64n), +z: Z, +steps: Nat, +fuel: Nat, +f: Nat, +lf: Le(fuel, f), +m: W.Wasm.Engine, +h: H, +cs: Cs(),
  +em: {Ws.Engine.pages(m) == mo : Word(64n)}, +eh: {size(h) == z : Z}, +n: Nat, +e: W.Wasm.Engine, +loop: Oc.Outcome, +sent: Rf.Bs(),
  y: Te.Run.is(Ses(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, i, rs, n, f, m, h, cs), loop, sent, Nat.mul(2n+steps, Te.Cost()), n, Ord(f, w, e), i, rs), en: Enough(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, Many(cs), steps, fuel)) -> Over(p, i, rs, w, f, e, loop):
  over.of(Ses(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, i, rs, n, f, m, h, cs), Nat.is_le(steps, n), n1 => Ses(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, i, rs, n1, f, m, h, cs), steps, n, f, p, i, rs, w, e, loop, sent, y, {==}, {==},
    g => U.session.stays(~N.Both<Wh.Wasm.Resident, B>, ~N.Both.read(~Wh.Wasm.Resident, ~B), ~N.Both.drive(~Wh.Wasm.Resident, ~B, ~Wh.Wasm.read, ~read, ~Wh.Wasm.drive, ~drive, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}, ~R0.Reach.never{}), n, steps, f, N.Both.start(~W.Wasm.Engine, ~H, ~Wh.Wasm.Resident, ~B, ~Wh.Wasm.resident, ~start)(N.Both.program(True{}, a, b), N.Driver{m, h, cs, St.cap(), St.slots()}), U.row.first(i), rs, Nil{}, g),
    +n1 => +l1 => en(n1)(f)(m)(h)(cs)(l1)(lf)(em)(eh)({==}))

# LEMMA for one driver
def ends.at(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), +i: T.Bytes(), +rs: Rf.Bs(), +o: Word(64n), +mo: Word(64n), +z: Z, +seen: Nat, +steps: Nat, +fuel: Nat, +f: Nat, +lf: Le(fuel, f), d: Ri.Driver<H>, +e: {Ri.Driver.size(~H, ~Z, ~size, d) == Ri.Size{o, mo, z, seen} : Ri.Size<Z>}, all: All(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, Te.Most(seen, Rf.Len(rs)), steps, fuel), link: Sigma<Cs(), cs => Sigma<Nat, n => Le(Many(cs), Te.Most(Seens(Ri.Driver.seen(~H, d)), Rf.Len(rs))) &
      Te.Run.is(Of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, i, rs, n, f, d, cs), L.Loop(~H, ~machine, w, a, b, f, Nat.mul(2n+steps, Te.Cost()), i, rs, d), L.Sent(~H, ~machine, w, a, b, f, Nat.mul(2n+steps, Te.Cost()), i, rs, d), Nat.mul(2n+steps, Te.Cost()), n, Ord(f, w, L.Engine.of(~H, d)), i, rs)>>) ->
  Over(p, i, rs, w, f, L.Engine.of(~H, d), L.Loop(~H, ~machine, w, a, b, f, Nat.mul(2n+steps, Te.Cost()), i, rs, d)):
  match d link:
    case Ri.Driver{+eo, +m, +h, +vs, +stop} Tuple{+cs, Tuple{+n, Tuple{+l, y}}}:
      +d1 = {Ri.Driver{eo, m, h, vs, stop} : Ri.Driver<H>}
      +em = {Equal.cong(Ri.Size<Z>, Word(64n), x => Size.main(~Z, x), Ri.Driver.size(~H, ~Z, ~size, d1), Ri.Size{o, mo, z, seen}, e) : {Ws.Engine.pages(m) == mo : Word(64n)}}
      +eh = {Equal.cong(Ri.Size<Z>, Z, x => Size.helper(~Z, x), Ri.Driver.size(~H, ~Z, ~size, d1), Ri.Size{o, mo, z, seen}, e) : {size(h) == z : Z}}
      +ev = {Equal.cong(Ri.Size<Z>, Nat, x => Size.seen(~Z, x), Ri.Driver.size(~H, ~Z, ~size, d1), Ri.Size{o, mo, z, seen}, e) : {Seens(vs) == seen : Nat}}
      two.runs(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, w, a, b, p, i, rs, mo, z, steps, fuel, f, lf, m, h, cs, em, eh, n, L.Engine.of(~H, d1), L.Loop(~H, ~machine, w, a, b, f, Nat.mul(2n+steps, Te.Cost()), i, rs, d1), L.Sent(~H, ~machine, w, a, b, f, Nat.mul(2n+steps, Te.Cost()), i, rs, d1), y,
        all.get(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, Te.Most(seen, Rf.Len(rs)), steps, fuel, all, Many(cs), (%ev : Le(Many(cs), Te.Most(_, Rf.Len(rs))); l)))

def ends.most(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), link: Link(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, w, a, b), +i: T.Bytes(), +rs: Rf.Bs(), +o: Word(64n), +mo: Word(64n), +z: Z, +seen: Nat, h: Most(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, Te.Most(seen, Rf.Len(rs)))) ->
  Sigma<Nat, g => Sigma<Nat, least => @+f: Nat -> Rf.Yes(Nat.is_le(least, f)) -> @+d: Ri.Driver<H> -> {Ri.Driver.size(~H, ~Z, ~size, d) == Ri.Size{o, mo, z, seen} : Ri.Size<Z>} ->
    Over(p, i, rs, w, f, L.Engine.of(~H, d), L.Loop(~H, ~machine, w, a, b, f, g, i, rs, d))>>:
  (+steps, h1) = h
  (+fuel, all) = h1
  (Nat.mul(2n+steps, Te.Cost()), (fuel, +f => +lf => +d => +e => ends.at(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, w, a, b, p, i, rs, o, mo, z, seen, steps, fuel, f, lf, d, e, all, link(f)(Nat.mul(2n+steps, Te.Cost()))(i)(rs)(d))))

def ends.size(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), link: Link(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, w, a, b), whole: @+n: Nat -> Copies(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, n), +i: T.Bytes(), +rs: Rf.Bs(), +tr: Sn.Session.Trace, given: Rf.Gives(p, i, rs, tr), s: Ri.Size<Z>) ->
  Sigma<Nat, g => Sigma<Nat, least => @+f: Nat -> Rf.Yes(Nat.is_le(least, f)) -> @+d: Ri.Driver<H> -> {Ri.Driver.size(~H, ~Z, ~size, d) == s : Ri.Size<Z>} ->
    Over(p, i, rs, w, f, L.Engine.of(~H, d), L.Loop(~H, ~machine, w, a, b, f, g, i, rs, d))>>:
  match given s:
    case Tuple{+ns, +g0} Ri.Size{+o, +mo, +z, +seen}:
      ends.most(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, w, a, b, p, link, i, rs, o, mo, z, seen, most.of(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, p, i, rs, mo, z, q, Te.Most(seen, Rf.Len(rs)), ns, tr, g0, whole(1n+Te.Most(seen, Rf.Len(rs)))))

# LEMMA. h: the pair once for each number of choices
def ends(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, ~B: Data, ~start: T.Bytes() -> H -> B, ~read: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: Hs.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, Hs.Pulse<B>>, ~names: Fs.Prog -> Bo.Names, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), link: Link(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, w, a, b), whole: @+n: Nat -> Copies(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, a, b, q, p, n)) -> L.Loop.ends(~H, ~Z, ~size, ~machine, w, a, b, p):
  +i => +rs => +tr => given => +s => ends.size(~H, ~Z, ~size, ~machine, ~B, ~start, ~read, ~drive, ~names, w, a, b, q, p, link, whole, i, rs, tr, given, s)

# With a helper on WASM, since a template that nothing uses is not checked
# ------------------------------------------------------------------------

def wasm.right(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), link: Link(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~Ri.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, w, a, b), whole: Whole(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~Ri.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, a, b, q, p)) -> L.Loop.right(~W.Wasm.Engine, ~Ri.Wasm.machine, w, a, b, p):
  right(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~Ri.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, w, a, b, q, p, link, whole)

def wasm.asks(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), link: Link(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~Ri.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, w, a, b), whole: Whole(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~Ri.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, a, b, q, p), +ds: List<&2, Bk.Def>, +known: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, wrong: Rf.Right.wrong(w, p), wrong2: Rf.Right.wrong(w, p)) ->
  L.Loop.asks(~W.Wasm.Engine, ~Ri.Wasm.machine, w, a, b, p):
  asks(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~Ri.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, w, a, b, q, p, link, whole, ds, known, wrong, wrong2)

def wasm.ends(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), link: Link(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~Ri.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, w, a, b), whole: @+n: Nat -> Copies(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~Ri.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, a, b, q, p, n)) -> L.Loop.ends(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~Ri.Wasm.machine, w, a, b, p):
  ends(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~Ri.Wasm.machine, ~Wh.Wasm.Resident, ~Wh.Wasm.resident, ~Wh.Wasm.read, ~Wh.Wasm.drive, ~Na.Prog.names, w, a, b, q, p, link, whole)
