# The pair of two right roles at its begin
# ========================================
#
# LAW begins: Begins of top_law.bend, for the F of top_pair.bend. Only the first half of Role.is_right (P3 and P4) is used: the steps that come right for each number of steps.

import Base
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../Model/host.bend as H
import ../body.bend as B
import ../instances.bend as I
import ../role.bend as Ro
import ../link.bend as L
import ../nest.bend as N
import ../steps.bend as St0
import ./top_text.bend as X
import ./top_facts.bend as Fa
import ./top_state.bend as S
import ./top_next.bend as Nx
import ./top_home.bend as Hm
import ./top_pair.bend as Pr
import ./top_carry.bend as Ca
import ./top_law.bend as La
import ./link/pair_role.bend as Rl

def Bs() -> Data:
  List<&2, T.Bytes()>

# the pair of the roles a and b, before its first row
def New(+a: I.X, +b: I.X) -> X.P():
  N.Both.new(~I.X, ~I.X, a, b, True{}, Nil{}, St0.cap(), St0.slots())

def ctx(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +ns: B.Names) -> S.Ctx:
  S.Ctx{Ro.Run{q, p, i, rs}, ns, 0n}

def new(+n: Nat, +r: Ro.Run, +ns: B.Names, +rs: Bs(), +a: I.X, +b: I.X, ga: Ca.Goes.x(n, r, True{}, ns, a, Ro.Talk.new(True{}, rs)), gb: Ca.Goes.x(n, r, False{}, ns, b, Ro.Talk.new(False{}, rs))) -> Nx.Between(n, r, ns, 0n, New(a, b), Ro.Talk.new(True{}, rs)):
  Rl.starts(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, n, r, True{}, ns, rs, a, b, St0.cap(), St0.slots(), Nil{}, Rl.p.first(), ga, gb)

# after the first row, which is the input
def heard(+n: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +ns: B.Names, +a: I.X, +b: I.X, +cs: List<&2, N.Choice>, h: Nx.Between(1n+n, Ro.Run{q, p, i, rs}, ns, 0n, New(a, b), Ro.Talk.new(True{}, rs))) ->
  Pr.Full(n, ctx(q, p, i, rs, ns), rs, Fa.heard(New(a, b), [Ro.Say.begin{i}], 0n, cs)):
  +r = {Ro.Run{q, p, i, rs} : Ro.Run}
  +u = {Ro.Talk{Nil{}, Nil{}, Nil{}, Ro.Wait.none{}, Nil{}, Nil{}, rs, Nil{}} : Ro.Talk}
  (Nx.comes(n, r, ns, 0n, rs, Fa.heard(New(a, b), [Ro.Say.begin{i}], 0n, cs), u, cs, ({==}, {==}), Nx.hears(n, r, ns, 0n, New(a, b), Ro.Talk.new(True{}, rs), [Ro.Say.begin{i}], u, [Ro.Claim.input{i}], 0n, cs, {==}, ({==}, Unit{}), h)),
    Hm.heard.begin(New(a, b), i, 0n, cs, Hm.new(True{}, St0.cap(), St0.slots())))

# LAW: F holds at the begin
def begun(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +ns: B.Names, +a: I.X, +b: I.X, +cs: List<&2, N.Choice>, ga: @+n: Nat -> Ca.Goes.x(n, Ro.Run{q, p, i, rs}, True{}, ns, a, Ro.Talk.new(True{}, rs)), gb: @+n: Nat -> Ca.Goes.x(n, Ro.Run{q, p, i, rs}, False{}, ns, b, Ro.Talk.new(False{}, rs))) ->
  Pr.F(ctx(q, p, i, rs, ns))(rs)(Fa.heard(New(a, b), [Ro.Say.begin{i}], 0n, cs)):
  +n => heard(n, q, p, i, rs, ns, a, b, cs, new(1n+n, Ro.Run{q, p, i, rs}, ns, rs, a, b, ga(1n+n), gb(1n+n)))

def fst(-P: Type, -Q: Type, h: P & Q) -> P:
  (a, _) = h
  a

# the first half of a right role, in the words of the coordinator
def role(~D: Data, ~A: Data, ~start: T.Bytes() -> D -> A, ~read: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~names: Fs.Prog -> B.Names, ~into: Nat -> A -> I.X, ~ok: X.Into(~A, ~read, ~drive, ~into),
  +main: Bool, +w: T.Bytes(), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: D, +f: Nat, h: Rl.Safe(~D, ~A, ~start, ~read, ~drive, ~R.Reach.never{}, ~R.Reach.never{}, ~names, main, w, q, p, i, rs)) ->
  @+n: Nat -> Ca.Goes.x(n, Ro.Run{q, p, i, rs}, main, names(q), into(f)(start(w)(d)), Ro.Talk.new(main, rs)):
  +n => Ca.goes(~A, ~read, ~drive, ~into, ~ok, n, f, Ro.Run{q, p, i, rs}, main, names(q), start(w)(d), Ro.Talk.new(main, rs), h(n)(d))

# LAW
def begins(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B1: Data, ~size_a: Da -> Sa, ~size_b: Db -> Sb,
  ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B1, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B1 -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B1 -> T.Bytes() -> Maybe<&2, H.Pulse<B1>>,
  ~names: Fs.Prog -> B.Names, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B1 -> I.X, ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B1, ~read_b, ~drive_b, ~into_b)) ->
  La.Begins(~Da, ~Db, ~Sa, ~Sb, ~A, ~B1, ~size_a, ~size_b, ~start_a, ~start_b, ~read_a, ~read_b, ~drive_a, ~drive_b, ~names, ~into_a, ~into_b, ~S.Ctx, ~Pr.F):
  +q => +p => +wa => +wb => ra => rb => +da => +db => +fa => +fb => +i => +rs =>
    (ctx(q, p, i, rs, names(q)), begun(q, p, i, rs, names(q), into_a(fa)(start_a(wa)(da)), into_b(fb)(start_b(wb)(db)), Nil{},
      role(~Da, ~A, ~start_a, ~read_a, ~drive_a, ~names, ~into_a, ~is_a, True{}, wa, q, p, i, rs, da, fa,
        fst(Rl.Safe(~Da, ~A, ~start_a, ~read_a, ~drive_a, ~R.Reach.never{}, ~R.Reach.never{}, ~names, True{}, wa, q, p, i, rs), Rl.Comes(~Da, ~Sa, ~A, ~size_a, ~start_a, ~read_a, ~drive_a, ~R.Reach.never{}, ~R.Reach.never{}, ~names, True{}, wa, q, p, i, rs), ra(i)(rs))),
      role(~Db, ~B1, ~start_b, ~read_b, ~drive_b, ~names, ~into_b, ~is_b, False{}, wb, q, p, i, rs, db, fb,
        fst(Rl.Safe(~Db, ~B1, ~start_b, ~read_b, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~names, False{}, wb, q, p, i, rs), Rl.Comes(~Db, ~Sb, ~B1, ~size_b, ~start_b, ~read_b, ~drive_b, ~R.Reach.never{}, ~R.Reach.never{}, ~names, False{}, wb, q, p, i, rs), rb(i)(rs)))))

# A use with two WASM machines, since a template that nothing uses is not checked
def use.begins() -> La.Begins(~W.Wasm.Engine, ~W.Wasm.Engine, ~Unit, ~Unit, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~X.use.size, ~X.use.size, ~Wh.Wasm.resident, ~Wh.Wasm.resident,
    ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~X.use.none,
    ~(f => w => I.X.wasm{f, w}), ~(f => w => I.X.wasm{f, w}), ~S.Ctx, ~Pr.F):
  begins(~W.Wasm.Engine, ~W.Wasm.Engine, ~Unit, ~Unit, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~X.use.size, ~X.use.size, ~Wh.Wasm.resident, ~Wh.Wasm.resident,
    ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~X.use.none,
    ~(f => w => I.X.wasm{f, w}), ~(f => w => I.X.wasm{f, w}), ~X.use.into(), ~X.use.into())
