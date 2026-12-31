# The host: a home that does not go out stays (host_quiet.bend)
# =============================================================
#
# The homes that go out are chosen in one of three ways (homes.if): those of the edits, when
# no function was there before; all homes, when a label has another number; else those that
# may name something that moved.

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/word.bend as Wo
import ../../../Shared/proofs/list.bend as Ls
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Targets/Wasm/Link/proofs/num_old.bend as Ol
import ../../../Targets/shared/proofs/label_cells.bend as L
import ../../../Targets/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Targets/Wasm/Link/proofs/num_again.bend as Ag
import ../../../Targets/Wasm/Link/proofs/fn_laws.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./prog_one.bend as Po
import ../../../Book/Same/impl.bend as Se
import ../../../Book/Same/proof.bend as Ps
import ./turns.bend as Tn
import ./laws.bend as La
import ./link_laws.bend as Li
import ./turn_homes.bend as Th
import ./host_fns.bend as Fn
import ./host_turn.bend as T
import ./host_good.bend as Gd
import ./host_slot.bend as Sl
import ./host_quiet.bend as Hq
import ./quiet_out.bend as Q
import ./quiet_num.bend as Qn
import ./quiet_code.bend as Qc
import ../../../Compiler/Native/proofs/same.bend as Same
import ../core.bend as Co
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/proofs/turns.bend as Tu
# the proofs of the laws that are used here

def Name() -> Data:
  List<&2, Word(8n)>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The choice
# ----------

# the homes that go out in the step from o to l
def Hs(+o: Lk.Linked, +l: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +ps: List<&2, Lk.Put>, +us: Tn.Users(), +os: Q.Homes()) -> Q.Homes():
  En.Step.homes.if(Nat.is_eq(Lk.Linked.count(o), 0n), Se.Names.same(Lb.Labels.others(Lk.Linked.labels(o)), Lb.Labels.others(Lk.Linked.labels(l))), l, es, ps, us, os)

def con.homes(+o: Lk.Linked, +l: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +ps: List<&2, Lk.Put>, +cs: Lk.Changes, +us: Tn.Users(), +os: Q.Homes()) -> {Hs(o, Lk.Step.linked(Lk.Step{o, l, es, ps, cs}), es, ps, us, os) == En.Step.homes(Lk.Step{o, l, es, ps, cs}, us, os) : Q.Homes()}:
  {==}

def on.homes(+o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, +us: Tn.Users(), +os: Q.Homes()) -> {Hs(o, Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)), es, T.Ps(o, rt, es, deep), us, os) == En.Step.homes(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep), us, os) : Q.Homes()}:
  %T.on.is(o, rt, es, deep) : {Hs(o, Lk.Step.linked(_), es, T.Ps(o, rt, es, deep), us, os) == En.Step.homes(_, us, os) : Q.Homes()}
  con.homes(o, Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), T.Cs(o, rt, es, deep), deep), T.Ps(o, rt, es, deep)), es, T.Ps(o, rt, es, deep), T.Cs(o, rt, es, deep), us, os)

def hs.is(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> {En.Step.homes(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t)) == T.Hs(t, ts) : Q.Homes()}:
  {==}

def puts.is(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> {T.Ps(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep) == Qn.Puts(deep, t, ts) : List<&2, Lk.Put>}:
  {==}

# FACT: those of a turn whose step starts from the program before it
def homes.is(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +g: T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))) ->
  {Hs(Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts}), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Qn.Puts(deep, t, ts), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t)) == T.Hs(t, ts) : Q.Homes()}:
  %Qn.kept.linked(deep, t, ts, g) : {Hs(Tn.Turns.linked(ts), _, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Qn.Puts(deep, t, ts), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t)) == T.Hs(t, ts) : Q.Homes()}
  %hs.is(t, ts) : {Hs(Tn.Turns.linked(ts), Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Qn.Puts(deep, t, ts), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t)) == _ : Q.Homes()}
  %Equal.sym(Lk.Step, Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep), g) :
    {Hs(Tn.Turns.linked(ts), Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Qn.Puts(deep, t, ts), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t)) == En.Step.homes(_, Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t)) : Q.Homes()}
  %puts.is(deep, t, ts) : {Hs(Tn.Turns.linked(ts), Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), _, Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t)) ==
    En.Step.homes(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t)) : Q.Homes()}
  on.homes(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep, Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t))

# The two easy ways
# -----------------

def le.zero(n: Nat, +m: Nat, e: Yes(Nat.is_le(n, m)), z: {m == 0n : Nat}) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.ff({1n+p == 0n : Nat}, (%z : Yes(Nat.is_le(1n+p, _)); e))

def len.nil(bs: List<&2, Ob.Body>, +v: Nat, +b: Ob.Body, -G: Data, e: {List.get(&2, Ob.Body, bs, v) == Some{b} : Maybe<&2, Ob.Body>}, z: {List.length(&2, Ob.Body, bs) == 0n : Nat}) -> G:
  match bs:
    case Nil{}:
      K.none.some(Ob.Body, G, b, Equal.trans(Maybe<&2, Ob.Body>, None{}, List.get(&2, Ob.Body, Nil{}, v), Some{b}, Equal.sym(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, Nil{}, v), None{}, Ls.get.none(Ob.Body, Nil{}, v, K.le.of_zero(v))), e))
    case Con{+c, +rest}:
      K.zero.succ(G, List.length(&2, Ob.Body, rest), Equal.sym(Nat, 1n+List.length(&2, Ob.Body, rest), 0n, z))

# a program without functions has no home with one
def empty.no(+g: G.Reg(Ob.Obj), +h: Nt.Home, +o: Ob.Obj, +v: Nat, +b: Ob.Body, -G: Data, +e: {G.Get(Ob.Obj, g, h) == Some{o} : Maybe<&2, Ob.Obj>}, f: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), v) == Some{b} : Maybe<&2, Ob.Body>}, z: {Sa.Count(g) == 0n : Nat}) -> G:
  len.nil(Lk.Obj.bodies(o), v, b, G, f, Equal.trans(Nat, List.length(&2, Ob.Body, Lk.Obj.bodies(o)), Lk.Obj.count(o), 0n, E.count.len(o),
    le.zero(Lk.Obj.count(o), Sa.Count(g), (%e : Yes(Nat.is_le(Lk.Maybe.count(_), Sa.Count(g))); Ol.count.le(g, h)), z)))

def among.in(hs: Q.Homes(), +h: Nt.Home, e: Yes(Ag.Among(hs, h))) -> Yes(En.Homes.are_in(hs, h)):
  match hs:
    case Nil{}:
      e
    case Con{+i, +rest}:
      Q.or.case(Cmp.is_eq(Hm.Home.cmp(h, i)), Ag.Among(rest, h), Yes(En.Homes.are_in(Con{i, rest}, h)), e, a => Po.homes.head(i, rest, h, (%O.home.eq(h, i, Wo.is_eq.cmp(Hm.Home.cmp(h, i), a)) : Yes(Nt.Home.is_eq(_, h)); Same.home.refl(h))), b => Po.homes.tail(i, rest, h, among.in(rest, h, b)))

# The way of a home that stays
# ----------------------------

def Out(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +s: Nt.Side, +k: Name()) -> Data:
  {En.Homes.are_in(Q.Out(Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t)), Nt.Home.def{s, k}) == False{} : Bool}

# what the choice says of the home of the side s of k, which has the object o
def Kept(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +s: Nt.Side, +k: Name()) -> Data:
  K.P2(Out(deep, t, u, ts, s, k), {Qc.Labels(Qc.Now(t, u, ts)) == Qc.Labels(Qc.Old(u, ts)) : L.Names()})

# a home without an edit had its object before
def before.obj(+t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +r: Tn.Right(Con{t, Con{u, ts}}), e: {G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, Con{u, ts}}), Nt.Home.def{s, k}) == Some{o} : Maybe<&2, Ob.Obj>}, n: {Tu.Edited(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Nt.Home.def{s, k}) == None{} : Maybe<&2, Be.Edit<Ob.Obj>>}) ->
  {G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, ts}), Nt.Home.def{s, k}) == Some{o} : Maybe<&2, Ob.Obj>}:
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +es = Tn.Turn.edits(Ob.Obj, Ob.Obj, t)
  +g1 = Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, ts})
  Equal.trans(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, g1, h), G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g1, h)), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g1, h)), G.Get(Ob.Obj, g1, h), Tu.after.quiet(Ob.Obj, es, h, G.Get(Ob.Obj, g1, h), n)), (%G.edits.get(Ob.Obj, es, g1, h, Th.turns.is(Con{u, ts})) : {_ == Some{o} : Maybe<&2, Ob.Obj>}; e))

# z: no function was there before; q: each label has its number
def homes.if(z: Bool, q: Bool, +deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, Con{u, ts}}), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +v: Nat, +b: Ob.Body,
  +e: {G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, Con{u, ts}}), Nt.Home.def{s, k}) == Some{o} : Maybe<&2, Ob.Obj>}, +f: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), v) == Some{b} : Maybe<&2, Ob.Body>},
  ez: {Nat.is_eq(Lk.Linked.count(Qc.Old(u, ts)), 0n) == z : Bool}, eq: {Se.Names.same(Qc.Labels(Qc.Old(u, ts)), Qc.Labels(Qc.Now(t, u, ts))) == q : Bool},
  +out: {En.Homes.are_in(En.Step.homes.if(z, q, Qc.Now(t, u, ts), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t)), Nt.Home.def{s, k}) == False{} : Bool}) -> Kept(deep, t, u, ts, s, k):
  match z q:
    case True{} _:
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +es = Tn.Turn.edits(Ob.Obj, Ob.Obj, t)
      +g1 = Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, ts})
      empty.no(g1, h, o, v, b, Kept(deep, t, u, ts, s, k), before.obj(t, u, ts, s, k, o, r, e, Q.none.of(Be.Edit<Ob.Obj>, Tu.Edited(Ob.Obj, es, h), G.not.by(Maybe.is_some(&2, Be.Edit<Ob.Obj>, Tu.Edited(Ob.Obj, es, h)), x => Q.clash(En.Edits.homes(es, Nil{}), h, Q.edits.in(es, Nil{}, h, x), out)))), f, Equal.trans(Nat, Sa.Count(g1), Lk.Linked.count(Qc.Old(u, ts)), 0n, Equal.sym(Nat, Lk.Linked.count(Qc.Old(u, ts)), Sa.Count(g1), Li.the_turns_count(u, ts, Gd.comes(u, ts, Gd.right.before(t, Con{u, ts}, r)))), K.eq.nat(Lk.Linked.count(Qc.Old(u, ts)), 0n, ez)))
    case False{} False{}:
      +h = {Nt.Home.def{s, k} : Nt.Home}
      +ms = Lk.Linked.members(Qc.Now(t, u, ts))
      K.ft(Kept(deep, t, u, ts, s, k), Q.clash(Lk.Homes.all(ms), h, among.in(Lk.Homes.all(ms), h, Ag.in.all(ms, h, (%Equal.sym(Maybe<&2, Ob.Obj>, Me.Its(ms, h), Some{o}, Equal.trans(Maybe<&2, Ob.Obj>, Me.Its(ms, h), G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, Con{u, ts}}), h), Some{o}, Li.the_turns_objects(t, Con{u, ts}, Gd.comes(t, Con{u, ts}, r), h, {==}), e)) : Yes(Maybe.is_some(&2, Ob.Obj, _)); {==}))), out))
    case False{} True{}:
      (out, Equal.sym(L.Names(), Qc.Labels(Qc.Old(u, ts)), Qc.Labels(Qc.Now(t, u, ts)), Ps.names.eq(Qc.Labels(Qc.Old(u, ts)), Qc.Labels(Qc.Now(t, u, ts)), eq)))

# The law
# -------

def kept.of(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, Con{u, ts}}), +kp: T.Kept(deep, t, Con{u, ts}), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +v: Nat, +b: Ob.Body,
  +e: {G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, Con{u, ts}}), Nt.Home.def{s, k}) == Some{o} : Maybe<&2, Ob.Obj>}, +f: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), v) == Some{b} : Maybe<&2, Ob.Body>}, out: {En.Homes.are_in(T.Hs(t, Con{u, ts}), Nt.Home.def{s, k}) == False{} : Bool}) -> Kept(deep, t, u, ts, s, k):
  homes.if(Nat.is_eq(Lk.Linked.count(Qc.Old(u, ts)), 0n), Se.Names.same(Qc.Labels(Qc.Old(u, ts)), Qc.Labels(Qc.Now(t, u, ts))), deep, t, u, ts, r, s, k, o, v, b, e, f, {==}, {==}, (%Equal.sym(Q.Homes(), Hs(Tn.Turns.linked(Con{u, ts}), Tn.Turns.linked(Con{t, Con{u, ts}}), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t)), T.Hs(t, Con{u, ts}), homes.is(deep, t, Con{u, ts}, Qn.kept.goes(deep, t, Con{u, ts}, kp))) :
       {En.Homes.are_in(_, Nt.Home.def{s, k}) == False{} : Bool}; out))

def member.is(+l: Lk.Linked, +s: Nt.Side, +k: Name(), +v: Nat, +b: Ob.Body, e: K.P2({Fn.At(Fn.Code.bodies(Lk.Member.code(Hm.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l)), l)), v) == Some{b} : Maybe<&2, Ob.Body>}, {Lk.Numbers.at(Fn.Code.numbers(Lk.Member.code(Hm.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l)), l)), v) == Ob.Fns.at(Lk.Member.fns(Hm.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l))), v) : U32})) -> Fn.Is(l, Nt.Home.def{s, k}, v, b):
  (a, _) = e
  a

# the function v of the home is b before the turn too
def old.is(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Qc.Given(deep, t, u, ts, s, k, o), +v: Nat, +b: Ob.Body, f: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), v) == Some{b} : Maybe<&2, Ob.Body>}) -> Fn.Is(Qc.Old(u, ts), Nt.Home.def{s, k}, v, b):
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +l = Qc.Old(u, ts)
  +m = Hm.Homes.get(Lk.Member, h, Lk.Linked.members(l))
  +r = Gd.right.before(t, Con{u, ts}, Qc.g.right(deep, t, u, ts, s, k, o, g))
  member.is(l, s, k, v, b, Sl.member.of(m, l, o, v, b, Ob.Fns.at(Lk.Member.fns(m), v), Equal.trans(Maybe<&2, Ob.Obj>, Me.Its(Lk.Linked.members(l), h), G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, ts}), h), Some{o}, Li.the_turns_objects(u, ts, Gd.comes(u, ts, r), h, {==}), Qc.g.old(deep, t, u, ts, s, k, o, g)), f, {==}))

# the number of the function v of the home
def nums.same(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Qc.Given(deep, t, u, ts, s, k, o), +v: Nat, +b: Ob.Body, +f: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), v) == Some{b} : Maybe<&2, Ob.Body>}) ->
  {Nb.Num.fn(Qc.Now(t, u, ts), Nt.Home.def{s, k}, v) == Nb.Num.fn(Qc.Old(u, ts), Nt.Home.def{s, k}, v) : U32}:
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +l = Qc.Now(t, u, ts)
  +g2 = Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, Con{u, ts}})
  +r = Qc.g.right(deep, t, u, ts, s, k, o, g)
  +ok = Gd.good.of(t, Con{u, ts}, deep, Qc.g.deep(deep, t, u, ts, s, k, o, g), r)
  +low = Fl.number.small(deep, l, g2, h, o, v, b, Gd.g.fits(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), g2, ok), Gd.g.paged(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), g2, ok), Qc.g.obj(deep, t, u, ts, s, k, o, g), f)
  +n = {Bo.or.l(Nt.Home.is_eq(h, h), Bool.and(Bool.not(Lk.Home.hides(h, v)), Co.Names.has(Co.Home.users(h, Tn.Turn.users(Ob.Obj, Ob.Obj, t)), k)), Same.home.refl(h)) : Yes(Q.Near(h, v, Tn.Turn.users(Ob.Obj, Ob.Obj, t), s, k))}
  +c = Ob.Body.filler()
  Qn.stays(deep, Qc.g.deep(deep, t, u, ts, s, k, o, g), t, u, ts, r, Qc.g.kept(deep, t, u, ts, s, k, o, g), h, {==}, v, low, c, Q.quiet.put(Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t), s, k, Qc.g.out(deep, t, u, ts, s, k, o, g), h, v, c, n), Q.quiet.cut(Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t), s, k, Qc.g.out(deep, t, u, ts, s, k, o, g), h, v, c, n))

# n and w: the function v of the home in the program after the turn; m and x: before it
def stays.is(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Qc.Given(deep, t, u, ts, s, k, o), +v: Nat, +b: Ob.Body, +f: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), v) == Some{b} : Maybe<&2, Ob.Body>},
  n: {Fn.Num(Qc.Now(t, u, ts), Nt.Home.def{s, k}, v) == Nb.Num.fn(Qc.Now(t, u, ts), Nt.Home.def{s, k}, v) : U32}, w: {Fn.Code.rows(Lk.Home.code(Nt.Home.def{s, k}, Qc.Now(t, u, ts))) == Lk.Linked.rows(o, Qc.Now(t, u, ts)) : Ob.Rows},
  m: {Fn.Num(Qc.Old(u, ts), Nt.Home.def{s, k}, v) == Nb.Num.fn(Qc.Old(u, ts), Nt.Home.def{s, k}, v) : U32}, x: {Fn.Code.rows(Lk.Home.code(Nt.Home.def{s, k}, Qc.Old(u, ts))) == Lk.Linked.rows(o, Qc.Old(u, ts)) : Ob.Rows}) ->
  Hq.Stays(Qc.Now(t, u, ts), Qc.Old(u, ts), Nt.Home.def{s, k}, v, b):
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +l = Qc.Now(t, u, ts)
  +d = Qc.Old(u, ts)
  (b, (old.is(deep, t, u, ts, s, k, o, g, v, b, f),
    (Equal.trans(U32, Fn.Num(l, h, v), Nb.Num.fn(l, h, v), Fn.Num(d, h, v), n, Equal.trans(U32, Nb.Num.fn(l, h, v), Nb.Num.fn(d, h, v), Fn.Num(d, h, v), nums.same(deep, t, u, ts, s, k, o, g, v, b, f), Equal.sym(U32, Fn.Num(d, h, v), Nb.Num.fn(d, h, v), m))),
      (%Equal.sym(Ob.Rows, Fn.Code.rows(Lk.Home.code(h, l)), Lk.Linked.rows(o, l), w) : {Ob.Body.bytes(b, _, Nil{}) == Ob.Body.bytes(b, Fn.Code.rows(Lk.Home.code(h, d)), Nil{}) : Qc.Bs()};
       %Equal.sym(Ob.Rows, Fn.Code.rows(Lk.Home.code(h, d)), Lk.Linked.rows(o, d), x) : {Ob.Body.bytes(b, Lk.Linked.rows(o, l), Nil{}) == Ob.Body.bytes(b, _, Nil{}) : Qc.Bs()};
       Qc.body.same(b, deep, t, u, ts, s, k, o, g, Qc.obj.keep(o, h, v, b, Qc.g.keeps(deep, t, u, ts, s, k, o, g), f))))))

# q: what the function was before the turn
def stays.old(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Qc.Given(deep, t, u, ts, s, k, o), +v: Nat, +b: Ob.Body, +f: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), v) == Some{b} : Maybe<&2, Ob.Body>},
  n: {Fn.Num(Qc.Now(t, u, ts), Nt.Home.def{s, k}, v) == Nb.Num.fn(Qc.Now(t, u, ts), Nt.Home.def{s, k}, v) : U32}, w: {Fn.Code.rows(Lk.Home.code(Nt.Home.def{s, k}, Qc.Now(t, u, ts))) == Lk.Linked.rows(o, Qc.Now(t, u, ts)) : Ob.Rows},
  q: Gd.Obj.is(Qc.Old(u, ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, ts}), Nt.Home.def{s, k}, v, b)) -> Hq.Stays(Qc.Now(t, u, ts), Qc.Old(u, ts), Nt.Home.def{s, k}, v, b):
  match q:
    case Tuple{+p, Tuple{+e, Tuple{_, Tuple{m, x}}}}:
      +h = {Nt.Home.def{s, k} : Nt.Home}
      stays.is(deep, t, u, ts, s, k, o, g, v, b, f, n, w, m, (%K.some.inj(Ob.Obj, p, o, Equal.trans(Maybe<&2, Ob.Obj>, Some{p}, G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, ts}), h), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, ts}), h), Some{p}, e), Qc.g.old(deep, t, u, ts, s, k, o, g))) :
           {Fn.Code.rows(Lk.Home.code(h, Qc.Old(u, ts))) == Lk.Linked.rows(_, Qc.Old(u, ts)) : Ob.Rows}; x))

def given.of(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +ed: T.Is(deep), +r: Tn.Right(Con{t, Con{u, ts}}), +kp: T.Kept(deep, t, Con{u, ts}), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +e: {G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, Con{u, ts}}), Nt.Home.def{s, k}) == Some{o} : Maybe<&2, Ob.Obj>},
  c: Kept(deep, t, u, ts, s, k)) -> Qc.Given(deep, t, u, ts, s, k, o):
  (a, b) = c
  (ed, (r, (kp, (a, (b, e)))))

def stays.new(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +u: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +ed: T.Is(deep), +r: Tn.Right(Con{t, Con{u, ts}}), +kp: T.Kept(deep, t, Con{u, ts}), +s: Nt.Side, +k: Name(), +v: Nat, +b: Ob.Body, +out: {En.Homes.are_in(T.Hs(t, Con{u, ts}), Nt.Home.def{s, k}) == False{} : Bool},
  q: Gd.Obj.is(Qc.Now(t, u, ts), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, Con{u, ts}}), Nt.Home.def{s, k}, v, b)) -> Hq.Stays(Qc.Now(t, u, ts), Qc.Old(u, ts), Nt.Home.def{s, k}, v, b):
  match q:
    case Tuple{+o, Tuple{+e, Tuple{+f, Tuple{n, w}}}}:
      +g = {given.of(deep, t, u, ts, ed, r, kp, s, k, o, e, kept.of(deep, t, u, ts, r, kp, s, k, o, v, b, e, f, out)) : Qc.Given(deep, t, u, ts, s, k, o)}
      stays.old(deep, t, u, ts, s, k, o, g, v, b, f, n, w, Gd.its.obj(u, ts, Gd.right.before(t, Con{u, ts}, r), s, k, v, b, old.is(deep, t, u, ts, s, k, o, g, v, b, f)))

# LAW
def Hq.a_quiet_home_stays(t, u, ts, deep, ed, r, kept, s, k, v, b, there, out):
  stays.new(deep, t, u, ts, ed, r, kept, s, k, v, b, out, Gd.its.obj(t, Con{u, ts}, r, s, k, v, b, there))
