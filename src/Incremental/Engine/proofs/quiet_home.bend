# The host: a home that does not go out stays (host_quiet.bend)
# =============================================================
#
# The homes that go out are chosen in one of three ways (homes.if): those of the edits, when
# no function was there before; all homes, when a label has another number; else those that
# may name something that moved.

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as O
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Compiler/Wasm/Link/proofs/num_old.bend as Ol
import ../../../Compiler/Wasm/Link/proofs/num_labels.bend as L
import ../../../Compiler/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Compiler/Wasm/Link/proofs/num_again.bend as Ag
import ../../../Compiler/Wasm/Link/proofs/fn_laws.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../../../Book/Same/impl.bend as Se
import ../../../Book/Same/proof.bend as Ps
import ./sets.bend as St
import ./turns.bend as Tn
import ./laws.bend as La
import ./turn_homes.bend as Th
import ./host_fns.bend as Fn
import ./host_turn.bend as T
import ./host_good.bend as Gd
import ./host_slot.bend as Sl
import ./host_quiet.bend as Hq
import ./quiet_out.bend as Q
import ./quiet_num.bend as Qn
import ./quiet_code.bend as Qc
# the proofs of the laws that are used here
import ./all_laws.bend as Lw
import ../../../Shared/proofs/split.bend as By

def Name() -> Data:
  List<&2, Word(8n)>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The choice
# ----------

# the homes that go out in the step from o to l
def Hs(+o: Lk.Linked, +l: Lk.Linked, +es: List<&2, Lk.Edit>, +ps: List<&2, Lk.Put>, +us: Tn.Users(), +os: Q.Homes()) -> Q.Homes():
  En.Step.homes.if(Nat.is_eq(Lk.Linked.count(o), 0n), Se.Names.same(Lk.Labels.others(Lk.Linked.labels(o)), Lk.Labels.others(Lk.Linked.labels(l))), l, es, ps, us, os)

def among.in(hs: Q.Homes(), +h: Nt.Home, e: Yes(Ag.Among(hs, h))) -> Yes(En.Homes.are_in(hs, h)):
  match hs:
    case Nil{}:
      e
    case Con{+i, +rest}:
      Q.or.case(Cmp.is_eq(Lk.Home.cmp(h, i)), Ag.Among(rest, h), Yes(En.Homes.are_in(hs, h)), e,
        a => St.or.l(En.Home.is_eq(i, h), En.Homes.are_in(rest, h), (%O.home.eq(h, i, E.is.eq(Lk.Home.cmp(h, i), a)) : Yes(En.Home.is_eq(_, h)); Q.self.is(h))),
        b => St.or.r(En.Home.is_eq(i, h), En.Homes.are_in(rest, h), among.in(rest, h, b)))

# what the choice says of the home of the side s of k, which has the object o
def Kept(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name()) -> Data:
  K.P2({En.Homes.are_in(Q.Out(Tn.Turn.edits(t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), Tn.Turn.odd(t)), Nt.Home.def{s, k}) == False{} : Bool}, {Qc.Labels(Qc.Now(t, u, ts)) == Qc.Labels(Qc.Old(u, ts)) : L.Names()})

# the function v of the home is b before the turn too
def old.is(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Qc.Given(deep, t, u, ts, s, k, o), +v: Nat, +b: Ob.Body, f: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), v) == Some{b} : Maybe<&2, Ob.Body>}) -> Fn.Is(Qc.Old(u, ts), Nt.Home.def{s, k}, v, b):
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +l = Qc.Old(u, ts)
  +m = Lk.Homes.get(Lk.Member, h, Lk.Linked.members(l))
  +r = Gd.right.before(t, Con{u, ts}, Qc.g.right(deep, t, u, ts, s, k, o, g))
  {\{Tuple: a => _ => a; \{}} : @e2: K.P2({Fn.At(Fn.Code.bodies(Lk.Member.code(Lk.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l)), l)), v) == Some{b} : Maybe<&2, Ob.Body>}, {Lk.Numbers.at(Fn.Code.numbers(Lk.Member.code(Lk.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l)), l)), v) == Ob.Fns.at(Lk.Member.fns(Lk.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l))), v) : U32}) -> Fn.Is(l, Nt.Home.def{s, k}, v, b)}(Sl.member.of(m, l, o, v, b, Ob.Fns.at(Lk.Member.fns(m), v), Equal.trans(G.Obj(), Me.Its(Lk.Linked.members(l), h), G.Get(Tn.Turns.homes(Con{u, ts}), h), Some{o}, La.the_turns_objects(u, ts, Gd.comes(u, ts, r), h, {==}), Qc.g.old(deep, t, u, ts, s, k, o, g)), f, {==}))

def stays.new(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +ed: T.Is(deep), +r: Tn.Right(Con{t, Con{u, ts}}), +kp: T.Kept(deep, t, Con{u, ts}), +s: Nt.Side, +k: Name(), +v: Nat, +b: Ob.Body, +out: {En.Homes.are_in(T.Hs(t, Con{u, ts}), Nt.Home.def{s, k}) == False{} : Bool},
  q: Gd.Obj.is(Qc.Now(t, u, ts), Tn.Turns.homes(Con{t, Con{u, ts}}), Nt.Home.def{s, k}, v, b)) -> Hq.Stays(Qc.Now(t, u, ts), Qc.Old(u, ts), Nt.Home.def{s, k}, v, b):
  match q:
    case Tuple{+o, Tuple{+e, Tuple{+f, Tuple{n, w}}}}:
      +g = {{\{Tuple: a => b2 => (ed, (r, (kp, (a, (b2, e))))); \{}} : @c2: Kept(deep, t, u, ts, s, k) -> Qc.Given(deep, t, u, ts, s, k, o)}({\{True: _ => ez2 => eq2 => +out2 => (+h = {Nt.Home.def{s, k} : Nt.Home}; +es = Tn.Turn.edits(t); +g1 = Tn.Turns.homes(Con{u, ts}); {\{Nil: e3 => z2 => K.none.some(Ob.Body, Kept(deep, t, u, ts, s, k), b, Equal.trans(Maybe<&2, Ob.Body>, None{}, List.get(&2, Ob.Body, Nil{}, v), Some{b}, Equal.sym(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, Nil{}, v), None{}, E.get.none(Ob.Body, Nil{}, v, K.le.of_zero(v))), e3)); \{Con: _ => +rest => e3 => z2 => K.zero.succ(Kept(deep, t, u, ts, s, k), List.length(&2, Ob.Body, rest), Equal.sym(Nat, 1n+List.length(&2, Ob.Body, rest), 0n, z2)); \{}}} : @bs2: List<&2, Ob.Body> -> @e3: {List.get(&2, Ob.Body, bs2, v) == Some{b} : Maybe<&2, Ob.Body>} -> @z2: {List.length(&2, Ob.Body, bs2) == 0n : Nat} -> Kept(deep, t, u, ts, s, k)}(Lk.Obj.bodies(o), f, Equal.trans(Nat, List.length(&2, Ob.Body, Lk.Obj.bodies(o)), Lk.Obj.count(o), 0n, E.count.len(o), By.nat(Lk.Obj.count(o), n2 => @e2: Yes(Nat.is_le(n2, Sa.Count(g1))) -> {n2 == 0n : Nat}, e2 => {==}, +p => e2 => K.ff({1n+p == 0n : Nat}, (%Equal.trans(Nat, Sa.Count(g1), Lk.Linked.count(Qc.Old(u, ts)), 0n, Equal.sym(Nat, Lk.Linked.count(Qc.Old(u, ts)), Sa.Count(g1), La.the_turns_count(u, ts, Gd.comes(u, ts, Gd.right.before(t, Con{u, ts}, r)))), K.eq.nat(Lk.Linked.count(Qc.Old(u, ts)), 0n, ez2)) : Yes(Nat.is_le(1n+p, _)); e2)))((%{(+h2 = {Nt.Home.def{s, k} : Nt.Home}; +es2 = Tn.Turn.edits(t); +g12 = Tn.Turns.homes(Con{u, ts}); Equal.trans(G.Obj(), G.Get(g12, h2), G.After(es2, h2, G.Get(g12, h2)), Some{o}, Equal.sym(G.Obj(), G.After(es2, h2, G.Get(g12, h2)), G.Get(g12, h2), E.after.quiet(es2, h2, G.Get(g12, h2), Q.none.of(Lk.Edit, E.Edited(es, h), E.not.by(Maybe.is_some(&2, Lk.Edit, E.Edited(es, h)), x => Q.clash(En.Edits.homes(es, Nil{}), h, Q.edits.in(es, Nil{}, h, x), out2))))), (%G.edits.get(es2, g12, h2, Th.turns.is(Con{u, ts})) : {_ == Some{o} : G.Obj()}; e))) : {G.Get(Tn.Turns.homes(Con{u, ts}), Nt.Home.def{s, k}) == Some{o} : G.Obj()}} : Yes(Nat.is_le(Lk.Maybe.count(_), Sa.Count(g1))); Ol.count.le(g1, h)))))); \{False: \{False: ez2 => eq2 => +out2 => (+h = {Nt.Home.def{s, k} : Nt.Home}; +ms = Lk.Linked.members(Qc.Now(t, u, ts)); K.ft(Kept(deep, t, u, ts, s, k), Q.clash(Lk.Homes.all(ms), h, among.in(Lk.Homes.all(ms), h, Ag.in.all(ms, h, (%Equal.sym(G.Obj(), Me.Its(ms, h), Some{o}, Equal.trans(G.Obj(), Me.Its(ms, h), G.Get(Tn.Turns.homes(Con{t, Con{u, ts}}), h), Some{o}, La.the_turns_objects(t, Con{u, ts}, Gd.comes(t, Con{u, ts}, r), h, {==}), e)) : Yes(Maybe.is_some(&2, Ob.Obj, _)); {==}))), out2))); \{True: ez2 => eq2 => +out2 => (out2, Equal.sym(L.Names(), Qc.Labels(Qc.Old(u, ts)), Qc.Labels(Qc.Now(t, u, ts)), Ps.names.eq(Qc.Labels(Qc.Old(u, ts)), Qc.Labels(Qc.Now(t, u, ts)), eq2))); \{}}}; \{}}} : @z3: Bool -> @q2: Bool -> @ez2: {Nat.is_eq(Lk.Linked.count(Qc.Old(u, ts)), 0n) == z3 : Bool} -> @eq2: {Se.Names.same(Qc.Labels(Qc.Old(u, ts)), Qc.Labels(Qc.Now(t, u, ts))) == q2 : Bool} -> @+out2: {En.Homes.are_in(En.Step.homes.if(z3, q2, Qc.Now(t, u, ts), Tn.Turn.edits(t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), Tn.Turn.odd(t)), Nt.Home.def{s, k}) == False{} : Bool} -> Kept(deep, t, u, ts, s, k)}(Nat.is_eq(Lk.Linked.count(Qc.Old(u, ts)), 0n), Se.Names.same(Qc.Labels(Qc.Old(u, ts)), Qc.Labels(Qc.Now(t, u, ts))), {==}, {==}, (%Equal.sym(Q.Homes(), Hs(Tn.Turns.linked(Con{u, ts}), Tn.Turns.linked(Con{t, Con{u, ts}}), Tn.Turn.edits(t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), Tn.Turn.odd(t)), T.Hs(t, Con{u, ts}), (%Qn.kept.linked(deep, t, Con{u, ts}, Qn.kept.goes(deep, t, Con{u, ts}, kp)) : {Hs(Tn.Turns.linked(Con{u, ts}), _, Tn.Turn.edits(t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), Tn.Turn.odd(t)) == T.Hs(t, Con{u, ts}) : Q.Homes()}; %{{==} : {En.Step.homes(Lk.Linked.step(Tn.Turns.linked(Con{u, ts}), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.users(t), Tn.Turn.odd(t)) == T.Hs(t, Con{u, ts}) : Q.Homes()}} : {Hs(Tn.Turns.linked(Con{u, ts}), Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(Con{u, ts}), Lk.Linked.edited(Tn.Turns.linked(Con{u, ts}), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), deep)), Tn.Turn.edits(t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), Tn.Turn.odd(t)) == _ : Q.Homes()}; %Equal.sym(Lk.Step, Lk.Linked.step(Tn.Turns.linked(Con{u, ts}), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Lk.Step.on(Tn.Turns.linked(Con{u, ts}), Lk.Linked.edited(Tn.Turns.linked(Con{u, ts}), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), deep), Qn.kept.goes(deep, t, Con{u, ts}, kp)) : {Hs(Tn.Turns.linked(Con{u, ts}), Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(Con{u, ts}), Lk.Linked.edited(Tn.Turns.linked(Con{u, ts}), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), deep)), Tn.Turn.edits(t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), Tn.Turn.odd(t)) == En.Step.homes(_, Tn.Turn.users(t), Tn.Turn.odd(t)) : Q.Homes()}; %{{==} : {T.Ps(Tn.Turns.linked(Con{u, ts}), Tn.Turn.runtime(t), Tn.Turn.edits(t), deep) == Qn.Puts(deep, t, Con{u, ts}) : List<&2, Lk.Put>}} : {Hs(Tn.Turns.linked(Con{u, ts}), Lk.Step.linked(Lk.Step.on(Tn.Turns.linked(Con{u, ts}), Lk.Linked.edited(Tn.Turns.linked(Con{u, ts}), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), deep)), Tn.Turn.edits(t), _, Tn.Turn.users(t), Tn.Turn.odd(t)) == En.Step.homes(Lk.Step.on(Tn.Turns.linked(Con{u, ts}), Lk.Linked.edited(Tn.Turns.linked(Con{u, ts}), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), deep), Tn.Turn.users(t), Tn.Turn.odd(t)) : Q.Homes()}; (%T.on.is(Tn.Turns.linked(Con{u, ts}), Tn.Turn.runtime(t), Tn.Turn.edits(t), deep) : {Hs(Tn.Turns.linked(Con{u, ts}), Lk.Step.linked(_), Tn.Turn.edits(t), T.Ps(Tn.Turns.linked(Con{u, ts}), Tn.Turn.runtime(t), Tn.Turn.edits(t), deep), Tn.Turn.users(t), Tn.Turn.odd(t)) == En.Step.homes(_, Tn.Turn.users(t), Tn.Turn.odd(t)) : Q.Homes()}; {==}))) : {En.Homes.are_in(_, Nt.Home.def{s, k}) == False{} : Bool}; out))) : Qc.Given(deep, t, u, ts, s, k, o)}
      {\{Tuple: +p2 => \{Tuple: +e4 => \{Tuple: _ => \{Tuple: m => x2 => (+h4 = {Nt.Home.def{s, k} : Nt.Home}; +h3 = {Nt.Home.def{s, k} : Nt.Home}; +l = Qc.Now(t, u, ts); +d = Qc.Old(u, ts); (b, (old.is(deep, t, u, ts, s, k, o, g, v, b, f), (Equal.trans(U32, Fn.Num(l, h3, v), Nb.Num.fn(l, h3, v), Fn.Num(d, h3, v), n, Equal.trans(U32, Nb.Num.fn(l, h3, v), Nb.Num.fn(d, h3, v), Fn.Num(d, h3, v), (+h22 = {Nt.Home.def{s, k} : Nt.Home}; +l2 = Qc.Now(t, u, ts); +g2 = Tn.Turns.homes(Con{t, Con{u, ts}}); +r2 = Qc.g.right(deep, t, u, ts, s, k, o, g); +ok = Gd.good.of(t, Con{u, ts}, deep, Qc.g.deep(deep, t, u, ts, s, k, o, g), r2); +low = Fl.number.small(deep, l2, g2, h22, o, v, b, Gd.g.fits(deep, l2, Tn.Turn.runtime(t), g2, ok), Gd.g.paged(deep, l2, Tn.Turn.runtime(t), g2, ok), Qc.g.obj(deep, t, u, ts, s, k, o, g), f); +n22 = {St.or.l(En.Home.is_eq(h22, h22), Bool.and(Bool.not(Lk.Home.hides(h22, v)), En.Names.has(En.Home.users(h22, Tn.Turn.users(t)), k)), Q.self.is(h22)) : Yes(Q.Near(h22, v, Tn.Turn.users(t), s, k))}; +c = Ob.Body.filler(); Qn.stays(deep, Qc.g.deep(deep, t, u, ts, s, k, o, g), t, u, ts, r2, Qc.g.kept(deep, t, u, ts, s, k, o, g), h22, {==}, v, low, c, Q.quiet.put(Tn.Turn.edits(t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), Tn.Turn.odd(t), s, k, Qc.g.out(deep, t, u, ts, s, k, o, g), h22, v, c, n22), Q.quiet.cut(Tn.Turn.edits(t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), Tn.Turn.odd(t), s, k, Qc.g.out(deep, t, u, ts, s, k, o, g), h22, v, c, n22))), Equal.sym(U32, Fn.Num(d, h3, v), Nb.Num.fn(d, h3, v), m))), (%Equal.sym(Ob.Rows, Fn.Code.rows(Lk.Home.code(h3, l)), Lk.Linked.rows(o, l), w) : {Ob.Body.bytes(b, _, Nil{}) == Ob.Body.bytes(b, Fn.Code.rows(Lk.Home.code(h3, d)), Nil{}) : Qc.Bs()}; %Equal.sym(Ob.Rows, Fn.Code.rows(Lk.Home.code(h3, d)), Lk.Linked.rows(o, d), (%K.some.inj(Ob.Obj, p2, o, Equal.trans(G.Obj(), Some{p2}, G.Get(Tn.Turns.homes(Con{u, ts}), h4), Some{o}, Equal.sym(G.Obj(), G.Get(Tn.Turns.homes(Con{u, ts}), h4), Some{p2}, e4), Qc.g.old(deep, t, u, ts, s, k, o, g))) : {Fn.Code.rows(Lk.Home.code(h4, Qc.Old(u, ts))) == Lk.Linked.rows(_, Qc.Old(u, ts)) : Ob.Rows}; x2)) : {Ob.Body.bytes(b, Lk.Linked.rows(o, l), Nil{}) == Ob.Body.bytes(b, _, Nil{}) : Qc.Bs()}; Qc.body.same(b, deep, t, u, ts, s, k, o, g, Qc.obj.keep(o, h3, v, b, Qc.g.keeps(deep, t, u, ts, s, k, o, g), f))))))); \{}}; \{}}; \{}}; \{}} : @q3: Gd.Obj.is(Qc.Old(u, ts), Tn.Turns.homes(Con{u, ts}), Nt.Home.def{s, k}, v, b) -> Hq.Stays(Qc.Now(t, u, ts), Qc.Old(u, ts), Nt.Home.def{s, k}, v, b)}(Gd.its.obj(u, ts, Gd.right.before(t, Con{u, ts}, r), s, k, v, b, old.is(deep, t, u, ts, s, k, o, g, v, b, f)))

# LAW
def Hq.a_quiet_home_stays(t, u, ts, deep, ed, r, kept, s, k, v, b, there, out):
  stays.new(deep, t, u, ts, ed, r, kept, s, k, v, b, out, Gd.its.obj(t, Con{u, ts}, r, s, k, v, b, there))
