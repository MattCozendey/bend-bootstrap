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
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/word.bend as W
import ../../../Shared/shared.bend as Sd
import ./prog_one.bend as Sprog_o
import ./host_fresh.bend as Shost_f
import ./prog_test.bend as Sprog_t
import ./terms.bend as Te
import ../../../Compiler/Wasm/Link/proofs/terms.bend as Te2

def Name() -> Data:
  List<&2, Word(8n)>

# The choice
# ----------

# the homes that go out in the step from o to l
def Hs(+o: Lk.Linked, +l: Lk.Linked, +es: List<&2, Lk.Edit>, +ps: List<&2, Lk.Put>, +us: Tn.Users(), +os: Q.Homes()) -> Q.Homes():
  En.Step.homes.if(Nat.is_eq(Lk.Linked.count(o), 0n), Se.Names.same(Te.others.labels(o), Te.others.labels(l)), l, es, ps, us, os)

def among.in(hs: Q.Homes(), +h: Nt.Home, e: K.Yes(Ag.Among(hs, h))) -> K.Yes(En.Homes.are_in(hs, h)):
  match hs:
    case Nil{}:
      e
    case Con{+i, +rest}:
      Q.or.case(Cmp.is_eq(Lk.Home.cmp(h, i)), Ag.Among(rest, h), K.Yes(En.Homes.are_in(hs, h)), e,
        a => Bo.or.l(En.Home.is_eq(i, h), En.Homes.are_in(rest, h), (%O.eq.cmp(h, i, a) : K.Yes(En.Home.is_eq(_, h)); Sprog_o.home.same(h))),
        b => Bo.or.r(En.Home.is_eq(i, h), En.Homes.are_in(rest, h), among.in(rest, h, b)))

# what the choice says of the home of the side s of k, which has the object o
def Kept(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name()) -> Data:
  K.P2(K.No(En.Homes.are_in(Q.Out(Tn.Turn.edits(t), Qn.Puts(deep, t, Con{u, ts}), Tn.Turn.users(t), Tn.Turn.odd(t)), Nt.Home.def{s, k})), {Qc.Labels(Qc.Now(t, u, ts)) == Qc.Labels(Qc.Old(u, ts)) : L.Names()})

# the function v of the home is b before the turn too
def old.is(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +s: Nt.Side, +k: Name(), +o: Ob.Obj, +g: Qc.Given(deep, t, u, ts, s, k, o), +v: Nat, +b: Ob.Body, f: {Te2.get.of2(o, v) == Some{b} : Maybe<&2, Ob.Body>}) -> Fn.Is(Qc.Old(u, ts), Nt.Home.def{s, k}, v, b):
  +h = {Nt.Home.def{s, k} : Nt.Home}
  +l = Qc.Old(u, ts)
  -t1 = Lk.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l))
  +m = Lk.Homes.get(Lk.Member, h, Lk.Linked.members(l))
  +r = Th.right.rest(t, Con{u, ts}, Qc.g.right(deep, t, u, ts, s, k, o, g))
  {\{Tuple: a => _ => a; \{}} : @e2: K.P2({Fn.At(Fn.Code.bodies(Lk.Member.code(t1, l)), v) == Some{b} : Maybe<&2, Ob.Body>}, {Lk.Numbers.at(Fn.Code.numbers(Lk.Member.code(t1, l)), v) == Ob.Fns.at(Lk.Member.fns(t1), v) : U32}) -> Fn.Is(l, Nt.Home.def{s, k}, v, b)}(Sl.member.of(m, l, o, v, b, Ob.Fns.at(Lk.Member.fns(m), v), (%Qc.g.old(deep, t, u, ts, s, k, o, g) : {Me.Its(Lk.Linked.members(l), h) == _ : G.Obj()}; La.the_turns_objects(u, ts, Th.right.comes(u, ts, r), h, {==})), f, {==}))

def stays.new(+deep: Nat, +t: Tn.Turn, +u: Tn.Turn, +ts: Tn.Turns(), +ed: T.Is(deep), +r: Tn.Right(Con{t, Con{u, ts}}), +kp: T.Kept(deep, t, Con{u, ts}), +s: Nt.Side, +k: Name(), +v: Nat, +b: Ob.Body, +out: K.No(En.Homes.are_in(T.Hs(t, Con{u, ts}), Nt.Home.def{s, k})),
  q: Gd.Obj.is(Qc.Now(t, u, ts), Tn.Turns.homes(Con{t, Con{u, ts}}), Nt.Home.def{s, k}, v, b)) -> Hq.Stays(Qc.Now(t, u, ts), Qc.Old(u, ts), Nt.Home.def{s, k}, v, b):
  match q:
    case Tuple{+o, Tuple{+e, Tuple{+f, Tuple{n, w}}}}:
      +t14 = Tn.Turns.homes(Con{t, Con{u, ts}})
      +t13 = Qc.Labels(Qc.Old(u, ts))
      +t11 = Tn.Turns.homes(Con{u, ts})
      +t10 = Qc.Now(t, u, ts)
      +t9 = Tn.Turn.runtime(t)
      -t8 = Kept(deep, t, u, ts, s, k)
      +t7 = Tn.Turn.odd(t)
      +t6: Nt.Home = Nt.Home.def{s, k}
      +t5 = Qn.Puts(deep, t, Con{u, ts})
      +t4 = Tn.Turn.users(t)
      +t3 = Tn.Turns.linked(Con{u, ts})
      +t2 = Tn.Turn.edits(t)
      -t1 = Lk.Step.on(t3, Lk.Linked.edited(t3, t9, t2), t2, deep)
      -t16 = Hs(t3, Lk.Step.linked(t1), t2, t5, t4, t7)
      +g = {{\{Tuple: a => b2 => (ed, (r, (kp, (a, (b2, e))))); \{}} : @c2: t8 -> Qc.Given(deep, t, u, ts, s, k, o)}({\{True: _ => ez2 => eq2 => out2 => (+h = {t6 : Nt.Home}; +es = t2; +g1 = t11; {\{Nil: e3 => z2 => K.none.some(Ob.Body, t8, b, (%E.get.none(Ob.Body, Nil{}, v, K.le.of_zero(v)) : {_ == Some{b} : Maybe<&2, Ob.Body>}; e3)); \{Con: _ => +rest => e3 => z2 => K.zero.succ(t8, List.length(&2, Ob.Body, rest), Equal.sym(Nat, 1n+List.length(&2, Ob.Body, rest), 0n, z2)); \{}}} : @bs2: List<&2, Ob.Body> -> @e3: {List.get(&2, Ob.Body, bs2, v) == Some{b} : Maybe<&2, Ob.Body>} -> @z2: {List.length(&2, Ob.Body, bs2) == 0n : Nat} -> t8}(Lk.Obj.bodies(o), f, (%By.nat(Lk.Obj.count(o), n2 => @e2: K.Yes(Nat.is_le(n2, Sa.Count(g1))) -> {n2 == 0n : Nat}, e2 => {==}, +p => e2 => K.ff({1n+p == 0n : Nat}, (%K.eq.nat(Lk.Linked.count(Qc.Old(u, ts)), 0n, ez2) : K.Yes(Nat.is_le(1n+p, _)); %Equal.sym(Nat, Lk.Linked.count(Qc.Old(u, ts)), Sa.Count(g1), La.the_turns_count(u, ts, Th.right.comes(u, ts, Th.right.rest(t, Con{u, ts}, r)))) : K.Yes(Nat.is_le(1n+p, _)); e2)))((%{(+h2 = {t6 : Nt.Home}; +es2 = t2; +g12 = t11; (%E.after.quiet(es2, h2, G.Get(g12, h2), Q.none.of(Lk.Edit, E.Edited(es, h), E.not.by(Maybe.is_some(&2, Lk.Edit, E.Edited(es, h)), x => Q.clash(En.Edits.homes(es, Nil{}), h, Q.edits.in(es, Nil{}, h, x), out2)))) : {_ == Some{o} : G.Obj()}; (%G.edits.get(es2, g12, h2, Sprog_t.turns.is(Con{u, ts})) : {_ == Some{o} : G.Obj()}; e))) : {G.Get(t11, t6) == Some{o} : G.Obj()}} : K.Yes(Nat.is_le(Lk.Maybe.count(_), Sa.Count(g1))); Ol.count.le(g1, h))) : {List.length(&2, Ob.Body, Lk.Obj.bodies(o)) == _ : Nat}; E.count.len(o)))); \{False: \{False: ez2 => eq2 => out2 => (+h = {t6 : Nt.Home}; +ms = Lk.Linked.members(t10); K.ft(t8, Q.clash(Lk.Homes.all(ms), h, among.in(Lk.Homes.all(ms), h, Ag.in.all(ms, h, (%Equal.sym(G.Obj(), Me.Its(ms, h), Some{o}, (%e : {Me.Its(ms, h) == _ : G.Obj()}; La.the_turns_objects(t, Con{u, ts}, Th.right.comes(t, Con{u, ts}, r), h, {==}))) : K.Yes(Maybe.is_some(&2, Ob.Obj, _)); {==}))), out2))); \{True: ez2 => eq2 => out2 => (out2, Equal.sym(L.Names(), t13, Qc.Labels(t10), Ps.names.eq(t13, Qc.Labels(t10), eq2))); \{}}}; \{}}} : @z3: Bool -> @q2: Bool -> @ez2: {Nat.is_eq(Lk.Linked.count(Qc.Old(u, ts)), 0n) == z3 : Bool} -> @eq2: {Se.Names.same(t13, Qc.Labels(t10)) == q2 : Bool} -> @+out2: K.No(En.Homes.are_in(En.Step.homes.if(z3, q2, t10, t2, t5, t4, t7), t6)) -> t8}(Nat.is_eq(Lk.Linked.count(Qc.Old(u, ts)), 0n), Se.Names.same(t13, Qc.Labels(t10)), {==}, {==}, (%Equal.sym(Q.Homes(), Hs(t3, Tn.Turns.linked(Con{t, Con{u, ts}}), t2, t5, t4, t7), T.Hs(t, Con{u, ts}), (%Qn.kept.linked(deep, t, Con{u, ts}, Shost_f.kept.goes(deep, t, Con{u, ts}, kp)) : {Hs(t3, _, t2, t5, t4, t7) == T.Hs(t, Con{u, ts}) : Q.Homes()}; %{{==} : {En.Step.homes(Lk.Linked.step(t3, t9, t2), t4, t7) == T.Hs(t, Con{u, ts}) : Q.Homes()}} : {t16 == _ : Q.Homes()}; %Equal.sym(Lk.Step, Lk.Linked.step(t3, t9, t2), t1, Shost_f.kept.goes(deep, t, Con{u, ts}, kp)) : {t16 == En.Step.homes(_, t4, t7) : Q.Homes()}; %{{==} : {T.Ps(t3, t9, t2, deep) == t5 : List<&2, Lk.Put>}} : {Hs(t3, Lk.Step.linked(t1), t2, _, t4, t7) == En.Step.homes(t1, t4, t7) : Q.Homes()}; (%T.on.is(t3, t9, t2, deep) : {Hs(t3, Lk.Step.linked(_), t2, T.Ps(t3, t9, t2, deep), t4, t7) == En.Step.homes(_, t4, t7) : Q.Homes()}; {==}))) : K.No(En.Homes.are_in(_, t6)); out))) : Qc.Given(deep, t, u, ts, s, k, o)}
      +t15 = old.is(deep, t, u, ts, s, k, o, g, v, b, f)
      +t12 = Qc.g.out(deep, t, u, ts, s, k, o, g)
      {\{Tuple: p2 => \{Tuple: e4 => \{Tuple: _ => \{Tuple: m => x2 => (+h4 = {t6 : Nt.Home}; +h3 = {t6 : Nt.Home}; +l = t10; +d = Qc.Old(u, ts); (b, (t15, (Equal.trans(U32, Fn.Num(l, h3, v), Nb.Num.fn(l, h3, v), Fn.Num(d, h3, v), n, (%Equal.sym(U32, Fn.Num(d, h3, v), Nb.Num.fn(d, h3, v), m) : {Nb.Num.fn(l, h3, v) == _ : U32}; (+h22 = {t6 : Nt.Home}; +l2 = t10; +g2 = t14; +r2 = Qc.g.right(deep, t, u, ts, s, k, o, g); +ok = Gd.good.of(t, Con{u, ts}, deep, Qc.g.deep(deep, t, u, ts, s, k, o, g), r2); +low = Fl.number.small(deep, l2, g2, h22, o, v, b, Gd.g.fits(deep, l2, t9, g2, ok), Gd.g.paged(deep, l2, t9, g2, ok), Qc.g.obj(deep, t, u, ts, s, k, o, g), f); +n22 = {Bo.or.l(En.Home.is_eq(h22, h22), Bool.and(Bool.not(Lk.Home.hides(h22, v)), Sd.Names.has(En.Home.users(h22, t4), k)), Sprog_o.home.same(h22)) : K.Yes(Q.Near(h22, v, t4, s, k))}; +c = Ob.Body.filler(); Qn.stays(deep, Qc.g.deep(deep, t, u, ts, s, k, o, g), t, u, ts, r2, Qc.g.kept(deep, t, u, ts, s, k, o, g), h22, {==}, v, low, c, Q.quiet.put(t2, t5, t4, t7, s, k, t12, h22, v, c, n22), Q.quiet.cut(t2, t5, t4, t7, s, k, t12, h22, v, c, n22))))), (%Equal.sym(Ob.Rows, Fn.Code.rows(Lk.Home.code(h3, l)), Lk.Linked.rows(o, l), w) : {Ob.Body.bytes(b, _, Nil{}) == Ob.Body.bytes(b, Fn.Code.rows(Lk.Home.code(h3, d)), Nil{}) : Qc.Bs()}; %Equal.sym(Ob.Rows, Fn.Code.rows(Lk.Home.code(h3, d)), Lk.Linked.rows(o, d), (%K.some.inj(Ob.Obj, p2, o, (%e4 : {_ == Some{o} : G.Obj()}; Qc.g.old(deep, t, u, ts, s, k, o, g))) : {Fn.Code.rows(Lk.Home.code(h4, Qc.Old(u, ts))) == Lk.Linked.rows(_, Qc.Old(u, ts)) : Ob.Rows}; x2)) : {Ob.Body.bytes(b, Lk.Linked.rows(o, l), Nil{}) == Ob.Body.bytes(b, _, Nil{}) : Qc.Bs()}; Qc.body.same(b, deep, t, u, ts, s, k, o, g, Qc.obj.keep(o, h3, v, b, (+os = t7; By.bool(Lk.Home.keeps(t6, o), a => @e: K.Yes(Bool.or(a, En.Homes.are_in(os, t6))) -> K.Yes(a), e => {==}, e => (%{(+h = {t6 : Nt.Home}; +m = En.Puts.moves(t5, t4, En.Funcs.moves(Lk.Edits.cuts(t2), t4, En.Moves{En.Picked.empty(), Nil{}})); E.not.by(En.Homes.are_in(os, h), e => Q.clash(Q.Out(t2, t5, t4, os), h, Q.homes.in(m, En.Edits.homes(t2, os), s, k, Bo.or.r(Q.Has(m, s, k), En.Homes.are_in(En.Edits.homes(t2, os), h), Q.edits.keep(t2, os, h, e))), t12))) : K.No(En.Homes.are_in(os, t6))} : {_ == True{} : Bool}; e))(Qc.odd.at(t14, os, t6, o, {\{Tuple: _ => a2 => a2; \{}} : @c2: Tn.Chosen(t, Con{u, ts}) -> Tn.Odd(t14, t7)}(Gd.right.chosen(t, Con{u, ts}, Qc.g.right(deep, t, u, ts, s, k, o, g))), Qc.g.obj(deep, t, u, ts, s, k, o, g)))), f))))))); \{}}; \{}}; \{}}; \{}} : @q3: Gd.Obj.is(Qc.Old(u, ts), t11, t6, v, b) -> Hq.Stays(t10, Qc.Old(u, ts), t6, v, b)}(Gd.its.obj(u, ts, Th.right.rest(t, Con{u, ts}, r), s, k, v, b, t15))

# LAW
def Hq.a_quiet_home_stays(t, u, ts, deep, ed, r, kept, s, k, v, b, there, out):
  stays.new(deep, t, u, ts, ed, r, kept, s, k, v, b, out, Gd.its.obj(t, Con{u, ts}, r, s, k, v, b, there))
