# The host: a step from nothing
# =============================
#
# In a step from nothing the edits are all homes of the program. So each home that has an
# object goes out (step.goes).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_order.bend as O
import ../../../Compiler/Wasm/Link/proofs/num_sorted.bend as So
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Compiler/Wasm/Link/proofs/num_old.bend as Ol
import ../../../Compiler/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Compiler/Wasm/Link/proofs/num_again.bend as Ag
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./turns.bend as Tn
import ./host_fns.bend as Fn
import ./host_turn.bend as T

# the step of the turn t starts from nothing, with edits of no program
def Fresh(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns()) -> Data:
  Sigma<&2, &2, Ob.Obj, rt => Sigma<&2, &2, List<&2, Lk.Edit>, es => K.P2(T.Goes(deep, t, ts, Lk.Linked.empty(), rt, es), E.Fair(es, Nil{}))>>

def fresh.made(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns(), m: T.Made(deep, t, ts)) -> Fresh(deep, t, ts):
  match m:
    case Tuple{+m0, g}:
      (Lk.Linked.runtime(m0), (Mk.Again(m0), (g, Ag.again.fair(Lk.Linked.members(m0)))))

def kept.goes(-deep: Nat, -t: Tn.Turn, -ts: Tn.Turns(), k: T.Kept(deep, t, ts)) -> T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)):
  (_, w) = k
  (_, g) = w
  g

# the first turn
def fresh.first(+deep: Nat, +t: Tn.Turn, k: T.Kept(deep, t, Nil{}), f: E.Fair(Tn.Turn.edits(t), Nil{})) -> Fresh(deep, t, Nil{}):
  (Tn.Turn.runtime(t), (Tn.Turn.edits(t), ((%{{==} : {Tn.Turns.linked(Nil{}) == Lk.Linked.empty() : Lk.Linked}} : T.Goes(deep, t, Nil{}, _, Tn.Turn.runtime(t), Tn.Turn.edits(t)); kept.goes(deep, t, Nil{}, k)), f)))

# a home that has an object after the edits is one of the edits, or of r
def edits.mem(es: List<&2, Lk.Edit>, +h: Nt.Home, +o: Ob.Obj, +m: G.Obj(), +r: Fn.Homes(), w: Either<&2, &2, {m == None{} : G.Obj()}, Fn.Mem(r, h)>, e: {G.After(es, h, m) == Some{o} : G.Obj()}) -> Fn.Mem(En.Edits.homes(es, r), h):
  match es w:
    case Nil{} Inl{z}:
      K.none.some(Ob.Obj, Fn.Mem(r, h), o, Equal.trans(G.Obj(), None{}, m, Some{o}, Equal.sym(G.Obj(), m, None{}, z), e))
    case Nil{} Inr{n}:
      n
    case Con{Lk.Edit{+i, _, +p}, +rest} +w0:
      edits.mem(rest, h, o, So.At(Ob.Obj, Lk.Home.cmp(h, i), p, m), Con{i, r}, {\{EQ: ec2 => _ => Inr{Inl{Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec2))}}; \{LT: ec2 => \{Inl: +w2857 => Inl{w2857}; \{Inr: +w2858 => Inr{Inr{w2858}}; \{}}}; \{GT: ec2 => \{Inl: +w2859 => Inl{w2859}; \{Inr: +w2860 => Inr{Inr{w2860}}; \{}}}; \{}}}} : @c2: Cmp -> @ec2: {Lk.Home.cmp(h, i) == c2 : Cmp} -> @w2: Either<&2, &2, {m == None{} : G.Obj()}, Fn.Mem(r, h)> -> Either<&2, &2, {So.At(Ob.Obj, c2, p, m) == None{} : G.Obj()}, Fn.Mem(Con{i, r}, h)>}(Lk.Home.cmp(h, i), {==}, w0), e)

# the home h with the object o is among those that go out
def step.goes(+s: Lk.Step, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, +deep: Nat, +us: Tn.Users(), +os: Fn.Homes(), +g: {s == Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep) : Lk.Step}, f: E.Fair(es, Nil{}), +h: Nt.Home, +d: Ol.Def(h), +o: Ob.Obj, e: {Me.Its(Lk.Linked.members(Lk.Step.linked(s)), h) == Some{o} : G.Obj()}) ->
  Fn.Mem(En.Step.homes(s, us, os), h):
  %Equal.sym(Lk.Step, s, Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep), g) : Fn.Mem(En.Step.homes(_, us, os), h)
  %{(%T.on.is(Lk.Linked.empty(), rt, es, deep) : {En.Edits.homes(es, Nil{}) == En.Step.homes(_, us, os) : Fn.Homes()}; {==}) : {En.Edits.homes(es, Nil{}) == En.Step.homes(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep), us, os) : Fn.Homes()}} : Fn.Mem(_, h)
  edits.mem(es, h, o, None{}, Nil{}, Inl{{==}}, Equal.trans(G.Obj(), G.After(es, h, None{}), G.Get(G.Reg.edits(es, Nil{}), h), Some{o}, Equal.sym(G.Obj(), G.Get(G.Reg.edits(es, Nil{}), h), G.After(es, h, None{}), G.edits.get(es, Nil{}, h, Unit{})),
    Equal.trans(G.Obj(), G.Get(G.Reg.edits(es, Nil{}), h), Me.Its(Lk.Linked.members(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep))), h), Some{o}, Equal.sym(G.Obj(), Me.Its(Lk.Linked.members(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep))), h), G.Get(G.Reg.edits(es, Nil{}), h), (+o3 = Lk.Linked.empty(); +ps = T.Ps(o3, rt, es, deep); %T.on.linked(o3, rt, es, deep) : {Me.Its(Lk.Linked.members(_), h) == G.Get(G.Reg.edits(es, Nil{}), h) : G.Obj()}; %Equal.sym(Me.Members(), Lk.Linked.members(Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o3, rt, es), Lk.Linked.pages(o3), T.Cs(o3, rt, es, deep), deep), ps)), Lk.Members.numbers(ps, Ol.Now(es, Lk.Linked.members(o3))), {\{Lk.Linked: _ => _ => _ => _ => _ => {==}; \{}} : @o2: Lk.Linked -> {Lk.Linked.members(Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o2, rt, es), Lk.Linked.pages(o2), T.Cs(o3, rt, es, deep), deep), ps)) == Lk.Members.numbers(ps, Ol.Now(es, Lk.Linked.members(o2))) : Me.Members()}}(o3)) : {Me.Its(_, h) == G.Get(G.Reg.edits(es, Nil{}), h) : G.Obj()}; Equal.trans(G.Obj(), Me.Its(Lk.Members.numbers(ps, Ol.Now(es, Lk.Linked.members(o3))), h), Me.Its(Ol.Now(es, Lk.Linked.members(o3)), h), G.Get(G.Reg.edits(es, Nil{}), h), Ag.numbers.obj(ps, h, Ol.Now(es, Lk.Linked.members(o3))), Ag.now.obj(es, Nil{}, Lk.Linked.members(o3), h, d, Unit{}, f, {\{Nt.Home.def: \{Nt.Side.call: _ => {==}; \{Nt.Side.value: _ => {==}; \{Nt.Side.tree: _ => {==}; \{}}}}; \{Nt.Home.rt: {==}; \{}}} : @h2: Nt.Home -> {Me.Its(Lk.Linked.members(Lk.Linked.empty()), h2) == None{} : G.Obj()}}(h))))),
      (%g : {Me.Its(Lk.Linked.members(Lk.Step.linked(_)), h) == Some{o} : G.Obj()}; e))))
