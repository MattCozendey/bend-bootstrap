# The host: a step from nothing
# =============================
#
# In a step from nothing the edits are all homes of the program. So each home that has an
# object goes out (step.goes).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/shared/proofs/label_sorted.bend as So
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Targets/Wasm/Link/proofs/num_old.bend as Ol
import ../../../Targets/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Targets/Wasm/Link/proofs/num_again.bend as Ag
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ./turns.bend as Tn
import ./host_fns.bend as Fn
import ./host_turn.bend as T
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/turns.bend as Tu

# the step of the turn t starts from nothing, with edits of no program
def Fresh(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> Data:
  Sigma<&2, &2, Ob.Obj, rt => Sigma<&2, &2, List<&2, Be.Edit<Ob.Obj>>, es => K.P2(T.Goes(deep, t, ts, Lk.Linked.empty(), rt, es), Tu.Fair(Ob.Obj, es, Nil{}))>>

def fresh.made(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), m: T.Made(deep, t, ts)) -> Fresh(deep, t, ts):
  match m:
    case Tuple{+m0, g}:
      (Lk.Linked.runtime(m0), (Mk.Again(m0), (g, Ag.again.fair(Lk.Linked.members(m0)))))

def kept.goes(-deep: Nat, -t: Tn.Turn(Ob.Obj, Ob.Obj), -ts: Tn.Turns(Ob.Obj, Ob.Obj), k: T.Kept(deep, t, ts)) -> T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)):
  (_, w) = k
  (_, g) = w
  g

def nil.is() -> {Tn.Turns.linked(Nil{}) == Lk.Linked.empty() : Lk.Linked}:
  {==}

# the first turn
def fresh.first(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), k: T.Kept(deep, t, Nil{}), f: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Nil{})) -> Fresh(deep, t, Nil{}):
  (Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), (Tn.Turn.edits(Ob.Obj, Ob.Obj, t), ((%nil.is() : T.Goes(deep, t, Nil{}, _, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)); kept.goes(deep, t, Nil{}, k)), f)))

# The homes that go out
# ---------------------

def edit.mem(c: Cmp, +i: Nt.Home, +h: Nt.Home, +p: Maybe<&2, Ob.Obj>, +m: Maybe<&2, Ob.Obj>, +r: Fn.Homes(), ec: {Hm.Home.cmp(h, i) == c : Cmp}, w: Either<&2, &2, {m == None{} : Maybe<&2, Ob.Obj>}, Fn.Mem(r, h)>) -> Either<&2, &2, {So.At(Ob.Obj, c, p, m) == None{} : Maybe<&2, Ob.Obj>}, Fn.Mem(Con{i, r}, h)>:
  match c w:
    case EQ{} _:
      Inr{Inl{Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec))}}
    case LT{} Inl{e}:
      Inl{e}
    case LT{} Inr{n}:
      Inr{Inr{n}}
    case GT{} Inl{e}:
      Inl{e}
    case GT{} Inr{n}:
      Inr{Inr{n}}

# a home that has an object after the edits is one of the edits, or of r
def edits.mem(es: List<&2, Be.Edit<Ob.Obj>>, +h: Nt.Home, +o: Ob.Obj, +m: Maybe<&2, Ob.Obj>, +r: Fn.Homes(), w: Either<&2, &2, {m == None{} : Maybe<&2, Ob.Obj>}, Fn.Mem(r, h)>, e: {G.After(Ob.Obj, es, h, m) == Some{o} : Maybe<&2, Ob.Obj>}) -> Fn.Mem(En.Edits.homes(es, r), h):
  match es w:
    case Nil{} Inl{z}:
      K.none.some(Ob.Obj, Fn.Mem(r, h), o, Equal.trans(Maybe<&2, Ob.Obj>, None{}, m, Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, m, None{}, z), e))
    case Nil{} Inr{n}:
      n
    case Con{Be.Edit{+i, +q, +p}, +rest} +w0:
      edits.mem(rest, h, o, So.At(Ob.Obj, Hm.Home.cmp(h, i), p, m), Con{i, r}, edit.mem(Hm.Home.cmp(h, i), i, h, p, m, r, {==}, w0), e)

def none.its(h: Nt.Home) -> {Me.Its(Lk.Linked.members(Lk.Linked.empty()), h) == None{} : Maybe<&2, Ob.Obj>}:
  match h:
    case Nt.Home.def{Nt.Side.call{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

def with.members(o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +cs: Lk.Changes, +ps: List<&2, Lk.Put>, +deep: Nat) -> {Lk.Linked.members(Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), cs, deep), ps)) == Lk.Members.numbers(ps, Ol.Now(es, Lk.Linked.members(o))) : Me.Members()}:
  match o:
    case Lk.Linked{_, _, _, _, _}:
      {==}

# FACT: the object of a home after a step from nothing
def fresh.obj(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, f: Tu.Fair(Ob.Obj, es, Nil{}), +h: Nt.Home, +d: Ol.Def(h)) -> {Me.Its(Lk.Linked.members(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep))), h) == G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, Nil{}), h) : Maybe<&2, Ob.Obj>}:
  +o = Lk.Linked.empty()
  +ps = T.Ps(o, rt, es, deep)
  %T.on.linked(o, rt, es, deep) : {Me.Its(Lk.Linked.members(_), h) == G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, Nil{}), h) : Maybe<&2, Ob.Obj>}
  %Equal.sym(Me.Members(), Lk.Linked.members(Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o, rt, es), Lk.Linked.pages(o), T.Cs(o, rt, es, deep), deep), ps)), Lk.Members.numbers(ps, Ol.Now(es, Lk.Linked.members(o))), with.members(o, rt, es, T.Cs(o, rt, es, deep), ps, deep)) : {Me.Its(_, h) == G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, Nil{}), h) : Maybe<&2, Ob.Obj>}
  Equal.trans(Maybe<&2, Ob.Obj>, Me.Its(Lk.Members.numbers(ps, Ol.Now(es, Lk.Linked.members(o))), h), Me.Its(Ol.Now(es, Lk.Linked.members(o)), h), G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, Nil{}), h), Ag.numbers.obj(ps, h, Ol.Now(es, Lk.Linked.members(o))),
    Ag.now.obj(es, Nil{}, Lk.Linked.members(o), h, d, Unit{}, f, none.its(h)))

def fresh.homes(+rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, +us: Tn.Users(), +os: Fn.Homes()) -> {En.Edits.homes(es, Nil{}) == En.Step.homes(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep), us, os) : Fn.Homes()}:
  %T.on.is(Lk.Linked.empty(), rt, es, deep) : {En.Edits.homes(es, Nil{}) == En.Step.homes(_, us, os) : Fn.Homes()}
  {==}

# the home h with the object o is among those that go out
def step.goes(+s: Lk.Step, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, +us: Tn.Users(), +os: Fn.Homes(), +g: {s == Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep) : Lk.Step}, f: Tu.Fair(Ob.Obj, es, Nil{}), +h: Nt.Home, +d: Ol.Def(h), +o: Ob.Obj, e: {Me.Its(Lk.Linked.members(Lk.Step.linked(s)), h) == Some{o} : Maybe<&2, Ob.Obj>}) ->
  Fn.Mem(En.Step.homes(s, us, os), h):
  %Equal.sym(Lk.Step, s, Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep), g) : Fn.Mem(En.Step.homes(_, us, os), h)
  %fresh.homes(rt, es, deep, us, os) : Fn.Mem(_, h)
  edits.mem(es, h, o, None{}, Nil{}, Inl{{==}}, Equal.trans(Maybe<&2, Ob.Obj>, G.After(Ob.Obj, es, h, None{}), G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, Nil{}), h), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, Nil{}), h), G.After(Ob.Obj, es, h, None{}), G.edits.get(Ob.Obj, es, Nil{}, h, Unit{})),
    Equal.trans(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, Nil{}), h), Me.Its(Lk.Linked.members(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep))), h), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, Me.Its(Lk.Linked.members(Lk.Step.linked(Lk.Step.on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep))), h), G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, Nil{}), h), fresh.obj(rt, es, deep, f, h, d)),
      (%g : {Me.Its(Lk.Linked.members(Lk.Step.linked(_)), h) == Some{o} : Maybe<&2, Ob.Obj>}; e))))
