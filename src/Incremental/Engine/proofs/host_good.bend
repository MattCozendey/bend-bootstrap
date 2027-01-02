# The host: a program after some turns
# ====================================
#
# After turns that are right, each function of the program is in the slot at its number
# (fn.at). This follows from the laws on the turns (laws.bend, F).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_func.bend as F
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Compiler/Wasm/Link/proofs/num_hash.bend as Hs
import ../../../Compiler/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Compiler/Wasm/Link/proofs/num_new.bend as Nw
import ../../../Compiler/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Compiler/Wasm/Link/proofs/num_parts.bend as P
import ../../../Compiler/Wasm/Link/proofs/num_whole.bend as W
import ../../../Compiler/Wasm/Link/proofs/fn_laws.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ./turns.bend as Tn
import ./laws.bend as Lw
import ./host_fns.bend as Fn
import ./host_nums.bend as M
import ./host_turn.bend as T
# the proofs of the laws that are used here
import ./all_laws.bend as Al
import ./all_homes.bend as Ah
import ./turn_homes.bend as Sturn_h
import ../../../Compiler/Wasm/Link/proofs/terms.bend as Te

# A right program
# ---------------

# the program l with the runtime rt and the homes g, whose tree of pages has the depth deep
def Good(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg()) -> Data:
  K.P2({Lk.Linked.runtime(l) == rt : Ob.Obj}, K.P2(Hs.Deep(deep), K.P2(Sa.Paged(deep, g, l), K.P2(W.Fits(deep, l), K.P2(K.Yes(Lk.Linked.fits(l)),
    K.P2(K.Yes(Te.are_new.Part(g, rt)), {Sa.Homes.of(g) == g : G.Reg()}))))))

def Chain(+deep: Nat, +l: Lk.Linked) -> Data:
  P.Chain(W.All(deep, l), 0n)

def Total(+deep: Nat, +l: Lk.Linked) -> Data:
  K.Yes(Nu.fits(32n, P.Total(W.All(deep, l))))

def Slots(+deep: Nat, +l: Lk.Linked) -> M.Ns():
  Nb.Parts.slots(W.All(deep, l))

def g.run(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(), h: Good(deep, l, rt, g)) -> {Lk.Linked.runtime(l) == rt : Ob.Obj}:
  (a, _) = h
  a

def g.deep(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(), h: Good(deep, l, rt, g)) -> Hs.Deep(deep):
  (_, (a, _)) = h
  a

def g.paged(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(), h: Good(deep, l, rt, g)) -> Sa.Paged(deep, g, l):
  (_, (_, (a, _))) = h
  a

def g.few(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(), h: Good(deep, l, rt, g)) -> W.Fits(deep, l):
  (_, (_, (_, (a, _)))) = h
  a

def g.fits(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(), h: Good(deep, l, rt, g)) -> K.Yes(Lk.Linked.fits(l)):
  (_, (_, (_, (_, (a, _))))) = h
  a

def g.new(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(), h: Good(deep, l, rt, g)) -> K.Yes(Te.are_new.Part(g, rt)):
  (_, (_, (_, (_, (_, (a, _)))))) = h
  a

def g.homes(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(), h: Good(deep, l, rt, g)) -> {Sa.Homes.of(g) == g : G.Reg()}:
  (_, (_, (_, (_, (_, (_, a)))))) = h
  a

def g.good(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(), h: Good(deep, l, rt, g)) -> W.Good(deep, l):
  {\{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}} : @p2: Sa.Paged(deep, g, l) -> W.Good(deep, l)}(g.paged(deep, l, rt, g, h))

def g.sound(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(), h: Good(deep, l, rt, g)) -> Sa.Sound(deep, deep, g, Lk.Linked.width(l), 0n, Lk.Linked.pages(l)):
  {\{Tuple: _ => \{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}}; \{}} : @p2: Sa.Paged(deep, g, l) -> Sa.Sound(deep, deep, g, Lk.Linked.width(l), 0n, Lk.Linked.pages(l))}(g.paged(deep, l, rt, g, h))

# FACT: its parts follow each other, and all numbers fit
def good.chain(+deep: Nat, +l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(), +h: Good(deep, l, rt, g)) -> Chain(deep, l):
  W.chain(deep, l, g.deep(deep, l, rt, g, h), g.good(deep, l, rt, g, h), g.few(deep, l, rt, g, h))

def good.total(+deep: Nat, +l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(), +h: Good(deep, l, rt, g)) -> Total(deep, l):
  Fl.total.fits(deep, l, g.deep(deep, l, rt, g, h), g.good(deep, l, rt, g, h), g.few(deep, l, rt, g, h), g.fits(deep, l, rt, g, h))

def good.owned(+deep: Nat, +l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(), +h: Good(deep, l, rt, g)) -> P.Owned(W.All(deep, l)):
  W.owned(deep, g, l, g.good(deep, l, rt, g, h), g.sound(deep, l, rt, g, h))

# FACT: the function u of the runtime
def rt.at(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(), +h: Good(deep, l, rt, g), +u: Nat, +b: Ob.Body, e: Fn.Is(l, Nt.Home.rt{}, u, b)) -> {M.At(Slots(deep, l), U32.to_nat(Fn.Num(l, Nt.Home.rt{}, u))) == M.Fun(Nt.Home.rt{}, u, b) : Maybe<&2, Nb.Slot>}:
  Fl.runtime.at(deep, l, g.deep(deep, l, rt, g, h), g, rt, g.run(deep, l, rt, g, h), g.paged(deep, l, rt, g, h), g.few(deep, l, rt, g, h), g.fits(deep, l, rt, g, h), u, b, (%g.run(deep, l, rt, g, h) : {List.get(&2, Ob.Body, Lk.Obj.bodies(_), u) == Some{b} : Maybe<&2, Ob.Body>}; e))

# the number of a function by the parts
def Number(+deep: Nat, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  {Nb.Num.fn(l, h, u) == Maybe.default(&2, U32, Sa.Parts.where(W.All(deep, l), F.Fn(h, u, b)), 0) : U32}

# a member of the program, its object and its numbers
def Mem(+m: Maybe<&2, Lk.Member>, +l: Lk.Linked, +u: Nat, +b: Ob.Body) -> Data:
  Sigma<&2, &2, Ob.Obj, o => K.P2({Lk.Member.obj(m) == Some{o} : G.Obj()}, K.P2({Te.get.of2(o, u) == Some{b} : Maybe<&2, Ob.Body>},
    K.P2({Lk.Numbers.at(Fn.Code.numbers(Lk.Member.code(m, l)), u) == Ob.Fns.at(Lk.Member.fns(m), u) : U32}, {Fn.Code.rows(Lk.Member.code(m, l)) == Lk.Linked.rows(o, l) : Ob.Rows})))>

def member(m: Maybe<&2, Lk.Member>, +l: Lk.Linked, +u: Nat, +b: Ob.Body, e: {Fn.At(Fn.Code.bodies(Lk.Member.code(m, l)), u) == Some{b} : Maybe<&2, Ob.Body>}) -> Mem(m, l, u, b):
  match m:
    case Some{Lk.Member{+o, _}}:
      (o, ({==}, (e, ({==}, {==}))))
    case None{}:
      K.none.some(Ob.Body, Mem(m, l, u, b), b, (%Fn.at.nil(u) : {_ == Some{b} : Maybe<&2, Ob.Body>}; e))
# Turns
# -----


def right.chosen(+t: Tn.Turn, +ts: Tn.Turns(), r: Tn.Right(Con{t, ts})) -> Tn.Chosen(t, ts):
  -t1 = K.Yes(Lk.Linked.fits(Tn.Turns.linked(Con{t, ts})))
  K.p2.fst(Tn.Chosen(t, ts), Tn.Right(ts), K.p2.snd(t1, K.P2(Tn.Chosen(t, ts), Tn.Right(ts)), K.p2.snd(E.Fair(Tn.Turn.edits(t), Tn.Turns.homes(ts)), K.P2(t1, K.P2(Tn.Chosen(t, ts), Tn.Right(ts))), r)))

def few(+t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts})) -> Lw.Few(Tn.Turns.linked(Con{t, ts})):
  Fi.fits.count(Tn.Turns.linked(Con{t, ts}), Sturn_h.right.fits(t, ts, r))

# FACT: the program after a turn is a right one
def good.of(+t: Tn.Turn, +ts: Tn.Turns(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts})) -> Good(deep, Tn.Turns.linked(Con{t, ts}), Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts})):
  +t1 = Tn.Turns.linked(Con{t, ts})
  +c = Sturn_h.right.comes(t, ts, r)
  +f = Sturn_h.right.fits(t, ts, r)
  (Lw.the_turns_runtime(t, ts), ((%ed : Hs.Deep(_); Hs.deep()), ((%ed : Sa.Paged(_, Tn.Turns.homes(Con{t, ts}), t1); Lw.the_turns_pages(t, ts, c, few(t, ts, r))), ((%ed : W.Fits(_, t1); W.few(t1, f)), (f,
    (Lw.the_turns_new(t, ts, c), Lw.the_turns_homes(t, ts, c)))))))

def number.of(+t: Tn.Turn, +ts: Tn.Turns(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +d: K.Yes(E.Def.is(h)), +u: Nat, +b: Ob.Body, low: K.Yes(Nu.fits(32n, 1n+u))) -> Number(deep, Tn.Turns.linked(Con{t, ts}), h, u, b):
  +t1 = Tn.Turns.linked(Con{t, ts})
  -t2 = Sa.Where(t1, F.Fn(h, u, b))
  Equal.trans(U32, Nb.Num.fn(t1, h, u), t2, Maybe.default(&2, U32, Sa.Parts.where(W.All(deep, t1), F.Fn(h, u, b)), 0),
    Lw.the_turns_numbers(t, ts, Sturn_h.right.comes(t, ts, r), few(t, ts, r), h, d, u, low, b), (%ed : {t2 == Maybe.default(&2, U32, Sa.Parts.where(W.All(_, t1), F.Fn(h, u, b)), 0) : U32}; Equal.sym(U32, Maybe.default(&2, U32, Sa.Parts.where(W.All(Lk.Pages.depth(), t1), F.Fn(h, u, b)), 0), t2, Fl.where.is(t1, F.Fn(h, u, b)))))

# the object of the home h, which has a function in the program
def Obj.is(+l: Lk.Linked, +g: G.Reg(), +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  Sigma<&2, &2, Ob.Obj, o => K.P2({G.Get(g, h) == Some{o} : G.Obj()}, K.P2({Te.get.of2(o, u) == Some{b} : Maybe<&2, Ob.Body>},
    K.P2({Fn.Num(l, h, u) == Nb.Num.fn(l, h, u) : U32}, {Fn.Code.rows(Lk.Home.code(h, l)) == Lk.Linked.rows(o, l) : Ob.Rows})))>

# FACT: what a function of a home in the program is
def its.obj(+t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +b: Ob.Body, e: Fn.Is(Tn.Turns.linked(Con{t, ts}), Nt.Home.def{s, k}, u, b)) -> Obj.is(Tn.Turns.linked(Con{t, ts}), Tn.Turns.homes(Con{t, ts}), Nt.Home.def{s, k}, u, b):
  -t3 = Tn.Turns.homes(Con{t, ts})
  +t1: Nt.Home = Nt.Home.def{s, k}
  +l = Tn.Turns.linked(Con{t, ts})
  +t2 = Lk.Linked.members(l)
  {\{Tuple: +o => \{Tuple: a => w => (o, (Equal.trans(G.Obj(), G.Get(t3, t1), Me.Its(t2, t1), Some{o}, Equal.sym(G.Obj(), Me.Its(t2, t1), G.Get(t3, t1), Lw.the_turns_objects(t, ts, Sturn_h.right.comes(t, ts, r), t1, {==})), a), w)); \{}}; \{}} : @m2: Mem(Lk.Homes.get(Lk.Member, t1, t2), l, u, b) -> Obj.is(l, t3, t1, u, b)}(member(Lk.Homes.get(Lk.Member, t1, t2), l, u, b, e))

def FnAt(+deep: Nat, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  {M.At(Slots(deep, l), U32.to_nat(Fn.Num(l, h, u))) == M.Fun(h, u, b) : Maybe<&2, Nb.Slot>}

# FACT: a function of the program is in the slot at its number
def fn.at(h: Nt.Home, +t: Tn.Turn, +ts: Tn.Turns(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +u: Nat, +b: Ob.Body, e: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> FnAt(deep, Tn.Turns.linked(Con{t, ts}), h, u, b):
  match h:
    case Nt.Home.rt{}:
      rt.at(deep, Tn.Turns.linked(Con{t, ts}), Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}), good.of(t, ts, deep, ed, r), u, b, e)
    case Nt.Home.def{+s, +k}:
      +t3 = Tn.Turns.linked(Con{t, ts})
      +t2: Nt.Home = Nt.Home.def{s, k}
      +t1 = Tn.Turns.homes(Con{t, ts})
      {\{Tuple: +o0 => \{Tuple: +e2 => \{Tuple: +fn => \{Tuple: en => _ => (+l = t3; +g = good.of(t, ts, deep, ed, r); %Equal.sym(U32, Fn.Num(l, t2, u), Nb.Num.fn(l, t2, u), en) : {M.At(Slots(deep, l), U32.to_nat(_)) == M.Fun(t2, u, b) : Maybe<&2, Nb.Slot>}; (+nw = g.new(deep, l, Tn.Turn.runtime(t), t1, g); +ho = g.homes(deep, l, Tn.Turn.runtime(t), t1, g); %Equal.sym(U32, Nb.Num.fn(l, t2, u), Maybe.default(&2, U32, Sa.Parts.where(W.All(deep, l), F.Fn(t2, u, b)), 0), number.of(t, ts, deep, ed, r, t2, {==}, u, b, Fl.number.small(deep, l, t1, t2, o0, u, b, g.fits(deep, l, Tn.Turn.runtime(t), t1, g), g.paged(deep, l, Tn.Turn.runtime(t), t1, g), e2, fn))) : {M.At(Slots(deep, l), U32.to_nat(_)) == M.Fun(t2, u, b) : Maybe<&2, Nb.Slot>}; Fl.home.at(deep, l, g.deep(deep, l, Tn.Turn.runtime(t), t1, g), Tn.Turn.runtime(t), t1, nw, g.run(deep, l, Tn.Turn.runtime(t), t1, g), (%Equal.sym(G.Reg(), Sa.Homes.of(t1), t1, ho) : Sa.Paged(deep, _, l); g.paged(deep, l, Tn.Turn.runtime(t), t1, g)), g.few(deep, l, Tn.Turn.runtime(t), t1, g), g.fits(deep, l, Tn.Turn.runtime(t), t1, g), t2, o0, u, b, (%Nw.get(t1, Tn.Turn.runtime(t), t2, nw) : {_ == Some{o0} : G.Obj()}; (%Equal.sym(G.Reg(), Sa.Homes.of(t1), t1, ho) : {G.Get(_, t2) == Some{o0} : G.Obj()}; e2)), fn))); \{}}; \{}}; \{}}; \{}} : @o2: Obj.is(t3, t1, t2, u, b) -> FnAt(deep, t3, t2, u, b)}(its.obj(t, ts, r, s, k, u, b, e))
