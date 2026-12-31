# The host: a program after some turns
# ====================================
#
# After turns that are right, each function of the program is in the slot at its number
# (fn.at). This follows from the laws on the turns (laws.bend, F).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/num_func.bend as F
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Targets/Wasm/Link/proofs/num_hash.bend as Hs
import ../../../Targets/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Targets/Wasm/Link/proofs/num_new.bend as Nw
import ../../../Targets/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Targets/Wasm/Link/proofs/num_parts.bend as P
import ../../../Targets/Wasm/Link/proofs/num_whole.bend as W
import ../../../Targets/Wasm/Link/proofs/fn_laws.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ./turns.bend as Tn
import ./laws.bend as Lw
import ./link_laws.bend as Li
import ./host_fns.bend as Fn
import ./host_nums.bend as M
import ./host_turn.bend as T
# the proofs of the laws that are used here
import ./all_laws.bend as Al
import ./all_homes.bend as Ah
import ../../../Targets/shared/parts.bend as Pt
import ../../../Shared/proofs/nums.bend as Nms
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/backend.bend as Be

# A right program
# ---------------

# the program l with the runtime rt and the homes g, whose tree of pages has the depth deep
def Good(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(Ob.Obj)) -> Data:
  K.P2({Lk.Linked.runtime(l) == rt : Ob.Obj}, K.P2(Hs.Deep(deep), K.P2(Sa.Paged(deep, g, l), K.P2(W.Fits(deep, l), K.P2({Lk.Linked.fits(l) == True{} : Bool}, K.P2({Nb.Parts.are_new(g, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, {Sa.Homes.of(g) == g : G.Reg(Ob.Obj)}))))))

def Chain(+deep: Nat, +l: Lk.Linked) -> Data:
  P.Chain(W.All(deep, l), 0n)

def Total(+deep: Nat, +l: Lk.Linked) -> Data:
  {Nu.fits(Nms.n32(), P.Total(W.All(deep, l))) == True{} : Bool}

def Slots(+deep: Nat, +l: Lk.Linked) -> M.Ns():
  Nb.Parts.slots(W.All(deep, l))

def g.run(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(Ob.Obj), h: Good(deep, l, rt, g)) -> {Lk.Linked.runtime(l) == rt : Ob.Obj}:
  (a, _) = h
  a

def g.deep(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(Ob.Obj), h: Good(deep, l, rt, g)) -> Hs.Deep(deep):
  (_, (a, _)) = h
  a

def g.paged(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(Ob.Obj), h: Good(deep, l, rt, g)) -> Sa.Paged(deep, g, l):
  (_, (_, (a, _))) = h
  a

def g.few(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(Ob.Obj), h: Good(deep, l, rt, g)) -> W.Fits(deep, l):
  (_, (_, (_, (a, _)))) = h
  a

def g.fits(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(Ob.Obj), h: Good(deep, l, rt, g)) -> {Lk.Linked.fits(l) == True{} : Bool}:
  (_, (_, (_, (_, (a, _))))) = h
  a

def g.new(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(Ob.Obj), h: Good(deep, l, rt, g)) -> {Nb.Parts.are_new(g, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}:
  (_, (_, (_, (_, (_, (a, _)))))) = h
  a

def g.homes(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(Ob.Obj), h: Good(deep, l, rt, g)) -> {Sa.Homes.of(g) == g : G.Reg(Ob.Obj)}:
  (_, (_, (_, (_, (_, (_, a)))))) = h
  a

def paged.good(-deep: Nat, -l: Lk.Linked, -g: G.Reg(Ob.Obj), p: Sa.Paged(deep, g, l)) -> W.Good(deep, l):
  (_, (a, _)) = p
  a

def paged.sound(-deep: Nat, -l: Lk.Linked, -g: G.Reg(Ob.Obj), p: Sa.Paged(deep, g, l)) -> Sa.Sound(deep, deep, g, Lk.Linked.width(l), 0n, Lk.Linked.pages(l)):
  (_, (_, (a, _))) = p
  a

def g.good(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(Ob.Obj), h: Good(deep, l, rt, g)) -> W.Good(deep, l):
  paged.good(deep, l, g, g.paged(deep, l, rt, g, h))

def g.sound(-deep: Nat, -l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(Ob.Obj), h: Good(deep, l, rt, g)) -> Sa.Sound(deep, deep, g, Lk.Linked.width(l), 0n, Lk.Linked.pages(l)):
  paged.sound(deep, l, g, g.paged(deep, l, rt, g, h))

# FACT: its parts follow each other, and all numbers fit
def good.chain(+deep: Nat, +l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(Ob.Obj), +h: Good(deep, l, rt, g)) -> Chain(deep, l):
  W.chain(deep, l, g.deep(deep, l, rt, g, h), g.good(deep, l, rt, g, h), g.few(deep, l, rt, g, h))

def good.total(+deep: Nat, +l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(Ob.Obj), +h: Good(deep, l, rt, g)) -> Total(deep, l):
  Fl.total.fits(deep, l, g.deep(deep, l, rt, g, h), g.good(deep, l, rt, g, h), g.few(deep, l, rt, g, h), g.fits(deep, l, rt, g, h))

def good.owned(+deep: Nat, +l: Lk.Linked, -rt: Ob.Obj, -g: G.Reg(Ob.Obj), +h: Good(deep, l, rt, g)) -> P.Owned(W.All(deep, l)):
  W.owned(deep, g, l, g.good(deep, l, rt, g, h), g.sound(deep, l, rt, g, h))

# FACT: the function u of the runtime
def rt.at(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(Ob.Obj), +h: Good(deep, l, rt, g), +u: Nat, +b: Ob.Body, e: Fn.Is(l, Nt.Home.rt{}, u, b)) -> {M.At(Slots(deep, l), U32.to_nat(Fn.Num(l, Nt.Home.rt{}, u))) == M.Fun(Nt.Home.rt{}, u, b) : Maybe<&2, Nb.Slot>}:
  Fl.runtime.at(deep, l, g.deep(deep, l, rt, g, h), g, rt, g.run(deep, l, rt, g, h), g.paged(deep, l, rt, g, h), g.few(deep, l, rt, g, h), g.fits(deep, l, rt, g, h), u, b, (%g.run(deep, l, rt, g, h) : {List.get(&2, Ob.Body, Lk.Obj.bodies(_), u) == Some{b} : Maybe<&2, Ob.Body>}; e))

# the number of a function by the parts
def Number(+deep: Nat, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  {Nb.Num.fn(l, h, u) == Maybe.default(&2, U32, Sa.Parts.where(W.All(deep, l), F.Fn(h, u, b)), 0) : U32}

# FACT: the function u of a home
def def.at(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(Ob.Obj), +h: Good(deep, l, rt, g), +i: Nt.Home, +o: Ob.Obj, +u: Nat, +b: Ob.Body, +e: {G.Get(Ob.Obj, g, i) == Some{o} : Maybe<&2, Ob.Obj>}, fn: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>}, num: Number(deep, l, i, u, b)) ->
  {M.At(Slots(deep, l), U32.to_nat(Nb.Num.fn(l, i, u))) == M.Fun(i, u, b) : Maybe<&2, Nb.Slot>}:
  +nw = g.new(deep, l, rt, g, h)
  +ho = g.homes(deep, l, rt, g, h)
  %Equal.sym(U32, Nb.Num.fn(l, i, u), Maybe.default(&2, U32, Sa.Parts.where(W.All(deep, l), F.Fn(i, u, b)), 0), num) : {M.At(Slots(deep, l), U32.to_nat(_)) == M.Fun(i, u, b) : Maybe<&2, Nb.Slot>}
  Fl.home.at(deep, l, g.deep(deep, l, rt, g, h), rt, g, nw, g.run(deep, l, rt, g, h), (%Equal.sym(G.Reg(Ob.Obj), Sa.Homes.of(g), g, ho) : Sa.Paged(deep, _, l); g.paged(deep, l, rt, g, h)), g.few(deep, l, rt, g, h), g.fits(deep, l, rt, g, h), i, o, u, b, (%Nw.get(g, rt, i, nw) : {_ == Some{o} : Maybe<&2, Ob.Obj>}; (%Equal.sym(G.Reg(Ob.Obj), Sa.Homes.of(g), g, ho) : {G.Get(Ob.Obj, _, i) == Some{o} : Maybe<&2, Ob.Obj>}; e)), fn)

# a member of the program, its object and its numbers
def Mem(+m: Maybe<&2, Lk.Member>, +l: Lk.Linked, +u: Nat, +b: Ob.Body) -> Data:
  Sigma<&2, &2, Ob.Obj, o => K.P2({Lk.Member.obj(m) == Some{o} : Maybe<&2, Ob.Obj>}, K.P2({List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>}, K.P2({Lk.Numbers.at(Fn.Code.numbers(Lk.Member.code(m, l)), u) == Ob.Fns.at(Lk.Member.fns(m), u) : U32}, {Fn.Code.rows(Lk.Member.code(m, l)) == Lk.Linked.rows(o, l) : Ob.Rows})))>

def member(m: Maybe<&2, Lk.Member>, +l: Lk.Linked, +u: Nat, +b: Ob.Body, e: {Fn.At(Fn.Code.bodies(Lk.Member.code(m, l)), u) == Some{b} : Maybe<&2, Ob.Body>}) -> Mem(m, l, u, b):
  match m:
    case Some{Lk.Member{+o, +ns}}:
      (o, ({==}, (e, ({==}, {==}))))
    case None{}:
      K.none.some(Ob.Body, Mem(None{}, l, u, b), b, Equal.trans(Maybe<&2, Ob.Body>, None{}, Fn.At(Nil{}, u), Some{b}, Equal.sym(Maybe<&2, Ob.Body>, Fn.At(Nil{}, u), None{}, Fn.at.nil(u)), e))

# Turns
# -----

def right.fair(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), r: Tn.Right(Con{t, ts})) -> Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)):
  K.p2.fst(Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)), K.P2({Lk.Linked.fits(Tn.Turns.linked(Con{t, ts})) == True{} : Bool}, K.P2(Tn.Chosen(t, ts), Tn.Right(ts))), r)

def right.rest(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), r: Tn.Right(Con{t, ts})) -> K.P2({Lk.Linked.fits(Tn.Turns.linked(Con{t, ts})) == True{} : Bool}, K.P2(Tn.Chosen(t, ts), Tn.Right(ts))):
  K.p2.snd(Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, ts)), K.P2({Lk.Linked.fits(Tn.Turns.linked(Con{t, ts})) == True{} : Bool}, K.P2(Tn.Chosen(t, ts), Tn.Right(ts))), r)

def right.fits(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), r: Tn.Right(Con{t, ts})) -> {Lk.Linked.fits(Tn.Turns.linked(Con{t, ts})) == True{} : Bool}:
  K.p2.fst({Lk.Linked.fits(Tn.Turns.linked(Con{t, ts})) == True{} : Bool}, K.P2(Tn.Chosen(t, ts), Tn.Right(ts)), right.rest(t, ts, r))

def right.more(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), r: Tn.Right(Con{t, ts})) -> K.P2(Tn.Chosen(t, ts), Tn.Right(ts)):
  K.p2.snd({Lk.Linked.fits(Tn.Turns.linked(Con{t, ts})) == True{} : Bool}, K.P2(Tn.Chosen(t, ts), Tn.Right(ts)), right.rest(t, ts, r))

def right.chosen(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), r: Tn.Right(Con{t, ts})) -> Tn.Chosen(t, ts):
  K.p2.fst(Tn.Chosen(t, ts), Tn.Right(ts), right.more(t, ts, r))

def right.before(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), r: Tn.Right(Con{t, ts})) -> Tn.Right(ts):
  K.p2.snd(Tn.Chosen(t, ts), Tn.Right(ts), right.more(t, ts, r))

def comes(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts})) -> Li.Comes(t, ts):
  (right.before(t, ts, r), right.fair(t, ts, r))

def few(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts})) -> Li.Few(Tn.Turns.linked(Con{t, ts})):
  Fi.fits.count(Tn.Turns.linked(Con{t, ts}), right.fits(t, ts, r))

# the number of a function by the parts, with pages of the depth deep
def where.deep(+deep: Nat, +ed: T.Is(deep), +l: Lk.Linked, +z: Lk.Func) -> {Sa.Where(l, z) == Maybe.default(&2, U32, Sa.Parts.where(W.All(deep, l), z), 0) : U32}:
  %ed : {Sa.Where(l, z) == Maybe.default(&2, U32, Sa.Parts.where(W.All(_, l), z), 0) : U32}
  Equal.sym(U32, Maybe.default(&2, U32, Sa.Parts.where(W.All(Lk.Pages.depth(), l), z), 0), Sa.Where(l, z), Fl.where.is(l, z))

# FACT: the program after a turn is a right one
def good.of(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts})) -> Good(deep, Tn.Turns.linked(Con{t, ts}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts})):
  +c = comes(t, ts, r)
  +f = right.fits(t, ts, r)
  (Li.the_turns_runtime(t, ts), ((%ed : Hs.Deep(_); Hs.deep()), ((%ed : Sa.Paged(_, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Tn.Turns.linked(Con{t, ts})); Li.the_turns_pages(t, ts, c, few(t, ts, r))), ((%ed : W.Fits(_, Tn.Turns.linked(Con{t, ts})); W.few(Tn.Turns.linked(Con{t, ts}), f)), (f,
    (Li.the_turns_new(t, ts, c), Li.the_turns_homes(t, ts, c)))))))

def number.of(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +d: {Tu.Home.is_def(h) == True{} : Bool}, +u: Nat, +b: Ob.Body, low: {Nu.fits(Nms.n32(), u) == True{} : Bool}) -> Number(deep, Tn.Turns.linked(Con{t, ts}), h, u, b):
  Equal.trans(U32, Nb.Num.fn(Tn.Turns.linked(Con{t, ts}), h, u), Sa.Where(Tn.Turns.linked(Con{t, ts}), F.Fn(h, u, b)), Maybe.default(&2, U32, Sa.Parts.where(W.All(deep, Tn.Turns.linked(Con{t, ts})), F.Fn(h, u, b)), 0),
    Li.the_turns_numbers(t, ts, comes(t, ts, r), few(t, ts, r), h, d, u, low, b), where.deep(deep, ed, Tn.Turns.linked(Con{t, ts}), F.Fn(h, u, b)))

# the object of the home h, which has a function in the program
def Obj.is(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  Sigma<&2, &2, Ob.Obj, o => K.P2({G.Get(Ob.Obj, g, h) == Some{o} : Maybe<&2, Ob.Obj>}, K.P2({List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>}, K.P2({Fn.Num(l, h, u) == Nb.Num.fn(l, h, u) : U32}, {Fn.Code.rows(Lk.Home.code(h, l)) == Lk.Linked.rows(o, l) : Ob.Rows})))>

def obj.of(+l: Lk.Linked, +g: G.Reg(Ob.Obj), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +b: Ob.Body, e: {Me.Its(Lk.Linked.members(l), Nt.Home.def{s, k}) == G.Get(Ob.Obj, g, Nt.Home.def{s, k}) : Maybe<&2, Ob.Obj>}, m: Mem(Hm.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l)), l, u, b)) -> Obj.is(l, g, Nt.Home.def{s, k}, u, b):
  match m:
    case Tuple{+o, Tuple{a, w}}:
      (o, (Equal.trans(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, g, Nt.Home.def{s, k}), Me.Its(Lk.Linked.members(l), Nt.Home.def{s, k}), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, Me.Its(Lk.Linked.members(l), Nt.Home.def{s, k}), G.Get(Ob.Obj, g, Nt.Home.def{s, k}), e), a), w))

# FACT: what a function of a home in the program is
def its.obj(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +b: Ob.Body, e: Fn.Is(Tn.Turns.linked(Con{t, ts}), Nt.Home.def{s, k}, u, b)) -> Obj.is(Tn.Turns.linked(Con{t, ts}), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Nt.Home.def{s, k}, u, b):
  +l = Tn.Turns.linked(Con{t, ts})
  obj.of(l, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), s, k, u, b, Li.the_turns_objects(t, ts, comes(t, ts, r), Nt.Home.def{s, k}, {==}), member(Hm.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(l)), l, u, b, e))

def FnAt(+deep: Nat, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  {M.At(Slots(deep, l), U32.to_nat(Fn.Num(l, h, u))) == M.Fun(h, u, b) : Maybe<&2, Nb.Slot>}

def def.of(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +b: Ob.Body, o: Obj.is(Tn.Turns.linked(Con{t, ts}), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Nt.Home.def{s, k}, u, b)) -> FnAt(deep, Tn.Turns.linked(Con{t, ts}), Nt.Home.def{s, k}, u, b):
  match o:
    case Tuple{+o0, Tuple{+e, Tuple{+fn, Tuple{en, _}}}}:
      +l = Tn.Turns.linked(Con{t, ts})
      +g = good.of(t, ts, deep, ed, r)
      %Equal.sym(U32, Fn.Num(l, Nt.Home.def{s, k}, u), Nb.Num.fn(l, Nt.Home.def{s, k}, u), en) : {M.At(Slots(deep, l), U32.to_nat(_)) == M.Fun(Nt.Home.def{s, k}, u, b) : Maybe<&2, Nb.Slot>}
      def.at(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), g, Nt.Home.def{s, k}, o0, u, b, e, fn, number.of(t, ts, deep, ed, r, Nt.Home.def{s, k}, {==}, u, b, Fl.number.small(deep, l, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Nt.Home.def{s, k}, o0, u, b, g.fits(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), g), g.paged(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), g), e, fn)))

# FACT: a function of the program is in the slot at its number
def fn.at(h: Nt.Home, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +u: Nat, +b: Ob.Body, e: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> FnAt(deep, Tn.Turns.linked(Con{t, ts}), h, u, b):
  match h:
    case Nt.Home.rt{}:
      rt.at(deep, Tn.Turns.linked(Con{t, ts}), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), good.of(t, ts, deep, ed, r), u, b, e)
    case Nt.Home.def{+s, +k}:
      def.of(t, ts, deep, ed, r, s, k, u, b, its.obj(t, ts, r, s, k, u, b, e))
