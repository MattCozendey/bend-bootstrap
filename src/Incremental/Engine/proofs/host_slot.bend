# The host: what is in the slots after a turn
# ===========================================
#
# A slot after the runtime has a function of a home, and the slot is the first one with it.
# So each function that is in a slot is one of the program at this number (slot.is). And the
# patches of the homes say of a free number nothing, and of the number of a function its
# bytes (key.gives).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_func.bend as F
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Compiler/Wasm/Link/proofs/num_members.bend as Mb
import ../../../Compiler/Wasm/Link/proofs/num_new.bend as Nw
import ../../../Compiler/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Compiler/Wasm/Link/proofs/num_slots.bend as N
import ../../../Compiler/Wasm/Link/proofs/num_parts.bend as P
import ../../../Compiler/Wasm/Link/proofs/num_tiles.bend as Ti
import ../../../Compiler/Wasm/Link/proofs/num_many.bend as Mn
import ../../../Compiler/Wasm/Link/proofs/num_pages.bend as Pg
import ../../../Compiler/Wasm/Link/proofs/num_known.bend as Kn
import ../../../Compiler/Wasm/Link/proofs/num_whole.bend as W
import ../../../Compiler/Wasm/Link/proofs/num_at.bend as Pl
import ../../../Compiler/Wasm/Link/proofs/fn_laws.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ./turns.bend as Tn
import ./laws.bend as Lw
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_sent.bend as S
import ./host_fns.bend as Fn
import ./host_nums.bend as M
import ./host_turn.bend as T
import ./host_good.bend as Gd
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/sums.bend as Su
import ../../../Shared/proofs/lin.bend as L1
import ../../../Shared/proofs/numop.bend as Q
import ./turn_homes.bend as Sturn_h
import ../../../Compiler/Wasm/Link/proofs/terms.bend as Te

# After the runtime
# -----------------

# a function of the homes g, as the proofs of the pages say it

def whole(-deep: Nat, -l: Lk.Linked, -g: G.Reg(), p: Sa.Paged(deep, g, l)) -> Sa.Whole(g, deep, Lk.Linked.width(l), Lk.Linked.pages(l)):
  (_, (_, (_, a))) = p
  a

# the slots of the runtime
def First(+l: Lk.Linked) -> L.Slots():
  Te.slots.runtime(l)

# the number of a function that is j slots after the runtime
def Behind(+deep: Nat, +l: Lk.Linked, +g: G.Reg(), +j: Nat, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  K.P2(M.Has(g, h, u, b), K.P2(K.Yes(E.Def.is(h)), {Sa.Parts.where(W.All(deep, l), F.Fn(h, u, b)) == Some{Su.U(Nat.add(N.Len(First(l)), j))} : Maybe<&2, U32>}))

def behind.of(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(), +j: Nat, +h: Nt.Home, +u: Nat, +b: Ob.Body, +ok: Gd.Good(deep, l, rt, g), +e: {M.At(Nb.Parts.slots(W.Tail(deep, l)), j) == M.Fun(h, u, b) : Maybe<&2, Nb.Slot>}, +i: M.Has(g, h, u, b)) -> Behind(deep, l, g, j, h, u, b):
  +t1 = W.Tail(deep, l)
  +z = F.Fn(h, u, b)
  +d = {\{Tuple: +o3 => \{Tuple: e3 => _ => {\{Nt.Home.def: _ => _ => e22 => {==}; \{Nt.Home.rt: e22 => Kn.some.no(K.Yes(E.Def.is(Nt.Home.rt{})), Ob.Obj, o3, (%Nw.gone(g, Nw.Rt(rt), Nt.Home.rt{}, {==}, Gd.g.new(deep, l, rt, g, ok)) : {_ == Some{o3} : G.Obj()}; (%Nw.get(g, rt, Nt.Home.rt{}, Gd.g.new(deep, l, rt, g, ok)) : {_ == Some{o3} : G.Obj()}; (%Equal.sym(G.Reg(), Sa.Homes.of(g), g, Gd.g.homes(deep, l, rt, g, ok)) : {G.Get(_, Nt.Home.rt{}) == Some{o3} : G.Obj()}; e22)))); \{}}} : @h2: Nt.Home -> @e22: {G.Get(g, h2) == Some{o3} : G.Obj()} -> K.Yes(E.Def.is(h2))}(h, e3); \{}}; \{}} : @i3: M.Has(g, h, u, b) -> K.Yes(E.Def.is(h))}(i)
  (i, (d, (%M.parts.where(t1, N.Len(First(l)), j, h, u, b, b, {\{Tuple: _ => a2 => a2; \{}} : @c2: P.Chain(W.All(deep, l), 0n) -> P.Chain(t1, N.Len(Te.slots.runtime(l)))}(Gd.good.chain(deep, l, rt, g, ok)), {\{Tuple: _ => a => a; \{}} : @o2: P.Owned(W.All(deep, l)) -> P.Owned(t1)}(Gd.good.owned(deep, l, rt, g, ok)), (+z2 = F.Fn(h, u, b); %Equal.sym(Nat, Pl.Times(t1, z2), Mn.Of(Ti.Flat(deep, Lk.Linked.pages(l)), z2), Pl.tail.times(deep, l, z2, Gd.g.good(deep, l, rt, g, ok))) : K.Yes(Nat.is_le(_, 1n)); %Equal.sym(Nat, Mn.Of(Ti.Flat(deep, Lk.Linked.pages(l)), z2), 1n, Mn.pages.once(deep, g, Lk.Linked.width(l), Lk.Linked.pages(l), z2, Gd.g.deep(deep, l, rt, g, ok), Gd.g.sound(deep, l, rt, g, ok), whole(deep, l, g, Gd.g.paged(deep, l, rt, g, ok)), Pg.now.of(z2, g, {\{Tuple: +o => \{Tuple: e2 => fn => (%Equal.sym(G.Obj(), G.Get(g, h), Some{o}, e2) : {E.Of(_, h, u) == Some{F.Fn(h, u, b)} : E.One()}; %Equal.sym(Maybe<&2, Ob.Body>, Te.get.of2(o, u), Some{b}, fn) : {E.Its(h, u, _) == Some{F.Fn(h, u, b)} : E.One()}; {==}); \{}}; \{}} : @i2: M.Has(g, h, u, b) -> {Sa.Fun(g, h, u) == Some{F.Fn(h, u, b)} : E.One()}}(i)))) : K.Yes(Nat.is_le(_, 1n)); {==}), e) : {E.First(U32, Sa.Slots.where(First(l), 0, z), Sa.Parts.where(t1, z)) == _ : Maybe<&2, U32>}; M.first.none(Sa.Slots.where(First(l), 0, z), Sa.Parts.where(t1, z), Mb.runtime.none(Lk.Linked.runtime(l), z, Mb.def.not.rt(h, d))))))

# Each slot
# ---------

# the function u of h is b in the program l, and has the number x
def Runs(+l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body, +x: U32) -> Data:
  K.P2(Fn.Is(l, h, u, b), {Fn.Num(l, h, u) == x : U32})

def first.is(+rt: Ob.Obj) -> {Lk.Runtime.slots(rt) == M.Row(Lk.Obj.bodies(rt), 0n, Lk.Runtime.free(Lk.Obj.count(rt))) : L.Slots()}:
  %F.home.funcs(Nt.Home.rt{}, rt, Nil{}) : {Lk.Runtime.slots(rt) == Lk.Funcs.slots(_, Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{})) : L.Slots()}
  {==}

# what the program has of a home with the object o
def member.of(m: Maybe<&2, Lk.Member>, +l: Lk.Linked, +o: Ob.Obj, +u: Nat, +b: Ob.Body, +x: U32, e: {Lk.Member.obj(m) == Some{o} : G.Obj()}, fn: {Te.get.of2(o, u) == Some{b} : Maybe<&2, Ob.Body>}, n: {Ob.Fns.at(Lk.Member.fns(m), u) == x : U32}) ->
  K.P2({Fn.At(Fn.Code.bodies(Lk.Member.code(m, l)), u) == Some{b} : Maybe<&2, Ob.Body>}, {Lk.Numbers.at(Fn.Code.numbers(Lk.Member.code(m, l)), u) == x : U32}):
  match m:
    case Some{Lk.Member{+p, _}}:
      ((%Equal.sym(Ob.Obj, p, o, K.some.inj(Ob.Obj, p, o, e)) : {List.get(&2, Ob.Body, Lk.Obj.bodies(_), u) == Some{b} : Maybe<&2, Ob.Body>}; fn), n)
    case None{}:
      K.none.some(Ob.Obj, K.P2({Fn.At(Nil{}, u) == Some{b} : Maybe<&2, Ob.Body>}, {U32.from_nat(u) == x : U32}), o, e)

# Numbers
# -------

# FACT: the number of a function is not free
def not.free(+t: Tn.Turn, +ts: Tn.Turns(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +u: Nat, +b: Ob.Body, +e: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> S.NotFree(W.All(deep, Tn.Turns.linked(Con{t, ts})), Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u)):
  +l = Tn.Turns.linked(Con{t, ts})
  +ok = Gd.good.of(t, ts, deep, ed, r)
  M.not.free.all(W.All(deep, l), W.All(deep, l), Fn.Num(l, h, u), h, u, b, M.subs.refl(W.All(deep, l)), Gd.good.chain(deep, l, Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}), ok), Gd.good.total(deep, l, Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}), ok), Gd.fn.at(h, t, ts, deep, ed, r, u, b, e))

# x is a free number, and w is a filler; or x is the number of a function with the bytes w
def Key(+deep: Nat, +l: Lk.Linked, +x: U32, +w: A.Bs()) -> Data:
  Either<&2, &2, M.FreeIn(W.All(deep, l), x), Sigma<&2, &2, Nt.Home, h => Sigma<&2, &2, Nat, u => Sigma<&2, &2, Ob.Body, b => K.P2(Fn.Is(l, h, u, b), K.P2({Fn.Num(l, h, u) == x : U32}, {Fn.Bytes(l, h, b) == w : A.Bs()}))>>>>

# the functions of the home h from the number u on
def key.bodies(bs: Fn.Bodies(), +t: Tn.Turn, +ts: Tn.Turns(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +x: U32, +w: A.Bs(), +k: Key(deep, Tn.Turns.linked(Con{t, ts}), x, w), +h: Nt.Home, +u: Nat, +e: {Kn.Past(Fn.Code.bodies(Lk.Home.code(h, Tn.Turns.linked(Con{t, ts}))), u) == bs : Fn.Bodies()}) ->
  Fn.Bodies.give(bs, u, Fn.Code.numbers(Lk.Home.code(h, Tn.Turns.linked(Con{t, ts}))), Fn.Code.rows(Lk.Home.code(h, Tn.Turns.linked(Con{t, ts}))), x, w):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      +t1 = Tn.Turns.linked(Con{t, ts})
      +t3 = Fn.Num(t1, h, u)
      -t2 = Fn.Bytes(t1, h, b)
      +c = Fn.Code.bodies(Lk.Home.code(h, t1))
      +i = {Equal.trans(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, c, u), Kn.First(Kn.Past(c, u)), Some{b}, Kn.past.get(c, u), (%e : {Kn.First(Kn.Past(c, u)) == Kn.First(_) : Maybe<&2, Ob.Body>}; {==})) : Fn.Is(t1, h, u, b)}
      (By.bool(U32.is_eq(x, t3), b2 => @f: (K.Yes(b2) -> {t2 == w : A.Bs()}) -> L1.When(b2, {t2 == w : A.Bs()}), f => f({==}), f => Unit{})(q => {\{Inl: \{Tuple: +p => \{Tuple: i2 => f2 => K.ft({t2 == w : A.Bs()}, (%S.not.free.in(W.All(deep, t1), p, t3, i2, not.free(t, ts, deep, ed, r, h, u, b, i)) : {True{} == _ : Bool}; (%Q.eq.of(x, t3, q) : {True{} == S.Part.frees(p, _) : Bool}; Equal.sym(Bool, S.Part.frees(p, x), True{}, f2)))); \{}}; \{}}; \{Inr: \{Tuple: +i3 => \{Tuple: +v => \{Tuple: +c2 => \{Tuple: +f3 => \{Tuple: en => eb => (%eb : {t2 == _ : A.Bs()}; (+l2 = t1; {\{Tuple: +q1 => q2 => (%q1 : {Fn.Bytes(l2, h, b) == Fn.Bytes(l2, _, c2) : A.Bs()}; %K.some.inj(Ob.Body, b, c2, (%i : {_ == Some{c2} : Maybe<&2, Ob.Body>}; (%Equal.sym(Nt.Home, h, i3, q1) : {Fn.At(Fn.Code.bodies(Lk.Home.code(_, l2)), u) == Some{c2} : Maybe<&2, Ob.Body>}; (%Equal.sym(Nat, u, v, q2) : {Fn.At(Fn.Code.bodies(Lk.Home.code(i3, l2)), _) == Some{c2} : Maybe<&2, Ob.Body>}; f3)))) : {Fn.Bytes(l2, h, b) == Fn.Bytes(l2, h, _) : A.Bs()}; {==}); \{}} : @q3: {h == i3 : Nt.Home} & {u == v : Nat} -> {Fn.Bytes(l2, h, b) == Fn.Bytes(l2, i3, c2) : A.Bs()}}(Fl.one.slot(Gd.Slots(deep, l2), Fn.Num(l2, h, u), Fn.Num(l2, i3, v), h, i3, u, v, b, c2, Gd.fn.at(h, t, ts, deep, ed, r, u, b, i), Gd.fn.at(i3, t, ts, deep, ed, r, v, c2, f3), Equal.sym(U32, Fn.Num(t1, i3, v), t3, (%Q.eq.of(x, t3, q) : {Fn.Num(t1, i3, v) == _ : U32}; en)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @k2: Key(deep, t1, x, w) -> {t2 == w : A.Bs()}}(k)),
        key.bodies(rest, t, ts, deep, ed, r, x, w, k, h, 1n+u, (%e : {Kn.Tail(Kn.Past(c, u)) == Kn.Tail(_) : Fn.Bodies()}; {==})))

# FACT: whatever homes go out, their patches give the bytes w for x
def key.gives(hs: Fn.Homes(), +t: Tn.Turn, +ts: Tn.Turns(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +x: U32, +w: A.Bs(), +k: Key(deep, Tn.Turns.linked(Con{t, ts}), x, w)) -> Fn.Homes.give(hs, Tn.Turns.linked(Con{t, ts}), x, w):
  match hs:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      +t1 = Lk.Home.code(h, Tn.Turns.linked(Con{t, ts}))
      ({\{Lk.Code: _ => _ => _ => g2 => g2; \{}} : @c2: Lk.Code -> @g2: Fn.Bodies.give(Fn.Code.bodies(c2), 0n, Fn.Code.numbers(c2), Fn.Code.rows(c2), x, w) -> Fn.Code.give(c2, x, w)}(t1, key.bodies(Fn.Code.bodies(t1), t, ts, deep, ed, r, x, w, k, h, 0n, {==})), key.gives(rest, t, ts, deep, ed, r, x, w, k))
