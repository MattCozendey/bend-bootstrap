# The host: what is in the slots after a turn
# ===========================================
#
# A slot after the runtime has a function of a home, and the slot is the first one with it.
# So each function that is in a slot is one of the program at this number (slot.is). And the
# patches of the homes say of a free number nothing, and of the number of a function its
# bytes (key.gives).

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
import ../../../Targets/Wasm/Link/proofs/num_members.bend as Mb
import ../../../Targets/Wasm/Link/proofs/num_new.bend as Nw
import ../../../Targets/Wasm/Link/proofs/num_state.bend as Sa
import ../../../Targets/Wasm/Link/proofs/num_slots.bend as N
import ../../../Targets/Wasm/Link/proofs/num_parts.bend as P
import ../../../Targets/Wasm/Link/proofs/num_tiles.bend as Ti
import ../../../Targets/Wasm/Link/proofs/num_many.bend as Mn
import ../../../Targets/Wasm/Link/proofs/num_pages.bend as Pg
import ../../../Targets/Wasm/Link/proofs/num_known.bend as Kn
import ../../../Targets/Wasm/Link/proofs/num_whole.bend as W
import ../../../Targets/Wasm/Link/proofs/num_at.bend as Pl
import ../../../Targets/Wasm/Link/proofs/fn_laws.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ./turns.bend as Tn
import ./laws.bend as Lw
import ./link_laws.bend as Li
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_sent.bend as S
import ./host_fns.bend as Fn
import ./host_nums.bend as M
import ./host_turn.bend as T
import ./host_good.bend as Gd
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/turns.bend as Tu
import ../../../Targets/shared/backend.bend as Be

# After the runtime
# -----------------

# a function of the homes g, as the proofs of the pages say it
def fun.is(+g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +b: Ob.Body, i: M.Has(g, h, u, b)) -> {Sa.Fun(g, h, u) == Some{F.Fn(h, u, b)} : E.One()}:
  match i:
    case Tuple{+o, Tuple{e, fn}}:
      %Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, g, h), Some{o}, e) : {E.Of(_, h, u) == Some{F.Fn(h, u, b)} : E.One()}
      %Equal.sym(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, Lk.Obj.bodies(o), u), Some{b}, fn) : {E.Its(h, u, _) == Some{F.Fn(h, u, b)} : E.One()}
      {==}

def whole(-deep: Nat, -l: Lk.Linked, -g: G.Reg(Ob.Obj), p: Sa.Paged(deep, g, l)) -> Sa.Whole(g, deep, Lk.Linked.width(l), Lk.Linked.pages(l)):
  (_, (_, (_, a))) = p
  a

# it is once in the parts after the runtime
def once(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +b: Ob.Body, +i: M.Has(g, h, u, b), +ok: Gd.Good(deep, l, rt, g)) -> {Nat.is_le(Pl.Times(W.Tail(deep, l), F.Fn(h, u, b)), 1n) == True{} : Bool}:
  +z = F.Fn(h, u, b)
  %Equal.sym(Nat, Pl.Times(W.Tail(deep, l), z), Mn.Of(Ti.Flat(deep, Lk.Linked.pages(l)), z), Pl.tail.times(deep, l, z, Gd.g.good(deep, l, rt, g, ok))) : {Nat.is_le(_, 1n) == True{} : Bool}
  %Equal.sym(Nat, Mn.Of(Ti.Flat(deep, Lk.Linked.pages(l)), z), 1n, Mn.pages.once(deep, g, Lk.Linked.width(l), Lk.Linked.pages(l), z, Gd.g.deep(deep, l, rt, g, ok), Gd.g.sound(deep, l, rt, g, ok), whole(deep, l, g, Gd.g.paged(deep, l, rt, g, ok)), Pg.now.of(z, g, fun.is(g, h, u, b, i)))) : {Nat.is_le(_, 1n) == True{} : Bool}
  {==}

def owned.tail(-deep: Nat, -l: Lk.Linked, o: P.Owned(W.All(deep, l))) -> P.Owned(W.Tail(deep, l)):
  (_, a) = o
  a

def chain.tail(-deep: Nat, -l: Lk.Linked, c: P.Chain(W.All(deep, l), 0n)) -> P.Chain(W.Tail(deep, l), N.Len(Lk.Runtime.slots(Lk.Linked.runtime(l)))):
  (_, a) = c
  a

# the slots of the runtime
def First(+l: Lk.Linked) -> L.Slots():
  Lk.Runtime.slots(Lk.Linked.runtime(l))

# a home of g is the home of a def
def side(h: Nt.Home, +g: G.Reg(Ob.Obj), +rt: Ob.Obj, +o: Ob.Obj, +nw: {Nb.Parts.are_new(g, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +ho: {Sa.Homes.of(g) == g : G.Reg(Ob.Obj)}, e: {G.Get(Ob.Obj, g, h) == Some{o} : Maybe<&2, Ob.Obj>}) -> {Tu.Home.is_def(h) == True{} : Bool}:
  match h:
    case Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{}:
      Kn.some.no({Tu.Home.is_def(Nt.Home.rt{}) == True{} : Bool}, Ob.Obj, o, Equal.trans(Maybe<&2, Ob.Obj>, None{}, Nb.Parts.find(g, Nt.Home.rt{}), Some{o}, Equal.sym(Maybe<&2, Ob.Obj>, Nb.Parts.find(g, Nt.Home.rt{}), None{}, Nw.gone(g, Nw.Rt(rt), Nt.Home.rt{}, {==}, nw)),
        (%Nw.get(g, rt, Nt.Home.rt{}, nw) : {_ == Some{o} : Maybe<&2, Ob.Obj>}; (%Equal.sym(G.Reg(Ob.Obj), Sa.Homes.of(g), g, ho) : {G.Get(Ob.Obj, _, Nt.Home.rt{}) == Some{o} : Maybe<&2, Ob.Obj>}; e))))

# the number of a function that is j slots after the runtime
def Behind(+deep: Nat, +l: Lk.Linked, +g: G.Reg(Ob.Obj), +j: Nat, +h: Nt.Home, +u: Nat, +b: Ob.Body) -> Data:
  K.P2(M.Has(g, h, u, b), K.P2({Tu.Home.is_def(h) == True{} : Bool}, {Sa.Parts.where(W.All(deep, l), F.Fn(h, u, b)) == Some{N.U(Nat.add(N.Len(First(l)), j))} : Maybe<&2, U32>}))

def behind.def(+g: G.Reg(Ob.Obj), +rt: Ob.Obj, +h: Nt.Home, +u: Nat, +b: Ob.Body, +nw: {Nb.Parts.are_new(g, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +ho: {Sa.Homes.of(g) == g : G.Reg(Ob.Obj)}, i: M.Has(g, h, u, b)) -> {Tu.Home.is_def(h) == True{} : Bool}:
  match i:
    case Tuple{+o, Tuple{e, _}}:
      side(h, g, rt, o, nw, ho, e)

def behind.of(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(Ob.Obj), +j: Nat, +h: Nt.Home, +u: Nat, +b: Ob.Body, +ok: Gd.Good(deep, l, rt, g), +e: {M.At(Nb.Parts.slots(W.Tail(deep, l)), j) == M.Fun(h, u, b) : Maybe<&2, Nb.Slot>}, +i: M.Has(g, h, u, b)) -> Behind(deep, l, g, j, h, u, b):
  +z = F.Fn(h, u, b)
  +d = behind.def(g, rt, h, u, b, Gd.g.new(deep, l, rt, g, ok), Gd.g.homes(deep, l, rt, g, ok), i)
  (i, (d, Equal.trans(Maybe<&2, U32>, E.First(U32, Sa.Slots.where(First(l), 0, z), Sa.Parts.where(W.Tail(deep, l), z)), Sa.Parts.where(W.Tail(deep, l), z), Some{N.U(Nat.add(N.Len(First(l)), j))},
    M.first.none(Sa.Slots.where(First(l), 0, z), Sa.Parts.where(W.Tail(deep, l), z), Mb.runtime.none(Lk.Linked.runtime(l), z, Mb.def.not.rt(h, d))),
    M.parts.where(W.Tail(deep, l), N.Len(First(l)), j, h, u, b, b, chain.tail(deep, l, Gd.good.chain(deep, l, rt, g, ok)), owned.tail(deep, l, Gd.good.owned(deep, l, rt, g, ok)), once(deep, l, rt, g, h, u, b, i, ok), e))))

# FACT: a slot after the runtime
def behind(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(Ob.Obj), +j: Nat, +h: Nt.Home, +u: Nat, +b: Ob.Body, +ok: Gd.Good(deep, l, rt, g), +e: {M.At(Nb.Parts.slots(W.Tail(deep, l)), j) == M.Fun(h, u, b) : Maybe<&2, Nb.Slot>}) -> Behind(deep, l, g, j, h, u, b):
  behind.of(deep, l, rt, g, j, h, u, b, ok, e, M.mine.has(g, h, u, b, M.parts.holds(W.Tail(deep, l), j, f => M.Mine(g, f), h, u, b, M.tail.mine(deep, g, l, Gd.g.good(deep, l, rt, g, ok), Gd.g.sound(deep, l, rt, g, ok)), e)))

# Each slot
# ---------

# the function u of h is b in the program l, and has the number x
def Runs(+l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body, +x: U32) -> Data:
  K.P2(Fn.Is(l, h, u, b), {Fn.Num(l, h, u) == x : U32})

def first.is(+rt: Ob.Obj) -> {Lk.Runtime.slots(rt) == M.Row(Lk.Obj.bodies(rt), 0n, Lk.Runtime.free(Lk.Obj.count(rt))) : L.Slots()}:
  %F.home.funcs(Nt.Home.rt{}, rt, Nil{}) : {Lk.Runtime.slots(rt) == Lk.Funcs.slots(_, Lk.Slots.free(Lk.Runtime.free(Lk.Obj.count(rt)), Nil{})) : L.Slots()}
  {==}

def rt.runs(+l: Lk.Linked, +k: Nat, +h: Nt.Home, +u: Nat, +b: Ob.Body, i: M.Runs(Lk.Obj.bodies(Lk.Linked.runtime(l)), 0n, k, h, u, b)) -> Runs(l, h, u, b, N.U(k)):
  (e1, w) = i
  (e2, e3) = w
  %e1 : Runs(l, _, u, b, N.U(k))
  %e2 : Runs(l, Nt.Home.rt{}, _, b, N.U(k))
  (e3, {==})

def rt.slot(+l: Lk.Linked, +k: Nat, +r: M.Ns(), +h: Nt.Home, +u: Nat, +b: Ob.Body, lt: {Nat.is_lt(k, N.Len(First(l))) == True{} : Bool}, g: {M.At(Nb.Slots.of(First(l), r), k) == M.Fun(h, u, b) : Maybe<&2, Nb.Slot>}) -> Runs(l, h, u, b, N.U(k)):
  +o = Lk.Linked.runtime(l)
  +m = Lk.Runtime.free(Lk.Obj.count(o))
  rt.runs(l, k, h, u, b, M.runs.at(Lk.Obj.bodies(o), k, 0n, m, r, h, u, b, (%first.is(o) : {Nat.is_lt(k, N.Len(_)) == True{} : Bool}; lt), (%first.is(o) : {M.At(Nb.Slots.of(_, r), k) == M.Fun(h, u, b) : Maybe<&2, Nb.Slot>}; g)))

# what the program has of a home with the object o
def member.of(m: Maybe<&2, Lk.Member>, +l: Lk.Linked, +o: Ob.Obj, +u: Nat, +b: Ob.Body, +x: U32, e: {Lk.Member.obj(m) == Some{o} : Maybe<&2, Ob.Obj>}, fn: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>}, n: {Ob.Fns.at(Lk.Member.fns(m), u) == x : U32}) ->
  K.P2({Fn.At(Fn.Code.bodies(Lk.Member.code(m, l)), u) == Some{b} : Maybe<&2, Ob.Body>}, {Lk.Numbers.at(Fn.Code.numbers(Lk.Member.code(m, l)), u) == x : U32}):
  match m:
    case Some{Lk.Member{+p, +ns}}:
      ((%Equal.sym(Ob.Obj, p, o, K.some.inj(Ob.Obj, p, o, e)) : {List.get(&2, Ob.Body, Lk.Obj.bodies(_), u) == Some{b} : Maybe<&2, Ob.Body>}; fn), n)
    case None{}:
      K.none.some(Ob.Obj, K.P2({Fn.At(Nil{}, u) == Some{b} : Maybe<&2, Ob.Body>}, {U32.from_nat(u) == x : U32}), o, e)

def default.some(+m: Maybe<&2, U32>, +x: U32, e: {m == Some{x} : Maybe<&2, U32>}) -> {Maybe.default(&2, U32, m, 0) == x : U32}:
  %Equal.sym(Maybe<&2, U32>, m, Some{x}, e) : {Maybe.default(&2, U32, _, 0) == x : U32}
  {==}

def def.runs(h: Nt.Home, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +j: Nat, +u: Nat, +b: Ob.Body, i: Behind(deep, Tn.Turns.linked(Con{t, ts}), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), j, h, u, b)) -> Runs(Tn.Turns.linked(Con{t, ts}), h, u, b, N.U(Nat.add(N.Len(First(Tn.Turns.linked(Con{t, ts}))), j))):
  match h i:
    case Nt.Home.rt{} Tuple{_, Tuple{d, _}}:
      K.ff(Runs(Tn.Turns.linked(Con{t, ts}), Nt.Home.rt{}, u, b, N.U(Nat.add(N.Len(First(Tn.Turns.linked(Con{t, ts}))), j))), d)
    case Nt.Home.def{+s, +k} Tuple{Tuple{+o, Tuple{+e, +fn}}, Tuple{_, w}}:
      +l = Tn.Turns.linked(Con{t, ts})
      +h0 = {Nt.Home.def{s, k} : Nt.Home}
      +ok = Gd.good.of(t, ts, deep, ed, r)
      member.of(Hm.Homes.get(Lk.Member, h0, Lk.Linked.members(l)), l, o, u, b, N.U(Nat.add(N.Len(First(l)), j)), Equal.trans(Maybe<&2, Ob.Obj>, Me.Its(Lk.Linked.members(l), h0), G.Get(Ob.Obj, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h0), Some{o}, Li.the_turns_objects(t, ts, Gd.comes(t, ts, r), h0, {==}), e), fn, Equal.trans(U32, Nb.Num.fn(l, h0, u), Maybe.default(&2, U32, Sa.Parts.where(W.All(deep, l), F.Fn(h0, u, b)), 0), N.U(Nat.add(N.Len(First(l)), j)),
          Gd.number.of(t, ts, deep, ed, r, h0, {==}, u, b, Fl.number.small(deep, l, Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), h0, o, u, b, Gd.g.fits(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), ok), Gd.g.paged(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), ok), e, fn)), default.some(Sa.Parts.where(W.All(deep, l), F.Fn(h0, u, b)), N.U(Nat.add(N.Len(First(l)), j)), w)))

def slot.cut(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +k: Nat, +h: Nt.Home, +u: Nat, +b: Ob.Body, +g: {M.At(Gd.Slots(deep, Tn.Turns.linked(Con{t, ts})), k) == M.Fun(h, u, b) : Maybe<&2, Nb.Slot>},
  d: Either<&2, &2, {Nat.is_lt(k, N.Len(First(Tn.Turns.linked(Con{t, ts})))) == True{} : Bool}, {Nat.add(N.Len(First(Tn.Turns.linked(Con{t, ts}))), Nat.sub(k, N.Len(First(Tn.Turns.linked(Con{t, ts}))))) == k : Nat}>) -> Runs(Tn.Turns.linked(Con{t, ts}), h, u, b, N.U(k)):
  match d:
    case Inl{lt}:
      rt.slot(Tn.Turns.linked(Con{t, ts}), k, Nb.Parts.slots(W.Tail(deep, Tn.Turns.linked(Con{t, ts}))), h, u, b, lt, g)
    case Inr{+e}:
      +l = Tn.Turns.linked(Con{t, ts})
      +j = Nat.sub(k, N.Len(First(l)))
      %e : Runs(l, h, u, b, N.U(_))
      def.runs(h, t, ts, deep, ed, r, j, u, b, behind(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), j, h, u, b, Gd.good.of(t, ts, deep, ed, r), M.past.get(First(l), Nb.Parts.slots(W.Tail(deep, l)), k, h, u, b, e, g)))

# FACT: a function in a slot is one of the program, at this number
def slot.is(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +k: Nat, +h: Nt.Home, +u: Nat, +b: Ob.Body, +g: {M.At(Gd.Slots(deep, Tn.Turns.linked(Con{t, ts})), k) == M.Fun(h, u, b) : Maybe<&2, Nb.Slot>}) -> Runs(Tn.Turns.linked(Con{t, ts}), h, u, b, N.U(k)):
  slot.cut(t, ts, deep, ed, r, k, h, u, b, g, M.cut(Nat.is_lt(k, N.Len(First(Tn.Turns.linked(Con{t, ts})))), k, N.Len(First(Tn.Turns.linked(Con{t, ts}))), {==}))

# Numbers
# -------

# FACT: the number of a function is not free
def not.free(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +u: Nat, +b: Ob.Body, +e: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> S.NotFree(W.All(deep, Tn.Turns.linked(Con{t, ts})), Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u)):
  +l = Tn.Turns.linked(Con{t, ts})
  +ok = Gd.good.of(t, ts, deep, ed, r)
  M.not.free(W.All(deep, l), Fn.Num(l, h, u), h, u, b, Gd.good.chain(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), ok), Gd.good.total(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), ok), Gd.fn.at(h, t, ts, deep, ed, r, u, b, e))

# x is a free number, and w is a filler; or x is the number of a function with the bytes w
def Key(+deep: Nat, +l: Lk.Linked, +x: U32, +w: A.Bs()) -> Data:
  Either<&2, &2, M.FreeIn(W.All(deep, l), x), Sigma<&2, &2, Nt.Home, h => Sigma<&2, &2, Nat, u => Sigma<&2, &2, Ob.Body, b => K.P2(Fn.Is(l, h, u, b), K.P2({Fn.Num(l, h, u) == x : U32}, {Fn.Bytes(l, h, b) == w : A.Bs()}))>>>>

def when.by(b: Bool, -p: Data, f: {b == True{} : Bool} -> p) -> A.When(b, p):
  match b:
    case True{}:
      f({==})
    case False{}:
      Unit{}

# a free number has no function
def free.fn(-G: Type, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +x: U32, z: M.FreeIn(W.All(deep, Tn.Turns.linked(Con{t, ts})), x), +h: Nt.Home, +u: Nat, +b: Ob.Body, +e: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b), ex: {x == Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u) : U32}) -> G:
  match z:
    case Tuple{+p, Tuple{i, f}}:
      K.ft(G, Equal.trans(Bool, True{}, S.Part.frees(p, Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u)), False{}, (%ex : {True{} == S.Part.frees(p, _) : Bool}; Equal.sym(Bool, S.Part.frees(p, x), True{}, f)), S.not.free.in(W.All(deep, Tn.Turns.linked(Con{t, ts})), p, Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u), i, not.free(t, ts, deep, ed, r, h, u, b, e))))

def one.body(+l: Lk.Linked, +h: Nt.Home, +i: Nt.Home, +u: Nat, +v: Nat, +b: Ob.Body, +c: Ob.Body, q: {h == i : Nt.Home} & {u == v : Nat}, e: Fn.Is(l, h, u, b), f: Fn.Is(l, i, v, c)) -> {Fn.Bytes(l, h, b) == Fn.Bytes(l, i, c) : A.Bs()}:
  match q:
    case Tuple{+q1, +q2}:
      %q1 : {Fn.Bytes(l, h, b) == Fn.Bytes(l, _, c) : A.Bs()}
      %K.some.inj(Ob.Body, b, c, Equal.trans(Maybe<&2, Ob.Body>, Some{b}, Fn.At(Fn.Code.bodies(Lk.Home.code(h, l)), u), Some{c}, Equal.sym(Maybe<&2, Ob.Body>, Fn.At(Fn.Code.bodies(Lk.Home.code(h, l)), u), Some{b}, e),
        (%Equal.sym(Nt.Home, h, i, q1) : {Fn.At(Fn.Code.bodies(Lk.Home.code(_, l)), u) == Some{c} : Maybe<&2, Ob.Body>}; (%Equal.sym(Nat, u, v, q2) : {Fn.At(Fn.Code.bodies(Lk.Home.code(i, l)), _) == Some{c} : Maybe<&2, Ob.Body>}; f)))) : {Fn.Bytes(l, h, b) == Fn.Bytes(l, h, _) : A.Bs()}
      {==}

# two functions with one number are one function
def same.bytes(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +i: Nt.Home, +u: Nat, +v: Nat, +b: Ob.Body, +c: Ob.Body, +e: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b), +f: Fn.Is(Tn.Turns.linked(Con{t, ts}), i, v, c), s: {Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u) == Fn.Num(Tn.Turns.linked(Con{t, ts}), i, v) : U32}) -> {Fn.Bytes(Tn.Turns.linked(Con{t, ts}), h, b) == Fn.Bytes(Tn.Turns.linked(Con{t, ts}), i, c) : A.Bs()}:
  +l = Tn.Turns.linked(Con{t, ts})
  one.body(l, h, i, u, v, b, c, Fl.one.slot(Gd.Slots(deep, l), Fn.Num(l, h, u), Fn.Num(l, i, v), h, i, u, v, b, c, Gd.fn.at(h, t, ts, deep, ed, r, u, b, e), Gd.fn.at(i, t, ts, deep, ed, r, v, c, f), s), e, f)

# what a function with the number x gives
def key.one(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +x: U32, +w: A.Bs(), k: Key(deep, Tn.Turns.linked(Con{t, ts}), x, w), +h: Nt.Home, +u: Nat, +b: Ob.Body, +e: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b), ex: {x == Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u) : U32}) -> {Fn.Bytes(Tn.Turns.linked(Con{t, ts}), h, b) == w : A.Bs()}:
  match k:
    case Inl{z}:
      free.fn({Fn.Bytes(Tn.Turns.linked(Con{t, ts}), h, b) == w : A.Bs()}, t, ts, deep, ed, r, x, z, h, u, b, e, ex)
    case Inr{Tuple{+i, Tuple{+v, Tuple{+c, Tuple{f, Tuple{en, eb}}}}}}:
      Equal.trans(A.Bs(), Fn.Bytes(Tn.Turns.linked(Con{t, ts}), h, b), Fn.Bytes(Tn.Turns.linked(Con{t, ts}), i, c), w, same.bytes(t, ts, deep, ed, r, h, i, u, v, b, c, e, f, Equal.sym(U32, Fn.Num(Tn.Turns.linked(Con{t, ts}), i, v), Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u), Equal.trans(U32, Fn.Num(Tn.Turns.linked(Con{t, ts}), i, v), x, Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u), en, ex))), eb)

# the functions of the home h from the number u on
def key.bodies(bs: Fn.Bodies(), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +x: U32, +w: A.Bs(), +k: Key(deep, Tn.Turns.linked(Con{t, ts}), x, w), +h: Nt.Home, +u: Nat, +e: {Kn.Past(Fn.Code.bodies(Lk.Home.code(h, Tn.Turns.linked(Con{t, ts}))), u) == bs : Fn.Bodies()}) ->
  Fn.Bodies.give(bs, u, Fn.Code.numbers(Lk.Home.code(h, Tn.Turns.linked(Con{t, ts}))), Fn.Code.rows(Lk.Home.code(h, Tn.Turns.linked(Con{t, ts}))), x, w):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      +c = Fn.Code.bodies(Lk.Home.code(h, Tn.Turns.linked(Con{t, ts})))
      +i = {Equal.trans(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, c, u), Kn.First(Kn.Past(c, u)), Some{b}, Kn.past.get(c, u), Equal.cong(Fn.Bodies(), Maybe<&2, Ob.Body>, l => Kn.First(l), Kn.Past(c, u), Con{b, rest}, e)) : Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)}
      (when.by(U32.is_eq(x, Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u)), {Fn.Bytes(Tn.Turns.linked(Con{t, ts}), h, b) == w : A.Bs()}, q => key.one(t, ts, deep, ed, r, x, w, k, h, u, b, i, Fn.u32.is(x, Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u), q))),
        key.bodies(rest, t, ts, deep, ed, r, x, w, k, h, 1n+u, Equal.cong(Fn.Bodies(), Fn.Bodies(), l => Kn.Tail(l), Kn.Past(c, u), Con{b, rest}, e)))

def code.give(c: Lk.Code, +x: U32, +w: A.Bs(), g: Fn.Bodies.give(Fn.Code.bodies(c), 0n, Fn.Code.numbers(c), Fn.Code.rows(c), x, w)) -> Fn.Code.give(c, x, w):
  match c:
    case Lk.Code{_, _, _}:
      g

# FACT: whatever homes go out, their patches give the bytes w for x
def key.gives(hs: Fn.Homes(), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +x: U32, +w: A.Bs(), +k: Key(deep, Tn.Turns.linked(Con{t, ts}), x, w)) -> Fn.Homes.give(hs, Tn.Turns.linked(Con{t, ts}), x, w):
  match hs:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      (code.give(Lk.Home.code(h, Tn.Turns.linked(Con{t, ts})), x, w, key.bodies(Fn.Code.bodies(Lk.Home.code(h, Tn.Turns.linked(Con{t, ts}))), t, ts, deep, ed, r, x, w, k, h, 0n, {==})), key.gives(rest, t, ts, deep, ed, r, x, w, k))
