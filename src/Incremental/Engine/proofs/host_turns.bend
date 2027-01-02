# The host: after any turns
# =========================
#
# After any turns that are right the host has each part of the program (part), a filler at
# each free number (free), and each function (fn). A turn either sends it, or the program
# before had it, and then so had the host.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Compiler/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Compiler/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Compiler/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Compiler/Wasm/Link/proofs/num_whole.bend as W
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ../../../Shared/proofs/numop.bend as Q
import ../impl.bend as En
import ../spec.bend as Sp
import ./turns.bend as Tn
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_sent.bend as S
import ./host_fns.bend as Fn
import ./host_nums.bend as M
import ./host_join.bend as J
import ./host_places.bend as Pc
import ./host_step.bend as St
import ./host_turn.bend as T
import ./host_good.bend as Gd
import ./host_slot.bend as Sl
import ./host_quiet.bend as Qu
import ./host_sends.bend as Se
import ./host_any.bend as An
import ./host_kept.bend as Kp
import ./host_fresh.bend as Fr
# the proofs of the laws that are used here
import ./quiet_home.bend as Qh
import ../../../Shared/proofs/arith.bend as A1
import ./turn_homes.bend as Sturn_h
import ../../../Compiler/Wasm/Link/proofs/num_parts.bend as Num
import ../../../Compiler/Wasm/Link/proofs/num_tiles.bend as Num2
import ../../../Shared/proofs/u32.bend as U322
import ../../../Shared/proofs/split.bend as Spl
import ./host_same.bend as Hos
import ../../../Shared/proofs/sums.bend as Sum
import ../../../Compiler/Wasm/Link/proofs/num_step.bend as Num3
import ../../../Compiler/Wasm/Link/proofs/num_old.bend as Num4
import ../../../Compiler/Wasm/Link/proofs/num_again.bend as Num5

# One part for a place
# --------------------

def fits.two(+n: Nat, h: K.Yes(Nu.fits(21n, n))) -> K.Yes(Nu.fits(32n, 2n+n)):
  +m = Q.bit(True{}, n)
  Nu.fits.more(23n, 9n, 2n+n, Nu.fits.le(23n, 2n+n, Q.bit(True{}, m), K.le.succ(n, Nat.double(Nat.double(n)), K.le.trans(n, Nat.double(n), Nat.double(Nat.double(n)), A1.le.double(n), A1.le.double(Nat.double(n)))),
    Q.fits.bit(True{}, m, 22n, Q.fits.bit(True{}, n, 21n, h))))

def places(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(), +ok: Gd.Good(deep, l, rt, g)) -> J.Places(W.All(deep, l), 0n):
  +t1 = Lk.Linked.width(l)
  ({==}, Pc.tree.places(deep, W.Wide(l), 0n, Num.Lay(W.End(l), W.W(l)), deep, Lk.Linked.pages(l), [Lk.Linked.over(l)], Pc.deep.le(deep, Gd.g.deep(deep, l, rt, g, ok)), Gd.g.good(deep, l, rt, g, ok), (%Equal.sym(Nat, Num2.Num(deep, W.Wide(l)), W.Wide(l), W.num.is(deep, l, Gd.g.few(deep, l, rt, g, ok))) : J.Places([Lk.Linked.over(l)], 1n+_); ((%Equal.sym(U32, U32.from_nat(U32.to_nat(t1)), t1, U322.back(t1)) : {U32.inc(t1) == U32.inc(_) : U32}; {==}), Unit{}))))

def uniq(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(), +ok: Gd.Good(deep, l, rt, g), +q: Lk.Part, i: L.In(W.All(deep, l), q)) -> S.Uniq(W.All(deep, l), q):
  +t1 = W.All(deep, l)
  {\{Tuple: k => \{Tuple: e => \{Tuple: lt => g2 => Pc.uniq.at(t1, k, 0n, q, places(deep, l, rt, g, ok), lt, g2, e, (%Equal.sym(Nat, Pc.Len(t1), 2n+W.Wide(l), Pc.all.len(deep, l, Gd.g.deep(deep, l, rt, g, ok), Gd.g.good(deep, l, rt, g, ok), Gd.g.few(deep, l, rt, g, ok))) : K.Yes(Nu.fits(32n, _)); fits.two(W.Wide(l), Fi.fits.width(l, Gd.g.fits(deep, l, rt, g, ok))))); \{}}; \{}}; \{}} : @h2: Pc.Spot(t1, 0n, q) -> S.Uniq(t1, q)}(Pc.spot(t1, 0n, q, i, places(deep, l, rt, g, ok)))

# the pieces after one turn more
def pieces.is(+t: Tn.Turn, +ts: Tn.Turns(), +ps: A.Pieces()) -> {Sp.Host.patches(Tn.Turn.patches(t, ts), Tn.Turns.pieces(ts, ps)) == Tn.Turns.pieces(Con{t, ts}, ps) : A.Pieces()}:
  {==}

# From nothing
# ------------

def none.old(+deep: Nat, +l: Lk.Linked) -> An.Old(deep, Lk.Linked.empty(), l, Nil{}, Nil{}):
  (Unit{}, Unit{})

def none.in(-G: Type, +deep: Nat, +l: Lk.Linked, +p: Lk.Part, i: L.In(St.Olds(deep, Lk.Linked.empty(), l, Nil{}, Nil{}), p)) -> G:
  K.ff(G, (%Num.none.parts(deep, 0, Lk.Linked.layout(l), Nil{}) : L.In(_, p); i))

def part.fresh(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), f: Fr.Fresh(deep, t, ts), +ps: A.Pieces(), +q: Lk.Part, +i: L.In(W.All(deep, Tn.Turns.linked(Con{t, ts})), q)) -> J.Part.is(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts}))):
  match f:
    case Tuple{+rt, Tuple{+es, Tuple{+g, _}}}:
      +o = Lk.Linked.empty()
      +l = Tn.Turns.linked(Con{t, ts})
      +cs = T.Cs(o, rt, es, deep)
      +hs = T.Hs(t, ts)
      -t1 = J.Part.is(Se.After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l))
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : J.Part.is(Sp.Host.patches(_, ps), q, Lk.Linked.naming(l))
      An.part(deep, o, l, cs, hs, ps, Nil{}, Nil{}, T.changed.of(deep, t, ts, o, rt, es, g), none.old(deep, l), q, i, uniq(deep, l, Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}), Gd.good.of(t, ts, deep, ed, r), q, i),
        y => w => {\{Tuple: p => \{Tuple: i2 => _ => none.in(t1, deep, l, p, i2); \{}}; \{}} : @w2: S.Was(St.Olds(deep, Lk.Linked.empty(), l, Nil{}, Nil{}), q) -> t1}(w))

# what the homes that go out say of a free number
def gives.free(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), +x: U32, +z: M.FreeIn(W.All(deep, Tn.Turns.linked(Con{t, ts})), x)) -> Fn.Homes.give(Con{Nt.Home.rt{}, T.Hs(t, ts)}, Tn.Turns.linked(Con{t, ts}), x, S.Filler()):
  Sl.key.gives(Con{Nt.Home.rt{}, T.Hs(t, ts)}, t, ts, deep, ed, r, x, S.Filler(), Inl{z})

def free.fresh(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), f: Fr.Fresh(deep, t, ts), +ps: A.Pieces(), +x: U32, +z: M.FreeIn(W.All(deep, Tn.Turns.linked(Con{t, ts})), x)) -> An.Filled(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), x):
  match f:
    case Tuple{+rt, Tuple{+es, Tuple{+g, _}}}:
      +o = Lk.Linked.empty()
      +l = Tn.Turns.linked(Con{t, ts})
      +cs = T.Cs(o, rt, es, deep)
      +hs = T.Hs(t, ts)
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : An.Filled(Sp.Host.patches(_, ps), x)
      An.free(deep, o, l, cs, hs, ps, Nil{}, Nil{}, T.changed.of(deep, t, ts, o, rt, es, g), none.old(deep, l), x, z, gives.free(deep, ed, t, ts, r, x, z), w => {\{Tuple: p => \{Tuple: i => _ => none.in(An.Filled(ps, x), deep, l, p, i); \{}}; \{}} : @w2: S.WasFree(St.Olds(deep, Lk.Linked.empty(), l, Nil{}, Nil{}), x) -> An.Filled(ps, x)}(w))

# and of the number of a function
def gives.fn(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +u: Nat, +b: Ob.Body, +i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> Fn.Homes.give(Con{Nt.Home.rt{}, T.Hs(t, ts)}, Tn.Turns.linked(Con{t, ts}), Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u), Fn.Bytes(Tn.Turns.linked(Con{t, ts}), h, b)):
  Sl.key.gives(Con{Nt.Home.rt{}, T.Hs(t, ts)}, t, ts, deep, ed, r, Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u), Fn.Bytes(Tn.Turns.linked(Con{t, ts}), h, b), Inr{(h, (u, (b, (i, ({==}, {==})))))})

def fn.fresh(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), f: Fr.Fresh(deep, t, ts), +ps: A.Pieces(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> An.There(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), Tn.Turns.linked(Con{t, ts}), h, u, b):
  match f:
    case Tuple{+rt, Tuple{+es, Tuple{+g, fe}}}:
      +t4 = Lk.Linked.empty()
      +t3 = Tn.Turns.linked(Con{t, ts})
      -t2 = Lk.Step.on(t4, Lk.Linked.edited(t4, rt, es), es, deep)
      +o = t4
      +l = t3
      +cs = T.Cs(o, rt, es, deep)
      +hs = T.Hs(t, ts)
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : An.There(Sp.Host.patches(_, ps), l, h, u, b)
      An.fn(deep, o, l, cs, hs, ps, Nil{}, Nil{}, T.changed.of(deep, t, ts, o, rt, es, g), none.old(deep, l), h, u, b, i, Sl.not.free(t, ts, deep, ed, r, h, u, b, i), gives.fn(deep, ed, t, ts, r, h, u, b, i),
        w => {\{Tuple: +c => \{Tuple: e => _ => K.none.some(Ob.Body, An.There(ps, l, h, u, b), c, (%Fn.at.nil(u) : {_ == Some{c} : Maybe<&2, Ob.Body>}; (%{\{Nt.Home.rt: {==}; \{Nt.Home.def: \{Nt.Side.call: _ => {==}; \{Nt.Side.value: _ => {==}; \{Nt.Side.tree: _ => {==}; \{}}}}; \{}}} : @h2: Nt.Home -> {Fn.Code.bodies(Lk.Home.code(h2, t4)) == Nil{} : Fn.Bodies()}}(h) : {Fn.At(_, u) == Some{c} : Maybe<&2, Ob.Body>}; e))); \{}}; \{}} : @w2: An.Stays(l, t4, h, u, b) -> An.There(ps, l, h, u, b)}(w), Inl{{\{Nt.Home.rt: i2 => Inl{{==}}; \{Nt.Home.def: +s => +k => i2 => (+t1: Nt.Home = Nt.Home.def{s, k}; -t8 = Me.Its(Lk.Linked.members(Lk.Step.linked(t2)), t1); +t7 = Lk.Homes.get(Lk.Member, t1, Lk.Linked.members(t3)); -t5 = G.Get(G.Reg.edits(es, Nil{}), t1); Inr{{\{Tuple: +o2 => \{Tuple: e2 => _ => (%Equal.sym(Lk.Step, Tn.step.linked(ts, t), t2, g) : Fn.Mem(En.Step.homes(_, Tn.Turn.users(t), Tn.Turn.odd(t)), t1); %{(%T.on.is(t4, rt, es, deep) : {En.Edits.homes(es, Nil{}) == En.Step.homes(_, Tn.Turn.users(t), Tn.Turn.odd(t)) : Fn.Homes()}; {==}) : {En.Edits.homes(es, Nil{}) == En.Step.homes(t2, Tn.Turn.users(t), Tn.Turn.odd(t)) : Fn.Homes()}} : Fn.Mem(_, t1); Fr.edits.mem(es, t1, o2, None{}, Nil{}, Inl{{==}}, (%G.edits.get(es, Nil{}, t1, Unit{}) : {_ == Some{o2} : G.Obj()}; Equal.trans(G.Obj(), t5, t8, Some{o2}, Equal.sym(G.Obj(), t8, t5, (+o3 = t4; +t6 = Num4.Now(es, Lk.Linked.members(o3)); +ps = T.Ps(o3, rt, es, deep); %T.on.linked(o3, rt, es, deep) : {Me.Its(Lk.Linked.members(_), t1) == t5 : G.Obj()}; %Equal.sym(Me.Members(), Lk.Linked.members(Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o3, rt, es), Lk.Linked.pages(o3), T.Cs(o3, rt, es, deep), deep), ps)), Lk.Members.numbers(ps, t6), {\{Lk.Linked: _ => _ => _ => _ => _ => {==}; \{}} : @o22: Lk.Linked -> {Lk.Linked.members(Lk.Linked.numbered(Lk.Linked.with(Lk.Linked.edited(o22, rt, es), Lk.Linked.pages(o22), T.Cs(o3, rt, es, deep), deep), ps)) == Lk.Members.numbers(ps, Num4.Now(es, Lk.Linked.members(o22))) : Me.Members()}}(o3)) : {Me.Its(_, t1) == t5 : G.Obj()}; (%Num5.now.obj(es, Nil{}, Lk.Linked.members(o3), t1, {==}, Unit{}, fe, {\{Nt.Home.def: \{Nt.Side.call: _ => {==}; \{Nt.Side.value: _ => {==}; \{Nt.Side.tree: _ => {==}; \{}}}}; \{Nt.Home.rt: {==}; \{}}} : @h2: Nt.Home -> {Me.Its(Lk.Linked.members(t4), h2) == None{} : G.Obj()}}(t1)) : {Me.Its(Lk.Members.numbers(ps, t6), t1) == _ : G.Obj()}; Num5.numbers.obj(ps, t1, t6)))), (%g : {Me.Its(Lk.Linked.members(Lk.Step.linked(_)), t1) == Some{o2} : G.Obj()}; (%Equal.sym(Lk.Linked, Lk.Step.linked(Tn.step.linked(ts, t)), t3, T.now.is(t, ts)) : {Me.Its(Lk.Linked.members(_), t1) == Some{o2} : G.Obj()}; e2)))))); \{}}; \{}} : @m2: Gd.Mem(t7, t3, u, b) -> Fn.Mem(T.Hs(t, ts), t1)}(Gd.member(t7, t3, u, b, i2))}); \{}}} : @h3: Nt.Home -> @i2: Fn.Is(t3, h3, u, b) -> Fn.Mem(Con{Nt.Home.rt{}, T.Hs(t, ts)}, h3)}(h, i)})

# From the program before
# -----------------------

def now.on(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns(), +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, g: T.Goes(deep, t, ts, o, rt, es)) -> {Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)) == Tn.Turns.linked(Con{t, ts}) : Lk.Linked}:
  -t1 = Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep))
  %T.now.is(t, ts) : {t1 == _ : Lk.Linked}
  Equal.sym(Lk.Linked, Lk.Step.linked(Tn.step.linked(ts, t)), t1, (%g : {Lk.Step.linked(Tn.step.linked(ts, t)) == Lk.Step.linked(_) : Lk.Linked}; {==}))

# the old parts are those of the program before
def kept.olds(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns(), +k: T.Kept(deep, t, ts), +rt0: Ob.Obj, +g0: G.Reg(), +ok: Gd.Good(deep, Tn.Turns.linked(ts), rt0, g0)) -> {St.Olds(deep, Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts}), Kp.Firsts(Tn.Turns.linked(ts)), Kp.Overs(Tn.Turns.linked(ts))) == W.All(deep, Tn.Turns.linked(ts)) : L.Parts()}:
  +t1 = Tn.Turns.linked(ts)
  Kp.olds.all(deep, t1, Tn.Turns.linked(Con{t, ts}), Gd.g.good(deep, t1, rt0, g0, ok), (%now.on(deep, t, ts, t1, Tn.Turn.runtime(t), Tn.Turn.edits(t), Fr.kept.goes(deep, t, ts, k)) : Kp.Room(t1, _); Kp.room(t1, Tn.Turn.runtime(t), Tn.Turn.edits(t), deep, {\{Tuple: a => _ => a; \{}} : @k2: T.Kept(deep, t, ts) -> K.Yes(Mk.Starts(t1, Tn.Turn.runtime(t), Tn.Turn.edits(t)))}(k))))

# h goes out, or it is a home that stays
def out.if(+l: Lk.Linked, +o: Lk.Linked, +hs: Fn.Homes(), h: Nt.Home, +u: Nat, +b: Ob.Body, quiet: @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> @+e: {h == Nt.Home.def{s, k} : Nt.Home} -> K.No(En.Homes.are_in(hs, Nt.Home.def{s, k})) -> An.Stays(l, o, Nt.Home.def{s, k}, u, b)) -> Either<&2, &2, Fn.Mem(Con{Nt.Home.rt{}, hs}, h), An.Stays(l, o, h, u, b)>:
  match h:
    case Nt.Home.rt{}:
      Inl{Inl{{==}}}
    case Nt.Home.def{+s, +k}:
      {\{Inl: n => Inl{Inr{n}}; \{Inr: e2 => Inr{quiet(s, k, {==})(e2)}; \{}}} : @m2: Either<&2, &2, Fn.Mem(hs, Nt.Home.def{s, k}), K.No(En.Homes.are_in(hs, Nt.Home.def{s, k}))> -> Either<&2, &2, Fn.Mem(Con{Nt.Home.rt{}, hs}, Nt.Home.def{s, k}), An.Stays(l, o, Nt.Home.def{s, k}, u, b)>}(An.mem(hs, h))

# the first turn starts from nothing
def first(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, r: Tn.Right(Con{t, Nil{}})) -> Fr.Fresh(deep, t, Nil{}):
  {\{Inl: k => (Tn.Turn.runtime(t), (Tn.Turn.edits(t), ((%{{==} : {Tn.Turns.linked(Nil{}) == Lk.Linked.empty() : Lk.Linked}} : T.Goes(deep, t, Nil{}, _, Tn.Turn.runtime(t), Tn.Turn.edits(t)); Fr.kept.goes(deep, t, Nil{}, k)), Sturn_h.right.fair(t, Nil{}, r)))); \{Inr: m => Fr.fresh.made(deep, t, Nil{}, m); \{}}} : @d2: T.Case(deep, t, Nil{}) -> Fr.Fresh(deep, t, Nil{})}(T.cases(deep, ed, t, Nil{}))

# FACT: after any turns the host has each part
def part(+ts: Tn.Turns(), +t: Tn.Turn, +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +q: Lk.Part, +i: L.In(W.All(deep, Tn.Turns.linked(Con{t, ts})), q)) -> J.Part.is(Tn.Turns.pieces(Con{t, ts}, ps), q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts}))):
  match ts:
    case Nil{}:
      %pieces.is(t, ts, ps) : J.Part.is(_, q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts})))
      part.fresh(deep, ed, t, ts, r, first(deep, ed, t, r), Tn.Turns.pieces(ts, ps), q, i)
    case Con{+u, +rest}:
      +t5 = Tn.Turns.pieces(ts, ps)
      +t4 = Tn.Turn.edits(t)
      +t3 = Tn.Turn.runtime(t)
      +t2 = Tn.Turns.linked(Con{t, ts})
      +t1 = Tn.Turns.linked(ts)
      %pieces.is(t, ts, ps) : J.Part.is(_, q, Lk.Linked.naming(t2))
      +b = Sturn_h.right.rest(t, ts, r)
      +t7 = Gd.good.of(u, rest, deep, ed, b)
      {\{Inl: +k => (+o = t1; +l = t2; +cs = T.Cs(o, t3, t4, deep); +hs = T.Hs(t, ts); +g = {Fr.kept.goes(deep, t, ts, k) : T.Goes(deep, t, ts, t1, t3, t4)}; %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, t3, t4, g)) : J.Part.is(Sp.Host.patches(_, t5), q, Lk.Linked.naming(l)); An.part(deep, o, l, cs, hs, t5, Kp.Firsts(o), Kp.Overs(o), T.changed.of(deep, t, ts, o, t3, t4, g), Kp.old(deep, o, l), q, i, uniq(deep, l, t3, Tn.Turns.homes(Con{t, ts}), Gd.good.of(t, ts, deep, ed, r), q, i), y => w => {\{Tuple: +p2 => (-t6 = Hos.Rts(Lk.Part.slots(p2)); \{Tuple: j3 => a => (+o2 = t1; +t8 = Lk.Linked.is_full(o2); +l2 = t2; -t9 = Lk.Linked.is_full(l2); +j2 = {(%kept.olds(deep, t, ts, k, Tn.Turn.runtime(u), Tn.Turns.homes(ts), t7) : L.In(_, p2); j3) : L.In(W.All(deep, o2), p2)}; Se.part.kept(deep, o2, l2, T.Cs(o2, t3, t4, deep), T.Hs(t, ts), t5, p2, q, Lk.Linked.naming(o2), y, a, (Kp.owned.in(W.All(deep, o2), p2, j2, Gd.good.owned(deep, o2, Tn.Turn.runtime(u), Tn.Turns.homes(ts), t7)), (Kp.owned.in(W.All(deep, l2), q, i, Gd.good.owned(deep, l2, t3, Tn.Turns.homes(Con{t, ts}), Gd.good.of(t, ts, deep, ed, r))), Spl.bool.of(Nat.is_eq(Lk.Linked.count(o2), 0n), b2 => @k22: K.Yes(Bool.or(b2, Bool.and(t8, t9))) -> Either<&2, &2, K.P2({Lk.Linked.naming(o2) == Lk.Naming.full{} : Lk.Naming}, {Lk.Linked.naming(l2) == Lk.Naming.full{} : Lk.Naming}), t6>, eb => k22 => Inr{{\{Inl: f => (%f : Hos.Rts(Lk.Part.slots(_)); W.runtime.home(Lk.Linked.runtime(o2))); \{Inr: j22 => (+e = Kp.pages.none(deep, o2, Gd.g.good(deep, o2, Tn.Turn.runtime(u), Tn.Turns.homes(ts), t7), K.eq.nat(Lk.Linked.count(o2), 0n, eb)); {\{Inl: f2 => (%f2 : Hos.Rts(Lk.Part.slots(_)); %Equal.sym(Lk.Pages, Lk.Linked.pages(o2), Lk.Pages.none{}, e) : Hos.Rts(Lk.Funcs.slots(Lk.Pages.over(_, Nil{}), Nil{})); Unit{}); \{Inr: z2 => K.ff(t6, z2); \{}}} : @i2: L.In([Lk.Linked.over(o2)], p2) -> t6}((%Num.none.parts(deep, Sum.U(0n), Num.Lay(W.End(o2), W.W(o2)), [Lk.Linked.over(o2)]) : L.In(_, p2); (%e : L.In(Lk.Pages.parts(deep, _, Sum.U(0n), Num.Lay(W.End(o2), W.W(o2)), [Lk.Linked.over(o2)]), p2); j22)))); \{}}} : @i3: L.In(W.All(deep, o2), p2) -> t6}(j2)}, eb => k22 => (+h = k22; Inl{(Kp.full(o2, K.and.l(t8, t9, h)), Kp.full(l2, K.and.r(t8, t9, h)))}))((%now.on(deep, t, ts, t1, t3, t4, Fr.kept.goes(deep, t, ts, k)) : Kp.Keeps(t1, _); (+l = T.numbered.with(t1, t3, t4, deep); %T.on.linked(t1, t3, t4, deep) : Kp.Keeps(t1, _); (%Equal.sym(Lk.Step, Lk.Step{t1, l, t4, T.Ps(t1, t3, t4, deep), T.Cs(t1, t3, t4, deep)}, Lk.Step.on(t1, Lk.Linked.edited(t1, t3, t4), t4, deep), T.on.is(t1, t3, t4, deep)) : K.Yes(Lk.Step.keeps(_)); ({\{Tuple: _ => \{Tuple: a2 => _ => a2; \{}}; \{}} : @k2: T.Kept(deep, t, ts) -> K.Yes(Lk.Step.keeps(Lk.Step.on(t1, Tn.edited.linked(ts, t), t4, deep)))}(k)))))))), part(rest, u, ps, deep, ed, b, p2, j2))); \{}}); \{}} : @w2: S.Was(St.Olds(deep, t1, t2, Kp.Firsts(t1), Kp.Overs(t1)), q) -> J.Part.is(Se.After(deep, t1, t2, T.Cs(t1, t3, t4, deep), T.Hs(t, ts), t5), q, Lk.Linked.naming(t2))}(w))); \{Inr: m => part.fresh(deep, ed, t, ts, r, Fr.fresh.made(deep, t, ts, m), t5, q, i); \{}}} : @d2: T.Case(deep, t, ts) -> J.Part.is(Sp.Host.patches(Tn.Turn.patches(t, ts), t5), q, Lk.Linked.naming(t2))}(T.cases(deep, ed, t, ts))

# FACT: and a filler at each free number
def free(+ts: Tn.Turns(), +t: Tn.Turn, +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +x: U32, +z: M.FreeIn(W.All(deep, Tn.Turns.linked(Con{t, ts})), x)) -> An.Filled(Tn.Turns.pieces(Con{t, ts}, ps), x):
  match ts:
    case Nil{}:
      %pieces.is(t, ts, ps) : An.Filled(_, x)
      free.fresh(deep, ed, t, ts, r, first(deep, ed, t, r), Tn.Turns.pieces(ts, ps), x, z)
    case Con{+u, +rest}:
      +t3 = Tn.Turn.edits(t)
      +t2 = Tn.Turn.runtime(t)
      +t1 = Tn.Turns.pieces(ts, ps)
      %pieces.is(t, ts, ps) : An.Filled(_, x)
      +b = Sturn_h.right.rest(t, ts, r)
      {\{Inl: +k => (+o = Tn.Turns.linked(ts); +l = Tn.Turns.linked(Con{t, ts}); +cs = T.Cs(o, t2, t3, deep); +hs = T.Hs(t, ts); +g = {Fr.kept.goes(deep, t, ts, k) : T.Goes(deep, t, ts, Tn.Turns.linked(ts), t2, t3)}; %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, t2, t3, g)) : An.Filled(Sp.Host.patches(_, t1), x); An.free(deep, o, l, cs, hs, t1, Kp.Firsts(o), Kp.Overs(o), T.changed.of(deep, t, ts, o, t2, t3, g), Kp.old(deep, o, l), x, z, gives.free(deep, ed, t, ts, r, x, z), w2 => free(rest, u, ps, deep, ed, b, x, (%kept.olds(deep, t, ts, k, Tn.Turn.runtime(u), Tn.Turns.homes(ts), Gd.good.of(u, rest, deep, ed, b)) : S.WasFree(_, x); w2)))); \{Inr: m => free.fresh(deep, ed, t, ts, r, Fr.fresh.made(deep, t, ts, m), t1, x, z); \{}}} : @d2: T.Case(deep, t, ts) -> An.Filled(Sp.Host.patches(Tn.Turn.patches(t, ts), t1), x)}(T.cases(deep, ed, t, ts))

# FACT: and each function
def fn(+ts: Tn.Turns(), +t: Tn.Turn, +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +u: Nat, +b: Ob.Body, +i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> An.There(Tn.Turns.pieces(Con{t, ts}, ps), Tn.Turns.linked(Con{t, ts}), h, u, b):
  match ts:
    case Nil{}:
      %pieces.is(t, ts, ps) : An.There(_, Tn.Turns.linked(Con{t, ts}), h, u, b)
      fn.fresh(deep, ed, t, ts, r, first(deep, ed, t, r), Tn.Turns.pieces(ts, ps), h, u, b, i)
    case Con{+v, +rest}:
      +t4 = Tn.Turn.edits(t)
      +t3 = Tn.Turn.runtime(t)
      +t2 = Tn.Turns.linked(Con{t, ts})
      +t1 = Tn.Turns.pieces(ts, ps)
      %pieces.is(t, ts, ps) : An.There(_, t2, h, u, b)
      {\{Inl: +k2 => (+o = Tn.Turns.linked(ts); +l = t2; +cs = T.Cs(o, t3, t4, deep); +hs = T.Hs(t, ts); +g = {Fr.kept.goes(deep, t, ts, k2) : T.Goes(deep, t, ts, Tn.Turns.linked(ts), t3, t4)}; %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, t3, t4, g)) : An.There(Sp.Host.patches(_, t1), l, h, u, b); An.fn(deep, o, l, cs, hs, t1, Kp.Firsts(o), Kp.Overs(o), T.changed.of(deep, t, ts, o, t3, t4, g), Kp.old(deep, o, l), h, u, b, i, Sl.not.free(t, ts, deep, ed, r, h, u, b, i), gives.fn(deep, ed, t, ts, r, h, u, b, i), w => {\{Tuple: +c2 => \{Tuple: e2 => \{Tuple: en => eb => (%Equal.sym(U32, Fn.Num(l, h, u), Fn.Num(o, h, u), en) : {Sp.Host.at(t1, 70, _) == Fn.Bytes(l, h, b) : A.Bs()}; (%Equal.sym(A.Bs(), Fn.Bytes(l, h, b), Fn.Bytes(o, h, c2), eb) : {Sp.Host.at(t1, 70, Fn.Num(o, h, u)) == _ : A.Bs()}; fn(rest, v, ps, deep, ed, Sturn_h.right.rest(t, ts, r), h, u, c2, e2))); \{}}; \{}}; \{}} : @w2: An.Stays(l, o, h, u, b) -> An.There(t1, l, h, u, b)}(w), out.if(t2, Tn.Turns.linked(ts), T.Hs(t, ts), h, u, b, s => k => e => n => Qu.a_quiet_home_stays(t, v, rest, deep, ed, r, k2, s, k, u, b, (%e : Fn.Is(t2, _, u, b); i), n)))); \{Inr: m => fn.fresh(deep, ed, t, ts, r, Fr.fresh.made(deep, t, ts, m), t1, h, u, b, i); \{}}} : @d2: T.Case(deep, t, ts) -> An.There(Sp.Host.patches(Tn.Turn.patches(t, ts), t1), t2, h, u, b)}(T.cases(deep, ed, t, ts))

# The heads
# ---------

# the step of the turn t starts from some program
def Some.step(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns()) -> Data:
  Sigma<&2, &2, Lk.Linked, o => Sigma<&2, &2, Ob.Obj, rt => Sigma<&2, &2, List<&2, Lk.Edit>, es => T.Goes(deep, t, ts, o, rt, es)>>>

def some.step(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns(), d: T.Case(deep, t, ts)) -> Some.step(deep, t, ts):
  match d:
    case Inl{k}:
      (Tn.Turns.linked(ts), (Tn.Turn.runtime(t), (Tn.Turn.edits(t), Fr.kept.goes(deep, t, ts, k))))
    case Inr{Tuple{+m, g}}:
      (Lk.Linked.empty(), (Lk.Linked.runtime(m), (Mk.Again(m), g)))

# FACT: each turn sends the heads but for the start
def later(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +ps: A.Pieces(), +h: A.Head, e: K.Yes(Se.Head.is_later(h)), d: Some.step(deep, t, ts)) -> J.Head.is(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), h, Lk.Linked.total(Tn.Turns.linked(Con{t, ts})), Lk.Linked.size(Tn.Turns.linked(Con{t, ts})), Lk.Linked.alloc(Tn.Turns.linked(Con{t, ts})), Lk.Linked.funcs(Tn.Turns.linked(Con{t, ts}))):
  match d:
    case Tuple{+o, Tuple{+rt, Tuple{+es, +g}}}:
      +l = Tn.Turns.linked(Con{t, ts})
      -t1 = Sp.Host.at(Se.After(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts), ps), A.Head.kind(h), 0)
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts)), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : J.Head.is(Sp.Host.patches(_, ps), h, Lk.Linked.total(l), Lk.Linked.size(l), Lk.Linked.alloc(l), Lk.Linked.funcs(l))
      +t2 = Lk.Linked.total(l)
      +n = Lk.Linked.size(l)
      +a = Lk.Linked.alloc(l)
      +k = Lk.Linked.funcs(l)
      +d = Sp.Host.at(ps, 65, 0)
      %Se.pick.later(Se.Same(o, l), h, t2, n, a, k, d, e) : {t1 == _ : Se.Bs()}
      %Se.five.at(Se.Same(o, l), h, U32.from_nat(n), U32.inc(U32.inc(Lk.Linked.width(l))), J.Head(A.Head.start{}, t2, n, a, k), J.Head(A.Head.table{}, t2, n, a, k), J.Head(A.Head.code{}, t2, n, a, k), J.Head(A.Head.names{}, t2, n, a, k), ps) : {t1 == _ : Se.Bs()}
      Se.at.head(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts), ps, h)

# FACT: and how many functions and parts there are
def count(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +ps: A.Pieces(), +fns: Bool, d: Some.step(deep, t, ts)) -> {Sp.Host.count(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), A.Count.kind(fns)) == Bool.pick(U32, fns, U32.from_nat(Lk.Linked.size(Tn.Turns.linked(Con{t, ts}))), U32.inc(U32.inc(Lk.Linked.width(Tn.Turns.linked(Con{t, ts}))))) : U32}:
  match d:
    case Tuple{+o, Tuple{+rt, Tuple{+es, +g}}}:
      -t5 = A.Count.kind(fns)
      +t3 = T.Cs(o, rt, es, deep)
      +l = Tn.Turns.linked(Con{t, ts})
      +t4 = Se.Headed(o, l, ps)
      -t1 = U32.inc(U32.inc(Lk.Linked.width(l)))
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, t3, T.Hs(t, ts)), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : {Sp.Host.count(Sp.Host.patches(_, ps), t5) == Bool.pick(U32, fns, U32.from_nat(Lk.Linked.size(l)), t1) : U32}
      +t2 = Lk.Linked.total(l)
      +n = Lk.Linked.size(l)
      -t6 = U32.from_nat(n)
      +a = Lk.Linked.alloc(l)
      +k = Lk.Linked.funcs(l)
      +q = St.Low(deep, o, l, t3, T.Hs(t, ts))
      %Equal.sym(A.Pieces(), Se.After(deep, o, l, t3, T.Hs(t, ts), ps), Sp.Host.patches(q, t4), Se.headed(deep, o, l, t3, T.Hs(t, ts), ps)) : {Sp.Host.count(_, t5) == Bool.pick(U32, fns, t6, t1) : U32}
      Equal.trans(U32, Sp.Host.count(Sp.Host.patches(q, t4), t5), Sp.Host.count(t4, t5), Bool.pick(U32, fns, t6, t1), A.count.same(q, fns, t4, Se.low.low(deep, o, l, t3, T.Hs(t, ts))), {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @b2: Bool -> @fns2: Bool -> {Sp.Host.count(Se.Five(b2, t6, t1, J.Head(A.Head.start{}, t2, n, a, k), J.Head(A.Head.table{}, t2, n, a, k), J.Head(A.Head.code{}, t2, n, a, k), J.Head(A.Head.names{}, t2, n, a, k), ps), A.Count.kind(fns2)) == Bool.pick(U32, fns2, t6, t1) : U32}}(Se.Same(o, l), fns))

def Started(+ps: A.Pieces(), +l: Lk.Linked) -> Data:
  {Sp.Host.at(ps, 65, 0) == Se.Start(l) : A.Bs()}

def start.fresh(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), f: Fr.Fresh(deep, t, ts), +ps: A.Pieces()) -> Started(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), Tn.Turns.linked(Con{t, ts})):
  match f:
    case Tuple{+rt, Tuple{+es, Tuple{+g, _}}}:
      +o = Lk.Linked.empty()
      +l = Tn.Turns.linked(Con{t, ts})
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts)), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : Started(Sp.Host.patches(_, ps), l)
      Se.at.start(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts), ps, e => K.ft(Started(ps, l), (%e : {_ == False{} : Bool}; {\{Lk.Sum: _ => _ => _ => _ => _ => _ => _ => \{Lk.Sum: _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}} : @s2: Lk.Sum -> @t2: Lk.Sum -> K.No(Lk.Start.is_same(s2, t2, 0n, Lk.Linked.size(l)))}(St.Old.sum(Lk.Linked.empty()), Lk.Total.sum(Lk.Linked.total(l))))))

# FACT: after any turns the host has the start
def start(+ts: Tn.Turns(), +t: Tn.Turn, +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts})) -> Started(Tn.Turns.pieces(Con{t, ts}, ps), Tn.Turns.linked(Con{t, ts})):
  match ts:
    case Nil{}:
      %pieces.is(t, ts, ps) : Started(_, Tn.Turns.linked(Con{t, ts}))
      start.fresh(deep, ed, t, ts, first(deep, ed, t, r), Tn.Turns.pieces(ts, ps))
    case Con{+u, +rest}:
      +t3 = Tn.Turns.linked(Con{t, ts})
      +t1 = Tn.Turns.pieces(ts, ps)
      %pieces.is(t, ts, ps) : Started(_, t3)
      {\{Inl: k => (+o = Tn.Turns.linked(ts); +t2 = T.Cs(o, Tn.Turn.runtime(t), Tn.Turn.edits(t), deep); +l = t3; +g = {Fr.kept.goes(deep, t, ts, k) : T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))}; %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, t2, T.Hs(t, ts)), T.patches.of(deep, ed, t, ts, o, Tn.Turn.runtime(t), Tn.Turn.edits(t), g)) : Started(Sp.Host.patches(_, t1), l); Se.at.start(deep, o, l, t2, T.Hs(t, ts), t1, e => (%Se.start.eq(Lk.Linked.total(o), Lk.Linked.total(l), Lk.Linked.size(o), Lk.Linked.size(l), Lk.Linked.alloc(o), Lk.Linked.funcs(o), Lk.Linked.alloc(l), Lk.Linked.funcs(l), e) : {Sp.Host.at(t1, 65, 0) == _ : A.Bs()}; start(rest, u, ps, deep, ed, Sturn_h.right.rest(t, ts, r))))); \{Inr: m => start.fresh(deep, ed, t, ts, Fr.fresh.made(deep, t, ts, m), t1); \{}}} : @d2: T.Case(deep, t, ts) -> Started(Sp.Host.patches(Tn.Turn.patches(t, ts), t1), t3)}(T.cases(deep, ed, t, ts))
