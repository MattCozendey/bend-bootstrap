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

# One part for a place
# --------------------

def le.double(+n: Nat) -> {Nat.is_le(n, Nat.double(n)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.double(n), Nat.add(n, n), Q.twice(n)) : {Nat.is_le(n, _) == True{} : Bool}
  K.le.add(n, n)

def fits.two(+n: Nat, h: {Nu.fits(21n, n) == True{} : Bool}) -> {Nu.fits(32n, 2n+n) == True{} : Bool}:
  +m = Q.bit(True{}, n)
  Nu.fits.more(23n, 9n, 2n+n, Nu.fits.le(23n, 2n+n, Q.bit(True{}, m), K.le.succ(n, Nat.double(Nat.double(n)), K.le.trans(n, Nat.double(n), Nat.double(Nat.double(n)), le.double(n), le.double(Nat.double(n)))),
    Q.fits.bit(True{}, m, 22n, Q.fits.bit(True{}, n, 21n, h))))

def places(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(), +ok: Gd.Good(deep, l, rt, g)) -> J.Places(W.All(deep, l), 0n):
  Pc.all.places(deep, l, Gd.g.deep(deep, l, rt, g, ok), Gd.g.good(deep, l, rt, g, ok), Gd.g.few(deep, l, rt, g, ok))

def uniq(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(), +ok: Gd.Good(deep, l, rt, g), +q: Lk.Part, i: L.In(W.All(deep, l), q)) -> S.Uniq(W.All(deep, l), q):
  Pc.uniq(W.All(deep, l), q, i, places(deep, l, rt, g, ok), (%Equal.sym(Nat, Pc.Len(W.All(deep, l)), 2n+W.Wide(l), Pc.all.len(deep, l, Gd.g.deep(deep, l, rt, g, ok), Gd.g.good(deep, l, rt, g, ok), Gd.g.few(deep, l, rt, g, ok))) : {Nu.fits(32n, _) == True{} : Bool}; fits.two(W.Wide(l), Fi.fits.width(l, Gd.g.fits(deep, l, rt, g, ok)))))

# the pieces after one turn more
def pieces.is(+t: Tn.Turn, +ts: Tn.Turns(), +ps: A.Pieces()) -> {Sp.Host.patches(Tn.Turn.patches(t, ts), Tn.Turns.pieces(ts, ps)) == Tn.Turns.pieces(Con{t, ts}, ps) : A.Pieces()}:
  {==}

# From nothing
# ------------

def none.old(+deep: Nat, +l: Lk.Linked) -> An.Old(deep, Lk.Linked.empty(), l, Nil{}, Nil{}):
  (St.none.first(l, St.Olds(deep, Lk.Linked.empty(), l, Nil{}, Nil{})), St.none.over(l, Nil{}))

def none.in(-G: Type, +deep: Nat, +l: Lk.Linked, +p: Lk.Part, i: L.In(St.Olds(deep, Lk.Linked.empty(), l, Nil{}, Nil{}), p)) -> G:
  K.ff(G, (%St.none.olds(deep, l) : L.In(_, p); i))

def part.fresh(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), f: Fr.Fresh(deep, t, ts), +ps: A.Pieces(), +q: Lk.Part, +i: L.In(W.All(deep, Tn.Turns.linked(Con{t, ts})), q)) -> J.Part.is(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts}))):
  match f:
    case Tuple{+rt, Tuple{+es, Tuple{+g, _}}}:
      +o = Lk.Linked.empty()
      +l = Tn.Turns.linked(Con{t, ts})
      +cs = T.Cs(o, rt, es, deep)
      +hs = T.Hs(t, ts)
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : J.Part.is(Sp.Host.patches(_, ps), q, Lk.Linked.naming(l))
      An.part(deep, o, l, cs, hs, ps, Nil{}, Nil{}, T.changed.of(deep, t, ts, o, rt, es, g), none.old(deep, l), q, i, uniq(deep, l, Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}), Gd.good.of(t, ts, deep, ed, r), q, i),
        y => w => {\{Tuple: +p => \{Tuple: i2 => _ => none.in(J.Part.is(Se.After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l)), deep, l, p, i2); \{}}; \{}} : @w2: S.Was(St.Olds(deep, Lk.Linked.empty(), l, Nil{}, Nil{}), q) -> J.Part.is(Se.After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l))}(w))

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
      An.free(deep, o, l, cs, hs, ps, Nil{}, Nil{}, T.changed.of(deep, t, ts, o, rt, es, g), none.old(deep, l), x, z, gives.free(deep, ed, t, ts, r, x, z), w => {\{Tuple: +p => \{Tuple: i => _ => none.in(An.Filled(ps, x), deep, l, p, i); \{}}; \{}} : @w2: S.WasFree(St.Olds(deep, Lk.Linked.empty(), l, Nil{}, Nil{}), x) -> An.Filled(ps, x)}(w))

# and of the number of a function
def gives.fn(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +u: Nat, +b: Ob.Body, +i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> Fn.Homes.give(Con{Nt.Home.rt{}, T.Hs(t, ts)}, Tn.Turns.linked(Con{t, ts}), Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u), Fn.Bytes(Tn.Turns.linked(Con{t, ts}), h, b)):
  Sl.key.gives(Con{Nt.Home.rt{}, T.Hs(t, ts)}, t, ts, deep, ed, r, Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u), Fn.Bytes(Tn.Turns.linked(Con{t, ts}), h, b), Inr{(h, (u, (b, (i, ({==}, {==})))))})

def fn.fresh(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +r: Tn.Right(Con{t, ts}), f: Fr.Fresh(deep, t, ts), +ps: A.Pieces(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> An.There(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), Tn.Turns.linked(Con{t, ts}), h, u, b):
  match f:
    case Tuple{+rt, Tuple{+es, Tuple{+g, fe}}}:
      +o = Lk.Linked.empty()
      +l = Tn.Turns.linked(Con{t, ts})
      +cs = T.Cs(o, rt, es, deep)
      +hs = T.Hs(t, ts)
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : An.There(Sp.Host.patches(_, ps), l, h, u, b)
      An.fn(deep, o, l, cs, hs, ps, Nil{}, Nil{}, T.changed.of(deep, t, ts, o, rt, es, g), none.old(deep, l), h, u, b, i, Sl.not.free(t, ts, deep, ed, r, h, u, b, i), gives.fn(deep, ed, t, ts, r, h, u, b, i),
        w => {\{Tuple: +c => \{Tuple: e => _ => K.none.some(Ob.Body, An.There(ps, l, h, u, b), c, Equal.trans(Maybe<&2, Ob.Body>, None{}, Fn.At(Nil{}, u), Some{c}, Equal.sym(Maybe<&2, Ob.Body>, Fn.At(Nil{}, u), None{}, Fn.at.nil(u)), (%{\{Nt.Home.rt: {==}; \{Nt.Home.def: \{Nt.Side.call: _ => {==}; \{Nt.Side.value: _ => {==}; \{Nt.Side.tree: _ => {==}; \{}}}}; \{}}} : @h2: Nt.Home -> {Fn.Code.bodies(Lk.Home.code(h2, Lk.Linked.empty())) == Nil{} : Fn.Bodies()}}(h) : {Fn.At(_, u) == Some{c} : Maybe<&2, Ob.Body>}; e))); \{}}; \{}} : @w2: An.Stays(l, Lk.Linked.empty(), h, u, b) -> An.There(ps, l, h, u, b)}(w), Inl{{\{Nt.Home.rt: i2 => Inl{{==}}; \{Nt.Home.def: +s => +k => i2 => Inr{{\{Tuple: +o2 => \{Tuple: e2 => _ => Fr.step.goes(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), rt, es, deep, Tn.Turn.users(t), Tn.Turn.odd(t), g, fe, Nt.Home.def{s, k}, {==}, o2, (%Equal.sym(Lk.Linked, Lk.Step.linked(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))), Tn.Turns.linked(Con{t, ts}), T.now.is(t, ts)) : {Me.Its(Lk.Linked.members(_), Nt.Home.def{s, k}) == Some{o2} : G.Obj()}; e2)); \{}}; \{}} : @m2: Gd.Mem(Lk.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(Tn.Turns.linked(Con{t, ts}))), Tn.Turns.linked(Con{t, ts}), u, b) -> Fn.Mem(T.Hs(t, ts), Nt.Home.def{s, k})}(Gd.member(Lk.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(Tn.Turns.linked(Con{t, ts}))), Tn.Turns.linked(Con{t, ts}), u, b, i2))}; \{}}} : @h3: Nt.Home -> @i2: Fn.Is(Tn.Turns.linked(Con{t, ts}), h3, u, b) -> Fn.Mem(Con{Nt.Home.rt{}, T.Hs(t, ts)}, h3)}(h, i)})

# From the program before
# -----------------------

def now.on(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns(), +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, g: T.Goes(deep, t, ts, o, rt, es)) -> {Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)) == Tn.Turns.linked(Con{t, ts}) : Lk.Linked}:
  %T.now.is(t, ts) : {Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)) == _ : Lk.Linked}
  Equal.sym(Lk.Linked, Lk.Step.linked(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))), Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)), Equal.cong(Lk.Step, Lk.Linked, s => Lk.Step.linked(s), Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep), g))

# the old parts are those of the program before
def kept.olds(+deep: Nat, +t: Tn.Turn, +ts: Tn.Turns(), +k: T.Kept(deep, t, ts), +rt0: Ob.Obj, +g0: G.Reg(), +ok: Gd.Good(deep, Tn.Turns.linked(ts), rt0, g0)) -> {St.Olds(deep, Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts}), Kp.Firsts(Tn.Turns.linked(ts)), Kp.Overs(Tn.Turns.linked(ts))) == W.All(deep, Tn.Turns.linked(ts)) : L.Parts()}:
  Kp.olds.all(deep, Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts}), Gd.g.good(deep, Tn.Turns.linked(ts), rt0, g0, ok), (%now.on(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Fr.kept.goes(deep, t, ts, k)) : Kp.Room(Tn.Turns.linked(ts), _); Kp.room(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), deep, {\{Tuple: a => _ => a; \{}} : @k2: T.Kept(deep, t, ts) -> {Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)) == True{} : Bool}}(k))))

# h goes out, or it is a home that stays
def out.if(+l: Lk.Linked, +o: Lk.Linked, +hs: Fn.Homes(), h: Nt.Home, +u: Nat, +b: Ob.Body, quiet: @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> @+e: {h == Nt.Home.def{s, k} : Nt.Home} -> {En.Homes.are_in(hs, Nt.Home.def{s, k}) == False{} : Bool} -> An.Stays(l, o, Nt.Home.def{s, k}, u, b)) -> Either<&2, &2, Fn.Mem(Con{Nt.Home.rt{}, hs}, h), An.Stays(l, o, h, u, b)>:
  match h:
    case Nt.Home.rt{}:
      Inl{Inl{{==}}}
    case Nt.Home.def{+s, +k}:
      {\{Inl: n => Inl{Inr{n}}; \{Inr: e2 => Inr{quiet(s, k, {==})(e2)}; \{}}} : @m2: Either<&2, &2, Fn.Mem(hs, Nt.Home.def{s, k}), {En.Homes.are_in(hs, Nt.Home.def{s, k}) == False{} : Bool}> -> Either<&2, &2, Fn.Mem(Con{Nt.Home.rt{}, hs}, Nt.Home.def{s, k}), An.Stays(l, o, Nt.Home.def{s, k}, u, b)>}(An.mem(hs, h))

# the first turn starts from nothing
def first(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, r: Tn.Right(Con{t, Nil{}})) -> Fr.Fresh(deep, t, Nil{}):
  {\{Inl: k => Fr.fresh.first(deep, t, k, Gd.right.fair(t, Nil{}, r)); \{Inr: m => Fr.fresh.made(deep, t, Nil{}, m); \{}}} : @d2: T.Case(deep, t, Nil{}) -> Fr.Fresh(deep, t, Nil{})}(T.cases(deep, ed, t, Nil{}))

# FACT: after any turns the host has each part
def part(+ts: Tn.Turns(), +t: Tn.Turn, +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +q: Lk.Part, +i: L.In(W.All(deep, Tn.Turns.linked(Con{t, ts})), q)) -> J.Part.is(Tn.Turns.pieces(Con{t, ts}, ps), q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts}))):
  match ts:
    case Nil{}:
      %pieces.is(t, ts, ps) : J.Part.is(_, q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts})))
      part.fresh(deep, ed, t, ts, r, first(deep, ed, t, r), Tn.Turns.pieces(ts, ps), q, i)
    case Con{+u, +rest}:
      %pieces.is(t, ts, ps) : J.Part.is(_, q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts})))
      +b = Gd.right.before(t, ts, r)
      {\{Inl: +k => (+o = Tn.Turns.linked(ts); +l = Tn.Turns.linked(Con{t, ts}); +cs = T.Cs(o, Tn.Turn.runtime(t), Tn.Turn.edits(t), deep); +hs = T.Hs(t, ts); +g = {Fr.kept.goes(deep, t, ts, k) : T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))}; %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, Tn.Turn.runtime(t), Tn.Turn.edits(t), g)) : J.Part.is(Sp.Host.patches(_, Tn.Turns.pieces(ts, ps)), q, Lk.Linked.naming(l)); An.part(deep, o, l, cs, hs, Tn.Turns.pieces(ts, ps), Kp.Firsts(o), Kp.Overs(o), T.changed.of(deep, t, ts, o, Tn.Turn.runtime(t), Tn.Turn.edits(t), g), Kp.old(deep, o, l), q, i, uniq(deep, l, Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}), Gd.good.of(t, ts, deep, ed, r), q, i), y => w => {\{Tuple: +p2 => \{Tuple: j3 => +a => (+o2 = Tn.Turns.linked(ts); +l2 = Tn.Turns.linked(Con{t, ts}); +j2 = {(%kept.olds(deep, t, ts, k, Tn.Turn.runtime(u), Tn.Turns.homes(ts), Gd.good.of(u, rest, deep, ed, b)) : L.In(_, p2); j3) : L.In(W.All(deep, o2), p2)}; Se.part.kept(deep, o2, l2, T.Cs(o2, Tn.Turn.runtime(t), Tn.Turn.edits(t), deep), T.Hs(t, ts), Tn.Turns.pieces(ts, ps), p2, q, Lk.Linked.naming(o2), y, a, Kp.names(deep, o2, l2, Gd.g.good(deep, o2, Tn.Turn.runtime(u), Tn.Turns.homes(ts), Gd.good.of(u, rest, deep, ed, b)), Gd.good.owned(deep, o2, Tn.Turn.runtime(u), Tn.Turns.homes(ts), Gd.good.of(u, rest, deep, ed, b)), Gd.good.owned(deep, l2, Tn.Turn.runtime(t), Tn.Turns.homes(Con{t, ts}), Gd.good.of(t, ts, deep, ed, r)), p2, q, j2, i, (%now.on(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), Fr.kept.goes(deep, t, ts, k)) : Kp.Keeps(Tn.Turns.linked(ts), _); Kp.keeps.of(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), deep, {\{Tuple: _ => \{Tuple: a2 => _ => a2; \{}}; \{}} : @k2: T.Kept(deep, t, ts) -> {Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t)), Tn.Turn.edits(t), deep)) == True{} : Bool}}(k)))), part(rest, u, ps, deep, ed, b, p2, j2))); \{}}; \{}} : @w2: S.Was(St.Olds(deep, Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts}), Kp.Firsts(Tn.Turns.linked(ts)), Kp.Overs(Tn.Turns.linked(ts))), q) -> J.Part.is(Se.After(deep, Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts}), T.Cs(Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t), deep), T.Hs(t, ts), Tn.Turns.pieces(ts, ps)), q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts})))}(w))); \{Inr: m => part.fresh(deep, ed, t, ts, r, Fr.fresh.made(deep, t, ts, m), Tn.Turns.pieces(ts, ps), q, i); \{}}} : @d2: T.Case(deep, t, ts) -> J.Part.is(Sp.Host.patches(Tn.Turn.patches(t, ts), Tn.Turns.pieces(ts, ps)), q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts})))}(T.cases(deep, ed, t, ts))

# FACT: and a filler at each free number
def free(+ts: Tn.Turns(), +t: Tn.Turn, +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +x: U32, +z: M.FreeIn(W.All(deep, Tn.Turns.linked(Con{t, ts})), x)) -> An.Filled(Tn.Turns.pieces(Con{t, ts}, ps), x):
  match ts:
    case Nil{}:
      %pieces.is(t, ts, ps) : An.Filled(_, x)
      free.fresh(deep, ed, t, ts, r, first(deep, ed, t, r), Tn.Turns.pieces(ts, ps), x, z)
    case Con{+u, +rest}:
      %pieces.is(t, ts, ps) : An.Filled(_, x)
      +b = Gd.right.before(t, ts, r)
      {\{Inl: +k => (+o = Tn.Turns.linked(ts); +l = Tn.Turns.linked(Con{t, ts}); +cs = T.Cs(o, Tn.Turn.runtime(t), Tn.Turn.edits(t), deep); +hs = T.Hs(t, ts); +g = {Fr.kept.goes(deep, t, ts, k) : T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))}; %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, Tn.Turn.runtime(t), Tn.Turn.edits(t), g)) : An.Filled(Sp.Host.patches(_, Tn.Turns.pieces(ts, ps)), x); An.free(deep, o, l, cs, hs, Tn.Turns.pieces(ts, ps), Kp.Firsts(o), Kp.Overs(o), T.changed.of(deep, t, ts, o, Tn.Turn.runtime(t), Tn.Turn.edits(t), g), Kp.old(deep, o, l), x, z, gives.free(deep, ed, t, ts, r, x, z), w2 => free(rest, u, ps, deep, ed, b, x, (%kept.olds(deep, t, ts, k, Tn.Turn.runtime(u), Tn.Turns.homes(ts), Gd.good.of(u, rest, deep, ed, b)) : S.WasFree(_, x); w2)))); \{Inr: m => free.fresh(deep, ed, t, ts, r, Fr.fresh.made(deep, t, ts, m), Tn.Turns.pieces(ts, ps), x, z); \{}}} : @d2: T.Case(deep, t, ts) -> An.Filled(Sp.Host.patches(Tn.Turn.patches(t, ts), Tn.Turns.pieces(ts, ps)), x)}(T.cases(deep, ed, t, ts))

# FACT: and each function
def fn(+ts: Tn.Turns(), +t: Tn.Turn, +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +u: Nat, +b: Ob.Body, +i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> An.There(Tn.Turns.pieces(Con{t, ts}, ps), Tn.Turns.linked(Con{t, ts}), h, u, b):
  match ts:
    case Nil{}:
      %pieces.is(t, ts, ps) : An.There(_, Tn.Turns.linked(Con{t, ts}), h, u, b)
      fn.fresh(deep, ed, t, ts, r, first(deep, ed, t, r), Tn.Turns.pieces(ts, ps), h, u, b, i)
    case Con{+v, +rest}:
      %pieces.is(t, ts, ps) : An.There(_, Tn.Turns.linked(Con{t, ts}), h, u, b)
      {\{Inl: +k2 => (+o = Tn.Turns.linked(ts); +l = Tn.Turns.linked(Con{t, ts}); +cs = T.Cs(o, Tn.Turn.runtime(t), Tn.Turn.edits(t), deep); +hs = T.Hs(t, ts); +g = {Fr.kept.goes(deep, t, ts, k2) : T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))}; %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, Tn.Turn.runtime(t), Tn.Turn.edits(t), g)) : An.There(Sp.Host.patches(_, Tn.Turns.pieces(ts, ps)), l, h, u, b); An.fn(deep, o, l, cs, hs, Tn.Turns.pieces(ts, ps), Kp.Firsts(o), Kp.Overs(o), T.changed.of(deep, t, ts, o, Tn.Turn.runtime(t), Tn.Turn.edits(t), g), Kp.old(deep, o, l), h, u, b, i, Sl.not.free(t, ts, deep, ed, r, h, u, b, i), gives.fn(deep, ed, t, ts, r, h, u, b, i), w => {\{Tuple: +c2 => \{Tuple: e2 => \{Tuple: en => eb => (%Equal.sym(U32, Fn.Num(l, h, u), Fn.Num(o, h, u), en) : {Sp.Host.at(Tn.Turns.pieces(ts, ps), 70, _) == Fn.Bytes(l, h, b) : A.Bs()}; Equal.trans(A.Bs(), Sp.Host.at(Tn.Turns.pieces(ts, ps), 70, Fn.Num(o, h, u)), Fn.Bytes(o, h, c2), Fn.Bytes(l, h, b), fn(rest, v, ps, deep, ed, Gd.right.before(t, ts, r), h, u, c2, e2), Equal.sym(A.Bs(), Fn.Bytes(l, h, b), Fn.Bytes(o, h, c2), eb))); \{}}; \{}}; \{}} : @w2: An.Stays(l, o, h, u, b) -> An.There(Tn.Turns.pieces(ts, ps), l, h, u, b)}(w), out.if(Tn.Turns.linked(Con{t, ts}), Tn.Turns.linked(ts), T.Hs(t, ts), h, u, b, s => k => e => n => Qu.a_quiet_home_stays(t, v, rest, deep, ed, r, k2, s, k, u, b, (%e : Fn.Is(Tn.Turns.linked(Con{t, ts}), _, u, b); i), n)))); \{Inr: m => fn.fresh(deep, ed, t, ts, r, Fr.fresh.made(deep, t, ts, m), Tn.Turns.pieces(ts, ps), h, u, b, i); \{}}} : @d2: T.Case(deep, t, ts) -> An.There(Sp.Host.patches(Tn.Turn.patches(t, ts), Tn.Turns.pieces(ts, ps)), Tn.Turns.linked(Con{t, ts}), h, u, b)}(T.cases(deep, ed, t, ts))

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
def later(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +ps: A.Pieces(), +h: A.Head, e: {Se.Head.is_later(h) == True{} : Bool}, d: Some.step(deep, t, ts)) -> J.Head.is(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), h, Lk.Linked.total(Tn.Turns.linked(Con{t, ts})), Lk.Linked.size(Tn.Turns.linked(Con{t, ts})), Lk.Linked.alloc(Tn.Turns.linked(Con{t, ts})), Lk.Linked.funcs(Tn.Turns.linked(Con{t, ts}))):
  match d:
    case Tuple{+o, Tuple{+rt, Tuple{+es, +g}}}:
      +l = Tn.Turns.linked(Con{t, ts})
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts)), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : J.Head.is(Sp.Host.patches(_, ps), h, Lk.Linked.total(l), Lk.Linked.size(l), Lk.Linked.alloc(l), Lk.Linked.funcs(l))
      Se.at.later(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts), ps, h, e)

# FACT: and how many functions and parts there are
def count(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), +ps: A.Pieces(), +fns: Bool, d: Some.step(deep, t, ts)) -> {Sp.Host.count(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), A.Count.kind(fns)) == Bool.pick(U32, fns, U32.from_nat(Lk.Linked.size(Tn.Turns.linked(Con{t, ts}))), U32.inc(U32.inc(Lk.Linked.width(Tn.Turns.linked(Con{t, ts}))))) : U32}:
  match d:
    case Tuple{+o, Tuple{+rt, Tuple{+es, +g}}}:
      +l = Tn.Turns.linked(Con{t, ts})
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts)), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : {Sp.Host.count(Sp.Host.patches(_, ps), A.Count.kind(fns)) == Bool.pick(U32, fns, U32.from_nat(Lk.Linked.size(l)), U32.inc(U32.inc(Lk.Linked.width(l)))) : U32}
      Se.at.count(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts), ps, fns)

def Started(+ps: A.Pieces(), +l: Lk.Linked) -> Data:
  {Sp.Host.at(ps, 65, 0) == Se.Start(l) : A.Bs()}

def start.fresh(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn, +ts: Tn.Turns(), f: Fr.Fresh(deep, t, ts), +ps: A.Pieces()) -> Started(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), Tn.Turns.linked(Con{t, ts})):
  match f:
    case Tuple{+rt, Tuple{+es, Tuple{+g, _}}}:
      +o = Lk.Linked.empty()
      +l = Tn.Turns.linked(Con{t, ts})
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts)), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : Started(Sp.Host.patches(_, ps), l)
      Se.at.start(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts), ps, e => K.ft(Started(ps, l), Equal.trans(Bool, True{}, Se.Same(o, l), False{}, Equal.sym(Bool, Se.Same(o, l), True{}, e), Se.none.same(l))))

# FACT: after any turns the host has the start
def start(+ts: Tn.Turns(), +t: Tn.Turn, +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts})) -> Started(Tn.Turns.pieces(Con{t, ts}, ps), Tn.Turns.linked(Con{t, ts})):
  match ts:
    case Nil{}:
      %pieces.is(t, ts, ps) : Started(_, Tn.Turns.linked(Con{t, ts}))
      start.fresh(deep, ed, t, ts, first(deep, ed, t, r), Tn.Turns.pieces(ts, ps))
    case Con{+u, +rest}:
      %pieces.is(t, ts, ps) : Started(_, Tn.Turns.linked(Con{t, ts}))
      {\{Inl: +k => (+o = Tn.Turns.linked(ts); +l = Tn.Turns.linked(Con{t, ts}); +g = {Fr.kept.goes(deep, t, ts, k) : T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(t), Tn.Turn.edits(t))}; %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, T.Cs(o, Tn.Turn.runtime(t), Tn.Turn.edits(t), deep), T.Hs(t, ts)), T.patches.of(deep, ed, t, ts, o, Tn.Turn.runtime(t), Tn.Turn.edits(t), g)) : Started(Sp.Host.patches(_, Tn.Turns.pieces(ts, ps)), l); Se.at.start(deep, o, l, T.Cs(o, Tn.Turn.runtime(t), Tn.Turn.edits(t), deep), T.Hs(t, ts), Tn.Turns.pieces(ts, ps), e => Equal.trans(A.Bs(), Sp.Host.at(Tn.Turns.pieces(ts, ps), 65, 0), Se.Start(o), Se.Start(l), start(rest, u, ps, deep, ed, Gd.right.before(t, ts, r)), Se.start.same(o, l, e)))); \{Inr: m => start.fresh(deep, ed, t, ts, Fr.fresh.made(deep, t, ts, m), Tn.Turns.pieces(ts, ps)); \{}}} : @d2: T.Case(deep, t, ts) -> Started(Sp.Host.patches(Tn.Turn.patches(t, ts), Tn.Turns.pieces(ts, ps)), Tn.Turns.linked(Con{t, ts}))}(T.cases(deep, ed, t, ts))
