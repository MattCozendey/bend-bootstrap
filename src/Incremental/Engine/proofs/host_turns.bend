# The host: after any turns
# =========================
#
# After any turns that are right the host has each part of the program (part), a filler at
# each free number (free), and each function (fn). A turn either sends it, or the program
# before had it, and then so had the host.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/Wasm/Link/proofs/num_edit.bend as E
import ../../../Targets/Wasm/Link/proofs/num_mem.bend as Me
import ../../../Targets/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Targets/Wasm/Link/proofs/num_first.bend as Fi
import ../../../Targets/Wasm/Link/proofs/num_whole.bend as W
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
import ../../../Targets/shared/backend.bend as Be
import ../../../Shared/proofs/nums.bend as Nms
import ../../../Targets/shared/proofs/turns.bend as Tu

# One part for a place
# --------------------

def le.double(+n: Nat) -> {Nat.is_le(n, Nat.double(n)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.double(n), Nat.add(n, n), Q.twice(n)) : {Nat.is_le(n, _) == True{} : Bool}
  K.le.add(n, n)

def fits.two(+n: Nat, h: {Nu.fits(Nms.n21(), n) == True{} : Bool}) -> {Nu.fits(Nms.n32(), 2n+n) == True{} : Bool}:
  +m = Q.bit(True{}, n)
  Nu.fits.more(Nms.n23(), 9n, 2n+n, Nu.fits.le(Nms.n23(), 2n+n, Q.bit(True{}, m), K.le.succ(n, Nat.double(Nat.double(n)), K.le.trans(n, Nat.double(n), Nat.double(Nat.double(n)), le.double(n), le.double(Nat.double(n)))), Q.fits.bit(True{}, m, Nms.n22(), Q.fits.bit(True{}, n, Nms.n21(), h))))

def len.fits(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(Ob.Obj), +ok: Gd.Good(deep, l, rt, g)) -> {Nu.fits(Nms.n32(), Pc.Len(W.All(deep, l))) == True{} : Bool}:
  %Equal.sym(Nat, Pc.Len(W.All(deep, l)), 2n+W.Wide(l), Pc.all.len(deep, l, Gd.g.deep(deep, l, rt, g, ok), Gd.g.good(deep, l, rt, g, ok), Gd.g.few(deep, l, rt, g, ok))) : {Nu.fits(Nms.n32(), _) == True{} : Bool}
  fits.two(W.Wide(l), Fi.fits.width(l, Gd.g.fits(deep, l, rt, g, ok)))

def places(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(Ob.Obj), +ok: Gd.Good(deep, l, rt, g)) -> J.Places(W.All(deep, l), 0n):
  Pc.all.places(deep, l, Gd.g.deep(deep, l, rt, g, ok), Gd.g.good(deep, l, rt, g, ok), Gd.g.few(deep, l, rt, g, ok))

def uniq(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +g: G.Reg(Ob.Obj), +ok: Gd.Good(deep, l, rt, g), +q: Lk.Part, i: L.In(W.All(deep, l), q)) -> S.Uniq(W.All(deep, l), q):
  Pc.uniq(W.All(deep, l), q, i, places(deep, l, rt, g, ok), len.fits(deep, l, rt, g, ok))

# the pieces after one turn more
def pieces.is(+t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +ps: A.Pieces()) -> {Sp.Host.patches(Tn.Turn.patches(t, ts), Tn.Turns.pieces(ts, ps)) == Tn.Turns.pieces(Con{t, ts}, ps) : A.Pieces()}:
  {==}

# From nothing
# ------------

def none.old(+deep: Nat, +l: Lk.Linked) -> An.Old(deep, Lk.Linked.empty(), l, Nil{}, Nil{}):
  (St.none.first(l, St.Olds(deep, Lk.Linked.empty(), l, Nil{}, Nil{})), St.none.over(l, Nil{}))

def none.in(-G: Type, +deep: Nat, +l: Lk.Linked, +p: Lk.Part, i: L.In(St.Olds(deep, Lk.Linked.empty(), l, Nil{}, Nil{}), p)) -> G:
  K.ff(G, (%St.none.olds(deep, l) : L.In(_, p); i))

def none.was(-G: Type, +deep: Nat, +l: Lk.Linked, +q: Lk.Part, w: S.Was(St.Olds(deep, Lk.Linked.empty(), l, Nil{}, Nil{}), q)) -> G:
  match w:
    case Tuple{+p, Tuple{i, _}}:
      none.in(G, deep, l, p, i)

def none.free(-G: Type, +deep: Nat, +l: Lk.Linked, +x: U32, w: S.WasFree(St.Olds(deep, Lk.Linked.empty(), l, Nil{}, Nil{}), x)) -> G:
  match w:
    case Tuple{+p, Tuple{i, _}}:
      none.in(G, deep, l, p, i)

def none.code(h: Nt.Home) -> {Fn.Code.bodies(Lk.Home.code(h, Lk.Linked.empty())) == Nil{} : Fn.Bodies()}:
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{Nt.Side.call{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _}:
      {==}

def none.stays(-G: Type, +l: Lk.Linked, +h: Nt.Home, +u: Nat, +b: Ob.Body, w: An.Stays(l, Lk.Linked.empty(), h, u, b)) -> G:
  match w:
    case Tuple{+c, Tuple{e, _}}:
      K.none.some(Ob.Body, G, c, Equal.trans(Maybe<&2, Ob.Body>, None{}, Fn.At(Nil{}, u), Some{c}, Equal.sym(Maybe<&2, Ob.Body>, Fn.At(Nil{}, u), None{}, Fn.at.nil(u)),
        (%none.code(h) : {Fn.At(_, u) == Some{c} : Maybe<&2, Ob.Body>}; e)))

def part.fresh(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), f: Fr.Fresh(deep, t, ts), +ps: A.Pieces(), +q: Lk.Part, +i: L.In(W.All(deep, Tn.Turns.linked(Con{t, ts})), q)) -> J.Part.is(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts}))):
  match f:
    case Tuple{+rt, Tuple{+es, Tuple{+g, _}}}:
      +o = Lk.Linked.empty()
      +l = Tn.Turns.linked(Con{t, ts})
      +cs = T.Cs(o, rt, es, deep)
      +hs = T.Hs(t, ts)
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : J.Part.is(Sp.Host.patches(_, ps), q, Lk.Linked.naming(l))
      An.part(deep, o, l, cs, hs, ps, Nil{}, Nil{}, T.changed.of(deep, t, ts, o, rt, es, g), none.old(deep, l), q, i, uniq(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Gd.good.of(t, ts, deep, ed, r), q, i), y => w => none.was(J.Part.is(Se.After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l)), deep, l, q, w))

# what the homes that go out say of a free number
def gives.free(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +x: U32, +z: M.FreeIn(W.All(deep, Tn.Turns.linked(Con{t, ts})), x)) -> Fn.Homes.give(Con{Nt.Home.rt{}, T.Hs(t, ts)}, Tn.Turns.linked(Con{t, ts}), x, S.Filler()):
  Sl.key.gives(Con{Nt.Home.rt{}, T.Hs(t, ts)}, t, ts, deep, ed, r, x, S.Filler(), Inl{z})

def free.fresh(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), f: Fr.Fresh(deep, t, ts), +ps: A.Pieces(), +x: U32, +z: M.FreeIn(W.All(deep, Tn.Turns.linked(Con{t, ts})), x)) -> An.Filled(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), x):
  match f:
    case Tuple{+rt, Tuple{+es, Tuple{+g, _}}}:
      +o = Lk.Linked.empty()
      +l = Tn.Turns.linked(Con{t, ts})
      +cs = T.Cs(o, rt, es, deep)
      +hs = T.Hs(t, ts)
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : An.Filled(Sp.Host.patches(_, ps), x)
      An.free(deep, o, l, cs, hs, ps, Nil{}, Nil{}, T.changed.of(deep, t, ts, o, rt, es, g), none.old(deep, l), x, z, gives.free(deep, ed, t, ts, r, x, z), w => none.free(An.Filled(ps, x), deep, l, x, w))

# and of the number of a function
def gives.fn(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +u: Nat, +b: Ob.Body, +i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> Fn.Homes.give(Con{Nt.Home.rt{}, T.Hs(t, ts)}, Tn.Turns.linked(Con{t, ts}), Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u), Fn.Bytes(Tn.Turns.linked(Con{t, ts}), h, b)):
  Sl.key.gives(Con{Nt.Home.rt{}, T.Hs(t, ts)}, t, ts, deep, ed, r, Fn.Num(Tn.Turns.linked(Con{t, ts}), h, u), Fn.Bytes(Tn.Turns.linked(Con{t, ts}), h, b), Inr{(h, (u, (b, (i, ({==}, {==})))))})

# a home with a function goes out
def goes.of(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +g: T.Goes(deep, t, ts, Lk.Linked.empty(), rt, es), f: Tu.Fair(Ob.Obj, es, Nil{}), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +b: Ob.Body, m: Gd.Mem(Hm.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(Tn.Turns.linked(Con{t, ts}))), Tn.Turns.linked(Con{t, ts}), u, b)) -> Fn.Mem(T.Hs(t, ts), Nt.Home.def{s, k}):
  match m:
    case Tuple{+o, Tuple{e, _}}:
      Fr.step.goes(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), rt, es, deep, Tn.Turn.users(Ob.Obj, Ob.Obj, t), Tn.Turn.odd(t), g, f, Nt.Home.def{s, k}, {==}, o, (%Equal.sym(Lk.Linked, Lk.Step.linked(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))), Tn.Turns.linked(Con{t, ts}), T.now.is(t, ts)) : {Me.Its(Lk.Linked.members(_), Nt.Home.def{s, k}) == Some{o} : Maybe<&2, Ob.Obj>}; e))

def goes.all(h: Nt.Home, +deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, +g: T.Goes(deep, t, ts, Lk.Linked.empty(), rt, es), f: Tu.Fair(Ob.Obj, es, Nil{}), +u: Nat, +b: Ob.Body, i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> Fn.Mem(Con{Nt.Home.rt{}, T.Hs(t, ts)}, h):
  match h:
    case Nt.Home.rt{}:
      Inl{{==}}
    case Nt.Home.def{+s, +k}:
      Inr{goes.of(deep, t, ts, rt, es, g, f, s, k, u, b, Gd.member(Hm.Homes.get(Lk.Member, Nt.Home.def{s, k}, Lk.Linked.members(Tn.Turns.linked(Con{t, ts}))), Tn.Turns.linked(Con{t, ts}), u, b, i))}

def fn.fresh(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), f: Fr.Fresh(deep, t, ts), +ps: A.Pieces(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> An.There(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), Tn.Turns.linked(Con{t, ts}), h, u, b):
  match f:
    case Tuple{+rt, Tuple{+es, Tuple{+g, fe}}}:
      +o = Lk.Linked.empty()
      +l = Tn.Turns.linked(Con{t, ts})
      +cs = T.Cs(o, rt, es, deep)
      +hs = T.Hs(t, ts)
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : An.There(Sp.Host.patches(_, ps), l, h, u, b)
      An.fn(deep, o, l, cs, hs, ps, Nil{}, Nil{}, T.changed.of(deep, t, ts, o, rt, es, g), none.old(deep, l), h, u, b, i, Sl.not.free(t, ts, deep, ed, r, h, u, b, i), gives.fn(deep, ed, t, ts, r, h, u, b, i), w => none.stays(An.There(ps, l, h, u, b), l, h, u, b, w), Inl{goes.all(h, deep, t, ts, rt, es, g, fe, u, b, i)})

# From the program before
# -----------------------

def now.on(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +o: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, g: T.Goes(deep, t, ts, o, rt, es)) -> {Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)) == Tn.Turns.linked(Con{t, ts}) : Lk.Linked}:
  %T.now.is(t, ts) : {Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)) == _ : Lk.Linked}
  Equal.sym(Lk.Linked, Lk.Step.linked(Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))), Lk.Step.linked(Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep)), Equal.cong(Lk.Step, Lk.Linked, s => Lk.Step.linked(s), Lk.Linked.step(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Lk.Step.on(o, Lk.Linked.edited(o, rt, es), es, deep), g))

def kept.starts(-deep: Nat, -t: Tn.Turn(Ob.Obj, Ob.Obj), -ts: Tn.Turns(Ob.Obj, Ob.Obj), k: T.Kept(deep, t, ts)) -> {Mk.Starts(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)) == True{} : Bool}:
  (a, _) = k
  a

def kept.room(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +k: T.Kept(deep, t, ts)) -> Kp.Room(Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts})):
  %now.on(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Fr.kept.goes(deep, t, ts, k)) : Kp.Room(Tn.Turns.linked(ts), _)
  Kp.room(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep, kept.starts(deep, t, ts, k))

def kept.keeps(-deep: Nat, -t: Tn.Turn(Ob.Obj, Ob.Obj), -ts: Tn.Turns(Ob.Obj, Ob.Obj), k: T.Kept(deep, t, ts)) -> {Lk.Step.keeps(Lk.Step.on(Tn.Turns.linked(ts), Lk.Linked.edited(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t)), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)) == True{} : Bool}:
  (_, w) = k
  (a, _) = w
  a

def kept.names(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +k: T.Kept(deep, t, ts)) -> Kp.Keeps(Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts})):
  %now.on(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Fr.kept.goes(deep, t, ts, k)) : Kp.Keeps(Tn.Turns.linked(ts), _)
  Kp.keeps.of(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep, kept.keeps(deep, t, ts, k))

# the old parts are those of the program before
def kept.olds(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +k: T.Kept(deep, t, ts), +rt0: Ob.Obj, +g0: G.Reg(Ob.Obj), +ok: Gd.Good(deep, Tn.Turns.linked(ts), rt0, g0)) -> {St.Olds(deep, Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts}), Kp.Firsts(Tn.Turns.linked(ts)), Kp.Overs(Tn.Turns.linked(ts))) == W.All(deep, Tn.Turns.linked(ts)) : L.Parts()}:
  Kp.olds.all(deep, Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts}), Gd.g.good(deep, Tn.Turns.linked(ts), rt0, g0, ok), kept.room(deep, t, ts, k))

def part.was(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +k: T.Kept(deep, t, ts), +rt0: Ob.Obj, +g0: G.Reg(Ob.Obj), +ok: Gd.Good(deep, Tn.Turns.linked(ts), rt0, g0), +ps: A.Pieces(), +q: Lk.Part, +i: L.In(W.All(deep, Tn.Turns.linked(Con{t, ts})), q),
  ih: @+p: Lk.Part -> L.In(W.All(deep, Tn.Turns.linked(ts)), p) -> J.Part.is(ps, p, Lk.Linked.naming(Tn.Turns.linked(ts))), y: A.Only(St.Low(deep, Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts}), T.Cs(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep), T.Hs(t, ts)), q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts}))), w: S.Was(St.Olds(deep, Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts}), Kp.Firsts(Tn.Turns.linked(ts)), Kp.Overs(Tn.Turns.linked(ts))), q)) ->
  J.Part.is(Se.After(deep, Tn.Turns.linked(ts), Tn.Turns.linked(Con{t, ts}), T.Cs(Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep), T.Hs(t, ts), ps), q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts}))):
  match w:
    case Tuple{+p, Tuple{j, +a}}:
      +o = Tn.Turns.linked(ts)
      +l = Tn.Turns.linked(Con{t, ts})
      +j2 = {(%kept.olds(deep, t, ts, k, rt0, g0, ok) : L.In(_, p); j) : L.In(W.All(deep, o), p)}
      Se.part.kept(deep, o, l, T.Cs(o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep), T.Hs(t, ts), ps, p, q, Lk.Linked.naming(o), y, a, Kp.names(deep, o, l, Gd.g.good(deep, o, rt0, g0, ok), Gd.good.owned(deep, o, rt0, g0, ok), Gd.good.owned(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Gd.good.of(t, ts, deep, ed, r)), p, q, j2, i, kept.names(deep, t, ts, k)), ih(p, j2))

def part.kept(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +k: T.Kept(deep, t, ts), +rt0: Ob.Obj, +g0: G.Reg(Ob.Obj), +ok: Gd.Good(deep, Tn.Turns.linked(ts), rt0, g0), +ps: A.Pieces(), +q: Lk.Part, +i: L.In(W.All(deep, Tn.Turns.linked(Con{t, ts})), q),
  ih: @+p: Lk.Part -> L.In(W.All(deep, Tn.Turns.linked(ts)), p) -> J.Part.is(ps, p, Lk.Linked.naming(Tn.Turns.linked(ts)))) -> J.Part.is(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts}))):
  +o = Tn.Turns.linked(ts)
  +l = Tn.Turns.linked(Con{t, ts})
  +cs = T.Cs(o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)
  +hs = T.Hs(t, ts)
  +g = {Fr.kept.goes(deep, t, ts, k) : T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))}
  %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), g)) : J.Part.is(Sp.Host.patches(_, ps), q, Lk.Linked.naming(l))
  An.part(deep, o, l, cs, hs, ps, Kp.Firsts(o), Kp.Overs(o), T.changed.of(deep, t, ts, o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), g), Kp.old(deep, o, l), q, i, uniq(deep, l, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{t, ts}), Gd.good.of(t, ts, deep, ed, r), q, i), y => w => part.was(deep, ed, t, ts, r, k, rt0, g0, ok, ps, q, i, ih, y, w))

def free.kept(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +k: T.Kept(deep, t, ts), +rt0: Ob.Obj, +g0: G.Reg(Ob.Obj), +ok: Gd.Good(deep, Tn.Turns.linked(ts), rt0, g0), +ps: A.Pieces(), +x: U32, +z: M.FreeIn(W.All(deep, Tn.Turns.linked(Con{t, ts})), x),
  ih: M.FreeIn(W.All(deep, Tn.Turns.linked(ts)), x) -> An.Filled(ps, x)) -> An.Filled(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), x):
  +o = Tn.Turns.linked(ts)
  +l = Tn.Turns.linked(Con{t, ts})
  +cs = T.Cs(o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)
  +hs = T.Hs(t, ts)
  +g = {Fr.kept.goes(deep, t, ts, k) : T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))}
  %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), g)) : An.Filled(Sp.Host.patches(_, ps), x)
  An.free(deep, o, l, cs, hs, ps, Kp.Firsts(o), Kp.Overs(o), T.changed.of(deep, t, ts, o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), g), Kp.old(deep, o, l), x, z, gives.free(deep, ed, t, ts, r, x, z), w => ih((%kept.olds(deep, t, ts, k, rt0, g0, ok) : S.WasFree(_, x); w)))

# the function that h had
def fn.was(+o: Lk.Linked, +l: Lk.Linked, +ps: A.Pieces(), +h: Nt.Home, +u: Nat, +b: Ob.Body, ih: @+c: Ob.Body -> Fn.Is(o, h, u, c) -> An.There(ps, o, h, u, c), w: An.Stays(l, o, h, u, b)) -> An.There(ps, l, h, u, b):
  match w:
    case Tuple{+c, Tuple{e, Tuple{en, eb}}}:
      %Equal.sym(U32, Fn.Num(l, h, u), Fn.Num(o, h, u), en) : {Sp.Host.at(ps, 70, _) == Fn.Bytes(l, h, b) : A.Bs()}
      Equal.trans(A.Bs(), Sp.Host.at(ps, 70, Fn.Num(o, h, u)), Fn.Bytes(o, h, c), Fn.Bytes(l, h, b), ih(c, e), Equal.sym(A.Bs(), Fn.Bytes(l, h, b), Fn.Bytes(o, h, c), eb))

def out.def(+l: Lk.Linked, +o: Lk.Linked, +hs: Fn.Homes(), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +b: Ob.Body, quiet: {En.Homes.are_in(hs, Nt.Home.def{s, k}) == False{} : Bool} -> An.Stays(l, o, Nt.Home.def{s, k}, u, b), m: Either<&2, &2, Fn.Mem(hs, Nt.Home.def{s, k}), {En.Homes.are_in(hs, Nt.Home.def{s, k}) == False{} : Bool}>) ->
  Either<&2, &2, Fn.Mem(Con{Nt.Home.rt{}, hs}, Nt.Home.def{s, k}), An.Stays(l, o, Nt.Home.def{s, k}, u, b)>:
  match m:
    case Inl{n}:
      Inl{Inr{n}}
    case Inr{e}:
      Inr{quiet(e)}

# h goes out, or it is a home that stays
def out.if(+l: Lk.Linked, +o: Lk.Linked, +hs: Fn.Homes(), h: Nt.Home, +u: Nat, +b: Ob.Body, quiet: @+s: Nt.Side -> @+k: List<&2, Word(8n)> -> @+e: {h == Nt.Home.def{s, k} : Nt.Home} -> {En.Homes.are_in(hs, Nt.Home.def{s, k}) == False{} : Bool} -> An.Stays(l, o, Nt.Home.def{s, k}, u, b)) -> Either<&2, &2, Fn.Mem(Con{Nt.Home.rt{}, hs}, h), An.Stays(l, o, h, u, b)>:
  match h:
    case Nt.Home.rt{}:
      Inl{Inl{{==}}}
    case Nt.Home.def{+s, +k}:
      out.def(l, o, hs, s, k, u, b, quiet(s, k, {==}), An.mem(hs, Nt.Home.def{s, k}))

def fn.kept(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +k: T.Kept(deep, t, ts), +ps: A.Pieces(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b),
  ih: @+c: Ob.Body -> Fn.Is(Tn.Turns.linked(ts), h, u, c) -> An.There(ps, Tn.Turns.linked(ts), h, u, c), d: Either<&2, &2, Fn.Mem(Con{Nt.Home.rt{}, T.Hs(t, ts)}, h), An.Stays(Tn.Turns.linked(Con{t, ts}), Tn.Turns.linked(ts), h, u, b)>) -> An.There(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), Tn.Turns.linked(Con{t, ts}), h, u, b):
  +o = Tn.Turns.linked(ts)
  +l = Tn.Turns.linked(Con{t, ts})
  +cs = T.Cs(o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep)
  +hs = T.Hs(t, ts)
  +g = {Fr.kept.goes(deep, t, ts, k) : T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))}
  %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, cs, hs), T.patches.of(deep, ed, t, ts, o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), g)) : An.There(Sp.Host.patches(_, ps), l, h, u, b)
  An.fn(deep, o, l, cs, hs, ps, Kp.Firsts(o), Kp.Overs(o), T.changed.of(deep, t, ts, o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), g), Kp.old(deep, o, l), h, u, b, i, Sl.not.free(t, ts, deep, ed, r, h, u, b, i), gives.fn(deep, ed, t, ts, r, h, u, b, i), w => fn.was(o, l, ps, h, u, b, ih, w), d)

# The turns
# ---------

def first.if(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), f: Tu.Fair(Ob.Obj, Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Nil{}), d: T.Case(deep, t, Nil{})) -> Fr.Fresh(deep, t, Nil{}):
  match d:
    case Inl{k}:
      Fr.fresh.first(deep, t, k, f)
    case Inr{m}:
      Fr.fresh.made(deep, t, Nil{}, m)

# the first turn starts from nothing
def first(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), r: Tn.Right(Con{t, Nil{}})) -> Fr.Fresh(deep, t, Nil{}):
  first.if(deep, t, Gd.right.fair(t, Nil{}, r), T.cases(deep, ed, t, Nil{}))

def part.case(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +rt0: Ob.Obj, +g0: G.Reg(Ob.Obj), +ok: Gd.Good(deep, Tn.Turns.linked(ts), rt0, g0), +ps: A.Pieces(), +q: Lk.Part, +i: L.In(W.All(deep, Tn.Turns.linked(Con{t, ts})), q),
  ih: @+p: Lk.Part -> L.In(W.All(deep, Tn.Turns.linked(ts)), p) -> J.Part.is(ps, p, Lk.Linked.naming(Tn.Turns.linked(ts))), d: T.Case(deep, t, ts)) -> J.Part.is(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts}))):
  match d:
    case Inl{+k}:
      part.kept(deep, ed, t, ts, r, k, rt0, g0, ok, ps, q, i, ih)
    case Inr{m}:
      part.fresh(deep, ed, t, ts, r, Fr.fresh.made(deep, t, ts, m), ps, q, i)

# FACT: after any turns the host has each part
def part(ts: Tn.Turns(Ob.Obj, Ob.Obj), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +q: Lk.Part, +i: L.In(W.All(deep, Tn.Turns.linked(Con{t, ts})), q)) -> J.Part.is(Tn.Turns.pieces(Con{t, ts}, ps), q, Lk.Linked.naming(Tn.Turns.linked(Con{t, ts}))):
  match ts:
    case Nil{}:
      %pieces.is(t, Nil{}, ps) : J.Part.is(_, q, Lk.Linked.naming(Tn.Turns.linked(Con{t, Nil{}})))
      part.fresh(deep, ed, t, Nil{}, r, first(deep, ed, t, r), Tn.Turns.pieces(Nil{}, ps), q, i)
    case Con{+u, +rest}:
      %pieces.is(t, Con{u, rest}, ps) : J.Part.is(_, q, Lk.Linked.naming(Tn.Turns.linked(Con{t, Con{u, rest}})))
      +b = Gd.right.before(t, Con{u, rest}, r)
      part.case(deep, ed, t, Con{u, rest}, r, Tn.Turn.runtime(Ob.Obj, Ob.Obj, u), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, rest}), Gd.good.of(u, rest, deep, ed, b), Tn.Turns.pieces(Con{u, rest}, ps), q, i, p => j => part(rest, u, ps, deep, ed, b, p, j), T.cases(deep, ed, t, Con{u, rest}))

def free.case(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +rt0: Ob.Obj, +g0: G.Reg(Ob.Obj), +ok: Gd.Good(deep, Tn.Turns.linked(ts), rt0, g0), +ps: A.Pieces(), +x: U32, +z: M.FreeIn(W.All(deep, Tn.Turns.linked(Con{t, ts})), x),
  ih: M.FreeIn(W.All(deep, Tn.Turns.linked(ts)), x) -> An.Filled(ps, x), d: T.Case(deep, t, ts)) -> An.Filled(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), x):
  match d:
    case Inl{+k}:
      free.kept(deep, ed, t, ts, r, k, rt0, g0, ok, ps, x, z, ih)
    case Inr{m}:
      free.fresh(deep, ed, t, ts, r, Fr.fresh.made(deep, t, ts, m), ps, x, z)

# FACT: and a filler at each free number
def free(ts: Tn.Turns(Ob.Obj, Ob.Obj), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +x: U32, +z: M.FreeIn(W.All(deep, Tn.Turns.linked(Con{t, ts})), x)) -> An.Filled(Tn.Turns.pieces(Con{t, ts}, ps), x):
  match ts:
    case Nil{}:
      %pieces.is(t, Nil{}, ps) : An.Filled(_, x)
      free.fresh(deep, ed, t, Nil{}, r, first(deep, ed, t, r), Tn.Turns.pieces(Nil{}, ps), x, z)
    case Con{+u, +rest}:
      %pieces.is(t, Con{u, rest}, ps) : An.Filled(_, x)
      +b = Gd.right.before(t, Con{u, rest}, r)
      free.case(deep, ed, t, Con{u, rest}, r, Tn.Turn.runtime(Ob.Obj, Ob.Obj, u), Tn.Turns.homes(Ob.Obj, Ob.Obj, Con{u, rest}), Gd.good.of(u, rest, deep, ed, b), Tn.Turns.pieces(Con{u, rest}, ps), x, z, w => free(rest, u, ps, deep, ed, b, x, w), T.cases(deep, ed, t, Con{u, rest}))

def fn.case(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +r: Tn.Right(Con{t, ts}), +ps: A.Pieces(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b), ih: @+c: Ob.Body -> Fn.Is(Tn.Turns.linked(ts), h, u, c) -> An.There(ps, Tn.Turns.linked(ts), h, u, c),
  out: @+k: T.Kept(deep, t, ts) -> Either<&2, &2, Fn.Mem(Con{Nt.Home.rt{}, T.Hs(t, ts)}, h), An.Stays(Tn.Turns.linked(Con{t, ts}), Tn.Turns.linked(ts), h, u, b)>, d: T.Case(deep, t, ts)) -> An.There(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), Tn.Turns.linked(Con{t, ts}), h, u, b):
  match d:
    case Inl{+k}:
      fn.kept(deep, ed, t, ts, r, k, ps, h, u, b, i, ih, out(k))
    case Inr{m}:
      fn.fresh(deep, ed, t, ts, r, Fr.fresh.made(deep, t, ts, m), ps, h, u, b, i)

# FACT: and each function
def fn(ts: Tn.Turns(Ob.Obj, Ob.Obj), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts}), +h: Nt.Home, +u: Nat, +b: Ob.Body, +i: Fn.Is(Tn.Turns.linked(Con{t, ts}), h, u, b)) -> An.There(Tn.Turns.pieces(Con{t, ts}, ps), Tn.Turns.linked(Con{t, ts}), h, u, b):
  match ts:
    case Nil{}:
      %pieces.is(t, Nil{}, ps) : An.There(_, Tn.Turns.linked(Con{t, Nil{}}), h, u, b)
      fn.fresh(deep, ed, t, Nil{}, r, first(deep, ed, t, r), Tn.Turns.pieces(Nil{}, ps), h, u, b, i)
    case Con{+v, +rest}:
      %pieces.is(t, Con{v, rest}, ps) : An.There(_, Tn.Turns.linked(Con{t, Con{v, rest}}), h, u, b)
      fn.case(deep, ed, t, Con{v, rest}, r, Tn.Turns.pieces(Con{v, rest}, ps), h, u, b, i, c => j => fn(rest, v, ps, deep, ed, Gd.right.before(t, Con{v, rest}, r), h, u, c, j), kept => out.if(Tn.Turns.linked(Con{t, Con{v, rest}}), Tn.Turns.linked(Con{v, rest}), T.Hs(t, Con{v, rest}), h, u, b, s => k => e => n => Qu.a_quiet_home_stays(t, v, rest, deep, ed, r, kept, s, k, u, b, (%e : Fn.Is(Tn.Turns.linked(Con{t, Con{v, rest}}), _, u, b); i), n)), T.cases(deep, ed, t, Con{v, rest}))

# The heads
# ---------

# the step of the turn t starts from some program
def Some.step(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> Data:
  Sigma<&2, &2, Lk.Linked, o => Sigma<&2, &2, Ob.Obj, rt => Sigma<&2, &2, List<&2, Be.Edit<Ob.Obj>>, es => T.Goes(deep, t, ts, o, rt, es)>>>

def some.step(+deep: Nat, +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), d: T.Case(deep, t, ts)) -> Some.step(deep, t, ts):
  match d:
    case Inl{k}:
      (Tn.Turns.linked(ts), (Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), (Tn.Turn.edits(Ob.Obj, Ob.Obj, t), Fr.kept.goes(deep, t, ts, k))))
    case Inr{Tuple{+m, g}}:
      (Lk.Linked.empty(), (Lk.Linked.runtime(m), (Mk.Again(m), g)))

# FACT: each turn sends the heads but for the start
def later(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +ps: A.Pieces(), +h: A.Head, e: {Se.Head.is_later(h) == True{} : Bool}, d: Some.step(deep, t, ts)) -> J.Head.is(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), h, Lk.Linked.total(Tn.Turns.linked(Con{t, ts})), Lk.Linked.size(Tn.Turns.linked(Con{t, ts})), Lk.Linked.alloc(Tn.Turns.linked(Con{t, ts})), Lk.Linked.funcs(Tn.Turns.linked(Con{t, ts}))):
  match d:
    case Tuple{+o, Tuple{+rt, Tuple{+es, +g}}}:
      +l = Tn.Turns.linked(Con{t, ts})
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts)), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : J.Head.is(Sp.Host.patches(_, ps), h, Lk.Linked.total(l), Lk.Linked.size(l), Lk.Linked.alloc(l), Lk.Linked.funcs(l))
      Se.at.later(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts), ps, h, e)

# FACT: and how many functions and parts there are
def count(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +ps: A.Pieces(), +fns: Bool, d: Some.step(deep, t, ts)) -> {Sp.Host.count(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), A.Count.kind(fns)) == Bool.pick(U32, fns, U32.from_nat(Lk.Linked.size(Tn.Turns.linked(Con{t, ts}))), U32.inc(U32.inc(Lk.Linked.width(Tn.Turns.linked(Con{t, ts}))))) : U32}:
  match d:
    case Tuple{+o, Tuple{+rt, Tuple{+es, +g}}}:
      +l = Tn.Turns.linked(Con{t, ts})
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts)), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : {Sp.Host.count(Sp.Host.patches(_, ps), A.Count.kind(fns)) == Bool.pick(U32, fns, U32.from_nat(Lk.Linked.size(l)), U32.inc(U32.inc(Lk.Linked.width(l)))) : U32}
      Se.at.count(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts), ps, fns)

def Started(+ps: A.Pieces(), +l: Lk.Linked) -> Data:
  {Sp.Host.at(ps, 65, 0) == Se.Start(l) : A.Bs()}

def start.fresh(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), f: Fr.Fresh(deep, t, ts), +ps: A.Pieces()) -> Started(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), Tn.Turns.linked(Con{t, ts})):
  match f:
    case Tuple{+rt, Tuple{+es, Tuple{+g, _}}}:
      +o = Lk.Linked.empty()
      +l = Tn.Turns.linked(Con{t, ts})
      %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts)), T.patches.of(deep, ed, t, ts, o, rt, es, g)) : Started(Sp.Host.patches(_, ps), l)
      Se.at.start(deep, o, l, T.Cs(o, rt, es, deep), T.Hs(t, ts), ps, e => K.ft(Started(ps, l), Equal.trans(Bool, True{}, Se.Same(o, l), False{}, Equal.sym(Bool, Se.Same(o, l), True{}, e), Se.none.same(l))))

def start.kept(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +k: T.Kept(deep, t, ts), +ps: A.Pieces(), ih: Started(ps, Tn.Turns.linked(ts))) -> Started(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), Tn.Turns.linked(Con{t, ts})):
  +o = Tn.Turns.linked(ts)
  +l = Tn.Turns.linked(Con{t, ts})
  +g = {Fr.kept.goes(deep, t, ts, k) : T.Goes(deep, t, ts, Tn.Turns.linked(ts), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t))}
  %Equal.sym(A.Patches(), Tn.Turn.patches(t, ts), St.Sent(deep, o, l, T.Cs(o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep), T.Hs(t, ts)), T.patches.of(deep, ed, t, ts, o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), g)) : Started(Sp.Host.patches(_, ps), l)
  Se.at.start(deep, o, l, T.Cs(o, Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), deep), T.Hs(t, ts), ps, e => Equal.trans(A.Bs(), Sp.Host.at(ps, 65, 0), Se.Start(o), Se.Start(l), ih, Se.start.same(o, l, e)))

def start.case(+deep: Nat, +ed: T.Is(deep), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ts: Tn.Turns(Ob.Obj, Ob.Obj), +ps: A.Pieces(), ih: Started(ps, Tn.Turns.linked(ts)), d: T.Case(deep, t, ts)) -> Started(Sp.Host.patches(Tn.Turn.patches(t, ts), ps), Tn.Turns.linked(Con{t, ts})):
  match d:
    case Inl{+k}:
      start.kept(deep, ed, t, ts, k, ps, ih)
    case Inr{m}:
      start.fresh(deep, ed, t, ts, Fr.fresh.made(deep, t, ts, m), ps)

# FACT: after any turns the host has the start
def start(ts: Tn.Turns(Ob.Obj, Ob.Obj), +t: Tn.Turn(Ob.Obj, Ob.Obj), +ps: A.Pieces(), +deep: Nat, +ed: T.Is(deep), +r: Tn.Right(Con{t, ts})) -> Started(Tn.Turns.pieces(Con{t, ts}, ps), Tn.Turns.linked(Con{t, ts})):
  match ts:
    case Nil{}:
      %pieces.is(t, Nil{}, ps) : Started(_, Tn.Turns.linked(Con{t, Nil{}}))
      start.fresh(deep, ed, t, Nil{}, first(deep, ed, t, r), Tn.Turns.pieces(Nil{}, ps))
    case Con{+u, +rest}:
      %pieces.is(t, Con{u, rest}, ps) : Started(_, Tn.Turns.linked(Con{t, Con{u, rest}}))
      start.case(deep, ed, t, Con{u, rest}, Tn.Turns.pieces(Con{u, rest}, ps), start(rest, u, ps, deep, ed, Gd.right.before(t, Con{u, rest}, r)), T.cases(deep, ed, t, Con{u, rest}))
