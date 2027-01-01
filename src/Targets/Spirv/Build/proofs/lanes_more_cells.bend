# Roomy.law: the cells of the state after Show
# ============================================
# The turn of ./lanes_shows_turn.bend gives the memory k that the lane sees in its call. Where nobody looks, k and the memory m0 of the state may differ. So the cells after the turn take the words of k at the places of the lane, and all others of m0 (Mem).
#   step    LEMMA: these cells follow those of the state as a turn asks it (Cells.step of ./lanes_rest.bend)
#   start   LEMMA: the task of the lane goes on in them
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_ground.bend as E
import ./lanes_watch.bend as Wa
import ./lanes_shows_next.bend as Nx
import ./lanes_shows_spans.bend as Sp
import ./lanes_shows_cells.bend as Ce
import ./lanes_next_call.bend as Nc
import ./lanes_enter_step.bend as Es
import ./lanes_records_stay.bend as Rs
import ./lanes_lane_call.bend as Lc
import ./lanes_mixed.bend as Mx
import ./lanes_rest.bend as Re
import ./lanes_rest_told_only.bend as To
import ./lanes_rest_cells_told.bend as Ct
import ./lanes_rest_past.bend as Pa

def Lanes() -> Data:
  List<&2, S.Lane>

# The words of k at the places of the lane l
def Mem(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +k: H.Mem(), +m0: H.Mem()) -> H.Mem():
  Mx.Mix(Re.Own.spans(ss, l, y), k, m0)

# A part of some places
# ---------------------
def words(n: Nat, +a: Nat, +m: H.Mem(), +k: H.Mem(), +j: Nat, +x: Nat, +h: {Hp.Mem.words(j, k, x) == Hp.Mem.words(j, m, x) : H.Mem()}, +l: Gc.Le(x, a), +r: Gc.Le(Nat.add(n, a), Nat.add(j, x))) -> {Hp.Mem.words(n, k, a) == Hp.Mem.words(n, m, a) : H.Mem()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nt.Wd, Nt.Mem.get(k, a), Nt.Mem.get(m, a), E.point(j, m, k, x, a, h, l, K.le.trans(1n+a, 1n+Nat.add(p, a), Nat.add(j, x), K.le.right(p, a), r))) : {Con{_, Hp.Mem.words(p, k, 1n+a)} == Con{Nt.Mem.get(m, a), Hp.Mem.words(p, m, 1n+a)} : H.Mem()}
      %Equal.sym(H.Mem(), Hp.Mem.words(p, k, 1n+a), Hp.Mem.words(p, m, 1n+a), words(p, 1n+a, m, k, j, x, h, K.le.trans(x, a, 1n+a, l, K.le.right(1n, a)), (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Gc.Le(_, Nat.add(j, x)); r))) : {Con{Nt.Mem.get(m, a), _} == Con{Nt.Mem.get(m, a), Hp.Mem.words(p, m, 1n+a)} : H.Mem()}
      {==}

def one(qs: H.Spots(), +a: Nat, +n: Nat, +m: H.Mem(), +k: H.Mem(), i: S.In(qs, a, n), h: N.Stay(qs, k, m)) -> {Hp.Mem.words(n, k, a) == Hp.Mem.words(n, m, a) : H.Mem()}:
  match qs i h:
    case Nil{} e _:
      match e:
    case Con{Gc.Spot{+x, +j}, _} Inl{Tuple{+l, +r}} Tuple{+e, _}:
      words(n, a, m, k, j, x, e, l, r)
    case Con{Gc.Spot{_, _}, rest} Inr{t} Tuple{_, g}:
      one(rest, a, n, m, k, t, g)

def part(ps: H.Spots(), +qs: H.Spots(), +m: H.Mem(), +k: H.Mem(), c: P.Cover(ps, qs), +h: N.Stay(qs, k, m)) -> N.Stay(ps, k, m):
  match ps c:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{i, t}:
      (one(qs, a, n, m, k, i, h), part(rest, qs, m, k, t, h))

# The places of the lane
# ----------------------
def news(js: H.Spots(), +qs: H.Spots(), n: Sp.Some(js), c: P.Cover(js, qs)) -> Re.Shown.new(js, qs):
  match js n c:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{a, b} Tuple{i, t}:
      ((a, i), news(rest, qs, b, t))

def room.of(+y: Rt.Layout, s: S.Space) -> {Re.Places.rest(Ap.app(S.Space.spans(y, s), Nil{})) == Wa.Room(y, s) : H.Spots()}:
  match s:
    case S.Space{_, _, _, _, _, _}:
      {==}

def room(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +s: S.Space, +of: Ap.Of(ss, l, s)) -> {Re.New.places(ss, l, y, Nil{}) == Wa.Room(y, s) : H.Spots()}:
  %Equal.sym(H.Spots(), Re.Own.spans(ss, l, y), Ap.app(S.Space.spans(y, s), Nil{}), Es.own(ss, y, l, s, of)) : {Ap.app(Re.Places.rest(_), Nil{}) == Wa.Room(y, s) : H.Spots()}
  Equal.trans(H.Spots(), Ap.app(Re.Places.rest(Ap.app(S.Space.spans(y, s), Nil{})), Nil{}), Re.Places.rest(Ap.app(S.Space.spans(y, s), Nil{})), Wa.Room(y, s), To.nil.app(Re.Places.rest(Ap.app(S.Space.spans(y, s), Nil{}))), room.of(y, s))

def had.right(xs: H.Spots(), +ps: H.Spots(), +qs: H.Spots(), h: Re.All.had(ps, qs)) -> Re.All.had(ps, Ap.app(xs, qs)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      Es.more(ps, Ap.app(rest, qs), x, had.right(rest, ps, qs, h))

# what the lane writes is in its places
def wrote(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +k: H.Mem(), +m0: H.Mem()) -> S.Wrote(m0, Mem(y, ss, l, k, m0), List.append(&2, Gc.Spot, Re.Own.spans(ss, l, y), Nil{})):
  Es.wrote.wide(m0, Mem(y, ss, l, k, m0), Nil{}, Re.Own.spans(ss, l, y), Nil{}, (Mx.Copies(Re.Own.spans(ss, l, y), k), ({==}, Mx.in.copies(Re.Own.spans(ss, l, y), k))))

# LEMMA. k: any memory; js: the cells that the lane shows, ns: its new notes
def step(+y: Rt.Layout, +l: Nat, +m0: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +js: H.Spots(), +ns: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +le: Gc.Le(1n+l, 64n), +of: Ap.Of(ss, l, s), h: S.Cells.fine(y, S.Cells{m0, shown, notes, ss}), h2: S.Cells.fine(y, S.Cells{k, Ap.app(js, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, s2)}),
  n1: Sp.Some(js), n2: Sp.Some(ns), c1: P.Cover(js, Wa.Room(y, s)), c2: P.Cover(ns, Wa.Room(y, s)), +or: Es.Order(y, s2), +od: N.Spaces.order(ss, y), +fw: N.Spaces.few(ss)) ->
  Re.Cells.step(y, l, Nil{}, Nil{}, S.Cells{m0, shown, notes, ss}, S.Cells{Mem(y, ss, l, k, m0), Ap.app(js, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, s2)}):
  +np = Equal.sym(H.Spots(), Re.New.places(ss, l, y, Nil{}), Wa.Room(y, s), room(y, ss, l, s, of))
  ((h, h2), (((js, ({==}, (%np : Re.Shown.new(js, _); news(js, Wa.Room(y, s), n1, c1)))), Equal.sym(Lanes(), P.Lanes.less(P.Lanes.put(ss, l, s2), l), P.Lanes.less(ss, l), Es.put.less(ss, l, s2))),
    ((((ns, (notes, ({==}, ((%np : Re.Shown.new(ns, _); news(ns, Wa.Room(y, s), n2, c2)), To.had.self(notes))))),
      (%Equal.sym(H.Spots(), List.append(&2, Gc.Spot, Ap.app(ns, notes), Nil{}), Ap.app(ns, notes), To.nil.app(Ap.app(ns, notes))) : Re.All.had(notes, _); had.right(ns, notes, notes, To.had.self(notes)))), (Unit{}, Unit{})), ((Es.put.order(ss, y, l, s2, or, od), Es.put.few(ss, l, s2, le, fw)), wrote(y, ss, l, k, m0)))))

# The task
# --------
def turn(ps: H.Spots(), +a: H.Mem(), +b: H.Mem(), h: N.Stay(ps, a, b)) -> N.Stay(ps, b, a):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, +n}, rest} Tuple{e, t}:
      (Equal.sym(H.Mem(), Hp.Mem.words(n, a, x), Hp.Mem.words(n, b, x), e), turn(rest, a, b, t))

def room.in(+y: Rt.Layout, s: S.Space) -> P.Cover(Wa.Room(y, s), Ap.app(S.Space.spans(y, s), Nil{})):
  match s:
    case S.Space{+start, +lim, _, +old, +r, _}:
      (Inr{Inl{(K.le.refl(start), K.le.refl(Nat.add(Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start), start)))}}, (Inr{Inr{Inl{(K.le.refl(old), K.le.refl(Nat.add(Nat.sub(Gc.Regs.end(r), old), old)))}}}, Unit{}))

# what the lane shows is as in k
def mine(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +s: S.Space, +k: H.Mem(), +m0: H.Mem(), +js: H.Spots(), +of: Ap.Of(ss, l, s), c: P.Cover(js, Wa.Room(y, s))) -> N.Stay(js, Mem(y, ss, l, k, m0), k):
  part(js, Wa.Room(y, s), k, Mem(y, ss, l, k, m0), c, part(Wa.Room(y, s), Re.Own.spans(ss, l, y), k, Mem(y, ss, l, k, m0), (%Equal.sym(H.Spots(), Re.Own.spans(ss, l, y), Ap.app(S.Space.spans(y, s), Nil{}), Es.own(ss, y, l, s, of)) : P.Cover(Wa.Room(y, s), _); room.in(y, s)), Mx.stay(Re.Own.spans(ss, l, y), k)(m0)))

# what is apart from the places of the lane is as in k, when it is so in m0
def others(+ps: H.Spots(), +y: Rt.Layout, +ss: Lanes(), +l: Nat, +k: H.Mem(), +m0: H.Mem(), +a: Ap.Apart(ps, Re.Own.spans(ss, l, y)), +w: N.Stay(ps, k, m0)) -> N.Stay(ps, Mem(y, ss, l, k, m0), k):
  Nx.stay.trans(ps, Mem(y, ss, l, k, m0), m0, k, Nx.stay.of(ps, m0, Mem(y, ss, l, k, m0), Ap.puts.spots(ps, Mx.Copies(Re.Own.spans(ss, l, y), k), m0, Re.Own.spans(ss, l, y), a, Mx.in.copies(Re.Own.spans(ss, l, y), k))), turn(ps, k, m0, w))

def Same(+y: Rt.Layout, +ss: Lanes(), +l: Nat, +k: H.Mem(), +m0: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots()) -> Data:
  Gc.And(N.Stay([Se.Bottom()], Mem(y, ss, l, k, m0), k), Gc.And(N.Stay(shown2, Mem(y, ss, l, k, m0), k), N.Stay(notes2, Mem(y, ss, l, k, m0), k)))

def same(+y: Rt.Layout, +l: Nat, +m0: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +js: H.Spots(), +ns: H.Spots(), +ss: Lanes(), +s: S.Space, +of: Ap.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m0, shown, notes, ss}), c1: P.Cover(js, Wa.Room(y, s)), c2: P.Cover(ns, Wa.Room(y, s)), w1: N.Stay(Con{Se.Bottom(), shown}, k, m0), w2: N.Stay(notes, k, m0)) ->
  Same(y, ss, l, k, m0, Ap.app(js, shown), Ap.app(ns, notes)):
  (wb, ws) = w1
  +all = S.Spaces.spans(ss, y)
  +os = Re.Own.spans(ss, l, y)
  +r = {Ap.are.app(shown, Ap.app(notes, all), Ap.places.are(y, m0, shown, notes, ss, fine)) : Gc.And(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)))}
  +r2 = {L.fst(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)), r) : S.Yes(S.Spots.are_apart(Ap.app(notes, all)))}
  +q = {Ap.are.app(notes, all, r2) : Gc.And(S.Yes(S.Spots.are_apart(all)), Ap.Apart(notes, all))}
  +a = {Ct.only.apart(ss, shown, y, l, L.snd(Ap.Apart(shown, notes), Ap.Apart(shown, all), Ap.apart.right(shown, notes, all, L.snd(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)), r)))) : Ap.Apart(shown, os)}
  +b = {Ct.only.apart(ss, notes, y, l, L.snd(S.Yes(S.Spots.are_apart(all)), Ap.Apart(notes, all), q)) : Ap.Apart(notes, os)}
  +l0 = {Ap.apart.app(shown, Ap.app(notes, all), 0n, 4n, Ap.places.low(y, m0, shown, notes, ss, fine)) : Gc.And(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, all), 0n, 4n))}
  +l1 = {Ap.apart.app(notes, all, 0n, 4n, L.snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, all), 0n, 4n), l0)) : Gc.And(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n))}
  +lw = {Ap.one.within(0n, 4n, 4n, 2n, 2n, all, {==}, {==}, {==}, L.snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), l1)) : Hp.Spots.apart(all, 2n, 2n)}
  +lo = {Ct.only.apart(ss, [Se.Bottom()], y, l, (lw, Unit{})) : Ap.Apart([Se.Bottom()], os)}
  (others([Se.Bottom()], y, ss, l, k, m0, lo, (wb, Unit{})), (Nx.stay.app(js, shown, Mem(y, ss, l, k, m0), k, mine(y, ss, l, s, k, m0, js, of, c1), others(shown, y, ss, l, k, m0, a, ws)), Nx.stay.app(ns, notes, Mem(y, ss, l, k, m0), k, mine(y, ss, l, s, k, m0, ns, of, c2), others(notes, y, ss, l, k, m0, b, w2))))

def at.start(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +k: H.Mem(), +k2: H.Mem(), +sh: H.Spots(), +ns: H.Spots(), +ss: Lanes(), +s: S.Space, +w: Nt.Wd, +x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, +sm: Hp.Spots.same(Con{Se.Bottom(), sh}, k2, k),
  h: Nc.At.start(g, l, own, e, es, xs, S.Cells{k, sh, ns, ss}, s, k, sh, w, x, u, v)) -> Nc.At.start(g, l, own, e, es, xs, S.Cells{k2, sh, ns, ss}, s, k, sh, w, x, u, v):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{Tuple{Tuple{c, _}, cp}, d}}}:
      (a, (b, (((c, sm), cp), d)))

def start.of(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +y: Rt.Layout, +ss0: Lanes(), +m0: H.Mem(), +k: H.Mem(), +sh: H.Spots(), +ns: H.Spots(), +ss: Lanes(), +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, o: Same(y, ss0, l, k, m0, sh, ns),
  h: Nc.Task.now(g, ep, said, S.Cells{k, sh, ns, ss}, bs, l, own, e, es)) -> Lc.Start.now(g, ep, said, S.Cells{Mem(y, ss0, l, k, m0), sh, ns, ss}, bs, l, own, e, es):
  ((+b1, _), (+a, +n)) = o
  (+re, (+v, (vo, (ek, (ow, (+s, (sp, (+xs, (+w, (+x, (+u, at))))))))))) = h
  +k2 = Mem(y, ss0, l, k, m0)
  +b2 = {Equal.sym(H.Mem(), Hp.Mem.words(2n, k2, 2n), Hp.Mem.words(2n, k, 2n), b1) : {Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, k2, 2n) : H.Mem()}}
  +ka = {turn(sh, k2, k, a) : N.Stay(sh, k, k2)}
  +kn = {turn(ns, k2, k, n) : N.Stay(ns, k, k2)}
  (Rs.all(es, sh, ns, ss, ss, k2, k, (b1, (a, n)), re),
    (v, (vo, (ek, (ow, (s, (sp, (k, ((b2, Nx.stay.app(sh, ns, k, k2, ka, kn)), (xs, (w, (x, (u, at.start(g, l, own, e, es, xs, k, k2, sh, ns, ss, s, w, x, u, v, (b2, Rs.same(sh, k, k2, ka)), at))))))))))))))

# LEMMA. o: of same
def start(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +y: Rt.Layout, +l: Nat, +m0: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +js: H.Spots(), +ns: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +bs: Mm.Buffers, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>,
  +of: Ap.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m0, shown, notes, ss}), c1: P.Cover(js, Wa.Room(y, s)), c2: P.Cover(ns, Wa.Room(y, s)), w1: N.Stay(Con{Se.Bottom(), shown}, k, m0), w2: N.Stay(notes, k, m0),
  h: Nc.Task.now(g, ep, said, S.Cells{k, Ap.app(js, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, s2)}, bs, l, own, e, es)) -> Lc.Start.now(g, ep, said, S.Cells{Mem(y, ss, l, k, m0), Ap.app(js, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, s2)}, bs, l, own, e, es):
  start.of(g, ep, said, y, ss, m0, k, Ap.app(js, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, s2), bs, l, own, e, es, same(y, l, m0, k, shown, notes, js, ns, ss, s, of, fine, c1, c2, w1, w2), h)
