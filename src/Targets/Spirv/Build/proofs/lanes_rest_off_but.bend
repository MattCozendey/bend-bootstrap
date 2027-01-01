# The state "off" when a lane from 1 on has made its turn: all but the place where the program goes on
# =====================================================================================================
#
# For ./lanes_rest_off.bend. LEMMA buts: the cells, the tasks and records of others, their lanes, and what the first lane says to all.

import Base
import ./lanes_sole_rest.bend as Lr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_alone.bend as Alo
import ./lanes_rest_root.bend as Ro
import ./lanes_boots_act.bend as Ac
import ./lanes_pieces.bend as P
import ./lanes_rest_told.bend as Wo
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_due.bend as Du
import ./lanes_rest_first.bend as Fi
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_real.bend as Rl
import ./lanes_rest_cells_told.bend as Td
import ./lanes_rest_tasks_law.bend as Tw
import ./lanes_rest_walk.bend as Wk
import ./lanes_fewer_state.bend as Fs

# the lane that takes a piece has one: there are some for each lane
def Took(+gone: Re.Spots(), +k: U32) -> Data:
  Gc.Alt({gone == Nil{} : Re.Spots()}, {U32.is_eq(k, 0) == False{} : Bool})

# The tasks
# ---------

def owned.pick(b: Bool, +x: S.Own, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +r: Re.Tasks(), +n: Wk.Owned(r)) -> Wk.Owned(Bool.pick(Re.Tasks(), b, Con{S.Task{Some{x}, hd, p, es}, r}, r)):
  match b:
    case True{}:
      ({==}, n)
    case False{}:
      n

def owned(ts: Re.Tasks(), +l: Nat, h: S.Tasks.help(ts)) -> Wk.Owned(Re.Tasks.but(ts, l)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{Some{+x}, S.Hand.runs{+i}, +p, +es}, +rest} h:
      owned.pick(Re.Hand.not(Re.Hand.lanes(S.Hand.runs{i}), l), x, S.Hand.runs{i}, p, es, Re.Tasks.but(rest, l), owned(rest, l, h))
    case Con{S.Task{Some{+x}, S.Hand.leaves{+i}, +p, +es}, +rest} h:
      owned.pick(Re.Hand.not(Re.Hand.lanes(S.Hand.leaves{i}), l), x, S.Hand.leaves{i}, p, es, Re.Tasks.but(rest, l), owned(rest, l, h))
    case Con{S.Task{Some{+x}, S.Hand.left{}, +p, +es}, +rest} h:
      owned.pick(Re.Hand.not(Re.Hand.lanes(S.Hand.left{}), l), x, S.Hand.left{}, p, es, Re.Tasks.but(rest, l), owned(rest, l, h))
    case Con{S.Task{Some{+x}, S.Hand.parks{}, +p, +es}, +rest} no:
      Empty.absurd(Wk.Owned(Re.Tasks.but(Con{S.Task{Some{x}, S.Hand.parks{}, p, es}, rest}, l)), no)
    case Con{S.Task{None{}, +hd, +p, +es}, +rest} no:
      Empty.absurd(Wk.Owned(Re.Tasks.but(Con{S.Task{None{}, hd, p, es}, rest}, l)), no)

def help(+a: S.All, h: S.All.once(a)) -> S.Tasks.help(S.Tasks.rest(N.All.tasks(a))):
  match a h:
    case S.All{_, _, _} Tuple{_, Tuple{b, _}}:
      b

# Who counts behind the first task is one of all: what is said of all holds for them
def No(b: Bool) -> Data:
  {b == False{} : Bool}

def or.right(b: Bool, +c: Bool, h: No(Bool.or(b, c))) -> No(c):
  match b:
    case True{}:
      K.ft(No(c), h)
    case False{}:
      h

def nat.right(xs: Re.Nats(), +ys: Re.Nats(), +i: Nat, h: No(S.Nats.has(List.append(&2, Nat, xs, ys), i))) -> No(S.Nats.has(ys, i)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      nat.right(rest, ys, i, or.right(Nat.is_eq(i, x), S.Nats.has(List.append(&2, Nat, rest, ys), i), h))

def or.both(b: Bool, +c: Bool, +d: Bool, h: No(Bool.or(b, c)), k: No(c) -> No(d)) -> No(Bool.or(b, d)):
  match b:
    case True{}:
      h
    case False{}:
      k(h)

def nat.both(xs: Re.Nats(), +ys: Re.Nats(), +i: Nat, h: No(S.Nats.has(xs, i)), +k: No(S.Nats.has(ys, i))) -> No(S.Nats.has(List.append(&2, Nat, xs, ys), i)):
  match xs:
    case Nil{}:
      k
    case Con{+x, +rest}:
      or.both(Nat.is_eq(i, x), S.Nats.has(rest, i), S.Nats.has(List.append(&2, Nat, rest, ys), i), h, z => nat.both(rest, ys, i, z, k))

# the numbers of the list
def Ids(+ts: Re.Tasks()) -> Re.Nats():
  List.append(&2, Nat, S.Tasks.owns(ts), S.Tasks.wants(ts))

def behind(own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +r: Re.Tasks(), +i: Nat, +h: No(S.Nats.has(Ids(Con{S.Task{own, hd, p, es}, r}), i))) -> No(S.Nats.has(Ids(r), i)):
  match own:
    case None{}:
      +w = nat.right(S.Tasks.owns(r), List.append(&2, Nat, S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(r))), i, h)
      nat.both(S.Tasks.owns(r), S.Tasks.wants(r), i, Rj.nat.left(S.Tasks.owns(r), List.append(&2, Nat, S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(r))), i, h), nat.right(S.Entries.ids(es), S.Tasks.wants(r), i, nat.right(S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(r)), i, w)))
    case Some{S.Own{+id, _, _}}:
      +ws = List.append(&2, Nat, S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(r)))
      +g = {or.right(Nat.is_eq(i, id), S.Nats.has(List.append(&2, Nat, S.Tasks.owns(r), ws), i), h) : No(S.Nats.has(List.append(&2, Nat, S.Tasks.owns(r), ws), i))}
      nat.both(S.Tasks.owns(r), S.Tasks.wants(r), i, Rj.nat.left(S.Tasks.owns(r), ws, i, g), nat.right(S.Entries.ids(es), S.Tasks.wants(r), i, nat.right(S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(r)), i, nat.right(S.Tasks.owns(r), ws, i, g))))

def behind.pick(b: Bool, +own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +r: Re.Tasks(), +i: Nat, h: No(S.Nats.has(Ids(Bool.pick(Re.Tasks(), b, Con{S.Task{own, hd, p, es}, r}, r)), i))) -> No(S.Nats.has(Ids(r), i)):
  match b:
    case True{}:
      behind(own, hd, p, es, r, i, h)
    case False{}:
      h

def fewer(rs: Re.Recs(), +b: Bool, +own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +r: Re.Tasks(), +u: Mm.Buffers, h: Re.Recs.harmless(rs, Ids(Bool.pick(Re.Tasks(), b, Con{S.Task{own, hd, p, es}, r}, r)), u)) -> Re.Recs.harmless(rs, Ids(r), u):
  match rs h:
    case Nil{} _:
      Unit{}
    case Con{Re.Rec{+id, +i, +x}, rest} Tuple{Inl{a}, k}:
      (Inl{behind.pick(b, own, hd, p, es, r, id, a)}, fewer(rest, b, own, hd, p, es, r, u, k))
    case Con{Re.Rec{+id, +i, +x}, rest} Tuple{Inr{a}, k}:
      (Inr{a}, fewer(rest, b, own, hd, p, es, r, u, k))

def harmless(+rs: Re.Recs(), +l: Nat, +u: Mm.Buffers, ts: Re.Tasks(), h: Re.Recs.harmless(rs, Ids(Re.Tasks.but(ts, l)), u)) -> Re.Recs.harmless(rs, Ids(Re.Tasks.but(S.Tasks.rest(ts), l)), u):
  match ts:
    case Nil{}:
      h
    case Con{S.Task{+own, +hd, +p, +es}, +rest}:
      fewer(rs, Re.Hand.not(Re.Hand.lanes(hd), l), own, hd, p, es, Re.Tasks.but(rest, l), u, h)

# What the first lane says
# ------------------------

# the turn of a lane from 1 on
def Turn(+g: N.Prog, +j: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Re.Step(g, 1n+j, rs, ls, gone, cs, cs2, u, w), Re.Links.miss(ls))

def pre(+g: N.Prog, +j: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Turn(g, j, rs, ls, gone, cs, cs2, u, w)) -> Wo.Pre(g, 1n+j, rs, ls, gone, cs, u, w):
  match h:
    case Tuple{st, mi}:
      Wo.pre(g, 1n+j, rs, ls, gone, cs, cs2, u, w, st, Rj.boards.miss(ls, mi))

def Known(+bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +k: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, k, two, v), Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, U32.add(109, U32.mul(5, r)), w), N.Board.epoch(w, e)))))

def known.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +v: Mm.Buffers, +b: U32, +e: U32, +hk: Gc.Le(1n+k, 64n), +hb: S.Yes(U32.is_lt(b, 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), +a: S.View.of(u, k, N.Prog.two(g), v), h: Hp.Ex(U32, x => Gc.And(S.Link.is(v, N.Prog.two(g), Bo.Head(b), x), N.Board.epoch(x, e))),
  n: Hp.Ex(Mm.Buffers, x => S.View.of(w, k, N.Prog.two(g), x))) -> Known(w, N.Prog.two(g), b, e, k):
  match h n:
    case Tuple{+x, Tuple{c, d}} Tuple{+v2, +a2}:
      (v2, (a2, (x, (Wo.link(g, l, rs, ls, gone, cs, u, w, k, v, v2, Bo.Head(b), x, hk, Bo.head.told(b, hb), st, a, a2, c), d))))

def known.one(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +b: U32, +e: U32, +hk: Gc.Le(1n+k, 64n), +hb: S.Yes(U32.is_lt(b, 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: Known(u, N.Prog.two(g), b, e, k)) -> Known(w, N.Prog.two(g), b, e, k):
  match h:
    case Tuple{+v, Tuple{+a, r}}:
      known.of(g, l, rs, ls, gone, cs, u, w, k, v, b, e, hk, hb, st, a, r, Wo.view(g, l, rs, ls, gone, cs, u, w, k, v, hk, st, a))

def known(k: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: U32, +hk: Gc.Le(1n+k, 64n), +hb: S.Yes(U32.is_lt(b, 2)), +st: Wo.Pre(g, l, rs, ls, gone, cs, u, w), h: N.Boards.known(k, u, N.Prog.two(g), b, e)) -> N.Boards.known(k, w, N.Prog.two(g), b, e):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, r}:
      (known.one(g, l, rs, ls, gone, cs, u, w, 1n+p, b, e, hk, hb, st, a), known(p, g, l, rs, ls, gone, cs, u, w, b, e, Bo.less(1n+p, hk), hb, st, r))

# The pieces of the old epoch
# ---------------------------

def least(+j: Nat, +g: N.Prog, +q: Ss.Fix, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ck: Maybe<&2, Ss.Call>, +st: Re.Step(g, 1n+j, rs, ls, gone, cs, cs2, u, w), +z: {gone == Nil{} : Re.Spots()}, +gl: Ro.Grows.lane(1n+j, g, q, gone, cs, cs2, ck), h: N.Alone.first(cs)) -> N.Alone.first(cs2):
  match h:
    case Tuple{+s, +a}:
      Alo.moved(1n+j, g, q, gone, cs, cs2, ck, s, a, (%a : {P.Lanes.less(_, 1n+j) == P.Lanes.less(N.Cells.lanes(cs2), 1n+j) : List<&2, S.Lane>}; Fi.step.less(g, 1n+j, rs, ls, gone, cs, cs2, u, w, st)), z, gl)

def none.many(+k: U32, +gone: Re.Spots(), +e: {k == 0 : U32}, h: Took(gone, k)) -> {gone == Nil{} : Re.Spots()}:
  match h:
    case Inl{z}:
      z
    case Inr{n}:
      K.ft({gone == Nil{} : Re.Spots()}, (%e : {U32.is_eq(_, 0) == False{} : Bool}; n))

def are(+j: Nat, +g: N.Prog, +q: Ss.Fix, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ck: Maybe<&2, Ss.Call>, +st: Re.Step(g, 1n+j, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +gl: Ro.Grows.lane(1n+j, g, q, gone, cs, cs2, ck), +m: U32, +p: U32, +k: U32, +c: U32, +tk: Took(gone, k), h: N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs)) -> N.Pieces.are(w, N.Prog.two(g), m, p, k, c, cs2):
  match h:
    case Inl{Tuple{a, Tuple{b, Tuple{d, Tuple{e, o}}}}}:
      +l = {1n+j : Nat}
      Inl{(a, (Fi.word()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(G.At.base())(p)({==})(b), (Fi.word()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(G.At.many())(k)({==})(d), (Fi.word()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(G.At.class())(c)({==})(e), o))))}
    case Inr{Tuple{a, Tuple{+b, o}}}:
      Inr{(a, (b, least(j, g, q, rs, ls, gone, cs, cs2, u, w, ck, st, none.many(k, gone, b, tk), gl, o)))}

def told.word(+r: U32, hr: S.Yes(U32.is_lt(r, 2))) -> S.Yes(Re.Told.has(Re.Told.links(), U32.add(G.At.pieces(), N.Other(r)))):
  Ac.bit(r, q => S.Yes(Re.Told.has(Re.Told.links(), U32.add(G.At.pieces(), N.Other(q)))), hr, {==}, {==})

def reads(+j: Nat, +g: N.Prog, +q: Ss.Fix, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ck: Maybe<&2, Ss.Call>, +st: Re.Step(g, 1n+j, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +gl: Ro.Grows.lane(1n+j, g, q, gone, cs, cs2, ck), +r: U32, +hr: S.Yes(U32.is_lt(r, 2)), +ar: Ro.Alone.right(1n+j, g, r, gone, cs, cs2, u), +p: U32, +k: U32, +c: U32, h: N.Read.pieces(u, N.Prog.two(g), N.Other(r), p, k, c, cs)) -> N.Read.pieces(w, N.Prog.two(g), N.Other(r), p, k, c, cs2):
  match h:
    case Inl{Tuple{a, b}}:
      Inl{(Fi.word()(g)(1n+j)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(U32.add(G.At.pieces(), N.Other(r)))(N.Pieces.word(G.Mode.many(), p, k, c))(told.word(r, hr))(a), b)}
    case Inr{Tuple{+a, o}}:
      Inr{(Fi.word()(g)(1n+j)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(U32.add(G.At.pieces(), N.Other(r)))(0)(told.word(r, hr))(a), least(j, g, q, rs, ls, gone, cs, cs2, u, w, ck, st, Alo.fits.read(1n+j, g, r, gone, cs, cs2, u, a, ar), gl, o))}

# The clauses together
# --------------------

# the state "off" but for the place where the program goes on
def Buts(+q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +g: N.Prog, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
  Gc.And(Fs.Cells.but(g, cs, bs), Gc.And(N.Tasks.now.far(None{}, Re.Tasks.but(S.Tasks.rest(N.All.tasks(a)), l), t, 1n+l, S.Said.ids(N.All.said(a)), cs, bs), Gc.And(Fs.Records.but(t, l, a, cs, bs), Gc.And(Fs.Lanes.but(t, l, a, cs, bs, p, k, c), Fs.Off.but(t, l, w0, N.All.tasks(a), cs, bs, p, k, c)))))

# the places of the lane grew by gone only. Which checkpoint there is does not matter here
def Grew(+j: Nat, +g: N.Prog, +q: Ss.Fix, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells) -> Data:
  Hp.Ex(Maybe<&2, Ss.Call>, ck => Ro.Grows.lane(1n+j, g, q, gone, cs, cs2, ck))

# what the turn gives
def Given(+q: Ss.Fix, +g: N.Prog, +j: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +a: S.All, +k: U32, +t: N.Turn) -> Data:
  Gc.And(Turn(g, j, rs, ls, gone, cs, cs2, u, w), Gc.And(Re.Echo.right(g, 1n+j, ls, S.Tasks.owns(N.All.tasks(a)), u, w), Gc.And(Al.Recs.right(rs, 1n+j, a, u, t, w), Gc.And(Gc.And(Al.Ids.noted(a, cs), Al.Ids.noted(a, cs2)), Gc.And(Al.Told.new(g, rs, cs, cs2, w), Gc.And(Gc.And(Grew(j, g, q, gone, cs, cs2), Ro.Alone.right(1n+j, g, r, gone, cs, cs2, u)), Gc.And(Took(gone, k), S.All.once(a))))))))

def cells(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +re: N.Cells.real(N.Prog.layout(g), u, cs), to: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), u, cs), tn: Al.Told.new(g, rs, cs, cs2, w), af: Rj.After(g, cs2)) -> Fs.Cells.but(g, cs2, w):
  match af:
    case Tuple{f, Tuple{o, n}}:
      ((f, (Rl.real()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(re), Rj.told(g, l, rs, ls, gone, cs, cs2, u, w, st, re, Td.told(), tn, to))), (o, n))

def own(+rs: Re.Recs(), +l: Nat, +a: S.All, +u: Mm.Buffers, +t: N.Turn, +w: Mm.Buffers, h: Al.Recs.right(rs, l, a, u, t, w)) -> Re.Recs.harmless(rs, Ids(Re.Tasks.but(N.All.tasks(a), l)), u):
  match h:
    case Tuple{x, _}:
      x

# LEMMA
def buts(+q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +g: N.Prog, +j: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +w0: Nat, +a: S.All, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), gi: Given(q, g, j, rs, ls, gone, cs, cs2, u, w, r, a, k, N.Turn{g, q, s, r, e, wd}), h: Buts(q, s, r, e, wd, g, 1n+j, w0, a, cs, u, p, k, c)) -> Buts(q, s, r, e, wd, g, 1n+j, w0, a, cs2, w, p, k, c):
  match gi h:
    case Tuple{Tuple{+st, +mi}, Tuple{+over, Tuple{+rr, Tuple{Tuple{+n1, +n2}, Tuple{+tn, Tuple{Tuple{Tuple{+ck, +gl}, +ar}, Tuple{+tk, on}}}}}}} Tuple{Tuple{Tuple{_, Tuple{+re, to}}, _}, Tuple{tsk, Tuple{Tuple{sa, rc}, Tuple{Tuple{+ec, +la}, Tuple{Tuple{rd, Tuple{de, Tuple{+rp, Tuple{+m, +pi}}}}, Tuple{Tuple{Tuple{bk, bq}, ff}, Tuple{Tuple{ep, +rn}, Tuple{ba, lt}}}}}}}}:
      +l = {1n+j : Nat}
      +two = N.Prog.two(g)
      +ts = N.All.tasks(a)
      +sd = S.Said.ids(N.All.said(a))
      +ov2 = Re.right.over(g, l, ls, S.Tasks.owns(N.All.tasks(a)), u, w, over)
      +mb = Rj.boards.miss(ls, mi)
      +pr = Wo.pre(g, l, rs, ls, gone, cs, cs2, u, w, st, mb)
      +cl = Rj.class(u, two, rn)
      +hl = Rj.number(g, l, rs, ls, gone, cs, cs2, u, w, st)
      (cells(g, l, rs, ls, gone, cs, cs2, u, w, st, re, to, tn, Rj.after(g, l, rs, ls, gone, cs, cs2, u, w, st)),
        (Tw.owned(None{}, g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, st, S.Tasks.rest(ts), 1n+l, sd, hw, hr, owned(S.Tasks.rest(ts), l, help(a, on)), mi, (m, (p, (k, (c, (rp, pi))))), re, harmless(rs, l, u, ts, own(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w, rr)), tsk),
          (Rj.records(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, st, hw, hr, mb, ov2, re, rr, n1, n2, so => Lr.state(N.Turn{g, q, s, r, e, wd}, 1n+l, g, l, rs, ls, gone, cs, cs2, u, w, e, a, p, k, c, st, re, n1, over, ec, la, so), sa, rc),
            ((Rj.echo(l, g, q, s, r, e, wd, rs, ls, gone, cs, cs2, u, w, st, ts, sd, hw, hr, mb, re, Rj.works(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w, rr), ec), Rj.lanes(g, l, rs, ls, gone, cs, cs2, u, w, q, s, r, e, wd, a, m, p, k, c, st, hw, hr, mb, ov2, re, rr, pi, cl, la)),
              ((Bo.read()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(1n+l)(w0)(ts)(K.le.refl(1n+l))(h0)(hr)(rd),
                (Du.deal()(g)(q)(s)(r)(e)(wd)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(1n+l)(w0)(ts)(K.le.refl(1n+l))(h0)(hw)(hr)(Rj.harmless.left(rs, S.Tasks.owns(Re.Tasks.but(ts, l)), S.Tasks.wants(Re.Tasks.but(ts, l)), u, own(rs, l, a, u, N.Turn{g, q, s, r, e, wd}, w, rr)))(re)(m)(p)(k)(c)(pi)(cl)(rp)(de),
                  (reads(j, g, q, rs, ls, gone, cs, cs2, u, w, ck, st, mi, gl, r, hr, ar, p, k, c, rp), (m, are(j, g, q, rs, ls, gone, cs, cs2, u, w, ck, st, mi, gl, m, p, k, c, tk, pi))))),
                (((known(Nat.sub(l, 1n), g, l, rs, ls, gone, cs, u, w, r, e, K.le.trans(1n+Nat.sub(l, 1n), l, 64n, K.sub.le(j, 0n), Bo.less(l, hl)), hr, pr, bk), Bo.quiet(g, l, rs, ls, gone, cs, u, w, 0n, r, U32.inc(e), {==}, hr, pr, bq)), Bo.firsts()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(U32.inc(e))(wd)(0)(0)(0)(0)(hr)(ff)),
                  ((Rj.link(g, l, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.epoch(), U32.inc(e), {==}, ep), Fi.root()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(rn)), (Bo.banks()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mb)(r)(l)(wd)(ba), lt))))))))
