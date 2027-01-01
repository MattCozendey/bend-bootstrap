import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_halt_text.bend as Ht
import ./lanes_halt_pieces.bend as Hq
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_first.bend as Fi
import ./lanes_used.bend as Us

# WHAT THE TURN OF THE LANE l LEAVES of Heard.now of ./lanes_lane.bend. It reads the memory of the other lanes, which stays, and two links of the first lane that no step writes. The notes that the first lane finds are all there after it

def Lanes() -> Data:
  List<&2, S.Lane>

# all notes of ns are in ns2
def More(+ns: Re.Spots(), +ns2: Re.Spots()) -> Type:
  @+a: Nat -> @+n: Nat -> Gc.Spots.has(ns, a, n) -> Gc.Spots.has(ns2, a, n)

def one(+rest: Lanes(), +r2: Lanes(), +ns: Re.Spots(), +ns2: Re.Spots(), +p: U32, +c: U32, +l: Nat, +u: Nat, +e: {rest == r2 : Lanes()}, m: More(ns, ns2), h: Hq.Piece.used(rest, ns, p, c, l, u)) -> Hq.Piece.used(r2, ns2, p, c, l, u):
  match h:
    case Tuple{a, Inl{x}}:
      (a, Inl{Pi.has.have(ns2, Pi.At(l, p, c), Pi.Size(c), m(Pi.At(l, p, c))(Pi.Size(c))(Pi.have.has(ns, Pi.At(l, p, c), Pi.Size(c), x)))})
    case Tuple{a, Inr{Tuple{+s, Tuple{o, b}}}}:
      (a, Inr{(s, ((%e : Ap.Of(_, 1n+l, s); o), b))})

def left(+ns: Re.Spots(), +a: Nat, +n: Nat, h: Gc.Alt(Gc.Spots.has(ns, a, n), Gc.Spots.has(Nil{}, a, n))) -> Gc.Spots.has(ns, a, n):
  match h:
    case Inl{x}:
      x
    case Inr{no}:
      Empty.absurd(Gc.Spots.has(ns, a, n), no)

def all(us: List<&2, Nat>, +rest: Lanes(), +r2: Lanes(), +y: N.Prog, +l0: Nat, +rs: Re.Recs(), +cs: S.Cells, +cs2: S.Cells, +p: U32, +c: U32, +l: Nat, +e: {rest == r2 : Lanes()}, +st: Re.Cells.step(N.Prog.layout(y), l0, rs, Nil{}, cs, cs2), h: Hq.Pieces.used(us, rest, N.Cells.notes(cs), p, c, l)) ->
  Hq.Pieces.used(us, r2, N.Cells.notes(cs2), p, c, l):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+u, +more} Tuple{a, b}:
      (one(rest, r2, N.Cells.notes(cs), N.Cells.notes(cs2), p, c, l, u, e, +a => +n => g => left(N.Cells.notes(cs2), a, n, Pi.note(N.Prog.layout(y), l0, rs, Nil{}, cs, cs2, a, n, st, g)), a), all(more, rest, r2, y, l0, rs, cs, cs2, p, c, 1n+l, e, st, b))

def first(+g: N.Prog, +rs: Re.Recs(), cs: S.Cells, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Cells.step(N.Prog.layout(g), 0n, rs, Nil{}, cs, cs2), k80: Us.Goes(N.Prog.two(g), u, w, G.At.used()), k84: Us.Goes(N.Prog.two(g), u, w, G.At.away.now()), h: Ht.Hears(u, N.Prog.two(g), m, cs, p, k, c)) ->
  Ht.Hears(w, N.Prog.two(g), m, cs2, p, k, c):
  match cs cs2 st h:
    case S.Cells{+m0, +sh, +ns, +ss} S.Cells{+m2, +sh2, +ns2, +ss2} +st Tuple{+us, Tuple{+x, Tuple{+a, Tuple{hx, Tuple{ha, Tuple{pu, t}}}}}}:
      (us, (x, (a, (k80(x)(hx), (k84(a)(ha), (all(us, P.Lanes.less(ss, 0n), P.Lanes.less(ss2, 0n), g, 0n, rs, S.Cells{m0, sh, ns, ss}, S.Cells{m2, sh2, ns2, ss2}, p, c, 0n, Pi.step.lanes(N.Prog.layout(g), 0n, rs, Nil{}, S.Cells{m0, sh, ns, ss}, S.Cells{m2, sh2, ns2, ss2}, st), st, pu), t))))))

def none(+g: N.Prog, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, h: Re.Gone.right(0n, g, gone, cs, u)) -> {gone == Nil{} : Re.Spots()}:
  match h:
    case Inl{e}:
      e
    case Inr{no}:
      Empty.absurd({gone == Nil{} : Re.Spots()}, no)

def cells(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> Gc.And(Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), Re.Gone.right(l, g, gone, cs, u)):
  match st:
    case Tuple{_, Tuple{_, Tuple{a, Tuple{Tuple{b, _}, _}}}}:
      (a, b)

def word(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +i: U32, +t: S.Yes(Re.Told.has(Re.Told.links(), i))) -> Us.Goes(N.Prog.two(g), u, w, i):
  +x => h => Fi.word()(g)(l)(rs)(ls)(gone)(cs)(cs2)(u)(w)(st)(mi)(i)(x)(t)(h)

def of(l: Nat, +g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +wd: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), +x: Gc.And(Re.Cells.step(N.Prog.layout(g), l, rs, gone, cs, cs2), Re.Gone.right(l, g, gone, cs, u)), h: L.Heard.now(l, u, N.Prog.two(g), wd, cs, m, p, k, c)) ->
  L.Heard.now(l, w, N.Prog.two(g), wd, cs2, m, p, k, c):
  match l st x h:
    case 0n +st Tuple{+ce, +go} Tuple{a, b}:
      (first(g, rs, cs, cs2, u, w, m, p, k, c, (%none(g, gone, cs, u, go) : Re.Cells.step(N.Prog.layout(g), 0n, rs, _, cs, cs2); ce), word(g, 0n, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.used(), {==}), word(g, 0n, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.away.now(), {==}), a),
        Us.away.same(N.Prog.two(g), wd, u, w, P.Lanes.less(N.Cells.lanes(cs), 0n), P.Lanes.less(N.Cells.lanes(cs2), 0n), Pi.step.lanes(N.Prog.layout(g), 0n, rs, gone, cs, cs2, ce), word(g, 0n, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.away.now(), {==}), b))
    case 1n++i +st Tuple{+ce, _} Tuple{_, b}:
      (Unit{}, Us.away.same(N.Prog.two(g), wd, u, w, P.Lanes.less(N.Cells.lanes(cs), 1n+i), P.Lanes.less(N.Cells.lanes(cs2), 1n+i), Pi.step.lanes(N.Prog.layout(g), 1n+i, rs, gone, cs, cs2, ce), word(g, 1n+i, rs, ls, gone, cs, cs2, u, w, st, mi, G.At.away.now(), {==}), b))

# LEMMA
def heard(+l: Nat, +g: N.Prog, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +wd: Nat, +m: U32, +p: U32, +k: U32, +c: U32, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +mi: Re.Links.miss(ls), h: L.Heard.now(l, u, N.Prog.two(g), wd, cs, m, p, k, c)) -> L.Heard.now(l, w, N.Prog.two(g), wd, cs2, m, p, k, c):
  of(l, g, rs, ls, gone, cs, cs2, u, w, wd, m, p, k, c, st, mi, cells(g, l, rs, ls, gone, cs, cs2, u, w, st), h)
