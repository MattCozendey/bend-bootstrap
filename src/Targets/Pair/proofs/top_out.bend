# The coordinator, part by part: the message of the pair, and the end without a result
# ====================================================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../control.bend as C
import ../instances.bend as I
import ../link.bend as L
import ../nest.bend as N
import ../role.bend as Ro
import ../top.bend as To
import ./top_mem.bend as M
import ./top_heap.bend as He
import ./top_keys.bend as Ks
import ./top_flags.bend as F
import ./top_tells.bend as Te
import ./top_moves.bend as Mo
import ./top_heard.bend as Hd
import ./top_host.bend as Ho
import ./top_loop.bend as Lo
import ./top_nest.bend as Ne
import ./top_rel.bend as Re
import ./top_go.bend as Go

# The ordinary program
# --------------------

# a role that does not run can be stopped
def Quits(runs: Bool, a: Ho.Act) -> Data:
  match runs:
    case True{}: Unit
    case False{}: Ho.Act.still(a)

def quits.if(b: Bool, +f: F.Flag, +a: Ho.Act, +x: I.X, +run: Re.MX(), e: {Mo.Flag.runs(f) == b : Bool}, h: Re.Agree(f, a, x, run)) -> Quits(b, a):
  match b:
    case True{}: Unit{}
    case False{}: Re.still(a, f, x, run, e, h)

def quits(+l: L.Link, +w: L.Who, +a: Ho.Act, +x: I.X, +run: Re.MX(), h: Re.Agree(Re.flag(l, w), a, x, run)) -> Quits(L.Side.runs(L.Link.side(l, w)), a):
  quits.if(L.Side.runs(L.Link.side(l, w)), Re.flag(l, w), a, x, run, Equal.sym(Bool, L.Side.runs(L.Link.side(l, w)), Mo.Flag.runs(Re.flag(l, w)), Mo.runs.is(l, w)), h)

# the storage after all bodies went. The ordinary program starts
def restore(n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +l: L.Link, ok: M.Ok(t), -G: Lo.Fin -> Data, +zero: Go.Zero(gg, G, r), h: G(Lo.Old(f, r))) ->
  Go.Goal(gg, uu, n, f, r, t, m, G, a, b, H.Action.send{Lo.top(l, x), H.Request.restore{0n}}):
  match n:
    case 0n: d => Go.cut(gg, uu, f, r, t, m, a, b, Lo.top(l, x), H.Request.restore{0n}, G, zero, d)
    case 1n+(+k):
      d => (%Equal.sym(Lo.Fin, Go.run(1n+k, f, r, t, m, a, b, H.Action.send{Lo.top(l, x), H.Request.restore{0n}}), Lo.Old(f, r), Lo.replay(k, f, r, l, x, t, m, a, b, ok)) : G(_); h)

def clear(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +l: L.Link, cl: Ks.Clear(x, t), -G: Lo.Fin -> Data, +zero: Go.Zero(gg, G, r), h: G(Lo.Old(f, r))) -> Go.Goal(gg, 1n+uu, n, f, r, t, m, G, a, b, To.Top.clear(l, x)):
  match cl:
    case Tuple{+ok, e}:
      +rs: List<&2, H.Range> = To.Heap.all(x)
      d => Go.one(n, gg, uu, f, r, t, m, a, b, To.Top{To.At.cleared{}, l, x}, H.Request.change{H.Change{Nil{}, rs}}, r, M.dropped(t, rs), M.freed(rs, t, m), a, b, H.Answer.ok{}, G, zero,
        Ho.change(f, r, t, m, a, b, rs, e), Unit{}, d, +k => lt => restore(k, gg, uu, f, r, M.dropped(t, rs), M.freed(rs, t, m), x, a, b, l, ok, G, zero, h))

def close.two(runs: Bool, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +l: L.Link, q: Quits(runs, b), +cl: Ks.Clear(x, t), -G: Lo.Fin -> Data, +zero: Go.Zero(gg, G, r), h: G(Lo.Old(f, r))) ->
  Go.Goal(gg, 2n+uu, n, f, r, t, m, G, a, b, To.Top.close(runs, L.Who.two{}, l, x, u => k => To.Top.clear(u, k))):
  match runs:
    case True{}: d => clear(n, gg, uu, f, r, t, m, x, a, b, l, cl, G, zero, h)(Go.w.less(gg, 1n+uu, n, d))
    case False{}: d => Go.one(n, gg, 1n+uu, f, r, t, m, a, b, To.Top{To.At.closed{L.Who.two{}}, l, x}, H.Request.stop{1n}, r, t, m, a, Ho.Act.gone{}, H.Answer.ok{}, G, zero, Ho.stop.two(f, r, t, m, a, b, q), Unit{}, d,
      +k => lt => clear(k, gg, uu, f, r, t, m, x, a, Ho.Act.gone{}, l, cl, G, zero, h))

def close.one(runs: Bool, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +l: L.Link, q: Quits(runs, a), q2: Quits(L.Side.runs(L.Link.side(l, L.Who.two{})), b), +cl: Ks.Clear(x, t), -G: Lo.Fin -> Data, +zero: Go.Zero(gg, G, r), h: G(Lo.Old(f, r))) ->
  Go.Goal(gg, 3n+uu, n, f, r, t, m, G, a, b, To.Top.close(runs, L.Who.one{}, l, x, u => k => To.Top.close_two(u, k))):
  match runs:
    case True{}: d => close.two(L.Side.runs(L.Link.side(l, L.Who.two{})), n, gg, uu, f, r, t, m, x, a, b, l, q2, cl, G, zero, h)(Go.w.less(gg, 2n+uu, n, d))
    case False{}: d => Go.one(n, gg, 2n+uu, f, r, t, m, a, b, To.Top{To.At.closed{L.Who.one{}}, l, x}, H.Request.stop{0n}, r, t, m, Ho.Act.gone{}, b, H.Answer.ok{}, G, zero, Ho.stop.one(f, r, t, m, a, b, q), Unit{}, d,
      +k => lt => close.two(L.Side.runs(L.Link.side(l, L.Who.two{})), k, gg, uu, f, r, t, m, x, Ho.Act.gone{}, b, l, q2, cl, G, zero, h))

# LEMMA: the run ends as the ordinary program after the same requests
def replay(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, +l: L.Link, +z: N.Heap<T.Bytes()>, q1: Quits(L.Side.runs(L.Link.side(l, L.Who.one{})), a), q2: Quits(L.Side.runs(L.Link.side(l, L.Who.two{})), b), same: He.Same(x, z, t, m), -G: Lo.Fin -> Data, +zero: Go.Zero(gg, G, r), h: G(Lo.Old(f, r))) ->
  Go.Goal(gg, 3n+uu, n, f, r, t, m, G, a, b, To.Top.replay(l, x)):
  close.one(L.Side.runs(L.Link.side(l, L.Who.one{})), n, gg, uu, f, r, t, m, x, a, b, l, q1, q2, Ks.clear(x, z, t, m, same), G, zero, h)

# The message
# -----------

# this is the only place that opens is_full of a supply
def give.full(a: L.Supply, -n: U32) -> {L.Supply.is_full(L.Supply.give(a, n)) == L.Supply.is_full(a) : Bool}:
  match a:
    case L.Supply{_, _}: {==}

def gives.full(ns: L.Us(), +a: L.Supply) -> {L.Supply.is_full(He.gives(ns, a)) == L.Supply.is_full(a) : Bool}:
  match ns:
    case Nil{}: {==}
    case Con{+n, +rest}: Equal.trans(Bool, L.Supply.is_full(He.gives(rest, L.Supply.give(a, n))), L.Supply.is_full(L.Supply.give(a, n)), L.Supply.is_full(a), gives.full(rest, L.Supply.give(a, n)), give.full(a, n))

def free.full(+ns: L.Us(), z: N.Heap<T.Bytes()>) -> {N.Heap.is_full(T.Bytes(), N.Heap.free(~T.Bytes(), ns, z)) == N.Heap.is_full(T.Bytes(), z) : Bool}:
  match z:
    case N.Heap{+a, +zs}:
      %Equal.sym(N.Heap<T.Bytes()>, N.Heap.free(~T.Bytes(), ns, N.Heap{a, zs}), N.Heap{He.gives(ns, a), He.dels(~T.Bytes(), ns, zs)}, He.free.is(~T.Bytes(), ns, a, zs)) : {N.Heap.is_full(T.Bytes(), _) == L.Supply.is_full(a) : Bool}
      gives.full(ns, a)

def same.full(x: N.Heap<H.Range>, z: N.Heap<T.Bytes()>, -t: C.Table, -m: M.Mem(), h: He.Same(x, z, t, m)) -> {N.Heap.is_full(H.Range, x) == N.Heap.is_full(T.Bytes(), z) : Bool}:
  match x z h:
    case N.Heap{+a, _} N.Heap{+b, _} He.Rel{e, _, _, _, _}: Equal.cong(L.Supply, Bool, s => L.Supply.is_full(s), a, b, e)

# the pair after its message: other storage
def stored(+ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +z2: N.Heap<T.Bytes()>, +t2: C.Table, +m2: M.Mem(), +x2: N.Heap<H.Range>, same: He.Same(x2, z2, t2, m2), h: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b)) -> Re.Rel(Ne.Y{ya, yb, l, z2, la, ra, lb, rb}, t2, m2, x2, a, b):
  match h:
    case Re.Rels{_, one, two, places, main, lives}: Re.Rels{same, one, two, places, main, lives}

def gone.flags(l: L.Link, -ns: L.Us()) -> F.E(l, L.Link.with_gone(l, ns)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def gone.nil(l: L.Link, e: {L.Link.gone(l) == Nil{} : L.Us()}) -> {l == L.Link.with_gone(l, Nil{}) : L.Link}:
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone}:
      Equal.cong(L.Us(), L.Link, z => L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, z}, gone, Nil{}, e)

def After.out(+n: Nat, +gg: Nat, +uu: Nat, -f: Ho.Fix, -r: Ho.Run, -last: Ro.Last, -a: Ho.Act, -b: Ho.Act, -y: Ne.Y, -G: Lo.Fin -> Data) -> Type:
  @+k: Nat -> Go.Le(k, n) -> @+t: C.Table -> @+m: M.Mem() -> @+x: N.Heap<H.Range> -> Re.Rel(y, t, m, x, a, b) -> Go.Goal(gg, uu, k, f, r, t, m, G, a, b, To.Top.last(last, Ne.link(y), x))

def go.freed(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +k: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +rs: List<&2, H.Range>, +x2: N.Heap<H.Range>, +z2: N.Heap<T.Bytes()>, +last: Ro.Last, -G: Lo.Fin -> Data, +zero: Go.Zero(gg, G, r),
  +rel: Re.Rel(Ne.Y{ya, yb, k, z, la, ra, lb, rb}, t, m, x, a, b),
  h: K.P2(He.Same(x2, z2, M.dropped(t, rs), M.freed(rs, t, m)), {C.Table.change(t, H.Change{Nil{}, rs}) == Some{C.Changed{M.dropped(t, rs), M.addrs(rs, C.Table.live(t), Nil{})}} : M.Mc()}),
  go: After.out(n, gg, uu, f, r, last, a, b, Ne.Y{ya, yb, k, z2, la, ra, lb, rb}, G)) ->
  Go.Goal(gg, 1n+uu, n, f, r, t, m, G, a, b, H.Action.send{To.Top{To.At.freed{last}, k, x2}, H.Request.change{H.Change{Nil{}, rs}}}):
  match h:
    case Tuple{+same, +e}:
      d => Go.one(n, gg, uu, f, r, t, m, a, b, To.Top{To.At.freed{last}, k, x2}, H.Request.change{H.Change{Nil{}, rs}}, r, M.dropped(t, rs), M.freed(rs, t, m), a, b, H.Answer.ok{}, G, zero, Ho.change(f, r, t, m, a, b, rs, e), Unit{}, d,
        +j => lt => go(j)(K.lt.weak(j, n, lt))(M.dropped(t, rs))(M.freed(rs, t, m))(x2)(stored(ya, yb, k, z, la, ra, lb, rb, t, m, x, a, b, z2, M.dropped(t, rs), M.freed(rs, t, m), x2, same, rel)))

def frees(ns: L.Us(), +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +last: Ro.Last, -G: Lo.Fin -> Data, +zero: Go.Zero(gg, G, r),
  +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +once: He.Once(ns), +e: {L.Link.gone(l) == ns : L.Us()},
  go: After.out(n, gg, uu, f, r, last, a, b, Ne.Y{ya, yb, L.Link.with_gone(l, Nil{}), N.Heap.free(~T.Bytes(), ns, z), la, ra, lb, rb}, G)) ->
  Go.Goal(gg, 1n+uu, n, f, r, t, m, G, a, b, To.Top.frees(ns, last, l, x)):
  match ns:
    case Nil{}:
      +k: L.Link = L.Link.with_gone(l, Nil{})
      %Equal.sym(L.Link, l, k, gone.nil(l, e)) : Go.Goal(gg, 1n+uu, n, f, r, t, m, G, a, b, To.Top.last(last, _, x))
      d => go(n)(K.le.refl(n))(t)(m)(x)(Re.move(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b, k, gone.flags(l, Nil{}), rel))(Go.w.less(gg, uu, n, d))
    case Con{+j, +rest}:
      +all: L.Us() = Con{j, rest}
      +k: L.Link = L.Link.with_gone(l, Nil{})
      +rs: List<&2, H.Range> = To.Heap.ranges(all, x)
      +x2: N.Heap<H.Range> = N.Heap.free(~H.Range, all, x)
      +z2: N.Heap<T.Bytes()> = N.Heap.free(~T.Bytes(), all, z)
      go.freed(n, gg, uu, f, r, t, m, x, a, b, ya, yb, k, z, la, ra, lb, rb, rs, x2, z2, last, G, zero, Re.move(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b, k, gone.flags(l, Nil{}), rel), He.free(x, z, t, m, all, Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel), once), go)

# no number is left after the message o
def Full(o: L.Out, y: Ne.Y) -> Bool:
  L.Link.is_full(Ne.Out.l(o)) || N.Heap.is_full(T.Bytes(), Ne.heap(y))

def full.if(is_full: Bool, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +last: Ro.Last, -G: Lo.Fin -> Data, +zero: Go.Zero(gg, G, r),
  +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), +once: He.Once(L.Link.gone(l)),
  over: {is_full == True{} : Bool} -> G(Lo.Old(f, r)),
  go: {is_full == False{} : Bool} -> After.out(n, gg, uu, f, r, last, a, b, Ne.Y{ya, yb, L.Link.with_gone(l, Nil{}), N.Heap.free(~T.Bytes(), L.Link.gone(l), z), la, ra, lb, rb}, G)) ->
  Go.Goal(gg, 3n+uu, n, f, r, t, m, G, a, b, To.Top.full(is_full, last, l, x)):
  match is_full:
    case True{}:
      replay(n, gg, uu, f, r, t, m, x, a, b, l, z, quits(l, L.Who.one{}, a, ya, Re.ran(L.Who.one{}, ya, ra), Go.rel.one(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel)),
        quits(l, L.Who.two{}, b, yb, Re.ran(L.Who.two{}, yb, rb), Go.rel.two(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel)), Go.rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel), G, zero, over({==}))
    case False{}: d => frees(L.Link.gone(l), n, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, last, G, zero, rel, once, {==}, go({==}))(Go.w.less(gg, 1n+uu, n, Go.w.less(gg, 2n+uu, n, d)))

# LEMMA: Top.out up to what comes after the message
def outs(o: L.Out, y: Ne.Y, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, -G: Lo.Fin -> Data, +zero: Go.Zero(gg, G, r),
  +rel: Re.Rel(y, t, m, x, a, b), e: F.E(Ne.link(y), Ne.Out.l(o)), once: He.Once(L.Link.gone(Ne.Out.l(o))),
  over: {Full(o, Ne.left(o, y)) == True{} : Bool} -> G(Lo.Old(f, r)), go: {Full(o, Ne.left(o, y)) == False{} : Bool} -> After.out(n, gg, uu, f, r, Hd.Tell.last(Ne.Out.w(o)), a, b, Ne.left(o, y), G)) ->
  Go.Goal(gg, 3n+uu, n, f, r, t, m, G, a, b, To.Top.outs(o, x)):
  match o y:
    case L.Out{+l, Ro.Tell{+es, +ns, +last}} Ne.Y{+ya, +yb, +k, +z, +la, +ra, +lb, +rb}:
      +same: He.Same(x, z, t, m) = Go.rel.same(ya, yb, k, z, la, ra, lb, rb, t, m, x, a, b, rel)
      +c: {N.Heap.is_full(H.Range, x) == N.Heap.is_full(T.Bytes(), N.Heap.free(~T.Bytes(), L.Link.gone(l), z)) : Bool} =
        Equal.trans(Bool, N.Heap.is_full(H.Range, x), N.Heap.is_full(T.Bytes(), z), N.Heap.is_full(T.Bytes(), N.Heap.free(~T.Bytes(), L.Link.gone(l), z)), same.full(x, z, t, m, same),
          Equal.sym(Bool, N.Heap.is_full(T.Bytes(), N.Heap.free(~T.Bytes(), L.Link.gone(l), z)), N.Heap.is_full(T.Bytes(), z), free.full(L.Link.gone(l), z)))
      %Equal.sym(Bool, N.Heap.is_full(H.Range, x), N.Heap.is_full(T.Bytes(), N.Heap.free(~T.Bytes(), L.Link.gone(l), z)), c) : Go.Goal(gg, 3n+uu, n, f, r, t, m, G, a, b, To.Top.full(L.Link.is_full(l) || _, last, l, x))
      full.if(L.Link.is_full(l) || N.Heap.is_full(T.Bytes(), N.Heap.free(~T.Bytes(), L.Link.gone(l), z)), n, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, last, G, zero,
        Re.move(Ne.Y{ya, yb, k, z, la, ra, lb, rb}, t, m, x, a, b, l, e, rel), once, over, go)
