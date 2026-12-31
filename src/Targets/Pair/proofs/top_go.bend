# The coordinator, part by part
# =============================
#
# Each lemma takes the run through one part of top.bend. go: what is to prove from there, for all the fuel that can be left.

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
import ./top_facts.bend as Fa
import ./top_row.bend as Rw
import ./top_flags.bend as F
import ./top_tells.bend as Te
import ./top_moves.bend as Mo
import ./top_host.bend as Ho
import ./top_loop.bend as Lo
import ./top_nest.bend as Ne
import ./top_rel.bend as Re

def subst(-A: Type, -P: A -> Type, -a: A, -b: A, e: {a == b : A}, h: P(b)) -> P(a):
  %Equal.sym(A, a, b, e) : P(_)
  h

# the end of the run from here
def run(n: Nat, f: Ho.Fix, r: Ho.Run, +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, act: To.Act()) -> Lo.Fin:
  Lo.run(n, Ho.host(f, r, t, m, a, b), act)

def Le(+k: Nat, +n: Nat) -> Data:
  {Nat.is_le(k, n) == True{} : Bool}

# The fuel
# --------
#
# gg is the fuel of the loop when the step of the pair began, and n what is left of it. The rest of the step sends at most uu requests

# a bound for the requests of one step
def Most() -> Nat:
  13n

def W(+gg: Nat, +uu: Nat, +n: Nat) -> Data:
  {Nat.is_le(Nat.add(uu, gg), Nat.add(Most(), n)) == True{} : Bool}

def w.less(+gg: Nat, +uu: Nat, +n: Nat, h: W(gg, 1n+uu, n)) -> W(gg, uu, n):
  K.le.trans(Nat.add(uu, gg), 1n+Nat.add(uu, gg), Nat.add(Most(), n), K.le.succ(Nat.add(uu, gg), Nat.add(uu, gg), K.le.refl(Nat.add(uu, gg))), h)

def ZeroIf(b: Bool, G: Lo.Fin -> Data, x: Lo.Fin) -> Data:
  match b:
    case True{}: G(x)
    case False{}: Unit

# the goal G holds when the fuel ends in this step, before its request to the user
def Zero(+gg: Nat, G: Lo.Fin -> Data, r: Ho.Run) -> Data:
  ZeroIf(Nat.is_le(gg, Most()), G, Lo.Fin{Oc.Outcome.not_done{}, Lo.reqs(r)})

def zero.get(b: Bool, -G: Lo.Fin -> Data, -x: Lo.Fin, e: {b == True{} : Bool}, h: ZeroIf(b, G, x)) -> G(x):
  match b:
    case True{}: h
    case False{}: K.ff(G(x), e)

def zero.next(+gg: Nat, -G: Lo.Fin -> Data, r: Ho.Run, h: Zero(gg, G, r)) -> Zero(gg, G, Ho.Run.next(r)):
  match r:
    case Ho.Run{Nil{}, _, _}: h
    case Ho.Run{Con{_, _}, _, _}: h

# the fuel ends here
def cut(+gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, +c: To.Top, +q: H.Request, -G: Lo.Fin -> Data, zero: Zero(gg, G, r), d: W(gg, uu, 0n)) -> G(run(0n, f, r, t, m, a, b, H.Action.send{c, q})):
  %Equal.sym(Lo.Fin, run(0n, f, r, t, m, a, b, H.Action.send{c, q}), Lo.Fin{Oc.Outcome.not_done{}, Lo.reqs(r)}, Lo.none(f, r, t, m, a, b, c, q)) : G(_)
  zero.get(Nat.is_le(gg, Most()), G, Lo.Fin{Oc.Outcome.not_done{}, Lo.reqs(r)}, K.le.trans(gg, Nat.add(uu, gg), Most(), K.le.right(uu, gg), d), zero)

# LEMMA: one request that the host answers with y. The rest has one less
def one(n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, +c: To.Top, +q: H.Request, +r2: Ho.Run, +t2: C.Table, +m2: M.Mem(), +a2: Ho.Act, +b2: Ho.Act, +y: H.Answer, -G: Lo.Fin -> Data, zero: Zero(gg, G, r),
  e: {Ho.does(Ho.host(f, r, t, m, a, b), q) == H.Response{Ho.host(f, r2, t2, m2, a2, b2), y} : Ho.Res()}, goes: Lo.Goes(y), d: W(gg, 1n+uu, n),
  go: @+k: Nat -> {Nat.is_lt(k, n) == True{} : Bool} -> W(gg, uu, k) -> G(run(k, f, r2, t2, m2, a2, b2, To.Top.next(c, y)))) -> G(run(n, f, r, t, m, a, b, H.Action.send{c, q})):
  match n:
    case 0n: cut(gg, 1n+uu, f, r, t, m, a, b, c, q, G, zero, d)
    case 1n+(+k):
      %Equal.sym(Lo.Fin, run(1n+k, f, r, t, m, a, b, H.Action.send{c, q}), run(k, f, r2, t2, m2, a2, b2, To.Top.next(c, y)), Lo.next(k, Ho.host(f, r, t, m, a, b), c, q, Ho.host(f, r2, t2, m2, a2, b2), y, e, goes)) : G(_)
      go(k)(K.lt.next(k))(d)

# LEMMA: a role had too little fuel, and the loop ends
def stops(n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, +c: To.Top, +q: H.Request, +r2: Ho.Run, +t2: C.Table, +m2: M.Mem(), +a2: Ho.Act, +b2: Ho.Act, -G: Lo.Fin -> Data, zero: Zero(gg, G, r),
  e: {Ho.does(Ho.host(f, r, t, m, a, b), q) == H.Response{Ho.host(f, r2, t2, m2, a2, b2), H.Answer.not_done{}} : Ho.Res()}, d: W(gg, uu, n), h: G(Lo.Fin{Oc.Outcome.not_done{}, Lo.reqs(r2)})) -> G(run(n, f, r, t, m, a, b, H.Action.send{c, q})):
  match n:
    case 0n: cut(gg, uu, f, r, t, m, a, b, c, q, G, zero, d)
    case 1n+(+k):
      %Equal.sym(Lo.Fin, run(1n+k, f, r, t, m, a, b, H.Action.send{c, q}), Lo.Fin{Oc.Outcome.not_done{}, Lo.reqs(r2)}, Lo.short(k, Ho.host(f, r, t, m, a, b), c, q, f, r2, t2, m2, a2, b2, e)) : G(_)
      h

# A step starts
# -------------

# the step of w that starts is fine
def Fine(-l: L.Link, w: L.Who, x: I.X, row: T.Bytes()) -> Data:
  {Bool.not(Mo.Flag.runs(Re.flag(l, w))) || Maybe.is_some(&2, H.Pulse<I.X>, Re.ran(w, x, row)) == True{} : Bool}

def fine.some(-l: L.Link, +w: L.Who, +x: I.X, +row: T.Bytes(), e: {Re.flag(l, w) == F.Flag{True{}, False{}} : F.Flag}, h: Fine(l, w, x, row)) -> M.Ex(H.Pulse<I.X>, p => {Re.ran(w, x, row) == Some{p} : Re.MX()}):
  Re.some.get(H.Pulse<I.X>, Re.ran(w, x, row), (%e : {Bool.not(Mo.Flag.runs(_)) || Maybe.is_some(&2, H.Pulse<I.X>, Re.ran(w, x, row)) == True{} : Bool}; h))

def cells(f: Ho.Fix, r: Ho.Run, +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, +w: L.Who, +sx: L.Supply, +x: He.Rs(), +sz: L.Supply, +z: He.Bs(), h: He.Same(N.Heap{sx, x}, N.Heap{sz, z}, t, m)) -> Rw.Cells(Ho.world(f, r, t, m, a, b, w), x, z):
  match f r h:
    case Ho.Fix{_, _, _, _} Ho.Run{_, _, _} He.Rel{_, cs, _, _, _}: cs

def ok.of(x: N.Heap<H.Range>, z: N.Heap<T.Bytes()>, -t: C.Table, -m: M.Mem(), h: He.Same(x, z, t, m)) -> M.Ok(t):
  match x z h:
    case N.Heap{_, _} N.Heap{_, _} He.Rel{_, _, _, ok, _}: ok

# the row reaches the role as the bytes that nest.bend gives
def gives(+f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +a: Ho.Act, +b: Ho.Act, +w: L.Who, +ss: List<&2, Ro.Say<L.Body>>, x: N.Heap<H.Range>, z: N.Heap<T.Bytes()>, there: Fa.Says.are_there(ss, z), h: He.Same(x, z, t, m)) ->
  Rw.Gives(Ho.world(f, r, t, m, a, b, w), To.Put.row(ss, x), Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z))):
  match x z:
    case N.Heap{+sx, +xs} N.Heap{+sz, +zs}: Rw.row(ss, Ho.world(f, r, t, m, a, b, w), sx, xs, sz, zs, cells(f, r, t, m, a, b, w, sx, xs, sz, zs, h), there)

def Rs() -> Data:
  List<&2, Ro.Say<L.Body>>

# the helper starts
def two.starts(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +yb: I.X, +z: N.Heap<T.Bytes()>, +l: L.Link, +ss: Rs(), +p: H.Pulse<I.X>, -G: Lo.Fin -> Data, +zero: Zero(gg, G, r),
  there: Fa.Says.are_there(ss, z), +same: He.Same(x, z, t, m), e: {Re.ran(L.Who.two{}, yb, Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z))) == Some{p} : Re.MX()},
  +d: W(gg, 1n+uu, n),
  go: @+k: Nat -> Le(k, n) -> W(gg, uu, k) -> G(run(k, f, r, t, m, a, Ho.Act.runs{yb, p}, To.Top.one(l, x)))) ->
  G(run(n, f, r, t, m, a, Ho.Act.idle{yb}, To.Top.launch(L.Launch{l, Some{ss}}, L.Who.two{}, x, u => k => To.Top.one(u, k)))):
  +i: H.Input = To.Put.row(ss, x)
  one(n, gg, uu, f, r, t, m, a, Ho.Act.idle{yb}, To.Top{To.At.begun{L.Who.two{}}, l, x}, H.Request.step{1n, Ho.none(), i}, r, t, m, a, Ho.Act.runs{yb, p}, H.Answer.ok{}, G, zero,
    Ho.step.two(f, r, t, m, a, yb, i, Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z)), p, ok.of(x, z, t, m, same), gives(f, r, t, m, a, Ho.Act.idle{yb}, L.Who.two{}, ss, x, z, there, same), e), Unit{}, d,
    +k => lt => dk => go(k)(K.lt.weak(k, n, lt))(dk))

# and main starts
def one.starts(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +b: Ho.Act, +ya: I.X, +z: N.Heap<T.Bytes()>, +l: L.Link, +ss: Rs(), +p: H.Pulse<I.X>, -G: Lo.Fin -> Data, +zero: Zero(gg, G, r),
  there: Fa.Says.are_there(ss, z), +same: He.Same(x, z, t, m), e: {Re.ran(L.Who.one{}, ya, Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z))) == Some{p} : Re.MX()},
  +d: W(gg, 1n+uu, n),
  go: @+k: Nat -> Le(k, n) -> W(gg, uu, k) -> G(run(k, f, r, t, m, Ho.Act.runs{ya, p}, b, To.Top.out(l, x)))) ->
  G(run(n, f, r, t, m, Ho.Act.idle{ya}, b, To.Top.launch(L.Launch{l, Some{ss}}, L.Who.one{}, x, u => k => To.Top.out(u, k)))):
  +i: H.Input = To.Put.row(ss, x)
  one(n, gg, uu, f, r, t, m, Ho.Act.idle{ya}, b, To.Top{To.At.begun{L.Who.one{}}, l, x}, H.Request.step{0n, Ho.none(), i}, r, t, m, Ho.Act.runs{ya, p}, b, H.Answer.ok{}, G, zero,
    Ho.step.one(f, r, t, m, ya, b, i, Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z)), p, ok.of(x, z, t, m, same), gives(f, r, t, m, Ho.Act.idle{ya}, b, L.Who.one{}, ss, x, z, there, same), e), Unit{}, d,
    +k => lt => dk => go(k)(K.lt.weak(k, n, lt))(dk))

# What the pair is after a start
# ------------------------------

def Goal(+gg: Nat, +uu: Nat, +n: Nat, -f: Ho.Fix, -r: Ho.Run, -t: C.Table, -m: M.Mem(), G: Lo.Fin -> Data, -a: Ho.Act, -b: Ho.Act, -act: To.Act()) -> Type:
  W(gg, uu, n) -> G(run(n, f, r, t, m, a, b, act))

# go on with Top.one, resp. Top.out, from the pair y
def After.two(+n: Nat, +gg: Nat, +uu: Nat, -f: Ho.Fix, -r: Ho.Run, -t: C.Table, -m: M.Mem(), -x: N.Heap<H.Range>, -a: Ho.Act, -y: Ne.Y, -G: Lo.Fin -> Data) -> Type:
  @+k: Nat -> Le(k, n) -> @+b: Ho.Act -> Re.Rel(y, t, m, x, a, b) -> Goal(gg, uu, k, f, r, t, m, G, a, b, To.Top.one(Ne.link(y), x))

def After.one(+n: Nat, +gg: Nat, +uu: Nat, -f: Ho.Fix, -r: Ho.Run, -t: C.Table, -m: M.Mem(), -x: N.Heap<H.Range>, -b: Ho.Act, -y: Ne.Y, -G: Lo.Fin -> Data) -> Type:
  @+k: Nat -> Le(k, n) -> @+a: Ho.Act -> Re.Rel(y, t, m, x, a, b) -> Goal(gg, uu, k, f, r, t, m, G, a, b, To.Top.out(Ne.link(y), x))

def rel.same(+ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  h: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b)) -> He.Same(x, z, t, m):
  match h:
    case Re.Rels{same, _, _, _, _, _}: same

def rel.one(+ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  h: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b)) -> Re.Agree(Re.flag(l, L.Who.one{}), a, ya, Re.ran(L.Who.one{}, ya, ra)):
  match h:
    case Re.Rels{_, one, _, _, _, _}: one

def rel.two(+ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  h: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b)) -> Re.Agree(Re.flag(l, L.Who.two{}), b, yb, Re.ran(L.Who.two{}, yb, rb)):
  match h:
    case Re.Rels{_, _, two, _, _, _}: two

def run.flag() -> F.Flag:
  F.Flag{True{}, False{}}

# the helper starts with the pulse p
def two.p(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +k2: L.Link, +ss: Rs(), -G: Lo.Fin -> Data, +zero: Zero(gg, G, r),
  +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), idle: {b == Ho.Act.idle{yb} : Ho.Act}, +e: Re.P(l, k2, L.Who.two{}, run.flag()), there: Fa.Says.are_there(ss, z),
  h: M.Ex(H.Pulse<I.X>, p => {Re.ran(L.Who.two{}, yb, Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z))) == Some{p} : Re.MX()}),
  go: After.two(n, gg, uu, f, r, t, m, x, a, Ne.Y{ya, yb, k2, z, la, ra, lb, Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z))}, G)) ->
  Goal(gg, 1n+uu, n, f, r, t, m, G, a, b, To.Top.launch(L.Launch{k2, Some{ss}}, L.Who.two{}, x, u => k => To.Top.one(u, k))):
  match h:
    case Tuple{+p, +ep}:
      +bs: T.Bytes() = Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z))
      +same: He.Same(x, z, t, m) = rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel)
      %Equal.sym(Ho.Act, b, Ho.Act.idle{yb}, idle) : Goal(gg, 1n+uu, n, f, r, t, m, G, a, _, To.Top.launch(L.Launch{k2, Some{ss}}, L.Who.two{}, x, u => k => To.Top.one(u, k)))
      +d => two.starts(n, gg, uu, f, r, t, m, x, a, yb, z, k2, ss, p, G, zero, there, same, ep, d, +k => le => dk =>
        go(k)(le)(Ho.Act.runs{yb, p})(Re.turn.two(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, k2, run.flag(), yb, z, lb, bs, t, m, x, Ho.Act.runs{yb, p}, e, same, Tuple{{==}, ep}, rel))(dk))

def one.p(+n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), +k2: L.Link, +ss: Rs(), -G: Lo.Fin -> Data, +zero: Zero(gg, G, r),
  +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), idle: {a == Ho.Act.idle{ya} : Ho.Act}, +e: Re.P(l, k2, L.Who.one{}, run.flag()), there: Fa.Says.are_there(ss, z),
  h: M.Ex(H.Pulse<I.X>, p => {Re.ran(L.Who.one{}, ya, Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z))) == Some{p} : Re.MX()}),
  go: After.one(n, gg, uu, f, r, t, m, x, b, Ne.Y{ya, yb, k2, z, la, Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z)), lb, rb}, G)) ->
  Goal(gg, 1n+uu, n, f, r, t, m, G, a, b, To.Top.launch(L.Launch{k2, Some{ss}}, L.Who.one{}, x, u => k => To.Top.out(u, k))):
  match h:
    case Tuple{+p, +ep}:
      +bs: T.Bytes() = Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z))
      +same: He.Same(x, z, t, m) = rel.same(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel)
      %Equal.sym(Ho.Act, a, Ho.Act.idle{ya}, idle) : Goal(gg, 1n+uu, n, f, r, t, m, G, _, b, To.Top.launch(L.Launch{k2, Some{ss}}, L.Who.one{}, x, u => k => To.Top.out(u, k)))
      +d => one.starts(n, gg, uu, f, r, t, m, x, b, ya, z, k2, ss, p, G, zero, there, same, ep, d, +k => le => dk =>
        go(k)(le)(Ho.Act.runs{ya, p})(Re.turn.one(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, k2, True{}, ya, z, la, bs, t, m, x, Ho.Act.runs{ya, p}, e, same, Tuple{{==}, ep}, rel))(dk))

# LEMMA: Top.say up to the start of main
def two.if(s: L.Launch, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), -G: Lo.Fin -> Data, +zero: Zero(gg, G, r),
  +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), start: Mo.Started(l, L.Who.two{}, s), there: Fa.Launch.is_there(s, z), fine: Fine(Ne.link(Ne.two.of(s, ya, yb, z, la, ra, lb, rb)), L.Who.two{}, yb, Ne.row.bytes(Ne.Launch.row(s), rb, z)),
  go: After.two(n, gg, uu, f, r, t, m, x, a, Ne.two.of(s, ya, yb, z, la, ra, lb, rb), G)) ->
  Goal(gg, 1n+uu, n, f, r, t, m, G, a, b, To.Top.launch(s, L.Who.two{}, x, u => k => To.Top.one(u, k))):
  match s start:
    case L.Launch{+k2, None{}} e: d => go(n)(K.le.refl(n))(b)(Re.move(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b, k2, e, rel))(w.less(gg, uu, n, d))
    case L.Launch{+k2, Some{+ss}} Tuple{+i, +e}:
      two.p(n, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, k2, ss, G, zero, rel,
        Re.idle(b, Re.flag(l, L.Who.two{}), yb, Re.ran(L.Who.two{}, yb, rb), i, rel.two(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel)), e, there,
        fine.some(k2, L.Who.two{}, yb, Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z)), Re.p.same(l, k2, L.Who.two{}, run.flag(), e), fine), go)

# LEMMA: Top.one up to the message
def one.if(s: L.Launch, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act,
  +ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), -G: Lo.Fin -> Data, +zero: Zero(gg, G, r),
  +rel: Re.Rel(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b), start: Mo.Started(l, L.Who.one{}, s), there: Fa.Launch.is_there(s, z), fine: Fine(Ne.link(Ne.one.of(s, ya, yb, z, la, ra, lb, rb)), L.Who.one{}, ya, Ne.row.bytes(Ne.Launch.row(s), ra, z)),
  go: After.one(n, gg, uu, f, r, t, m, x, b, Ne.one.of(s, ya, yb, z, la, ra, lb, rb), G)) ->
  Goal(gg, 1n+uu, n, f, r, t, m, G, a, b, To.Top.launch(s, L.Who.one{}, x, u => k => To.Top.out(u, k))):
  match s start:
    case L.Launch{+k2, None{}} e: d => go(n)(K.le.refl(n))(a)(Re.move(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b, k2, e, rel))(w.less(gg, uu, n, d))
    case L.Launch{+k2, Some{+ss}} Tuple{+i, +e}:
      one.p(n, gg, uu, f, r, t, m, x, a, b, ya, yb, l, z, la, ra, lb, rb, k2, ss, G, zero, rel,
        Re.idle(a, Re.flag(l, L.Who.one{}), ya, Re.ran(L.Who.one{}, ya, ra), i, rel.one(ya, yb, l, z, la, ra, lb, rb, t, m, x, a, b, rel)), e, there,
        fine.some(k2, L.Who.one{}, ya, Ro.Says.bytes(N.Says.of(~T.Bytes(), ~Nil{}, ss, z)), Re.p.same(l, k2, L.Who.one{}, run.flag(), e), fine), go)

# From the facts of the link
# --------------------------

def fine.one(+ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), h: Fa.Runs.fine(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Who.one{})) -> Fine(l, L.Who.one{}, ya, ra):
  %Mo.runs.is(l, L.Who.one{}) : {Bool.not(_) || Maybe.is_some(&2, H.Pulse<I.X>, Re.ran(L.Who.one{}, ya, ra)) == True{} : Bool}
  h

def fine.two(+ya: I.X, +yb: I.X, +l: L.Link, +z: N.Heap<T.Bytes()>, +la: List<&2, Ro.Spot>, +ra: T.Bytes(), +lb: List<&2, Ro.Spot>, +rb: T.Bytes(), h: Fa.Runs.fine(Ne.both(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, Nil{}), L.Who.two{})) -> Fine(l, L.Who.two{}, yb, rb):
  %Mo.runs.is(l, L.Who.two{}) : {Bool.not(_) || Maybe.is_some(&2, H.Pulse<I.X>, Re.ran(L.Who.two{}, yb, rb)) == True{} : Bool}
  h

# the start of main changes nothing for the helper
def flag.two(s: L.Launch, +l: L.Link, h: Mo.Started(l, L.Who.one{}, s)) -> {Re.flag(l, L.Who.two{}) == Re.flag(Ne.Launch.l(s), L.Who.two{}) : F.Flag}:
  match s h:
    case L.Launch{+m, None{}} e: Equal.sym(F.Flag, Re.flag(m, L.Who.two{}), Re.flag(l, L.Who.two{}), Equal.cong(F.Flags, F.Flag, p => Mo.at(p, L.Who.two{}), F.flags(m), F.flags(l), e))
    case L.Launch{+m, Some{_}} Tuple{_, e}: Equal.sym(F.Flag, Re.flag(m, L.Who.two{}), Re.flag(l, L.Who.two{}), Re.p.two(l, m, run.flag(), e))

def After.started(+n: Nat, +gg: Nat, +uu: Nat, -f: Ho.Fix, -r: Ho.Run, -t: C.Table, -m: M.Mem(), -x: N.Heap<H.Range>, -y: Ne.Y, -G: Lo.Fin -> Data) -> Type:
  @+k: Nat -> Le(k, n) -> @+a: Ho.Act -> @+b: Ho.Act -> Re.Rel(y, t, m, x, a, b) -> Goal(gg, uu, k, f, r, t, m, G, a, b, To.Top.out(Ne.link(y), x))

# LEMMA: Top.say starts what the pair starts
def starts(y: Ne.Y, +n: Nat, +gg: Nat, +uu: Nat, +f: Ho.Fix, +r: Ho.Run, +t: C.Table, +m: M.Mem(), +x: N.Heap<H.Range>, +a: Ho.Act, +b: Ho.Act, -G: Lo.Fin -> Data, +zero: Zero(gg, G, r), +rel: Re.Rel(y, t, m, x, a, b),
  there2: Fa.Launch.is_there(L.Link.launch(L.Link.clean(Ne.link(y)), L.Who.two{}), Ne.heap(y)), there1: Fa.Launch.is_there(L.Link.launch(Ne.link(Ne.two(y)), L.Who.one{}), Ne.heap(y)),
  fine1: Fa.Runs.fine(Ne.both(Ne.started(y), Nil{}), L.Who.one{}), fine2: Fa.Runs.fine(Ne.both(Ne.started(y), Nil{}), L.Who.two{}), go: After.started(n, gg, uu, f, r, t, m, x, Ne.started(y), G)) ->
  Goal(gg, 2n+uu, n, f, r, t, m, G, a, b, To.Top.starts(False{}, Ne.link(y), x)):
  match y:
    case Ne.Y{+ya, +yb, +l, +z, +la, +ra, +lb, +rb}:
      +c: L.Link = L.Link.clean(l)
      +s2: L.Launch = L.Link.launch(c, L.Who.two{})
      +l2: L.Link = Ne.Launch.l(s2)
      +rb2: T.Bytes() = Ne.row.bytes(Ne.Launch.row(s2), rb, z)
      +s1: L.Launch = L.Link.launch(l2, L.Who.one{})
      +l1: L.Link = Ne.Launch.l(s1)
      +ra2: T.Bytes() = Ne.row.bytes(Ne.Launch.row(s1), ra, z)
      two.if(s2, n, gg, 1n+uu, f, r, t, m, x, a, b, ya, yb, c, z, la, ra, lb, rb, G, zero, Re.move(Ne.Y{ya, yb, l, z, la, ra, lb, rb}, t, m, x, a, b, c, F.clean(l), rel), Mo.launch(c, L.Who.two{}), there2,
        (%Equal.sym(F.Flag, Re.flag(l2, L.Who.two{}), Re.flag(l1, L.Who.two{}), flag.two(s1, l2, Mo.launch(l2, L.Who.one{}))) : {Bool.not(Mo.Flag.runs(_)) || Maybe.is_some(&2, H.Pulse<I.X>, Re.ran(L.Who.two{}, yb, rb2)) == True{} : Bool};
          fine.two(ya, yb, l1, z, la, ra2, lb, rb2, fine2)),
        +k => le => +b2 => +rel2 => one.if(s1, k, gg, uu, f, r, t, m, x, a, b2, ya, yb, l2, z, la, ra, lb, rb2, G, zero, rel2, Mo.launch(l2, L.Who.one{}), there1, fine.one(ya, yb, l1, z, la, ra2, lb, rb2, fine1),
          +j => lj => +a2 => +rel1 => go(j)(K.le.trans(j, k, n, lj, le))(a2)(b2)(rel1)))
