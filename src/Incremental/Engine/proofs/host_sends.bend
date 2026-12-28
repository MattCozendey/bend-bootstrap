# The host: what it has after a step
# ==================================
#
# The patches Sent of a step (host_step) at one place: a part and a function that are among
# them, or that were there (row.sent, row.kept, fn.sent, fn.kept), and the heads, which come
# with each step (at.later, at.count), but for the start, which can stay (at.start).

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_whole.bend as W
import ../../../Shared/proofs/kit.bend as K
import ../spec.bend as Sp
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_sent.bend as S
import ./host_fns.bend as Fn
import ./host_join.bend as J
import ./host_step.bend as St
import ./host_same.bend as Sm

def Bs() -> Data:
  A.Bs()

# The heads touch no part and no function
# ---------------------------------------

def heads.part(t: Lk.Total, r: A.Row, -n: Nat, -p: U32, -k: Nat, -a: Nat, -qs: A.Patches(), -j: U32, -d: Bs()) -> {A.New(Lk.Heads.patches(t, n, p, k, a, qs), A.Row.kind(r), j, d) == A.New(qs, A.Row.kind(r), j, d) : Bs()}:
  match t r:
    case Lk.Total{Lk.Sum{_, _, _, _, _, _, _}, _} A.Row.types{}:
      {==}
    case Lk.Total{Lk.Sum{_, _, _, _, _, _, _}, _} A.Row.entries{}:
      {==}
    case Lk.Total{Lk.Sum{_, _, _, _, _, _, _}, _} A.Row.names{}:
      {==}

def start.part(b: Bool, s: Lk.Sum, r: A.Row, -n: Nat, -qs: A.Patches(), -j: U32, -d: Bs()) -> {A.New(Lk.Start.patch(b, s, n, qs), A.Row.kind(r), j, d) == A.New(qs, A.Row.kind(r), j, d) : Bs()}:
  match b s r:
    case True{} Lk.Sum{_, _, _, _, _, _, _} _:
      {==}
    case False{} Lk.Sum{_, _, _, _, _, _, _} A.Row.types{}:
      {==}
    case False{} Lk.Sum{_, _, _, _, _, _, _} A.Row.entries{}:
      {==}
    case False{} Lk.Sum{_, _, _, _, _, _, _} A.Row.names{}:
      {==}

def heads.fn(t: Lk.Total, -n: Nat, -p: U32, -k: Nat, -a: Nat, -qs: A.Patches(), -x: U32, -d: Bs()) -> {A.New(Lk.Heads.patches(t, n, p, k, a, qs), 70, x, d) == A.New(qs, 70, x, d) : Bs()}:
  match t:
    case Lk.Total{Lk.Sum{_, _, _, _, _, _, _}, _}:
      {==}

def start.fn(b: Bool, s: Lk.Sum, -n: Nat, -qs: A.Patches(), -x: U32, -d: Bs()) -> {A.New(Lk.Start.patch(b, s, n, qs), 70, x, d) == A.New(qs, 70, x, d) : Bs()}:
  match b s:
    case True{} Lk.Sum{_, _, _, _, _, _, _}:
      {==}
    case False{} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

def Same(+o: Lk.Linked, +l: Lk.Linked) -> Bool:
  Lk.Start.is_same(St.Old.sum(o), Lk.Total.sum(Lk.Linked.total(l)), Lk.Linked.size(o), Lk.Linked.size(l))

# the pieces after the patches of a step
def After(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces()) -> A.Pieces():
  Sp.Host.patches(St.Sent(deep, o, l, cs, hs), ps)

def at.part(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +r: A.Row, +j: U32) ->
  {Sp.Host.at(After(deep, o, l, cs, hs, ps), A.Row.kind(r), j) == A.New(St.Low(deep, o, l, cs, hs), A.Row.kind(r), j, Sp.Host.at(ps, A.Row.kind(r), j)) : Bs()}:
  +d = Sp.Host.at(ps, A.Row.kind(r), j)
  +q = St.Low(deep, o, l, cs, hs)
  Equal.trans(Bs(), Sp.Host.at(After(deep, o, l, cs, hs, ps), A.Row.kind(r), j), A.New(St.Sent(deep, o, l, cs, hs), A.Row.kind(r), j, d), A.New(q, A.Row.kind(r), j, d), A.at.patches(St.Sent(deep, o, l, cs, hs), ps, A.Row.kind(r), j),
    Equal.trans(Bs(), A.New(St.Sent(deep, o, l, cs, hs), A.Row.kind(r), j, d), A.New(St.Starts(o, l, q), A.Row.kind(r), j, d), A.New(q, A.Row.kind(r), j, d),
      heads.part(Lk.Linked.total(l), r, Lk.Linked.size(l), U32.inc(U32.inc(Lk.Linked.width(l))), Lk.Linked.funcs(l), Lk.Linked.alloc(l), St.Starts(o, l, q), j, d), start.part(Same(o, l), Lk.Total.sum(Lk.Linked.total(l)), r, Lk.Linked.size(l), q, j, d)))

def at.fn(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +x: U32) ->
  {Sp.Host.at(After(deep, o, l, cs, hs, ps), 70, x) == A.New(St.Low(deep, o, l, cs, hs), 70, x, Sp.Host.at(ps, 70, x)) : Bs()}:
  +d = Sp.Host.at(ps, 70, x)
  +q = St.Low(deep, o, l, cs, hs)
  Equal.trans(Bs(), Sp.Host.at(After(deep, o, l, cs, hs, ps), 70, x), A.New(St.Sent(deep, o, l, cs, hs), 70, x, d), A.New(q, 70, x, d), A.at.patches(St.Sent(deep, o, l, cs, hs), ps, 70, x),
    Equal.trans(Bs(), A.New(St.Sent(deep, o, l, cs, hs), 70, x, d), A.New(St.Starts(o, l, q), 70, x, d), A.New(q, 70, x, d),
      heads.fn(Lk.Linked.total(l), Lk.Linked.size(l), U32.inc(U32.inc(Lk.Linked.width(l))), Lk.Linked.funcs(l), Lk.Linked.alloc(l), St.Starts(o, l, q), x, d), start.fn(Same(o, l), Lk.Total.sum(Lk.Linked.total(l)), Lk.Linked.size(l), q, x, d)))

# Parts
# -----

# a patch for the place of q is q
def low.only(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +os: L.Parts(), +q: Lk.Part, f: L.Fair(St.Looks(deep, o, l, cs), W.All(deep, l), os), u: S.Uniq(W.All(deep, l), q)) -> A.Only(St.Low(deep, o, l, cs, hs), q, Lk.Linked.naming(l)):
  +n = Lk.Linked.naming(l)
  +r = St.Fns(o, l, hs)
  S.walk.only(St.Looks(deep, o, l, cs), n, r, W.All(deep, l), os, q, f, u, Fn.fns.only(r, q, n, Fn.homes.fns(Con{Nt.Home.rt{}, hs}, o, l, Nil{}, Unit{})))

# FACT: a part that is among the patches is there
def row.sent(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +r: A.Row, +q: Lk.Part, u: A.Only(St.Low(deep, o, l, cs, hs), q, Lk.Linked.naming(l)), s: {A.Sends(St.Low(deep, o, l, cs, hs), A.Index(q)) == True{} : Bool}) ->
  {Sp.Host.at(After(deep, o, l, cs, hs, ps), A.Row.kind(r), A.Index(q)) == A.Row.bytes(r, q, Lk.Linked.naming(l)) : Bs()}:
  +d = Sp.Host.at(ps, A.Row.kind(r), A.Index(q))
  Equal.trans(Bs(), Sp.Host.at(After(deep, o, l, cs, hs, ps), A.Row.kind(r), A.Index(q)), A.New(St.Low(deep, o, l, cs, hs), A.Row.kind(r), A.Index(q), d), A.Row.bytes(r, q, Lk.Linked.naming(l)),
    at.part(deep, o, l, cs, hs, ps, r, A.Index(q)), A.part.sent(St.Low(deep, o, l, cs, hs), r, q, Lk.Linked.naming(l), d, u, s))

# FACT: one that was there as the part p, in the style n, is still there
def row.kept(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +r: A.Row, +p: Lk.Part, +q: Lk.Part, +n: Lk.Naming, u: A.Only(St.Low(deep, o, l, cs, hs), q, Lk.Linked.naming(l)), +a: S.Alike(p, q), y: Sm.Names(p, q, n, Lk.Linked.naming(l)),
  h: {Sp.Host.at(ps, A.Row.kind(r), A.Index(p)) == A.Row.bytes(r, p, n) : Bs()}) -> {Sp.Host.at(After(deep, o, l, cs, hs, ps), A.Row.kind(r), A.Index(q)) == A.Row.bytes(r, q, Lk.Linked.naming(l)) : Bs()}:
  +w = A.Row.bytes(r, q, Lk.Linked.naming(l))
  +d = Sp.Host.at(ps, A.Row.kind(r), A.Index(q))
  +e = {(%Sm.alike.index(p, q, a) : {Sp.Host.at(ps, A.Row.kind(r), _) == w : Bs()}; Equal.trans(Bs(), Sp.Host.at(ps, A.Row.kind(r), A.Index(p)), A.Row.bytes(r, p, n), w, h, Sm.alike.row(r, p, q, n, Lk.Linked.naming(l), a, y))) : {d == w : Bs()}}
  Equal.trans(Bs(), Sp.Host.at(After(deep, o, l, cs, hs, ps), A.Row.kind(r), A.Index(q)), A.New(St.Low(deep, o, l, cs, hs), A.Row.kind(r), A.Index(q), d), w, at.part(deep, o, l, cs, hs, ps, r, A.Index(q)),
    (%Equal.sym(Bs(), d, w, e) : {A.New(St.Low(deep, o, l, cs, hs), A.Row.kind(r), A.Index(q), _) == w : Bs()}; A.part.same(St.Low(deep, o, l, cs, hs), r, q, Lk.Linked.naming(l), u)))

def part.sent(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +q: Lk.Part, +u: A.Only(St.Low(deep, o, l, cs, hs), q, Lk.Linked.naming(l)), +s: {A.Sends(St.Low(deep, o, l, cs, hs), A.Index(q)) == True{} : Bool}) -> J.Part.is(After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l)):
  (row.sent(deep, o, l, cs, hs, ps, A.Row.types{}, q, u, s), (row.sent(deep, o, l, cs, hs, ps, A.Row.entries{}, q, u, s), row.sent(deep, o, l, cs, hs, ps, A.Row.names{}, q, u, s)))

def part.kept(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +p: Lk.Part, +q: Lk.Part, +n: Lk.Naming, +u: A.Only(St.Low(deep, o, l, cs, hs), q, Lk.Linked.naming(l)), +a: S.Alike(p, q), +y: Sm.Names(p, q, n, Lk.Linked.naming(l)), h: J.Part.is(ps, p, n)) -> J.Part.is(After(deep, o, l, cs, hs, ps), q, Lk.Linked.naming(l)):
  (h1, w) = h
  (h2, h3) = w
  (row.kept(deep, o, l, cs, hs, ps, A.Row.types{}, p, q, n, u, a, y, h1), (row.kept(deep, o, l, cs, hs, ps, A.Row.entries{}, p, q, n, u, a, y, h2), row.kept(deep, o, l, cs, hs, ps, A.Row.names{}, p, q, n, u, a, y, h3)))

# Functions
# ---------

# FACT: a function that is among the patches is there
def fn.sent(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +x: U32, +w: Bs(), g: A.Gives(St.Low(deep, o, l, cs, hs), x, w), s: {A.Makes(St.Low(deep, o, l, cs, hs), x) == True{} : Bool}) -> {Sp.Host.at(After(deep, o, l, cs, hs, ps), 70, x) == w : Bs()}:
  +d = Sp.Host.at(ps, 70, x)
  Equal.trans(Bs(), Sp.Host.at(After(deep, o, l, cs, hs, ps), 70, x), A.New(St.Low(deep, o, l, cs, hs), 70, x, d), w, at.fn(deep, o, l, cs, hs, ps, x), A.fn.sent(St.Low(deep, o, l, cs, hs), x, w, d, g, s))

# FACT: and one that was there stays
def fn.kept(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +x: U32, +w: Bs(), g: A.Gives(St.Low(deep, o, l, cs, hs), x, w), h: {Sp.Host.at(ps, 70, x) == w : Bs()}) -> {Sp.Host.at(After(deep, o, l, cs, hs, ps), 70, x) == w : Bs()}:
  +d = Sp.Host.at(ps, 70, x)
  Equal.trans(Bs(), Sp.Host.at(After(deep, o, l, cs, hs, ps), 70, x), A.New(St.Low(deep, o, l, cs, hs), 70, x, d), w, at.fn(deep, o, l, cs, hs, ps, x),
    (%Equal.sym(Bs(), d, w, h) : {A.New(St.Low(deep, o, l, cs, hs), 70, x, _) == w : Bs()}; A.fn.same(St.Low(deep, o, l, cs, hs), x, w, g)))

# what the patches say of the number x, which no part has free
def low.gives(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +os: L.Parts(), +x: U32, +w: Bs(), f: L.Fair(St.Looks(deep, o, l, cs), W.All(deep, l), os), z: S.NotFree(W.All(deep, l), x), g: Fn.Homes.give(Con{Nt.Home.rt{}, hs}, l, x, w)) -> A.Gives(St.Low(deep, o, l, cs, hs), x, w):
  S.walk.gives(St.Looks(deep, o, l, cs), Lk.Linked.naming(l), St.Fns(o, l, hs), W.All(deep, l), os, x, w, f, z, Fn.homes.gives(Con{Nt.Home.rt{}, hs}, o, l, Nil{}, x, w, g, Unit{}))

# and of a free one
def low.fills(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +x: U32, g: Fn.Homes.give(Con{Nt.Home.rt{}, hs}, l, x, S.Filler())) -> A.Gives(St.Low(deep, o, l, cs, hs), x, S.Filler()):
  S.walk.fills(St.Looks(deep, o, l, cs), Lk.Linked.naming(l), St.Fns(o, l, hs), x, Fn.homes.gives(Con{Nt.Home.rt{}, hs}, o, l, Nil{}, x, S.Filler(), g, Unit{}))

# Heads
# -----

def low.low(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes()) -> A.Low(St.Low(deep, o, l, cs, hs)):
  S.walk.low(St.Looks(deep, o, l, cs), Lk.Linked.naming(l), St.Fns(o, l, hs), Fn.fns.low(St.Fns(o, l, hs), Fn.homes.fns(Con{Nt.Home.rt{}, hs}, o, l, Nil{}, Unit{})))

# The bytes of the heads are variables here: their normal form is very long

# what the host has at a head: the new one, or d for a start that stays
def Pick(b: Bool, h: A.Head, xs: Bs(), xt: Bs(), xc: Bs(), xn: Bs(), d: Bs()) -> Bs():
  match b h:
    case True{} A.Head.start{}:
      d
    case False{} A.Head.start{}:
      xs
    case _ A.Head.table{}:
      xt
    case _ A.Head.code{}:
      xc
    case _ A.Head.names{}:
      xn

# the pieces of the heads, the last one first. b: the start stays
def Five(b: Bool, +n: U32, +p: U32, +xs: Bs(), +xt: Bs(), +xc: Bs(), +xn: Bs(), +ps: A.Pieces()) -> A.Pieces():
  match b:
    case True{}:
      Con{Lk.Piece{72, 0, xn}, Con{Lk.Piece{67, 0, xc}, Con{Lk.Piece{69, 0, xt}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, n, Nil{}}, ps}}}}}
    case False{}:
      Con{Lk.Piece{65, 0, xs}, Con{Lk.Piece{72, 0, xn}, Con{Lk.Piece{67, 0, xc}, Con{Lk.Piece{69, 0, xt}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, n, Nil{}}, ps}}}}}}

def five.at(b: Bool, h: A.Head, +n: U32, +p: U32, +xs: Bs(), +xt: Bs(), +xc: Bs(), +xn: Bs(), +ps: A.Pieces()) -> {Sp.Host.at(Five(b, n, p, xs, xt, xc, xn, ps), A.Head.kind(h), 0) == Pick(b, h, xs, xt, xc, xn, Sp.Host.at(ps, 65, 0)) : Bs()}:
  match b h:
    case True{} A.Head.start{}:
      {==}
    case False{} A.Head.start{}:
      {==}
    case True{} A.Head.table{}:
      {==}
    case False{} A.Head.table{}:
      {==}
    case True{} A.Head.code{}:
      {==}
    case False{} A.Head.code{}:
      {==}
    case True{} A.Head.names{}:
      {==}
    case False{} A.Head.names{}:
      {==}

def five.count(b: Bool, fns: Bool, +n: U32, +p: U32, +xs: Bs(), +xt: Bs(), +xc: Bs(), +xn: Bs(), +ps: A.Pieces()) -> {Sp.Host.count(Five(b, n, p, xs, xt, xc, xn, ps), A.Count.kind(fns)) == Bool.pick(U32, fns, n, p) : U32}:
  match b fns:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# a patch goes before the rest as its pieces: no patch is opened
def patch.one(+x: Lk.Patch, +r: A.Patches(), +ps: A.Pieces()) -> {Sp.Host.patches(r, Sp.Host.pieces(Lk.Patch.pieces(x), ps)) == Sp.Host.patches(Con{x, r}, ps) : List<&2, Lk.Piece>}:
  {==}

# the five pieces, around any heads
def five.is(+n: U32, +p: U32, +xs: Bs(), +xt: Bs(), +xc: Bs(), +xn: Bs(), +r: A.Patches(), +ps: A.Pieces()) ->
  {Sp.Host.patches(r, Con{Lk.Piece{72, 0, xn}, Con{Lk.Piece{67, 0, xc}, Con{Lk.Piece{69, 0, xt}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, n, Nil{}}, ps}}}}}) == Sp.Host.patches(r, Five(True{}, n, p, xs, xt, xc, xn, ps)) : List<&2, Lk.Piece>}:
  {==}

# the pieces after the heads, but for the start. This opens the heads, whose normal form is
# long: so it does it once, for both cases of b
def heads.on(t: Lk.Total, +n: Nat, +p: U32, +k: Nat, +a: Nat, +r: A.Patches(), +ps: A.Pieces()) ->
  {Sp.Host.patches(Lk.Heads.patches(t, n, p, k, a, r), ps) ==
    Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, J.Head(A.Head.start{}, t, n, a, k), J.Head(A.Head.table{}, t, n, a, k), J.Head(A.Head.code{}, t, n, a, k), J.Head(A.Head.names{}, t, n, a, k), ps)) : List<&2, Lk.Piece>}:
  match t:
    case Lk.Total{Lk.Sum{+s0, +s1, +s2, +s3, +s4, +s5, +s6}, +z}:
      %K.heads.eq(Lk.Patch, Con{Lk.Patch.count{U32.from_nat(n), p}, Con{Lk.Patch.table{n, a, s2}, Con{Lk.Patch.code{n, s0}, Con{Lk.Patch.names{k, z}, r}}}}, Lk.Heads.patches(Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, p, k, a, r), {==}) : {Sp.Host.patches(_, ps) == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, J.Head(A.Head.start{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), ps)) : List<&2, Lk.Piece>}
      %patch.one(Lk.Patch.count{U32.from_nat(n), p}, Con{Lk.Patch.table{n, a, s2}, Con{Lk.Patch.code{n, s0}, Con{Lk.Patch.names{k, z}, r}}}, ps) : {_ == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, J.Head(A.Head.start{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), ps)) : List<&2, Lk.Piece>}
      %K.heads.eq(Lk.Piece, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}, Sp.Host.pieces(Lk.Patch.pieces(Lk.Patch.count{U32.from_nat(n), p}), ps), {==}) : {Sp.Host.patches(Con{Lk.Patch.table{n, a, s2}, Con{Lk.Patch.code{n, s0}, Con{Lk.Patch.names{k, z}, r}}}, _) == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, J.Head(A.Head.start{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), ps)) : List<&2, Lk.Piece>}
      %patch.one(Lk.Patch.table{n, a, s2}, Con{Lk.Patch.code{n, s0}, Con{Lk.Patch.names{k, z}, r}}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}) : {_ == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, J.Head(A.Head.start{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), ps)) : List<&2, Lk.Piece>}
      %K.heads.eq(Lk.Piece, Con{Lk.Piece{69, 0, Lk.Head.table(n, a, s2)}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}}, Sp.Host.pieces(Lk.Patch.pieces(Lk.Patch.table{n, a, s2}), Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}), {==}) : {Sp.Host.patches(Con{Lk.Patch.code{n, s0}, Con{Lk.Patch.names{k, z}, r}}, _) == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, J.Head(A.Head.start{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), ps)) : List<&2, Lk.Piece>}
      %patch.one(Lk.Patch.code{n, s0}, Con{Lk.Patch.names{k, z}, r}, Con{Lk.Piece{69, 0, Lk.Head.table(n, a, s2)}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}}) : {_ == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, J.Head(A.Head.start{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), ps)) : List<&2, Lk.Piece>}
      %K.heads.eq(Lk.Piece, Con{Lk.Piece{67, 0, Lk.Head.code(n, s0)}, Con{Lk.Piece{69, 0, Lk.Head.table(n, a, s2)}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}}}, Sp.Host.pieces(Lk.Patch.pieces(Lk.Patch.code{n, s0}), Con{Lk.Piece{69, 0, Lk.Head.table(n, a, s2)}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}}), {==}) : {Sp.Host.patches(Con{Lk.Patch.names{k, z}, r}, _) == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, J.Head(A.Head.start{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), ps)) : List<&2, Lk.Piece>}
      %patch.one(Lk.Patch.names{k, z}, r, Con{Lk.Piece{67, 0, Lk.Head.code(n, s0)}, Con{Lk.Piece{69, 0, Lk.Head.table(n, a, s2)}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}}}) : {_ == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, J.Head(A.Head.start{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), ps)) : List<&2, Lk.Piece>}
      %K.heads.eq(Lk.Piece, Con{Lk.Piece{72, 0, Lk.Head.names(k, z)}, Con{Lk.Piece{67, 0, Lk.Head.code(n, s0)}, Con{Lk.Piece{69, 0, Lk.Head.table(n, a, s2)}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}}}}, Sp.Host.pieces(Lk.Patch.pieces(Lk.Patch.names{k, z}), Con{Lk.Piece{67, 0, Lk.Head.code(n, s0)}, Con{Lk.Piece{69, 0, Lk.Head.table(n, a, s2)}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}}}), {==}) : {Sp.Host.patches(r, _) == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, J.Head(A.Head.start{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), ps)) : List<&2, Lk.Piece>}
      %K.heads.eq(Word(8n), Lk.Head.start(s4, n, s1), J.Head(A.Head.start{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), {==}) : {Sp.Host.patches(r, Con{Lk.Piece{72, 0, Lk.Head.names(k, z)}, Con{Lk.Piece{67, 0, Lk.Head.code(n, s0)}, Con{Lk.Piece{69, 0, Lk.Head.table(n, a, s2)}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}}}}) == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, _, J.Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), ps)) : List<&2, Lk.Piece>}
      %K.heads.eq(Word(8n), Lk.Head.table(n, a, s2), J.Head(A.Head.table{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), {==}) : {Sp.Host.patches(r, Con{Lk.Piece{72, 0, Lk.Head.names(k, z)}, Con{Lk.Piece{67, 0, Lk.Head.code(n, s0)}, Con{Lk.Piece{69, 0, Lk.Head.table(n, a, s2)}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}}}}) == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, Lk.Head.start(s4, n, s1), _, J.Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), ps)) : List<&2, Lk.Piece>}
      %K.heads.eq(Word(8n), Lk.Head.code(n, s0), J.Head(A.Head.code{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), {==}) : {Sp.Host.patches(r, Con{Lk.Piece{72, 0, Lk.Head.names(k, z)}, Con{Lk.Piece{67, 0, Lk.Head.code(n, s0)}, Con{Lk.Piece{69, 0, Lk.Head.table(n, a, s2)}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}}}}) == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, Lk.Head.start(s4, n, s1), Lk.Head.table(n, a, s2), _, J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), ps)) : List<&2, Lk.Piece>}
      %K.heads.eq(Word(8n), Lk.Head.names(k, z), J.Head(A.Head.names{}, Lk.Total{Lk.Sum{s0, s1, s2, s3, s4, s5, s6}, z}, n, a, k), {==}) : {Sp.Host.patches(r, Con{Lk.Piece{72, 0, Lk.Head.names(k, z)}, Con{Lk.Piece{67, 0, Lk.Head.code(n, s0)}, Con{Lk.Piece{69, 0, Lk.Head.table(n, a, s2)}, Con{Lk.Piece{80, p, Nil{}}, Con{Lk.Piece{78, U32.from_nat(n), Nil{}}, ps}}}}}) == Sp.Host.patches(r, Five(True{}, U32.from_nat(n), p, Lk.Head.start(s4, n, s1), Lk.Head.table(n, a, s2), Lk.Head.code(n, s0), _, ps)) : List<&2, Lk.Piece>}
      five.is(U32.from_nat(n), p, Lk.Head.start(s4, n, s1), Lk.Head.table(n, a, s2), Lk.Head.code(n, s0), Lk.Head.names(k, z), r, ps)

# the start comes after them
def start.on(t: Lk.Total, b: Bool, +n: Nat, +m: U32, +p: U32, +k: Nat, +a: Nat, +xt: Bs(), +xc: Bs(), +xn: Bs(), +qs: A.Patches(), +ps: A.Pieces()) ->
  {Sp.Host.patches(Lk.Start.patch(b, Lk.Total.sum(t), n, qs), Five(True{}, m, p, J.Head(A.Head.start{}, t, n, a, k), xt, xc, xn, ps)) == Sp.Host.patches(qs, Five(b, m, p, J.Head(A.Head.start{}, t, n, a, k), xt, xc, xn, ps)) : A.Pieces()}:
  match t b:
    case Lk.Total{Lk.Sum{_, _, _, _, _, _, _}, _} True{}:
      {==}
    case Lk.Total{Lk.Sum{_, _, _, _, _, _, _}, _} False{}:
      {==}

# the pieces after the heads and the start, which stays when b
def heads.pieces(+t: Lk.Total, +b: Bool, +n: Nat, +p: U32, +k: Nat, +a: Nat, +qs: A.Patches(), +ps: A.Pieces()) ->
  {Sp.Host.patches(Lk.Heads.patches(t, n, p, k, a, Lk.Start.patch(b, Lk.Total.sum(t), n, qs)), ps) ==
    Sp.Host.patches(qs, Five(b, U32.from_nat(n), p, J.Head(A.Head.start{}, t, n, a, k), J.Head(A.Head.table{}, t, n, a, k), J.Head(A.Head.code{}, t, n, a, k), J.Head(A.Head.names{}, t, n, a, k), ps)) : A.Pieces()}:
  %start.on(t, b, n, U32.from_nat(n), p, k, a, J.Head(A.Head.table{}, t, n, a, k), J.Head(A.Head.code{}, t, n, a, k), J.Head(A.Head.names{}, t, n, a, k), qs, ps) : {Sp.Host.patches(Lk.Heads.patches(t, n, p, k, a, Lk.Start.patch(b, Lk.Total.sum(t), n, qs)), ps) == _ : A.Pieces()}
  heads.on(t, n, p, k, a, Lk.Start.patch(b, Lk.Total.sum(t), n, qs), ps)

# the pieces after the patches of a step, before the parts
def Headed(+o: Lk.Linked, +l: Lk.Linked, +ps: A.Pieces()) -> A.Pieces():
  +t = Lk.Linked.total(l)
  +n = Lk.Linked.size(l)
  +a = Lk.Linked.alloc(l)
  +k = Lk.Linked.funcs(l)
  Five(Same(o, l), U32.from_nat(n), U32.inc(U32.inc(Lk.Linked.width(l))), J.Head(A.Head.start{}, t, n, a, k), J.Head(A.Head.table{}, t, n, a, k), J.Head(A.Head.code{}, t, n, a, k), J.Head(A.Head.names{}, t, n, a, k), ps)

def headed(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces()) -> {After(deep, o, l, cs, hs, ps) == Sp.Host.patches(St.Low(deep, o, l, cs, hs), Headed(o, l, ps)) : A.Pieces()}:
  heads.pieces(Lk.Linked.total(l), Same(o, l), Lk.Linked.size(l), U32.inc(U32.inc(Lk.Linked.width(l))), Lk.Linked.funcs(l), Lk.Linked.alloc(l), St.Low(deep, o, l, cs, hs), ps)

# a head after a step
def at.head(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +h: A.Head) -> {Sp.Host.at(After(deep, o, l, cs, hs, ps), A.Head.kind(h), 0) == Sp.Host.at(Headed(o, l, ps), A.Head.kind(h), 0) : Bs()}:
  +q = St.Low(deep, o, l, cs, hs)
  %Equal.sym(A.Pieces(), After(deep, o, l, cs, hs, ps), Sp.Host.patches(q, Headed(o, l, ps)), headed(deep, o, l, cs, hs, ps)) : {Sp.Host.at(_, A.Head.kind(h), 0) == Sp.Host.at(Headed(o, l, ps), A.Head.kind(h), 0) : Bs()}
  Equal.trans(Bs(), Sp.Host.at(Sp.Host.patches(q, Headed(o, l, ps)), A.Head.kind(h), 0), A.New(q, A.Head.kind(h), 0, Sp.Host.at(Headed(o, l, ps), A.Head.kind(h), 0)), Sp.Host.at(Headed(o, l, ps), A.Head.kind(h), 0),
    A.at.patches(q, Headed(o, l, ps), A.Head.kind(h), 0), A.head.same(q, h, Sp.Host.at(Headed(o, l, ps), A.Head.kind(h), 0), low.low(deep, o, l, cs, hs)))

# the heads but for the start
def Head.is_later(h: A.Head) -> Bool:
  match h:
    case A.Head.start{}:
      False{}
    case _:
      True{}

def pick.later(b: Bool, h: A.Head, t: Lk.Total, -n: Nat, -a: Nat, -k: Nat, -d: Bs(), e: {Head.is_later(h) == True{} : Bool}) -> {Pick(b, h, J.Head(A.Head.start{}, t, n, a, k), J.Head(A.Head.table{}, t, n, a, k), J.Head(A.Head.code{}, t, n, a, k), J.Head(A.Head.names{}, t, n, a, k), d) == J.Head(h, t, n, a, k) : Bs()}:
  match b h:
    case _ A.Head.start{}:
      K.ff({Pick(b, A.Head.start{}, J.Head(A.Head.start{}, t, n, a, k), J.Head(A.Head.table{}, t, n, a, k), J.Head(A.Head.code{}, t, n, a, k), J.Head(A.Head.names{}, t, n, a, k), d) == J.Head(A.Head.start{}, t, n, a, k) : Bs()}, e)
    case True{} A.Head.table{}:
      {==}
    case False{} A.Head.table{}:
      {==}
    case True{} A.Head.code{}:
      {==}
    case False{} A.Head.code{}:
      {==}
    case True{} A.Head.names{}:
      {==}
    case False{} A.Head.names{}:
      {==}

# FACT: a head after a step
def at.later(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +h: A.Head, e: {Head.is_later(h) == True{} : Bool}) -> J.Head.is(After(deep, o, l, cs, hs, ps), h, Lk.Linked.total(l), Lk.Linked.size(l), Lk.Linked.alloc(l), Lk.Linked.funcs(l)):
  +t = Lk.Linked.total(l)
  +n = Lk.Linked.size(l)
  +a = Lk.Linked.alloc(l)
  +k = Lk.Linked.funcs(l)
  +d = Sp.Host.at(ps, 65, 0)
  Equal.trans(Bs(), Sp.Host.at(After(deep, o, l, cs, hs, ps), A.Head.kind(h), 0), Sp.Host.at(Headed(o, l, ps), A.Head.kind(h), 0), J.Head(h, t, n, a, k), at.head(deep, o, l, cs, hs, ps, h),
    Equal.trans(Bs(), Sp.Host.at(Headed(o, l, ps), A.Head.kind(h), 0), Pick(Same(o, l), h, J.Head(A.Head.start{}, t, n, a, k), J.Head(A.Head.table{}, t, n, a, k), J.Head(A.Head.code{}, t, n, a, k), J.Head(A.Head.names{}, t, n, a, k), d), J.Head(h, t, n, a, k),
      five.at(Same(o, l), h, U32.from_nat(n), U32.inc(U32.inc(Lk.Linked.width(l))), J.Head(A.Head.start{}, t, n, a, k), J.Head(A.Head.table{}, t, n, a, k), J.Head(A.Head.code{}, t, n, a, k), J.Head(A.Head.names{}, t, n, a, k), ps), pick.later(Same(o, l), h, t, n, a, k, d, e)))

# FACT: and how many functions and parts there are
def at.count(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), +fns: Bool) -> {Sp.Host.count(After(deep, o, l, cs, hs, ps), A.Count.kind(fns)) == Bool.pick(U32, fns, U32.from_nat(Lk.Linked.size(l)), U32.inc(U32.inc(Lk.Linked.width(l)))) : U32}:
  +t = Lk.Linked.total(l)
  +n = Lk.Linked.size(l)
  +a = Lk.Linked.alloc(l)
  +k = Lk.Linked.funcs(l)
  +q = St.Low(deep, o, l, cs, hs)
  %Equal.sym(A.Pieces(), After(deep, o, l, cs, hs, ps), Sp.Host.patches(q, Headed(o, l, ps)), headed(deep, o, l, cs, hs, ps)) : {Sp.Host.count(_, A.Count.kind(fns)) == Bool.pick(U32, fns, U32.from_nat(n), U32.inc(U32.inc(Lk.Linked.width(l)))) : U32}
  Equal.trans(U32, Sp.Host.count(Sp.Host.patches(q, Headed(o, l, ps)), A.Count.kind(fns)), Sp.Host.count(Headed(o, l, ps), A.Count.kind(fns)), Bool.pick(U32, fns, U32.from_nat(n), U32.inc(U32.inc(Lk.Linked.width(l)))), A.count.same(q, fns, Headed(o, l, ps), low.low(deep, o, l, cs, hs)),
    five.count(Same(o, l), fns, U32.from_nat(n), U32.inc(U32.inc(Lk.Linked.width(l))), J.Head(A.Head.start{}, t, n, a, k), J.Head(A.Head.table{}, t, n, a, k), J.Head(A.Head.code{}, t, n, a, k), J.Head(A.Head.names{}, t, n, a, k), ps))

# The start
# ---------

# what the host has at the start of the program l
def Start(+l: Lk.Linked) -> Bs():
  J.Head(A.Head.start{}, Lk.Linked.total(l), Lk.Linked.size(l), Lk.Linked.alloc(l), Lk.Linked.funcs(l))

def start.eq(t: Lk.Total, v: Lk.Total, +m: Nat, +n: Nat, -a: Nat, -k: Nat, -b: Nat, -j: Nat, +e: {Lk.Start.is_same(Lk.Total.sum(t), Lk.Total.sum(v), m, n) == True{} : Bool}) -> {J.Head(A.Head.start{}, t, m, a, k) == J.Head(A.Head.start{}, v, n, b, j) : Bs()}:
  match t v:
    case Lk.Total{Lk.Sum{_, +x, _, _, +p, _, _}, _} Lk.Total{Lk.Sum{_, +y, _, _, +q, _, _}, _}:
      +e1 = K.and.l(Bool.and(Bool.not(Nat.is_eq(m, 0n)), Nat.is_eq(m, n)), Bool.and(Nat.is_eq(x, y), U32.is_eq(p, q)), e)
      +e2 = K.and.r(Bool.and(Bool.not(Nat.is_eq(m, 0n)), Nat.is_eq(m, n)), Bool.and(Nat.is_eq(x, y), U32.is_eq(p, q)), e)
      %K.eq.nat(m, n, K.and.r(Bool.not(Nat.is_eq(m, 0n)), Nat.is_eq(m, n), e1)) : {Lk.Head.start(p, m, x) == Lk.Head.start(q, _, y) : Bs()}
      %K.eq.nat(x, y, K.and.l(Nat.is_eq(x, y), U32.is_eq(p, q), e2)) : {Lk.Head.start(p, m, x) == Lk.Head.start(q, m, _) : Bs()}
      %Fn.u32.is(p, q, K.and.r(Nat.is_eq(x, y), U32.is_eq(p, q), e2)) : {Lk.Head.start(p, m, x) == Lk.Head.start(_, m, x) : Bs()}
      {==}

# FACT: when the linker finds it the same, it is
def start.same(+o: Lk.Linked, +l: Lk.Linked, e: {Same(o, l) == True{} : Bool}) -> {Start(o) == Start(l) : Bs()}:
  start.eq(Lk.Linked.total(o), Lk.Linked.total(l), Lk.Linked.size(o), Lk.Linked.size(l), Lk.Linked.alloc(o), Lk.Linked.funcs(o), Lk.Linked.alloc(l), Lk.Linked.funcs(l), e)

def zero.same(s: Lk.Sum, t: Lk.Sum, -n: Nat) -> {Lk.Start.is_same(s, t, 0n, n) == False{} : Bool}:
  match s t:
    case Lk.Sum{_, _, _, _, _, _, _} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

def none.same(+l: Lk.Linked) -> {Same(Lk.Linked.empty(), l) == False{} : Bool}:
  zero.same(St.Old.sum(Lk.Linked.empty()), Lk.Total.sum(Lk.Linked.total(l)), Lk.Linked.size(l))

def pick.start(b: Bool, -xs: Bs(), -xt: Bs(), -xc: Bs(), -xn: Bs(), +d: Bs(), e: {b == True{} : Bool} -> {d == xs : Bs()}) -> {Pick(b, A.Head.start{}, xs, xt, xc, xn, d) == xs : Bs()}:
  match b:
    case True{}:
      e({==})
    case False{}:
      {==}

# FACT: the start after a step, when the host had it where it stays
def at.start(+deep: Nat, +o: Lk.Linked, +l: Lk.Linked, +cs: Lk.Changes, +hs: Fn.Homes(), +ps: A.Pieces(), e: {Same(o, l) == True{} : Bool} -> {Sp.Host.at(ps, 65, 0) == Start(l) : Bs()}) -> {Sp.Host.at(After(deep, o, l, cs, hs, ps), 65, 0) == Start(l) : Bs()}:
  +t = Lk.Linked.total(l)
  +n = Lk.Linked.size(l)
  +a = Lk.Linked.alloc(l)
  +k = Lk.Linked.funcs(l)
  +d = Sp.Host.at(ps, 65, 0)
  Equal.trans(Bs(), Sp.Host.at(After(deep, o, l, cs, hs, ps), 65, 0), Sp.Host.at(Headed(o, l, ps), 65, 0), Start(l), at.head(deep, o, l, cs, hs, ps, A.Head.start{}),
    Equal.trans(Bs(), Sp.Host.at(Headed(o, l, ps), 65, 0), Pick(Same(o, l), A.Head.start{}, J.Head(A.Head.start{}, t, n, a, k), J.Head(A.Head.table{}, t, n, a, k), J.Head(A.Head.code{}, t, n, a, k), J.Head(A.Head.names{}, t, n, a, k), d), Start(l),
      five.at(Same(o, l), A.Head.start{}, U32.from_nat(n), U32.inc(U32.inc(Lk.Linked.width(l))), J.Head(A.Head.start{}, t, n, a, k), J.Head(A.Head.table{}, t, n, a, k), J.Head(A.Head.code{}, t, n, a, k), J.Head(A.Head.names{}, t, n, a, k), ps),
      pick.start(Same(o, l), J.Head(A.Head.start{}, t, n, a, k), J.Head(A.Head.table{}, t, n, a, k), J.Head(A.Head.code{}, t, n, a, k), J.Head(A.Head.names{}, t, n, a, k), d, e)))
