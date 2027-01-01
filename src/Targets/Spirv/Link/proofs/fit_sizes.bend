# The size of a first link
# ========================
#
# The linker adds up the sizes of the functions, numbers of 32 bits, and leaves room after boot. The fresh build counts the words.
# Under the limit no size wraps, so both tests say the same. And a program under the limit has no more pieces than 32 bits count.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/bools.bend as Bls
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/limits.bend as Li
import ../../../shared/label.bend as Lb
import ../../../shared/place.bend as Pl
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ../relocation.bend as Re
import ./cells_link.bend as L
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_moved.bend as M
import ./first_row.bend as Fi
import ./pieces.bend as P
import ./slot_sums.bend as Su

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Len(ws: P.Ws()) -> Nat:
  List.length(&2, Cd.Word32, ws)

def Body.len(b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, _, _, ws}:
      Len(ws)

def Lens(bs: Fi.Bodies()) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(Body.len(b), Lens(rest))

def Sizes(bs: Fi.Bodies()) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(R.Size(b), Sizes(rest))

# no function is empty
def Full(bs: Fi.Bodies()) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(Le(1n, Body.len(b)), Full(rest))

# The words of a link
# -------------------

def link.lens(bs: Fi.Bodies(), +ps: Pl.Places, +ls: Lb.Labels) -> {List.length(&2, U32, Lk.Bodies.link(bs, ps, ls)) == Lens(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, +k, +m, +ws}, +rest}:
      Equal.trans(Nat, List.length(&2, U32, Lk.Words.link(ws, ps, ls, Lk.Bodies.link(rest, ps, ls))), Nat.add(Len(ws), List.length(&2, U32, Lk.Bodies.link(rest, ps, ls))), Nat.add(Len(ws), Lens(rest)),
        Su.link.len(ws, ps, ls, Lk.Bodies.link(rest, ps, ls)),
        Equal.cong(Nat, Nat, x => Nat.add(Len(ws), x), List.length(&2, U32, Lk.Bodies.link(rest, ps, ls)), Lens(rest), link.lens(rest, ps, ls)))

# Sizes that do not wrap
# ----------------------

def le.parts(+a: Nat, +b: Nat, +c: Nat, +h: Le(Nat.add(a, b), c)) -> K.P2(Le(a, c), Le(b, c)):
  (K.le.trans(a, Nat.add(a, b), c, K.le.add(a, b), h), K.le.trans(b, Nat.add(a, b), c, K.le.right(a, b), h))

def exact.nat(+n: Nat, +u: U32, h: Le(n, U32.to_nat(u))) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  K.eq.nat(U32.to_nat(U32.from_nat(n)), n, Li.fits.le(n, U32.to_nat(u), h, Li.fits.u32(u)))

def size.exact(b: Cd.Body, +u: U32, +s: M.Sized([b]), +h: Le(Body.len(b), U32.to_nat(u))) -> {R.Size(b) == Body.len(b) : Nat}:
  match b s:
    case Cd.Body{+f, +k, +m, +ws} Tuple{+e, _}:
      %e : {U32.to_nat(_) == Len(ws) : Nat}
      exact.nat(Len(ws), u, h)

def sized.one(b: Cd.Body, +rest: Fi.Bodies(), s: M.Sized(Con{b, rest})) -> K.P2(M.Sized([b]), M.Sized(rest)):
  match b s:
    case Cd.Body{_, _, _, _} Tuple{e, more}:
      ((e, Unit{}), more)

def sizes.exact(bs: Fi.Bodies(), +u: U32, +s: M.Sized(bs), +h: Le(Lens(bs), U32.to_nat(u))) -> {Sizes(bs) == Lens(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +two = sized.one(b, rest, s)
      +le = le.parts(Body.len(b), Lens(rest), U32.to_nat(u), h)
      K.cong2(Nat, Nat, Nat, x => y => Nat.add(x, y), R.Size(b), Body.len(b), Sizes(rest), Lens(rest),
        size.exact(b, u, K.p2.fst(M.Sized([b]), M.Sized(rest), two), K.p2.fst(Le(Body.len(b), U32.to_nat(u)), Le(Lens(rest), U32.to_nat(u)), le)),
        sizes.exact(rest, u, K.p2.snd(M.Sized([b]), M.Sized(rest), two), K.p2.snd(Le(Body.len(b), U32.to_nat(u)), Le(Lens(rest), U32.to_nat(u)), le)))

def width.is(bs: Fi.Bodies(), +n: Nat) -> {Rl.Bodies.width(bs, n) == Nat.add(n, Sizes(bs)) : Nat}:
  match bs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n))
    case Con{+b, +rest}:
      Equal.trans(Nat, Rl.Bodies.width(rest, Nat.add(n, R.Size(b))), Nat.add(Nat.add(n, R.Size(b)), Sizes(rest)), Nat.add(n, Nat.add(R.Size(b), Sizes(rest))),
        width.is(rest, Nat.add(n, R.Size(b))), K.add.assoc(n, R.Size(b), Sizes(rest)))

# The words of a row
# ------------------

def sub.same(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      sub.same(p)

def pad.lens(b: Cd.Body, +n: Nat) -> {Body.len(Re.Body.pad(b, n)) == Nat.add(Body.len(b), n) : Nat}:
  match b:
    case Cd.Body{+f, +k, +m, +ws}:
      %Equal.sym(Nat, K.len(Cd.Word32, K.app(Cd.Word32, ws, L.Pad(n))), Nat.add(K.len(Cd.Word32, ws), K.len(Cd.Word32, L.Pad(n))), K.len.app(Cd.Word32, ws, L.Pad(n))) : {_ == Nat.add(Len(ws), n) : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(Len(ws), x), K.len(Cd.Word32, L.Pad(n)), n, Sa.pad.len(n))

def news.hole(bs: Fi.Bodies(), +j: Nat) -> {L.Hole(Fi.News(bs, j)) == 0n : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def cell.lens(+j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, +bs: Fi.Bodies(), +i: Nat) ->
  {Lens(L.Placed(Con{Rl.Cell{j, w, p, Some{b}}, Fi.News(bs, i)})) == Nat.add(Nat.add(Body.len(b), Nat.sub(w, R.Size(b))), Lens(L.Placed(Fi.News(bs, i)))) : Nat}:
  +g = Nat.sub(w, R.Size(b))
  +rest = Lens(L.Placed(Fi.News(bs, i)))
  %Equal.sym(Nat, L.Hole(Fi.News(bs, i)), 0n, news.hole(bs, i)) : {Nat.add(Body.len(Re.Body.pad(b, Nat.add(g, _))), rest) == Nat.add(Nat.add(Body.len(b), g), rest) : Nat}
  %Equal.sym(Nat, Nat.add(g, 0n), g, K.add.zero(g)) : {Nat.add(Body.len(Re.Body.pad(b, _)), rest) == Nat.add(Nat.add(Body.len(b), g), rest) : Nat}
  Equal.cong(Nat, Nat, x => Nat.add(x, rest), Body.len(Re.Body.pad(b, g)), Nat.add(Body.len(b), g), pad.lens(b, g))

def news.lens(bs: Fi.Bodies(), +j: Nat) -> {Lens(L.Placed(Fi.News(bs, j))) == Lens(bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +i = Nat.add(j, Rl.Body.pieces(b))
      %Equal.sym(Nat, Lens(L.Placed(Con{R.New(b, j), Fi.News(rest, i)})), Nat.add(Nat.add(Body.len(b), Nat.sub(R.Size(b), R.Size(b))), Lens(L.Placed(Fi.News(rest, i)))),
        cell.lens(j, R.Size(b), Rl.Body.pieces(b), b, rest, i)) : {_ == Nat.add(Body.len(b), Lens(rest)) : Nat}
      %Equal.sym(Nat, Nat.sub(R.Size(b), R.Size(b)), 0n, sub.same(R.Size(b))) : {Nat.add(Nat.add(Body.len(b), _), Lens(L.Placed(Fi.News(rest, i)))) == Nat.add(Body.len(b), Lens(rest)) : Nat}
      %Equal.sym(Nat, Nat.add(Body.len(b), 0n), Body.len(b), K.add.zero(Body.len(b))) : {Nat.add(_, Lens(L.Placed(Fi.News(rest, i)))) == Nat.add(Body.len(b), Lens(rest)) : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(Body.len(b), x), Lens(L.Placed(Fi.News(rest, i))), Lens(rest), news.lens(rest, i))

# The two tests
# -------------

# l, s: the words of boot and its size; t, z: the same of the other functions; m: the most that boot takes
def Width(room: Bool, m: Nat, s: Nat) -> Nat:
  Bool.pick(Nat, room, m, s)

def With(room: Bool, +l: Nat, +s: Nat, +t: Nat, +m: Nat) -> Nat:
  Nat.add(5n, Nat.add(Nat.add(l, Nat.sub(Width(room, m, s), s)), t))

def Bare(+l: Nat, +t: Nat) -> Nat:
  Nat.add(5n, Nat.add(l, t))

def less.gap(+room: Bool, +l: Nat, +s: Nat, +t: Nat, +m: Nat, +u: Nat, +h: Le(With(room, l, s, t, m), u)) -> Le(Bare(l, t), u):
  +g = Nat.sub(Width(room, m, s), s)
  K.le.trans(Nat.add(5n, Nat.add(l, t)), Nat.add(5n, Nat.add(Nat.add(l, g), t)), u,
    K.le.mono(5n, Nat.add(l, t), Nat.add(Nat.add(l, g), t),
      (%K.add.comm(t, l) : Le(_, Nat.add(Nat.add(l, g), t)); %K.add.comm(t, Nat.add(l, g)) : Le(Nat.add(t, l), _); K.le.mono(t, l, Nat.add(l, g), K.le.add(l, g)))), h)

def more.gap(room: Bool, +l: Nat, +s: Nat, +t: Nat, +z: Nat, +m: Nat, +u: Nat, +er: {Nat.is_le(Nat.add(Nat.add(5n, m), z), u) == room : Bool},
  +el: {s == l : Nat}, +et: {z == t : Nat}, +sm: Le(s, m), +h: Le(Bare(l, t), u)) -> Le(With(room, l, s, t, m), u):
  match room:
    case True{}:
      %el : Le(Nat.add(5n, Nat.add(Nat.add(_, Nat.sub(m, s)), t)), u)
      %Equal.sym(Nat, Nat.add(s, Nat.sub(m, s)), m, K.le.sub(s, m, sm)) : Le(Nat.add(5n, Nat.add(_, t)), u)
      %et : Le(Nat.add(5n, Nat.add(m, _)), u)
      er
    case False{}:
      %Equal.sym(Nat, Nat.sub(s, s), 0n, sub.same(s)) : Le(Nat.add(5n, Nat.add(Nat.add(l, _), t)), u)
      %Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)) : Le(Nat.add(5n, Nat.add(_, t)), u)
      h

def more.room(+room: Bool, +boot: Cd.Body, +bs: Fi.Bodies(), +m: Nat, +u: U32, +er: {Nat.is_le(Nat.add(Nat.add(5n, m), Sizes(bs)), U32.to_nat(u)) == room : Bool},
  +sb: M.Sized([boot]), +sm: Le(R.Size(boot), m), +s: M.Sized(bs), +h: Le(Bare(Body.len(boot), Lens(bs)), U32.to_nat(u))) -> Le(With(room, Body.len(boot), R.Size(boot), Lens(bs), m), U32.to_nat(u)):
  +l = Body.len(boot)
  +t = Lens(bs)
  +v = U32.to_nat(u)
  +low = K.le.trans(Nat.add(l, t), Nat.add(5n, Nat.add(l, t)), v, K.le.right(5n, Nat.add(l, t)), h)
  +two = le.parts(l, t, v, low)
  more.gap(room, l, R.Size(boot), t, Sizes(bs), m, v, er, size.exact(boot, u, sb, K.p2.fst(Le(l, v), Le(t, v), two)), sizes.exact(bs, u, s, K.p2.snd(Le(l, v), Le(t, v), two)), sm, h)

# FACT: the room after boot never decides if a program fits
def room.same(+room: Bool, +boot: Cd.Body, +bs: Fi.Bodies(), +m: Nat, +u: U32, +er: {Nat.is_le(Nat.add(Nat.add(5n, m), Sizes(bs)), U32.to_nat(u)) == room : Bool},
  +sb: M.Sized([boot]), +sm: Le(R.Size(boot), m), +s: M.Sized(bs)) ->
  {Nat.is_le(With(room, Body.len(boot), R.Size(boot), Lens(bs), m), U32.to_nat(u)) == Nat.is_le(Bare(Body.len(boot), Lens(bs)), U32.to_nat(u)) : Bool}:
  +l = Body.len(boot)
  +t = Lens(bs)
  +v = U32.to_nat(u)
  Bls.same(Nat.is_le(With(room, l, R.Size(boot), t, m), v), Nat.is_le(Bare(l, t), v),
    h => less.gap(room, l, R.Size(boot), t, m, v, h),
    h => more.room(room, boot, bs, m, u, er, sb, sm, s, h))

# How many pieces
# ---------------

def more.word(+rest: P.Ws(), +h: Le(Rl.Pieces.count(rest, 1n), 1n+Nat.double(Len(rest)))) -> Le(Rl.Pieces.count(rest, 1n), 1n+Nat.double(1n+Len(rest))):
  +c = Rl.Pieces.count(rest, 1n)
  +d : Nat = 1n+Nat.double(Len(rest))
  K.le.trans(c, d, Nat.add(2n, d), h, K.le.right(2n, d))

def count.words(ws: P.Ws()) -> Le(Rl.Pieces.count(ws, 1n), 1n+Nat.double(Len(ws))):
  match ws:
    case Nil{}:
      {==}
    case Con{Cd.Word32.fn{_}, +rest}:
      %Equal.sym(Nat, Rl.Pieces.count(rest, 1n+2n), Nat.add(2n, Rl.Pieces.count(rest, 1n)), R.count.add(2n, rest)) : Le(_, 1n+Nat.double(1n+Len(rest)))
      K.le.mono(2n, Rl.Pieces.count(rest, 1n), 1n+Nat.double(Len(rest)), count.words(rest))
    case Con{Cd.Word32.k{_}, +rest}:
      more.word(rest, count.words(rest))
    case Con{Cd.Word32.label{_}, +rest}:
      more.word(rest, count.words(rest))
    case Con{Cd.Word32.high{_, _}, +rest}:
      more.word(rest, count.words(rest))

# four times n
def Four(n: Nat) -> Nat:
  Nat.double(Nat.double(n))

def four.add(+a: Nat, +b: Nat) -> {Four(Nat.add(a, b)) == Nat.add(Four(a), Four(b)) : Nat}:
  %Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Dou.double.add(a, b)) : {Nat.double(_) == Nat.add(Four(a), Four(b)) : Nat}
  Dou.double.add(Nat.double(a), Nat.double(b))

def twice.le(n: Nat) -> Le(n, Nat.double(n)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.le.succ(p, Nat.double(p), twice.le(p))

def four.words(n: Nat, h: Le(1n, n)) -> Le(1n+Nat.double(n), Four(n)):
  match n:
    case 0n:
      K.ff(Le(1n+Nat.double(0n), Four(0n)), h)
    case 1n++p:
      +d = Nat.double(p)
      K.le.mono(3n, d, Nat.add(1n, Nat.double(d)), K.le.trans(d, Nat.double(d), Nat.add(1n, Nat.double(d)), twice.le(d), K.le.right(1n, Nat.double(d))))

def pieces.four(b: Cd.Body, +f: Le(1n, Body.len(b))) -> Le(Rl.Body.pieces(b), Four(Body.len(b))):
  match b:
    case Cd.Body{_, _, _, +ws}:
      K.le.trans(Rl.Pieces.count(ws, 1n), 1n+Nat.double(Len(ws)), Four(Len(ws)), count.words(ws), four.words(Len(ws), f))

def le.both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +h: Le(a, b), +g: Le(c, d)) -> Le(Nat.add(a, c), Nat.add(b, d)):
  K.le.trans(Nat.add(a, c), Nat.add(a, d), Nat.add(b, d), K.le.mono(a, c, d, g),
    (%K.add.comm(d, a) : Le(_, Nat.add(b, d)); %K.add.comm(d, b) : Le(Nat.add(d, a), _); K.le.mono(d, a, b, h)))

def end.four(bs: Fi.Bodies(), +j: Nat, +x: Nat, +h: Le(j, Four(x)), +f: Full(bs)) -> Le(Fi.End(bs, j), Four(Nat.add(x, Lens(bs)))):
  match bs:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(x, 0n), x, K.add.zero(x)) : Le(j, Four(_))
      h
    case Con{+b, +rest}:
      +p = Rl.Body.pieces(b)
      +l = Body.len(b)
      %K.add.assoc(x, l, Lens(rest)) : Le(Fi.End(rest, Nat.add(j, p)), Four(_))
      end.four(rest, Nat.add(j, p), Nat.add(x, l),
        (%Equal.sym(Nat, Four(Nat.add(x, l)), Nat.add(Four(x), Four(l)), four.add(x, l)) : Le(Nat.add(j, p), _);
          le.both(j, Four(x), p, Four(l), h, pieces.four(b, K.p2.fst(Le(1n, l), Full(rest), f)))),
        K.p2.snd(Le(1n, l), Full(rest), f))

# a limit below 2^30: its two high bits are zero
def low.fits(+u: U32, +y: Word(30n), e: {u == U32{Sd.Word.pad(30n, 2n, y)} : U32}) -> {N.fits(30n, U32.to_nat(u)) == True{} : Bool}:
  %Equal.sym(U32, u, U32{Sd.Word.pad(30n, 2n, y)}, e) : {N.fits(30n, U32.to_nat(_)) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(30n, 2n, y)), N.to(30n, y), N.to.pad(30n, 2n, y)) : {N.fits(30n, _) == True{} : Bool}
  Dou.fits.to(30n, y)

def High(u: U32) -> Word(30n):
  match u:
    case U32{w}:
      Sd.Word.low(30n, 2n, w)

# FACT: a program under the limit has so few pieces that 32 bits count them
def pieces.fit(+boot: Cd.Body, +bs: Fi.Bodies(), +u: U32, +e: {u == U32{Sd.Word.pad(30n, 2n, High(u))} : U32}, +fb: Le(1n, Body.len(boot)), +f: Full(bs), +h: Le(Bare(Body.len(boot), Lens(bs)), U32.to_nat(u))) ->
  {Nt.Nat.fits(Fi.End(bs, Rl.Body.pieces(boot))) == True{} : Bool}:
  +l = Body.len(boot)
  +n = Nat.add(l, Lens(bs))
  +v = U32.to_nat(u)
  +end = Fi.End(bs, Rl.Body.pieces(boot))
  Li.fits.le(end, Four(v),
    K.le.trans(end, Four(n), Four(v), end.four(bs, Rl.Body.pieces(boot), l, pieces.four(boot, fb), f), Dou.times2.le(2n, n, v, K.le.trans(n, Nat.add(5n, n), v, K.le.right(5n, n), h))),
    Li.fits.back(Four(v), Dou.fits.times2(2n, 30n, v, low.fits(u, High(u), e))))
