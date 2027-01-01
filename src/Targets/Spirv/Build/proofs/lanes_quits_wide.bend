# What a turn that fails has written, wider
# =========================================
#
# Behind a collection (Settles.law of ./lanes_fails_law.bend) the turn writes more than the link 87 (Words of ./lanes_fail_writes.bend): the link 88, which counts the collections, and the two words of the lane's watched
# frames that count. ps: these two words, or none. ./lanes_quits_law.bend takes the turn in this wider form, so that both laws are uses of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_saved_memory.bend as Me2
import ./lanes_own_view.bend as O
import ./lanes_state.bend as S
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_alike.bend as Ak
import ./lanes_turn_keeps.bend as Tk
import ./lanes_rest_word.bend as Rw
import ./lanes_own_zones.bend as Oz
import ../../Machine/proofs/together.bend as Tt2
import ./lanes_rest_view.bend as V
import ./lanes_fail_writes.bend as Fw

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Ps() -> Data:
  List<&2, U32>

def Link(+b: U32, +rl: U32, +i: U32) -> U32:
  U32.add(b, U32.add(rl, i))

# one zone for each word of the cells
def Cells(ks: Ps()) -> Zo.Zones():
  match ks:
    case Nil{}:
      Nil{}
    case Con{+j, rest}:
      Con{Zo.Zone{True{}, 1, U32.to_nat(j), 1n}, Cells(rest)}

def Words(+b: U32, +rl: U32, +ps: Ps()) -> Zo.Zones():
  Con{Zo.Zone{True{}, 0, U32.to_nat(Link(b, rl, G.At.full())), 1n}, Con{Zo.Zone{True{}, 0, U32.to_nat(Link(b, rl, G.At.count())), 1n}, Cells(ps)}}

# More zones
# ----------

def pin(a: Nat, n: Nat, h: Yes(Nat.is_le(a, n) && Nat.is_lt(n, Nat.add(a, 1n)))) -> {a == n : Nat}:
  match a n:
    case 0n 0n:
      {==}
    case 0n 1n+(+m):
      K.ft({0n == 1n+m : Nat}, Equal.sym(Bool, False{}, True{}, K.lt.le(1n+m, 1n, h)))
    case 1n+a 0n:
      K.ft({1n+a == 0n : Nat}, Equal.sym(Bool, False{}, True{}, h))
    case 1n+(+a) 1n+(+m):
      Equal.cong(Nat, Nat, k => 1n+k, a, m, pin(a, m, h))

# the one word of a zone is in zs
def one(+c: U32, +w: U32, +b: U32, +i: U32, +zs: Zo.Zones(), +o: Yes(Tt.Writes(zs, c, w)), +h: Yes(U32.is_eq(b, c) && (Nat.is_le(U32.to_nat(w), U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(U32.to_nat(w), 1n))))) -> Yes(Tt.Writes(zs, b, i)):
  +j = Nat.is_le(U32.to_nat(w), U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(U32.to_nat(w), 1n))
  %Equal.sym(U32, b, c, Q.eq.of(b, c, K.and.l(U32.is_eq(b, c), j, h))) : Yes(Tt.Writes(zs, _, i))
  %Rw.num.eq(w, i, pin(U32.to_nat(w), U32.to_nat(i), K.and.r(U32.is_eq(b, c), j, h))) : Yes(Tt.Writes(zs, c, _))
  o

def cells(ps: Ps(), +zs: Zo.Zones(), +b: U32, +i: U32, a: Tk.Cells.in(ps, zs), +h: Yes(Tt.Writes(Cells(ps), b, i))) -> Yes(Tt.Writes(zs, b, i)):
  match ps a:
    case Nil{} _:
      K.ff(Yes(Tt.Writes(zs, b, i)), h)
    case Con{+j, +rest} Tuple{+o, +r}:
      +t = U32.is_eq(b, 1) && (Nat.is_le(U32.to_nat(j), U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(U32.to_nat(j), 1n)))
      Fw.or.case(t, Tt.Writes(Cells(rest), b, i), Yes(Tt.Writes(zs, b, i)), h, +q => one(1, j, b, i, zs, o, q), +q => cells(rest, zs, b, i, r, q))

# the words of the turn are in zs
def In(+b: U32, +rl: U32, +ps: Ps(), +zs: Zo.Zones()) -> Data:
  Gc.And(Yes(Tt.Writes(zs, 0, Link(b, rl, G.At.full()))), Gc.And(Yes(Tt.Writes(zs, 0, Link(b, rl, G.At.count()))), Tk.Cells.in(ps, zs)))

def lift(+b: U32, +rl: U32, +ps: Ps(), +zs: Zo.Zones(), +c: U32, +i: U32, a: In(b, rl, ps, zs), +h: Yes(Tt.Writes(Words(b, rl, ps), c, i))) -> Yes(Tt.Writes(zs, c, i)):
  match a:
    case Tuple{+x, Tuple{+y, +z}}:
      +f = U32.to_nat(Link(b, rl, G.At.full()))
      +g = U32.to_nat(Link(b, rl, G.At.count()))
      +n = U32.to_nat(i)
      +t = U32.is_eq(c, 0) && (Nat.is_le(f, n) && Nat.is_lt(n, Nat.add(f, 1n)))
      +u = U32.is_eq(c, 0) && (Nat.is_le(g, n) && Nat.is_lt(n, Nat.add(g, 1n)))
      Fw.or.case(t, u || Tt.Writes(Cells(ps), c, i), Yes(Tt.Writes(zs, c, i)), h, +q => one(0, Link(b, rl, G.At.full()), c, i, zs, x, q),
        +q => Fw.or.case(u, Tt.Writes(Cells(ps), c, i), Yes(Tt.Writes(zs, c, i)), q, +p => one(0, Link(b, rl, G.At.count()), c, i, zs, y, p), +p => cells(ps, zs, c, i, z, p)))

def puts.in(ps: O.Ps(), +b: U32, +rl: U32, +qs: Ps(), +zs: Zo.Zones(), +a: In(b, rl, qs, zs), h: Sa.Puts.in(ps, Words(b, rl, qs))) -> Sa.Puts.in(ps, zs):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Nc.Note{+c, +i, +x}, +rest} Tuple{+o, r}:
      (lift(b, rl, qs, zs, c, i, a, o), puts.in(rest, b, rl, qs, zs, a, r))

# LEMMA: the writes of the turn are writes in zs
def from(+b: U32, +rl: U32, +ps: Ps(), +zs: Zo.Zones(), +v: Mm.Buffers, +u: Mm.Buffers, +a: In(b, rl, ps, zs), h: Sa.From(Words(b, rl, ps), v, u)) -> Sa.From(zs, v, u):
  match h:
    case Tuple{+qs, Tuple{+e, g}}:
      (qs, (e, puts.in(qs, b, rl, ps, zs, a, g)))

# The buffers before and behind it
# --------------------------------

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# a write to the cells. One to control is put of ./lanes_alike.bend
def put.cell(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +i: U32, +x: U32, +o: Yes(Tt.Writes(zs, 1, i)), +w: {Me.Write(z, 1, i, x) == Some{y} : Maybe<&2, Mm.Buffers>}) -> Sa.Like(zs, z, y):
  (Inl{Equal.sym(Mb(), Mm.Buffers.at(y, 0), Mm.Buffers.at(z, 0), Sc.buffer.keep(z, 1, i, x, y, 0, {==}, w))},
    (Inr{(Tk.on(zs, 1, i, o), (Equal.sym(Maybe<&2, U32>, W.Size(y, 1), W.Size(z, 1), W.size(z, 1, i, x, y, 1, w)), Ak.put.words(Sa.Long(z, 1), zs, z, y, 1, i, x, o, w)))},
      (Inl{Equal.sym(Mb(), Mm.Buffers.at(y, 2), Mm.Buffers.at(z, 2), Sc.buffer.keep(z, 1, i, x, y, 2, {==}, w))}, Inl{Equal.sym(Mb(), Mm.Buffers.at(y, 3), Mm.Buffers.at(z, 3), Sc.buffer.keep(z, 1, i, x, y, 3, {==}, w))})))

def cells.one(ps: Ps(), +b: U32, +i: U32, +h: Yes(Tt.Writes(Cells(ps), b, i))) -> Yes(U32.is_eq(b, 1)):
  match ps:
    case Nil{}:
      K.ff(Yes(U32.is_eq(b, 1)), h)
    case Con{+j, +rest}:
      +q = Nat.is_le(U32.to_nat(j), U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(U32.to_nat(j), 1n))
      Fw.or.case(U32.is_eq(b, 1) && q, Tt.Writes(Cells(rest), b, i), Yes(U32.is_eq(b, 1)), h, +t => K.and.l(U32.is_eq(b, 1), q, t), +t => cells.one(rest, b, i, t))

# the turn writes to control and to the cells only
def sides(+c: U32, +i: U32, +b: U32, +rl: U32, +ps: Ps(), +h: Yes(Tt.Writes(Words(b, rl, ps), c, i))) -> Gc.Alt(Yes(U32.is_eq(c, 0)), Yes(U32.is_eq(c, 1))):
  +f = U32.to_nat(Link(b, rl, G.At.full()))
  +g = U32.to_nat(Link(b, rl, G.At.count()))
  +n = U32.to_nat(i)
  +p = Nat.is_le(f, n) && Nat.is_lt(n, Nat.add(f, 1n))
  +q = Nat.is_le(g, n) && Nat.is_lt(n, Nat.add(g, 1n))
  Fw.or.case(U32.is_eq(c, 0) && p, (U32.is_eq(c, 0) && q) || Tt.Writes(Cells(ps), c, i), Gc.Alt(Yes(U32.is_eq(c, 0)), Yes(U32.is_eq(c, 1))), h, +t => Inl{K.and.l(U32.is_eq(c, 0), p, t)},
    +t => Fw.or.case(U32.is_eq(c, 0) && q, Tt.Writes(Cells(ps), c, i), Gc.Alt(Yes(U32.is_eq(c, 0)), Yes(U32.is_eq(c, 1))), t, +s => Inl{K.and.l(U32.is_eq(c, 0), q, s)}, +s => Inr{cells.one(ps, c, i, s)}))

def put(+c: U32, +i: U32, +x: U32, +zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +w: {Me.Write(z, c, i, x) == Some{y} : Maybe<&2, Mm.Buffers>}, +o: Yes(Tt.Writes(zs, c, i)), s: Gc.Alt(Yes(U32.is_eq(c, 0)), Yes(U32.is_eq(c, 1)))) -> Sa.Like(zs, z, y):
  match s:
    case Inl{+e}:
      +q = {Q.eq.of(c, 0, e) : {c == 0 : U32}}
      Ak.put(zs, z, y, i, x, (%q : Yes(Tt.Writes(zs, _, i)); o), (%q : {Me.Write(z, _, i, x) == Some{y} : Maybe<&2, Mm.Buffers>}; w))
    case Inr{+e}:
      +q = {Q.eq.of(c, 1, e) : {c == 1 : U32}}
      put.cell(zs, z, y, i, x, (%q : Yes(Tt.Writes(zs, _, i)); o), (%q : {Me.Write(z, _, i, x) == Some{y} : Maybe<&2, Mm.Buffers>}; w))

def mid(m: O.Ms(), +rest: O.Ps(), +c: U32, +i: U32, +x: U32, +zs: Zo.Zones(), +z: Mm.Buffers, +u: Mm.Buffers, +e: {Me.Write(z, c, i, x) == m : O.Ms()}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, k => O.Puts(rest, k)) == Some{u} : O.Ms()}, +o: Yes(Tt.Writes(zs, c, i)), s: Gc.Alt(Yes(U32.is_eq(c, 0)), Yes(U32.is_eq(c, 1))),
  next: @+k: Mm.Buffers -> {O.Puts(rest, k) == Some{u} : O.Ms()} -> Sa.Like(zs, k, u)) -> Sa.Like(zs, z, u):
  match m:
    case None{}:
      K.none.some(Mm.Buffers, Sa.Like(zs, z, u), u, h)
    case Some{+k}:
      Ak.then(zs, z, k, u, put(c, i, x, zs, z, k, e, o, s), next(k)(h))

def puts(qs: O.Ps(), +b: U32, +rl: U32, +ps: Ps(), +zs: Zo.Zones(), +z: Mm.Buffers, +u: Mm.Buffers, +a: In(b, rl, ps, zs), h: {O.Puts(qs, z) == Some{u} : O.Ms()}, g: Sa.Puts.in(qs, Words(b, rl, ps))) -> Sa.Like(zs, z, u):
  match qs g:
    case Nil{} _:
      %K.some.inj(Mm.Buffers, z, u, h) : Sa.Like(zs, z, _)
      Pl.like.self(zs, z)
    case Con{Nc.Note{+c, +i, +x}, +rest} Tuple{+o, r}:
      mid(Me.Write(z, c, i, x), rest, c, i, x, zs, z, u, {==}, h, lift(b, rl, ps, zs, c, i, a, o), sides(c, i, b, rl, ps, o), +k => q => puts(rest, b, rl, ps, zs, k, u, a, q, r))

# LEMMA: the turn that fails
def turn(+b: U32, +rl: U32, +ps: Ps(), +zs: Zo.Zones(), +z: Mm.Buffers, +u: Mm.Buffers, +a: In(b, rl, ps, zs), h: Sa.From(Words(b, rl, ps), z, u)) -> Sa.Like(zs, z, u):
  match h:
    case Tuple{+qs, Tuple{+e, g}}:
      puts(qs, b, rl, ps, zs, z, u, a, e, g)

# The turn of Quits
# -----------------

def or.l(a: Bool, +b: Bool, h: Yes(a)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(False{} || b), h)

def or.r(a: Bool, +b: Bool, +h: Yes(b)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def few.in(ps: O.Ps(), +b: U32, +rl: U32, +qs: Ps(), h: Sa.Puts.in(ps, Fw.Words(b, rl))) -> Sa.Puts.in(ps, Words(b, rl, qs)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Nc.Note{+c, +i, +x}, +rest} Tuple{+o, r}:
      +f = U32.to_nat(Link(b, rl, G.At.full()))
      +g = U32.to_nat(Link(b, rl, G.At.count()))
      +n = U32.to_nat(i)
      +t = U32.is_eq(c, 0) && (Nat.is_le(f, n) && Nat.is_lt(n, Nat.add(f, 1n)))
      (Fw.or.case(t, False{}, Yes(Tt.Writes(Words(b, rl, qs), c, i)), o, +q => or.l(t, (U32.is_eq(c, 0) && (Nat.is_le(g, n) && Nat.is_lt(n, Nat.add(g, 1n)))) || Tt.Writes(Cells(qs), c, i), q), q => K.ff(Yes(Tt.Writes(Words(b, rl, qs), c, i)), q)), few.in(rest, b, rl, qs, r))

def few(+b: U32, +rl: U32, +ps: Ps(), +v: Mm.Buffers, +u: Mm.Buffers, h: Sa.From(Fw.Words(b, rl), v, u)) -> Sa.From(Words(b, rl, ps), v, u):
  match h:
    case Tuple{+qs, Tuple{+e, g}}:
      (qs, (e, few.in(qs, b, rl, ps, g)))

# What it does not write
# ----------------------

def cells.no(ps: Ps(), +j: U32) -> No(Tt.Writes(Cells(ps), 0, j)):
  match ps:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      cells.no(rest, j)

# a word of control before both links
def before(+b: U32, +rl: U32, +ps: Ps(), +j: U32, x: Gc.Le(1n+U32.to_nat(j), U32.to_nat(Link(b, rl, G.At.full()))), y: Gc.Le(1n+U32.to_nat(j), U32.to_nat(Link(b, rl, G.At.count())))) -> No(Tt.Writes(Words(b, rl, ps), 0, j)):
  +f = U32.to_nat(Link(b, rl, G.At.full()))
  +g = U32.to_nat(Link(b, rl, G.At.count()))
  +n = U32.to_nat(j)
  Me2.or.no(U32.is_eq(0, 0) && (Nat.is_le(f, n) && Nat.is_lt(n, Nat.add(f, 1n))), (U32.is_eq(0, 0) && (Nat.is_le(g, n) && Nat.is_lt(n, Nat.add(g, 1n)))) || Tt.Writes(Cells(ps), 0, j),
    V.out.one(True{}, 0, f, 1n, n, f, Nat.add(f, 1n), Inr{(K.le.refl(f), K.le.refl(Nat.add(f, 1n)))}, Inl{x}),
    Me2.or.no(U32.is_eq(0, 0) && (Nat.is_le(g, n) && Nat.is_lt(n, Nat.add(g, 1n))), Tt.Writes(Cells(ps), 0, j), V.out.one(True{}, 0, g, 1n, n, g, Nat.add(g, 1n), Inr{(K.le.refl(g), K.le.refl(Nat.add(g, 1n)))}, Inl{y}), cells.no(ps, j)))

def free.cells(ps: Ps(), +b: U32, +e: No(U32.is_eq(b, 1))) -> V.Free(Cells(ps), b):
  match ps:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (e, free.cells(rest, b, e))

def free(+b: U32, +rl: U32, +ps: Ps(), +c: U32, +e: No(U32.is_eq(c, 0)), +e1: No(U32.is_eq(c, 1))) -> V.Free(Words(b, rl, ps), c):
  (e, (e, free.cells(ps, c, e1)))

# Lists of words
# --------------

def cells.of(ks: List<&2, U32>, +xs: Zo.Zones()) -> Tk.Cells.in(ks, List.append(&2, Zo.Zone, xs, Cells(ks))):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+j, +rest}:
      +z = {Zo.Zone{True{}, 1, U32.to_nat(j), 1n} : Zo.Zone}
      (Oz.have(List.append(&2, Zo.Zone, xs, Cells(Con{j, rest})), z, Tt2.Touch{True{}, 1, j}, Oz.right(xs, Cells(Con{j, rest}), z, Inl{{==}}), Oz.one.in(1, U32.to_nat(j), j, {==}, {==})),
        (%K.app.assoc(Zo.Zone, xs, [z], Cells(rest)) : Tk.Cells.in(rest, _); cells.of(rest, List.append(&2, Zo.Zone, xs, [z]))))

def cells.fst(ps: Ps(), +ks: Ps(), +zs: Zo.Zones(), h: Tk.Cells.in(List.append(&2, U32, ps, ks), zs)) -> Tk.Cells.in(ps, zs):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{a, r}:
      (a, cells.fst(rest, ks, zs, r))

def cells.snd(ps: Ps(), +ks: Ps(), +zs: Zo.Zones(), h: Tk.Cells.in(List.append(&2, U32, ps, ks), zs)) -> Tk.Cells.in(ks, zs):
  match ps h:
    case Nil{} h:
      h
    case Con{_, +rest} Tuple{_, r}:
      cells.snd(rest, ks, zs, r)

def more(xs: Zo.Zones(), +ys: Zo.Zones(), +c: U32, +i: U32, +h: Yes(Tt.Writes(xs, c, i))) -> Yes(Tt.Writes(List.append(&2, Zo.Zone, xs, ys), c, i)):
  match xs:
    case Nil{}:
      K.ff(Yes(Tt.Writes(ys, c, i)), h)
    case Con{+z, +rest}:
      +t = {Tt2.Touch{True{}, c, i} : Tt2.Touch}
      Fw.or.case(Zo.Zone.has(z, t), Zo.Zones.have(rest, t), Yes(Zo.Zone.has(z, t) || Zo.Zones.have(List.append(&2, Zo.Zone, rest, ys), t)), h, +q => or.l(Zo.Zone.has(z, t), Zo.Zones.have(List.append(&2, Zo.Zone, rest, ys), t), q), +q => or.r(Zo.Zone.has(z, t), Zo.Zones.have(List.append(&2, Zo.Zone, rest, ys), t), more(rest, ys, c, i, q)))

def control.more(js: Ps(), +xs: Zo.Zones(), +ys: Zo.Zones(), +start: U32, h: Tk.Control.in(js, xs, start)) -> Tk.Control.in(js, List.append(&2, Zo.Zone, xs, ys), start):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{+a, r}:
      (more(xs, ys, 0, U32.add(start, j), a), control.more(rest, xs, ys, start, r))

def cells.more(js: Ps(), +xs: Zo.Zones(), +ys: Zo.Zones(), h: Tk.Cells.in(js, xs)) -> Tk.Cells.in(js, List.append(&2, Zo.Zone, xs, ys)):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{+a, r}:
      (more(xs, ys, 1, j, a), cells.more(rest, xs, ys, r))

def on.more(xs: Zo.Zones(), +ys: Zo.Zones(), +b: U32, +h: Yes(Sa.Zones.on(xs, b))) -> Yes(Sa.Zones.on(List.append(&2, Zo.Zone, xs, ys), b)):
  match xs:
    case Nil{}:
      K.ff(Yes(Sa.Zones.on(ys, b)), h)
    case Con{Zo.Zone{_, +c, _, _}, +rest}:
      Fw.or.case(U32.is_eq(b, c), Sa.Zones.on(rest, b), Yes(U32.is_eq(b, c) || Sa.Zones.on(List.append(&2, Zo.Zone, rest, ys), b)), h, +q => or.l(U32.is_eq(b, c), Sa.Zones.on(List.append(&2, Zo.Zone, rest, ys), b), q), +q => or.r(U32.is_eq(b, c), Sa.Zones.on(List.append(&2, Zo.Zone, rest, ys), b), on.more(rest, ys, b, q)))

# ys behind xs
def behind(xs: Zo.Zones(), +ys: Zo.Zones(), +c: U32, +i: U32, +h: Yes(Tt.Writes(ys, c, i))) -> Yes(Tt.Writes(List.append(&2, Zo.Zone, xs, ys), c, i)):
  match xs:
    case Nil{}:
      h
    case Con{+z, +rest}:
      or.r(Zo.Zone.has(z, Tt2.Touch{True{}, c, i}), Zo.Zones.have(List.append(&2, Zo.Zone, rest, ys), Tt2.Touch{True{}, c, i}), behind(rest, ys, c, i, h))

def cells.behind(js: Ps(), +xs: Zo.Zones(), +ys: Zo.Zones(), h: Tk.Cells.in(js, ys)) -> Tk.Cells.in(js, List.append(&2, Zo.Zone, xs, ys)):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{+j, +rest} Tuple{+a, r}:
      (behind(xs, ys, 1, j, a), cells.behind(rest, xs, ys, r))

# What the turn keeps
# -------------------

# Fc gets no greater. Then: what the save reads and keeps. Not Fc and Ready: behind a collection they can change
def Less(+ws: Ps(), +us: Ps()) -> Data:
  Hp.Ex(U32, x => Hp.Ex(U32, y => Gc.And(S.Vars.has(ws, G.Fc(), x), Gc.And(S.Vars.has(us, G.Fc(), y), Gc.Le(U32.to_nat(y), U32.to_nat(x))))))

def Kept() -> Ps():
  [G.Rel(), G.Base(), G.Bank(), G.Me(), G.Aside(), G.Vars(), G.Turns(), Ma.Two(), G.On(), G.Mode(), G.Piece(), G.Lo(), 87]
