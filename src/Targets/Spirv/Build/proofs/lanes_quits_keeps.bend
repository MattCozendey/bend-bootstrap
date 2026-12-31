# A lane that gives its work back leaves all else as it was
# =========================================================
#
# Three steps: the save that the state before the turn speaks of, the turn, which writes one link (./lanes_fail_writes.bend), and the save behind it, which gives the work back (./lanes_saves_writes.bend).
# Together they are Keeps of ./lanes_saved.bend, for any zones that have the words of the two.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_own_view.bend as O
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_alike.bend as Ak
import ./lanes_turn_keeps.bend as Tk
import ./lanes_rest_word.bend as Rw
import ./lanes_jumps.bend as J
import ./lanes_lane.bend as L
import ./lanes_fail_writes.bend as Fw

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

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

def or.no(a: Bool, h: Yes(a || False{})) -> Yes(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# the only word of the turn is one of zs
def lift.at(+b: U32, +i: U32, +w: U32, +zs: Zo.Zones(), +o: Yes(Tt.Writes(zs, 0, w)), +h: Yes(U32.is_eq(b, 0) && (Nat.is_le(U32.to_nat(w), U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(U32.to_nat(w), 1n))))) -> Gc.And({0 == b : U32}, Yes(Tt.Writes(zs, 0, i))):
  +j = Nat.is_le(U32.to_nat(w), U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(U32.to_nat(w), 1n))
  (Equal.sym(U32, b, 0, Q.eq.of(b, 0, K.and.l(U32.is_eq(b, 0), j, h))),
    (%Rw.num.eq(w, i, pin(U32.to_nat(w), U32.to_nat(i), K.and.r(U32.is_eq(b, 0), j, h))) : Yes(Tt.Writes(zs, 0, _)); o))

def mid(m: O.Ms(), +rest: O.Ps(), +z: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +zs: Zo.Zones(), +e: {Me.Write(z, 0, i, x) == m : O.Ms()}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, k => O.Puts(rest, k)) == Some{u} : O.Ms()}, +o: Yes(Tt.Writes(zs, 0, i)),
  next: @+k: Mm.Buffers -> {O.Puts(rest, k) == Some{u} : O.Ms()} -> Sa.Like(zs, k, u)) -> Sa.Like(zs, z, u):
  match m:
    case None{}:
      K.none.some(Mm.Buffers, Sa.Like(zs, z, u), u, h)
    case Some{+k}:
      Ak.then(zs, z, k, u, Ak.put(zs, z, k, i, x, o, e), next(k)(h))

def step(+b: U32, +i: U32, +x: U32, +rest: O.Ps(), +z: Mm.Buffers, +u: Mm.Buffers, +zs: Zo.Zones(), a: Gc.And({0 == b : U32}, Yes(Tt.Writes(zs, 0, i))), +h: {O.Puts(Con{Nc.Note{b, i, x}, rest}, z) == Some{u} : O.Ms()}, next: @+k: Mm.Buffers -> {O.Puts(rest, k) == Some{u} : O.Ms()} -> Sa.Like(zs, k, u)) -> Sa.Like(zs, z, u):
  match a:
    case Tuple{+e, +o}:
      mid(Me.Write(z, 0, i, x), rest, z, u, i, x, zs, {==}, (%Equal.sym(U32, 0, b, e) : {O.Puts(Con{Nc.Note{_, i, x}, rest}, z) == Some{u} : O.Ms()}; h), o, next)

def puts(ps: O.Ps(), +w: U32, +zs: Zo.Zones(), +o: Yes(Tt.Writes(zs, 0, w)), +z: Mm.Buffers, +u: Mm.Buffers, +h: {O.Puts(ps, z) == Some{u} : O.Ms()}, g: Sa.Puts.in(ps, [Zo.Zone{True{}, 0, U32.to_nat(w), 1n}])) -> Sa.Like(zs, z, u):
  match ps g:
    case Nil{} _:
      %K.some.inj(Mm.Buffers, z, u, h) : Sa.Like(zs, z, _)
      Pl.like.self(zs, z)
    case Con{Nc.Note{+b, +i, +x}, +rest} Tuple{a, r}:
      step(b, i, x, rest, z, u, zs, lift.at(b, i, w, zs, o, or.no(U32.is_eq(b, 0) && (Nat.is_le(U32.to_nat(w), U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(U32.to_nat(w), 1n))), a)), h, +k => +q => puts(rest, w, zs, o, k, u, q, r))

# LEMMA: the turn that fails
def turn(+b: U32, +rl: U32, +zs: Zo.Zones(), +o: Yes(Tt.Writes(zs, 0, U32.add(b, U32.add(rl, G.At.full())))), +z: Mm.Buffers, +u: Mm.Buffers, h: Sa.From(Fw.Words(b, rl), z, u)) -> Sa.Like(zs, z, u):
  match h:
    case Tuple{+ps, Tuple{+e, g}}:
      puts(ps, U32.add(b, U32.add(rl, G.At.full())), zs, o, z, u, e, g)

# LEMMA. bs, ds: before and behind the turn; u, w: the two saves
def keeps(+n: U32, +ws: List<&2, U32>, +v: Mm.Buffers, +ds: Mm.Buffers, +us: List<&2, U32>, +y: Mm.Buffers, +w: Mm.Buffers, +start: U32, +size: Nat, +rl: U32, +js: List<&2, U32>, +ks: List<&2, U32>, +zs: Zo.Zones(), +bs: Mm.Buffers, +u: Mm.Buffers, +on: Yes(Sa.Zones.on(zs, 0)), +o: Yes(Tt.Writes(zs, 0, U32.add(start, U32.add(rl, G.At.full())))),
  +ic: Tk.Control.in(js, zs, start), +ik: Tk.Cells.in(ks, zs), a: Sa.From(zs, bs, u), b: Sa.From(Fw.Words(start, rl), bs, ds), t: Tk.Turn(L.Save.code(), n, ws, v, ds, us, y, w, start, size), c: J.Writes(v, y, js, ks)) -> Sa.Keeps(zs, u, w):
  (bs, (w, (Ak.then(zs, bs, ds, w, turn(start, rl, zs, o, bs, ds, b), Tk.like(L.Save.code(), n, ws, v, ds, us, y, w, start, size, js, ks, zs, on, t, ic, ik, c)), (a, Pl.from.none(zs, w)))))

def local() -> Yes(Sc.Code.is_local(L.Save.code())):
  {==}
