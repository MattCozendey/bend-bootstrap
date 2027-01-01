import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/u32.bend as U321
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./slice.bend as Sc
import ./slice_touched.bend as Sl
import ./together.bend as T
import ./together_marks.bend as Ma
import ./touched.bend as To
import ./touched_there.bend as Th
import ./zones.bend as Zo

# The zones of a lane that runs on its slice
# ==========================================
#
# Three of the four parts of what such a lane touches need no knowledge of what it does: control, of which it touches its slice alone; the program, which it only reads; and that
# there is no fifth buffer. What is left to say is which words of the memory it touches, and of the arrays (Heap).

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# whether the touch is in a buffer that there is, and writes no word of the program
def Fair(t: T.Touch) -> Bool:
  match t:
    case T.Touch{w, +b, _}:
      Sc.Buffer.is_known(b) && (Bool.not(w) || Bool.not(U32.is_eq(b, 3)))

# a touch of the memory, or of the arrays, is in one of the zones hs
def Heap.has(+hs: Zo.Zones(), t: T.Touch) -> Bool:
  match t:
    case T.Touch{+w, +b, +i}:
      Bool.not(U32.is_eq(b, 1) || U32.is_eq(b, 2)) || Zo.Zones.have(hs, T.Touch{w, b, i})

def All.fair(ts: T.Touches()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Yes(Fair(t)), All.fair(rest))

def Heap(ts: T.Touches(), +hs: Zo.Zones()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Yes(Heap.has(hs, t)), Heap(rest, hs))

# the slice, the program, and hs. size: how many words the slice has; code: how many the program has
def Zones(+start: U32, +size: U32, +code: U32, hs: Zo.Zones()) -> Zo.Zones():
  Con{Zo.Zone{True{}, 0, U32.to_nat(start), U32.to_nat(size)}, Con{Zo.Zone{False{}, 3, 0n, U32.to_nat(code)}, hs}}

# Numbers
# -------

def add.nat(+a: U32, +b: U32, +f: Yes(N.fits(Nu.n32(), Nat.add(U32.to_nat(a), U32.to_nat(b))))) -> {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +n = U32.to_nat(a)
  +m = U32.to_nat(b)
  K.trans3(Nat, U32.to_nat(U32.add(a, b)), U32.to_nat(U32.add(U.U(n), U.U(m))), U32.to_nat(U.U(Nat.add(n, m))), Nat.add(n, m),
    Equal.cong(U32, Nat, x => U32.to_nat(x), U32.add(a, b), U32.add(U.U(n), U.U(m)), K.cong2(U32, U32, U32, x => y => U32.add(x, y), a, U.U(n), b, U.U(m), Equal.sym(U32, U.U(n), a, Nt.from.to(a)), Equal.sym(U32, U.U(m), b, Nt.from.to(b)))),
    Equal.cong(U32, Nat, x => U32.to_nat(x), U32.add(U.U(n), U.U(m)), U.U(Nat.add(n, m)), U.add(n, m)), U321.to.from(Nat.add(n, m), f))

def before(+q: Maybe<&2, U32>, +k: U32, +i: U32, e: {q == Some{k} : Maybe<&2, U32>}, h: Yes(Th.Before(q, i))) -> Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(k))):
  %Nt.lt.to(i, k) : Yes(_)
  %e : Yes(Th.Before(_, i))
  h

# One touch
# ---------

def slice.in(+start: U32, +size: U32, +i: U32, +f: Yes(N.fits(Nu.n32(), Nat.add(U32.to_nat(start), U32.to_nat(size)))), +l: Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(size)))) ->
  Yes(Nat.is_le(U32.to_nat(start), U32.to_nat(U32.add(start, i))) && Nat.is_lt(U32.to_nat(U32.add(start, i)), Nat.add(U32.to_nat(start), U32.to_nat(size)))):
  +a = U32.to_nat(start)
  +j = U32.to_nat(i)
  +m = U32.to_nat(size)
  +le = K.le.mono(a, j, m, K.lt.weak(j, m, l))
  %Equal.sym(Nat, U32.to_nat(U32.add(start, i)), Nat.add(a, j), add.nat(start, i, N.fits.le(Nu.n32(), Nat.add(a, j), Nat.add(a, m), le, f))) : Yes(Nat.is_le(a, _) && Nat.is_lt(_, Nat.add(a, m)))
  K.and.i(Nat.is_le(a, Nat.add(a, j)), Nat.is_lt(Nat.add(a, j), Nat.add(a, m)), K.le.add(a, j),
    K.le.lt(Nat.add(a, j), Nat.add(a, m), (%K.add.succ(a, j) : Yes(Nat.is_le(_, Nat.add(a, m))); K.le.mono(a, 1n+j, m, K.lt.le(j, m, l)))))

def slice.word(w: Bool, +start: U32, +size: U32, +i: U32, +f: Yes(N.fits(Nu.n32(), Nat.add(U32.to_nat(start), U32.to_nat(size)))), +l: Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(size)))) ->
  Yes(Zo.Zone.has(Zo.Zone{True{}, 0, U32.to_nat(start), U32.to_nat(size)}, T.Touch{w, 0, U32.add(start, i)})):
  match w:
    case True{}:
      slice.in(start, size, i, f, l)
    case False{}:
      slice.in(start, size, i, f, l)

def code.word(w: Bool, +code: U32, +i: U32, h: Yes(Bool.not(w) || False{}), +l: Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(code)))) -> Yes(Zo.Zone.has(Zo.Zone{False{}, 3, 0n, U32.to_nat(code)}, T.Touch{w, 3, i})):
  match w:
    case True{}:
      K.ff(Yes(Zo.Zone.has(Zo.Zone{False{}, 3, 0n, U32.to_nat(code)}, T.Touch{True{}, 3, i})), h)
    case False{}:
      K.and.i(Nat.is_le(0n, U32.to_nat(i)), Nat.is_lt(U32.to_nat(i), U32.to_nat(code)), K.le.of_zero(U32.to_nat(i)), l)

def Here(+w: Bool, +b: U32, +i: U32, +start: U32, +size: U32, +code: U32, +hs: Zo.Zones(), +z: Tr.Tree<U32>) -> Type:
  @h1: Yes(Th.There(T.Touch{w, b, i}, z)) -> @h2: Yes(Bool.not(w) || Bool.not(U32.is_eq(b, 3))) -> @h3: Yes(Heap.has(hs, T.Touch{w, b, i})) -> Yes(Zo.Zones.have(Zones(start, size, code, hs), T.Touch{w, b, Sc.Slot(b, start, i)}))

def skip(+w: Bool, +b: U32, +start: U32, +size: U32, +code: U32, +hs: Zo.Zones(), +i: U32, h: Yes(Zo.Zones.have(hs, T.Touch{w, b, i}))) -> Yes(Zo.Zones.have(Zones(start, size, code, hs), T.Touch{w, b, i})):
  Bo.or.r(Zo.Zone.has(Zo.Zone{True{}, 0, U32.to_nat(start), U32.to_nat(size)}, T.Touch{w, b, i}), Zo.Zones.have(Con{Zo.Zone{False{}, 3, 0n, U32.to_nat(code)}, hs}, T.Touch{w, b, i}),
    Bo.or.r(Zo.Zone.has(Zo.Zone{False{}, 3, 0n, U32.to_nat(code)}, T.Touch{w, b, i}), Zo.Zones.have(hs, T.Touch{w, b, i}), h))

def one(+w: Bool, +b: U32, +i: U32, +start: U32, +size: U32, +code: U32, +hs: Zo.Zones(), +z: Tr.Tree<U32>, +f: Yes(N.fits(Nu.n32(), Nat.add(U32.to_nat(start), U32.to_nat(size)))),
  +e0: {Tr.Tree.get(U32, z, 0) == Some{size} : Maybe<&2, U32>}, +e3: {Tr.Tree.get(U32, z, 3) == Some{code} : Maybe<&2, U32>}, k: Yes(Sc.Buffer.is_known(b))) -> Here(w, b, i, start, size, code, hs, z):
  Sc.known(b, c => Here(w, c, i, start, size, code, hs, z), k,
    h1 => h2 => h3 => Bo.or.l(Zo.Zone.has(Zo.Zone{True{}, 0, U32.to_nat(start), U32.to_nat(size)}, T.Touch{w, 0, U32.add(start, i)}), Zo.Zones.have(Con{Zo.Zone{False{}, 3, 0n, U32.to_nat(code)}, hs}, T.Touch{w, 0, U32.add(start, i)}),
      slice.word(w, start, size, i, f, before(Tr.Tree.get(U32, z, 0), size, i, e0, h1))),
    h1 => h2 => h3 => skip(w, 1, start, size, code, hs, i, h3), h1 => h2 => h3 => skip(w, 2, start, size, code, hs, i, h3),
    h1 => h2 => h3 => Bo.or.r(Zo.Zone.has(Zo.Zone{True{}, 0, U32.to_nat(start), U32.to_nat(size)}, T.Touch{w, 3, i}), Zo.Zones.have(Con{Zo.Zone{False{}, 3, 0n, U32.to_nat(code)}, hs}, T.Touch{w, 3, i}),
      Bo.or.l(Zo.Zone.has(Zo.Zone{False{}, 3, 0n, U32.to_nat(code)}, T.Touch{w, 3, i}), Zo.Zones.have(hs, T.Touch{w, 3, i}), code.word(w, code, i, h2, before(Tr.Tree.get(U32, z, 3), code, i, e3, h1)))))

# All of them
# -----------

def moved(ts: T.Touches(), +start: U32, +size: U32, +code: U32, +hs: Zo.Zones(), +z: Tr.Tree<U32>, +f: Yes(N.fits(Nu.n32(), Nat.add(U32.to_nat(start), U32.to_nat(size)))),
  +e0: {Tr.Tree.get(U32, z, 0) == Some{size} : Maybe<&2, U32>}, +e3: {Tr.Tree.get(U32, z, 3) == Some{code} : Maybe<&2, U32>}, a: Th.All.there(ts, z), b: All.fair(ts), c: Heap(ts, hs)) -> Zo.Inside(Sl.Moved(ts, start), Zones(start, size, code, hs)):
  match ts a b c:
    case Nil{} _ _ _:
      Unit{}
    case Con{T.Touch{+w, +b2, +i}, rest} Tuple{a1, a2} Tuple{+b1, bs} Tuple{c1, c2}:
      (one(w, b2, i, start, size, code, hs, z, f, e0, e3, K.and.l(Sc.Buffer.is_known(b2), Bool.not(w) || Bool.not(U32.is_eq(b2, 3)), b1))(a1)(K.and.r(Sc.Buffer.is_known(b2), Bool.not(w) || Bool.not(U32.is_eq(b2, 3)), b1))(c1),
        moved(rest, start, size, code, hs, z, f, e0, e3, a2, bs, c2))
