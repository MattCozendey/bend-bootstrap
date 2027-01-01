# What the first lane touches is in its part of the deal
# ======================================================
#
# For a code that ends: of control it touches what it may (../../Machine/proofs/first_may.bend), and of the memory, the arrays and the program only words that there are. All of the memory and all arrays are the first lane's
# in this deal, as no other lane has work.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/dispatch.bend as Dl
import ../../Machine/proofs/first_may.bend as Fm
import ../../Machine/proofs/lane_zones.bend as Lz
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_zones.bend as Zn
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_marks.bend as Ma
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/areas.bend as Ar
import ./lanes_boots_deal.bend as Bd
import ./lanes_stay_deal.bend as Sd
import ./lanes_turn_reads.bend as Tr2

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# for any lane, so that the many words of control stay closed
def At(+l: Nat, +two: Nat, +b: Bool, +w: U32, +code: U32, +arr: U32, +mem: U32) -> Zo.Zones():
  D.Zones(l, Bd.Deal(two, b, w, U32.to_nat(code), U32.to_nat(arr), U32.to_nat(mem)))

def Part(+two: Nat, +b: Bool, +w: U32, +code: U32, +arr: U32, +mem: U32) -> Zo.Zones():
  At(0n, two, b, w, code, arr, mem)

def Rest(+code: U32, +arr: U32, +mem: U32) -> D.Deals():
  Con{D.Deal{3, 0n, U32.to_nat(code), 0n}, Con{D.Deal{2, 0n, U32.to_nat(arr), 1n}, Cu.Dealt(Dd.Mem(Bd.Mem(U32.to_nat(mem))))}}

def Behind(+code: U32, +arr: U32, +mem: U32) -> Zo.Zones():
  [Zo.Zone{False{}, 3, 0n, U32.to_nat(code)}, Zo.Zone{True{}, 2, 0n, U32.to_nat(arr)}, Zo.Zone{True{}, 1, 0n, Nat.double(U32.to_nat(mem))}]

# the sizes of the buffers
def Sizes(+z: Tr.Tree<U32>, +code: U32, +arr: U32, +mem: U32) -> Data:
  K.P2({Tr.Tree.get(U32, z, 1) == Some{mem} : Maybe<&2, U32>}, K.P2({Tr.Tree.get(U32, z, 2) == Some{arr} : Maybe<&2, U32>}, {Tr.Tree.get(U32, z, 3) == Some{code} : Maybe<&2, U32>}))

def less(m: Maybe<&2, U32>, +i: U32, +n: U32, e: {m == Some{n} : Maybe<&2, U32>}, h: Yes(Th.Before(m, i))) -> Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(n))):
  K.le.lt(U32.to_nat(i), U32.to_nat(n), Dl.less.nat(i, n, (%e : Yes(Th.Before(_, i)); h)))

def twice(n: Nat) -> Yes(Nat.is_le(n, Nat.double(n))):
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.le.succ(p, Nat.double(p), twice(p))

# a word of a buffer that is all in one zone
def whole(v: Bool, +b: U32, +n: Nat, +i: U32, +eb: {U32.is_eq(b, b) == True{} : Bool}, +l: Yes(Nat.is_lt(U32.to_nat(i), n))) -> Yes(Zo.Zone.has(Zo.Zone{True{}, b, 0n, n}, T.Touch{v, b, i})):
  match v:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(b, b), True{}, eb) : Yes(_ && (Nat.is_le(0n, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), n)))
      K.and.i(Nat.is_le(0n, U32.to_nat(i)), Nat.is_lt(U32.to_nat(i), n), K.le.of_zero(U32.to_nat(i)), l)
    case False{}:
      %Equal.sym(Bool, U32.is_eq(b, b), True{}, eb) : Yes(_ && (Nat.is_le(0n, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), n)))
      K.and.i(Nat.is_le(0n, U32.to_nat(i)), Nat.is_lt(U32.to_nat(i), n), K.le.of_zero(U32.to_nat(i)), l)

def Here(+v: Bool, +b: U32, +i: U32, +two: Nat, +bb: Bool, +w: U32, +code: U32, +arr: U32, +mem: U32, +z: Tr.Tree<U32>) -> Type:
  @h1: Yes(Th.There(T.Touch{v, b, i}, z)) -> @h2: Yes(Bool.not(v) || Bool.not(U32.is_eq(b, 3))) -> @h3: Yes(Fm.Touch.may(two, T.Touch{v, b, i})) -> Yes(Zo.Zones.have(Part(two, bb, w, code, arr, mem), T.Touch{v, b, i}))

def back.at(+l: Nat, +two: Nat, +bb: Bool, +w: U32, +code: U32, +arr: U32, +mem: U32, +t: T.Touch, h: Yes(Zo.Zones.have(D.Zones(l, Rest(code, arr, mem)), t))) -> Yes(Zo.Zones.have(At(l, two, bb, w, code, arr, mem), t)):
  Sd.behind(C.Row(C.Control(two, bb, w), 0, 0n), Rest(code, arr, mem), l, t, h)

def front.at(+l: Nat, +two: Nat, +bb: Bool, +w: U32, +code: U32, +arr: U32, +mem: U32, +t: T.Touch, h: Yes(Zo.Zones.have(D.Zones(l, C.Row(C.Control(two, bb, w), 0, 0n)), t))) -> Yes(Zo.Zones.have(At(l, two, bb, w, code, arr, mem), t)):
  Dd.zones.more(C.Row(C.Control(two, bb, w), 0, 0n), Rest(code, arr, mem), l, t, h)

def behind(+code: U32, +arr: U32, +mem: U32, +t: T.Touch, h: Yes(Zo.Zones.have(Behind(code, arr, mem), t))) -> Yes(Zo.Zones.have(D.Zones(0n, Rest(code, arr, mem)), t)):
  h

def back(+two: Nat, +bb: Bool, +w: U32, +code: U32, +arr: U32, +mem: U32, +t: T.Touch, h: Yes(Zo.Zones.have(Behind(code, arr, mem), t))) -> Yes(Zo.Zones.have(At(0n, two, bb, w, code, arr, mem), t)):
  back.at(0n, two, bb, w, code, arr, mem, t, behind(code, arr, mem, t, h))

def one(+v: Bool, +b: U32, +i: U32, +two: Nat, +bb: Bool, +w: U32, +code: U32, +arr: U32, +mem: U32, +z: Tr.Tree<U32>, +e1: {Tr.Tree.get(U32, z, 1) == Some{mem} : Maybe<&2, U32>}, +e2: {Tr.Tree.get(U32, z, 2) == Some{arr} : Maybe<&2, U32>}, +e3: {Tr.Tree.get(U32, z, 3) == Some{code} : Maybe<&2, U32>}, k: Yes(Sc.Buffer.is_known(b))) ->
  Here(v, b, i, two, bb, w, code, arr, mem, z):
  Sc.known(b, c => Here(v, c, i, two, bb, w, code, arr, mem, z), k,
    h1 => h2 => h3 => front.at(0n, two, bb, w, code, arr, mem, T.Touch{v, 0, i}, Fm.word(v, two, bb, w, i, h3)),
    h1 => h2 => h3 => back(two, bb, w, code, arr, mem, T.Touch{v, 1, i}, Bo.or.r(Zo.Zone.has(Zo.Zone{False{}, 3, 0n, U32.to_nat(code)}, T.Touch{v, 1, i}), Zo.Zones.have([Zo.Zone{True{}, 2, 0n, U32.to_nat(arr)}, Zo.Zone{True{}, 1, 0n, Nat.double(U32.to_nat(mem))}], T.Touch{v, 1, i}),
      Bo.or.r(Zo.Zone.has(Zo.Zone{True{}, 2, 0n, U32.to_nat(arr)}, T.Touch{v, 1, i}), Zo.Zones.have([Zo.Zone{True{}, 1, 0n, Nat.double(U32.to_nat(mem))}], T.Touch{v, 1, i}),
        Bo.or.l(Zo.Zone.has(Zo.Zone{True{}, 1, 0n, Nat.double(U32.to_nat(mem))}, T.Touch{v, 1, i}), False{},
          whole(v, 1, Nat.double(U32.to_nat(mem)), i, {==}, K.lt.le.lt(U32.to_nat(i), U32.to_nat(mem), Nat.double(U32.to_nat(mem)), less(Tr.Tree.get(U32, z, 1), i, mem, e1, h1), twice(U32.to_nat(mem)))))))),
    h1 => h2 => h3 => back(two, bb, w, code, arr, mem, T.Touch{v, 2, i}, Bo.or.r(Zo.Zone.has(Zo.Zone{False{}, 3, 0n, U32.to_nat(code)}, T.Touch{v, 2, i}), Zo.Zones.have([Zo.Zone{True{}, 2, 0n, U32.to_nat(arr)}, Zo.Zone{True{}, 1, 0n, Nat.double(U32.to_nat(mem))}], T.Touch{v, 2, i}),
      Bo.or.l(Zo.Zone.has(Zo.Zone{True{}, 2, 0n, U32.to_nat(arr)}, T.Touch{v, 2, i}), Zo.Zones.have([Zo.Zone{True{}, 1, 0n, Nat.double(U32.to_nat(mem))}], T.Touch{v, 2, i}), whole(v, 2, U32.to_nat(arr), i, {==}, less(Tr.Tree.get(U32, z, 2), i, arr, e2, h1))))),
    h1 => h2 => h3 => back(two, bb, w, code, arr, mem, T.Touch{v, 3, i}, Bo.or.l(Zo.Zone.has(Zo.Zone{False{}, 3, 0n, U32.to_nat(code)}, T.Touch{v, 3, i}), Zo.Zones.have([Zo.Zone{True{}, 2, 0n, U32.to_nat(arr)}, Zo.Zone{True{}, 1, 0n, Nat.double(U32.to_nat(mem))}], T.Touch{v, 3, i}),
      Zn.code.word(v, code, i, h2, less(Tr.Tree.get(U32, z, 3), i, code, e3, h1)))))

def inside(ts: T.Touches(), +two: Nat, +bb: Bool, +w: U32, +code: U32, +arr: U32, +mem: U32, +z: Tr.Tree<U32>, +e1: {Tr.Tree.get(U32, z, 1) == Some{mem} : Maybe<&2, U32>}, +e2: {Tr.Tree.get(U32, z, 2) == Some{arr} : Maybe<&2, U32>}, +e3: {Tr.Tree.get(U32, z, 3) == Some{code} : Maybe<&2, U32>}, a: Th.All.there(ts, z), f: Zn.All.fair(ts), +m0: Yes(Fm.Touches.may(two, ts))) -> Zo.Inside(ts, Part(two, bb, w, code, arr, mem)):
  match ts a f:
    case Nil{} _ _:
      Unit{}
    case Con{T.Touch{+v, +b, +i}, +rest} Tuple{a1, a2} Tuple{+f1, f2}:
      (one(v, b, i, two, bb, w, code, arr, mem, z, e1, e2, e3, K.and.l(Sc.Buffer.is_known(b), Bool.not(v) || Bool.not(U32.is_eq(b, 3)), f1))(a1)(K.and.r(Sc.Buffer.is_known(b), Bool.not(v) || Bool.not(U32.is_eq(b, 3)), f1))(K.and.l(Fm.Touch.may(two, T.Touch{v, b, i}), Fm.Touches.may(two, rest), m0)),
        inside(rest, two, bb, w, code, arr, mem, z, e1, e2, e3, a2, f2, K.and.r(Fm.Touch.may(two, T.Touch{v, b, i}), Fm.Touches.may(two, rest), m0)))

# LEMMA: a code that ends, and whose text writes no word of the program
def code(+c: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +two: Nat, +bb: Bool, +w: U32, +code: U32, +arr: U32, +mem: U32, e: Sizes(Ma.Sizes(m), code, arr, mem), +o: Yes(Lz.Sites.fair(To.Code.sites(c, Nil{}))), +run: {Me.Code.run(c, 0, 0, 0, vs, m) == Some{s} : Maybe<&2, Me.St>},
  h: Yes(Fm.Touches.may(two, T.Code.touches(c, 0, 0, 0, vs, m)))) -> Zo.Inside(T.Code.touches(c, 0, 0, 0, vs, m), Part(two, bb, w, code, arr, mem)):
  (+e1, (+e2, +e3)) = e
  inside(T.Code.touches(c, 0, 0, 0, vs, m), two, bb, w, code, arr, mem, Ma.Sizes(m), e1, e2, e3, Th.code(c, 0, 0, 0, vs, m, Ma.Sizes(m), s, run, {==}),
    Lz.fair(T.Code.touches(c, 0, 0, 0, vs, m), To.Code.sites(c, Nil{}), Nil{}, 0, vs, o, To.code(c, Nil{}, 0, 0, 0, Nil{}, vs, vs, m, Lz.leaves.none(c), Unit{})), h)

# What a turn may touch, the first lane may
# -----------------------------------------

def common(j: Nat, h: Yes(Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], Gr.U(j))))) -> Yes(Bool.not(C.Common(j))):
  match j:
    case 0n:
      {==}
    case 1n:
      h
    case 2n:
      h
    case 3n+_:
      {==}

def loose.write(+two: Nat, +i: U32, +f: Tr2.Fits(two), +h: Yes(Ls.Writes(Gr.U(two), i))) -> Yes(Fm.Word.may(True{}, two, U32.to_nat(i))):
  +a = {Tr2.under(two, i, f, K.and.r(Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)), Ls.Under(Gr.U(two), i), h)) : Yes(Nat.is_le(1n+U32.to_nat(i), Co.Rel(two)))}
  Bo.or.l(Nat.is_lt(U32.to_nat(i), Co.Rel(two)) && Bool.not(C.Common(U32.to_nat(i))), Nat.is_le(Co.Rel(two), U32.to_nat(i)) && Fm.Link.free(Nat.sub(U32.to_nat(i), Co.Rel(two))),
    K.and.i(Nat.is_lt(U32.to_nat(i), Co.Rel(two)), Bool.not(C.Common(U32.to_nat(i))), K.le.lt(U32.to_nat(i), Co.Rel(two), a), common(U32.to_nat(i), (%Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Ar.as.nat(i)) : Yes(Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], _))); K.and.l(Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)), Ls.Under(Gr.U(two), i), h)))))

def loose.read(+two: Nat, +i: U32, +f: Tr2.Fits(two), +h: Yes(Ls.Reads.in(Gr.U(two), i))) -> Yes(Fm.Word.may(False{}, two, U32.to_nat(i))):
  K.le.lt(U32.to_nat(i), Nat.add(Co.Rel(two), 128n), K.le.trans(1n+U32.to_nat(i), Co.Rel(two), Nat.add(Co.Rel(two), 128n), Tr2.under(two, i, f, K.and.r(Ls.Reads(i), Ls.Under(Gr.U(two), i), h)), K.le.add(Co.Rel(two), 128n)))

def loose.touch(+two: Nat, t: T.Touch, +f: Tr2.Fits(two), h: Yes(Ls.Touch.may(Gr.U(two), t))) -> Yes(Fm.Touch.may(two, t)):
  match t h:
    case T.Touch{False{}, +b, +i} h:
      Bo.or.map.r(Bool.not(U32.is_eq(b, 0)), Ls.Reads.in(Gr.U(two), i), Fm.Word.may(False{}, two, U32.to_nat(i)), h, +g => loose.read(two, i, f, g))
    case T.Touch{True{}, +b, +i} h:
      Bo.or.map.r(Bool.not(U32.is_eq(b, 0)), Ls.Writes(Gr.U(two), i), Fm.Word.may(True{}, two, U32.to_nat(i)), h, +g => loose.write(two, i, f, g))

# LEMMA
def loose(ts: T.Touches(), +two: Nat, +f: Tr2.Fits(two), h: Yes(Ls.Touches.may(Gr.U(two), ts))) -> Yes(Fm.Touches.may(two, ts)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +h0 = h
      K.and.i(Fm.Touch.may(two, t), Fm.Touches.may(two, rest), loose.touch(two, t, f, K.and.l(Ls.Touch.may(Gr.U(two), t), Ls.Touches.may(Gr.U(two), rest), h0)), loose(rest, two, f, K.and.r(Ls.Touch.may(Gr.U(two), t), Ls.Touches.may(Gr.U(two), rest), h0)))
