import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/spared.bend as Sp
import ./lanes_block.bend as Bl
import ./lanes_says.bend as Sy

# A code whose touches a rule allows leaves the shut places as they are
# =====================================================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Halves
# ------

# the half p of the words from a on is one of the word a + p / 2
def half.at(a: Nat, +p: Nat) -> {Q.half(Nat.add(Nat.add(a, a), p)) == Nat.add(a, Q.half(p)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++b:
      %Equal.sym(Nat, Nat.add(b, 1n+b), 1n+Nat.add(b, b), K.add.succ(b, b)) : {Q.half(1n+Nat.add(_, p)) == 1n+Nat.add(b, Q.half(p)) : Nat}
      %half.at(b, p) : {1n+Q.half(Nat.add(Nat.add(b, b), p)) == 1n+_ : Nat}
      {==}

def half.lt(p: Nat, n: Nat, h: Gc.Lt(p, Nat.add(n, n))) -> Gc.Lt(Q.half(p), n):
  match p n h:
    case 0n 0n h0:
      h0
    case 0n 1n+_ _:
      {==}
    case 1n 0n h0:
      K.lt.zero({Nat.is_lt(0n, 0n) == True{} : Bool}, 1n, h0)
    case 1n 1n+_ _:
      {==}
    case 2n++m 0n h0:
      K.lt.zero(Gc.Lt(1n+Q.half(m), 0n), 2n+m, h0)
    case 2n++m 1n++k +h0:
      half.lt(m, k, (%K.add.succ(k, k) : Gc.Lt(1n+m, _); h0))

# the number of a word that a memory with s half words has
def fits.of(+s: U32, +j: Nat, +h: Gc.Lt(j, U32.to_nat(s))) -> Yes(N.fits(Nms.n32(), j)):
  N.fits.le(Nms.n32(), j, U32.to_nat(s), K.lt.weak(j, U32.to_nat(s), h), Na.to.fits(s))

def word.of(+j: Nat, +f: Yes(N.fits(Nms.n32(), j))) -> {Mo.Word.of(Gr.U(j)) == Q.half(j) : Nat}:
  %N.u32.from(j) : {Mo.Word.of(_) == Q.half(j) : Nat}
  %Equal.sym(U32, U32.shrn(U32.from_nat(j), 1n), U32.from_nat(Q.half(j)), Uu.shr.half(j, f)) : {U32.to_nat(_) == Q.half(j) : Nat}
  Uu.to.from(Q.half(j), Q.half.fits(j, Nms.n31(), f))

# Shut
# ----

def shut.pick(b: Bool, +m: Nat, +q: Ck.Rule, +a: Nat, +p: Nat, +l: Gc.Lt(p, 1n+m), h: Yes(Bool.not(Ck.Put.ok(q, Nat.add(a, m)))), r: Gc.Lt(p, m) -> No(Ck.Put.ok(q, Nat.add(a, p))), +e: {Nat.is_eq(p, m) == b : Bool}) -> No(Ck.Put.ok(q, Nat.add(a, p))):
  match b:
    case True{}:
      %Equal.sym(Nat, p, m, K.eq.nat(p, m, e)) : No(Ck.Put.ok(q, Nat.add(a, _)))
      K.not.t(Ck.Put.ok(q, Nat.add(a, m)), h)
    case False{}:
      r(K.lt.before(p, m, l, e))

def shut.at(n: Nat, +q: Ck.Rule, +a: Nat, +p: Nat, l: Gc.Lt(p, n), h: Yes(Sy.Spot.shut(n, q, a))) -> No(Ck.Put.ok(q, Nat.add(a, p))):
  match n l h:
    case 0n l0 _:
      K.lt.zero(No(Ck.Put.ok(q, Nat.add(a, p))), p, l0)
    case 1n++m +l0 +h0:
      shut.pick(Nat.is_eq(p, m), m, q, a, p, l0, K.and.l(Bool.not(Ck.Put.ok(q, Nat.add(a, m))), Sy.Spot.shut(m, q, a), h0), l1 => shut.at(m, q, a, p, l1, K.and.r(Bool.not(Ck.Put.ok(q, Nat.add(a, m))), Sy.Spot.shut(m, q, a), h0)), {==})

# No touch writes the half j
# --------------------------

def other(+zo: Ck.Rule, +c: U32, +j: U32, +o: No(Ck.Put.ok(zo, Mo.Word.of(j))), h: Yes(Bool.not(U32.is_eq(c, 1)) || Ck.Put.ok(zo, Mo.Word.of(j)))) -> Yes(Bool.not(U32.is_eq(1, c))):
  %Equal.sym(Bool, U32.is_eq(1, c), U32.is_eq(c, 1), Q.eq.sym(c, 1, U32.is_eq(c, 1), {==})) : Yes(Bool.not(_))
  %K.or.f(Bool.not(U32.is_eq(c, 1))) : Yes(_)
  %o : Yes(Bool.not(U32.is_eq(c, 1)) || _)
  h

def write.spares(b: Bool, +zo: Ck.Rule, +c: U32, +i: U32, +j: U32, +o: No(Ck.Put.ok(zo, Mo.Word.of(j))), +h: Yes(Bool.not(U32.is_eq(c, 1)) || Ck.Put.ok(zo, Mo.Word.of(i))), +e: {U32.is_eq(j, i) == b : Bool}) -> Yes(W.Apart(c, i, 1, j)):
  match b:
    case False{}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : Yes(Bool.or(Bool.not(U32.is_eq(1, c)), Bool.not(_)))
      K.or.t(Bool.not(U32.is_eq(1, c)))
    case True{}:
      Mo.or.l(Bool.not(U32.is_eq(1, c)), Bool.not(U32.is_eq(j, i)), other(zo, c, j, o, (%Equal.sym(U32, j, i, Q.eq.of(j, i, e)) : Yes(Bool.not(U32.is_eq(c, 1)) || Ck.Put.ok(zo, Mo.Word.of(_))); h)))

def touch.spares(t: T.Touch, +zo: Ck.Rule, +j: U32, +o: No(Ck.Put.ok(zo, Mo.Word.of(j))), h: Yes(Mo.Touch.may(zo, t))) -> Yes(Sp.Touch.spares(t, 1, j)):
  match t h:
    case T.Touch{False{}, _, _} _:
      {==}
    case T.Touch{True{}, +c, +i} +h0:
      write.spares(U32.is_eq(j, i), zo, c, i, j, o, h0, {==})

def spares(ts: T.Touches(), +zo: Ck.Rule, +j: U32, +o: No(Ck.Put.ok(zo, Mo.Word.of(j))), h: Yes(Mo.Touches.may(zo, ts))) -> Yes(Sp.Spares(ts, 1, j)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} +h0:
      K.and.i(Sp.Touch.spares(t, 1, j), Sp.Spares(rest, 1, j), touch.spares(t, zo, j, o, K.and.l(Mo.Touch.may(zo, t), Mo.Touches.may(zo, rest), h0)), spares(rest, zo, j, o, K.and.r(Mo.Touch.may(zo, t), Mo.Touches.may(zo, rest), h0)))

# The places
# ----------

# c runs from vs and v to s
def Runs(+c: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +s: Me.St) -> Data:
  {Me.Code.run(c, 0, 0, 0, vs, v) == Some{s} : Maybe<&2, Me.St>}

# the half p of the n words from a on, a number that the memory has
def half.kept(+zo: Ck.Rule, +c: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +s: Me.St, +run: Runs(c, vs, v, s), +may: Yes(Mo.Touches.may(zo, T.Code.touches(c, 0, 0, 0, vs, v))), +n: Nat, +a: Nat, +p: Nat, +lt: Gc.Lt(p, Nat.add(n, n)),
  +o: Yes(Sy.Spot.shut(n, zo, a)), +z: U32, +fits: Gc.Lt(Nat.add(Nat.add(a, a), p), U32.to_nat(z))) -> {Me.Read(C.St.bs(s), 1, Gr.U(Nat.add(Nat.add(a, a), p))) == Me.Read(v, 1, Gr.U(Nat.add(Nat.add(a, a), p))) : Maybe<&2, U32>}:
  +j = Nat.add(Nat.add(a, a), p)
  +w = {Equal.trans(Nat, Mo.Word.of(Gr.U(j)), Q.half(j), Nat.add(a, Q.half(p)), word.of(j, fits.of(z, j, fits)), half.at(a, p)) : {Mo.Word.of(Gr.U(j)) == Nat.add(a, Q.half(p)) : Nat}}
  +no = {(%Equal.sym(Nat, Mo.Word.of(Gr.U(j)), Nat.add(a, Q.half(p)), w) : No(Ck.Put.ok(zo, _)); shut.at(n, zo, a, Q.half(p), half.lt(p, n, lt), o)) : No(Ck.Put.ok(zo, Mo.Word.of(Gr.U(j))))}
  K.p2.fst({Me.Read(C.St.bs(s), 1, Gr.U(j)) == Me.Read(v, 1, Gr.U(j)) : Maybe<&2, U32>}, {W.Size(C.St.bs(s), 1) == W.Size(v, 1) : Maybe<&2, U32>}, Sp.code(c, 0, 0, 0, vs, v, s, 1, Gr.U(j), run, spares(T.Code.touches(c, 0, 0, 0, vs, v), zo, Gr.U(j), no, may)))

def Half.same(+v: Mm.Buffers, +u: Mm.Buffers, +size: Maybe<&2, U32>, +k: Nat) -> Data:
  Gc.Alt(Sy.Lacks(size, k), {Me.Read(u, 1, Gr.U(k)) == Me.Read(v, 1, Gr.U(k)) : Maybe<&2, U32>})

def half.pick(b: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +z: U32, +k: Nat, h: Gc.Lt(k, U32.to_nat(z)) -> {Me.Read(u, 1, Gr.U(k)) == Me.Read(v, 1, Gr.U(k)) : Maybe<&2, U32>}, e: {Nat.is_lt(k, U32.to_nat(z)) == b : Bool}) -> Half.same(v, u, Some{z}, k):
  match b:
    case True{}:
      Inr{h(e)}
    case False{}:
      Inl{K.lt.not(k, U32.to_nat(z), e)}

def half.same(size: Maybe<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +k: Nat, h: @+z: U32 -> Gc.Lt(k, U32.to_nat(z)) -> {Me.Read(u, 1, Gr.U(k)) == Me.Read(v, 1, Gr.U(k)) : Maybe<&2, U32>}) -> Half.same(v, u, size, k):
  match size:
    case None{}:
      Inl{Unit{}}
    case Some{+z}:
      half.pick(Nat.is_lt(k, U32.to_nat(z)), v, u, z, k, h(z), {==})

def halves.kept(p: Nat, +zo: Ck.Rule, +c: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +s: Me.St, +run: Runs(c, vs, v, s), +may: Yes(Mo.Touches.may(zo, T.Code.touches(c, 0, 0, 0, vs, v))), +n: Nat, +a: Nat, +le: Gc.Le(p, Nat.add(n, n)), +o: Yes(Sy.Spot.shut(n, zo, a))) ->
  Sy.Halves.same(p, v, C.St.bs(s), Nat.add(a, a)):
  match p:
    case 0n:
      Unit{}
    case 1n++q:
      (half.same(W.Size(v, 1), v, C.St.bs(s), Nat.add(Nat.add(a, a), q), +z => f => half.kept(zo, c, vs, v, s, run, may, n, a, q, K.le.lt(q, Nat.add(n, n), le), o, z, f)),
        halves.kept(q, zo, c, vs, v, s, run, may, n, a, K.lt.weak(q, Nat.add(n, n), K.le.lt(q, Nat.add(n, n), le)), o))

# LAW: a run of c whose touches the rule allows leaves the shut places as they are
def places.kept(ps: Bl.Spots(), +zo: Ck.Rule, +c: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +s: Me.St, +run: Runs(c, vs, v, s), +may: Yes(Mo.Touches.may(zo, T.Code.touches(c, 0, 0, 0, vs, v))), o: Yes(Sy.Shut(ps, zo))) -> Sy.Places.same(ps, v, C.St.bs(s)):
  match ps o:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} +o0:
      (halves.kept(Nat.add(n, n), zo, c, vs, v, s, run, may, n, a, K.le.refl(Nat.add(n, n)), K.and.l(Sy.Spot.shut(n, zo, a), Sy.Shut(rest, zo), o0)), places.kept(rest, zo, c, vs, v, s, run, may, K.and.r(Sy.Spot.shut(n, zo, a), Sy.Shut(rest, zo), o0)))
