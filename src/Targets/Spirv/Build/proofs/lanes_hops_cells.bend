# A turn with cells leaves the shut places of the lane as they are
# =================================================================
#
# For Said.law of ./lanes_hops_law.bend. Mem.kept of ../../Machine/proofs/host/mark.bend speaks of the memory of the model, and the one of the lane may be longer. LEMMA places: a word that the model has is the same in both, before the turn and behind it; the turn touches no word behind the end of the model's memory, since each word
# that it touches is there, and the lane touches the same ones.

import Base
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_block.bend as Bl
import ./lanes_boots_host.bend as Bh
import ./lanes_follow.bend as F
import ./lanes_hops_keep.bend as He
import ./lanes_now.bend as N
import ./lanes_says.bend as Sy
import ./lanes_shut.bend as Sh
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# What Mem.kept says of one half word
# -----------------------------------

def or.r(a: Bool, +b: Bool, e: No(a), h: Yes(a || b)) -> Yes(b):
  match a:
    case True{}:
      K.ft(Yes(b), e)
    case False{}:
      h

def pair.at(t: Bool, +m: Nat, +zo: Ck.Rule, +size: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +l: Gc.Lt(p, 1n+m), +no: No(Ck.Put.ok(zo, p)), h: Yes(Ck.Put.ok(zo, m) || (Mk.Half.kept(Nat.add(m, m), size, v, u) && Mk.Half.kept(1n+Nat.add(m, m), size, v, u))),
  r: Gc.Lt(p, m) -> Yes(Mk.Half.kept(Nat.add(p, p), size, v, u) && Mk.Half.kept(1n+Nat.add(p, p), size, v, u)), +e: {Nat.is_eq(p, m) == t : Bool}) -> Yes(Mk.Half.kept(Nat.add(p, p), size, v, u) && Mk.Half.kept(1n+Nat.add(p, p), size, v, u)):
  match t:
    case True{}:
      +f = {K.eq.nat(p, m, e) : {p == m : Nat}}
      %Equal.sym(Nat, p, m, f) : Yes(Mk.Half.kept(Nat.add(_, _), size, v, u) && Mk.Half.kept(1n+Nat.add(_, _), size, v, u))
      or.r(Ck.Put.ok(zo, m), Mk.Half.kept(Nat.add(m, m), size, v, u) && Mk.Half.kept(1n+Nat.add(m, m), size, v, u), (%f : No(Ck.Put.ok(zo, _)); no), h)
    case False{}:
      r(K.lt.before(p, m, l, e))

def pair(n: Nat, +zo: Ck.Rule, +size: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, l: Gc.Lt(p, n), +no: No(Ck.Put.ok(zo, p)), h: Yes(Mk.Words.kept(n, zo, size, v, u))) -> Yes(Mk.Half.kept(Nat.add(p, p), size, v, u) && Mk.Half.kept(1n+Nat.add(p, p), size, v, u)):
  match n l h:
    case 0n l0 _:
      K.lt.zero(Yes(Mk.Half.kept(Nat.add(p, p), size, v, u) && Mk.Half.kept(1n+Nat.add(p, p), size, v, u)), p, l0)
    case 1n++m +l0 +h0:
      +x = {Ck.Put.ok(zo, m) || (Mk.Half.kept(Nat.add(m, m), size, v, u) && Mk.Half.kept(1n+Nat.add(m, m), size, v, u)) : Bool}
      pair.at(Nat.is_eq(p, m), m, zo, size, v, u, p, l0, no, K.and.l(x, Mk.Words.kept(m, zo, size, v, u), h0), l1 => pair(m, zo, size, v, u, p, l1, no, K.and.r(x, Mk.Words.kept(m, zo, size, v, u), h0)), {==})

def Parts(+j: Nat) -> Data:
  Gc.Alt({j == Nat.add(Q.half(j), Q.half(j)) : Nat}, {j == 1n+Nat.add(Q.half(j), Q.half(j)) : Nat})

def parts.up(+m: Nat, h: Parts(m)) -> Parts(2n+m):
  match h:
    case Inl{+e}:
      Inl{(%Equal.sym(Nat, Nat.add(Q.half(m), 1n+Q.half(m)), 1n+Nat.add(Q.half(m), Q.half(m)), K.add.succ(Q.half(m), Q.half(m))) : {2n+m == 1n+_ : Nat}; Equal.cong(Nat, Nat, z => 2n+z, m, Nat.add(Q.half(m), Q.half(m)), e))}
    case Inr{+e}:
      Inr{(%Equal.sym(Nat, Nat.add(Q.half(m), 1n+Q.half(m)), 1n+Nat.add(Q.half(m), Q.half(m)), K.add.succ(Q.half(m), Q.half(m))) : {2n+m == 2n+_ : Nat}; Equal.cong(Nat, Nat, z => 2n+z, m, 1n+Nat.add(Q.half(m), Q.half(m)), e))}

def parts(j: Nat) -> Parts(j):
  match j:
    case 0n:
      Inl{{==}}
    case 1n:
      Inr{{==}}
    case 2n++m:
      parts.up(m, parts(m))

def half.le(j: Nat) -> Gc.Le(Q.half(j), j):
  match j:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++m:
      K.le.succ(Q.half(m), m, half.le(m))

def half.pick(+j: Nat, +size: Nat, +v: Mm.Buffers, +u: Mm.Buffers, p: Parts(j), +h: Yes(Mk.Half.kept(Nat.add(Q.half(j), Q.half(j)), size, v, u) && Mk.Half.kept(1n+Nat.add(Q.half(j), Q.half(j)), size, v, u))) -> Yes(Mk.Half.kept(j, size, v, u)):
  match p:
    case Inl{+e}:
      %Equal.sym(Nat, j, Nat.add(Q.half(j), Q.half(j)), e) : Yes(Mk.Half.kept(_, size, v, u))
      K.and.l(Mk.Half.kept(Nat.add(Q.half(j), Q.half(j)), size, v, u), Mk.Half.kept(1n+Nat.add(Q.half(j), Q.half(j)), size, v, u), h)
    case Inr{+e}:
      %Equal.sym(Nat, j, 1n+Nat.add(Q.half(j), Q.half(j)), e) : Yes(Mk.Half.kept(_, size, v, u))
      K.and.r(Mk.Half.kept(Nat.add(Q.half(j), Q.half(j)), size, v, u), Mk.Half.kept(1n+Nat.add(Q.half(j), Q.half(j)), size, v, u), h)

def same.is(x: Mu(), y: Mu(), h: Yes(Mk.Same(x, y))) -> {x == y : Mu()}:
  match x y h:
    case None{} None{} _:
      {==}
    case None{} Some{+b} h0:
      K.ff({None{} == Some{b} : Mu()}, h0)
    case Some{+a} None{} h0:
      K.ff({Some{a} == None{} : Mu()}, h0)
    case Some{+a} Some{+b} h0:
      Equal.cong(U32, Mu(), z => Some{z}, a, b, Q.eq.of(a, b, h0))

def kept.at(+zo: Ck.Rule, +m: Mm.Buffers, +m2: Mm.Buffers, +z: U32, +j: Nat, +sz: {W.Size(m, 1) == Some{z} : Mu()}, +l: Gc.Lt(j, U32.to_nat(z)), +no: No(Ck.Put.ok(zo, Q.half(j))), +h: Yes(Mk.Mem.kept(zo, m, m2))) -> {Me.Read(m2, 1, Gr.U(j)) == Me.Read(m, 1, Gr.U(j)) : Mu()}:
  +n = {U32.to_nat(z) : Nat}
  +h1 = {(%sz : Yes(Mk.Words.kept(Mk.Size(_), zo, Mk.Size(_), m, m2)); h) : Yes(Mk.Words.kept(n, zo, n, m, m2))}
  +k = {half.pick(j, n, m, m2, parts(j), pair(n, zo, n, m, m2, Q.half(j), K.le.lt.lt(Q.half(j), j, n, half.le(j), l), no, h1)) : Yes(Mk.Half.kept(j, n, m, m2))}
  same.is(Me.Read(m2, 1, Gr.U(j)), Me.Read(m, 1, Gr.U(j)), (%l : Yes(Bool.not(_) || Mk.Same(Me.Read(m2, 1, Gr.U(j)), Me.Read(m, 1, Gr.U(j)))); k))

# Behind the end of the model's memory
# ------------------------------------

def far.of(a: Bool, e: Bool, +c: U32, +i: U32, +m: Mm.Buffers, +z: U32, +k: U32, +sz: {W.Size(m, 1) == Some{z} : Mu()}, +out: No(U32.is_lt(k, z)), +ea: {U32.is_eq(1, c) == a : Bool}, +ee: {U32.is_eq(k, i) == e : Bool}, h: Yes(Th.Before(Tt.Tree.get(U32, Mz.Sizes(m), c), i))) -> Yes(Bool.or(Bool.not(a), Bool.not(e))):
  match a e:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      +h1 = {(%Equal.sym(U32, 1, c, Q.eq.of(1, c, ea)) : Yes(Th.Before(Tt.Tree.get(U32, Mz.Sizes(m), _), i)); h) : Yes(Th.Before(Tt.Tree.get(U32, Mz.Sizes(m), 1), i))}
      +h2 = {(%Equal.sym(U32, k, i, Q.eq.of(k, i, ee)) : Yes(Th.Before(Tt.Tree.get(U32, Mz.Sizes(m), 1), _)); h1) : Yes(Th.Before(Tt.Tree.get(U32, Mz.Sizes(m), 1), k))}
      +h3 = {(%Mz.size.at(m, 1) : Yes(Th.Before(_, k)); h2) : Yes(Th.Before(W.Size(m, 1), k))}
      K.ff(Yes(False{}), (%out : Yes(_); (%sz : Yes(Th.Before(_, k)); h3)))

def far.touch(t: T.Touch, +m: Mm.Buffers, +z: U32, +k: U32, +sz: {W.Size(m, 1) == Some{z} : Mu()}, +out: No(U32.is_lt(k, z)), h: Yes(Th.There(t, Mz.Sizes(m)))) -> Yes(Sp.Touch.spares(t, 1, k)):
  match t h:
    case T.Touch{False{}, _, _} _:
      {==}
    case T.Touch{True{}, +c, +i} +h0:
      far.of(U32.is_eq(1, c), U32.is_eq(k, i), c, i, m, z, k, sz, out, {==}, {==}, h0)

def far.all(ts: T.Touches(), +m: Mm.Buffers, +z: U32, +k: U32, +sz: {W.Size(m, 1) == Some{z} : Mu()}, +out: No(U32.is_lt(k, z)), h: Th.All.there(ts, Mz.Sizes(m))) -> Yes(Sp.Spares(ts, 1, k)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} Tuple{a, b}:
      K.and.i(Sp.Touch.spares(t, 1, k), Sp.Spares(rest, 1, k), far.touch(t, m, z, k, sz, out, a), far.all(rest, m, z, k, sz, out, b))

def out.of(b: Bool, +j: Nat, +z: U32, +f: {U32.to_nat(Gr.U(j)) == j : Nat}, +no: No(Nat.is_lt(j, U32.to_nat(z))), e: {U32.is_lt(Gr.U(j), z) == b : Bool}) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft(No(True{}), K.trans3(Bool, True{}, Nat.is_lt(U32.to_nat(Gr.U(j)), U32.to_nat(z)), Nat.is_lt(j, U32.to_nat(z)), False{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(Gr.U(j)), U32.to_nat(z)), True{}, Q.lt.nat(Gr.U(j), z, e)), Equal.cong(Nat, Bool, x => Nat.is_lt(x, U32.to_nat(z)), U32.to_nat(Gr.U(j)), j, f), no))

def number(+j: Nat, +f: Yes(Nm.fits(Nms.n32(), j))) -> {U32.to_nat(Gr.U(j)) == j : Nat}:
  %Nm.u32.from(j) : {U32.to_nat(_) == j : Nat}
  Uu.to.from(j, f)

# The turn
# --------

# the turn of the model and the one of the lane, from the same variables. The lane has the words of the model, before it and behind it
def Turns(+zo: Ck.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +ws: Tr.Vs()) -> Data:
  Gc.And(Yes(Mk.Mem.kept(zo, m, m2)), Gc.And(Gc.And(N.Longer(m, v, 1), N.Longer(m2, u, 1)), Gc.And(Gc.And({Mk.Turn(us, m) == Some{Me.St{ws, m2}} : Maybe<&2, Me.St>}, {Mk.Turn(us, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}), {F.Bulk.touches(He.With(us), v) == F.Bulk.touches(He.With(us), m) : T.Touches()})))

def near(+zo: Ck.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +ws: Tr.Vs(), +z: U32, +z2: U32, +j: Nat, +sz: {W.Size(m, 1) == Some{z} : Mu()}, +s2: {W.Size(m2, 1) == Some{z2} : Mu()}, +b: S.Words.both(U32.to_nat(z), m, 1, 0n, v, 1, 0n), +b2: S.Words.both(U32.to_nat(z2), m2, 1, 0n, u, 1, 0n),
  +k: Yes(Mk.Mem.kept(zo, m, m2)), +rm: {Mk.Turn(us, m) == Some{Me.St{ws, m2}} : Maybe<&2, Me.St>}, +l: Gc.Lt(j, U32.to_nat(z)), +no: No(Ck.Put.ok(zo, Q.half(j)))) -> {Me.Read(u, 1, Gr.U(j)) == Me.Read(v, 1, Gr.U(j)) : Mu()}:
  +e = {K.some.inj(U32, z, z2, K.trans3(Mu(), Some{z}, W.Size(m, 1), W.Size(m2, 1), Some{z2}, Equal.sym(Mu(), W.Size(m, 1), Some{z}, sz), Equal.sym(Mu(), W.Size(m2, 1), W.Size(m, 1), He.bulk.size(us, m, ws, m2, 1, rm)), s2)) : {z == z2 : U32}}
  K.trans3(Mu(), Me.Read(u, 1, Gr.U(j)), Me.Read(m2, 1, Gr.U(j)), Me.Read(m, 1, Gr.U(j)), Me.Read(v, 1, Gr.U(j)),
    Equal.sym(Mu(), Me.Read(m2, 1, Gr.U(j)), Me.Read(u, 1, Gr.U(j)), Bh.both.at(U32.to_nat(z2), j, m2, 1, 0n, u, (%e : Gc.Lt(j, U32.to_nat(_)); l), b2)), kept.at(zo, m, m2, z, j, sz, l, no, k), Bh.both.at(U32.to_nat(z), j, m, 1, 0n, v, l, b))

def behind(+us: Tr.Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +ws: Tr.Vs(), +z: U32, +j: Nat, +sz: {W.Size(m, 1) == Some{z} : Mu()}, +rm: {Mk.Turn(us, m) == Some{Me.St{ws, m2}} : Maybe<&2, Me.St>}, +rv: {Mk.Turn(us, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, +te: {F.Bulk.touches(He.With(us), v) == F.Bulk.touches(He.With(us), m) : T.Touches()},
  +f: Yes(Nm.fits(Nms.n32(), j)), +no: No(Nat.is_lt(j, U32.to_nat(z)))) -> {Me.Read(u, 1, Gr.U(j)) == Me.Read(v, 1, Gr.U(j)) : Mu()}:
  +sp = {far.all(F.Bulk.touches(He.With(us), m), m, z, Gr.U(j), sz, out.of(U32.is_lt(Gr.U(j), z), j, z, number(j, f), no, {==}), Th.code(G.Group.turn(), 0, 0, 0, He.With(us), m, Mz.Sizes(m), Me.St{ws, m2}, rm, {==})) : Yes(Sp.Spares(F.Bulk.touches(He.With(us), m), 1, Gr.U(j)))}
  K.p2.fst({Me.Read(u, 1, Gr.U(j)) == Me.Read(v, 1, Gr.U(j)) : Mu()}, {W.Size(u, 1) == W.Size(v, 1) : Mu()}, Sp.code(G.Group.turn(), 0, 0, 0, He.With(us), v, Me.St{ws, u}, 1, Gr.U(j), rv, (%Equal.sym(T.Touches(), F.Bulk.touches(He.With(us), v), F.Bulk.touches(He.With(us), m), te) : Yes(Sp.Spares(_, 1, Gr.U(j))); sp)))

def half.if(b: Bool, +zo: Ck.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +ws: Tr.Vs(), +z: U32, +z2: U32, +j: Nat, +e: {Nat.is_lt(j, U32.to_nat(z)) == b : Bool}, +sz: {W.Size(m, 1) == Some{z} : Mu()}, +s2: {W.Size(m2, 1) == Some{z2} : Mu()}, +h: S.Words.both(U32.to_nat(z), m, 1, 0n, v, 1, 0n), +h2: S.Words.both(U32.to_nat(z2), m2, 1, 0n, u, 1, 0n),
  +k: Yes(Mk.Mem.kept(zo, m, m2)), +rm: {Mk.Turn(us, m) == Some{Me.St{ws, m2}} : Maybe<&2, Me.St>}, +rv: {Mk.Turn(us, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, +te: {F.Bulk.touches(He.With(us), v) == F.Bulk.touches(He.With(us), m) : T.Touches()}, +f: Yes(Nm.fits(Nms.n32(), j)), +no: No(Ck.Put.ok(zo, Q.half(j)))) -> {Me.Read(u, 1, Gr.U(j)) == Me.Read(v, 1, Gr.U(j)) : Mu()}:
  match b:
    case True{}:
      near(zo, us, m, m2, v, u, ws, z, z2, j, sz, s2, h, h2, k, rm, e, no)
    case False{}:
      behind(us, m, m2, v, u, ws, z, j, sz, rm, rv, te, f, e)

def half(+zo: Ck.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +ws: Tr.Vs(), t: Turns(zo, us, m, m2, v, u, ws), +j: Nat, +f: Yes(Nm.fits(Nms.n32(), j)), +no: No(Ck.Put.ok(zo, Q.half(j)))) -> {Me.Read(u, 1, Gr.U(j)) == Me.Read(v, 1, Gr.U(j)) : Mu()}:
  (+k, (((+z, (+sz, +h)), (+z2, (+s2, +h2))), ((+rm, +rv), +te))) = t
  half.if(Nat.is_lt(j, U32.to_nat(z)), zo, us, m, m2, v, u, ws, z, z2, j, {==}, sz, s2, h, h2, k, rm, rv, te, f, no)

# The places
# ----------

def halves(p: Nat, +zo: Ck.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +ws: Tr.Vs(), +t: Turns(zo, us, m, m2, v, u, ws), +n: Nat, +a: Nat, +le: Gc.Le(p, Nat.add(n, n)), +o: Yes(Sy.Spot.shut(n, zo, a))) -> Sy.Halves.same(p, v, u, Nat.add(a, a)):
  match p:
    case 0n:
      Unit{}
    case 1n++q:
      +j = {Nat.add(Nat.add(a, a), q) : Nat}
      +no = {(%Equal.sym(Nat, Q.half(j), Nat.add(a, Q.half(q)), Sh.half.at(a, q)) : No(Ck.Put.ok(zo, _)); Sh.shut.at(n, zo, a, Q.half(q), Sh.half.lt(q, n, K.le.lt(q, Nat.add(n, n), le)), o)) : No(Ck.Put.ok(zo, Q.half(j)))}
      (Sh.half.same(W.Size(v, 1), v, u, j, +z => f => half(zo, us, m, m2, v, u, ws, t, j, Sh.fits.of(z, j, f), no)), halves(q, zo, us, m, m2, v, u, ws, t, n, a, K.lt.weak(q, Nat.add(n, n), K.le.lt(q, Nat.add(n, n), le)), o))

# LEMMA
def places(ps: Bl.Spots(), +zo: Ck.Rule, +us: Tr.Vs(), +m: Mm.Buffers, +m2: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +ws: Tr.Vs(), +t: Turns(zo, us, m, m2, v, u, ws), o: Yes(Sy.Shut(ps, zo))) -> Sy.Places.same(ps, v, u):
  match ps o:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} +o0:
      (halves(Nat.add(n, n), zo, us, m, m2, v, u, ws, t, n, a, K.le.refl(Nat.add(n, n)), K.and.l(Sy.Spot.shut(n, zo, a), Sy.Shut(rest, zo), o0)), places(rest, zo, us, m, m2, v, u, ws, t, K.and.r(Sy.Spot.shut(n, zo, a), Sy.Shut(rest, zo), o0)))
