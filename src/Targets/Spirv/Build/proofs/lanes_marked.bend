import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/drops.bend as D
import ../../Machine/proofs/lets.bend as Le
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_say.bend as Sy
import ./lanes_areas.bend as Aa
import ./lanes_watch.bend as Wa
import ./lanes_failed.bend as Fd
import ./lanes_went.bend as We
import ./lanes_lost.bend as Lo

# What a lane writes when it gives its work back leaves the lost offers lost
# =========================================================================
#
# It writes 3 into the record of its own work, and 1 into the word 9 or 10 of the record of each of its offers. Two records have no word in common, so a record that said 3 does so still: Marked of ./lanes_lost.bend.

def Spots() -> Data:
  List<&2, Gc.Spot>

def Fits(+id: Nat) -> Data:
  {N.fits(Nu.n32(), Fd.End(id)) == True{} : Bool}

# Two records
# -----------

def Two(+a: Nat, +b: Nat) -> Data:
  Gc.Alt({a == b : Nat}, Gc.Alt(Gc.Le(Nat.add(6n, a), b), Gc.Le(Nat.add(6n, b), a)))

def turned(+a: Nat, +b: Nat, h: Gc.Alt(Gc.Le(Nat.add(6n, b), a), Gc.Le(Nat.add(6n, a), b))) -> Two(a, b):
  match h:
    case Inl{e}:
      Inr{Inr{e}}
    case Inr{e}:
      Inr{Inl{e}}

def two(ps: Spots(), +a: Nat, +b: Nat, +h: S.Yes(S.Spots.are_apart(ps)), g: Gc.Spots.has(ps, a, 6n), i: Gc.Spots.has(ps, b, 6n)) -> Two(a, b):
  match ps g i:
    case Nil{} e _:
      Empty.absurd(Two(a, b), e)
    case Con{Gc.Spot{+x, +k}, +rest} Inl{Tuple{e, _}} Inl{Tuple{f, _}}:
      Inl{Equal.trans(Nat, a, x, b, Equal.sym(Nat, x, a, e), f)}
    case Con{Gc.Spot{+x, +k}, +rest} Inl{Tuple{+e, +f}} Inr{i1}:
      Inr{Aa.head.apart(rest, x, k, a, 6n, b, 6n, e, f, K.and.l(S.Spots.miss(rest, Gc.Spot{x, k}), S.Spots.are_apart(rest), h), i1)}
    case Con{Gc.Spot{+x, +k}, +rest} Inr{g1} Inl{Tuple{+e, +f}}:
      turned(a, b, Aa.head.apart(rest, x, k, b, 6n, a, 6n, e, f, K.and.l(S.Spots.miss(rest, Gc.Spot{x, k}), S.Spots.are_apart(rest), h), g1))
    case Con{Gc.Spot{+x, +k}, +rest} Inr{g1} Inr{i1}:
      two(rest, a, b, K.and.r(S.Spots.miss(rest, Gc.Spot{x, k}), S.Spots.are_apart(rest), h), g1, i1)

def double.le(+a: Nat, +b: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.double(a), Nat.double(b)):
  %Equal.sym(Cmp, Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), Q.cmp.even(a, b)) : {Cmp.is_le(_) == True{} : Bool}
  h

# all words of the record a are before the word d of the record b
def before(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +hc: Gc.Le(1n+c, 12n), h: Gc.Le(Nat.add(6n, a), b)) -> Gc.Le(1n+Nat.add(c, Nat.double(a)), Nat.add(d, Nat.double(b))):
  K.le.trans(1n+Nat.add(c, Nat.double(a)), Nat.add(12n, Nat.double(a)), Nat.add(d, Nat.double(b)), Bi.le.add2(1n+c, Nat.double(a), 12n, Nat.double(a), hc, K.le.refl(Nat.double(a))),
    K.le.trans(Nat.add(12n, Nat.double(a)), Nat.double(b), Nat.add(d, Nat.double(b)), double.le(Nat.add(6n, a), b, h), K.le.right(d, Nat.double(b))))

# the word d of the record k is not the word c of the record i
def ne(+k: Nat, +i: Nat, +d: Nat, +c: Nat, +hd: Gc.Le(1n+d, 12n), +hc: Gc.Le(1n+c, d), h: Two(k, i)) -> {Nat.is_eq(Nat.add(d, Nat.double(k)), Nat.add(c, Nat.double(i))) == False{} : Bool}:
  match h:
    case Inl{e}:
      %e : {Nat.is_eq(Nat.add(d, Nat.double(k)), Nat.add(c, Nat.double(_))) == False{} : Bool}
      Wa.ne.above(Nat.add(c, Nat.double(k)), Nat.add(d, Nat.double(k)), Bi.le.add2(1n+c, Nat.double(k), d, Nat.double(k), hc, K.le.refl(Nat.double(k))))
    case Inr{Inl{e}}:
      K.lt.ne(Nat.add(d, Nat.double(k)), Nat.add(c, Nat.double(i)), K.le.lt(Nat.add(d, Nat.double(k)), Nat.add(c, Nat.double(i)), before(k, i, d, c, hd, e)))
    case Inr{Inr{e}}:
      Wa.ne.above(Nat.add(c, Nat.double(i)), Nat.add(d, Nat.double(k)), before(i, k, c, d, K.le.trans(1n+c, d, 12n, hc, K.le.trans(d, 1n+d, 12n, K.le.right(1n, d), hd)), e))

# As numbers of 32 bits
# ---------------------

def word(+i: Nat, +c: Nat) -> {U32.add(Ls.At(i), Gr.U(c)) == Gr.U(Nat.add(c, Nat.double(i))) : U32}:
  %Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {U32.add(_, Gr.U(c)) == Gr.U(Nat.add(c, Nat.double(i))) : U32}
  %K.add.comm(Nat.double(i), c) : {U32.add(Gr.U(Nat.double(i)), Gr.U(c)) == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.double(i), c)), U32.add(Gr.U(Nat.double(i)), Gr.U(c)), Gr.nat(Nat.double(i), c))

def end.le(+i: Nat) -> Li.Le(Nat.add(12n, Nat.double(i)), Fd.End(i)):
  %Fd.two(i) : Li.Le(Nat.add(12n, _), Fd.End(i))
  Li.lin([i], [], Li.Ex.add{Li.Ex.k{12n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{6n}, Li.Ex.v{0n}}}, {==}, {==})

def fits(+i: Nat, +c: Nat, +hc: Gc.Le(c, 12n), +h: Fits(i)) -> {N.fits(Nu.n32(), Nat.add(c, Nat.double(i))) == True{} : Bool}:
  N.fits.le(Nu.n32(), Nat.add(c, Nat.double(i)), Fd.End(i), K.le.trans(Nat.add(c, Nat.double(i)), Nat.add(12n, Nat.double(i)), Fd.End(i), Bi.le.add2(c, Nat.double(i), 12n, Nat.double(i), hc, K.le.refl(Nat.double(i))), end.le(i)), h)

def less(+a: Nat, +b: Nat, h: Gc.Le(1n+a, b)) -> Gc.Le(a, b):
  K.le.trans(a, 1n+a, b, K.le.right(1n, a), h)

def far(+k: Nat, +i: Nat, +d: Nat, +c: Nat, +hd: Gc.Le(1n+d, 12n), +hc: Gc.Le(1n+c, d), +fk: Fits(k), +fi: Fits(i), h: Two(k, i)) -> {U32.is_eq(U32.add(Ls.At(k), Gr.U(d)), U32.add(Ls.At(i), Gr.U(c))) == False{} : Bool}:
  +x = Nat.add(d, Nat.double(k))
  +y = Nat.add(c, Nat.double(i))
  %Equal.sym(U32, U32.add(Ls.At(k), Gr.U(d)), Gr.U(x), word(k, d)) : {U32.is_eq(_, U32.add(Ls.At(i), Gr.U(c))) == False{} : Bool}
  %Equal.sym(U32, U32.add(Ls.At(i), Gr.U(c)), Gr.U(y), word(i, c)) : {U32.is_eq(Gr.U(x), _) == False{} : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(x), Gr.U(y)), Nat.is_eq(x, y), False{}, Fn.eq(x, y, fits(k, d, less(d, 12n, hd), fk), fits(i, c, K.le.trans(c, d, 12n, less(c, d, hc), less(d, 12n, hd)), fi)), ne(k, i, d, c, hd, hc, h))

# The writes
# ----------

# each offer of es has its record among the notes ps
def Noted(es: List<&2, S.Entry>, +ps: Spots()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry.closed{_, _}, rest}:
      Noted(rest, ps)
    case Con{S.Entry{+id, _, _, _}, rest}:
      Gc.And(Gc.And(Gc.Spots.has(ps, id, 6n), Fits(id)), Noted(rest, ps))

def not.is(+b: Bool, h: {b == False{} : Bool}) -> S.Yes(Bool.not(b)):
  %Equal.sym(Bool, b, False{}, h) : S.Yes(Bool.not(_))
  {==}

# d: the word that says that nobody needs the value, in the bank of the next dispatch
def miss(es: List<&2, S.Entry>, +ps: Spots(), +b: U32, +d: Nat, +e: {U32.add(9, J.Other(b)) == Gr.U(d) : U32}, +i: Nat, +c: Nat, +n: U32, +hd: Gc.Le(1n+d, 12n), +hc: Gc.Le(1n+c, d), +ap: S.Yes(S.Spots.are_apart(ps)), +hi: Gc.Spots.has(ps, i, 6n), +fi: Fits(i), +o: {U32.is_eq(n, U32.add(Ls.At(i), Gr.U(c))) == False{} : Bool}, h: Noted(es, ps)) ->
  S.Yes(T.Miss(List.append(&2, U32, Fd.Places(es, b), [n]), U32.add(Ls.At(i), Gr.U(c)))):
  match es h:
    case Nil{} _:
      %Equal.sym(Bool, U32.is_eq(n, U32.add(Ls.At(i), Gr.U(c))), False{}, o) : S.Yes(Bool.and(Bool.not(_), True{}))
      {==}
    case Con{S.Entry.closed{_, _}, +rest} h:
      miss(rest, ps, b, d, e, i, c, n, hd, hc, ap, hi, fi, o, h)
    case Con{S.Entry{+id, _, _, _}, +rest} Tuple{Tuple{+g, +f}, h}:
      +w = U32.add(Ls.At(i), Gr.U(c))
      K.and.i(Bool.not(U32.is_eq(D.Place(S.Bytes(id), b), w)), T.Miss(List.append(&2, U32, Fd.Places(rest, b), [n]), w),
        not.is(U32.is_eq(D.Place(S.Bytes(id), b), w), (%Equal.sym(U32, D.Place(S.Bytes(id), b), U32.add(Ls.At(id), U32.add(9, J.Other(b))), Fd.place(id, b, f)) : {U32.is_eq(_, w) == False{} : Bool}; %Equal.sym(U32, U32.add(9, J.Other(b)), Gr.U(d), e) : {U32.is_eq(U32.add(Ls.At(id), _), w) == False{} : Bool}; far(id, i, d, c, hd, hc, f, fi, two(ps, id, i, ap, g, hi)))),
        miss(rest, ps, b, d, e, i, c, n, hd, hc, ap, hi, fi, o, h))

# One word of a record
# --------------------

def Says(+v: Mm.Buffers, +u: Mm.Buffers, +w: U32) -> Data:
  Gc.Alt({Me.Read(u, 1, w) == Me.Read(v, 1, w) : Maybe<&2, U32>}, {Me.Read(u, 1, w) == Some{3} : Maybe<&2, U32>})

def says(q: Bool, +es: List<&2, S.Entry>, +ps: Spots(), +js: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, +b: U32, +d: Nat, +e: {U32.add(9, J.Other(b)) == Gr.U(d) : U32}, +i: Nat, +c: Nat, +hd: Gc.Le(1n+d, 12n), +hc: Gc.Le(1n+c, d), +ap: S.Yes(S.Spots.are_apart(ps)), +hi: Gc.Spots.has(ps, i, 6n), +fi: Fits(i), +no: Noted(es, ps),
  +t: S.Note.is(u, id, U32.add(2, J.Other(b)), 3), +ws: J.Writes(v, u, js, List.append(&2, U32, Fd.Places(es, b), [Sy.Note.at(id, b)])), +o: {U32.is_eq(Sy.Note.at(id, b), U32.add(Ls.At(i), Gr.U(c))) == q : Bool}) -> Says(v, u, U32.add(Ls.At(i), Gr.U(c))):
  match q:
    case True{}:
      Inr{(%Q.eq.of(Sy.Note.at(id, b), U32.add(Ls.At(i), Gr.U(c)), o) : {Me.Read(u, 1, _) == Some{3} : Maybe<&2, U32>}; t)}
    case False{}:
      Inl{T.stay(v, u, js, List.append(&2, U32, Fd.Places(es, b), [Sy.Note.at(id, b)]), 1, U32.add(Ls.At(i), Gr.U(c)), ({==}, miss(es, ps, b, d, e, i, c, Sy.Note.at(id, b), hd, hc, ap, hi, fi, o, no)), ws)}

def Is3(+m: Maybe<&2, U32>) -> Bool:
  Nat.is_eq(U32.to_nat(Maybe.default(&2, U32, m, 0)), 3n)

def three(+v: Mm.Buffers, +u: Mm.Buffers, +w: U32, h: Says(v, u, w)) -> Gc.Alt({Is3(Me.Read(u, 1, w)) == Is3(Me.Read(v, 1, w)) : Bool}, {Is3(Me.Read(u, 1, w)) == True{} : Bool}):
  match h:
    case Inl{e}:
      Inl{Equal.cong(Maybe<&2, U32>, Bool, m => Is3(m), Me.Read(u, 1, w), Me.Read(v, 1, w), e)}
    case Inr{e}:
      Inr{Equal.cong(Maybe<&2, U32>, Bool, m => Is3(m), Me.Read(u, 1, w), Some{3}, e)}

def or.kept(a: Bool, b: Bool, c: Bool, d: Bool, x: Gc.Alt({c == a : Bool}, {c == True{} : Bool}), y: Gc.Alt({d == b : Bool}, {d == True{} : Bool})) -> Gc.Alt({Bool.or(a, b) == False{} : Bool}, {Bool.or(c, d) == True{} : Bool}):
  match a b c d x y:
    case _ _ True{} _ _ _:
      Inr{{==}}
    case _ _ False{} True{} _ _:
      Inr{{==}}
    case False{} False{} False{} False{} _ _:
      Inl{{==}}
    case True{} _ False{} False{} Inl{e} _:
      Inr{e}
    case True{} _ False{} False{} Inr{e} _:
      Inr{e}
    case False{} True{} False{} False{} _ Inl{e}:
      Inr{e}
    case False{} True{} False{} False{} _ Inr{e}:
      Inr{e}

# The records of all numbers
# --------------------------

def Known(ids: Lo.Nats(), +ps: Spots()) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(Gc.And(Gc.Spots.has(ps, i, 6n), Fits(i)), Known(rest, ps))

def all(ids: Lo.Nats(), +es: List<&2, S.Entry>, +ps: Spots(), +js: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, +b: U32, +d: Nat, +e: {U32.add(9, J.Other(b)) == Gr.U(d) : U32}, +hd: Gc.Le(1n+d, 12n), +h2: Gc.Le(3n, d), +h3: Gc.Le(4n, d), +ap: S.Yes(S.Spots.are_apart(ps)), +no: Noted(es, ps),
  +t: S.Note.is(u, id, U32.add(2, J.Other(b)), 3), +ws: J.Writes(v, u, js, List.append(&2, U32, Fd.Places(es, b), [Sy.Note.at(id, b)])), h: Known(ids, ps)) -> Lo.Marked(ids, v, u):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+i, +rest} Tuple{Tuple{+hi, +fi}, h}:
      +w2 = U32.add(Ls.At(i), 2)
      +w3 = U32.add(Ls.At(i), 3)
      (or.kept(Is3(Me.Read(v, 1, w2)), Is3(Me.Read(v, 1, w3)), Is3(Me.Read(u, 1, w2)), Is3(Me.Read(u, 1, w3)), three(v, u, w2, says(U32.is_eq(Sy.Note.at(id, b), w2), es, ps, js, v, u, id, b, d, e, i, 2n, hd, h2, ap, hi, fi, no, t, ws, {==})),
        three(v, u, w3, says(U32.is_eq(Sy.Note.at(id, b), w3), es, ps, js, v, u, id, b, d, e, i, 3n, hd, h3, ap, hi, fi, no, t, ws, {==}))), all(rest, es, ps, js, v, u, id, b, d, e, hd, h2, h3, ap, no, t, ws, h))

# LEMMA: WHAT WAS LOST IS LOST, and the work of the lane is too
def marked(+ids: Lo.Nats(), +es: List<&2, S.Entry>, +ps: Spots(), +js: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, +b: U32, h: Gc.Alt({b == 0 : U32}, {b == 1 : U32}), +ap: S.Yes(S.Spots.are_apart(ps)), +no: Noted(es, ps), +t: S.Note.is(u, id, U32.add(2, J.Other(b)), 3),
  +ws: J.Writes(v, u, js, List.append(&2, U32, Fd.Places(es, b), [Sy.Note.at(id, b)])), k: Known(ids, ps)) -> Lo.Marked(ids, v, u):
  match h:
    case Inl{+e}:
      all(ids, es, ps, js, v, u, id, b, 10n, (%Equal.sym(U32, b, 0, e) : {U32.add(9, J.Other(_)) == 10 : U32}; {==}), {==}, {==}, {==}, ap, no, t, ws, k)
    case Inr{+e}:
      all(ids, es, ps, js, v, u, id, b, 9n, (%Equal.sym(U32, b, 1, e) : {U32.add(9, J.Other(_)) == 9 : U32}; {==}), {==}, {==}, {==}, ap, no, t, ws, k)

def or.first(a: Bool, b: Bool, h: S.Yes(a)) -> S.Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(S.Yes(b), h)

def is.lost(+u: Mm.Buffers, +id: Nat, +b: U32, h: Gc.Alt({b == 0 : U32}, {b == 1 : U32}), t: S.Note.is(u, id, U32.add(2, J.Other(b)), 3)) -> {We.Is.lost(u, id) == True{} : Bool}:
  match h:
    case Inl{e}:
      Lo.or.r(Is3(Me.Read(u, 1, U32.add(Ls.At(id), 2))), Is3(Me.Read(u, 1, U32.add(Ls.At(id), 3))), Equal.cong(Maybe<&2, U32>, Bool, m => Is3(m), Me.Read(u, 1, U32.add(Ls.At(id), 3)), Some{3}, (%e : {Me.Read(u, 1, U32.add(Ls.At(id), U32.add(2, J.Other(_)))) == Some{3} : Maybe<&2, U32>}; t)))
    case Inr{e}:
      or.first(Is3(Me.Read(u, 1, U32.add(Ls.At(id), 2))), Is3(Me.Read(u, 1, U32.add(Ls.At(id), 3))), Equal.cong(Maybe<&2, U32>, Bool, m => Is3(m), Me.Read(u, 1, U32.add(Ls.At(id), 2)), Some{3}, (%e : {Me.Read(u, 1, U32.add(Ls.At(id), U32.add(2, J.Other(_)))) == Some{3} : Maybe<&2, U32>}; t)))
