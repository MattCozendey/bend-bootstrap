# lanes: the links from the show to the save
# ==========================================
#
# After the records Show writes only registers and the two links At.full and At.short, and the save writes six links. So the links of the entries, and that of the own work, are after both as they were after the records.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/spots_far.bend as Sf
import ./lanes_state.bend as S
import ./lanes_now.bend as Nw
import ./lanes_steps_known.bend as Kn
import ./lanes_records_links.bend as Rl
import ./lanes_save_plain.bend as Sp
import ./lanes_shows_words.bend as Sw
import ./lanes_shows_arrays.bend as Sa
import ./lanes_steps.bend as Ts
import ./lanes_show_code.bend as Shc
import ./lanes_shows_stay.bend as Sy
import ./lanes_save_sees.bend as Sv

# the link q is none of those that Show and the save write
def Free(+q: Nat) -> Data:
  K.P2(K.P2({U32.is_eq(G.At.full(), Gr.U(q)) == False{} : Bool}, {U32.is_eq(G.At.short(), Gr.U(q)) == False{} : Bool}), Sv.Other(Gr.U(q)))

# one of the links of the eight entries
def few(+q: Nat, +hi: Gc.Le(1n+q, 80n)) -> Pc.Fits(q):
  N.fits.le(Nu.n32(), q, 80n, K.le.trans(q, 1n+q, 80n, Li.le([q], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), hi), {==})

def ne(+a: Nat, +q: Nat, +f: Pc.Fits(a), +lo: Gc.Le(64n, q), +hi: Gc.Le(1n+q, 80n), h: Gc.Alt(Gc.Le(1n+a, 64n), Gc.Le(80n, a))) -> {U32.is_eq(Gr.U(a), Gr.U(q)) == False{} : Bool}:
  match h:
    case Inl{+l}:
      Vw.u.ne.if(U32.is_eq(Gr.U(a), Gr.U(q)), a, q, f, few(q, hi), K.le.lt(a, q, K.le.trans(1n+a, 64n, q, l, lo)), {==})
    case Inr{+l}:
      Q.eq.sym(Gr.U(q), Gr.U(a), False{}, Vw.u.ne.if(U32.is_eq(Gr.U(q), Gr.U(a)), q, a, few(q, hi), f, K.le.lt(q, a, K.le.trans(1n+q, 80n, a, hi, l)), {==}))

def free(+q: Nat, +lo: Gc.Le(64n, q), +hi: Gc.Le(1n+q, 80n)) -> Free(q):
  ((ne(87n, q, {==}, lo, hi, Inr{{==}}), ne(89n, q, {==}, lo, hi, Inr{{==}})), (ne(103n, q, {==}, lo, hi, Inr{{==}}), (ne(44n, q, {==}, lo, hi, Inl{{==}}), (ne(22n, q, {==}, lo, hi, Inl{{==}}), (ne(21n, q, {==}, lo, hi, Inl{{==}}), (ne(20n, q, {==}, lo, hi, Inl{{==}}), ne(45n, q, {==}, lo, hi, Inl{{==}})))))))

# Show
# ----

def one(+r: U32, +a: U32, +q: U32, h: {U32.is_eq(a, q) == False{} : Bool}) -> {St.Not([St.Store{0, U32.add(r, a), 1}], 0, U32.add(r, q)) == True{} : Bool}:
  Sv.not(U32.is_eq(U32.add(r, a), U32.add(r, q)), True{}, Ts.far(r, a, q, h), {==})

def shorts(t: Bool, m: Bool, b3: Bool, b0: Bool, +r: U32, +q: U32, a: {U32.is_eq(G.At.full(), q) == False{} : Bool}, b: {U32.is_eq(G.At.short(), q) == False{} : Bool}) -> {St.Not(Shc.Shorts(t, m, b3, b0, r), 0, U32.add(r, q)) == True{} : Bool}:
  match t m b3 b0:
    case False{} _ _ _:
      {==}
    case True{} True{} _ _:
      one(r, G.At.full(), q, a)
    case True{} False{} True{} _:
      one(r, G.At.full(), q, a)
    case True{} False{} False{} True{}:
      one(r, G.At.short(), q, b)
    case True{} False{} False{} False{}:
      {==}

def high(+lk: Nat, +q: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+q, 128n)) -> {U32.is_le(64, U32.add(Gr.U(lk), Gr.U(q))) == True{} : Bool}:
  (_, +lo) = k
  %Gr.nat(lk, q) : {U32.is_le(64, _) == True{} : Bool}
  Sf.le(64n, Nat.add(lk, q), {==}, Rl.fits(lk, q, k, l), K.le.trans(64n, lk, Nat.add(lk, q), lo, K.le.add(lk, q)))

def shown(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +i: Nat, +k: Rl.Links(lk), +l: Gc.Le(1n+i, 128n), fr: Free(i)) ->
  {St.Get(Shc.Shown(b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, cs), bs, 0, U32.add(Gr.U(lk), Gr.U(i))) == St.Get(cs, bs, 0, U32.add(Gr.U(lk), Gr.U(i))) : Maybe<&2, U32>}:
  ((+fa, +fb), _) = fr
  +x = U32.add(Gr.U(lk), Gr.U(i))
  +p = Shc.Free(b, hp, st)
  +o = Shc.Free(b, tp, hp)
  +u = U32.add(o, nb)
  +c1 = Kn.Over(Shc.Moves(b, hp, st, lm), cs)
  +c2 = Kn.Over(Shc.Froze(p, o), c1)
  +c3 = Kn.Over(Shc.Nexts(q, g, o, u), c2)
  +w = St.Get(cs, bs, 0, x)
  +h = high(lk, i, k, l)
  Equal.trans(Maybe<&2, U32>, St.Get(Kn.Over(Shc.Shorts(t, m, b3, b0, Gr.U(lk)), c3), bs, 0, x), St.Get(c3, bs, 0, x), w, Kn.not.over(Shc.Shorts(t, m, b3, b0, Gr.U(lk)), c3, bs, 0, x, shorts(t, m, b3, b0, Gr.U(lk), Gr.U(i), fa, fb)),
    Equal.trans(Maybe<&2, U32>, St.Get(c3, bs, 0, x), St.Get(c2, bs, 0, x), w, Kn.far(Shc.Nexts(q, g, o, u), c2, bs, 0, x, h, Sy.nexts.low(q, g, o, u)),
      Equal.trans(Maybe<&2, U32>, St.Get(c2, bs, 0, x), St.Get(c1, bs, 0, x), w, Kn.far(Shc.Froze(p, o), c1, bs, 0, x, h, {==}), Kn.far(Shc.Moves(b, hp, st, lm), cs, bs, 0, x, h, Sy.moves.low(b, hp, st, lm)))))

# The entries in the buffers
# --------------------------

# ds: the writes after which the links say the entries es, from the number n on; v: buffers whose links of the entries are those of ds
def Same(+lk: Nat, +ds: St.Stores(), +bs: Mm.Buffers, +v: Mm.Buffers, j: Nat) -> Data:
  match j:
    case 0n:
      Unit
    case 1n+p:
      K.P2(K.P2({Me.Read(v, 0, U32.add(Gr.U(lk), Gr.U(Rl.Rec(p)))) == St.Get(ds, bs, 0, U32.add(Gr.U(lk), Gr.U(Rl.Rec(p)))) : Maybe<&2, U32>}, {Me.Read(v, 0, U32.add(Gr.U(lk), U32.inc(Gr.U(Rl.Rec(p))))) == St.Get(ds, bs, 0, U32.add(Gr.U(lk), U32.inc(Gr.U(Rl.Rec(p))))) : Maybe<&2, U32>}), Same(lk, ds, bs, v, p))

def Two(+lk: Nat, +ds: St.Stores(), +bs: Mm.Buffers, +v: Mm.Buffers, +p: Nat) -> Data:
  K.P2({Me.Read(v, 0, U32.add(Gr.U(lk), Gr.U(Rl.Rec(p)))) == St.Get(ds, bs, 0, U32.add(Gr.U(lk), Gr.U(Rl.Rec(p)))) : Maybe<&2, U32>}, {Me.Read(v, 0, U32.add(Gr.U(lk), U32.inc(Gr.U(Rl.Rec(p))))) == St.Get(ds, bs, 0, U32.add(Gr.U(lk), U32.inc(Gr.U(Rl.Rec(p))))) : Maybe<&2, U32>})

def two.if(b: Bool, +p: Nat, +n: Nat, +lk: Nat, +ds: St.Stores(), +bs: Mm.Buffers, +v: Mm.Buffers, +e: {Nat.is_eq(n, p) == b : Bool}, +l: Gc.Le(1n+n, 1n+p), x: Two(lk, ds, bs, v, p), r: Gc.Le(1n+n, p) -> Two(lk, ds, bs, v, n)) -> Two(lk, ds, bs, v, n):
  match b:
    case True{}:
      %Equal.sym(Nat, n, p, K.eq.nat(n, p, e)) : Two(lk, ds, bs, v, _)
      x
    case False{}:
      r(K.lt.le(n, p, K.lt.before(n, p, K.le.lt(n, 1n+p, l), e)))

def two.at(j: Nat, +n: Nat, +lk: Nat, +ds: St.Stores(), +bs: Mm.Buffers, +v: Mm.Buffers, +l: Gc.Le(1n+n, j), h: Same(lk, ds, bs, v, j)) -> Two(lk, ds, bs, v, n):
  match j h:
    case 0n _:
      K.ff(Two(lk, ds, bs, v, n), l)
    case 1n+(+p) Tuple{x, rest}:
      two.if(Nat.is_eq(n, p), p, n, lk, ds, bs, v, {==}, l, x, l2 => two.at(p, n, lk, ds, bs, v, l2, rest))

def pair(+lk: Nat, +ds: St.Stores(), +bs: Mm.Buffers, +v: Mm.Buffers, +n: Nat, +x: U32, +y: U32, t: Two(lk, ds, bs, v, n), a: Rl.Said(ds, bs, lk, Gr.U(Rl.Rec(n)), x), b: Rl.Said(ds, bs, lk, U32.inc(Gr.U(Rl.Rec(n))), y)) ->
  Gc.And(S.Control.is(v, U32.add(Gr.U(lk), Gr.U(Rl.Rec(n))), x), S.Control.is(v, U32.add(Gr.U(lk), U32.inc(Gr.U(Rl.Rec(n)))), y)):
  (e, f) = t
  +i = U32.add(Gr.U(lk), Gr.U(Rl.Rec(n)))
  +j = U32.add(Gr.U(lk), U32.inc(Gr.U(Rl.Rec(n))))
  (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, i), St.Get(ds, bs, 0, i), Some{x}, e, a), Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, j), St.Get(ds, bs, 0, j), Some{y}, f, b))

def less(+n: Nat, +k: Nat, +j: Nat, +l: Gc.Le(Nat.add(n, 1n+k), j)) -> Gc.Le(1n+n, j):
  K.le.trans(1n+n, Nat.add(n, 1n+k), j, Li.le([n, k], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==}), l)

def after(+n: Nat, +k: Nat, +j: Nat, +l: Gc.Le(Nat.add(n, 1n+k), j)) -> Gc.Le(Nat.add(1n+n, k), j):
  K.le.trans(Nat.add(1n+n, k), Nat.add(n, 1n+k), j, Li.le([n, k], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Unit{}, {==}), l)

# LAW: then the state reads the same entries there
def offers(es: List<&2, S.Entry>, +n: Nat, +j: Nat, +two: Nat, +ds: St.Stores(), +bs: Mm.Buffers, +v: Mm.Buffers, +l: Gc.Le(Nat.add(n, List.length(&2, S.Entry, es)), j), +e: Same(Sl.Slice.links(two), ds, bs, v, j), h: Rl.Offers(es, ds, bs, Sl.Slice.links(two), Gr.U(Rl.Rec(n)))) -> S.Offers.at(es, v, two, Gr.U(Rl.Rec(n))):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{Tuple{a, b}, t}:
      +l1 = less(n, List.length(&2, S.Entry, rest), j, l)
      (pair(Sl.Slice.links(two), ds, bs, v, n, 0, 4, two.at(j, n, Sl.Slice.links(two), ds, bs, v, l1, e), a, b), (%Equal.sym(U32, U32.add(Gr.U(Rl.Rec(n)), 2), Gr.U(Rl.Rec(1n+n)), Rl.next(n)) : S.Offers.at(rest, v, two, _);
        offers(rest, 1n+n, j, two, ds, bs, v, after(n, List.length(&2, S.Entry, rest), j, l), e, (%Rl.next(n) : Rl.Offers(rest, ds, bs, Sl.Slice.links(two), _); t))))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{Tuple{a, b}, t}:
      +l1 = less(n, List.length(&2, S.Entry, rest), j, l)
      (pair(Sl.Slice.links(two), ds, bs, v, n, S.Bytes(id), S.Phase.number(p), two.at(j, n, Sl.Slice.links(two), ds, bs, v, l1, e), a, b), (%Equal.sym(U32, U32.add(Gr.U(Rl.Rec(n)), 2), Gr.U(Rl.Rec(1n+n)), Rl.next(n)) : S.Offers.at(rest, v, two, _);
        offers(rest, 1n+n, j, two, ds, bs, v, after(n, List.length(&2, S.Entry, rest), j, l), e, (%Rl.next(n) : Rl.Offers(rest, ds, bs, Sl.Slice.links(two), _); t))))
