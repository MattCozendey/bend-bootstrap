# All words that Show writes are the lane's own
# =============================================
#
# The turn that shows writes registers, the links of its entries, the links full and short, and its records, which are in the places that the lane had. LEMMA shown: so each word is in the zones of its step (./lanes_rest.bend), when Links() are among the links that the step may write.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/passes_count.bend as Pc
import ./lanes_holds.bend as H
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_joins_keeps.bend as Jk
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_more_keeps.bend as Mk
import ./lanes_now.bend as N
import ./lanes_own_zones.bend as Oz
import ./lanes_pieces.bend as P
import ./lanes_quits_wide.bend as Wi
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs
import ./lanes_records_kept.bend as Rk
import ./lanes_rest.bend as Re
import ./lanes_saved.bend as Sa
import ./lanes_show_code.bend as Sc
import ./lanes_shows_run.bend as Sr
import ./lanes_state.bend as S
import ./lanes_steps_known.bend as Kn
import ./lanes_turn_keeps.bend as Tk

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The words of control
# --------------------

# the links that the turn writes: of the eight entries, and full and short
def Links() -> List<&2, U32>:
  [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 87, 89]

# all words of the slice that it writes
def Words(+rel: U32) -> List<&2, U32>:
  [16, 18, 20, 22, 23, 24, 26, 27, 28, 32, 40, 42, 50, 56, U32.add(rel, 64), U32.add(rel, 65), U32.add(rel, 66), U32.add(rel, 67), U32.add(rel, 68), U32.add(rel, 69), U32.add(rel, 70), U32.add(rel, 71), U32.add(rel, 72), U32.add(rel, 73), U32.add(rel, 74), U32.add(rel, 75), U32.add(rel, 76), U32.add(rel, 77), U32.add(rel, 78), U32.add(rel, 79), U32.add(rel, 87), U32.add(rel, 89)]

def Has(+zs: Zo.Zones(), +start: U32, +rel: U32) -> Data:
  Tk.Control.in(Words(rel), zs, start)

def at(+zs: Zo.Zones(), +start: U32, +rel: U32, +i: U32, +h: Has(zs, start, rel), m: J.Word.in(Words(rel), i)) -> Mk.One(zs, start, 0, i):
  Inl{({==}, Tk.control.at(Words(rel), zs, start, i, h, m))}

# LEMMA
def has(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +gone: Re.Spots(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g))) -> Has(Re.Zones(g, l, cs, rs, Links(), gone), Ko.Start(l, N.Prog.two(g)), Gr.U(Sl.Slice.links(N.Prog.two(g)))):
  +two = N.Prog.two(g)
  +zs = Re.Zones(g, l, cs, rs, Links(), gone)
  +i = {Oz.control(g, l, cs, rs, Links(), gone, Zo.Zone{True{}, 0, Nat.add(Oz.Start(g, l), 6n), Nat.sub(Sl.Slice.links(two), 6n)}, Inl{{==}}) : Oz.In(zs, Zo.Zone{True{}, 0, Nat.add(Oz.Start(g, l), 6n), Nat.sub(Sl.Slice.links(two), 6n)})}
  (Jk.low(l, two, zs, 16n, {==}, Jk.early(two, 16n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 18n, {==}, Jk.early(two, 18n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 20n, {==}, Jk.early(two, 20n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 22n, {==}, Jk.early(two, 22n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 23n, {==}, Jk.early(two, 23n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 24n, {==}, Jk.early(two, 24n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 26n, {==}, Jk.early(two, 26n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 27n, {==}, Jk.early(two, 27n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 28n, {==}, Jk.early(two, 28n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 32n, {==}, Jk.early(two, 32n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 40n, {==}, Jk.early(two, 40n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 42n, {==}, Jk.early(two, 42n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 50n, {==}, Jk.early(two, 50n, {==}), hl, ro, i),
    (Jk.low(l, two, zs, 56n, {==}, Jk.early(two, 56n, {==}), hl, ro, i),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 64, 64n, {==}, {==}, {==}, hl, ro, Inl{{==}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 65, 65n, {==}, {==}, {==}, hl, ro, Inr{Inl{{==}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 66, 66n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inl{{==}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 67, 67n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inl{{==}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 68, 68n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inl{{==}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 69, 69n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 70, 70n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 71, 71n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 72, 72n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 73, 73n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 74, 74n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 75, 75n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 76, 76n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 77, 77n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 78, 78n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 79, 79n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 87, 87n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}),
    (Oz.link.of(g, l, cs, rs, Links(), gone, 89, 89n, {==}, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}),
    Unit{}))))))))))))))))))))))))))))))))

# Show
# ----

def shorts(t: Bool, m: Bool, b3: Bool, b0: Bool, +zs: Zo.Zones(), +start: U32, +rel: U32, +h: Has(zs, start, rel)) -> Mk.Ins(Sc.Shorts(t, m, b3, b0, rel), zs, start):
  match t m b3 b0:
    case False{} _ _ _:
      Unit{}
    case True{} True{} _ _:
      (at(zs, start, rel, U32.add(rel, 87), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Unit{})
    case True{} False{} True{} _:
      (at(zs, start, rel, U32.add(rel, 87), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Unit{})
    case True{} False{} False{} True{}:
      (at(zs, start, rel, U32.add(rel, 89), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Unit{})
    case True{} False{} False{} False{}:
      Unit{}

def frozen(+o: U32, +cs: St.Stores(), +zs: Zo.Zones(), +start: U32, +rel: U32, +h: Has(zs, start, rel), g: Mk.Ins(cs, zs, start)) -> Mk.Ins(Sc.Frozen(o, cs), zs, start):
  (at(zs, start, rel, 27, h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}), (at(zs, start, rel, 26, h, Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}), (at(zs, start, rel, 23, h, Inr{Inr{Inr{Inr{Inl{{==}}}}}}), (at(zs, start, rel, 22, h, Inr{Inr{Inr{Inl{{==}}}}}), (at(zs, start, rel, 24, h, Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}), (at(zs, start, rel, 20, h, Inr{Inr{Inl{{==}}}}), (at(zs, start, rel, 56, h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}), (at(zs, start, rel, 42, h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}), g))))))))

def froze(+p: U32, +o: U32, +zs: Zo.Zones(), +start: U32, +rel: U32, +h: Has(zs, start, rel)) -> Mk.Ins(Sc.Froze(p, o), zs, start):
  frozen(o, [St.Store{0, 40, p}], zs, start, rel, h, (at(zs, start, rel, 40, h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}), Unit{}))

def grows(g: Bool, +x: U32, +zs: Zo.Zones(), +start: U32, +rel: U32, +h: Has(zs, start, rel)) -> Mk.Ins(Sc.Grows(g, x), zs, start):
  match g:
    case True{}:
      (at(zs, start, rel, 28, h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}), (at(zs, start, rel, 32, h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}), Unit{}))
    case False{}:
      Unit{}

def nexts(q: Bool, +g: Bool, +o: U32, +u: U32, +zs: Zo.Zones(), +start: U32, +rel: U32, +h: Has(zs, start, rel)) -> Mk.Ins(Sc.Nexts(q, g, o, u), zs, start):
  match q:
    case True{}:
      frozen(u, Kn.Over(Sc.Grows(g, Sc.Up(u)), Sc.New(o, u)), zs, start, rel, h, Mk.over(Sc.Grows(g, Sc.Up(u)), Sc.New(o, u), zs, start, grows(g, Sc.Up(u), zs, start, rel, h), (at(zs, start, rel, 18, h, Inr{Inl{{==}}}), (at(zs, start, rel, 50, h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}), (at(zs, start, rel, 16, h, Inl{{==}}), (at(zs, start, rel, 40, h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}), Unit{}))))))
    case False{}:
      Unit{}

def moves(b: Bool, +hp: U32, +st: U32, +lm: U32, +zs: Zo.Zones(), +start: U32, +rel: U32, +h: Has(zs, start, rel)) -> Mk.Ins(Sc.Moves(b, hp, st, lm), zs, start):
  match b:
    case True{}:
      Unit{}
    case False{}:
      (at(zs, start, rel, 18, h, Inr{Inl{{==}}}), (at(zs, start, rel, 16, h, Inl{{==}}), (at(zs, start, rel, 24, h, Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}), Unit{})))

# LEMMA
def show(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +hp: U32, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +zs: Zo.Zones(), +start: U32, +h: Has(zs, start, rel), c: Mk.Ins(cs, zs, start)) -> Mk.Ins(Sc.Shown(b, q, g, t, m, b3, b0, rel, hp, tp, st, lm, nb, cs), zs, start):
  +p = Sc.Free(b, hp, st)
  +o = Sc.Free(b, tp, hp)
  +c1 = Kn.Over(Sc.Moves(b, hp, st, lm), cs)
  +c2 = Kn.Over(Sc.Froze(p, o), c1)
  +c3 = Kn.Over(Sc.Nexts(q, g, o, U32.add(o, nb)), c2)
  Mk.over(Sc.Shorts(t, m, b3, b0, rel), c3, zs, start, shorts(t, m, b3, b0, zs, start, rel, h), Mk.over(Sc.Nexts(q, g, o, U32.add(o, nb)), c2, zs, start, nexts(q, g, o, U32.add(o, nb), zs, start, rel, h), Mk.over(Sc.Froze(p, o), c1, zs, start, froze(p, o, zs, start, rel, h),
    Mk.over(Sc.Moves(b, hp, st, lm), cs, zs, start, moves(b, hp, st, lm, zs, start, rel, h), c))))

# The records
# -----------

# the halves of the record at a
def Halves(+a: Nat) -> List<&2, U32>:
  [Rc.Spot(S.Bytes(a), 0), Rc.Spot(S.Bytes(a), 1), Rc.Spot(S.Bytes(a), 2), Rc.Spot(S.Bytes(a), 3), Rc.Spot(S.Bytes(a), 6), Rc.Spot(S.Bytes(a), 7), Rc.Spot(S.Bytes(a), 9), Rc.Spot(S.Bytes(a), 10)]

def One.cells(e: Rs.One, +a: Nat, +zs: Zo.Zones()) -> Data:
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      Tk.Cells.in(Halves(a), zs)
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      Unit
    case Rs.One{False{}, _, _, _, _, _, _}:
      Unit

def All.cells(es: Rs.Ones(), +a: Nat, +zs: Zo.Zones()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{+e, rest}:
      Gc.And(One.cells(e, a, zs), All.cells(rest, Rs.Next(e, a), zs))

def half.of(ps: H.Spots(), +a: Nat, +k: Nat, +j: U32, +hk: Gc.Le(1n+k, 12n), +ej: {U32.to_nat(j) == Nat.add(Nat.double(a), k) : Nat}, i: S.In(ps, a, 6n)) -> Yes(Tt.Writes(Sa.Spots(ps), 1, j)):
  match ps i:
    case Nil{} e:
      Empty.absurd(Yes(Tt.Writes(Sa.Spots(Nil{}), 1, j)), e)
    case Con{Gc.Spot{+x, +n}, +rest} Inl{Tuple{+l, +r}}:
      +z = Nat.add(Nat.double(a), k)
      Wi.or.l(Nat.is_le(Nat.double(x), U32.to_nat(j)) && Nat.is_lt(U32.to_nat(j), Nat.add(Nat.double(x), Nat.double(n))), Tt.Writes(Sa.Spots(rest), 1, j),
        (%Equal.sym(Nat, U32.to_nat(j), z, ej) : Yes(Nat.is_le(Nat.double(x), _) && Nat.is_lt(_, Nat.add(Nat.double(x), Nat.double(n))));
          K.and.i(Nat.is_le(Nat.double(x), z), Nat.is_lt(z, Nat.add(Nat.double(x), Nat.double(n))), Li.le([a, k, x, n], [Li.Two{Li.E.v{2n}, Li.E.v{0n}}, Li.Two{Li.E.v{2n}, Li.E.v{0n}}], Li.E.d{Li.E.v{2n}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}, (l, (l, Unit{})), {==}),
            K.le.lt(z, Nat.add(Nat.double(x), Nat.double(n)), Li.le([a, k, x, n], [Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.v{3n}, Li.E.v{2n}}}, Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.v{3n}, Li.E.v{2n}}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{12n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.a{Li.E.d{Li.E.v{2n}}, Li.E.d{Li.E.v{3n}}}, (r, (r, (hk, Unit{}))), {==})))))
    case Con{Gc.Spot{+x, +n}, +rest} Inr{i}:
      Wi.or.r(Zo.Zone.has(Zo.Zone{True{}, 1, Nat.double(x), Nat.double(n)}, T.Touch{True{}, 1, j}), Tt.Writes(Sa.Spots(rest), 1, j), half.of(rest, a, k, j, hk, ej, i))

def half(+ps: H.Spots(), +a: Nat, +k: Nat, +hk: Gc.Le(1n+k, 12n), +f: Pc.Fits(Nat.mul(8n, Nat.add(6n, a))), +i: S.In(ps, a, 6n)) -> Yes(Tt.Writes(Sa.Spots(ps), 1, Rc.Spot(S.Bytes(a), Gr.U(k)))):
  +f8 = {Nm.fits.le(Nu.n32(), Nat.mul(8n, a), Nat.mul(8n, Nat.add(6n, a)), Li.le([a], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}}}}}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.k{0n}}}}}}}}}, Unit{}, {==}), f) : Pc.Fits(Nat.mul(8n, a))}
  +f2 = {Nm.fits.le(Nu.n32(), Nat.add(Nat.double(a), k), Nat.mul(8n, Nat.add(6n, a)), Li.le([a, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{12n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.k{0n}}}}}}}}}, (hk, Unit{}), {==}), f) : Pc.Fits(Nat.add(Nat.double(a), k))}
  %Equal.sym(U32, Rc.Spot(S.Bytes(a), Gr.U(k)), Gr.U(Nat.add(Nat.double(a), k)), Rs.spot(a, k, f8)) : Yes(Tt.Writes(Sa.Spots(ps), 1, _))
  half.of(ps, a, k, Gr.U(Nat.add(Nat.double(a), k)), hk, Pc.to.u(Nat.add(Nat.double(a), k), f2), i)

def halves(+ps: H.Spots(), +a: Nat, +f: Pc.Fits(Nat.mul(8n, Nat.add(6n, a))), +i: S.In(ps, a, 6n)) -> Tk.Cells.in(Halves(a), Sa.Spots(ps)):
  (half(ps, a, 0n, {==}, f, i), (half(ps, a, 1n, {==}, f, i), (half(ps, a, 2n, {==}, f, i), (half(ps, a, 3n, {==}, f, i), (half(ps, a, 6n, {==}, f, i), (half(ps, a, 7n, {==}, f, i), (half(ps, a, 9n, {==}, f, i), (half(ps, a, 10n, {==}, f, i), Unit{}))))))))

def all.fits(+e: Nat, +a: Nat, +le: Gc.Le(a, e), f: Pc.Fits(Nat.mul(8n, e))) -> Pc.Fits(Nat.mul(8n, a)):
  Nm.fits.le(Nu.n32(), Nat.mul(8n, a), Nat.mul(8n, e), Li.le([a, e], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}}}}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{1n}, Li.E.k{0n}}}}}}}}}, (le, (le, (le, (le, (le, (le, (le, (le, Unit{})))))))), {==}), f)

def one.cells(e: Rs.One, +ps: H.Spots(), +a: Nat, +ns: H.Spots(), +f: Pc.Fits(Nat.mul(8n, Rs.Next(e, a))), h: P.Cover(Rk.One.notes(e, a, ns), ps)) -> Gc.And(One.cells(e, a, Sa.Spots(ps)), P.Cover(ns, ps)):
  match e h:
    case Rs.One{True{}, True{}, _, _, _, _, _} Tuple{+i, r}:
      (halves(ps, a, f, i), r)
    case Rs.One{True{}, False{}, _, _, _, _, _} r:
      (Unit{}, r)
    case Rs.One{False{}, _, _, _, _, _, _} r:
      (Unit{}, r)

def all.pair(+e: Rs.One, +rest: Rs.Ones(), +ps: H.Spots(), +a: Nat, +ns: H.Spots(), r: All.cells(rest, Rs.Next(e, a), Sa.Spots(ps)), h: Gc.And(One.cells(e, a, Sa.Spots(ps)), P.Cover(ns, ps))) -> Gc.And(Gc.And(One.cells(e, a, Sa.Spots(ps)), All.cells(rest, Rs.Next(e, a), Sa.Spots(ps))), P.Cover(ns, ps)):
  (x, c) = h
  ((x, r), c)

def all.next(+e: Rs.One, +rest: Rs.Ones(), +ps: H.Spots(), +a: Nat, +ns: H.Spots(), +f: Pc.Fits(Nat.mul(8n, Rs.Next(e, a))), h: Gc.And(All.cells(rest, Rs.Next(e, a), Sa.Spots(ps)), P.Cover(Rk.One.notes(e, a, ns), ps))) -> Gc.And(Gc.And(One.cells(e, a, Sa.Spots(ps)), All.cells(rest, Rs.Next(e, a), Sa.Spots(ps))), P.Cover(ns, ps)):
  (r, c) = h
  all.pair(e, rest, ps, a, ns, r, one.cells(e, ps, a, ns, f, c))

# LEMMA: places that have the notes have the records
def cells(es: Rs.Ones(), +ps: H.Spots(), +a: Nat, +ns: H.Spots(), +f: Pc.Fits(Nat.mul(8n, Rs.All.end(es, a))), h: P.Cover(Rk.All.notes(es, a, ns), ps)) -> Gc.And(All.cells(es, a, Sa.Spots(ps)), P.Cover(ns, ps)):
  match es f:
    case Nil{} _:
      (Unit{}, h)
    case Con{+e, +rest} +f:
      all.next(e, rest, ps, a, ns, all.fits(Rs.All.end(rest, Rs.Next(e, a)), Rs.Next(e, a), Rk.end.le(rest, Rs.Next(e, a)), f), cells(rest, ps, Rs.Next(e, a), Rk.One.notes(e, a, ns), f, h))

def zeros(n: Nat, ln: Gc.Le(1n+n, 8n), +zs: Zo.Zones(), +start: U32, +rel: U32, +h: Has(zs, start, rel)) -> Mk.Ins(Rc.Links0(rel, Gr.U(n)), zs, start):
  match n ln:
    case 0n _:
      (at(zs, start, rel, U32.add(rel, 65), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 64), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}), Unit{}))
    case 1n+0n _:
      (at(zs, start, rel, U32.add(rel, 67), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 66), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}), Unit{}))
    case 1n+1n+0n _:
      (at(zs, start, rel, U32.add(rel, 69), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 68), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}), Unit{}))
    case 1n+1n+1n+0n _:
      (at(zs, start, rel, U32.add(rel, 71), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 70), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}), Unit{}))
    case 1n+1n+1n+1n+0n _:
      (at(zs, start, rel, U32.add(rel, 73), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 72), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}), Unit{}))
    case 1n+1n+1n+1n+1n+0n _:
      (at(zs, start, rel, U32.add(rel, 75), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 74), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}), Unit{}))
    case 1n+1n+1n+1n+1n+1n+0n _:
      (at(zs, start, rel, U32.add(rel, 77), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 76), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Unit{}))
    case 1n+1n+1n+1n+1n+1n+1n+0n _:
      (at(zs, start, rel, U32.add(rel, 79), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 78), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Unit{}))
    case 1n+1n+1n+1n+1n+1n+1n+1n+(+k) e:
      K.ff(Mk.Ins(Rc.Links0(rel, Gr.U(1n+1n+1n+1n+1n+1n+1n+1n+k)), zs, start), e)

def links(n: Nat, +x: U32, ln: Gc.Le(1n+n, 8n), +zs: Zo.Zones(), +start: U32, +rel: U32, +h: Has(zs, start, rel)) -> Mk.Ins(Rc.Links1(rel, Gr.U(n), x), zs, start):
  match n ln:
    case 0n _:
      (at(zs, start, rel, U32.add(rel, 65), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 64), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 65), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 64), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}), Unit{}))))
    case 1n+0n _:
      (at(zs, start, rel, U32.add(rel, 67), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 66), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 67), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 66), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}), Unit{}))))
    case 1n+1n+0n _:
      (at(zs, start, rel, U32.add(rel, 69), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 68), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 69), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 68), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}), Unit{}))))
    case 1n+1n+1n+0n _:
      (at(zs, start, rel, U32.add(rel, 71), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 70), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 71), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 70), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}), Unit{}))))
    case 1n+1n+1n+1n+0n _:
      (at(zs, start, rel, U32.add(rel, 73), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 72), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 73), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 72), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}), Unit{}))))
    case 1n+1n+1n+1n+1n+0n _:
      (at(zs, start, rel, U32.add(rel, 75), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 74), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 75), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 74), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}), Unit{}))))
    case 1n+1n+1n+1n+1n+1n+0n _:
      (at(zs, start, rel, U32.add(rel, 77), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 76), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 77), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 76), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Unit{}))))
    case 1n+1n+1n+1n+1n+1n+1n+0n _:
      (at(zs, start, rel, U32.add(rel, 79), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 78), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 79), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), (at(zs, start, rel, U32.add(rel, 78), h, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}), Unit{}))))
    case 1n+1n+1n+1n+1n+1n+1n+1n+(+k) e:
      K.ff(Mk.Ins(Rc.Links1(rel, Gr.U(1n+1n+1n+1n+1n+1n+1n+1n+k), x), zs, start), e)

def one.recs(e: Rs.One, +n: Nat, +a: Nat, +ln: Gc.Le(1n+n, 8n), +zs: Zo.Zones(), +start: U32, +rel: U32, +h: Has(zs, start, rel), c: One.cells(e, a, zs)) -> Mk.Ins(Rs.One.recs(e, rel, Gr.U(n), a), zs, start):
  match e c:
    case Rs.One{False{}, _, _, _, _, _, _} _:
      Unit{}
    case Rs.One{True{}, False{}, _, _, _, _, _} _:
      zeros(n, ln, zs, start, rel, h)
    case Rs.One{True{}, True{}, _, _, _, _, _} Tuple{c0, Tuple{c1, Tuple{c2, Tuple{c3, Tuple{c6, Tuple{c7, Tuple{c9, Tuple{c10, _}}}}}}}}:
      (at(zs, start, rel, 16, h, Inl{{==}}), (Inr{({==}, c1)}, (Inr{({==}, c0)}, (Inr{({==}, c10)}, (Inr{({==}, c9)}, (Inr{({==}, c7)}, (Inr{({==}, c6)}, (Inr{({==}, c3)}, (Inr{({==}, c2)}, links(n, S.Bytes(a), ln, zs, start, rel, h))))))))))

# LEMMA
def recs(es: Rs.Ones(), +n: Nat, +a: Nat, +cs: St.Stores(), +ln: Gc.Le(Nat.add(n, List.length(&2, Rs.One, es)), 8n), +zs: Zo.Zones(), +start: U32, +rel: U32, +h: Has(zs, start, rel), c: All.cells(es, a, zs), g: Mk.Ins(cs, zs, start)) -> Mk.Ins(Rs.All(es, rel, Gr.U(n), a, cs), zs, start):
  match es c:
    case Nil{} _:
      g
    case Con{+e, +rest} Tuple{c0, more}:
      +l1 = {(%K.add.succ(n, List.length(&2, Rs.One, rest)) : Gc.Le(_, 8n); ln) : Gc.Le(1n+Nat.add(n, List.length(&2, Rs.One, rest)), 8n)}
      recs(rest, 1n+n, Rs.Next(e, a), Kn.Over(Rs.One.recs(e, rel, Gr.U(n), a), cs), l1, zs, start, rel, h, more, Mk.over(Rs.One.recs(e, rel, Gr.U(n), a), cs, zs, start, one.recs(e, n, a, K.le.trans(1n+n, 1n+Nat.add(n, List.length(&2, Rs.One, rest)), 8n, K.le.add(1n+n, List.length(&2, Rs.One, rest)), l1), zs, start, rel, h, c0), g))

# LEMMA. es: the eight entries
def shown(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +rel: U32, +a: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +ln: Gc.Le(List.length(&2, Rs.One, es), 8n), +zs: Zo.Zones(), +start: U32, +h: Has(zs, start, rel), c: All.cells(es, a, zs), d: Mk.Ins(cs, zs, start)) -> Mk.Ins(Sr.Words(es, b, q, g, t, m, b3, b0, rel, a, tp, st, lm, nb, cs), zs, start):
  show(b, q, g, t, m, b3, b0, rel, S.Bytes(Rs.All.end(es, a)), tp, st, lm, nb, Rs.All(es, rel, 0, a, cs), zs, start, h, recs(es, 0n, a, cs, ln, zs, start, rel, h, c, d))
