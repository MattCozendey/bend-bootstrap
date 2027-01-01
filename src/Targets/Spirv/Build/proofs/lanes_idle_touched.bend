# WHAT A LANE WITHOUT WORK TOUCHES
# ================================
#
# The whole lane, from the first code of the shader to the last: all its touches are in what the deal gives it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/frames.bend as Fr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/columns.bend as C
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/places.bend as Pl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as Rr
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/report_text.bend as Rt
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/idle_run.bend as Ir
import ../../Machine/proofs/idle_reads.bend as Ird
import ../../Machine/proofs/idle_first.bend as Ifi
import ../../Machine/proofs/epoch.bend as Ep
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/park_pass.bend as Pp
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_idle_board.bend as Rb
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_apart.bend as Ap
import ./lanes_idle_words.bend as Wd
import ./lanes_first.bend as Fi
import ./lanes_idle_new.bend as Nw
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_shows.bend as Sh2
import ./lanes_idle_ready.bend as Rd
import ./lanes_idle_clock.bend as Ck
import ./lanes_idle_prelude.bend as Pe
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks_run.bend as Bu

import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/control.bend as Co1
import ../../Machine/proofs/control_own.bend as Co
import ../../Machine/proofs/control_sites.bend as Cs
import ../../Machine/proofs/lane_union.bend as Lu
import ../../Machine/proofs/width_touched.bend as Wit
import ../../Machine/proofs/begin_touched.bend as Be
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/flow_places.bend as Pl2
import ../../Machine/proofs/idle_known.bend as Ik
import ../../Machine/proofs/idle_fair.bend as If
import ../../Machine/proofs/idle_symbols.bend as Is
import ../../Machine/proofs/idle_zones.bend as Iz
import ../../Machine/proofs/idle_loops.bend as Ip
import ../../Machine/proofs/idle_passes.bend as Ie
import ../../Machine/proofs/idle_cells.bend as Ic
import ../../Machine/proofs/idle_begins.bend as Ib
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_idle_lane.bend as I

def Xs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Its class
# ---------

def Classed(+l: Nat) -> Data:
  K.P2(Yes(Nat.is_lt(Bn.Class(l), 6n)), K.P2({Bn.Highest(l) == U32.shln(1, U32.to_nat(Gr.U(Bn.Class(l)))) : U32}, K.P2({U32.shln(1, Bn.Class(l)) == Gr.U(Bn.Pow(Bn.Class(l))) : U32}, Yes(Nat.is_le(Bn.Pow(Bn.Class(l)), l)))))

def classed(p: Nat, h: Li.Le(2n+p, 64n)) -> Classed(1n+p):
  match p h:
    case 0n _:
      ({==}, ({==}, ({==}, {==})))
    case 1n _:
      ({==}, ({==}, ({==}, {==})))
    case 2n _:
      ({==}, ({==}, ({==}, {==})))
    case 3n _:
      ({==}, ({==}, ({==}, {==})))
    case 4n _:
      ({==}, ({==}, ({==}, {==})))
    case 5n _:
      ({==}, ({==}, ({==}, {==})))
    case 6n _:
      ({==}, ({==}, ({==}, {==})))
    case 7n _:
      ({==}, ({==}, ({==}, {==})))
    case 8n _:
      ({==}, ({==}, ({==}, {==})))
    case 9n _:
      ({==}, ({==}, ({==}, {==})))
    case 10n _:
      ({==}, ({==}, ({==}, {==})))
    case 11n _:
      ({==}, ({==}, ({==}, {==})))
    case 12n _:
      ({==}, ({==}, ({==}, {==})))
    case 13n _:
      ({==}, ({==}, ({==}, {==})))
    case 14n _:
      ({==}, ({==}, ({==}, {==})))
    case 15n _:
      ({==}, ({==}, ({==}, {==})))
    case 16n _:
      ({==}, ({==}, ({==}, {==})))
    case 17n _:
      ({==}, ({==}, ({==}, {==})))
    case 18n _:
      ({==}, ({==}, ({==}, {==})))
    case 19n _:
      ({==}, ({==}, ({==}, {==})))
    case 20n _:
      ({==}, ({==}, ({==}, {==})))
    case 21n _:
      ({==}, ({==}, ({==}, {==})))
    case 22n _:
      ({==}, ({==}, ({==}, {==})))
    case 23n _:
      ({==}, ({==}, ({==}, {==})))
    case 24n _:
      ({==}, ({==}, ({==}, {==})))
    case 25n _:
      ({==}, ({==}, ({==}, {==})))
    case 26n _:
      ({==}, ({==}, ({==}, {==})))
    case 27n _:
      ({==}, ({==}, ({==}, {==})))
    case 28n _:
      ({==}, ({==}, ({==}, {==})))
    case 29n _:
      ({==}, ({==}, ({==}, {==})))
    case 30n _:
      ({==}, ({==}, ({==}, {==})))
    case 31n _:
      ({==}, ({==}, ({==}, {==})))
    case 32n _:
      ({==}, ({==}, ({==}, {==})))
    case 33n _:
      ({==}, ({==}, ({==}, {==})))
    case 34n _:
      ({==}, ({==}, ({==}, {==})))
    case 35n _:
      ({==}, ({==}, ({==}, {==})))
    case 36n _:
      ({==}, ({==}, ({==}, {==})))
    case 37n _:
      ({==}, ({==}, ({==}, {==})))
    case 38n _:
      ({==}, ({==}, ({==}, {==})))
    case 39n _:
      ({==}, ({==}, ({==}, {==})))
    case 40n _:
      ({==}, ({==}, ({==}, {==})))
    case 41n _:
      ({==}, ({==}, ({==}, {==})))
    case 42n _:
      ({==}, ({==}, ({==}, {==})))
    case 43n _:
      ({==}, ({==}, ({==}, {==})))
    case 44n _:
      ({==}, ({==}, ({==}, {==})))
    case 45n _:
      ({==}, ({==}, ({==}, {==})))
    case 46n _:
      ({==}, ({==}, ({==}, {==})))
    case 47n _:
      ({==}, ({==}, ({==}, {==})))
    case 48n _:
      ({==}, ({==}, ({==}, {==})))
    case 49n _:
      ({==}, ({==}, ({==}, {==})))
    case 50n _:
      ({==}, ({==}, ({==}, {==})))
    case 51n _:
      ({==}, ({==}, ({==}, {==})))
    case 52n _:
      ({==}, ({==}, ({==}, {==})))
    case 53n _:
      ({==}, ({==}, ({==}, {==})))
    case 54n _:
      ({==}, ({==}, ({==}, {==})))
    case 55n _:
      ({==}, ({==}, ({==}, {==})))
    case 56n _:
      ({==}, ({==}, ({==}, {==})))
    case 57n _:
      ({==}, ({==}, ({==}, {==})))
    case 58n _:
      ({==}, ({==}, ({==}, {==})))
    case 59n _:
      ({==}, ({==}, ({==}, {==})))
    case 60n _:
      ({==}, ({==}, ({==}, {==})))
    case 61n _:
      ({==}, ({==}, ({==}, {==})))
    case 62n _:
      ({==}, ({==}, ({==}, {==})))
    case 63n++q no:
      K.ff(Classed(64n+q), no)

def class.below(+l: Nat, +wn: Nat, +hw: Li.Le(1n+l, wn), +w64: Li.Le(wn, 64n), c: Classed(l)) -> Yes(U32.is_lt(U32.shln(1, Bn.Class(l)), Gr.U(wn))):
  match c:
    case Tuple{_, Tuple{_, Tuple{+e, +le}}}:
      +m = Bn.Pow(Bn.Class(l))
      +lt = K.le.trans(1n+m, 1n+l, wn, le, hw)
      %Equal.sym(U32, U32.shln(1, Bn.Class(l)), Gr.U(m), e) : Yes(U32.is_lt(_, Gr.U(wn)))
      Equal.trans(Bool, U32.is_lt(Gr.U(m), Gr.U(wn)), Nat.is_lt(m, wn), True{}, Wi.lt.word(m, wn, Nu.fits.le(Nm.n32(), m, 64n, K.le.trans(m, l, 64n, le, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), K.le.trans(1n+l, wn, 64n, hw, w64))), {==}), Nu.fits.le(Nm.n32(), wn, 64n, w64, {==})), K.le.lt(m, wn, lt))

def some(+p: Nat) -> Li.Le(1n, 1n+p):
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

# The words of the slice
# ----------------------

def at(+bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +i: Nat, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n), +g: Li.Le(1n+i, 128n)) -> Bt.Slot.is(bs, two, l, i, Ls.Get(bs, two, l, 1n, Gr.U(i))):
  %Ln.place(two, l, Ln.Halves(two), i, Ln.halves(two)) : {Me.Read(bs, 0, _) == Some{Ls.Get(bs, two, l, 1n, Gr.U(i))} : Maybe<&2, U32>}
  K.p2.fst({Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Gr.U(i))) == Some{Ls.Get(bs, two, l, 1n, Gr.U(i))} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 1n, Gr.U(i)) == True{} : Bool}, Ls.link(bs, two, l, z, i, f, h, g))

def at.own(+bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n)) -> {Me.Read(bs, 0, Gr.U(Nat.mul(l, Sl.Slice.size(two)))) == Some{Ls.Get(bs, two, l, 0n, 0)} : Maybe<&2, U32>}:
  +m = Nat.mul(l, Sl.Slice.size(two))
  %(Gr.eq([m], Nil{}, {Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}} : Gr.G}, {Gr.G.n{Li.E.v{0n}} : Gr.G}, {==}) : {Gr.U(Nat.add(m, 0n)) == Gr.U(m) : U32}) : {Me.Read(bs, 0, _) == Some{Ls.Get(bs, two, l, 0n, 0)} : Maybe<&2, U32>}
  %Ls.own.place(l, two, 0n) : {Me.Read(bs, 0, _) == Some{Ls.Get(bs, two, l, 0n, 0)} : Maybe<&2, U32>}
  K.p2.fst({Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0n, 0)) == Some{Ls.Get(bs, two, l, 0n, 0)} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 0) == True{} : Bool}, Ls.own(bs, two, l, z, 0n, f, h, {==}))

def there(+bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +i: Nat, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n), +g: Li.Le(1n+i, 128n)) -> Ic.There(bs, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)))):
  (Ls.Get(bs, two, l, 1n, Gr.U(i)), at(bs, two, l, z, i, f, h, g))

def valued(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32, +e: {Ls.Get(bs, two, l, 1n, Gr.U(i)) == x : U32}, h: Bt.Slot.is(bs, two, l, i, Ls.Get(bs, two, l, 1n, Gr.U(i)))) -> Bt.Slot.is(bs, two, l, i, x):
  %e : Bt.Slot.is(bs, two, l, i, _)
  h

def not.ne(+e: U32, +x: U32, +h: {e == x : U32}) -> {U32.is_ne(e, x) == False{} : Bool}:
  %h : {U32.is_ne(e, _) == False{} : Bool}
  Equal.cong(Bool, Bool, q => Bool.not(q), U32.is_eq(e, e), True{}, Q.eq.same(e))

# what it knows of its epoch. new: whether that is another one
def Aged(new: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32) -> Data:
  K.P2(Ic.Four(new, bs, two, l, e, Ls.Get(bs, two, l, 1n, 47)), {U32.is_ne(e, Ls.Get(bs, two, l, 1n, 47)) == new : Bool})

def aged(+bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +e: U32, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n), a: Rd.Ages(bs, two, l, e)) -> Sigma<&2, &2, Bool, +new => Aged(new, bs, two, l, e)>:
  match a:
    case Inl{+ne}:
      (True{}, ((at(bs, two, l, z, 47n, f, h, {==}), (there(bs, two, l, z, 17n, f, h, {==}), (there(bs, two, l, z, 44n, f, h, {==}), (there(bs, two, l, z, 45n, f, h, {==}), there(bs, two, l, z, 104n, f, h, {==}))))), ne))
    case Inr{Tuple{+ee, Tuple{+z45, Tuple{+z44, Tuple{+z17, Tuple{+z104, _}}}}}}:
      (False{}, ((valued(bs, two, l, 47n, e, Equal.sym(U32, e, Ls.Get(bs, two, l, 1n, 47), ee), at(bs, two, l, z, 47n, f, h, {==})), (valued(bs, two, l, 17n, 0, z17, at(bs, two, l, z, 17n, f, h, {==})), (valued(bs, two, l, 44n, 0, z44, at(bs, two, l, z, 44n, f, h, {==})), (valued(bs, two, l, 45n, 0, z45, at(bs, two, l, z, 45n, f, h, {==})), valued(bs, two, l, 104n, 0, z104, at(bs, two, l, z, 104n, f, h, {==})))))), not.ne(e, Ls.Get(bs, two, l, 1n, 47), ee)))

# From Group.start on
# -------------------

def Goes(+k: Nat, +n: Nat, +two: Nat, +p: Nat, +b: Bool, +es: D.Deals(), +vs: Xs(), +bs: Mm.Buffers) -> Data:
  K.P2(Zo.Inside(T.Code.touches(If.Start(), Gr.U(1n+p), 0, 0, vs, bs), Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es)), Lu.Then(Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, vs, bs), ws => cs => Ip.Goal(k, Gr.U(1n+p), ws, cs, Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es))))

def fits32(+bs: Mm.Buffers, +two: Nat, +z: U32, f: Rd.Fit(bs, two, z)) -> Cs.Fits(two):
  match f:
    case Tuple{_, Tuple{+le, +g}}:
      Nu.fits.more(Nm.n30(), 2n, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), Nu.fits.le(Nm.n30(), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(z), le, g))

def goes(+k: Nat, +n: Nat, +two: Nat, +p: Nat, +b: Bool, +e: U32, +u: Nat, +z: U32, +xs: Xs(), +es: D.Deals(), +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +hv: L.Has.all(Ic.Begun(two, 1n+p, Bn.Class(1n+p), Wt.Wide(n)), vs), +hw: Li.Le(2n+p, Wt.Wide(n)), +u64: Li.Le(u, 64n), +ha: Wit.Has(Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es)),
  h: I.Asleep(xs, bs, two, 1n+p, b, e, u, Wt.Wide(n), z), cl: Classed(1n+p), ag: Sigma<&2, &2, Bool, +new => Aged(new, bs, two, 1n+p, e)>) -> Goes(k, n, two, p, b, es, vs, bs):
  match h cl ag:
    case Tuple{+ft, Tuple{+g4, Tuple{Tuple{+pa, Tuple{+ck, Tuple{+sx, Tuple{+sy, +ex}}}}, Tuple{Tuple{+t1, Tuple{_, +t3}}, Tuple{Tuple{+ln, Tuple{+ca, +sh}}, Tuple{+hy, _}}}}}} Tuple{+hk, Tuple{+e1, Tuple{+e2, +le}}} Tuple{+new, Tuple{+fo, +hn}}:
      +w64 = Wi.wide.le(n)
      +lt = {K.le.trans(2n+p, Wt.Wide(n), 64n, hw, w64) : Li.Le(2n+p, 64n)}
      +f = Rd.fit.fine(bs, two, z, ft)
      +f32 = fits32(bs, two, z, ft)
      +br = {Ls.Get(bs, two, 1n+p, 1n, Gr.U(Bt.Place(b, 0n))) : U32}
      +asks = {U32.is_ne(U32.and(br, 29), 0) : Bool}
      +y = {Ls.Get(bs, two, 1n+p, 0n, 0) : U32}
      +ep = {Ls.Get(bs, two, 1n+p, 1n, 47) : U32}
      +co = {(f32, (K.le.lt(1n+p, 64n, lt), (hk, (class.below(1n+p, Wt.Wide(n), hw, w64, (hk, (e1, (e2, le)))), (ha, Rd.not.first(1n+p, some(p), lt)))))) : Ie.Cond(two, p, b, Bn.Class(1n+p), Gr.U(Wt.Wide(n)), es)}
      +fi = {((some(p), lt), (f32, (ex, (hn, ({==}, hy))))) : Is.Fit(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br)}
      +wo = {(t3, (at.own(bs, two, 1n+p, z, f, lt), (sx, (sy, (t1, (at(bs, two, 1n+p, z, Bt.Place(b, 0n), f, lt, Nw.place.in(b)), fo)))))) : Ic.Words(two, 1n+p, b, new, asks, e, ep, y, pa, ck, br, u, Wt.Wide(n), Bn.Class(1n+p), bs)}
      +be = {(co, (fi, (g4, (r, (hv, (wo, (w64, (u64, (ln, (ca, sh)))))))))) : Ib.Before(two, b, new, asks, e, ep, y, pa, ck, br, p, Bn.Class(1n+p), es, u, Wt.Wide(n), xs, vs, bs)}
      (Ib.inside(two, b, new, asks, e, ep, y, pa, ck, br, p, Bn.Class(1n+p), es, u, Wt.Wide(n), xs, vs, bs, be), Ib.start(k, two, b, new, asks, e, ep, y, pa, ck, br, p, Bn.Class(1n+p), es, u, Wt.Wide(n), xs, vs, bs, be))

# From the first code on
# ----------------------

def Kept(+n: Nat) -> L.Sets():
  [L.Known{G.On(), 1}, L.Known{G.Aside(), 0}, L.Known{G.Fail(), 0}, L.Known{G.Wish(), 0}, L.Known{G.FL(), 0}, L.Known{G.FH(), 0}, L.Known{G.OL(), 0}, L.Known{G.OH(), 0}, L.Known{G.PL(), 0}, L.Known{G.PH(), 0}, L.Known{G.QL(), 0}, L.Known{G.QH(), 0}, L.Known{G.Vars(), Gr.U(Wt.Wide(n))}]

def begun.vars(+n: Nat, +two: Nat, +p: Nat, +tn: U32, +ws: Xs(), +r: L.Room(ws), +hb: Bt.Vars.has(ws, Pr.Peer.parent_bit(), Bn.Highest(1n+p)), c: Classed(1n+p), h: L.Has.all(Kept(n), ws)) -> L.Has.all(Ic.Begun(two, 1n+p, Bn.Class(1n+p), Wt.Wide(n)), Pe.Starts(two, 1n+p, tn, ws)):
  match c h:
    case Tuple{_, Tuple{+e, _}} Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+f1, Tuple{+f2, Tuple{+f3, Tuple{+f4, Tuple{+f5, Tuple{+f6, Tuple{+f7, Tuple{+f8, Tuple{+hw, _}}}}}}}}}}}}}:
      +us = {[L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(1n+p, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(1n+p)}] : L.Sets()}
      (L.knows(us, ws, G.On(), 1, r, {==}, h1), (L.knows(us, ws, G.Base(), Is.Base(two, 1n+p), r, {==}, {==}), (L.knows(us, ws, G.Me(), Gr.U(1n+p), r, {==}, {==}), (L.knows(us, ws, G.Aside(), 0, r, {==}, h2), (L.knows(us, ws, G.Fail(), 0, r, {==}, h3), (L.knows(us, ws, G.Wish(), 0, r, {==}, h4), (L.knows(us, ws, G.FL(), 0, r, {==}, f1), (L.knows(us, ws, G.FH(), 0, r, {==}, f2), (L.knows(us, ws, G.OL(), 0, r, {==}, f3), (L.knows(us, ws, G.OH(), 0, r, {==}, f4), (L.knows(us, ws, G.PL(), 0, r, {==}, f5), (L.knows(us, ws, G.PH(), 0, r, {==}, f6), (L.knows(us, ws, G.QL(), 0, r, {==}, f7), (L.knows(us, ws, G.QH(), 0, r, {==}, f8),
        (L.knows(us, ws, Pr.Peer.parent_bit(), U32.shln(1, U32.to_nat(Gr.U(Bn.Class(1n+p)))), r, {==}, (%e : Bt.Vars.has(ws, Pr.Peer.parent_bit(), _); hb)), (L.knows(us, ws, G.Vars(), Gr.U(Wt.Wide(n)), r, {==}, hw), Unit{}))))))))))))))))

# what comes behind a code that ends
def behind(m: Maybe<&2, Me.St>, -f: Xs() -> Mm.Buffers -> T.Touches(), +ws: Xs(), +cs: Mm.Buffers, +zs: Zo.Zones(), +e: {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, h: Zo.Inside(f(ws)(cs), zs)) -> Zo.Inside(T.After(m, f), zs):
  %Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, cs}}, e) : Zo.Inside(T.After(_, f), zs)
  h

def owned(b: Bool) -> Yes(Pl2.Owned(1n, b, 23n)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def clock.own(+two: Nat, +p: Nat, +b: Bool, +w: U32, +es: D.Deals(), +t: Bool, +f: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n))) -> Be.Clocked(Ie.Zs(two, p, b, w, es), 1n+p, two, t):
  Dd.zones.more(Co1.Row(Co1.Control(two, b, w), 0, 0n), es, 1n+p, T.Touch{t, 0, P.At(1n+p, two, 23n)}, Iz.link(two, p, b, w, t, 23, P.At(1n+p, two, 23n), f, o, owned(b), P.own(1n+p, two, 23n)))

# the word that says how many turns a dispatch has
def turns.read(+two: Nat, +p: Nat, +b: Bool, +w: U32, +es: D.Deals()) -> Yes(Zo.Zones.have(Ie.Zs(two, p, b, w, es), T.Touch{False{}, 0, 2})):
  Dd.zones.more(Co1.Row(Co1.Control(two, b, w), 0, 0n), es, 1n+p, T.Touch{False{}, 0, 2}, Co1.word(Co1.Control(two, b, w), 0, 0n, 2n, 1n+p, False{}, 2, {==}, {==}))

def begins(+two: Nat, +p: Nat, +tn: U32, +ws: Xs(), +cs: Mm.Buffers, +zs: Zo.Zones(), +z: Wit.Has(zs), +t2: Yes(Zo.Zones.have(zs, T.Touch{False{}, 0, 2})), +s64: {U32.mul(Gr.U(1n+p), Gr.U(Sl.Slice.size(two))) == Gr.U(Nat.mul(1n+p, Sl.Slice.size(two))) : U32}, +got: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +ht: {Me.Read(cs, 0, 2) == Some{tn} : Maybe<&2, U32>},
  h: Zo.Inside(T.Code.touches(If.Start(), Gr.U(1n+p), 0, 0, Pe.Starts(two, 1n+p, tn, ws), cs), zs)) -> Zo.Inside(T.Code.touches(Wi.Start.code(), Gr.U(1n+p), 0, 0, ws, cs), zs):
  +n = Gr.U(1n+p)
  +c3 = G.Group.slice(G.Group.start())
  +c2 = Ma.Let(G.Turns(), Sh.Exp.at{0, G.K(2)}, c3)
  +c1 = Ma.Let(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), c2)
  +w1 = L.Puts([L.Known{G.Me(), n}], ws)
  +w2 = L.Puts([L.Known{G.Base(), Gr.U(Nat.mul(1n+p, Sl.Slice.size(two)))}, L.Known{G.Me(), n}], ws)
  Wit.set(G.Me(), Sh.Exp.lane{}, c1, n, ws, cs, n, zs, {==}, Unit{},
    Wit.set(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), c2, n, w1, cs, Gr.U(Nat.mul(1n+p, Sl.Slice.size(two))), zs, Pe.base(1n+p, two, w1, cs, s64, got), (z, Unit{}),
      Wit.set(G.Turns(), Sh.Exp.at{0, G.K(2)}, c3, n, w2, cs, tn, zs, ht, (t2, Unit{}), h)))

# the code behind the width
def body(+n: Nat, +size: U32, +two: Nat, +p: Nat, +tn: U32, +ws: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +zs: Zo.Zones(), +ga: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +z: Wit.Has(zs), +r1: Be.Clocked(zs, 1n+p, two, False{}), +w1: Be.Clocked(zs, 1n+p, two, True{}), +sl: Se.Small(1n+p),
  +run: {Me.Code.run(Pe.Began(), Gr.U(1n+p), 0, 0, Wt.Began(n, size), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, h: Zo.Inside(T.Code.touches(Wi.Start.code(), Gr.U(1n+p), 0, 0, ws, cs), zs)) -> Zo.Inside(T.Code.touches(Wt.Body(Wi.Start.code()), Gr.U(1n+p), 0, 0, Wt.Began(n, size), bs), zs):
  +u = Gr.U(1n+p)
  +vs = Wt.Began(n, size)
  +m1 = Me.Code.run(Pe.Began(), u, 0, 0, vs, bs)
  +m2 = Me.Code.run(G.When(G.V(G.On()), Pe.Began()), u, 0, 0, vs, bs)
  +e2 = {Equal.trans(Maybe<&2, Me.St>, m2, m1, Some{Me.St{ws, cs}}, Wi.when(G.V(G.On()), Pe.Began(), u, vs, bs, True{}, {==}), run) : {m2 == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}}
  Lu.both(T.Code.touches(G.When(G.V(G.On()), Pe.Began()), u, 0, 0, vs, bs), T.After(m2, us => ds => T.Code.touches(Wi.Start.code(), u, 0, 0, us, ds)), zs,
    Lu.both(T.Code.touches(Pe.Began(), u, 0, 0, vs, bs), T.After(m1, us => ds => Nil{}), zs, Be.peers(1n+p, two, vs, bs, zs, sl, ga, z, r1, w1), behind(m1, us => ds => Nil{}, ws, cs, zs, run, Unit{})),
    behind(m2, us => ds => T.Code.touches(Wi.Start.code(), u, 0, 0, us, ds), ws, cs, zs, e2, h))

# the loop, and the last code
def split(m: Maybe<&2, Me.St>, +k: Nat, +n: U32, +zs: Zo.Zones(), h: Lu.Then(m, ws => cs => Ip.Goal(k, n, ws, cs, zs))) -> K.P2(Lu.Then(m, ws => cs => Lu.Each(k, G.Group.slice(G.Group.pass()), n, ws, cs, zs)), Lu.Then(Me.St.then(m, ws => cs => Lo.Loop.run(k, Ma.V(Ma.Run()), G.Group.slice(G.Group.pass()), n, ws, cs)), ws => cs => Zo.Inside(T.Code.touches(Lu.End(), n, 0, 0, ws, cs), zs))):
  match m h:
    case None{} _:
      (Unit{}, Unit{})
    case Some{Me.St{+ws, +cs}} +x:
      x

def Within(+k: Nat, +n: Nat, +size: U32, +two: Nat, +p: Nat, +b: Bool, +es: D.Deals(), +bs: Mm.Buffers) -> Data:
  Zo.Inside(T.Touched(G.Group.shader(), Wt.Vars(n, size), k, Gr.U(1n+p), bs), Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es))

def parts(+k: Nat, +n: Nat, +size: U32, +two: Nat, +p: Nat, +b: Bool, +es: D.Deals(), +bs: Mm.Buffers, +cs: Mm.Buffers, +us: Xs(), +e: {Me.Code.run(G.Group.wide(Wi.Start.code()), Gr.U(1n+p), 0, 0, Wt.Vars(n, size), bs) == Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, us, cs) : Maybe<&2, Me.St>},
  +a: Zo.Inside(T.Code.touches(Lu.Begin(), Gr.U(1n+p), 0, 0, Wt.Vars(n, size), bs), Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es)), +g: Lu.Then(Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, us, cs), ws => ds => Ip.Goal(k, Gr.U(1n+p), ws, ds, Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es)))) -> Within(k, n, size, two, p, b, es, bs):
  +m = Me.Code.run(Lu.Begin(), Gr.U(1n+p), 0, 0, Wt.Vars(n, size), bs)
  +g2 = {(%Equal.sym(Maybe<&2, Me.St>, m, Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, us, cs), e) : Lu.Then(_, ws => ds => Ip.Goal(k, Gr.U(1n+p), ws, ds, Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es))); g) : Lu.Then(m, ws => ds => Ip.Goal(k, Gr.U(1n+p), ws, ds, Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es)))}
  Lu.lane(Wt.Vars(n, size), k, Gr.U(1n+p), bs, Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es), (a, split(m, k, Gr.U(1n+p), Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es), g2)))

def aged.of(+xs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +u: Nat, +wn: Nat, +z: U32, +lt: Li.Le(1n+l, 64n), h: I.Asleep(xs, bs, two, l, b, e, u, wn, z)) -> Sigma<&2, &2, Bool, +new => Aged(new, bs, two, l, e)>:
  match h:
    case Tuple{+ft, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +ag}}}}}}}:
      aged(bs, two, l, z, e, Rd.fit.fine(bs, two, z, ft), lt, ag)

def joined(+k: Nat, +n: Nat, +size: U32, +two: Nat, +p: Nat, +b: Bool, +es: D.Deals(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Xs(), +tn: U32, +ha: Wit.Has(Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es)), +hl: Li.Le(2n+p, n), fn: I.Host(n, size, two, bs), +sl: Se.Small(1n+p), +s64: {U32.mul(Gr.U(1n+p), Gr.U(Sl.Slice.size(two))) == Gr.U(Nat.mul(1n+p, Sl.Slice.size(two))) : U32}, +g3: {Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +t3: {Me.Read(cs, 0, 2) == Some{tn} : Maybe<&2, U32>},
  +run: {Me.Code.run(Pe.Began(), Gr.U(1n+p), 0, 0, Wt.Began(n, size), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +f32: Cs.Fits(two), +o: Yes(Nat.is_lt(1n+p, 64n)), +e: {Me.Code.run(G.Group.wide(Wi.Start.code()), Gr.U(1n+p), 0, 0, Wt.Vars(n, size), bs) == Me.Code.run(If.Start(), Gr.U(1n+p), 0, 0, Pe.Starts(two, 1n+p, tn, ws), cs) : Maybe<&2, Me.St>},
  go: Goes(k, n, two, p, b, es, Pe.Starts(two, 1n+p, tn, ws), cs)) -> Within(k, n, size, two, p, b, es, bs):
  match fn go:
    case Tuple{+p1, Tuple{+f, Tuple{+hs, +ga}}} Tuple{+a, +g}:
      parts(k, n, size, two, p, b, es, bs, cs, Pe.Starts(two, 1n+p, tn, ws), e,
        Wit.wide(n, size, two, bs, 1n+p, Wi.Start.code(), Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es), ha, hl, p1, f, hs, ga, _e => body(n, size, two, p, tn, ws, bs, cs, Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es), ga, ha, clock.own(two, p, b, Gr.U(Wt.Wide(n)), es, False{}, f32, o), clock.own(two, p, b, Gr.U(Wt.Wide(n)), es, True{}, f32, o), sl, run,
          begins(two, p, tn, ws, cs, Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es), ha, turns.read(two, p, b, Gr.U(Wt.Wide(n)), es), s64, g3, t3, a))), g)

def from.clock(+k: Nat, +n: Nat, +size: U32, +two: Nat, +p: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +es: D.Deals(), +ha: Wit.Has(Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es)), +fn: I.Host(n, size, two, bs), +hw: Li.Le(2n+p, Wt.Wide(n)), +hl: Li.Le(2n+p, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: I.Asleep(xs, bs, two, 1n+p, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n),
  +ws: Xs(), +cs: Mm.Buffers, +r: L.Room(ws), +hb: Bt.Vars.has(ws, Pr.Peer.parent_bit(), Bn.Highest(1n+p)), +hv: L.Has.all(Kept(n), ws), +pu: Ck.Put(bs, cs, two, 1n+p), +run: {Me.Code.run(Pe.Began(), Gr.U(1n+p), 0, 0, Wt.Began(n, size), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Within(k, n, size, two, p, b, es, bs):
  +l = {1n+p : Nat}
  +w64 = Wi.wide.le(n)
  +lt = {K.le.trans(2n+p, Wt.Wide(n), 64n, hw, w64) : Li.Le(2n+p, 64n)}
  +ft = I.asleep.fit(xs, bs, two, 1n+p, b, e, u, Wt.Wide(n), size, hs)
  +f30 = Rd.fit.fits(bs, two, size, ft)
  +f32 = fits32(bs, two, size, ft)
  +o = K.le.lt(1n+p, 64n, lt)
  +vs = Pe.Starts(two, 1n+p, tn, ws)
  +ga = I.host.two(n, size, two, bs, fn)
  +g3 = I.code.kept(bs, cs, two, 1n+p, pu, ga)
  +t3 = I.turns(bs, cs, two, 1n+p, f30, some(p), lt, pu, tn, ht)
  +sl = I.small(1n+p, lt)
  +s64 = Pl.mul(1n+p, Sl.Slice.size(two), sl)
  +cl = classed(p, lt)
  +hs2 = I.asleep(xs, bs, cs, two, 1n+p, f30, some(p), lt, pu, b, e, u, Wt.Wide(n), size, u64, hs)
  +go = {goes(k, n, two, p, b, e, u, size, xs, es, vs, cs, L.room.puts([L.Known{G.Turns(), tn}, L.Known{G.Base(), Gr.U(Nat.mul(1n+p, Sl.Slice.size(two)))}, L.Known{G.Me(), Gr.U(1n+p)}], ws, r), begun.vars(n, two, p, tn, ws, r, hb, cl, hv), hw, u64, ha, hs2, cl, aged.of(xs, cs, two, 1n+p, b, e, u, Wt.Wide(n), size, lt, hs2)) : Goes(k, n, two, p, b, es, vs, cs)}
  joined(k, n, size, two, p, b, es, bs, cs, ws, tn, ha, hl, fn, sl, s64, g3, t3, run, f32, o,
    Pe.wide(n, size, two, 1n+p, tn, bs, cs, ws, hl, K.le.lt(1n+p, Wt.Wide(n), hw), I.host(n, size, two, bs, fn), run, s64, g3, t3), go)

def clocked(+k: Nat, +n: Nat, +size: U32, +two: Nat, +p: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +es: D.Deals(), +ha: Wit.Has(Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es)), +fn: I.Host(n, size, two, bs), +hw: Li.Le(2n+p, Wt.Wide(n)), +hl: Li.Le(2n+p, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: I.Asleep(xs, bs, two, 1n+p, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n),
  +x: U32, +pe: Pe.Peers(Wt.Began(n, size), bs, two, 1n+p, Gr.U(Wt.Wide(n)), x), c: Wr.Can(bs, 0, Gr.U(Ck.Clock(two, 1n+p)), Pe.found.y(Wt.Began(n, size), bs, two, 1n+p, Pe.found(Wt.Began(n, size), bs, two, 1n+p, Gr.U(Wt.Wide(n)), x, pe)))) -> Within(k, n, size, two, p, b, es, bs):
  match c:
    case Tuple{+cs, +w}:
      +ws = Pe.found.ws(Wt.Began(n, size), bs, two, 1n+p, Pe.found(Wt.Began(n, size), bs, two, 1n+p, Gr.U(Wt.Wide(n)), x, pe))
      +run = Pe.found.run(Wt.Began(n, size), bs, two, 1n+p, Pe.found(Wt.Began(n, size), bs, two, 1n+p, Gr.U(Wt.Wide(n)), x, pe), cs, w)
      from.clock(k, n, size, two, p, u, xs, b, e, tn, bs, es, ha, fn, hw, hl, ht, hs, u64, ws, cs, Ro.room(Pe.Began(), Gr.U(1n+p), 0, 0, Wt.Began(n, size), bs, ws, cs, {==}, run), Pe.found.bit(Wt.Began(n, size), bs, two, 1n+p, Pe.found(Wt.Began(n, size), bs, two, 1n+p, Gr.U(Wt.Wide(n)), x, pe)),
        Pe.founds(Kept(n), Wt.Began(n, size), bs, two, 1n+p, Gr.U(Wt.Wide(n)), x, pe, (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))), (Pe.found.y(Wt.Began(n, size), bs, two, 1n+p, Pe.found(Wt.Began(n, size), bs, two, 1n+p, Gr.U(Wt.Wide(n)), x, pe)), w), run)

def peers(+k: Nat, +n: Nat, +size: U32, +two: Nat, +p: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +es: D.Deals(), +ha: Wit.Has(Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es)), +fn: I.Host(n, size, two, bs), +hw: Li.Le(2n+p, Wt.Wide(n)), +hl: Li.Le(2n+p, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: I.Asleep(xs, bs, two, 1n+p, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n),
  x: Sigma<&2, &2, U32, x => Bt.Slot.is(bs, two, 1n+p, 23n, x)>, c: @+y: U32 -> Wr.Can(bs, 0, Gr.U(Ck.Clock(two, 1n+p)), y)) -> Within(k, n, size, two, p, b, es, bs):
  match x:
    case Tuple{+x, +hx}:
      +pe = {(K.le.lt(1n+p, 64n, K.le.trans(2n+p, Wt.Wide(n), 64n, hw, Wi.wide.le(n))), ({==}, ({==}, (I.host.two(n, size, two, bs, fn), hx)))) : Pe.Peers(Wt.Began(n, size), bs, two, 1n+p, Gr.U(Wt.Wide(n)), x)}
      clocked(k, n, size, two, p, u, xs, b, e, tn, bs, es, ha, fn, hw, hl, ht, hs, u64, x, pe, c(Pe.found.y(Wt.Began(n, size), bs, two, 1n+p, Pe.found(Wt.Began(n, size), bs, two, 1n+p, Gr.U(Wt.Wide(n)), x, pe))))

# LEMMA. All that a lane without work touches, from the first code of the shader to the last, is in what the deal gives it
def lane(+k: Nat, +n: Nat, +size: U32, +two: Nat, +p: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +es: D.Deals(), +ha: Wit.Has(Ie.Zs(two, p, b, Gr.U(Wt.Wide(n)), es)), +fn: I.Host(n, size, two, bs), +hw: Li.Le(2n+p, Wt.Wide(n)), +hl: Li.Le(2n+p, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: I.Asleep(xs, bs, two, 1n+p, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n)) -> Within(k, n, size, two, p, b, es, bs):
  +g = Rd.fit.fine(bs, two, size, I.asleep.fit(xs, bs, two, 1n+p, b, e, u, Wt.Wide(n), size, hs))
  +hc = Ls.inside(1n+p, two, Nat.add(Sl.Slice.links(two), 23n), K.le.trans(2n+p, Wt.Wide(n), 64n, hw, Wi.wide.le(n)), Wd.links.in(two, 23n, {==}))
  peers(k, n, size, two, p, u, xs, b, e, tn, bs, es, ha, fn, hw, hl, ht, hs, u64, Fi.read(bs, two, size, Ck.Clock(two, 1n+p), g, hc), +y => Wr.can(bs, 0, Gr.U(Ck.Clock(two, 1n+p)), y, I.there(bs, two, size, Ck.Clock(two, 1n+p), g, hc)))
