# The second Halt of a turn
# =========================
#
# After the first of two last stops Collected of ../../Machine/group.bend sets the words Goes and Wish: in the same turn the first lane comes into Halt again. Here: the buffers that Collected leaves are what the way into a stop
# asks for (Machine and Reads of lanes_halt_enter.bend), so Halt goes on to the collection, on the buffers of a stop at the same call.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rr
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Cd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/halt_text.bend as Y
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_ground.bend as E
import ../../Code/impl.bend as Ck
import ./lanes_make_grows.bend as Mg
import ./lanes_ground_start.bend as Es
import ./lanes_halt_into.bend as Hi
import ./lanes_halt_start.bend as Hs
import ./lanes_halt_numbers.bend as Hn
import ./lanes_halt_run.bend as Hr
import ./lanes_halt_same.bend as Hx
import ./lanes_halt_regs.bend as Hr0
import ./lanes_halt_plan.bend as Hp0
import ./lanes_halt_means.bend as Hd
import ./lanes_halt_ground.bend as Hg
import ./lanes_halt_second.bend as Hz
import ./lanes_halt_next.bend as Hy
import ./lanes_halt_enter.bend as He
import ./lanes_halt_mid.bend as Hm1
import ./lanes_halt_after.bend as Af
import ./lanes_halt_between.bend as Hb

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Blks() -> Data:
  List<&2, A.Blk>

# What is known
# -------------

# the collection does not make the memory shorter
def Grows(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nat, b => Mg.Grown(v, w, a, b)))

def ends.up(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, h: Grows(u, v), s: Hx.Marks.same(v, w, two)) -> E.Ends.up(u, w):
  (+a, (+b, (r, ((+x, +y), l)))) = h
  (_, (_, (_, (_, (_, (_, (_, (+e, +f)))))))) = s
  Mg.up(u, w, a, b, (r, (((Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 28), Me.Read(v, 0, 28), Some{Ck.Low8(b)}, e, K.p2.fst({Me.Read(v, 0, 28) == Some{Ck.Low8(b)} : Maybe<&2, U32>}, {Me.Read(v, 0, 29) == Some{0} : Maybe<&2, U32>}, x)), Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 29), Me.Read(v, 0, 29), Some{0}, f, K.p2.snd({Me.Read(v, 0, 28) == Some{Ck.Low8(b)} : Maybe<&2, U32>}, {Me.Read(v, 0, 29) == Some{0} : Maybe<&2, U32>}, x))), y), l)))

# v0: the buffers of the first stop, bs: those after its collection, us: those after Collected. The registers are the ones that the collection ends with, all other words of the lane are as they were, and the words of the checkpoint too
def Leaves(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, +w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs0: List<&2, U32>, +bs: Mm.Buffers, +n0: U32, +us: Mm.Buffers, +v0: Mm.Buffers, +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +fx: Ss.Fix) -> Data:
  Gc.And(Gc.And(Hy.Ready(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs0, bs, n0), Gc.And(Hy.Done(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs0, bs, n0, us), Hy.After(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs0, bs, n0, us))),
    Gc.And(Gc.And(N.Halted.regs(nn, bs, start, lim, base, z, z, 0n, Gc.Regs{hp, l, from, to, top, full, end, next}), Gc.And(N.Highs.zero(bs), Gc.And(Gc.And(Ls.Arrays(Nt.Mem.get(m1, Nt.Flat.at()), nn, bs), S.Arrays.zero(bs, Nt.Mem.get(m1, Nt.Flat.at()))), Hp.Ex(Nat, j => Gc.And({end == Nat.mul(j, Nt.Page.words()) : Nat}, Ls.Counts(True{}, bs, 1, 16n, j)))))),
      Gc.And(Gc.And(N.Check.at(N.Prog{bk, nn, y, tp, two, ms}, fx, S.Cells{m, Nil{}, Nil{}, Nil{}}, v0, Some{d}, b), Gc.And(Gc.And(E.Links.same(E.Marks(), v0, bs, two), Grows(v0, bs)), Sh.Stays(Hg.Ground(y, b), m, m1))),
        Gc.And({Hz.Gd.next(w, gd) == gd : U32}, Gc.And(Gc.And({gd == S.Bytes(b) : U32}, Gc.And({ol == S.Bytes(z) : U32}, {cl == c : U32})), Gc.And({Rt.Layout.spare(y) == 64n : Nat}, Gc.Le(Nat.add(Rt.Layout.spare(y), lim), end)))))))

# The numbers
# -----------

def base.is(w: Hz.Way, +gd: U32, +nz: {U32.is_ne(gd, 0) == True{} : Bool}, +ek: {Hz.Gd.next(w, gd) == gd : U32}) -> {Y.Base(gd, Hz.La(w)) == gd : U32}:
  match w:
    case Hz.More{}:
      %Equal.sym(Bool, U32.is_ne(gd, 0), True{}, nz) : {Me.Pick(U32.and(Me.Bit(_), Me.Bit(U32.is_ne(0, 1))), gd, G.Start.bytes()) == gd : U32}
      {==}
    case Hz.Last{}:
      K.ff({Y.Base(gd, 1) == gd : U32}, (%Equal.sym(U32, 0, gd, ek) : {U32.is_ne(_, 0) == True{} : Bool}; nz))
    case Hz.Twice{}:
      %Equal.sym(Bool, U32.is_ne(gd, 0), True{}, nz) : {Me.Pick(U32.and(Me.Bit(_), Me.Bit(U32.is_ne(2, 1))), gd, G.Start.bytes()) == gd : U32}
      {==}

def some.ground(+g: N.Prog, +fx: Ss.Fix, +m: Words(), +v: Mm.Buffers, +d: Ss.Call, +b: Nat, +gd: U32, +eg: {gd == S.Bytes(b) : U32}, h: E.Held(g, fx, m, v, d, b)) -> {U32.is_ne(gd, 0) == True{} : Bool}:
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, +ne}, _}, _}}}}}:
      %Equal.sym(U32, gd, S.Bytes(b), eg) : {U32.is_ne(_, 0) == True{} : Bool}
      Equal.cong(Bool, Bool, t => Bool.not(t), U32.is_eq(S.Bytes(b), 0), False{}, ne)

def aged.place(ps: Spots(), +lo: Nat, +hi: Nat, +b: Nat, h: Gc.Spots.aged(ps, lo, hi, b)) -> Gc.Le(b, hi):
  match ps h:
    case Nil{} Tuple{+e, +le}:
      %Equal.sym(Nat, b, lo, e) : Gc.Le(_, hi)
      le
    case Con{Gc.Spot{+a, 0n}, +rest} Tuple{+e, Tuple{+le, _}}:
      %Equal.sym(Nat, b, a, e) : Gc.Le(_, hi)
      le
    case Con{Gc.Spot{+a, 1n+(+n)}, +rest} Tuple{+le, r}:
      K.le.trans(b, a, hi, aged.place(rest, lo, a, b, r), K.le.trans(a, Nat.add(1n+n, a), hi, L.le.up(1n+n, a), le))

def hands.near(+y: Rt.Layout, +start: Nat, +lim: Nat, +z: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +cs: Spots(), +nl: Mn.Near(Nat.add(Rt.Layout.spare(y), lim)), +ne: Mn.Near(end), h: Lm.Fit(y, Rr.Places{start, lim, z}, Gc.Regs{hp, l, from, to, top, full, end, next}, Nil{}, cs)) -> Gc.And(Mn.Near(hp), Mn.Near(l)):
  match h:
    case Inl{Tuple{+el, Tuple{_, Tuple{+hl, _}}}}:
      (Hn.near.up(hp, Nat.add(Rt.Layout.spare(y), lim), hl, nl), (%Equal.sym(Nat, l, lim, el) : Mn.Near(_); Hn.near.up(lim, Nat.add(Rt.Layout.spare(y), lim), L.le.up(Rt.Layout.spare(y), lim), nl)))
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+hs, +se}}}}}}:
      +nk = Hn.near.up(Nat.add(Rt.Layout.spare(y), l), end, se, ne)
      (Hn.near.up(hp, Nat.add(Rt.Layout.spare(y), l), hs, nk), Hn.near.up(l, Nat.add(Rt.Layout.spare(y), l), L.le.up(Rt.Layout.spare(y), l), nk))

def nears(+y: Rt.Layout, +start: Nat, +lim: Nat, +b: Nat, +z: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +cs: Spots(), +bz: Gc.Le(b, z), +sl: Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)), +le: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), end), +ne: Mn.Near(end), hl: Gc.And(Mn.Near(hp), Mn.Near(l)), h: Hm1.Left(z, from, to, top, full, end, next, cs)) ->
  Hy.Nears(b, Nat.sub(z, 64n), from, z, hp, l, start, lim):
  (nh, nl) = hl
  ((_, (_, +ag)), +te) = h
  +nw = Hn.near.up(Nat.add(Rt.Layout.spare(y), lim), end, le, ne)
  +nt = Hn.near.up(top, end, te, ne)
  +nz = Hn.near.up(z, top, Hi.aged.le(cs, z, top, Gc.Wd.place(from), ag), nt)
  (Hn.near.up(b, z, bz, nz), (Hn.near.up(Nat.sub(z, 64n), z, K.sub.le(z, 64n), nz), (Hn.near.up(Gc.Wd.place(from), top, aged.place(cs, z, top, Gc.Wd.place(from), ag), nt), (nz, (nh, (nl, (Hn.near.up(start, Nat.add(Rt.Layout.spare(y), lim), sl, nw), Hn.near.up(lim, Nat.add(Rt.Layout.spare(y), lim), L.le.up(Rt.Layout.spare(y), lim), nw))))))))

def from.is(+z: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +cs: Spots(), h: Hm1.Left(z, from, to, top, full, end, next, cs)) -> {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}:
  ((e, _), _) = h
  e

# The checkpoint
# --------------

def two.same(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +i: U32, a: {S.Link(v, two, i) == S.Link(u, two, i) : Maybe<&2, U32>}, b: {S.Link(w, two, i) == S.Link(v, two, i) : Maybe<&2, U32>}) -> {S.Link(w, two, i) == S.Link(u, two, i) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, S.Link(w, two, i), S.Link(v, two, i), S.Link(u, two, i), b, a)

def links(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, a: E.Links.same(E.Marks(), u, v, two), b: Hx.Marks.same(v, w, two)) -> E.Links.same(E.Marks(), u, w, two):
  (a0, (a1, (a2, (a3, (a4, (a5, (a6, _))))))) = a
  (b0, (b1, (b2, (b3, (b4, (b5, (b6, _))))))) = b
  (two.same(u, v, w, two, 124, a0, b0), (two.same(u, v, w, two, 58, a1, b1), (two.same(u, v, w, two, 59, a2, b2), (two.same(u, v, w, two, 60, a3, b3), (two.same(u, v, w, two, 61, a4, b4), (two.same(u, v, w, two, 62, a5, b5), (two.same(u, v, w, two, 63, a6, b6), Unit{})))))))

def places(+y: Rt.Layout, +b: Nat, +m: Words(), +n: Words(), h: Sh.Stays(Hg.Ground(y, b), m, n)) -> Hp.Spots.same(Es.Places(y, b), m, n):
  ((s, _), t) = h
  (s, (t, Unit{}))

# The machine
# -----------

def machine(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, +w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs0: List<&2, U32>, +bs: Mm.Buffers, +n0: U32, +us: Mm.Buffers, +v0: Mm.Buffers, +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +q: U32, +h: Hb.Known(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), +e: Hb.Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), +f: Leaves(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs0, bs, n0, us, v0, bk, nn, tp, ms, fx)) -> He.Machine(y, m1, shown, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, q, c, bk, nn, tp, ms, fx, k, d, vs, Af.Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs), two, us):
  (_, (_, (_, (_, ((_, +ez), (_, (_, +sn))))))) = h
  (_, (((+fi, _), _), _)) = e
  ((+rd, (+dn, +al)), ((+rs, (+hi, (+ax, +pg))), ((+ck, ((+lk, +lu), +st)), (+ek, ((+eg, (+eo, _)), (+es, +le)))))) = f
  +hd = {E.held(N.Prog{bk, nn, y, tp, two, ms}, fx, m, Nil{}, Nil{}, Nil{}, v0, d, b, ck) : E.Held(N.Prog{bk, nn, y, tp, two, ms}, fx, m, v0, d, b)}
  +nz = {some.ground(N.Prog{bk, nn, y, tp, two, ms}, fx, m, v0, d, b, gd, eg, hd) : {U32.is_ne(gd, 0) == True{} : Bool}}
  +eb = {Equal.trans(U32, Y.Base(gd, Hz.La(w)), gd, S.Bytes(b), base.is(w, gd, nz, ek), eg) : {Y.Base(gd, Hz.La(w)) == S.Bytes(b) : U32}}
  +ne = {Hb.end.near(bs, end, pg) : Mn.Near(end)}
  +sl = {Hb.begins(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, h) : Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim))}
  +lf = {Hb.left(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, sl, e) : Hm1.Left(z, from, to, top, full, end, next, cs)}
  +bz = {(%Equal.sym(Nat, z, Nat.add(N.Nursery.words(c), b), ez) : Gc.Le(b, _); L.le.up(N.Nursery.words(c), b)) : Gc.Le(b, z)}
  +sz = {(%es : Gc.Le(_, z); (%Equal.sym(Nat, z, Nat.add(N.Nursery.words(c), b), ez) : Gc.Le(Rt.Layout.spare(y), _); K.le.trans(Rt.Layout.spare(y), N.Nursery.words(c), Nat.add(N.Nursery.words(c), b), sn, K.le.add(N.Nursery.words(c), b)))) : Gc.Le(64n, z)}
  +nr = {nears(y, start, lim, b, z, hp, l, from, to, top, full, end, next, cs, bz, sl, le, ne, hands.near(y, start, lim, z, hp, l, from, to, top, full, end, next, cs, Hn.near.up(Nat.add(Rt.Layout.spare(y), lim), end, le, ne), ne, fi), lf) : Hy.Nears(b, Nat.sub(z, 64n), from, z, hp, l, start, lim)}
  +mk = {Hy.marks(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs0, bs, n0, us, rd, dn, al, ek) : Hx.Marks.same(bs, us, two)}
  +rg = {Hy.regs(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs0, bs, n0, us, rd, dn, al, nn, start, lim, base, b, z, hp, l, from, to, top, full, end, next, cs, eb, eo, sz, from.is(z, from, to, top, full, end, next, cs, lf), rs, hi, nr) : Hr0.Regs.before(nn, us, b, Nat.sub(z, 64n), base, z, b, Nat.sub(z, 64n), from, to, top, full, end, next, Nil{}, cs)}
  ((%Equal.sym(Nat, Rt.Layout.spare(y), 64n, es) : Hr0.Regs.before(nn, us, b, Nat.sub(z, _), base, z, b, Nat.sub(z, _), from, to, top, full, end, next, Nil{}, cs); rg), (Hy.arrays(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs0, bs, n0, us, rd, dn, nn, m1, end, (ax, pg)),
    E.check(N.Prog{bk, nn, y, tp, two, ms}, fx, m1, shown, Nil{}, [S.Lane{0n, Hs.First(b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs)}], us, d, b, Es.held.same(N.Prog{bk, nn, y, tp, two, ms}, fx, m, m1, v0, us, d, b, links(v0, bs, us, two, lk, mk), ends.up(v0, bs, us, two, lu, mk), places(y, b, m, m1, st), hd))))

# What Halt reads
# ---------------

def link.same(+u: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +y: U32, a: S.Link.is(u, two, i, x), b: S.Link.is(u, two, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, S.Link(u, two, i), Some{y}, Equal.sym(Maybe<&2, U32>, S.Link(u, two, i), Some{x}, a), b))

def again.no(w: Hz.Way) -> {U32.is_eq(Hz.La.next(w), 1) == False{} : Bool}:
  match w:
    case Hz.More{}:
      {==}
    case Hz.Last{}:
      {==}
    case Hz.Twice{}:
      {==}

# the words are those that Collected leaves. The program has no pieces then
def reads(v: Hr.Vals, +w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +us: Mm.Buffers, +b: Nat, +c: U32, +al: V.All(Hz.Words(Hz.La.next(w), Hz.Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), ol), Hz.Areas(Ln.Halves(two), a), 0, us),
  +q: V.All(Hr.Before(v), Ln.Areas(Ln.Halves(two)), 0, us), +ek: {Hz.Gd.next(w, gd) == gd : U32}, +eg: {gd == S.Bytes(b) : U32}, +ec: {cl == c : U32}, +nz: {U32.is_ne(gd, 0) == True{} : Bool}, +lc: Mn.Class(c)) -> He.Reads(v, G.Mode.none(), Pt.Piece.of(c), b, 0n, Nil{}, c):
  match v q:
    case Hr.Vals{+la, +g0, +h0, +many, +ud, +f0, +aw, +ep, +md, +ec0, +c0, +r24, +pg, +x16, +x18, +r20, +r22, +r26, +r23, +r27, +s0, +l0, +o0, +ga, +sl, +st} +q0:
      +ps = {Hz.Words(Hz.La.next(w), Hz.Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), ol) : V.Cells()}
      +qs = {Y.Words(la, g0, h0, many, ud, f0, aw, ep, md, ec0, c0, r24, pg, x16, x18, r20, r22, r26, r23, r27, s0, l0, o0, ga, sl, st) : V.Cells()}
      +e1 = {link.same(us, two, Gr.U(127n), Hz.La.next(w), la, Hy.link.is(ps, two, a, us, 127n, Hz.La.next(w), al, {==}), Hx.link.find(qs, us, two, 127n, la, q0, {==})) : {Hz.La.next(w) == la : U32}}
      +e2 = {link.same(us, two, Gr.U(124n), g0, Hz.Gd.next(w, gd), Hx.link.find(qs, us, two, 124n, g0, q0, {==}), Hy.link.is(ps, two, a, us, 124n, Hz.Gd.next(w, gd), al, {==})) : {g0 == Hz.Gd.next(w, gd) : U32}}
      +e3 = {link.same(us, two, G.At.hole(), h0, 0, Hx.link.find(qs, us, two, 125n, h0, q0, {==}), Hy.link.is(ps, two, a, us, 125n, 0, al, {==})) : {h0 == 0 : U32}}
      +e4 = {link.same(us, two, G.At.class(), c0, cl, Hx.link.find(qs, us, two, 100n, c0, q0, {==}), Hy.link.is(ps, two, a, us, 100n, cl, al, {==})) : {c0 == cl : U32}}
      +eg0 = {Equal.trans(U32, g0, Hz.Gd.next(w, gd), gd, e2, ek) : {g0 == gd : U32}}
      ((Equal.trans(U32, g0, gd, S.Bytes(b), eg0, eg), (%Equal.sym(U32, g0, gd, eg0) : {U32.is_ne(_, 0) == True{} : Bool}; nz)), (e3, ((Equal.trans(U32, c0, cl, c, e4, ec), {==}), (lc, ({==}, (%e1 : {U32.is_eq(_, 1) == False{} : Bool}; again.no(w)))))))

# LEMMA: THE SECOND STOP. After Collected in a stop that is not the last one, Halt goes on to the collection again, at the same call and in a state that a stop has. v, vs2, n, wi: what Halt reads, its variables and what is wished
def second(+y: Rt.Layout, +m: Words(), +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +xs: List<&2, S.Noted>, +c: U32, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +m1: Words(), +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g1: Hp.Eng, +cs: Spots(), +vs: Words(), +ys1: Gc.Tree, +zs1: Gc.Tree, +w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs0: List<&2, U32>, +bs: Mm.Buffers, +n0: U32, +us: Mm.Buffers, +v0: Mm.Buffers, +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +q: U32, +v: Hr.Vals, +vs2: List<&2, U32>, +n: U32, +wi: U32, +fl0: Gc.Layout.fine(y), +la: Hd.Lays(y), +h: Hb.Known(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), +e: Hb.Ended(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1), +f: Leaves(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs0, bs, n0, us, v0, bk, nn, tp, ms, fx), +rr: Hr.Ready(v, vs2, us, two, n, 0, G.Mode.none(), Pt.Piece.of(c), wi)) ->
  He.Enters(v, vs2, us, two, n, G.Mode.none(), Pt.Piece.of(c), wi, y, m1, shown, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, q, c, bk, nn, tp, ms, fx, k, d, vs, Af.Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs)):
  (_, (_, (_, (_, ((+lt, _), (_, (_, +sn))))))) = h
  ((+rd, (+dn, +al)), ((_, (_, (_, +pg))), ((+ck, _), (+ek, ((+eg, (_, +ec)), _))))) = f
  (_, (_, (_, +q0))) = rr
  +nz = {some.ground(N.Prog{bk, nn, y, tp, two, ms}, fx, m, v0, d, b, gd, eg, E.held(N.Prog{bk, nn, y, tp, two, ms}, fx, m, Nil{}, Nil{}, Nil{}, v0, d, b, ck)) : {U32.is_ne(gd, 0) == True{} : Bool}}
  +go = {Hb.goes(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, q, h, e, Hb.end.near(bs, end, pg)) : Hb.Goes(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, q)}
  +t1 = {reads(v, w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, us, b, c, al, q0, ek, eg, ec, nz, Mn.class(c, lt)) : He.Reads(v, G.Mode.none(), Pt.Piece.of(c), b, 0n, Nil{}, c)}
  +t2 = {L.fst(Hp0.Before(y, m1, shown, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, q, c), He.Memory(y, m1, shown, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, q, c, k, vs, Af.Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs)), go) : Hp0.Before(y, m1, shown, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, q, c)}
  +t3 = {L.snd(Hp0.Before(y, m1, shown, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, q, c), He.Memory(y, m1, shown, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, q, c, k, vs, Af.Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs)), go) : He.Memory(y, m1, shown, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, q, c, k, vs, Af.Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs))}
  +t4 = {machine(y, m, shown, news, olds, start, lim, base, b, z, gaps, r, p, oks, ds, xs, c, k, d, ws, x, ys, zs, m1, hp, l, from, to, top, full, end, next, g1, cs, vs, ys1, zs1, w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs0, bs, n0, us, v0, bk, nn, tp, ms, fx, q, h, e, f) : He.Machine(y, m1, shown, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, q, c, bk, nn, tp, ms, fx, k, d, vs, Af.Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs), two, us)}
  He.enter(v, vs2, us, two, n, G.Mode.none(), Pt.Piece.of(c), wi, y, m1, shown, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, q, c, bk, nn, tp, ms, fx, k, d, vs, Af.Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs), fl0, la, sn, rr,
    t1, t2, t3, t4)
