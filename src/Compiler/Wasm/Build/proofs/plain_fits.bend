# Build: a program with few functions fits
# ========================================
#
# s: the nodes of its book; q: 2^17. All that a program has is bounded by s, up to some
# multiples of q, and s + q is less than 2^26. So the five tests of Linked.fits hold. The
# numbers are variables here, since no checker may count up to them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/limits.bend as Lm
import ../../../../Shared/proofs/lin.bend as Li
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/num_func.bend as F
import ../../Link/proofs/num_edit.bend as E
import ../../Link/proofs/num_state.bend as St
import ../../Link/proofs/num_hash.bend as Hs
import ../../Link/proofs/num_first.bend as Fi
import ../../Link/proofs/num_form.bend as Fo
import ../../Link/proofs/num_known.bend as Kn
import ../../Link/proofs/num_slots.bend as L
import ../../Link/proofs/num_parts.bend as P
import ../../Link/proofs/num_module.bend as M
import ../../Link/proofs/num_whole.bend as W
import ./status_code.bend as Sc
import ./status_objs.bend as So
import ./status_sums.bend as Su
import ./status_fits.bend as Sf
import ./plain_sum.bend as Ps
import ./plain_form.bend as Pf
import ./plain_size.bend as Sz
import ./plain_names.bend as Na
import ./plain_items.bend as It
import ../../../../Shared/proofs/double.bend as Dou
import ./plain_rt.bend as Rt
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/shared.bend as Sd
import ../../Link/proofs/num_tiles.bend as Num
import ../../Link/proofs/num_long.bend as Num2
import ../../Link/proofs/terms.bend as Te
import ../../../../Incremental/Engine/proofs/terms.bend as Te2

# Numbers
# -------

# x fits into k bits more than y
def fits.up(+k: Nat, +w: Nat, +x: Nat, +y: Nat, h: K.Yes(Nat.is_le(x, Q.times2(k, y))), +hy: K.Yes(N.fits(w, y))) -> K.Yes(N.fits(Nat.add(k, w), x)):
  N.fits.le(Nat.add(k, w), x, Q.times2(k, y), h, Dou.fits.times2(k, w, y, hy))

def fits.sixty(+x: Nat, +y: Nat, h: K.Yes(Nat.is_le(x, Nat.mul(64n, y))), +hy: K.Yes(N.fits(26n, y))) -> K.Yes(Nt.Nat.fits(x)):
  Lm.fits.back(x, fits.up(6n, 26n, x, y, K.le.trans(x, Nat.mul(64n, y), Q.times2(6n, y), h, Pf.sixty.up(y)), hy))

def twice(+k: Nat, +w: Nat, +n: Nat, e: {Nat.add(k, w) == 32n : Nat}, h: K.Yes(N.fits(w, n))) -> K.Yes(Nt.Nat.fits(Lk.Nat.twice(k, n))):
  Lm.fits.back(Lk.Nat.twice(k, n), (%e : K.Yes(N.fits(_, Lk.Nat.twice(k, n))); Sf.twice.bits(k, w, n, h)))

# How many functions and numbers
# ------------------------------

def count.fits(+c: Nat, +s: Nat, +q: Nat, h: K.Yes(Nat.is_le(Nat.mul(2n, c), s)), +hy: K.Yes(N.fits(26n, Nat.add(s, q)))) -> K.Yes(N.fits(27n, c)):
  N.fits.more(26n, 1n, c, N.fits.le(26n, c, Nat.add(s, q), Li.le([c, s, q], [Li.F{Li.M{2n, Li.V{0n}}, Li.V{1n}}], Li.V{0n}, Li.P{Li.V{1n}, Li.V{2n}}, (h, {==})), hy))

# The functions without a place
# -----------------------------

# a measure that counts
def One(f: Lk.Func) -> Nat:
  1n

def over.len(os: F.Fns()) -> K.Yes(Nat.is_le(L.Len(Lk.Funcs.slots(os, Nil{})), Ps.Ss(~One, Lk.Funcs.slots(os, Nil{})))):
  match os:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      over.len(rest)

def parts.more(~V: Lk.Func -> Nat, d: Nat, t: Lk.Pages, +a: U32, +y: Lk.Layout, +r: P.Ps()) -> K.Yes(Nat.is_le(Ps.Ps(~V, r), Ps.Ps(~V, Lk.Pages.parts(d, t, a, y, r)))):
  match d t:
    case _ Lk.Pages.none{}:
      K.le.refl(Ps.Ps(~V, r))
    case 0n Lk.Pages.page{_, +g}:
      Li.le([Ps.Ps(~V, r), Ps.Ss(~V, Lk.Page.slots(g))], Nil{}, Li.V{0n}, Li.P{Li.V{1n}, Li.V{0n}}, {==})
    case 1n+_ Lk.Pages.page{_, +g}:
      Li.le([Ps.Ps(~V, r), Ps.Ss(~V, Lk.Page.slots(g))], Nil{}, Li.V{0n}, Li.P{Li.V{1n}, Li.V{0n}}, {==})
    case 0n Lk.Pages.node{_, _, _}:
      K.le.refl(Ps.Ps(~V, r))
    case 1n++e Lk.Pages.node{_, +lo, +hi}:
      +q = Lk.Pages.parts(e, hi, U32.add(a, U32.shln(1, e)), y, r)
      K.le.trans(Ps.Ps(~V, r), Ps.Ps(~V, q), Ps.Ps(~V, Lk.Pages.parts(e, lo, a, y, q)), parts.more(~V, e, hi, U32.add(a, U32.shln(1, e)), y, r), parts.more(~V, e, lo, a, y, q))

def ones(bs: List<&2, Ob.Body>, +h: Nt.Home, +u: Nat) -> {Ps.Fs(~One, F.Fns.of(bs, h, u, Nil{})) == List.length(&2, Ob.Body, bs) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %ones(rest, h, 1n+u) : {1n+Ps.Fs(~One, F.Fns.of(rest, h, 1n+u, Nil{})) == 1n+_ : Nat}
      {==}

def homes.one(ps: List<&2, Nb.Part>) -> K.Yes(Nat.is_le(Ps.Homes(~One, ps), Sz.Count(ps))):
  match ps:
    case Nil{}:
      {==}
    case Con{Nb.Part{+h, +o}, +rest}:
      +n = Lk.Obj.count(o)
      %Equal.sym(Nat, Ps.Home(~One, h, o), n, (%E.count.len(o) : {Ps.Home(~One, h, o) == _ : Nat}; ones(Lk.Obj.bodies(o), h, 0n))) : K.Yes(Nat.is_le(Nat.add(_, Ps.Homes(~One, rest)), Nat.add(n, Sz.Count(rest))))
      Li.le([Ps.Homes(~One, rest), Sz.Count(rest), n], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{2n}, Li.V{0n}}, Li.P{Li.V{2n}, Li.V{1n}}, (homes.one(rest), {==}))

# they are functions of the homes
def over.few(+deep: Nat, +l: Lk.Linked, +ps: List<&2, Nb.Part>, h: K.Yes(Nat.is_le(Ps.Ps(~One, W.Tail(deep, l)), Ps.Homes(~One, ps)))) -> K.Yes(Nat.is_le(L.Len(W.Over(l)), Sz.Count(ps))):
  +o = {[Lk.Linked.over(l)] : P.Ps()}
  +t = Ps.Ps(~One, W.Tail(deep, l))
  +v = Ps.Ss(~One, W.Over(l))
  Li.le([L.Len(W.Over(l)), v, t, Ps.Homes(~One, ps), Sz.Count(ps)], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.P{Li.V{1n}, Li.C{0n}}, Li.V{2n}}, Li.F{Li.V{2n}, Li.V{3n}}, Li.F{Li.V{3n}, Li.V{4n}}], Li.V{0n}, Li.V{4n}, (over.len(Lk.Pages.over(Lk.Linked.pages(l), Nil{})), (parts.more(~One, deep, Lk.Linked.pages(l), U.U(0n), P.Lay(W.End(l), W.W(l)), o), (h, (homes.one(ps), {==})))))

# The runtime
# -----------

def free.none(~V: Lk.Func -> Nat, k: Nat) -> K.Yes(Nat.is_le(Ps.Ss(~V, Lk.Slots.free(k, Nil{})), 0n)):
  match k:
    case 0n:
      {==}
    case 1n+j:
      free.none(~V, j)

# Types
# -----

def Low(+t: U32) -> Data:
  K.Yes(U32.is_lt(t, 32768))

def nth.low(bs: List<&2, Ob.Body>, u: Nat, +b: Ob.Body, e: {List.get(&2, Ob.Body, bs, u) == Some{b} : Maybe<&2, Ob.Body>}, +h: K.Yes(So.Bodies.low(bs, 32768))) -> Low(Nb.Body.type(b)):
  match bs u:
    case Nil{} _:
      K.none.some(Ob.Body, Low(Nb.Body.type(b)), b, e)
    case Con{Ob.Body{+t, +m, +p}, +rest} 0n:
      %e : Low(By.maybe(Ob.Body, _, m2 => U32, 0, b2 => Nb.Body.type(b2)))
      K.and.l(U32.is_lt(t, 32768), So.Bodies.low(rest, 32768), h)
    case Con{Ob.Body{+t, _, _}, +rest} 1n++n:
      nth.low(rest, n, b, e, K.and.r(U32.is_lt(t, 32768), So.Bodies.low(rest, 32768), h))

def Lows(+o: Ob.Obj) -> Data:
  K.Yes(So.Bodies.low(Oj.Obj.bs(o), 32768))

def find.low(ps: List<&2, Nb.Part>, +h: Nt.Home, +o: Ob.Obj, e: {Nb.Parts.find(ps, h) == Some{o} : Maybe<&2, Ob.Obj>}, l: It.Lows(ps)) -> Lows(o):
  match ps:
    case Nil{}:
      K.none.some(Ob.Obj, Lows(o), o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      (a, r) = l
      By.bool(Nb.Home.is_eq(h, i), b => @e2: {Nb.Parts.find.if(b, q, u => Nb.Parts.find(rest, h)) == Some{o} : Maybe<&2, Ob.Obj>} -> Lows(o), e2 => (%e2 : K.Yes(By.maybe(Ob.Obj, _, m2 => Bool, False{}, o2 => So.Bodies.low(Oj.Obj.bs(o2), 32768))); a), e2 => find.low(rest, h, o, e2, r))(e)

# x: the largest type before them
def top.low(ss: List<&2, Nb.Slot>, +ps: List<&2, Nb.Part>, +x: U32, k: Kn.Slots.known(ss, ps), +l: It.Lows(ps), hx: Low(x)) -> Low(Nb.Slots.top(ss, x)):
  match ss:
    case Nil{}:
      hx
    case Con{Nb.Slot.empty{}, +rest}:
      +t = Nb.Body.type(Ob.Body.filler())
      top.low(rest, ps, U32.max(t, x), k, l, Su.max.low(t, x, 32768, {==}, hx))
    case Con{Nb.Slot.fn{+h, +u, +b}, +rest}:
      (a, r) = k
      +t = Nb.Body.type(b)
      top.low(rest, ps, U32.max(t, x), r, l, Su.max.low(t, x, 32768, {\{Tuple: +o => \{Tuple: e => g => nth.low(Lk.Obj.bodies(o), u, b, g, Su.bodies.low(o, 32768, find.low(ps, h, o, e, l))); \{}}; \{}} : @k2: Sigma<&2, &2, Ob.Obj, o2 => K.P2({Nb.Parts.find(ps, h) == Some{o2} : Maybe<&2, Ob.Obj>}, {Te.get.of2(o2, u) == Some{b} : Maybe<&2, Ob.Body>})> -> Low(Nb.Body.type(b))}(a), hx))

# the bytes that all names of the runtime take at most, with the head of their section
def Heads() -> Nat:
  32n+Su.Names.most(255n, 0n)

# the program l of rt and ps, with pages of the depth deep. The facts on ps are those of
# plain_items.bend, and the ones on rt those of plain_rt.bend
def tests(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +s: Nat, +q: Nat, +w: Nat, +dp: Hs.Deep(deep), +ed: {21n == deep : Nat}, +tl: {Lk.Linked.tail(l) == W.Tail(deep, l) : P.Ps()}, +run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, +ec: {Lk.Linked.count(l) == Sz.Count(ps) : Nat},
  +lab: K.Yes(Nat.is_le(Nat.mul(8n, Sd.Names.len(Te2.others.labels(l))), Nat.add(Nat.mul(8n, Sc.count.labels(rt)), Nat.add(56n, s)))), +new: K.Yes(Te.are_new.Part(ps, rt)), +p: St.Paged(deep, St.Homes.of(ps), l),
  +f1: K.Yes(Nat.is_le(Sz.Load(ps), Nat.mul(64n, s))), +f2: K.Yes(Nat.is_le(Nat.mul(2n, Sz.Count(ps)), s)), +f4: K.Yes(Nat.is_le(Na.Names(ps), Nat.mul(2n, s))), +f5: It.Lows(ps), +f6: Na.Defs(ps), +fk: K.Yes(Nat.is_le(Sz.Large(Sz.Load(ps)), Nat.add(q, q))),
  +r1: K.Yes(Nat.is_le(Lk.Obj.count(rt), 255n)), +r2: K.Yes(Nat.is_le(Sc.count.labels(rt), 127n)), +r3: Lows(rt), +fr: K.Yes(Nat.is_le(So.Bodies.room(Oj.Obj.bs(rt)), q)), +ew: {w == Heads() : Nat}, +hw: K.Yes(N.fits(16n, w)), +wq: K.Yes(Nat.is_le(w, q)), +hq: K.Yes(Nat.is_le(5000n, q)), +hv: K.Yes(Nat.is_le(Pf.Extra(l), Nat.mul(144n, q))), +hy: K.Yes(N.fits(26n, Nat.add(s, q))),
  fa: W.Facts(deep, St.Homes.of(ps), l)) -> K.Yes(Lk.Linked.fits(l)):
  (_, fa1) = fa
  (_, fa2) = fa1
  (+hs, fa3) = fa2
  (+hn, fa4) = fa3
  (+hk, _) = fa4
  +t14: Li.E = Li.M{19n, Li.V{2n}}
  +t11 = over.few(deep, l, ps, Ps.parts(~One, deep, ps, l, dp, p))
  +t9 = Lk.Linked.width(l)
  +t8 = W.All(deep, l)
  +t7 = Lk.Linked.defs(l)
  +t6 = Lk.Linked.members(l)
  +t5 = Te2.others.labels(l)
  +t4 = Lk.Linked.runtime(l)
  -t1 = K.P2(St.Sound(deep, deep, St.Homes.of(ps), t9, 0n, Lk.Linked.pages(l)), St.Whole(St.Homes.of(ps), deep, t9, Lk.Linked.pages(l)))
  +n = Lk.Linked.count(l)
  +c = Sz.Count(ps)
  +rs = Te.slots.runtime(l)
  +a = Lk.Slots.short.size(rs, 0, t6)
  +t = Ps.Ps(~Na.Named, W.Tail(deep, l))
  +h27 = {(%Equal.sym(Nat, n, c, ec) : K.Yes(N.fits(27n, _)); count.fits(c, s, q, f2, hy)) : K.Yes(N.fits(27n, n))}
  +ov = {t11 : K.Yes(Nat.is_le(L.Len(W.Over(l)), c))}
  +en = {(%Equal.sym(Ob.Obj, t4, rt, run) : K.Yes(Nat.is_le(Lk.Runtime.end(_), 270n)); Li.le([Lk.Obj.count(rt), Lk.Runtime.free(Lk.Obj.count(rt))], [Li.F{Li.V{0n}, Li.C{255n}}, Li.F{Li.V{1n}, Li.C{15n}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.C{270n}, (r1, (Sf.free.le(Lk.Obj.count(rt)), {==})))) : K.Yes(Nat.is_le(W.End(l), 270n))}
  +n1 = Nt.Nat.fits(Lk.Nat.twice(5n, Lk.Linked.count(l)))
  +n22 = Nt.Nat.fits(Lk.Nat.twice(5n, Lk.Linked.size(l)))
  +n32 = Nt.Nat.fits(Lk.Nat.twice(11n, U32.to_nat(t9)))
  +n4 = Nt.Nat.fits(Lk.Nat.twice(9n, List.length(&2, List<&2, Word(8n)>, t5)))
  +n5 = Lk.Total.fits(Lk.Linked.total(l))
  %Equal.sym(Bool, Lk.Linked.fits(l), Sf.Five(Lk.Linked.count(l), Lk.Linked.size(l), U32.to_nat(t9), Lk.Linked.labels(l), Lk.Linked.total(l)), Sf.fits.five(l)) : K.Yes(_)
  K.and.i(n1, Bool.and(n22, Bool.and(n32, Bool.and(n4, n5))), twice(5n, 27n, Lk.Linked.count(l), {==}, h27), K.and.i(n22, Bool.and(n32, Bool.and(n4, n5)), twice(5n, 27n, Lk.Linked.size(l), {==}, (+y = Nat.add(s, q); -t12 = K.Yes(Nat.is_le(Lk.Linked.size(l), Nat.add(y, y))); fits.up(1n, 26n, Lk.Linked.size(l), y, K.le.trans(Lk.Linked.size(l), Nat.add(y, y), Nat.double(y), By.bool.of(Nat.is_lt(Nat.add(y, y), Lk.Linked.size(l)), b => t12, e2 => K.ff(t12, Li.le([Nat.add(y, y), Lk.Linked.size(l)], [Li.W{32n, Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, Li.F{Li.M{32n, Li.V{1n}}, Li.M{32n, Li.V{0n}}}], Li.C{1n}, Li.C{0n}, (K.lt.le(Nat.add(y, y), Lk.Linked.size(l), e2), (Li.le([Lk.Linked.size(l), W.End(l), c, L.Len(W.Over(l)), s, q, Pf.Extra(l)], [Li.W{2n, Li.M{16n, Li.V{0n}}, Li.P{Li.M{16n, Li.V{1n}}, Li.P{Li.P{Li.P{t14, Li.C{2047n}}, Li.V{6n}}, Li.M{16n, Li.V{3n}}}}}, Li.W{2n, Li.V{6n}, Li.M{9n, Li.V{2n}}}, Li.W{32n, Li.V{1n}, Li.C{270n}}, Li.W{32n, Li.V{3n}, Li.V{2n}}, Li.W{44n, Li.M{2n, Li.V{2n}}, Li.V{4n}}, Li.W{3n, Li.C{5000n}, Li.V{5n}}], Li.M{32n, Li.V{0n}}, Li.M{32n, Li.P{Li.P{Li.V{4n}, Li.V{5n}}, Li.P{Li.V{4n}, Li.V{5n}}}}, ((%ec : K.Yes(Nat.is_le(Nat.mul(16n, Lk.Linked.size(l)), Nat.add(Nat.mul(16n, W.End(l)), Nat.add(Nat.add(Nat.add(Nat.mul(19n, _), 2047n), Pf.Extra(l)), Nat.mul(16n, L.Len(W.Over(l))))))); Pf.size(l, h27)), ((%ec : K.Yes(Nat.is_le(Pf.Extra(l), Nat.mul(9n, _))); Pf.more.le(Fo.Few(n), n)), (en, (ov, (f2, (hq, {==}))))))), {==})))), e2 => K.lt.not(Nat.add(y, y), Lk.Linked.size(l), e2)), Pf.two.up(y)), hy))), K.and.i(n32, Bool.and(n4, n5), twice(11n, 21n, U32.to_nat(t9), {==}, Pf.wide(l, h27)), K.and.i(n4, n5, twice(9n, 23n, List.length(&2, List<&2, Word(8n)>, t5), {==}, (+y2 = Nat.add(s, q); +x2 = Nat.double(Sd.Names.len(t5)); +x4 = Nat.double(x2); Fi.fits.less(3n, 23n, Sd.Names.len(t5), N.fits.le(26n, Q.times2(3n, Sd.Names.len(t5)), y2, Li.le([Nat.double(x4), x4, x2, Sd.Names.len(t5), Sc.count.labels(rt), s, q], [Li.F{Li.V{0n}, Li.P{Li.V{1n}, Li.V{1n}}}, Li.W{2n, Li.V{1n}, Li.P{Li.V{2n}, Li.V{2n}}}, Li.W{4n, Li.V{2n}, Li.P{Li.V{3n}, Li.V{3n}}}, Li.F{Li.M{8n, Li.V{3n}}, Li.P{Li.M{8n, Li.V{4n}}, Li.P{Li.C{56n}, Li.V{5n}}}}, Li.W{8n, Li.V{4n}, Li.C{127n}}, Li.F{Li.C{5000n}, Li.V{6n}}], Li.V{0n}, Li.P{Li.V{5n}, Li.V{6n}}, (Pf.two.down(x4), (Pf.two.down(x2), (Pf.two.down(Sd.Names.len(t5)), (lab, (r2, (hq, {==}))))))), hy)))), {\{Lk.Total: \{Lk.Sum: +z => _ => _ => _ => p2 => _ => _ => +n3 => a2 => b2 => c2 => K.and.i(U32.is_lt(p2, 32768), Bool.and(Nt.Nat.fits(Nat.add(5n, z)), Nt.Nat.fits(Nat.add(32n, n3))), a2, K.and.i(Nt.Nat.fits(Nat.add(5n, z)), Nt.Nat.fits(Nat.add(32n, n3)), b2, c2)); \{}}; \{}} : @t3: Lk.Total -> @+a2: Low(M.Top(P.Core(Lk.Total.sum(t3)))) -> @+b2: K.Yes(Nt.Nat.fits(Nat.add(5n, M.Size(P.Core(Lk.Total.sum(t3)))))) -> @+c2: K.Yes(Nt.Nat.fits(Nat.add(32n, M.Names(t3)))) -> K.Yes(Lk.Total.fits(t3))}(Lk.Linked.total(l), (%Equal.sym(Lk.Sum, P.Core.sum(l), P.Sizes(W.Ns(deep, l), P.Total(t8), 0n), hs) : Low(M.Top(_)); top.low(W.Ns(deep, l), Con{Nb.Part{Nt.Home.rt{}, rt}, ps}, 0, Kn.linked.known(deep, l, rt, ps, new, run, p), (r3, f5), {==})), fits.sixty(Nat.add(5n, M.Size(P.Core.sum(l))), Nat.add(s, q), (%Equal.sym(Lk.Sum, P.Core.sum(l), P.Sum(t8), W.sum(deep, l, K.p2.fst(W.Good(deep, l), t1, K.p2.snd({Lk.Linked.count(l) == St.Count(St.Homes.of(ps)) : Nat}, K.P2(W.Good(deep, l), t1), p)))) : K.Yes(Nat.is_le(Nat.add(5n, M.Size(_)), Nat.mul(64n, Nat.add(s, q)))); (+cr = Lk.Obj.count(rt); +x = M.Size(P.Sum(t8)); +rr = Ps.Ss(~Sz.Room, Lk.Runtime.slots(rt)); +xr = Ps.Ps(~Sz.Room, W.Tail(deep, l)); -t13 = Nat.add(Ps.Ss(~Sz.Room, Te.slots.runtime(l)), xr); +hx = Ps.Homes(~Sz.Room, ps); +c = Sz.Count(ps); +ld = Sz.Load(ps); +kx = Sz.Large(ld); +y = Nat.mul(64n, Nat.add(s, q)); By.bool.of(Nat.is_lt(y, Nat.add(5n, x)), b => K.Yes(Nat.is_le(Nat.add(5n, x), y)), e => K.ff(K.Yes(Nat.is_le(Nat.add(5n, x), y)), Li.le([y, Nat.add(5n, x)], [Li.W{4n, Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, Li.F{Li.M{4n, Li.V{1n}}, Li.M{4n, Li.V{0n}}}], Li.C{1n}, Li.C{0n}, (K.lt.le(y, Nat.add(5n, x), e), (Li.le([x, cr, Lk.Linked.count(l), rr, xr, Lk.Linked.size(l), W.End(l), L.Len(W.Over(l)), c, ld, kx, s, q, Pf.Extra(l)], [Li.W{4n, Li.P{Li.V{0n}, Li.M{4n, Li.P{Li.V{1n}, Li.V{2n}}}}, Li.P{Li.P{Li.V{3n}, Li.V{4n}}, Li.M{4n, Li.V{5n}}}}, Li.F{Li.M{16n, Li.V{5n}}, Li.P{Li.M{16n, Li.V{6n}}, Li.P{Li.P{Li.P{t14, Li.C{2047n}}, Li.V{13n}}, Li.M{16n, Li.V{7n}}}}}, Li.F{Li.V{13n}, Li.M{144n, Li.V{12n}}}, Li.W{16n, Li.V{6n}, Li.P{Li.V{1n}, Li.C{15n}}}, Li.W{16n, Li.V{7n}, Li.V{8n}}, Li.W{3n, Li.V{2n}, Li.V{8n}}, Li.F{Li.P{Li.M{4n, Li.V{4n}}, Li.M{19n, Li.V{8n}}}, Li.P{Li.M{4n, Li.V{9n}}, Li.M{11n, Li.V{10n}}}}, Li.W{4n, Li.V{9n}, Li.M{64n, Li.V{11n}}}, Li.W{11n, Li.V{10n}, Li.P{Li.V{12n}, Li.V{12n}}}, Li.W{4n, Li.V{3n}, Li.V{12n}}, Li.F{Li.C{5000n}, Li.V{12n}}], Li.M{4n, Li.P{Li.C{5n}, Li.V{0n}}}, Li.M{4n, Li.M{64n, Li.P{Li.V{11n}, Li.V{12n}}}}, ((%run : K.Yes(Nat.is_le(Nat.add(x, Nat.mul(4n, Nat.add(Lk.Obj.count(_), Lk.Linked.count(l)))), Nat.add(Nat.add(Ps.Ss(~Sz.Room, Lk.Runtime.slots(_)), xr), Nat.mul(4n, Lk.Linked.size(l))))); (%Equal.sym(Nat, Lk.Linked.size(l), P.Total(t8), hn) : K.Yes(Nat.is_le(Nat.add(x, Nat.mul(4n, Nat.add(Lk.Obj.count(t4), Lk.Linked.count(l)))), Nat.add(t13, Nat.mul(4n, _)))); (%Equal.sym(Nat, Lk.Linked.funcs(l), P.Fill(t8), hk) : K.Yes(Nat.is_le(Nat.add(x, Nat.mul(4n, _)), Nat.add(t13, Nat.mul(4n, P.Total(t8))))); Sz.sum(t8)))), (Pf.size(l, h27), (hv, ((%run : K.Yes(Nat.is_le(W.End(l), Nat.add(Lk.Obj.count(_), 15n))); K.le.mono(Lk.Obj.count(t4), Lk.Runtime.free(Lk.Obj.count(t4)), 15n, Sf.free.le(Lk.Obj.count(t4)))), (t11, ((%ec : K.Yes(Nat.is_le(Lk.Linked.count(l), _)); K.le.refl(Lk.Linked.count(l))), (Li.le([xr, hx, c, ld, kx], [Li.W{4n, Li.V{0n}, Li.V{1n}}, Li.F{Li.P{Li.M{4n, Li.V{1n}}, t14}, Li.P{Li.M{4n, Li.V{3n}}, Li.M{11n, Li.V{4n}}}}], Li.P{Li.M{4n, Li.V{0n}}, t14}, Li.P{Li.M{4n, Li.V{3n}}, Li.M{11n, Li.V{4n}}}, (Ps.parts(~Sz.Room, deep, ps, l, dp, p), (Sz.parts(ps), {==}))), (f1, (fk, (K.le.trans(rr, So.Bodies.room(Oj.Obj.bs(rt)), q, (+k = Lk.Runtime.free(Lk.Obj.count(rt)); +t10 = Lk.Slots.free(k, Nil{}); +fs = F.of.bodies(rt); +r = So.Bodies.room(Oj.Obj.bs(rt)); %Sz.home.room(Nt.Home.rt{}, rt) : K.Yes(Nat.is_le(Ps.Ss(~Sz.Room, Lk.Runtime.slots(rt)), _)); %Equal.sym(List<&2, Lk.Slot>, Lk.Runtime.slots(rt), Lk.Funcs.slots(fs, t10), Sf.slots.is(rt)) : K.Yes(Nat.is_le(Ps.Ss(~Sz.Room, _), Ps.Fs(~Sz.Room, fs))); Li.le([Ps.Ss(~Sz.Room, Lk.Funcs.slots(fs, t10)), Ps.Fs(~Sz.Room, fs), Ps.Ss(~Sz.Room, t10)], [Li.f.V2(), Li.F{Li.V{2n}, Li.C{0n}}], Li.V{0n}, Li.V{1n}, (Ps.slots.sum(~Sz.Room, fs, t10), (free.none(~Sz.Room, k), {==})))), fr), (hq, {==})))))))))))), {==})))), e => K.lt.not(y, Nat.add(5n, x), e)))), hy), By.bool.of(Lk.Sum.is_full(t7), full => K.Yes(Nt.Nat.fits(Nat.add(32n, Nat.add(a, Lk.Sum.names(full, t7, l))))), +e => (+n2 = Lk.Sum.names(True{}, t7, l); Lm.fits.back(Nat.add(32n+a, n2), N.fits.more(27n, 5n, Nat.add(32n+a, n2), U.fits.sum(32n+a, n2, 26n, N.fits.more(16n, 10n, 32n+a, N.fits.le(16n, 32n+a, w, (%Equal.sym(Nat, w, Heads(), ew) : K.Yes(Nat.is_le(32n+a, _)); (%Equal.sym(Ob.Obj, t4, rt, run) : K.Yes(Nat.is_le(32n+Lk.Slots.short.size(Lk.Runtime.slots(_), 0, t6), Heads())); Sf.slots.names(rt, t6, r1))), hw)), (+s = t7; %Equal.sym(Nat, Lk.Sum.names(True{}, s, l), U32.to_nat(Num.Long(s)), W.sum.names(s, l)) : K.Yes(N.fits(26n, _)); Num2.lt.few(Num.Long(s), W.full.few(s, e))))))), e => (+n2 = Lk.Sum.names(False{}, t7, l); +t2 = Ps.Ps(~Na.Named, W.Tail(deep, l)); fits.sixty(Nat.add(32n, Nat.add(a, n2)), Nat.add(s, q), Li.le([a, w, q, n2, t2, s], [Li.F{Li.P{Li.C{32n}, Li.V{0n}}, Li.V{1n}}, Li.F{Li.V{1n}, Li.V{2n}}, Li.F{Li.V{3n}, Li.V{4n}}, Li.F{Li.V{4n}, Li.M{26n, Li.V{5n}}}], Li.P{Li.C{32n}, Li.P{Li.V{0n}, Li.V{3n}}}, Li.M{64n, Li.P{Li.V{5n}, Li.V{2n}}}, ((%Equal.sym(Nat, w, Heads(), ew) : K.Yes(Nat.is_le(32n+a, _)); (%Equal.sym(Ob.Obj, t4, rt, run) : K.Yes(Nat.is_le(32n+Lk.Slots.short.size(Lk.Runtime.slots(_), 0, t6), Heads())); Sf.slots.names(rt, t6, r1))), (wq, ((%tl : K.Yes(Nat.is_le(Lk.Sum.names(False{}, t7, l), Ps.Ps(~Na.Named, _))); Na.parts(Lk.Linked.tail(l), t6)), (Li.le([t, Ps.Homes(~Na.Named, ps), c, Na.Names(ps), s], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{1n}, Li.P{Li.M{48n, Li.V{2n}}, Li.V{3n}}}, Li.W{24n, Li.M{2n, Li.V{2n}}, Li.V{4n}}, Li.F{Li.V{3n}, Li.M{2n, Li.V{4n}}}], Li.V{0n}, Li.M{26n, Li.V{4n}}, (Ps.parts(~Na.Named, deep, ps, l, dp, p), (Na.homes(ps, f6), (f2, (f4, {==}))))), {==}))))), hy))))))))
