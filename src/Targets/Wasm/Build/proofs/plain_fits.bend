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
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../../shared/label.bend as Slb
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/num_func.bend as F
import ../../Link/proofs/num_reg.bend as G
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
import ./plain_labs.bend as Lb
import ./plain_names.bend as Na
import ./plain_items.bend as It
import ./plain_rt.bend as Rt
import ../../../../Shared/proofs/double.bend as Dou
import ../../../shared/parts.bend as Pt
import ../../../../Shared/proofs/nums.bend as Nu

# Numbers
# -------

def four.if(b: Bool, +x: Nat, +y: Nat, e: {Nat.is_lt(y, x) == b : Bool}, h: {Nat.is_le(Nat.mul(4n, x), Nat.mul(4n, y)) == True{} : Bool}) -> {Nat.is_le(x, y) == True{} : Bool}:
  match b:
    case True{}:
      K.ff({Nat.is_le(x, y) == True{} : Bool}, Li.lin([y, x], [Li.Hy{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.mul{4n, Li.Ex.v{0n}}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (K.lt.le(y, x, e), (h, {==}))))
    case False{}:
      K.lt.not(y, x, e)

def many.if(b: Bool, +x: Nat, +y: Nat, e: {Nat.is_lt(y, x) == b : Bool}, h: {Nat.is_le(Nat.mul(Nu.n32(), x), Nat.mul(Nu.n32(), y)) == True{} : Bool}) -> {Nat.is_le(x, y) == True{} : Bool}:
  match b:
    case True{}:
      K.ff({Nat.is_le(x, y) == True{} : Bool}, Li.lin([y, x], [Li.Hy{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.mul{Nu.n32(), Li.Ex.v{1n}}, Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (K.lt.le(y, x, e), (h, {==}))))
    case False{}:
      K.lt.not(y, x, e)

# x fits into k bits more than y
def fits.up(+k: Nat, +w: Nat, +x: Nat, +y: Nat, h: {Nat.is_le(x, Q.times2(k, y)) == True{} : Bool}, +hy: {N.fits(w, y) == True{} : Bool}) -> {N.fits(Nat.add(k, w), x) == True{} : Bool}:
  N.fits.le(Nat.add(k, w), x, Q.times2(k, y), h, Dou.fits.times2(k, w, y, hy))

def fits.sixty(+x: Nat, +y: Nat, h: {Nat.is_le(x, Nat.mul(Nu.n64(), y)) == True{} : Bool}, +hy: {N.fits(Nu.n26(), y) == True{} : Bool}) -> {Nt.Nat.fits(x) == True{} : Bool}:
  Lm.fits.back(x, fits.up(6n, Nu.n26(), x, y, K.le.trans(x, Nat.mul(Nu.n64(), y), Q.times2(6n, y), h, Pf.sixty.up(y)), hy))

def twice(+k: Nat, +w: Nat, +n: Nat, e: {Nat.add(k, w) == Nu.n32() : Nat}, h: {N.fits(w, n) == True{} : Bool}) -> {Nt.Nat.fits(Lk.Nat.twice(k, n)) == True{} : Bool}:
  Lm.fits.back(Lk.Nat.twice(k, n), (%e : {N.fits(_, Lk.Nat.twice(k, n)) == True{} : Bool}; Sf.twice.bits(k, w, n, h)))

# How many functions and numbers
# ------------------------------

def count.fits(+c: Nat, +s: Nat, +q: Nat, h: {Nat.is_le(Nat.mul(2n, c), s) == True{} : Bool}, +hy: {N.fits(Nu.n26(), Nat.add(s, q)) == True{} : Bool}) -> {N.fits(Nu.n27(), c) == True{} : Bool}:
  N.fits.more(Nu.n26(), 1n, c, N.fits.le(Nu.n26(), c, Nat.add(s, q), Li.lin([c, s, q], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, {==}, (h, {==})), hy))

# z numbers: those of the pages, of the runtime (e) and of the functions without a place (o).
# v: what few functions have more (plain_form.bend)
def size.fits(+z: Nat, +c: Nat, +e: Nat, +o: Nat, +v: Nat, +s: Nat, +q: Nat, +hz: {Nat.is_le(Nat.mul(Nu.n16(), z), Nat.add(Nat.mul(Nu.n16(), e), Nat.add(Nat.add(Nat.add(Nat.mul(Nu.n19(), c), Nu.n2047()), v), Nat.mul(Nu.n16(), o)))) == True{} : Bool}, +hv: {Nat.is_le(v, Nat.mul(9n, c)) == True{} : Bool}, +ho: {Nat.is_le(o, c) == True{} : Bool}, +he: {Nat.is_le(e, Nu.n270()) == True{} : Bool}, +hc: {Nat.is_le(Nat.mul(2n, c), s) == True{} : Bool}, +hq: {Nat.is_le(Nu.n5000(), q) == True{} : Bool},
  +hy: {N.fits(Nu.n26(), Nat.add(s, q)) == True{} : Bool}) -> {N.fits(Nu.n27(), z) == True{} : Bool}:
  +y = Nat.add(s, q)
  fits.up(1n, Nu.n26(), z, y, K.le.trans(z, Nat.add(y, y), Nat.double(y), many.if(Nat.is_lt(Nat.add(y, y), z), z, Nat.add(y, y), {==},
    Li.lin([z, e, c, o, s, q, v], [Li.Hy{2n, Li.Ex.mul{Nu.n16(), Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{Nu.n16(), Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n19(), Li.Ex.v{2n}}, Li.Ex.k{Nu.n2047()}}, Li.Ex.v{6n}}, Li.Ex.mul{Nu.n16(), Li.Ex.v{3n}}}}}, Li.Hy{2n, Li.Ex.v{6n}, Li.Ex.mul{9n, Li.Ex.v{2n}}}, Li.Hy{Nu.n32(), Li.Ex.v{1n}, Li.Ex.k{Nu.n270()}}, Li.Hy{Nu.n32(), Li.Ex.v{3n}, Li.Ex.v{2n}}, Li.Hy{Nu.n44(), Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{4n}}, Li.Hy{3n, Li.Ex.k{Nu.n5000()}, Li.Ex.v{5n}}], Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}, Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, {==}, (hz, (hv, (he, (ho, (hc, (hq, {==})))))))), Pf.two.up(y)), hy)

def labels.fits(+x: Nat, +a: Nat, +s: Nat, +q: Nat, h: {Nat.is_le(Nat.mul(8n, x), Nat.add(Nat.mul(8n, a), Nat.add(Nu.n56(), s))) == True{} : Bool}, ha: {Nat.is_le(a, Nu.n127()) == True{} : Bool}, hq: {Nat.is_le(Nu.n5000(), q) == True{} : Bool}, +hy: {N.fits(Nu.n26(), Nat.add(s, q)) == True{} : Bool}) -> {N.fits(Nu.n23(), x) == True{} : Bool}:
  +y = Nat.add(s, q)
  +x2 = Nat.double(x)
  +x4 = Nat.double(x2)
  Fi.fits.less(3n, Nu.n23(), x, N.fits.le(Nu.n26(), Q.times2(3n, x), y, Li.lin([Nat.double(x4), x4, x2, x, a, s, q], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}, Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}, Li.Hy{4n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.mul{8n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{Nu.n56()}, Li.Ex.v{5n}}}}, Li.Hy{8n, Li.Ex.v{4n}, Li.Ex.k{Nu.n127()}}, Li.Hy{1n, Li.Ex.k{Nu.n5000()}, Li.Ex.v{6n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}, {==}, (Pf.two.down(x4), (Pf.two.down(x2), (Pf.two.down(x), (h, (ha, (hq, {==}))))))), hy))

# Bytes
# -----

# x: the bytes of all numbers; rr: those of the runtime, and xr: of the other functions; ld:
# the load of the objects (plain_size.bend), and kx: what its large functions add. The
# numbers that few functions have more (v) are paid by q
def bytes.sum(+x: Nat, +rr: Nat, +xr: Nat, +c: Nat, +n: Nat, +cr: Nat, +z: Nat, +en: Nat, +ov: Nat, +v: Nat, +ld: Nat, +kx: Nat, +s: Nat, +q: Nat,
  +h1: {Nat.is_le(Nat.add(x, Nat.mul(4n, Nat.add(cr, n))), Nat.add(Nat.add(rr, xr), Nat.mul(4n, z))) == True{} : Bool}, +h2: {Nat.is_le(Nat.mul(Nu.n16(), z), Nat.add(Nat.mul(Nu.n16(), en), Nat.add(Nat.add(Nat.add(Nat.mul(Nu.n19(), n), Nu.n2047()), v), Nat.mul(Nu.n16(), ov)))) == True{} : Bool}, +hv: {Nat.is_le(v, Nat.mul(Nu.n144(), q)) == True{} : Bool},
  +h3: {Nat.is_le(en, Nat.add(cr, 15n)) == True{} : Bool}, +h4: {Nat.is_le(ov, c) == True{} : Bool}, +h5: {Nat.is_le(n, c) == True{} : Bool}, +h6: {Nat.is_le(Nat.add(Nat.mul(4n, xr), Nat.mul(Nu.n19(), c)), Nat.add(Nat.mul(4n, ld), Nat.mul(11n, kx))) == True{} : Bool}, +h7: {Nat.is_le(ld, Nat.mul(Nu.n64(), s)) == True{} : Bool}, +h8: {Nat.is_le(kx, Nat.add(q, q)) == True{} : Bool}, +h9: {Nat.is_le(rr, q) == True{} : Bool}, +hq: {Nat.is_le(Nu.n5000(), q) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(5n, x), Nat.mul(Nu.n64(), Nat.add(s, q))) == True{} : Bool}:
  +y = Nat.mul(Nu.n64(), Nat.add(s, q))
  four.if(Nat.is_lt(y, Nat.add(5n, x)), Nat.add(5n, x), y, {==},
    Li.lin([x, cr, n, rr, xr, z, en, ov, c, ld, kx, s, q, v], [Li.Hy{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}, Li.Hy{1n, Li.Ex.mul{Nu.n16(), Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.mul{Nu.n16(), Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n19(), Li.Ex.v{2n}}, Li.Ex.k{Nu.n2047()}}, Li.Ex.v{13n}}, Li.Ex.mul{Nu.n16(), Li.Ex.v{7n}}}}}, Li.Hy{1n, Li.Ex.v{13n}, Li.Ex.mul{Nu.n144(), Li.Ex.v{12n}}}, Li.Hy{Nu.n16(), Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{15n}}}, Li.Hy{Nu.n16(), Li.Ex.v{7n}, Li.Ex.v{8n}}, Li.Hy{3n, Li.Ex.v{2n}, Li.Ex.v{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.mul{Nu.n19(), Li.Ex.v{8n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{9n}}, Li.Ex.mul{11n, Li.Ex.v{10n}}}}, Li.Hy{4n, Li.Ex.v{9n}, Li.Ex.mul{Nu.n64(), Li.Ex.v{11n}}}, Li.Hy{11n, Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{12n}, Li.Ex.v{12n}}}, Li.Hy{4n, Li.Ex.v{3n}, Li.Ex.v{12n}}, Li.Hy{1n, Li.Ex.k{Nu.n5000()}, Li.Ex.v{12n}}], Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{0n}}}, Li.Ex.mul{4n, Li.Ex.mul{Nu.n64(), Li.Ex.add{Li.Ex.v{11n}, Li.Ex.v{12n}}}}, {==}, (h1, (h2, (hv, (h3, (h4, (h5, (h6, (h7, (h8, (h9, (hq, {==})))))))))))))

# The functions without a place
# -----------------------------

# a measure that counts
def One(f: Lk.Func) -> Nat:
  1n

def over.len(os: F.Fns()) -> {Nat.is_le(L.Len(Lk.Funcs.slots(os, Nil{})), Ps.Ss(~One, Lk.Funcs.slots(os, Nil{}))) == True{} : Bool}:
  match os:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      over.len(rest)

def parts.more(~V: Lk.Func -> Nat, d: Nat, t: Lk.Pages, +a: U32, +y: Lk.Layout, +r: P.Ps()) -> {Nat.is_le(Ps.Ps(~V, r), Ps.Ps(~V, Lk.Pages.parts(d, t, a, y, r))) == True{} : Bool}:
  match d t:
    case 0n Lk.Pages.none{}:
      K.le.refl(Ps.Ps(~V, r))
    case 1n+_ Lk.Pages.none{}:
      K.le.refl(Ps.Ps(~V, r))
    case 0n Lk.Pages.page{_, +g}:
      Li.lin([Ps.Ps(~V, r), Ps.Ss(~V, Lk.Page.slots(g))], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, {==}, {==})
    case 1n+_ Lk.Pages.page{_, +g}:
      Li.lin([Ps.Ps(~V, r), Ps.Ss(~V, Lk.Page.slots(g))], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, {==}, {==})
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
      Equal.cong(Nat, Nat, n => 1n+n, Ps.Fs(~One, F.Fns.of(rest, h, 1n+u, Nil{})), List.length(&2, Ob.Body, rest), ones(rest, h, 1n+u))

def homes.one(ps: List<&2, Nb.Part>) -> {Nat.is_le(Ps.Homes(~One, ps), Sz.Count(ps)) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Pt.Part{+h, +o}, +rest}:
      +n = Lk.Obj.count(o)
      %Equal.sym(Nat, Ps.Home(~One, h, o), n, Equal.trans(Nat, Ps.Home(~One, h, o), List.length(&2, Ob.Body, Lk.Obj.bodies(o)), n, ones(Lk.Obj.bodies(o), h, 0n), E.count.len(o))) : {Nat.is_le(Nat.add(_, Ps.Homes(~One, rest)), Nat.add(n, Sz.Count(rest))) == True{} : Bool}
      Li.lin([Ps.Homes(~One, rest), Sz.Count(rest), n], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, {==}, (homes.one(rest), {==}))

# they are functions of the homes
def over.few(+deep: Nat, +l: Lk.Linked, +ps: List<&2, Nb.Part>, h: {Nat.is_le(Ps.Ps(~One, W.Tail(deep, l)), Ps.Homes(~One, ps)) == True{} : Bool}) -> {Nat.is_le(L.Len(W.Over(l)), Sz.Count(ps)) == True{} : Bool}:
  +o = {[Lk.Linked.over(l)] : P.Ps()}
  +t = Ps.Ps(~One, W.Tail(deep, l))
  +v = Ps.Ss(~One, W.Over(l))
  Li.lin([L.Len(W.Over(l)), v, t, Ps.Homes(~One, ps), Sz.Count(ps)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.v{4n}, {==}, (over.len(Lk.Pages.over(Lk.Linked.pages(l), Nil{})), (parts.more(~One, deep, Lk.Linked.pages(l), L.U(0n), P.Lay(W.End(l), W.W(l)), o), (h, (homes.one(ps), {==})))))

# The runtime
# -----------

def free.none(~V: Lk.Func -> Nat, k: Nat) -> {Nat.is_le(Ps.Ss(~V, Lk.Slots.free(k, Nil{})), 0n) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      free.none(~V, j)

def rt.room(+rt: Ob.Obj) -> {Nat.is_le(Ps.Ss(~Sz.Room, Lk.Runtime.slots(rt)), So.Bodies.room(Oj.Obj.bs(rt))) == True{} : Bool}:
  +k = Lk.Runtime.free(Lk.Obj.count(rt))
  +fs = F.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{})
  +r = So.Bodies.room(Oj.Obj.bs(rt))
  %Sz.home.room(Nt.Home.rt{}, rt) : {Nat.is_le(Ps.Ss(~Sz.Room, Lk.Runtime.slots(rt)), _) == True{} : Bool}
  %Equal.sym(List<&2, Lk.Slot>, Lk.Runtime.slots(rt), Lk.Funcs.slots(fs, Lk.Slots.free(k, Nil{})), Sf.slots.is(rt)) : {Nat.is_le(Ps.Ss(~Sz.Room, _), Ps.Fs(~Sz.Room, fs)) == True{} : Bool}
  Li.lin([Ps.Ss(~Sz.Room, Lk.Funcs.slots(fs, Lk.Slots.free(k, Nil{}))), Ps.Fs(~Sz.Room, fs), Ps.Ss(~Sz.Room, Lk.Slots.free(k, Nil{}))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{0n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (Ps.slots.sum(~Sz.Room, fs, Lk.Slots.free(k, Nil{})), (free.none(~Sz.Room, k), {==})))

# Types
# -----

def Low(+t: U32) -> Data:
  {U32.is_lt(t, 32768) == True{} : Bool}

def body.or(m: Maybe<&2, Ob.Body>) -> U32:
  match m:
    case Some{b}:
      Nb.Body.type(b)
    case None{}:
      0

def nth.low(bs: List<&2, Ob.Body>, u: Nat, +b: Ob.Body, e: {List.get(&2, Ob.Body, bs, u) == Some{b} : Maybe<&2, Ob.Body>}, +h: {So.Bodies.low(bs, 32768) == True{} : Bool}) -> Low(Nb.Body.type(b)):
  match bs u:
    case Nil{} _:
      K.none.some(Ob.Body, Low(Nb.Body.type(b)), b, e)
    case Con{Ob.Body{+t, +m, +p}, +rest} 0n:
      %Equal.cong(Maybe<&2, Ob.Body>, U32, x => body.or(x), Some{Ob.Body{t, m, p}}, Some{b}, e) : Low(_)
      K.and.l(U32.is_lt(t, 32768), So.Bodies.low(rest, 32768), h)
    case Con{Ob.Body{+t, _, _}, +rest} 1n++n:
      nth.low(rest, n, b, e, K.and.r(U32.is_lt(t, 32768), So.Bodies.low(rest, 32768), h))

def obj.or(m: Maybe<&2, Ob.Obj>) -> Bool:
  match m:
    case Some{o}:
      So.Bodies.low(Oj.Obj.bs(o), 32768)
    case None{}:
      False{}

def Lows(+o: Ob.Obj) -> Data:
  {So.Bodies.low(Oj.Obj.bs(o), 32768) == True{} : Bool}

def find.if(b: Bool, +q: Ob.Obj, +m: Maybe<&2, Ob.Obj>, +o: Ob.Obj, e: {Nb.Parts.find.if(b, q, u => m) == Some{o} : Maybe<&2, Ob.Obj>}, a: Lows(q), ih: {m == Some{o} : Maybe<&2, Ob.Obj>} -> Lows(o)) -> Lows(o):
  match b:
    case True{}:
      %Equal.cong(Maybe<&2, Ob.Obj>, Bool, x => obj.or(x), Some{q}, Some{o}, e) : {_ == True{} : Bool}
      a
    case False{}:
      ih(e)

def find.low(ps: List<&2, Nb.Part>, +h: Nt.Home, +o: Ob.Obj, e: {Nb.Parts.find(ps, h) == Some{o} : Maybe<&2, Ob.Obj>}, l: It.Lows(ps)) -> Lows(o):
  match ps:
    case Nil{}:
      K.none.some(Ob.Obj, Lows(o), o, e)
    case Con{Pt.Part{+i, +q}, +rest}:
      (a, +r) = l
      find.if(Nb.Home.is_eq(h, i), q, Nb.Parts.find(rest, h), o, e, a, x => find.low(rest, h, o, x, r))

def known.low(+ps: List<&2, Nb.Part>, +h: Nt.Home, +u: Nat, +b: Ob.Body, k: Sigma<&2, &2, Ob.Obj, o => K.P2({Nb.Parts.find(ps, h) == Some{o} : Maybe<&2, Ob.Obj>}, {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>})>, l: It.Lows(ps)) -> Low(Nb.Body.type(b)):
  (+o, r) = k
  (e, g) = r
  nth.low(Lk.Obj.bodies(o), u, b, g, Su.bodies.low(o, 32768, find.low(ps, h, o, e, l)))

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
      top.low(rest, ps, U32.max(t, x), r, l, Su.max.low(t, x, 32768, known.low(ps, h, u, b, a, l), hx))

# Names
# -----

# a: the names of the runtime
def names.if(full: Bool, +deep: Nat, +l: Lk.Linked, +a: Nat, +w: Nat, +s: Nat, +q: Nat, +e: {Lk.Sum.is_full(Lk.Linked.defs(l)) == full : Bool}, +tl: {Lk.Linked.tail(l) == W.Tail(deep, l) : P.Ps()}, +ha: {Nat.is_le(32n+a, w) == True{} : Bool}, +hw: {N.fits(Nu.n16(), w) == True{} : Bool}, +hq: {Nat.is_le(w, q) == True{} : Bool},
  +hs: {Nat.is_le(Ps.Ps(~Na.Named, W.Tail(deep, l)), Nat.mul(Nu.n26(), s)) == True{} : Bool}, +hy: {N.fits(Nu.n26(), Nat.add(s, q)) == True{} : Bool}) -> {Nt.Nat.fits(Nat.add(Nu.n32(), Nat.add(a, Lk.Sum.names(full, Lk.Linked.defs(l), l)))) == True{} : Bool}:
  match full:
    case True{}:
      +n = Lk.Sum.names(True{}, Lk.Linked.defs(l), l)
      Lm.fits.back(Nat.add(32n+a, n), N.fits.more(Nu.n27(), 5n, Nat.add(32n+a, n), U.fits.sum(32n+a, n, Nu.n26(), N.fits.more(Nu.n16(), 10n, 32n+a, N.fits.le(Nu.n16(), 32n+a, w, ha, hw)), Na.full(l, e))))
    case False{}:
      +n = Lk.Sum.names(False{}, Lk.Linked.defs(l), l)
      +t = Ps.Ps(~Na.Named, W.Tail(deep, l))
      fits.sixty(Nat.add(Nu.n32(), Nat.add(a, n)), Nat.add(s, q), Li.lin([a, w, q, n, t, s], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.mul{Nu.n26(), Li.Ex.v{5n}}}], Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.mul{Nu.n64(), Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{2n}}}, {==}, (ha, (hq, (Na.short(l, W.Tail(deep, l), tl), (hs, {==}))))), hy)

# The program
# -----------

def total.of(t: Lk.Total, +a: Low(M.Top(P.Core(Lk.Total.sum(t)))), +b: {Nt.Nat.fits(Nat.add(5n, M.Size(P.Core(Lk.Total.sum(t))))) == True{} : Bool}, +c: {Nt.Nat.fits(Nat.add(Nu.n32(), M.Names(t))) == True{} : Bool}) -> {Lk.Total.fits(t) == True{} : Bool}:
  match t:
    case Lk.Total{Lk.Sum{+z, _, _, _, +p, _, _}, +n}:
      K.and.i(U32.is_lt(p, 32768), Bool.and(Nt.Nat.fits(Nat.add(5n, z)), Nt.Nat.fits(Nat.add(Nu.n32(), n))), a, K.and.i(Nt.Nat.fits(Nat.add(5n, z)), Nt.Nat.fits(Nat.add(Nu.n32(), n)), b, c))

def eq.le(+a: Nat, -b: Nat, e: {a == b : Nat}) -> {Nat.is_le(a, b) == True{} : Bool}:
  %e : {Nat.is_le(a, _) == True{} : Bool}
  K.le.refl(a)

# the bytes of the code
def bytes(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +s: Nat, +q: Nat, +dp: Hs.Deep(deep), +p: St.Paged(deep, St.Homes.of(ps), l), +run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, +ec: {Lk.Linked.count(l) == Sz.Count(ps) : Nat}, +f1: {Nat.is_le(Sz.Load(ps), Nat.mul(Nu.n64(), s)) == True{} : Bool}, +fk: {Nat.is_le(Sz.Large(Sz.Load(ps)), Nat.add(q, q)) == True{} : Bool}, +fr: {Nat.is_le(So.Bodies.room(Oj.Obj.bs(rt)), q) == True{} : Bool}, +hn: {Lk.Linked.size(l) == P.Total(W.All(deep, l)) : Nat}, +hk: {Lk.Linked.funcs(l) == P.Fill(W.All(deep, l)) : Nat}, +h27: {N.fits(Nu.n27(), Lk.Linked.count(l)) == True{} : Bool}, +hv: {Nat.is_le(Pf.Extra(l), Nat.mul(Nu.n144(), q)) == True{} : Bool}, +hq: {Nat.is_le(Nu.n5000(), q) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(5n, M.Size(P.Sum(W.All(deep, l)))), Nat.mul(Nu.n64(), Nat.add(s, q))) == True{} : Bool}:
  +cr = Lk.Obj.count(rt)
  +x = M.Size(P.Sum(W.All(deep, l)))
  +rr = Ps.Ss(~Sz.Room, Lk.Runtime.slots(rt))
  +xr = Ps.Ps(~Sz.Room, W.Tail(deep, l))
  +hx = Ps.Homes(~Sz.Room, ps)
  +c = Sz.Count(ps)
  +ld = Sz.Load(ps)
  +kx = Sz.Large(ld)
  bytes.sum(x, rr, xr, c, Lk.Linked.count(l), cr, Lk.Linked.size(l), W.End(l), L.Len(W.Over(l)), Pf.Extra(l), ld, kx, s, q,
    (%run : {Nat.is_le(Nat.add(x, Nat.mul(4n, Nat.add(Lk.Obj.count(_), Lk.Linked.count(l)))), Nat.add(Nat.add(Ps.Ss(~Sz.Room, Lk.Runtime.slots(_)), xr), Nat.mul(4n, Lk.Linked.size(l)))) == True{} : Bool};
      (%Equal.sym(Nat, Lk.Linked.size(l), P.Total(W.All(deep, l)), hn) : {Nat.is_le(Nat.add(x, Nat.mul(4n, Nat.add(Lk.Obj.count(Lk.Linked.runtime(l)), Lk.Linked.count(l)))), Nat.add(Nat.add(Ps.Ss(~Sz.Room, Lk.Runtime.slots(Lk.Linked.runtime(l))), xr), Nat.mul(4n, _))) == True{} : Bool};
        (%Equal.sym(Nat, Lk.Linked.funcs(l), P.Fill(W.All(deep, l)), hk) : {Nat.is_le(Nat.add(x, Nat.mul(4n, _)), Nat.add(Nat.add(Ps.Ss(~Sz.Room, Lk.Runtime.slots(Lk.Linked.runtime(l))), xr), Nat.mul(4n, P.Total(W.All(deep, l))))) == True{} : Bool};
          Sz.sum(W.All(deep, l))))),
    Pf.size(l, h27), hv,
    (%run : {Nat.is_le(W.End(l), Nat.add(Lk.Obj.count(_), 15n)) == True{} : Bool}; K.le.mono(Lk.Obj.count(Lk.Linked.runtime(l)), Lk.Runtime.free(Lk.Obj.count(Lk.Linked.runtime(l))), 15n, Sf.free.le(Lk.Obj.count(Lk.Linked.runtime(l))))),
    over.few(deep, l, ps, Ps.parts(~One, deep, ps, l, dp, p)),
    eq.le(Lk.Linked.count(l), c, ec),
    Li.lin([xr, hx, c, ld, kx], [Li.Hy{4n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.mul{Nu.n19(), Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{11n, Li.Ex.v{4n}}}}], Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{0n}}, Li.Ex.mul{Nu.n19(), Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{3n}}, Li.Ex.mul{11n, Li.Ex.v{4n}}}, {==}, (Ps.parts(~Sz.Room, deep, ps, l, dp, p), (Sz.parts(ps), {==}))),
    f1, fk, K.le.trans(rr, So.Bodies.room(Oj.Obj.bs(rt)), q, rt.room(rt), fr), hq)

# The five tests
# --------------

def five(+l: Lk.Linked, a: {N.fits(Nu.n27(), Lk.Linked.count(l)) == True{} : Bool}, b: {N.fits(Nu.n27(), Lk.Linked.size(l)) == True{} : Bool}, c: {N.fits(Nu.n21(), U32.to_nat(Lk.Linked.width(l))) == True{} : Bool}, d: {N.fits(Nu.n23(), Lb.Len(Slb.Labels.others(Lk.Linked.labels(l)))) == True{} : Bool}, e: {Lk.Total.fits(Lk.Linked.total(l)) == True{} : Bool}) ->
  {Lk.Linked.fits(l) == True{} : Bool}:
  +n1 = Nt.Nat.fits(Lk.Nat.twice(5n, Lk.Linked.count(l)))
  +n2 = Nt.Nat.fits(Lk.Nat.twice(5n, Lk.Linked.size(l)))
  +n3 = Nt.Nat.fits(Lk.Nat.twice(11n, U32.to_nat(Lk.Linked.width(l))))
  +n4 = Nt.Nat.fits(Lk.Nat.twice(9n, List.length(&2, List<&2, Word(8n)>, Slb.Labels.others(Lk.Linked.labels(l)))))
  +n5 = Lk.Total.fits(Lk.Linked.total(l))
  %Equal.sym(Bool, Lk.Linked.fits(l), Sf.Five(Lk.Linked.count(l), Lk.Linked.size(l), U32.to_nat(Lk.Linked.width(l)), Lk.Linked.labels(l), Lk.Linked.total(l)), Sf.fits.five(l)) : {_ == True{} : Bool}
  K.and.i(n1, Bool.and(n2, Bool.and(n3, Bool.and(n4, n5))), twice(5n, Nu.n27(), Lk.Linked.count(l), {==}, a), K.and.i(n2, Bool.and(n3, Bool.and(n4, n5)), twice(5n, Nu.n27(), Lk.Linked.size(l), {==}, b),
    K.and.i(n3, Bool.and(n4, n5), twice(11n, Nu.n21(), U32.to_nat(Lk.Linked.width(l)), {==}, c), K.and.i(n4, n5, twice(9n, Nu.n23(), List.length(&2, List<&2, Word(8n)>, Slb.Labels.others(Lk.Linked.labels(l))), {==}, d), e))))

# the bytes that all names of the runtime take at most, with the head of their section
def Heads() -> Nat:
  32n+Su.Names.most(Nu.n255(), 0n)

# the program l of rt and ps, with pages of the depth deep. The facts on ps are those of
# plain_items.bend, and the ones on rt those of plain_rt.bend
def tests(+deep: Nat, +l: Lk.Linked, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +s: Nat, +q: Nat, +w: Nat, +dp: Hs.Deep(deep), +ed: {Nu.n21() == deep : Nat}, +tl: {Lk.Linked.tail(l) == W.Tail(deep, l) : P.Ps()}, +run: {Lk.Linked.runtime(l) == rt : Ob.Obj}, +ec: {Lk.Linked.count(l) == Sz.Count(ps) : Nat},
  +lab: {Nat.is_le(Nat.mul(8n, Lb.Len(Slb.Labels.others(Lk.Linked.labels(l)))), Nat.add(Nat.mul(8n, Sc.Trie.count(Ob.Place, Lk.Obj.labels(rt))), Nat.add(Nu.n56(), s))) == True{} : Bool}, +new: {Nb.Parts.are_new(ps, [Pt.Part{Nt.Home.rt{}, rt}]) == True{} : Bool}, +p: St.Paged(deep, St.Homes.of(ps), l),
  +f1: {Nat.is_le(Sz.Load(ps), Nat.mul(Nu.n64(), s)) == True{} : Bool}, +f2: {Nat.is_le(Nat.mul(2n, Sz.Count(ps)), s) == True{} : Bool}, +f4: {Nat.is_le(Na.Names(ps), Nat.mul(2n, s)) == True{} : Bool}, +f5: It.Lows(ps), +f6: Na.Defs(ps), +fk: {Nat.is_le(Sz.Large(Sz.Load(ps)), Nat.add(q, q)) == True{} : Bool},
  +r1: {Nat.is_le(Lk.Obj.count(rt), Nu.n255()) == True{} : Bool}, +r2: {Nat.is_le(Sc.Trie.count(Ob.Place, Lk.Obj.labels(rt)), Nu.n127()) == True{} : Bool}, +r3: Lows(rt), +fr: {Nat.is_le(So.Bodies.room(Oj.Obj.bs(rt)), q) == True{} : Bool}, +ew: {w == Heads() : Nat}, +hw: {N.fits(Nu.n16(), w) == True{} : Bool}, +wq: {Nat.is_le(w, q) == True{} : Bool}, +hq: {Nat.is_le(Nu.n5000(), q) == True{} : Bool}, +hv: {Nat.is_le(Pf.Extra(l), Nat.mul(Nu.n144(), q)) == True{} : Bool}, +hy: {N.fits(Nu.n26(), Nat.add(s, q)) == True{} : Bool},
  fa: W.Facts(deep, St.Homes.of(ps), l)) -> {Lk.Linked.fits(l) == True{} : Bool}:
  (_, fa1) = fa
  (_, fa2) = fa1
  (+hs, fa3) = fa2
  (+hn, fa4) = fa3
  (+hk, _) = fa4
  +n = Lk.Linked.count(l)
  +c = Sz.Count(ps)
  +rs = Lk.Runtime.slots(Lk.Linked.runtime(l))
  +a = Lk.Slots.short.size(rs, 0, Lk.Linked.members(l))
  +t = Ps.Ps(~Na.Named, W.Tail(deep, l))
  +h27 = {(%Equal.sym(Nat, n, c, ec) : {N.fits(Nu.n27(), _) == True{} : Bool}; count.fits(c, s, q, f2, hy)) : {N.fits(Nu.n27(), n) == True{} : Bool}}
  +ov = {over.few(deep, l, ps, Ps.parts(~One, deep, ps, l, dp, p)) : {Nat.is_le(L.Len(W.Over(l)), c) == True{} : Bool}}
  +en = {(%Equal.sym(Ob.Obj, Lk.Linked.runtime(l), rt, run) : {Nat.is_le(Lk.Runtime.end(_), Nu.n270()) == True{} : Bool}; Li.lin([Lk.Obj.count(rt), Lk.Runtime.free(Lk.Obj.count(rt))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{Nu.n255()}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{15n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{Nu.n270()}, {==}, (r1, (Sf.free.le(Lk.Obj.count(rt)), {==})))) : {Nat.is_le(W.End(l), Nu.n270()) == True{} : Bool}}
  five(l, h27,
    size.fits(Lk.Linked.size(l), c, W.End(l), L.Len(W.Over(l)), Pf.Extra(l), s, q, (%ec : {Nat.is_le(Nat.mul(Nu.n16(), Lk.Linked.size(l)), Nat.add(Nat.mul(Nu.n16(), W.End(l)), Nat.add(Nat.add(Nat.add(Nat.mul(Nu.n19(), _), Nu.n2047()), Pf.Extra(l)), Nat.mul(Nu.n16(), L.Len(W.Over(l)))))) == True{} : Bool}; Pf.size(l, h27)),
      (%ec : {Nat.is_le(Pf.Extra(l), Nat.mul(9n, _)) == True{} : Bool}; Pf.more.le(Fo.Few(n), n)), ov, en, f2, hq, hy),
    Pf.wide(l, h27),
    labels.fits(Lb.Len(Slb.Labels.others(Lk.Linked.labels(l))), Sc.Trie.count(Ob.Place, Lk.Obj.labels(rt)), s, q, lab, r2, hq, hy),
    total.of(Lk.Linked.total(l),
      (%Equal.sym(Lk.Sum, P.Core(Lk.Total.sum(Lk.Linked.total(l))), P.Sizes(W.Ns(deep, l), P.Total(W.All(deep, l)), 0n), hs) : Low(M.Top(_));
        top.low(W.Ns(deep, l), Con{Pt.Part{Nt.Home.rt{}, rt}, ps}, 0, Kn.linked.known(deep, l, rt, ps, new, run, p), (r3, f5), {==})),
      fits.sixty(Nat.add(5n, M.Size(P.Core(Lk.Total.sum(Lk.Linked.total(l))))), Nat.add(s, q),
        (%Equal.sym(Lk.Sum, P.Core(Lk.Total.sum(Lk.Linked.total(l))), P.Sum(W.All(deep, l)), W.sum(deep, l, K.p2.fst(W.Good(deep, l), K.P2(St.Sound(deep, deep, St.Homes.of(ps), Lk.Linked.width(l), 0n, Lk.Linked.pages(l)), St.Whole(St.Homes.of(ps), deep, Lk.Linked.width(l), Lk.Linked.pages(l))), K.p2.snd({Lk.Linked.count(l) == St.Count(St.Homes.of(ps)) : Nat}, K.P2(W.Good(deep, l), K.P2(St.Sound(deep, deep, St.Homes.of(ps), Lk.Linked.width(l), 0n, Lk.Linked.pages(l)), St.Whole(St.Homes.of(ps), deep, Lk.Linked.width(l), Lk.Linked.pages(l)))), p)))) :
            {Nat.is_le(Nat.add(5n, M.Size(_)), Nat.mul(Nu.n64(), Nat.add(s, q))) == True{} : Bool};
          bytes(deep, l, rt, ps, s, q, dp, p, run, ec, f1, fk, fr, hn, hk, h27, hv, hq)), hy),
      names.if(Lk.Sum.is_full(Lk.Linked.defs(l)), deep, l, a, w, s, q, {==}, tl,
        (%Equal.sym(Nat, w, Heads(), ew) : {Nat.is_le(32n+a, _) == True{} : Bool}; (%Equal.sym(Ob.Obj, Lk.Linked.runtime(l), rt, run) : {Nat.is_le(32n+Lk.Slots.short.size(Lk.Runtime.slots(_), 0, Lk.Linked.members(l)), Heads()) == True{} : Bool}; Sf.slots.names(rt, Lk.Linked.members(l), r1))), hw, wq,
        Li.lin([t, Ps.Homes(~Na.Named, ps), c, Na.Names(ps), s], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{Nu.n48(), Li.Ex.v{2n}}, Li.Ex.v{3n}}}, Li.Hy{Nu.n24(), Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.mul{2n, Li.Ex.v{4n}}}], Li.Ex.v{0n}, Li.Ex.mul{Nu.n26(), Li.Ex.v{4n}}, {==}, (Ps.parts(~Na.Named, deep, ps, l, dp, p), (Na.homes(ps, f6), (f2, (f4, {==}))))), hy)))
