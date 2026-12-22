# Build: a program with few functions fits
# ========================================
#
# s: the nodes of its book; q: 2^17. All that a program has is bounded by s, up to some
# multiples of q, and s + q is less than 2^26. So the five tests of Linked.fits hold. The
# numbers are variables here, since no checker may count up to them.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/access.bend as A
import ../../shared/wasm/limits.bend as Lm
import ../../Naive/proofs/lin.bend as Li
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nb
import ../../Link/proofs/object.bend as Oj
import ../../Link/proofs/num_func.bend as F
import ../../Link/proofs/num_reg.bend as G
import ../../Link/proofs/num_edit.bend as E
import ../../Link/proofs/num_state.bend as St
import ../../Link/proofs/num_hash.bend as Hs
import ../../Link/proofs/num_first.bend as Fi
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

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Numbers
# -------

def four.if(b: Bool, +x: Nat, +y: Nat, e: {Nat.is_lt(y, x) == b : Bool}, h: Le(Nat.mul(4n, x), Nat.mul(4n, y))) -> Le(x, y):
  match b:
    case True{}:
      K.ff(Le(x, y), Li.lin([y, x], [Li.Hy{4n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{1n}}, Li.Ex.mul{4n, Li.Ex.v{0n}}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (K.lt.le(y, x, e), (h, {==}))))
    case False{}:
      K.lt.not(y, x, e)

def many.if(b: Bool, +x: Nat, +y: Nat, e: {Nat.is_lt(y, x) == b : Bool}, h: Le(Nat.mul(32n, x), Nat.mul(32n, y))) -> Le(x, y):
  match b:
    case True{}:
      K.ff(Le(x, y), Li.lin([y, x], [Li.Hy{32n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.mul{32n, Li.Ex.v{1n}}, Li.Ex.mul{32n, Li.Ex.v{0n}}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (K.lt.le(y, x, e), (h, {==}))))
    case False{}:
      K.lt.not(y, x, e)

# x fits into k bits more than y
def fits.up(+k: Nat, +w: Nat, +x: Nat, +y: Nat, h: Le(x, Q.times2(k, y)), +hy: {N.fits(w, y) == True{} : Bool}) -> {N.fits(Nat.add(k, w), x) == True{} : Bool}:
  N.fits.le(Nat.add(k, w), x, Q.times2(k, y), h, A.fits.times2(k, w, y, hy))

def fits.sixty(+x: Nat, +y: Nat, h: Le(x, Nat.mul(64n, y)), +hy: {N.fits(26n, y) == True{} : Bool}) -> {Nt.Nat.fits(x) == True{} : Bool}:
  Lm.fits.back(x, fits.up(6n, 26n, x, y, K.le.trans(x, Nat.mul(64n, y), Q.times2(6n, y), h, Pf.sixty.up(y)), hy))

def twice(+k: Nat, +w: Nat, +n: Nat, e: {Nat.add(k, w) == 32n : Nat}, h: {N.fits(w, n) == True{} : Bool}) -> {Nt.Nat.fits(Lk.Nat.twice(k, n)) == True{} : Bool}:
  Lm.fits.back(Lk.Nat.twice(k, n), (%e : {N.fits(_, Lk.Nat.twice(k, n)) == True{} : Bool}; Sf.twice.bits(k, w, n, h)))

# How many functions and numbers
# ------------------------------

def count.fits(+c: Nat, +s: Nat, +q: Nat, h: Le(Nat.mul(2n, c), s), +hy: {N.fits(26n, Nat.add(s, q)) == True{} : Bool}) -> {N.fits(27n, c) == True{} : Bool}:
  N.fits.more(26n, 1n, c, N.fits.le(26n, c, Nat.add(s, q), Li.lin([c, s, q], [Li.Hy{1n, Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, {==}, (h, {==})), hy))

# z numbers: those of the pages, of the runtime (e) and of the functions without a place (o)
def size.fits(+z: Nat, +c: Nat, +e: Nat, +o: Nat, +s: Nat, +q: Nat, +hz: Le(Nat.mul(16n, z), Nat.add(Nat.mul(16n, e), Nat.add(Nat.add(Nat.mul(19n, c), 2047n), Nat.mul(16n, o)))), +ho: Le(o, c), +he: Le(e, 270n), +hc: Le(Nat.mul(2n, c), s), +hq: Le(5000n, q),
  +hy: {N.fits(26n, Nat.add(s, q)) == True{} : Bool}) -> {N.fits(27n, z) == True{} : Bool}:
  +y = Nat.add(s, q)
  fits.up(1n, 26n, z, y, K.le.trans(z, Nat.add(y, y), Nat.double(y), many.if(Nat.is_lt(Nat.add(y, y), z), z, Nat.add(y, y), {==},
    Li.lin([z, e, c, o, s, q], [Li.Hy{2n, Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{19n, Li.Ex.v{2n}}, Li.Ex.k{2047n}}, Li.Ex.mul{16n, Li.Ex.v{3n}}}}}, Li.Hy{32n, Li.Ex.v{1n}, Li.Ex.k{270n}}, Li.Hy{32n, Li.Ex.v{3n}, Li.Ex.v{2n}}, Li.Hy{35n, Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{4n}}, Li.Hy{3n, Li.Ex.k{5000n}, Li.Ex.v{5n}}], Li.Ex.mul{32n, Li.Ex.v{0n}}, Li.Ex.mul{32n, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}, {==}, (hz, (he, (ho, (hc, (hq, {==}))))))), Pf.two.up(y)), hy)

def labels.fits(+x: Nat, +a: Nat, +b: Nat, +s: Nat, +q: Nat, h: Le(x, Nat.add(a, b)), ha: Le(a, 127n), hb: Le(Nat.mul(4n, b), s), hq: Le(5000n, q), +hy: {N.fits(26n, Nat.add(s, q)) == True{} : Bool}) -> {N.fits(24n, x) == True{} : Bool}:
  +y = Nat.add(s, q)
  +x2 = Nat.double(x)
  Fi.fits.less(2n, 24n, x, N.fits.le(26n, Q.times2(2n, x), y, Li.lin([Nat.double(x2), x2, x, a, b, s, q], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{1n}}}, Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}, Li.Hy{4n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}, Li.Hy{4n, Li.Ex.v{3n}, Li.Ex.k{127n}}, Li.Hy{1n, Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.k{5000n}, Li.Ex.v{6n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{6n}}, {==}, (Pf.two.down(x2), (Pf.two.down(x), (h, (ha, (hb, (hq, {==}))))))), hy))

# Bytes
# -----

# x: the bytes of all numbers; rr: those of the runtime, and xr: of the other functions; ld:
# the load of the objects (plain_size.bend), and kx: what its large functions add
def bytes.sum(+x: Nat, +rr: Nat, +xr: Nat, +c: Nat, +n: Nat, +cr: Nat, +z: Nat, +en: Nat, +ov: Nat, +ld: Nat, +kx: Nat, +s: Nat, +q: Nat,
  +h1: Le(Nat.add(x, Nat.mul(4n, Nat.add(cr, n))), Nat.add(Nat.add(rr, xr), Nat.mul(4n, z))), +h2: Le(Nat.mul(16n, z), Nat.add(Nat.mul(16n, en), Nat.add(Nat.add(Nat.mul(19n, n), 2047n), Nat.mul(16n, ov)))),
  +h3: Le(en, Nat.add(cr, 15n)), +h4: Le(ov, c), +h5: Le(n, c), +h6: Le(Nat.add(Nat.mul(4n, xr), Nat.mul(19n, c)), Nat.add(Nat.mul(4n, ld), Nat.mul(11n, kx))), +h7: Le(ld, Nat.mul(64n, s)), +h8: Le(kx, Nat.add(q, q)), +h9: Le(rr, q), +hq: Le(5000n, q)) ->
  Le(Nat.add(5n, x), Nat.mul(64n, Nat.add(s, q))):
  +y = Nat.mul(64n, Nat.add(s, q))
  four.if(Nat.is_lt(y, Nat.add(5n, x)), Nat.add(5n, x), y, {==},
    Li.lin([x, cr, n, rr, xr, z, en, ov, c, ld, kx, s, q], [Li.Hy{4n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.mul{4n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.mul{4n, Li.Ex.v{5n}}}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{5n}}, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.v{6n}}, Li.Ex.add{Li.Ex.add{Li.Ex.mul{19n, Li.Ex.v{2n}}, Li.Ex.k{2047n}}, Li.Ex.mul{16n, Li.Ex.v{7n}}}}}, Li.Hy{16n, Li.Ex.v{6n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{15n}}}, Li.Hy{16n, Li.Ex.v{7n}, Li.Ex.v{8n}}, Li.Hy{3n, Li.Ex.v{2n}, Li.Ex.v{8n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{4n}}, Li.Ex.mul{19n, Li.Ex.v{8n}}}, Li.Ex.add{Li.Ex.mul{4n, Li.Ex.v{9n}}, Li.Ex.mul{11n, Li.Ex.v{10n}}}}, Li.Hy{4n, Li.Ex.v{9n}, Li.Ex.mul{64n, Li.Ex.v{11n}}}, Li.Hy{11n, Li.Ex.v{10n}, Li.Ex.add{Li.Ex.v{12n}, Li.Ex.v{12n}}}, Li.Hy{4n, Li.Ex.v{3n}, Li.Ex.v{12n}}, Li.Hy{1n, Li.Ex.k{5000n}, Li.Ex.v{12n}}], Li.Ex.mul{4n, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{0n}}}, Li.Ex.mul{4n, Li.Ex.mul{64n, Li.Ex.add{Li.Ex.v{11n}, Li.Ex.v{12n}}}}, {==}, (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, (h9, (hq, {==}))))))))))))

# The functions without a place
# -----------------------------

# a measure that counts
def One(f: Lk.Func) -> Nat:
  1n

def over.len(os: F.Fns()) -> Le(L.Len(Lk.Funcs.slots(os, Nil{})), Ps.Ss(~One, Lk.Funcs.slots(os, Nil{}))):
  match os:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      over.len(rest)

def parts.more(~V: Lk.Func -> Nat, d: Nat, t: Lk.Pages, +a: U32, +y: Lk.Layout, +r: P.Ps()) -> Le(Ps.Ps(~V, r), Ps.Ps(~V, Lk.Pages.parts(d, t, a, y, r))):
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

def homes.one(ps: List<&2, Nb.Part>) -> Le(Ps.Homes(~One, ps), Sz.Count(ps)):
  match ps:
    case Nil{}:
      {==}
    case Con{Nb.Part{+h, +o}, +rest}:
      +n = Lk.Obj.count(o)
      %Equal.sym(Nat, Ps.Home(~One, h, o), n, Equal.trans(Nat, Ps.Home(~One, h, o), List.length(&2, Ob.Body, Lk.Obj.bodies(o)), n, ones(Lk.Obj.bodies(o), h, 0n), E.count.len(o))) : Le(Nat.add(_, Ps.Homes(~One, rest)), Nat.add(n, Sz.Count(rest)))
      Li.lin([Ps.Homes(~One, rest), Sz.Count(rest), n], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, {==}, (homes.one(rest), {==}))

# they are functions of the homes
def over.few(+deep: Nat, +l: Lk.Linked, +ps: List<&2, Nb.Part>, h: Le(Ps.Ps(~One, W.Tail(deep, l)), Ps.Homes(~One, ps))) -> Le(L.Len(W.Over(l)), Sz.Count(ps)):
  +o = {[Lk.Linked.over(l)] : P.Ps()}
  +t = Ps.Ps(~One, W.Tail(deep, l))
  +v = Ps.Ss(~One, W.Over(l))
  Li.lin([L.Len(W.Over(l)), v, t, Ps.Homes(~One, ps), Sz.Count(ps)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{4n}}], Li.Ex.v{0n}, Li.Ex.v{4n}, {==}, (over.len(Lk.Pages.over(Lk.Linked.pages(l), Nil{})), (parts.more(~One, deep, Lk.Linked.pages(l), L.U(0n), P.Lay(W.End(l), W.W(l)), o), (h, (homes.one(ps), {==})))))

# The runtime
# -----------

def free.none(~V: Lk.Func -> Nat, k: Nat) -> Le(Ps.Ss(~V, Lk.Slots.free(k, Nil{})), 0n):
  match k:
    case 0n:
      {==}
    case 1n+j:
      free.none(~V, j)

def rt.room(+rt: Ob.Obj) -> Le(Ps.Ss(~Sz.Room, Lk.Runtime.slots(rt)), So.Bodies.room(Oj.Obj.bs(rt))):
  +k = Lk.Runtime.free(Lk.Obj.count(rt))
  +fs = F.Fns.of(Lk.Obj.bodies(rt), Nt.Home.rt{}, 0n, Nil{})
  +r = So.Bodies.room(Oj.Obj.bs(rt))
  %Sz.home.room(Nt.Home.rt{}, rt) : Le(Ps.Ss(~Sz.Room, Lk.Runtime.slots(rt)), _)
  %Equal.sym(List<&2, Lk.Slot>, Lk.Runtime.slots(rt), Lk.Funcs.slots(fs, Lk.Slots.free(k, Nil{})), Sf.slots.is(rt)) : Le(Ps.Ss(~Sz.Room, _), Ps.Fs(~Sz.Room, fs))
  Li.lin([Ps.Ss(~Sz.Room, Lk.Funcs.slots(fs, Lk.Slots.free(k, Nil{}))), Ps.Fs(~Sz.Room, fs), Ps.Ss(~Sz.Room, Lk.Slots.free(k, Nil{}))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.k{0n}}], Li.Ex.v{0n}, Li.Ex.v{1n}, {==}, (Ps.slots.sum(~Sz.Room, fs, Lk.Slots.free(k, Nil{})), (free.none(~Sz.Room, k), {==})))
