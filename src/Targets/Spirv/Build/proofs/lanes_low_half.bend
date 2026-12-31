# The way back takes the low halves of two registers
# ==================================================
#
# The registers to and full of the first lane say how far its old space may grow before its young part, or all of it, moves. The collector may put `to` past 2^32 bytes (Wider of ../../../../Compiler/Runtime/proofs/lane_major.bend: up to
# about 3.5 times the end of the old space). The checkpoint has 32 bits of each, so after the way back they are the addresses of the low halves. That is as good:
#   Lo      the place whose address is the low half
#   to      no clause asks for more than that it is an address
#   full    only a limit asks for it (Sp.Lim), and with a limit it is below 2^32: Lo is the same place (low.full)
#   tight   so a state with these registers is as good as the one with the others

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/eight.bend as Eg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Machine/group.bend as G
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/turn.bend as Tn
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc
import ./lanes_ground.bend as E
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_make_end.bend as En

def Part(+x: U32) -> U32:
  U32.shrn(U32.shln(x, 3n), 3n)

# the place whose address is the low half of the address of a
def Lo(+a: Nat) -> Nat:
  U32.to_nat(Part(U32.from_nat(a)))

def up(x: U32) -> {U32.shln(Part(x), 3n) == U32.shln(x, 3n) : U32}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def past(x: U32) -> {U32.shrn(Part(x), Nm.n29()) == 0 : U32}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# LEMMA: it has the address, and is one of 32 bits
def same(+a: Nat) -> {S.Bytes(Lo(a)) == S.Bytes(a) : U32}:
  %Mp.low8(Lo(a)) : {_ == S.Bytes(a) : U32}
  %Mp.low8(a) : {Cd.Low8(Lo(a)) == _ : U32}
  %Equal.sym(U32, U32.from_nat(Lo(a)), Part(U32.from_nat(a)), Na.from.to(Part(U32.from_nat(a)))) : {U32.shln(_, 3n) == Cd.Low8(a) : U32}
  up(U32.from_nat(a))

def low(+a: Nat) -> Cc.Low(Lo(a)):
  (Na.to.fits(Part(U32.from_nat(a))), (%Equal.sym(U32, U32.from_nat(Lo(a)), Part(U32.from_nat(a)), Na.from.to(Part(U32.from_nat(a)))) : {U32.shrn(_, Nm.n29()) == 0 : U32}; past(U32.from_nat(a))))

# LEMMA: a place of 32 bits stays
def stays(+a: Nat, +h: Cc.Low(a)) -> {Lo(a) == a : Nat}:
  En.place(Lo(a), a, low(a), h, Equal.trans(U32, Cd.Low8(Lo(a)), S.Bytes(Lo(a)), Cd.Low8(a), Mp.low8(Lo(a)), Equal.trans(U32, S.Bytes(Lo(a)), S.Bytes(a), Cd.Low8(a), same(a), Equal.sym(U32, Cd.Low8(a), S.Bytes(a), Mp.low8(a)))))

# With a limit, full is below 2^32
# --------------------------------

def more(+a: Nat) -> Gc.Le(1n+Mn.T(3n, a), Mn.T(3n, 1n+a)):
  %Equal.sym(Nat, Mn.T(3n, Nat.add(1n, a)), Nat.add(Mn.T(3n, 1n), Mn.T(3n, a)), Ex.times2.add(3n, 1n, a)) : Gc.Le(1n+Mn.T(3n, a), _)
  K.le.right(7n, 1n+Mn.T(3n, a))

# a word of a memory of at most 65,536 pages
def fits(+a: Nat, +max: Nat, h: Gc.Le(1n+a, Mn.W(max)), m: Gc.Upto(max, Gc.Pages.most())) -> Mn.Fits(Mn.T(3n, a)):
  Wr.lt.fits.of(Nm.n32(), Mn.T(3n, a),
    (%Mn.twice.up(16n, 16n, 1n) : Li.Le(1n+Mn.T(3n, a), _);
     %Bo.u32.to_nat.most() : Li.Le(1n+Mn.T(3n, a), Mn.T(16n, _));
     K.le.trans(1n+Mn.T(3n, a), Mn.T(3n, 1n+a), Mn.T(16n, U32.to_nat(65536)), more(a),
       K.le.trans(Mn.T(3n, 1n+a), Mn.T(3n, Mn.T(13n, max)), Mn.T(16n, U32.to_nat(65536)), Dou.times2.le(3n, 1n+a, Mn.T(13n, max), (%Fm.mul.times2(13n, max) : Gc.Le(1n+a, _); h)),
         (%Equal.sym(Nat, Mn.T(3n, Mn.T(13n, max)), Mn.T(16n, max), Mn.twice.up(3n, 13n, max)) : Li.Le(_, Mn.T(16n, U32.to_nat(65536))); Dou.times2.le(16n, max, U32.to_nat(65536), Ft.upto.le(max, Gc.Pages.most(), m)))))))

def low.of(+a: Nat, +max: Nat, +h: Gc.Le(1n+a, Mn.W(max)), +m: Gc.Upto(max, Gc.Pages.most())) -> Cc.Low(a):
  (Eg.small.fits(a, fits(a, max, h, m)), Tn.adr.hi.zero(a, fits(a, max, h, m)))

def grants.more(+old: Nat, +l: Nat, +sl: Nat, +m: Nat, +ns: Nat, +g: Nat) -> Gc.Le(1n+Nat.add(old, Nat.add(Nat.add(40n, l), Nat.add(Nat.add(40n, l), sl))),
  Nat.add(Nat.mul(3n, l), Nat.add(Nat.mul(2n, m), Nat.add(old, Nat.add(Nat.mul(2n, Nat.add(sl, ns)), Nat.add(Nat.mul(6n, 40n), g)))))):
  Li.le.of(1n+Nat.add(old, Nat.add(Nat.add(40n, l), Nat.add(Nat.add(40n, l), sl))), Nat.add(Nat.mul(3n, l), Nat.add(Nat.mul(2n, m), Nat.add(old, Nat.add(Nat.mul(2n, Nat.add(sl, ns)), Nat.add(Nat.mul(6n, 40n), g))))),
    Li.le.is(Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{40n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{40n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}},
      Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}, Li.Ex.add{Li.Ex.mul{6n, Li.Ex.k{40n}}, Li.Ex.v{5n}}}}}}, [old, l, sl, m, ns, g], {==}))

def full.most(+y: Rt.Layout, +l: Nat) -> Gc.Le(Gc.Full.most(y, l), Nat.add(Rt.Layout.old(y), Nat.add(Nat.add(40n, l), Nat.add(Nat.add(40n, l), Rt.Layout.slack(y))))):
  +x = {Nat.add(40n, l) : Nat}
  Li.le([Rt.Layout.old(y), x, Nt.Nat.half(x), Rt.Layout.slack(y)], [Li.Two{Li.E.v{2n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}}}, (Mj.half.less(x), Unit{}), {==})

# LEMMA
def low.full(+y: Rt.Layout, +l: Nat, +m: Nat, +max: Nat, +full: Nat, h: Gc.Le(Gc.Need.words(y, l, m), Nat.mul(max, Nt.Page.words())), f: Gc.Le(full, Gc.Full.most(y, l)), u: Gc.Upto(max, Gc.Pages.most())) -> Cc.Low(full):
  +b = {Nat.add(Rt.Layout.old(y), Nat.add(Nat.add(40n, l), Nat.add(Nat.add(40n, l), Rt.Layout.slack(y)))) : Nat}
  low.of(full, max, K.le.trans(1n+full, 1n+b, Mn.W(max), K.le.trans(full, Gc.Full.most(y, l), b, f, full.most(y, l)),
    K.le.trans(1n+b, Gc.Need.words(y, l, m), Mn.W(max), grants.more(Rt.Layout.old(y), l, Rt.Layout.slack(y), m, Nat.add(Rt.Layout.nursery(y), Rt.Layout.spare(y)), Nat.mul(Rt.Layout.grow(y), Nt.Page.words())), h)), u)

# The state with the low halves
# -----------------------------

def Low.regs(r: Gc.Regs) -> Gc.Regs:
  match r:
    case Gc.Regs{hp, lim, from, +to, top, +full, end, next}:
      Gc.Regs{hp, lim, from, Nt.Wd.adr{Lo(Gc.Wd.place(to))}, top, Lo(full), end, next}

def Low.here(h: Ss.Here) -> Ss.Here:
  match h:
    case Ss.Here{m, r, g, new, old}:
      Ss.Here{m, Low.regs(r), g, new, old}

def aged(+from: Nt.Wd, +to: Nt.Wd, +a: Nat, +old: List<&2, Gc.Spot>, +lo: Nat, +hi: Nat, h: Gc.Regs.aged(from, to, old, lo, hi)) -> Gc.Regs.aged(from, Nt.Wd.adr{a}, old, lo, hi):
  match h:
    case (f, (_, s)):
      (f, ({==}, s))

def fit(+y: Rt.Layout, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +a: Nat, +f2: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, h: Gc.Regs.fit(y, Gc.Regs{hp, lim, from, to, top, full, end, next}, new, old)) ->
  Gc.Regs.fit(y, Gc.Regs{hp, lim, from, Nt.Wd.adr{a}, top, f2, end, next}, new, old):
  match h:
    case Inl{(l, (n, (b, (g, t))))}:
      Inl{(l, (n, (b, (aged(from, to, a, old, Rt.Layout.old(y), top, g), t))))}
    case Inr{(l, (n, (g, t)))}:
      Inr{(l, (n, (aged(from, to, a, old, Rt.Layout.old(y), hp, g), t)))}

def limits(+y: Rt.Layout, q: Gc.Lim, +max: Nat, +oks: List<&2, Bool>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +a: Nat, +u: Gc.Upto(max, Gc.Pages.most()), h: Gc.And(Gc.Lim.grants(y, q, max, oks), Gc.Lim.bounds(y, q, Gc.Regs{hp, lim, from, to, top, full, end, next}))) ->
  Gc.And(Gc.Lim.grants(y, q, max, oks), Gc.Lim.bounds(y, q, Gc.Regs{hp, lim, from, Nt.Wd.adr{a}, top, Lo(full), end, next})):
  match q h:
    case Gc.Lim.none{} z:
      z
    case Gc.Lim.most{+l, +m} Tuple{Tuple{+o, +g}, Tuple{+f, +b}}:
      ((o, g), (%Equal.sym(Nat, Lo(full), full, stays(full, low.full(y, l, m, max, full, g, f, u))) : Gc.Lim.bounds(y, Gc.Lim.most{l, m}, Gc.Regs{hp, lim, from, Nt.Wd.adr{a}, top, _, end, next}); (f, b)))

# LEMMA
def tight(q: Ss.Fix, h: Ss.Here, t: Ss.Here.tight(q, h)) -> Ss.Here.tight(q, Low.here(h)):
  match q h t:
    case Ss.Fix{+y, +lq, +mx, _, _} Ss.Here{+m, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}, Hp.Eng{+pages, +max, +oks}, +new, +old} Tuple{Tuple{Tuple{Tuple{_, Tuple{ft, Tuple{e, Tuple{p, +u}}}}, Tuple{li, mm}}, fl}, rm}:
      (((({==}, (fit(y, hp, lim, from, to, top, full, end, next, Lo(Gc.Wd.place(to)), Lo(full), new, old, ft), (e, (p, u)))), (limits(y, lq, max, oks, hp, lim, from, to, top, full, end, next, Lo(Gc.Wd.place(to)), u, li), mm)), fl), rm)

# The checkpoint with the low halves
# ----------------------------------

def link(+v: Mm.Buffers, +two: Nat, +i: U32, +a: Nat, h: S.Link.is(v, two, i, S.Bytes(a))) -> S.Link.is(v, two, i, S.Bytes(Lo(a))):
  %Equal.sym(U32, S.Bytes(Lo(a)), S.Bytes(a), same(a)) : S.Link.is(v, two, i, _)
  h

def regs(+y: Rt.Layout, +two: Nat, h: Ss.Here, +v: Mm.Buffers, +m: List<&2, Nt.Wd>, +b: Nat, c: N.Check.regs(y, two, h, v, m, b)) -> N.Check.regs(y, two, Low.here(h), v, m, b):
  match h c:
    case Ss.Here{+k, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}, +g, +new, +old} Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, Tuple{h5, Tuple{h6, Tuple{h7, Tuple{h8, h9}}}}}}}}:
      (h1, (h2, (h3, (h4, (h5, (link(v, two, U32.add(G.At.back(), 3), Gc.Wd.place(to), h6), (h7, (link(v, two, U32.add(G.At.back(), 5), full, h8), h9))))))))

def all(h: Ss.Here, +zs: Gc.Tree, +ws: List<&2, Nt.Wd>, a: Ss.Here.all(h, zs, ws)) -> Ss.Here.all(Low.here(h), zs, ws):
  match h a:
    case Ss.Here{_, _, _, _, _} z:
      z

# LEMMA
def kept(+q: Ss.Fix, +n: Lr.Nums, +y: Rt.Layout, +two: Nat, +m: List<&2, Nt.Wd>, +v: Mm.Buffers, +c: Ss.Call, +b: Nat, +h: Ss.Here, +a: Nat, +fw: U32, +ws: List<&2, Nt.Wd>, k: E.Kept(q, n, y, two, m, v, c, b, h, a, fw, ws)) -> E.Kept(q, n, y, two, m, v, c, b, Low.here(h), a, fw, ws):
  match k:
    case (k1, (k2, (k3, (k4, (k5, (t, (l, (g, r)))))))):
      (k1, (k2, (k3, (k4, (k5, (tight(q, h, t), (all(h, Ss.Call.trees(c), ws, l), (g, regs(y, two, h, v, m, b, r)))))))))

def sure(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +b: Nat, h: Ss.Here, +a: Nat, +ws: List<&2, Nt.Wd>, s: E.Sure(y, m, b, h, a, ws)) -> E.Sure(y, m, b, Low.here(h), a, ws):
  match h s:
    case Ss.Here{_, Gc.Regs{_, _, _, _, _, _, _, _}, _, _, _} z:
      z
