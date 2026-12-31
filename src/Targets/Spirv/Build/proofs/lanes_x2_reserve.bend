# X2: the pages that stay free
# ============================
#
# With many lanes the host may give pages that the program did not ask for: the first lane asks for them at the end of a dispatch (Owner.end of ../../Machine/group.bend), and the driver may give more than that. When the program has counted what it
# wants and has not asked yet, it asks for too much then, and an open driver refuses. Such a gift comes at most one time without a checkpoint. The program then asks for 16 pages (grow of the layout), and Grow.put of ../../Code/impl.bend compares the
# new total with what it wants: so no run ends for that when 16 pages are free above what the program wants. LAW room: Spirv.need has them, for the pages of the collector are 63 fewer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/run_memory.bend as Rm
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../../Compiler/proofs/arith.bend as Ar
import ../../../../Compiler/proofs/big.bend as Bg
import ../../../../Compiler/proofs/memory.bend as Me
import ../../../../Compiler/proofs/answers.bend as An
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Session/impl.bend as Sn
import ../../proofs/layout_proof.bend as Lyt
import ../../Model/impl.bend as Sv
import ../../Link/proofs/boot.bend as Bt
import ../../tuning.bend as Tune
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../shared/proofs/word.bend as Wp
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N

# The constants
# -------------

# the constant of Need.words with 16 pages of 8192 words more
def Fixed() -> Nat:
  U32.to_nat(1182072)

def Rest() -> Nat:
  3126144n

def third() -> {Bg.Drop(U32.to_nat(163940), Nms.n8372224()) == Rest() : Nat}:
  {==}

def counted() -> Li.Le(Nat.mul(Nms.n32(), U32.to_nat(426596)), Nms.n16777216()):
  Bg.all(U32.to_nat(131328), U32.to_nat(131328), U32.to_nat(163940), Nms.n16777216(), Nms.n12574720(), Nms.n8372224(), Rest(), U32.to_nat(426596), Bg.first(), Bg.second(), third(), {==}, {==}, {==},
    Bg.sum.one(131328, 295268, 426596, Nat.add(U32.to_nat(131328), U32.to_nat(163940)), Bg.sum.one(131328, 163940, 295268, U32.to_nat(163940), {==}, {==}, {==}), {==}, {==}))

def enough() -> Li.Le(Nat.mul(8n, Nat.add(Nms.n24(), Nat.add(Nat.mul(2n, U32.to_nat(262144)), Fixed()))), Nms.n16777216()):
  Bg.under(24, 262144, 1182072, 426596, Nms.n24(), Nms.n16777216(), {==}, {==}, counted(), Bg.sum.le(24, 262144, 1182072, Bg.Times32(426596), Nms.n24(), {==}, {==}, {==}, {==}, {==}, {==}))

# What a book needs
# -----------------
#
# As need.le, need and book.need of ../../../../Compiler/proofs/memory.bend, with the larger constant

def need.le(+W: Nat, +R: Nat, +S: Nat, +L: Nat, +I: Nat, +max: Nat, hW: Li.Le(Nat.mul(2n, W), Nat.add(Nms.n16(), Nat.mul(5n, L))), hR: Li.Le(R, Nat.add(Nat.add(U32.to_nat(262144), Nat.mul(4n, S)), I)), hI: Li.Le(Nat.mul(8n, I), L),
  hY: Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(S, L)), Nms.n16777216()), Nat.mul(Nms.n65536(), max))) -> Li.Le(Nat.add(Nat.mul(3n, W), Nat.add(Nat.mul(2n, R), Fixed())), Nat.mul(max, Nt.Page.words())):
  Ar.enough(W, R, S, L, I, Nms.n16777216(), U32.to_nat(262144), Fixed(), Nat.mul(Nms.n65536(), max), Nat.mul(max, Nt.Page.words()), hW, hR, hI, enough(), hY, Me.pages.words(max, Nms.n65536(), Nt.Page.words(), Me.page()))

def need(+p: Fs.Prog, +i: An.Bytes(), +us: List<&2, An.Bytes()>, +k: Nat, +B: Nat, +S: Nat, +L: Nat, +max: Nat, hw: Li.Le(Fs.Flow.words(k, p, i, us), 8n+B), hb: Li.Le(Nat.mul(2n, B), Nat.mul(5n, L)),
  hr: Li.Le(Fs.Blocks.room(Fs.Prog.blocks(p)), Nat.add(U32.to_nat(262144), Nat.mul(4n, S))), hi: An.Few(Con{i, us}, L), big: Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(S, L)), Nms.n16777216()), Nat.mul(Nms.n65536(), max))) ->
  Li.Le(Ss.Need.words(Fs.Flow.words(k, p, i, us), Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), Fixed()), Nat.mul(max, Nt.Page.words())):
  +W = Fs.Flow.words(k, p, i, us)
  +I = Fs.Inputs.room(Con{i, us})
  %Me.need.is(W, Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), Fixed()) : Li.Le(_, Nat.mul(max, Nt.Page.words()))
  need.le(W, Nat.max(Fs.Prog.room(p, i, us), U32.to_nat(262144)), S, L, I, max, Me.words.few(W, B, L, hw, hb), Me.joined.le(p, i, us, U32.to_nat(262144), Nat.mul(4n, S), hr), hi, big)

def book.need(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +hs.ok: Pr.Homes.are_ok(~limits, n, ds, hs), +i: An.Bytes(), +us: List<&2, An.Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  +g: {Sn.Session.gives.of(Some{ds}, ns, i, us) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, +L: Nat, +e: {Sn.Session.largest.of(Some{ds}, ns, i, us) == L : Nat}, hi: An.Few(Con{i, us}, L), +k: Nat, +max: Nat,
  big: Li.Le(Nat.add(Nat.mul(Nms.n64(), Nat.add(Pg.Form.size.defs(ds), L)), Nms.n16777216()), Nat.mul(Nms.n65536(), max)),
  h: Sigma<Nat, j => {Nat.is_le(Fs.Flow.words(k, Pr.Book.prog(~limits, n, ds, hs), i, us), 8n+Nu.Book.words(j, ds, i, us)) == True{} : Bool}>) ->
  Li.Le(Ss.Need.words(Fs.Flow.words(k, Pr.Book.prog(~limits, n, ds, hs), i, us), Nat.max(Fs.Prog.room(Pr.Book.prog(~limits, n, ds, hs), i, us), U32.to_nat(262144)), Fixed()), Nat.mul(max, Nt.Page.words())):
  (+j, hw) = h
  +p = Pr.Book.prog(~limits, n, ds, hs)
  +B = Nu.Book.words(j, ds, i, us)
  need(p, i, us, k, B, Pg.Form.size.defs(ds), L, max, Me.le.of(Fs.Flow.words(k, p, i, us), 8n+B, hw),
    (%e : Li.Le(Nat.mul(2n, B), Nat.mul(5n, _)); Me.le.of(Nat.mul(2n, B), Nat.mul(5n, Sn.Session.largest.of(Some{ds}, ns, i, us)), Nu.session.memory(ds, i, us, ns, tr, g, j)) : Li.Le(Nat.mul(2n, B), Nat.mul(5n, L))),
    Me.le.of(Fs.Blocks.room(Fs.Prog.blocks(p)), Nat.add(U32.to_nat(262144), Nat.mul(4n, Pg.Form.size.defs(ds))), Pr.prog.room(~limits, n, ds, hs, hs.ok)), hi, big)

# The limit with the reserve
# --------------------------

def fixed.le() -> Gc.Le(Nat.add(Nms.n178(), Nat.add(U32.to_nat(1050000), U32.to_nat(131072))), Fixed()):
  +a = Rm.sum.le(178, 1181072, 1182072, Nms.n178(), {==}, {==}, {==})
  (%Equal.sym(Nat, Nat.add(U32.to_nat(1050000), U32.to_nat(131072)), U32.to_nat(1181072), Bg.sum.one(1050000, 131072, 1181072, U32.to_nat(131072), {==}, {==}, {==})) : Gc.Le(Nat.add(Nms.n178(), _), Fixed()); a)

# so many words of a memory stay free: 16 pages
def Free() -> Nat:
  U32.to_nat(131072)

def free.is() -> {Nat.mul(16n, Nt.Page.words()) == Free() : Nat}:
  {==}

# the limit q leaves 16 pages of the most that there are
def Leaves(q: Gc.Lim, +max: Nat) -> Data:
  match q:
    case Gc.Lim.none{}:
      Unit
    case Gc.Lim.most{+l, +m}:
      Gc.Le(Nat.add(Gc.Need.words(Tune.layout(), l, m), Nat.mul(16n, Nt.Page.words())), Nat.mul(max, Nt.Page.words()))

def leaves.of(+y: Rt.Layout, +w: Nat, +r: Nat, +a: Nat, +f: Nat, +k: Nat, +z: Nat, big: Gc.Le(Ss.Need.words(w, r, k), z), few: Gc.Le(Gc.Need.fixed(y), a), le: Gc.Le(Nat.add(Nms.n178(), Nat.add(a, f)), k)) -> Gc.Le(Nat.add(Gc.Need.words(y, Nat.add(Nms.n36(), w), Nat.add(Nms.n35(), r)), f), z):
  L.lin([w, r, k, z, Gc.Need.fixed(y), a, f],
    L.P{L.P{L.P{L.P{L.C{Nms.n36()}, L.V{0n}}, L.P{L.P{L.C{Nms.n36()}, L.V{0n}}, L.P{L.P{L.C{Nms.n36()}, L.V{0n}}, L.C{0n}}}}, L.P{L.P{L.P{L.C{Nms.n35()}, L.V{1n}}, L.P{L.P{L.C{Nms.n35()}, L.V{1n}}, L.C{0n}}}, L.V{4n}}}, L.V{6n}}, L.V{3n},
    [L.F{L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.V{2n}}}, L.V{3n}}, L.F{L.V{4n}, L.V{5n}}, L.F{L.P{L.C{Nms.n178()}, L.P{L.V{5n}, L.V{6n}}}, L.V{2n}}], (big, (few, (le, Unit{}))), {==})

# LAW room: what a run needs, with the larger constant, leaves the reserve
def room(+w: Nat, +r: Nat, +max: Nat, big: Gc.Le(Ss.Need.words(w, r, Fixed()), Nat.mul(max, Nt.Page.words()))) -> Leaves(Rm.Bounds(w, r), max):
  leaves.of(Tune.layout(), w, r, U32.to_nat(1050000), Nat.mul(16n, Nt.Page.words()), Fixed(), Nat.mul(max, Nt.Page.words()), big, Lm.Memory.bound(Lyt.memory(Unit{})), fixed.le())

# The host
# --------

def grown.at(+k: Nat, +l: U32, +q0: U32, +q1: U32, +n: U32, +most: U32, +le01: Li.Le(U32.to_nat(q0), U32.to_nat(q1)), +hm: {U32.is_le(q1, most) == True{} : Bool}, +few: Li.Le(U32.to_nat(l), Nat.add(U32.to_nat(q0), 16n)), +free: Li.Le(Nat.add(U32.to_nat(l), 16n), U32.to_nat(most)),
  +l1: Li.Le(1n+U32.to_nat(q1), U32.to_nat(l)), +es: {Nat.add(U32.to_nat(q0), U32.to_nat(n)) == U32.to_nat(l) : Nat}) -> {U32.is_le(l, Sv.Spirv.grown(Some{k}, q1, n, most)) == True{} : Bool}:
  +g = {Sv.Spirv.grown(Some{k}, q1, n, most) : U32}
  +few2 = {(%Equal.sym(Nat, Nat.add(U32.to_nat(q0), U32.to_nat(n)), U32.to_nat(l), es) : Li.Le(_, Nat.add(U32.to_nat(q0), 16n)); few) : Li.Le(Nat.add(U32.to_nat(q0), U32.to_nat(n)), Nat.add(U32.to_nat(q0), 16n))}
  +tot = {L.lin([U32.to_nat(q0), U32.to_nat(q1), U32.to_nat(n), U32.to_nat(l), U32.to_nat(most)], L.P{L.V{1n}, L.V{2n}}, L.V{4n}, [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{3n}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.P{L.V{0n}, L.C{16n}}}, L.F{L.P{L.V{3n}, L.C{16n}}, L.V{4n}}], (l1, (few2, (free, Unit{}))), {==})
    : Li.Le(Nat.add(U32.to_nat(q1), U32.to_nat(n)), U32.to_nat(most))}
  +fit = {N.fits.le(Nms.n32(), Nat.add(U32.to_nat(q1), U32.to_nat(n)), U32.to_nat(most), tot, Na.to.fits(most)) : {N.fits(Nms.n32(), Nat.add(U32.to_nat(q1), U32.to_nat(n))) == True{} : Bool}}
  +a = {Q.le.nat(U32.add(q1, n), g, Oi.u32.lt_not_le(g, U32.add(q1, n), Bt.grown.ok(k, q1, n, most, hm, tot))) : Li.Le(U32.to_nat(U32.add(q1, n)), U32.to_nat(g))}
  +b = {(%Bt.u32.add.to(q1, n, fit) : Li.Le(_, U32.to_nat(g)); a) : Li.Le(Nat.add(U32.to_nat(q1), U32.to_nat(n)), U32.to_nat(g))}
  +c = {(%es : Li.Le(_, Nat.add(U32.to_nat(q1), U32.to_nat(n))); L.lin([U32.to_nat(q0), U32.to_nat(q1), U32.to_nat(n)], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{1n}}], (le01, Unit{}), {==})) : Li.Le(U32.to_nat(l), Nat.add(U32.to_nat(q1), U32.to_nat(n)))}
  Bt.u32.le.of.nat(l, g, K.le.trans(U32.to_nat(l), Nat.add(U32.to_nat(q1), U32.to_nat(n)), U32.to_nat(g), c, b))

def grows.more(+k: Nat, +l: U32, +q0: U32, +q1: U32, +most: U32, +le01: Li.Le(U32.to_nat(q0), U32.to_nat(q1)), +hm: {U32.is_le(q1, most) == True{} : Bool}, +few: Li.Le(U32.to_nat(l), Nat.add(U32.to_nat(q0), 16n)), +free: Li.Le(Nat.add(U32.to_nat(l), 16n), U32.to_nat(most)), +lt: {U32.is_lt(q1, l) == True{} : Bool}) -> {U32.is_le(l, Sv.Spirv.grown(Some{k}, q1, U32.sub(l, q0), most)) == True{} : Bool}:
  +n = {U32.sub(l, q0) : U32}
  +l1 = {K.lt.le(U32.to_nat(q1), U32.to_nat(l), Q.lt.nat(q1, l, lt)) : Li.Le(1n+U32.to_nat(q1), U32.to_nat(l))}
  +l0 = {K.le.trans(U32.to_nat(q0), U32.to_nat(q1), U32.to_nat(l), le01, K.le.trans(U32.to_nat(q1), 1n+U32.to_nat(q1), U32.to_nat(l), K.le.succ(U32.to_nat(q1), U32.to_nat(q1), K.le.refl(U32.to_nat(q1))), l1)) : Li.Le(U32.to_nat(q0), U32.to_nat(l))}
  +en = {Wp.u32.sub.to_nat(l, q0, Bt.u32.le.of.nat(q0, l, l0)) : {U32.to_nat(n) == Nat.sub(U32.to_nat(l), U32.to_nat(q0)) : Nat}}
  grown.at(k, l, q0, q1, n, most, le01, hm, few, free, l1, (%Equal.sym(Nat, U32.to_nat(n), Nat.sub(U32.to_nat(l), U32.to_nat(q0)), en) : {Nat.add(U32.to_nat(q0), _) == U32.to_nat(l) : Nat}; K.le.sub(U32.to_nat(q0), U32.to_nat(l), l0)))

def grows.if(b: Bool, +k: Nat, +l: U32, +q0: U32, +q1: U32, +most: U32, +le01: Li.Le(U32.to_nat(q0), U32.to_nat(q1)), +hm: {U32.is_le(q1, most) == True{} : Bool}, +few: Li.Le(U32.to_nat(l), Nat.add(U32.to_nat(q0), 16n)), +free: Li.Le(Nat.add(U32.to_nat(l), 16n), U32.to_nat(most)), +e: {U32.is_lt(q1, l) == b : Bool}) -> {U32.is_le(l, Sv.Spirv.grown(Some{k}, q1, U32.sub(l, q0), most)) == True{} : Bool}:
  match b:
    case True{}:
      grows.more(k, l, q0, q1, most, le01, hm, few, free, e)
    case False{}:
      +g = {Sv.Spirv.grown(Some{k}, q1, U32.sub(l, q0), most) : U32}
      Bt.u32.le.of.nat(l, g, K.le.trans(U32.to_nat(l), U32.to_nat(q1), U32.to_nat(g), Q.le.nat(l, q1, Oi.u32.lt_not_le(q1, l, e)), Q.le.nat(q1, g, Bt.grown.ge.old(Some{k}, q1, U32.sub(l, q0), most, hm))))

# LAW grows: the program wants l pages in all, at most 16 more than the number q0 that it counted, and 16 pages are free above l. When it asks, there are q1 pages, as many as it counted or more: whatever came unasked, and however often. A driver that
# does not refuse then gives a memory of at least l pages. (When q0 is more than l the difference wraps: then there are enough pages already)
def grows(+k: Nat, +l: U32, +q0: U32, +q1: U32, +most: U32, +le01: Li.Le(U32.to_nat(q0), U32.to_nat(q1)), +hm: {U32.is_le(q1, most) == True{} : Bool}, +few: Li.Le(U32.to_nat(l), Nat.add(U32.to_nat(q0), 16n)), +free: Li.Le(Nat.add(U32.to_nat(l), 16n), U32.to_nat(most))) -> {U32.is_le(l, Sv.Spirv.grown(Some{k}, q1, U32.sub(l, q0), most)) == True{} : Bool}:
  grows.if(U32.is_lt(q1, l), k, l, q0, q1, most, le01, hm, few, free, {==})
