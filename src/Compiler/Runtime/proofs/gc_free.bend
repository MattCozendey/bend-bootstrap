# collector: the words past all cells
# ===================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_write.bend as Wr
import ./gc_cells.bend as Ce
import ./gc_new.bend as Nw
import ./gc_fits.bend as Ft
import ../../../Shared/proofs/nums.bend as Nu

# The memory of an engine
# -----------------------

# The words of the largest memory of g are written out each time: an abbreviation
# would have Bend unfold it, and count them

def cap(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, +g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) -> Ft.Cap(Sp.Pages.most(), Nat.mul(Hp.Eng.max(g), Nt.Page.words())):
  ((_, (_, (_, (_, m)))), _) = live
  Ft.cap.of(Sp.Pages.most(), Hp.Eng.max(g), Ft.upto.le(Hp.Eng.max(g), Sp.Pages.most(), m))

def end.cap(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, +r: Sp.Regs, +g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) -> Sp.Le(Sp.Regs.end(r), Nat.mul(Hp.Eng.max(g), Nt.Page.words())):
  ((_, (_, (e, (p, _)))), _) = live
  %Equal.sym(Nat, Sp.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), e) : Sp.Le(_, Nat.mul(Hp.Eng.max(g), Nt.Page.words()))
  L.le.mul(Hp.Eng.pages(g), Hp.Eng.max(g), Nt.Page.words(), p)

# a sum has 32 bits when it is at most two addresses and the most room
def near.live(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, +g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Hp.Live(y, q, max, r, g, new, old), +n: Nat,
  h: Sp.Le(n, Nat.add(U32.to_nat(Sp.Ask.most()), Nat.add(Nat.mul(Hp.Eng.max(g), Nt.Page.words()), Nat.mul(Hp.Eng.max(g), Nt.Page.words()))))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Ft.near(n, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), cap(y, q, max, r, g, new, old, live), h)

# The address
# -----------

def pick.run(b: Bool, +x: Nat, +z: Nat) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.adr{x}}, Some{Nt.Wd.adr{z}}) == Some{Nt.Wd.adr{Bool.pick(Nat, b, x, z)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def free.run(+y: Rt.Layout, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>, h: {Nt.Nat.fits(Nat.add(Rt.Layout.spare(y), Sp.Regs.hp(r))) == True{} : Bool}) ->
  {Nt.State.exp(Hp.State.of(m, r, g), Rt.Exp.free(y), ls) == Some{Nt.Wd.adr{Hp.Regs.free(y, r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Sp.Regs{+hp, +lim, _, _, +top, _, _, _}:
      +s = Nat.add(Rt.Layout.spare(y), hp)
      %Equal.sym(Bool, Nt.Nat.fits(s), True{}, h) :
        {Nt.Exp.if.run(Some{Nat.is_eq(lim, Rt.Layout.lim(y))}, Some{Nt.Wd.adr{top}}, Nt.Op.fit(_, Nt.Wd.adr{s})) == Some{Nt.Wd.adr{Bool.pick(Nat, Nat.is_eq(lim, Rt.Layout.lim(y)), top, s)}} : Maybe<&2, Nt.Wd>}
      pick.run(Nat.is_eq(lim, Rt.Layout.lim(y)), top, s)

# Sums are compared in facts of their own, for any numbers: lin on a large number
# would have Bend count up to it
def free.sum(+spare: Nat, +hp: Nat, +lim: Nat, +end: Nat, +cap: Nat, +ask: Nat, +a: Sp.Le(hp, Nat.add(spare, lim)), +b: Sp.Le(Nat.add(spare, lim), end), +c: Sp.Le(end, cap)) ->
  Sp.Le(Nat.add(spare, hp), Nat.add(ask, Nat.add(cap, cap))):
  L.lin([spare, hp, lim, end, cap, ask], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{5n}, L.P{L.V{4n}, L.V{4n}}},
    [L.F{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}, L.F{L.V{3n}, L.V{4n}}], (a, (b, (b, (c, (c, Unit{}))))), {==})

def Hp.free(y, fine, q, max, m, r, g, new, old, live, ls):
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  free.run(y, m, r, g, ls, near.live(y, q, max, r, g, new, old, live, Nat.add(Rt.Layout.spare(y), Sp.Regs.hp(r)),
    free.sum(Rt.Layout.spare(y), Sp.Regs.hp(r), Hp.Regs.lim(r), Sp.Regs.end(r), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), U32.to_nat(Sp.Ask.most()), Nw.hp.most(y, fine, r, new, old, fit),
      L.snd(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Ce.end.of(y, fine, r, new, old, fit)), end.cap(y, q, max, r, g, new, old, live))))

# No cell from there on
# ---------------------

def Regs.top(r: Sp.Regs) -> Nat:
  match r:
    case Sp.Regs{_, _, _, _, top, _, _, _}:
      top

def free.of(+y: Rt.Layout, r: Sp.Regs, -small: Bool, e: {Hp.Regs.is_small(y, r) == small : Bool}) ->
  {Hp.Regs.free(y, r) == Bool.pick(Nat, small, Regs.top(r), Nat.add(Rt.Layout.spare(y), Sp.Regs.hp(r))) : Nat}:
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      Equal.cong(Bool, Nat, b => Bool.pick(Nat, b, top, Nat.add(Rt.Layout.spare(y), hp)), Hp.Regs.is_small(y, Sp.Regs{hp, lim, from, to, top, full, end, next}), small, e)

def free.past(+y: Rt.Layout, +r: Sp.Regs, -small: Bool, +a: Nat, e: {Hp.Regs.is_small(y, r) == small : Bool}, h: Sp.Le(Hp.Regs.free(y, r), a)) ->
  Sp.Le(Bool.pick(Nat, small, Regs.top(r), Nat.add(Rt.Layout.spare(y), Sp.Regs.hp(r))), a):
  %free.of(y, r, small, e) : Sp.Le(_, a)
  h

def free.apart(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +fit: Sp.Regs.fit(y, r, new, old), +a: Nat, +n: Nat, +past: Sp.Le(Hp.Regs.free(y, r), a)) ->
  Sp.And(Sp.Le(Sp.Regs.hp(r), a), Sp.And(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n))):
  match r fit:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{in}:
      (_, (fn, (le, (+fo, _)))) = in
      +rs = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +p = free.past(y, rs, True{}, a, Wr.small.yes(y, rs, new, old, in), past)
      +h = K.le.trans(hp, Rt.Layout.old(y), a, le, K.le.trans(Rt.Layout.old(y), top, a, Wr.old.le(from, to, old, Rt.Layout.old(y), top, fo), p))
      (h, (Hp.apart.above(new, Rt.Layout.start(y), hp, fn, a, n, h), Wr.old.above(from, to, old, Rt.Layout.old(y), top, fo, a, n, p)))
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{in}:
      (_, (e, (fo, _))) = in
      +rs = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +h = K.le.trans(hp, Nat.add(Rt.Layout.spare(y), hp), a, L.le.up(Rt.Layout.spare(y), hp), free.past(y, rs, False{}, a, Wr.small.no(y, fine, rs, new, old, in), past))
      (h, ((%Equal.sym(List<&2, Sp.Spot>, new, Nil{}, e) : Hp.Spots.apart(_, a, n); Unit{} : Hp.Spots.apart(new, a, n)), Wr.old.above(from, to, old, Rt.Layout.old(y), hp, fo, a, n, h)))

def Hp.apart.free(y, fine, r, new, old, fit, a, n, past):
  +ap = free.apart(y, fine, r, new, old, fit, a, n, past)
  (K.le.trans(4n, Sp.Regs.hp(r), a, Ce.low.of(y, fine, r, new, old, fit), L.fst(Sp.Le(Sp.Regs.hp(r), a), Sp.And(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n)), ap)),
    L.snd(Sp.Le(Sp.Regs.hp(r), a), Sp.And(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n)), ap))

# The memory reaches it
# ---------------------

def half.le(n: Nat) -> Sp.Le(Nat.add(Nt.Nat.half(n), Nt.Nat.half(n)), n):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+p):
      %Equal.sym(Nat, Nat.add(Nt.Nat.half(p), 1n+Nt.Nat.half(p)), 1n+Nat.add(Nt.Nat.half(p), Nt.Nat.half(p)), K.add.succ(Nt.Nat.half(p), Nt.Nat.half(p))) : Sp.Le(1n+_, 2n+p)
      half.le(p)

# h: half of 40 + l
def free.bound(+l: Nat, +k: Nat, +old: Nat, +spare: Nat, +slack: Nat, +nursery: Nat, +grow: Nat, +h: Nat, +full: Nat, +lim: Nat, +top: Nat, +hp: Nat, +cap: Nat,
  +a: Sp.Le(full, Nat.add(old, Nat.add(Nat.add(Nu.n40(), l), Nat.add(h, slack)))), +b: Sp.Le(top, Nat.add(k, full)), +c: Sp.Le(lim, Nat.add(k, full)), +d: Sp.Le(hp, Nat.add(spare, lim)), +e: Sp.Le(Nat.add(h, h), Nat.add(Nu.n40(), l)),
  +f: Sp.Le(Nat.add(Nat.mul(3n, l), Nat.add(Nat.mul(2n, k), Nat.add(old, Nat.add(Nat.mul(2n, Nat.add(slack, Nat.add(nursery, spare))), Nat.add(Nu.n240(), grow))))), cap)) ->
  Sp.And(Sp.Le(Nat.add(grow, Nat.add(l, top)), cap), Sp.Le(Nat.add(grow, Nat.add(l, Nat.add(spare, hp))), cap)):
  +env = {[l, k, old, spare, slack, nursery, grow, h, full, lim, top, hp, cap] : List<&2, Nat>}
  +z = {L.C{0n} : L.E}
  +three = {L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, z}}} : L.E}
  +two = {L.P{L.V{1n}, L.P{L.V{1n}, z}} : L.E}
  +x = {L.P{L.V{4n}, L.P{L.V{5n}, L.V{3n}}} : L.E}
  +need = {L.P{three, L.P{two, L.P{L.V{2n}, L.P{L.P{x, L.P{x, z}}, L.P{L.C{Nu.n240()}, L.V{6n}}}}}} : L.E}
  +fa = {L.F{L.V{8n}, L.P{L.V{2n}, L.P{L.P{L.C{Nu.n40()}, L.V{0n}}, L.P{L.V{7n}, L.V{4n}}}}} : L.F}
  +fb = {L.F{L.V{10n}, L.P{L.V{1n}, L.V{8n}}} : L.F}
  +fc = {L.F{L.V{9n}, L.P{L.V{1n}, L.V{8n}}} : L.F}
  +fd = {L.F{L.V{11n}, L.P{L.V{3n}, L.V{9n}}} : L.F}
  +fe = {L.F{L.P{L.V{7n}, L.V{7n}}, L.P{L.C{Nu.n40()}, L.V{0n}}} : L.F}
  +ff = {L.F{need, L.V{12n}} : L.F}
  (L.lin(env, L.P{L.V{6n}, L.P{L.V{0n}, L.V{10n}}}, L.V{12n}, [fa, fb, fe, ff], (a, (b, (e, (f, Unit{})))), {==}),
    L.lin(env, L.P{L.V{6n}, L.P{L.V{0n}, L.P{L.V{3n}, L.V{11n}}}}, L.V{12n}, [fa, fc, fd, fe, ff], (a, (c, (d, (e, (f, Unit{}))))), {==}))

def pick.le(b: Bool, -x: Nat, -z: Nat, -g: Nat, -l: Nat, -cap: Nat, h: Sp.And(Sp.Le(Nat.add(g, Nat.add(l, x)), cap), Sp.Le(Nat.add(g, Nat.add(l, z)), cap))) -> Sp.Le(Nat.add(g, Nat.add(l, Bool.pick(Nat, b, x, z))), cap):
  match b h:
    case True{} Tuple{p, _}:
      p
    case False{} Tuple{_, q}:
      q

# The old space may end past Reg.full, at an address a, when the memory for a full
# collection is there. An output of l words, more or less than are below a, fits then
def Again.sum(+n: Nat, +s: Nat) -> L.E:
  +x = {L.P{L.V{n}, L.V{s}} : L.E}
  L.P{L.P{x, L.P{x, L.C{0n}}}, L.C{Nu.n126()}}

def late.few(+l: Nat, +a: Nat, +old: Nat, +nur: Nat, +spare: Nat, +grow: Nat, +end: Nat, +cap: Nat, +ready: Sp.Le(Nat.add(Nat.add(a, a), Nat.add(Nat.mul(2n, Nat.add(nur, spare)), Nu.n126())), Nat.add(old, end)), +he: Sp.Le(end, cap), +turn: Sp.Le(grow, Nat.mul(2n, nur)),
  +few: Sp.Le(Nat.add(l, old), a)) -> Sp.Le(Nat.add(grow, Nat.add(l, Nat.add(Nat.mul(2n, spare), a))), cap):
  L.lin([l, a, old, nur, spare, grow, end, cap], L.P{L.V{5n}, L.P{L.V{0n}, L.P{L.P{L.V{4n}, L.P{L.V{4n}, L.C{0n}}}, L.V{1n}}}}, L.V{7n},
    [L.F{L.P{L.P{L.V{1n}, L.V{1n}}, Again.sum(3n, 4n)}, L.P{L.V{2n}, L.V{6n}}}, L.F{L.V{6n}, L.V{7n}}, L.F{L.V{5n}, L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{1n}}], (ready, (he, (turn, (few, Unit{})))), {==})

def late.many(+l: Nat, +k: Nat, +a: Nat, +old: Nat, +spare: Nat, +slack: Nat, +nur: Nat, +grow: Nat, +cap: Nat, +need: Sp.Le(Nat.add(Nat.mul(3n, l), Nat.add(Nat.mul(2n, k), Nat.add(old, Nat.add(Nat.mul(2n, Nat.add(slack, Nat.add(nur, spare))), Nat.add(Nu.n240(), grow))))), cap),
  +many: Sp.Le(a, Nat.add(l, old))) -> Sp.Le(Nat.add(grow, Nat.add(l, Nat.add(Nat.mul(2n, spare), a))), cap):
  +z = {L.C{0n} : L.E}
  +x = {L.P{L.V{5n}, L.P{L.V{6n}, L.V{4n}}} : L.E}
  L.lin([l, k, a, old, spare, slack, nur, grow, cap], L.P{L.V{7n}, L.P{L.V{0n}, L.P{L.P{L.V{4n}, L.P{L.V{4n}, z}}, L.V{2n}}}}, L.V{8n},
    [L.F{L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, z}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, z}}, L.P{L.V{3n}, L.P{L.P{x, L.P{x, z}}, L.P{L.C{Nu.n240()}, L.V{7n}}}}}}, L.V{8n}}, L.F{L.V{2n}, L.P{L.V{0n}, L.V{3n}}}], (need, (many, Unit{})), {==})

def late.le(+l: Nat, +k: Nat, +a: Nat, +old: Nat, +spare: Nat, +slack: Nat, +nur: Nat, +grow: Nat, +end: Nat, +cap: Nat, +ready: Sp.Le(Nat.add(Nat.add(a, a), Nat.add(Nat.mul(2n, Nat.add(nur, spare)), Nu.n126())), Nat.add(old, end)), +he: Sp.Le(end, cap), +turn: Sp.Le(grow, Nat.mul(2n, nur)),
  +need: Sp.Le(Nat.add(Nat.mul(3n, l), Nat.add(Nat.mul(2n, k), Nat.add(old, Nat.add(Nat.mul(2n, Nat.add(slack, Nat.add(nur, spare))), Nat.add(Nu.n240(), grow))))), cap), o: Sp.Alt(Sp.Le(Nat.add(l, old), a), Sp.Le(1n+a, Nat.add(l, old)))) ->
  Sp.Le(Nat.add(grow, Nat.add(l, Nat.add(Nat.mul(2n, spare), a))), cap):
  match o:
    case Inl{few}:
      late.few(l, a, old, nur, spare, grow, end, cap, ready, he, turn, few)
    case Inr{many}:
      late.many(l, k, a, old, spare, slack, nur, grow, cap, need, K.le.trans(a, 1n+a, Nat.add(l, old), K.le.succ(a, a, K.le.refl(a)), many))

# the two addresses of an output: the end of the old space, or past a room
def late.top(+l: Nat, +a: Nat, +spare: Nat, +grow: Nat, +cap: Nat, +h: Sp.Le(Nat.add(grow, Nat.add(l, Nat.add(Nat.mul(2n, spare), a))), cap)) -> Sp.Le(Nat.add(grow, Nat.add(l, a)), cap):
  L.lin([l, a, spare, grow, cap], L.P{L.V{3n}, L.P{L.V{0n}, L.V{1n}}}, L.V{4n}, [L.F{L.P{L.V{3n}, L.P{L.V{0n}, L.P{L.P{L.V{2n}, L.P{L.V{2n}, L.C{0n}}}, L.V{1n}}}}, L.V{4n}}], (h, Unit{}), {==})

def late.hp(+l: Nat, +a: Nat, +hp: Nat, +spare: Nat, +grow: Nat, +cap: Nat, +h: Sp.Le(Nat.add(grow, Nat.add(l, Nat.add(Nat.mul(2n, spare), a))), cap), +d: Sp.Le(hp, Nat.add(spare, a))) -> Sp.Le(Nat.add(grow, Nat.add(l, Nat.add(spare, hp))), cap):
  L.lin([l, a, hp, spare, grow, cap], L.P{L.V{4n}, L.P{L.V{0n}, L.P{L.V{3n}, L.V{2n}}}}, L.V{5n}, [L.F{L.P{L.V{4n}, L.P{L.V{0n}, L.P{L.P{L.V{3n}, L.P{L.V{3n}, L.C{0n}}}, L.V{1n}}}}, L.V{5n}}, L.F{L.V{2n}, L.P{L.V{3n}, L.V{1n}}}], (h, (d, Unit{})), {==})

def fine.turn(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.mul(2n, Rt.Layout.nursery(y))):
  (_, (_, (_, (_, (_, (_, (_, (_, (h, _))))))))) = fine
  h

def Hp.free.le(y, fine, l, k, max, r, g, new, old, live):
  match r live:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Tuple{Tuple{_, Tuple{fit, _}}, Tuple{Tuple{Tuple{_, need}, Tuple{a, Inl{Tuple{b, c}}}}, e}}:
      %e : Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(l, Hp.Regs.free(y, Sp.Regs{hp, lim, from, to, top, full, end, next}))), Nat.mul(_, Nt.Page.words()))
      pick.le(Nat.is_eq(lim, Rt.Layout.lim(y)), top, Nat.add(Rt.Layout.spare(y), hp), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), l, Nat.mul(Hp.Eng.max(g), Nt.Page.words()),
        free.bound(l, k, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(Nu.n40(), l)), full, lim, top, hp, Nat.mul(Hp.Eng.max(g), Nt.Page.words()),
          a, b, c, Nw.hp.most(y, fine, Sp.Regs{hp, lim, from, to, top, full, end, next}, new, old, fit), half.le(Nat.add(Nu.n40(), l)), need))
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Tuple{Tuple{_, Tuple{fit, Tuple{pg, Tuple{le, _}}}}, Tuple{Tuple{Tuple{_, need}, Tuple{_, Inr{Tuple{b, c}}}}, e}}:
      +old1 = Rt.Layout.old(y)
      +spare = Rt.Layout.spare(y)
      +slack = Rt.Layout.slack(y)
      +nur = Rt.Layout.nursery(y)
      +turn = fine.turn(y, fine)
      +he = {(%Equal.sym(Nat, end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), pg) : Sp.Le(_, Nat.mul(Hp.Eng.max(g), Nt.Page.words())); L.le.mul(Hp.Eng.pages(g), Hp.Eng.max(g), Nt.Page.words(), le)) : Sp.Le(end, Nat.mul(Hp.Eng.max(g), Nt.Page.words()))}
      %e : Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.add(l, Hp.Regs.free(y, Sp.Regs{hp, lim, from, to, top, full, end, next}))), Nat.mul(_, Nt.Page.words()))
      pick.le(Nat.is_eq(lim, Rt.Layout.lim(y)), top, Nat.add(spare, hp), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), l, Nat.mul(Hp.Eng.max(g), Nt.Page.words()),
        (late.top(l, top, spare, Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.mul(Hp.Eng.max(g), Nt.Page.words()),
            late.le(l, k, top, old1, spare, slack, nur, Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), b, he, turn, need, M.le.or(Nat.add(l, old1), top))),
          late.hp(l, lim, hp, spare, Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.mul(Hp.Eng.max(g), Nt.Page.words()),
            late.le(l, k, lim, old1, spare, slack, nur, Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), c, he, turn, need, M.le.or(Nat.add(l, old1), lim)),
            Nw.hp.most(y, fine, Sp.Regs{hp, lim, from, to, top, full, end, next}, new, old, fit))))
