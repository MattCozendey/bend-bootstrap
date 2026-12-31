# collector: Rt.room, and how a collection ends
# =============================================

import ./gc_inv.bend as In
import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_write.bend as Wr
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_move.bend as Mv
import ./gc_pass.bend as Ps
import ./gc_free.bend as Fe
import ./gc_ensure.bend as En
import ./gc_need.bend as Nd
import ./gc_reach.bend as Re
import ./gc_lows.bend as Lws
import ../../../Shared/proofs/nums.bend as Nu

# The end of a collection
# -----------------------

type Got is Data:
  # the roots are at the address r, and the old space has the cells cs
  Got.goes{r: Nat, m: List<&2, Nt.Wd>, rg: Sp.Regs, g: Hp.Eng, cs: List<&2, Sp.Spot>}
  # there is no more memory
  Got.full{m: List<&2, Nt.Wd>, rg: Sp.Regs, g: Hp.Eng}

def Got.res(e: Got) -> Nt.Res:
  match e:
    case Got.goes{r, m, rg, +g, _}:
      Nt.Res.ret{Nt.Wd.adr{r}, Hp.State.of(m, rg, g)}
    case Got.full{m, rg, +g}:
      Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, rg, g)}

# the cells of the old space end below Reg.top, and a room starts there
def Topped(+y: Rt.Layout, rg: Sp.Regs, +cs: List<&2, Sp.Spot>) -> Data:
  match rg:
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, _, _}:
      Sp.And(Sp.Regs.aged(from, to, cs, Rt.Layout.old(y), top), Sp.Alt({lim == Rt.Layout.lim(y) : Nat}, Sp.Le(top, hp)))

def Top(rg: Sp.Regs) -> Nat:
  match rg:
    case Sp.Regs{_, _, _, _, top, _, _, _}:
      top

# when dn is True, each word of the old space holds a tree, and the n roots at r are some of them
def Dense(dn: Bool, +y: Rt.Layout, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +top: Nat, +n: Nat, +r: Nat, +xs: Sp.Tree) -> Data:
  match dn:
    case True{}:
      Hp.Ex(Sp.Tree, zs => Sp.And(Sp.Holds.list(zs, m, Nil{}, cs, Rt.Layout.old(y)), Sp.And({Nat.add(Sp.Tree.count(zs), Rt.Layout.old(y)) == top : Nat}, Sp.And(Sp.Le(Rt.Layout.old(y), r), Sp.And(Sp.Le(Nat.add(n, r), top), In.Parts(zs, xs))))))
    case False{}:
      Unit

# the whole room of the nursery is free, or more than that was asked for
def Wide(+y: Rt.Layout, rg: Sp.Regs, +a: Nat) -> Data:
  match rg:
    case Sp.Regs{hp, lim, _, _, _, _, _, _}:
      Sp.Alt(Sp.And({hp == Rt.Layout.start(y) : Nat}, {lim == Rt.Layout.lim(y) : Nat}), Sp.Le(1n+Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)), a))

# the engine was g0; fl is the memory of arrays; the roots hold the trees xs, and there is room for a words
def Got.is(+y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +g0: Hp.Eng, +xs: Sp.Tree, +a: Nat, e: Got) -> Data:
  match e:
    case Got.goes{+r, +m, +rg, +g, +cs}:
      Sp.And(Sp.And(Lws.Low.rooted(y, m, fl, r), Wide(y, rg, a)), Sp.And(Sp.Regs.fit(y, rg, Nil{}, cs), Sp.And({Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(En.Grown(g0, g),
        Sp.And(Sp.Holds.list(xs, m, Nil{}, cs, r), Sp.And(Sp.Regs.room(rg, a), Sp.And(Sp.Lim.bounds(y, lq, rg), Sp.And(Sp.Le(Nat.add(Sp.Tree.count(xs), r), Sp.Regs.end(rg)), Sp.And(Topped(y, rg, cs), Sp.And(Sp.Le(Top(rg), Sp.Regs.end(rg)), Dense(dn, y, m, cs, Top(rg), Sp.Tree.count(xs), r, xs))))))))))))
    case Got.full{_, _, +g}:
      Sp.And(En.Grown(g0, g), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g0, g)))

# a words are asked for, and the old space ends below Reg.full; or it ends further, and
# the memory that reaches the address end is there for the next full collection
def Asks(+y: Rt.Layout, lq: Sp.Lim, +a: Nat, +top: Nat, +full: Nat, +end: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, a0}:
      Sp.Alt(Sp.And(Sp.Le(a, a0), Sp.Le(top, full)), Sp.Regs.ready(y, Nat.add(a, top), end))

# such a memory has the room too
def ready.room(+n: Nat, +s: Nat, +old: Nat, +a: Nat, +top: Nat, +end: Nat, +h: Sp.Le(Nat.add(Nat.add(Nat.add(a, top), Nat.add(a, top)), Nat.add(Nat.mul(2n, Nat.add(n, s)), Nu.n126())), Nat.add(old, end)), +ot: Sp.Le(old, top)) -> Sp.Le(Nat.add(s, Nat.add(a, top)), end):
  +t = {L.P{L.V{3n}, L.V{4n}} : L.E}
  L.lin([n, s, old, a, top, end], L.P{L.V{1n}, t}, L.V{5n}, [L.F{L.P{L.P{t, t}, Fe.Again.sum(0n, 1n)}, L.P{L.V{2n}, L.V{5n}}}, L.F{L.V{2n}, L.V{4n}}], (h, (ot, Unit{})), {==})

# the same for a lower address, or a larger memory
def ready.sum(+x: Nat, +z: Nat, +c: Nat, +old: Nat, +end: Nat, +end2: Nat, +h: Sp.Le(Nat.add(Nat.add(z, z), c), Nat.add(old, end)), +le: Sp.Le(x, z), +up: Sp.Le(end, end2)) -> Sp.Le(Nat.add(Nat.add(x, x), c), Nat.add(old, end2)):
  +low = {L.F{L.V{0n}, L.V{1n}} : L.F}
  L.lin([x, z, c, old, end, end2], L.P{L.P{L.V{0n}, L.V{0n}}, L.V{2n}}, L.P{L.V{3n}, L.V{5n}}, [L.F{L.P{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}, L.P{L.V{3n}, L.V{4n}}}, low, low, L.F{L.V{4n}, L.V{5n}}], (h, (le, (le, (up, Unit{})))), {==})

def ready.le(+y: Rt.Layout, +x: Nat, +z: Nat, +end: Nat, +end2: Nat, +h: Sp.Regs.ready(y, z, end), +le: Sp.Le(x, z), +up: Sp.Le(end, end2)) -> Sp.Regs.ready(y, x, end2):
  ready.sum(x, z, Rt.Layout.again(y), Rt.Layout.old(y), end, end2, h, le, up)

def roomy(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +a: Nat, +top: Nat, +full: Nat, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ot: Sp.Le(Rt.Layout.old(y), top), b: Re.Bound(y, lq, g, full), k: Asks(y, lq, a, top, full, end)) ->
  Re.Roomy(y, lq, g, Nat.add(Rt.Layout.spare(y), Nat.add(a, top))):
  match lq pg b k:
    case Sp.Lim.none{} _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} _ Tuple{e, f} Inl{Tuple{fa, ft}}:
      Inr{(e, Nd.need.room(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(Nu.n40(), l)), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), full, f, top, a, ft, fa))}
    case Sp.Lim.most{_, _} p _ Inr{h}:
      Inl{(%p : Sp.Le(Nat.add(Rt.Layout.spare(y), Nat.add(a, top)), _); ready.room(Rt.Layout.nursery(y), Rt.Layout.spare(y), Rt.Layout.old(y), a, top, end, h, ot) : Sp.Le(Nat.add(Rt.Layout.spare(y), Nat.add(a, top)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())))}

# the bounds of the registers after it, when the memory reaches end2
def bounds(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +a: Nat, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +end2: Nat, +next: Nt.Wd, b: Re.Bound(y, lq, g, full), +k: Asks(y, lq, a, top, full, end), +up: Sp.Le(end, end2),
  +le: Sp.Le(lim, Nat.add(a, top))) -> Sp.Lim.bounds(y, lq, Sp.Regs{hp, lim, from, to, top, full, end2, next}):
  match lq b k:
    case Sp.Lim.none{} _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} Tuple{_, Tuple{f1, _}} Inl{Tuple{fa, ft}}:
      (f1, Inl{(K.le.trans(top, full, Nat.add(a0, full), ft, L.le.up(a0, full)), K.le.trans(lim, Nat.add(a, top), Nat.add(a0, full), le, L.le.both(a, a0, top, full, fa, ft)))})
    case Sp.Lim.most{+l, +a0} Tuple{_, Tuple{f1, _}} Inr{h}:
      (f1, Inr{(ready.le(y, top, Nat.add(a, top), end, end2, h, L.le.up(a, top), up), ready.le(y, lim, Nat.add(a, top), end, end2, h, le, up))})

# Rt.room
# -------

# the state before it: no cell is in the nursery, and the old space ends at top
type Rest is Data:
  Rest{from: Nt.Wd, to: Nt.Wd, top: Nat, full: Nat, end: Nat, next: Nt.Wd}

def Rest.regs(+y: Rt.Layout, s: Rest) -> Sp.Regs:
  match s:
    case Rest{from, to, top, full, end, next}:
      Sp.Regs{Rt.Layout.start(y), Rt.Layout.lim(y), from, to, top, full, end, next}

def Rest.top(s: Rest) -> Nat:
  match s:
    case Rest{_, _, top, _, _, _}:
      top

def Rest.is(+y: Rt.Layout, s: Rest, +lq: Sp.Lim, +g: Hp.Eng, +cs: List<&2, Sp.Spot>, +r: Nat, +xs: Sp.Tree, +a: Nat) -> Data:
  match s:
    case Rest{+from, +to, +top, +full, +end, _}:
      Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(Ft.Cap(Sp.Pages.most(), end), Sp.And(En.Engine(g), Sp.And(Sp.Regs.aged(from, to, cs, Rt.Layout.old(y), top), Sp.And(Sp.Le(top, end),
        Sp.And(Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), Sp.And(Re.Bound(y, lq, g, full), Asks(y, lq, a, top, full, end))))))))

def Roomed(+y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +k: Nat, +r: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +s: Rest, +g: Hp.Eng, +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.room()}, [Nt.Wd.adr{r}, Nt.Wd.num{a}], Hp.State.of(m, Rest.regs(y, s), g), fs) == Got.res(e) : Nt.Res}, Got.is(y, lq, fl, dn, g, xs, a, e)))

def small.fits(+a: Nat, +spare: Nat, +nur: Nat, +st: Nat, +lim: Nat, +ns: Nat, +h: Sp.Le(a, ns), +e: {Nat.add(spare, ns) == nur : Nat}, +g: {Nat.add(spare, lim) == Nat.add(st, nur) : Nat}) -> Sp.Le(Nat.add(a, st), lim):
  L.le.less(spare, Nat.add(a, st), lim, L.lin([a, spare, nur, st, lim, ns], L.P{L.V{1n}, L.P{L.V{0n}, L.V{3n}}}, L.P{L.V{1n}, L.V{4n}}, [L.F{L.V{0n}, L.V{5n}}, L.F{L.P{L.V{1n}, L.V{5n}}, L.V{2n}}, L.F{L.P{L.V{3n}, L.V{2n}}, L.P{L.V{1n}, L.V{4n}}}],
    (h, (L.le.eq(Nat.add(spare, ns), nur, e), (L.eq.le(Nat.add(st, nur), Nat.add(spare, lim), g), Unit{}))), {==}))

# the nursery is large enough
def room.small(+q: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Rt.Fun.room(y)} : Maybe<&2, Nt.Fun>}, +r: Nat, +a: Nat, +m: List<&2, Nt.Wd>, s: Rest, +g: Hp.Eng,
  +cs: List<&2, Sp.Spot>, +xs: Sp.Tree, +holds: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: Lws.Low.rooted(y, m, fl, r), +dense: Dense(dn, y, m, cs, Rest.top(s), Sp.Tree.count(xs), r, xs), +facts: Rest.is(y, s, lq, g, cs, r, xs, a), +sp: Sp.Le(Rt.Layout.spare(y), Rt.Layout.nursery(y)), +le: Sp.Le(a, Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)))) -> Roomed(y, lq, fl, dn, 1n+q, r, a, m, s, g, xs, fs):
  match s dense facts:
    case Rest{+from, +to, +top, +full, +end, +next} +dense Tuple{pg, Tuple{c, Tuple{ok, Tuple{fit, Tuple{te, Tuple{rn, Tuple{b, k}}}}}}}:
      +st = Rt.Layout.start(y)
      +old = Rt.Layout.old(y)
      +lim = Rt.Layout.lim(y)
      +rg = {Sp.Regs{st, lim, from, to, top, full, end, next} : Sp.Regs}
      +e = {Got.goes{r, m, rg, g, cs} : Got}
      +ot = Wr.old.le(from, to, cs, old, top, fit)
      (e, (D.fun.run(Rt.Fun.room(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{a}], Hp.State.of(m, rg, g), fs, Got.res(e), found, {==}, Inr{(O.less.no(Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)), a, le), (Nt.Wd.adr{r}, ({==}, {==})))}),
        ((wf, Inl{({==}, {==})}), (Inl{({==}, (K.le.refl(st), (K.le.add(st, Rt.Layout.nursery(y)), (fit, te))))}, (pg, (ok, (En.grown.refl(g, Re.engine.le(g, ok)), (holds,
          (small.fits(a, Rt.Layout.spare(y), Rt.Layout.nursery(y), st, lim, Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)), le, K.le.sub(Rt.Layout.spare(y), Rt.Layout.nursery(y), sp), Wr.lim.eq(y, fine)),
            (bounds(y, lq, g, a, st, lim, from, to, top, full, end, end, next, b, k, K.le.refl(end),
                K.le.trans(lim, top, Nat.add(a, top), K.le.trans(lim, old, top, K.le.trans(lim, 1n+lim, old, K.le.succ(lim, lim, K.le.refl(lim)), Wr.lim.lt(y, fine)), ot), L.le.up(a, top))),
              (K.le.trans(Nat.add(Sp.Tree.count(xs), r), top, end, rn, te), ((fit, Inl{{==}}), (te, dense)))))))))))))

# a room at the end of the old space
def room.sum(+s: Nat, +a: Nat, +top: Nat, +end: Nat, +ask: Nat, +hs: Sp.Le(s, end), +ha: Sp.Le(a, ask), +ht: Sp.Le(top, end)) -> Sp.Le(Nat.add(s, Nat.add(a, top)), Nat.add(ask, Nat.add(end, end))):
  L.lin([s, a, top, end, ask], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{4n}, L.P{L.V{3n}, L.V{3n}}}, [L.F{L.V{0n}, L.V{3n}}, L.F{L.V{1n}, L.V{4n}}, L.F{L.V{2n}, L.V{3n}}], (hs, (ha, (ht, Unit{}))), {==})

def room.two(+a: Nat, +top: Nat, +end: Nat, +ask: Nat, +ha: Sp.Le(a, ask), +ht: Sp.Le(top, end)) -> Sp.Le(Nat.add(a, top), Nat.add(ask, Nat.add(end, end))):
  L.lin([a, top, end, ask], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{3n}, L.P{L.V{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{3n}}, L.F{L.V{1n}, L.V{2n}}], (ha, (ht, Unit{})), {==})

def Room.arg(+y: Rt.Layout, +a: Nat, +top: Nat) -> Nat:
  Nat.add(Rt.Layout.spare(y), Nat.add(a, top))

# the sums of the code
def room.fit(+a: Nat, +top: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +te: Sp.Le(top, end)) -> {Nt.Nat.fits(Nat.add(a, top)) == True{} : Bool}:
  Ft.near(Nat.add(a, top), end, c, room.two(a, top, end, U32.to_nat(Sp.Ask.most()), ask, te))

def room.exp(+y: Rt.Layout, +a: Nat, +top: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +te: Sp.Le(top, end), +sp: Sp.Le(Rt.Layout.spare(y), Rt.Layout.nursery(y)), +ot: Sp.Le(Rt.Layout.old(y), top)) ->
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{top}, Nt.Wd.num{a}), Some{Nt.Wd.num{Rt.Layout.spare(y)}}), Some{Nil{}}) == Some{[Nt.Wd.adr{Room.arg(y, a, top)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  +s = Rt.Layout.spare(y)
  +se = K.le.trans(s, Rt.Layout.old(y), end, K.le.trans(s, Rt.Layout.nursery(y), Rt.Layout.old(y), sp, L.le.up(Rt.Layout.start(y), Rt.Layout.nursery(y))), K.le.trans(Rt.Layout.old(y), top, end, ot, te))
  Ps.one(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{top}, Nt.Wd.num{a}), Some{Nt.Wd.num{s}}), Nt.Wd.adr{Room.arg(y, a, top)},
    Mv.with(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{top}, Nt.Wd.num{a}), Nt.Wd.adr{Nat.add(a, top)}, Nt.Wd.num{s}, Some{Nt.Wd.adr{Room.arg(y, a, top)}}, O.plus(top, a, room.fit(a, top, end, c, ask, te)),
      O.plus(Nat.add(a, top), s, Ft.near(Nat.add(s, Nat.add(a, top)), end, c, room.sum(s, a, top, end, U32.to_nat(Sp.Ask.most()), se, ask, te)))))

def room.big(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Rt.Fun.room(y)} : Maybe<&2, Nt.Fun>}, +r: Nat, +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, s: Rest, +g: Hp.Eng,
  +cs: List<&2, Sp.Spot>, +xs: Sp.Tree, +holds: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: Lws.Low.rooted(y, m, fl, r), +dense: Dense(dn, y, m, cs, Rest.top(s), Sp.Tree.count(xs), r, xs), +facts: Rest.is(y, s, lq, g, cs, r, xs, a), +sp: Sp.Le(Rt.Layout.spare(y), Rt.Layout.nursery(y)), +lt: Sp.Le(1n+Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)), a),
  +re: Re.Reach(y, lq, q, Room.arg(y, a, Rest.top(s)), m, Rest.regs(y, s), g, fs)) -> Roomed(y, lq, fl, dn, 1n+q, r, a, m, s, g, xs, fs):
  match s dense facts re:
    case Rest{+from, +to, +top, +full, +end, +next} +dense Tuple{pg, Tuple{c, Tuple{ok, Tuple{fit, Tuple{te, Tuple{rn, Tuple{b, k}}}}}}} Inl{Tuple{h, Tuple{end2, Tuple{run, Tuple{pg2, Tuple{gr, Tuple{up, le}}}}}}}:
      +st = Rt.Layout.start(y)
      +old = Rt.Layout.old(y)
      +rg = {Sp.Regs{st, Rt.Layout.lim(y), from, to, top, full, end, next} : Sp.Regs}
      +rg1 = {Sp.Regs{st, Rt.Layout.lim(y), from, to, top, full, end2, next} : Sp.Regs}
      +rg2 = {Sp.Regs{top, Nat.add(a, top), from, to, top, full, end2, next} : Sp.Regs}
      +e = {Got.goes{r, m, rg2, h, cs} : Got}
      +ot = Wr.old.le(from, to, cs, old, top, fit)
      +arg = Room.arg(y, a, top)
      (e, (D.fun.run(Rt.Fun.room(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{a}], Hp.State.of(m, rg, g), fs, Got.res(e), found, {==},
          Inl{(O.less.yes(Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)), a, lt), ([Nt.Wd.adr{arg}], (Nt.Wd.num{0n}, (Hp.State.of(m, rg1, h), (room.exp(y, a, top, end, c, ask, te, sp, ot), (run,
            Inr{({==}, (Nt.Wd.adr{top}, ({==}, (Nt.Wd.adr{Nat.add(a, top)}, (O.plus(top, a, room.fit(a, top, end, c, ask, te)), (Nt.Wd.adr{r}, ({==}, {==})))))))}))))))}),
        ((wf, Inr{lt}), (Inr{(K.le.trans(old, top, Nat.add(a, top), ot, L.le.up(a, top)), ({==}, (fit, (K.le.trans(top, Nat.add(a, top), arg, L.le.up(a, top), L.le.up(Rt.Layout.spare(y), Nat.add(a, top))), le))))}, (pg2, (Re.engine.later(g, h, gr, ok), (gr, (holds,
          (K.le.refl(Nat.add(a, top)), (bounds(y, lq, g, a, top, Nat.add(a, top), from, to, top, full, end, end2, next, b, k, up, K.le.refl(Nat.add(a, top))),
            (K.le.trans(Nat.add(Sp.Tree.count(xs), r), top, end2, rn, K.le.trans(top, end, end2, te, up)), ((fit, Inr{K.le.refl(top)}), (K.le.trans(top, end, end2, te, up), dense)))))))))))))
    case Rest{+from, +to, +top, +full, +end, +next} +dense Tuple{pg, Tuple{c, Tuple{ok, Tuple{fit, Tuple{te, Tuple{rn, Tuple{b, k}}}}}}} Inr{Tuple{h, Tuple{end2, Tuple{run, Tuple{gr, Tuple{no, why}}}}}}:
      +rg = {Sp.Regs{Rt.Layout.start(y), Rt.Layout.lim(y), from, to, top, full, end, next} : Sp.Regs}
      +rg1 = {Sp.Regs{Rt.Layout.start(y), Rt.Layout.lim(y), from, to, top, full, end2, next} : Sp.Regs}
      +e = {Got.full{m, rg1, h} : Got}
      (e, (D.fun.run(Rt.Fun.room(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{a}], Hp.State.of(m, rg, g), fs, Got.res(e), found, {==},
          Inl{(O.less.yes(Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)), a, lt), ([Nt.Wd.adr{Room.arg(y, a, top)}], (Nt.Wd.none{}, (Hp.State.of(m, rg1, h), (room.exp(y, a, top, end, c, ask, te, sp, Wr.old.le(from, to, cs, Rt.Layout.old(y), top, fit)), (run,
            Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))}),
        (gr, (no, why))))

# Steps
# -----

# there are more steps than words in the largest memory of g
def Enough(+g: Hp.Eng, +q: Nat) -> Data:
  Sp.Le(4n+Nat.mul(Hp.Eng.max(g), Nt.Page.words()), q)

def le.times(n: Nat, +pw: Nat, +some: Sp.Le(1n, pw)) -> Sp.Le(n, Nat.mul(n, pw)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      L.le.both(1n, pw, p, Nat.mul(p, pw), some, le.times(p, pw, some))

def enough.max(+max: Nat, +pw: Nat, +q: Nat, +some: Sp.Le(1n, pw), +h: Sp.Le(4n+Nat.mul(max, pw), q)) -> Sp.Le(4n+max, q):
  K.le.trans(4n+max, 4n+Nat.mul(max, pw), q, le.times(max, pw, some), h)

# the end of a memory of g is below its limit
def end.most(+g: Hp.Eng, +end: Nat, ok: En.Engine(g), pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}) -> Sp.Le(end, Nat.mul(Hp.Eng.max(g), Nt.Page.words())):
  %Equal.sym(Nat, end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), pg) : Sp.Le(_, Nat.mul(Hp.Eng.max(g), Nt.Page.words()))
  L.le.mul(Hp.Eng.pages(g), Hp.Eng.max(g), Nt.Page.words(), Re.engine.le(g, ok))

def enough.end(+q: Nat, +end: Nat, +p: Nat, +h: Sp.Le(4n+p, q), +g: Sp.Le(end, p)) -> Sp.Le(4n+end, q):
  K.le.trans(4n+end, 4n+p, q, g, h)

# the whole function
def room.run(+q: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.room()}) == Some{Rt.Fun.room(y)} : Maybe<&2, Nt.Fun>},
  +ensure: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +r: Nat, +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, s: Rest, +g: Hp.Eng,
  +cs: List<&2, Sp.Spot>, +xs: Sp.Tree, +holds: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: Lws.Low.rooted(y, m, fl, r), +dense: Dense(dn, y, m, cs, Rest.top(s), Sp.Tree.count(xs), r, xs), +facts: Rest.is(y, s, lq, g, cs, r, xs, a), +sp: Sp.Le(Rt.Layout.spare(y), Rt.Layout.nursery(y)), +enough: Sp.Le(2n+Hp.Eng.max(g), q),
  o: Sp.Alt(Sp.Le(a, Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y))), Sp.Le(1n+Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)), a))) -> Roomed(y, lq, fl, dn, 1n+q, r, a, m, s, g, xs, fs):
  match s dense facts o:
    case Rest{+from, +to, +top, +full, +end, +next} +dense f Inl{le}:
      room.small(q, y, fine, lq, fl, dn, fs, found, r, a, m, Rest{from, to, top, full, end, next}, g, cs, xs, holds, wf, dense, f, sp, le)
    case Rest{+from, +to, +top, +full, +end, +next} +dense Tuple{pg, Tuple{c, Tuple{ok, Tuple{fit, Tuple{te, Tuple{rn, Tuple{b, k}}}}}}} Inr{lt}:
      +s0 = {Rest{from, to, top, full, end, next} : Rest}
      room.big(q, y, lq, fl, dn, fs, found, r, a, ask, m, s0, g, cs, xs, holds, wf, dense, (pg, (c, (ok, (fit, (te, (rn, (b, k))))))), sp, lt,
        Re.reach.eng(q, y, lq, fs, ensure, some, Room.arg(y, a, top), m, Rest.regs(y, s0), g, pg, ok, enough, roomy(y, lq, g, a, top, full, end, pg, Wr.old.le(from, to, cs, Rt.Layout.old(y), top, fit), b, k)))

# an end, for the engine before some grows
def got.back(+y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +g: Hp.Eng, +h: Hp.Eng, +xs: Sp.Tree, +a: Nat, e: Got, +gr: En.Grown(g, h), got: Got.is(y, lq, fl, dn, h, xs, a, e)) -> Got.is(y, lq, fl, dn, g, xs, a, e):
  match e got:
    case Got.goes{+r, +m, +rg, +k, +cs} Tuple{fm, Tuple{f, Tuple{p, Tuple{ok, Tuple{gk, rest}}}}}:
      (fm, (f, (p, (ok, (Re.grown.join(g, h, k, gr, gk), rest)))))
    case Got.full{_, _, +k} Tuple{gk, Tuple{no, why}}:
      (Re.grown.join(g, h, k, gr, gk), (no, Re.stopped.join(y, g, h, k, gr, why)))
