# collector: Rt.reserve
# =====================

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
import ./gc_pass.bend as Ps
import ./gc_slide.bend as Sl
import ./gc_free.bend as Fe
import ./gc_ensure.bend as En
import ./gc_need.bend as Nd
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_funs.bend as Fu
import ./gc_major.bend as Mj
import ./gc_gather.bend as Ga
import ../../../Shared/proofs/nums.bend as Nu

# The registers before a collection
# ---------------------------------

# as if new cells went to the nursery: a room is a part of the old space
type Pre is Data:
  Pre{hp: Nat, top: Nat}

def Pre.is(+y: Rt.Layout, +lq: Sp.Lim, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, p: Pre) -> Data:
  match p:
    case Pre{+hp, +top}:
      Sp.And(Sp.Spots.fit(new, Rt.Layout.start(y), hp), Sp.And(Sp.Le(hp, Rt.Layout.old(y)), Sp.And(Sp.Regs.aged(from, to, old, Rt.Layout.old(y), top), Sp.And(Sp.Le(top, end), Ga.Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), top, full, end)))))

def Pre.regs(+y: Rt.Layout, p: Pre, r: Sp.Regs) -> Sp.Regs:
  match p r:
    case Pre{hp, top} Sp.Regs{_, _, from, to, _, full, end, next}:
      Sp.Regs{hp, Rt.Layout.lim(y), from, to, top, full, end, next}

def Regs.from(r: Sp.Regs) -> Nt.Wd:
  match r:
    case Sp.Regs{_, _, from, _, _, _, _, _}:
      from

def Regs.to(r: Sp.Regs) -> Nt.Wd:
  match r:
    case Sp.Regs{_, _, _, to, _, _, _, _}:
      to

def Regs.full(r: Sp.Regs) -> Nat:
  match r:
    case Sp.Regs{_, _, _, _, _, full, _, _}:
      full

def From(+k: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.reserve.from()}, [Nt.Wd.num{n}], Hp.State.of(m, rg, g), fs)

def Reserve(+k: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{n}], Hp.State.of(m, rg, g), fs)

# the memory for a full collection, when the old space ends at x: it is enough for roots
# at r, past x and the spare words, and for the used words of the nursery
def both.of(+used: Nat, +r: Nat, +x: Nat, +nur: Nat, +spare: Nat, +old: Nat, +end: Nat, +h: Sp.Le(Nat.add(Nat.add(x, x), Nat.add(Nat.mul(2n, Nat.add(nur, spare)), Nu.n126())), Nat.add(old, end)), +fu: Sp.Le(used, nur), +fr: Sp.Le(r, Nat.add(spare, x))) ->
  Ga.Both(used, r, old, end):
  +t = {L.P{L.V{0n}, L.P{L.C{Nu.n40()}, L.V{1n}}} : L.E}
  +u = {L.F{L.V{0n}, L.V{3n}} : L.F}
  +v = {L.F{L.V{1n}, L.P{L.V{4n}, L.V{2n}}} : L.F}
  L.lin([used, r, x, nur, spare, old, end], L.P{L.P{t, t}, L.C{Nu.n40()}}, L.P{L.V{5n}, L.V{6n}}, [L.F{L.P{L.P{L.V{2n}, L.V{2n}}, Fe.Again.sum(3n, 4n)}, L.P{L.V{5n}, L.V{6n}}}, u, u, v, v], (h, (fu, (fu, (fr, (fr, Unit{}))))), {==})

def rooted.nursery(+y: Rt.Layout, lq: Sp.Lim, +used: Nat, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, b: Sp.Lim.bounds(y, lq, Sp.Regs{hp, lim, from, to, top, full, end, next}), +fu: Sp.Le(used, Rt.Layout.nursery(y))) ->
  Ga.Rooted(y, lq, used, top, full, end):
  match lq b:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, +a0} Tuple{_, Inl{Tuple{h, _}}}:
      Inl{K.le.trans(top, Nat.add(a0, full), Nat.add(Rt.Layout.spare(y), Nat.add(a0, full)), h, L.le.up(Rt.Layout.spare(y), Nat.add(a0, full)))}
    case Sp.Lim.most{_, _} Tuple{_, Inr{Tuple{h, _}}}:
      Inr{both.of(used, top, top, Rt.Layout.nursery(y), Rt.Layout.spare(y), Rt.Layout.old(y), end, h, fu, L.le.up(Rt.Layout.spare(y), top))}

def rooted.room(+y: Rt.Layout, lq: Sp.Lim, +used: Nat, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, b: Sp.Lim.bounds(y, lq, Sp.Regs{hp, lim, from, to, top, full, end, next}), +fu: Sp.Le(used, Rt.Layout.nursery(y)), +le: Sp.Le(hp, Nat.add(Rt.Layout.spare(y), lim))) ->
  Ga.Rooted(y, lq, used, hp, full, end):
  match lq b:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, +a0} Tuple{_, Inl{Tuple{_, h}}}:
      Inl{K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), Nat.add(Rt.Layout.spare(y), Nat.add(a0, full)), le, K.le.mono(Rt.Layout.spare(y), lim, Nat.add(a0, full), h))}
    case Sp.Lim.most{_, _} Tuple{_, Inr{Tuple{_, h}}}:
      Inr{both.of(used, hp, lim, Rt.Layout.nursery(y), Rt.Layout.spare(y), Rt.Layout.old(y), end, h, fu, le)}

def pre.of(+q: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Rt.Fun.reserve(y)} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng,
  +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +fit: Sp.Regs.fit(y, r, new, old), +b: Sp.Lim.bounds(y, lq, r)) ->
  Hp.Ex(Pre, p => Sp.And(Pre.is(y, lq, new, old, Regs.from(r), Regs.to(r), Regs.full(r), Sp.Regs.end(r), p), {Reserve(1n+q, n, m, r, g, fs) == From(q, n, m, Pre.regs(y, p, r), g, fs) : Nt.Res})):
  match r fit:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{Tuple{e, Tuple{fn, Tuple{ho, Tuple{fo, te}}}}}:
      +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +res = From(q, n, m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g, fs)
      (Pre{hp, top}, ((fn, (ho, (fo, (te, rooted.nursery(y, lq, Nat.sub(hp, Rt.Layout.start(y)), hp, lim, from, to, top, full, end, next, b, Ga.used.le(y, hp, ho, Wr.fit.le(new, Rt.Layout.start(y), hp, fn))))))), (%e : {Reserve(1n+q, n, m, rg, g, fs) == From(q, n, m, Sp.Regs{hp, _, from, to, top, full, end, next}, g, fs) : Nt.Res};
        D.fun.run(Rt.Fun.reserve(y), q, [Nt.Wd.num{n}], Hp.State.of(m, rg, g), fs, res, found, {==}, Inl{(O.some(Bool, Nat.is_eq(lim, Rt.Layout.lim(y)), True{}, Wr.small.yes(y, rg, new, old, (e, (fn, (ho, (fo, te)))))), ([Nt.Wd.num{n}], ({==}, {==})))})
          : {Reserve(1n+q, n, m, rg, g, fs) == From(q, n, m, Sp.Regs{hp, Rt.Layout.lim(y), from, to, top, full, end, next}, g, fs) : Nt.Res})))
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{Tuple{ol, Tuple{e, Tuple{fo, Tuple{x, te}}}}}:
      +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +st = Rt.Layout.start(y)
      (Pre{st, hp}, (((%Equal.sym(List<&2, Sp.Spot>, new, Nil{}, e) : Sp.Spots.fit(_, st, st); K.le.refl(st) : Sp.Spots.fit(new, st, st)), (K.le.add(st, Rt.Layout.nursery(y)), (fo, (K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), end, x, te),
          rooted.room(y, lq, Nat.sub(st, st), hp, lim, from, to, top, full, end, next, b, Ga.used.le(y, st, K.le.add(st, Rt.Layout.nursery(y)), K.le.refl(st)), x))))),
        D.fun.run(Rt.Fun.reserve(y), q, [Nt.Wd.num{n}], Hp.State.of(m, rg, g), fs, From(q, n, m, Sp.Regs{st, Rt.Layout.lim(y), from, to, hp, full, end, next}, g, fs), found, {==},
          Inr{(O.some(Bool, Nat.is_eq(lim, Rt.Layout.lim(y)), False{}, Wr.small.no(y, fine, rg, new, old, (ol, (e, (fo, (x, te)))))),
            (Nt.Wd.adr{hp}, ({==}, (Nt.Wd.adr{st}, ({==}, (Nt.Wd.adr{Rt.Layout.lim(y)}, ({==}, ([Nt.Wd.num{n}], ({==}, {==})))))))))})))

# The memory for the roots and for a copy of the nursery
# ------------------------------------------------------

def Pre.hp(p: Pre) -> Nat:
  match p:
    case Pre{hp, _}:
      hp

def Pre.top(p: Pre) -> Nat:
  match p:
    case Pre{_, top}:
      top

# the registers after it: n words more at the end of the old space
def Regs.kept(+y: Rt.Layout, p: Pre, +n: Nat, r: Sp.Regs, +end: Nat) -> Sp.Regs:
  match p r:
    case Pre{hp, top} Sp.Regs{_, _, from, to, _, full, _, next}:
      Sp.Regs{hp, Rt.Layout.lim(y), from, to, Nat.add(n, top), full, end, next}

def State.eng(s: Nt.State) -> Hp.Eng:
  match s:
    case Nt.State{_, _, pages, max, oks}:
      Hp.Eng{pages, max, oks}

def eng.of(+m: List<&2, Nt.Wd>, +r: Sp.Regs, h: Hp.Eng) -> {State.eng(Hp.State.of(m, r, h)) == h : Hp.Eng}:
  match h:
    case Hp.Eng{_, _, _}:
      {==}

# how it ends: with the address of the n words; or with no more memory
def Kept(+y: Rt.Layout, +lq: Sp.Lim, +p: Pre, +n: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +res: Nt.Res) -> Data:
  Sp.Alt(
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({res == Nt.Res.ret{Nt.Wd.adr{Pre.top(p)}, Hp.State.of(m, Regs.kept(y, p, n, r, end), h)} : Nt.Res},
      Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(En.Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end), Sp.Le(Ga.Gather.arg(y, Pre.hp(p), n, Pre.top(p)), end))))))),
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nt.State, t => Sp.And({res == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, Sp.And({State.eng(t) == h : Hp.Eng}, Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h))))))))

def both.reserve(+used: Nat, +r: Nat, +old: Nat, +end: Nat, +n: Nat, +h: Ga.Both(used, r, old, end), +few: Sp.Le(n, Nu.n40()), +or: Sp.Le(old, r)) -> Sp.Le(Nat.add(used, Nat.add(n, r)), end):
  +t = {L.P{L.V{0n}, L.P{L.C{Nu.n40()}, L.V{1n}}} : L.E}
  L.lin([used, r, old, end, n], L.P{L.V{0n}, L.P{L.V{4n}, L.V{1n}}}, L.V{3n}, [L.F{L.P{L.P{t, t}, L.C{Nu.n40()}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{4n}, L.C{Nu.n40()}}, L.F{L.V{2n}, L.V{1n}}], (h, (few, (or, Unit{}))), {==})

def roomy.reserve(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +r: Nat, +hp: Nat, +full: Nat, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, b: Re.Bound(y, lq, g, full), k: Ga.Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), r, full, end), +few: Sp.Le(n, Nu.n40()),
  +fu: Sp.Le(Nat.sub(hp, Rt.Layout.start(y)), Rt.Layout.nursery(y)), +or: Sp.Le(Rt.Layout.old(y), r)) -> Re.Roomy(y, lq, g, Ga.Gather.arg(y, hp, n, r)):
  match lq pg b k:
    case Sp.Lim.none{} _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} _ Tuple{e, f} Inl{fr}:
      Inr{(e, Nd.need.reserve(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(Nu.n40(), l)), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), full, f, r,
        Nat.sub(hp, Rt.Layout.start(y)), n, fr, fu, few))}
    case Sp.Lim.most{_, _} p _ Inr{h}:
      +used = Nat.sub(hp, Rt.Layout.start(y))
      Inl{(%p : Sp.Le(Nat.add(used, Nat.add(n, r)), _); both.reserve(used, r, Rt.Layout.old(y), end, n, h, few, or) : Sp.Le(Nat.add(used, Nat.add(n, r)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())))}

def from.exp(+y: Rt.Layout, +hp: Nat, +n: Nat, +top: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, Nu.n40()), +te: Sp.Le(top, end), +st: Sp.Le(Rt.Layout.start(y), hp), +he: Sp.Le(hp, end)) ->
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(n, top)}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{hp}, Nt.Wd.adr{Rt.Layout.start(y)})), Some{Nil{}}) == Some{[Nt.Wd.adr{Ga.Gather.arg(y, hp, n, top)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  +s = Rt.Layout.start(y)
  +d = Nat.sub(hp, s)
  +de = K.le.trans(d, hp, end, Sl.sub.le(hp, s, st), he)
  +p2 = Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{hp}, Nt.Wd.adr{s})
  Ps.one(Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(n, top)}}, p2), Nt.Wd.adr{Ga.Gather.arg(y, hp, n, top)}, Sl.both(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(n, top)}}, p2, Nt.Wd.adr{Nat.add(n, top)}, Nt.Wd.num{d}, Some{Nt.Wd.adr{Ga.Gather.arg(y, hp, n, top)}},
    {==}, O.span(hp, s, st, Ft.below(d, end, c, de)), O.plus(Nat.add(n, top), d, Ft.near(Nat.add(d, Nat.add(n, top)), end, c, Rm.room.sum(d, n, top, end, U32.to_nat(Sp.Ask.most()), de, Mj.ask.few(n, Sp.Ask.most(), few, {==}), te)))))

def from.of(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve.from()}) == Some{Rt.Fun.reserve.from(y)} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: List<&2, Nt.Wd>,
  +hp: Nat, +hp0: Nat, +lim0: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +top0: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +c: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, Nu.n40()), +te: Sp.Le(top, end), +st: Sp.Le(Rt.Layout.start(y), hp), +he: Sp.Le(hp, end),
  +re: Re.Reach(y, lq, q, Ga.Gather.arg(y, hp, n, top), m, Sp.Regs{hp, Rt.Layout.lim(y), from, to, top, full, end, next}, g, fs)) ->
  Kept(y, lq, Pre{hp, top}, n, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, From(1n+q, n, m, Sp.Regs{hp, Rt.Layout.lim(y), from, to, top, full, end, next}, g, fs)):
  match re:
    case Inl{(h, (end1, (run, (pg1, (gr, (up, le))))))}:
      +lim = Rt.Layout.lim(y)
      +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +rg1 = {Sp.Regs{hp, lim, from, to, top, full, end1, next} : Sp.Regs}
      +rg2 = {Sp.Regs{hp, lim, from, to, Nat.add(n, top), full, end1, next} : Sp.Regs}
      Inl{(h, (end1, (D.fun.run(Rt.Fun.reserve.from(y), q, [Nt.Wd.num{n}], Hp.State.of(m, rg, g), fs, Nt.Res.ret{Nt.Wd.adr{top}, Hp.State.of(m, rg2, h)}, found, {==},
          (Nt.Wd.adr{top}, ({==}, (Nt.Wd.adr{Nat.add(n, top)}, (O.plus(top, n, Mj.roots.fit(n, top, end, c, few, te)), ([Nt.Wd.adr{Ga.Gather.arg(y, hp, n, top)}], (Nt.Wd.num{0n}, (Hp.State.of(m, rg1, h), (from.exp(y, hp, n, top, end, c, few, te, st, he), (run,
            Inr{({==}, (Nt.Wd.adr{Nat.add(n, top)}, ({==}, (Nt.Wd.adr{top}, ({==}, {==})))))})))))))))), (pg1, (gr, (up, le))))))}
    case Inr{(h, (end1, (run, (gr, (no, why)))))}:
      +lim = Rt.Layout.lim(y)
      +rg = {Sp.Regs{hp, lim, from, to, top, full, end, next} : Sp.Regs}
      +rg1 = {Sp.Regs{hp, lim, from, to, top, full, end1, next} : Sp.Regs}
      Inr{(h, (Hp.State.of(m, rg1, h), (D.fun.run(Rt.Fun.reserve.from(y), q, [Nt.Wd.num{n}], Hp.State.of(m, rg, g), fs, Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, rg1, h)}, found, {==},
          (Nt.Wd.adr{top}, ({==}, (Nt.Wd.adr{Nat.add(n, top)}, (O.plus(top, n, Mj.roots.fit(n, top, end, c, few, te)), ([Nt.Wd.adr{Ga.Gather.arg(y, hp, n, top)}], (Nt.Wd.none{}, (Hp.State.of(m, rg1, h), (from.exp(y, hp, n, top, end, c, few, te, st, he), (run,
            Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))})))))))))), (eng.of(m, rg1, h), (gr, (no, why))))))}

def from.run(+q: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +few: Sp.Le(n, Nu.n40()), +m: List<&2, Nt.Wd>, p: Pre, r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, q), +b: Re.Bound(y, lq, g, Regs.full(r)), +pre: Pre.is(y, lq, new, old, Regs.from(r), Regs.to(r), Regs.full(r), Sp.Regs.end(r), p)) ->
  Kept(y, lq, p, n, m, r, g, From(1n+q, n, m, Pre.regs(y, p, r), g, fs)):
  match p r pre:
    case Pre{+hp, +top} Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} Tuple{fn, Tuple{ho, Tuple{fo, Tuple{te, rt}}}}:
      +c = En.cap.of(g, end, ok, pg)
      +st = Wr.fit.le(new, Rt.Layout.start(y), hp, fn)
      +he = K.le.trans(hp, Rt.Layout.old(y), end, ho, K.le.trans(Rt.Layout.old(y), top, end, Wr.old.le(from, to, old, Rt.Layout.old(y), top, fo), te))
      from.of(q, y, lq, fs, Fu.reserve.from(y, fs, linked), n, m, hp, hp0, lim0, from, to, top, top0, full, end, next, g, c, few, te, st, he,
        Re.reach.eng(q, y, lq, fs, Fu.ensure(y, fs, linked), Mj.fine.grow(y, fine), Ga.Gather.arg(y, hp, n, top), m, Sp.Regs{hp, Rt.Layout.lim(y), from, to, top, full, end, next}, g, pg, ok, Mj.steps.max(g, q, enough),
          roomy.reserve(y, lq, g, n, top, hp, full, end, pg, b, rt, few, Ga.used.le(y, hp, ho, st), Wr.old.le(from, to, old, Rt.Layout.old(y), top, fo))))

# Rt.reserve from a state between two functions
def Reserved(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Pre, p => Sp.And(Pre.is(y, lq, new, old, Regs.from(r), Regs.to(r), Regs.full(r), Sp.Regs.end(r), p), Kept(y, lq, p, n, m, r, g, Reserve(k, n, m, r, g, fs))))

def reserved(+q: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +few: Sp.Le(n, Nu.n40()), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, q), +b: Re.Bound(y, lq, g, Regs.full(r)),
  h: Hp.Ex(Pre, p => Sp.And(Pre.is(y, lq, new, old, Regs.from(r), Regs.to(r), Regs.full(r), Sp.Regs.end(r), p), {Reserve(2n+q, n, m, r, g, fs) == From(1n+q, n, m, Pre.regs(y, p, r), g, fs) : Nt.Res}))) -> Reserved(y, lq, 2n+q, n, m, r, g, new, old, fs):
  (+p, (+pre, e)) = h
  (p, (pre, (%Equal.sym(Nt.Res, Reserve(2n+q, n, m, r, g, fs), From(1n+q, n, m, Pre.regs(y, p, r), g, fs), e) : Kept(y, lq, p, n, m, r, g, _);
    from.run(q, y, fine, lq, fs, linked, n, few, m, p, r, g, new, old, pg, ok, enough, b, pre) : Kept(y, lq, p, n, m, r, g, Reserve(2n+q, n, m, r, g, fs)))))

def reserve.run(+q: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +few: Sp.Le(n, Nu.n40()), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, q), +b: Re.Bound(y, lq, g, Regs.full(r)), +fit: Sp.Regs.fit(y, r, new, old), +bs: Sp.Lim.bounds(y, lq, r)) -> Reserved(y, lq, 2n+q, n, m, r, g, new, old, fs):
  reserved(q, y, fine, lq, fs, linked, n, few, m, r, g, new, old, pg, ok, enough, b, pre.of(1n+q, y, fine, lq, fs, Fu.reserve(y, fs, linked), n, m, r, g, new, old, fit, bs))
