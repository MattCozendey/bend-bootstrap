# collector of a lane: Major.code
# ===============================
#
# As gc_major.bend. The old space starts at o. b is where the cells that move start, and d where they go. When only the young cells move, d is b. When all of them move, b is o,
# and d is z, the place in Reg.slide: outside of a stop this is o too, and in a stop it is behind the nursery that comes to o. The shown cells ks stay.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_young.bend as Yo
import ./gc_marks.bend as Mk
import ./gc_reach.bend as Re
import ./gc_ensure.bend as En
import ./gc_inv.bend as In
import ./gc_done.bend as Dn
import ./gc_lows.bend as Lws
import ./gc_mem.bend as Mm
import ./gc_low.bend as Lw
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./gc_move.bend as Mv
import ./gc_slide.bend as Sl
import ./gc_major.bend as Mj
import ./gc_need.bend as Nd
import ./gc_room.bend as Rm
import ./lane_regs.bend as R
import ./lane_room.bend as Lm
import ./gc_went.bend as Gw
import ./lane_shown.bend as Sh
import ../../../Shared/proofs/nums.bend as Nu

# Places
# ------

# where the cells go that move from b on
def Dest(+z: Nat, +b: Nat, +o: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(b, o), z, b)

# where the old space starts then
def Olds(+z: Nat, +b: Nat, +o: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(b, o), Dest(z, b, o), o)

def Slides(+us: List<&2, Nt.Wd>, +z: Nat) -> Data:
  {Nt.Wds.get(us, 12n) == Some{Nt.Wd.adr{z}} : Maybe<&2, Nt.Wd>}

# the registers from 8 on: the place old, and no gaps
def With.gaps(us: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Nt.Wds.set(us, 6n, Nt.Wd.num{0n})

def With.old(us: List<&2, Nt.Wd>, o: Nat) -> List<&2, Nt.Wd>:
  Nt.Wds.set(us, 5n, Nt.Wd.adr{o})

# Code
# ----

def Exp.old() -> Nt.Exp:
  Nt.Exp.reg{Rl.Reg.old()}

def Exp.from() -> Nt.Exp:
  Rt.Reg(Nt.Reg.from())

# where the cells go; b is the local 4
def Exp.dest() -> Nt.Exp:
  Nt.Exp.if{Nt.Test.eq{}, Rt.L(4n), Exp.old(), Nt.Exp.reg{20n}, Rt.L(4n)}

def Exp.half() -> Nt.Exp:
  Rt.Op1(Nt.Op.half{}, Rt.Span(Exp.old(), Rt.Reg(Nt.Reg.top())))

def Exp.wide(+y: Rt.Layout) -> Nt.Exp:
  Rt.Plus(Rt.Plus(Rt.Reg(Nt.Reg.top()), Rt.Add(Rt.L(9n), Rt.L(9n))), Nt.Exp.if{Nt.Test.lt{}, Rt.N(Rt.Layout.slack(y)), Exp.half(), Exp.half(), Rt.N(Rt.Layout.slack(y))})

def Code.low(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.let{Rt.Span(Rt.L(3n), Rt.Reg(Nt.Reg.top())), Nt.Ins.set{Nt.Reg.top(), Rt.Plus(Exp.dest(), Rt.L(9n)), Nt.Ins.set{Nt.Reg.from(), Exp.dest(),
    Nt.Ins.set{Nt.Reg.full(), Nt.Exp.if{Nt.Test.eq{}, Rt.L(4n), Exp.old(), Rt.Plus(Rt.Plus(Rt.Reg(Nt.Reg.top()), Rt.Op1(Nt.Op.half{}, Rt.L(9n))), Rt.N(Rt.Layout.slack(y))), Rt.Reg(Nt.Reg.full())},
      Nt.Ins.set{Rl.Reg.old(), Nt.Exp.if{Nt.Test.eq{}, Rt.L(4n), Exp.old(), Exp.from(), Exp.old()}, Nt.Ins.set{Nt.Reg.to(), Exp.wide(y), Rt.Go(Rt.Rt.room(), [Exp.from(), Rt.L(2n)])}}}}}}

def Code.scan(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.top(), Rt.Plus(Rt.L(3n), Rt.L(1n)), Nt.Ins.set{Nt.Reg.to(), Rt.L(3n), Nt.Ins.set{Rl.Reg.gaps(), Rt.N(0n),
    Nt.Ins.call{Rt.Rt.scan(), [Rt.L(3n)], Nt.Ins.call{Rt.Rt.slide(), [Rt.L(3n), Exp.dest()], Code.low(y)}}}}}

# Rl.Major.code with Reg.slide, the native register 20 (handover/major-slide.patch)
def Code.major(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.top()), Nt.Ins.let{Rt.Reg(Nt.Reg.from()),
    Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.Plus(Rt.L(3n), Rt.L(1n)), Rl.Exp.held(Rt.L(4n)))], Rt.If1(Nt.Test.none{}, Rt.L(5n), Rt.Ret(Nt.Wd.none{}),
      Nt.Ins.call{Rt.Rt.copy(), [Rt.L(0n), Rt.L(3n), Rt.L(1n)], Code.scan(y)})}}}

def Major.fun(+y: Rt.Layout) -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.major()}, 3n, Code.major(y)}

# the code c ends a collection that started with the engine g; vs: the registers from 8 on at the end; f: what holds when it finds no more memory
def Ends(+f: Bool, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Lm.Was, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +vs: List<&2, Nt.Wd>, +c: Nt.Ins, +k: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And(D.Does(c, k, ls, s, fs, R.Res.wide(Rm.Got.res(e), vs)), Sp.And(Lm.Got.is(y, q, lq, fl, dn, ks, was, g, xs, a, e), Lm.Fell(e, f))))

def ends.map(+f: Bool, +h: Bool, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Lm.Was, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +vs: List<&2, Nt.Wd>, +c: Nt.Ins, +k: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, to: {f == True{} : Bool} -> {h == True{} : Bool}, x: Ends(f, y, q, lq, fl, dn, ks, was, g, xs, a, vs, c, k, ls, s, fs)) ->
  Ends(h, y, q, lq, fl, dn, ks, was, g, xs, a, vs, c, k, ls, s, fs):
  (+e, (run, (got, fell))) = x
  (e, (run, (got, Lm.fell.map(e, f, h, to, fell))))

# after the move there was no room for a words and the spare ones: then the old space, which ended at t, was not that far behind the place d where the cells went
def Near(+y: Rt.Layout, +a: Nat, +t: Nat, +d: Nat) -> Bool:
  Nat.is_le(1n+t, Nat.add(Rt.Layout.spare(y), Nat.add(a, d)))

def near.of(+y: Rt.Layout, +a: Nat, +t: Nat, +d: Nat, +u: Nat, +end: Nat, +ue: Sp.Le(Nat.add(u, t), end), +h: Sp.Le(1n+end, Nat.add(Rt.Layout.spare(y), Nat.add(a, Nat.add(u, d))))) -> {Near(y, a, t, d) == True{} : Bool}:
  +s = Rt.Layout.spare(y)
  L.lin([s, a, t, d, u, end], L.P{L.C{1n}, L.V{2n}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{3n}}}, [L.F{L.P{L.V{4n}, L.V{2n}}, L.V{5n}}, L.F{L.P{L.C{1n}, L.V{5n}}, L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{4n}, L.V{3n}}}}}], (ue, (h, Unit{})), {==})

# After the slide
# ---------------

# how far the old space from o on may grow, as in gc_major.bend
def Half.old(+y: Rt.Layout, +o: Nat, +top: Nat) -> Nat:
  Nt.Nat.half(Nat.sub(top, o))

def Spread(+y: Rt.Layout, +o: Nat, +top: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(Rt.Layout.slack(y), Half.old(y, o, top)), Half.old(y, o, top), Rt.Layout.slack(y))

def Wider(+y: Rt.Layout, +o: Nat, +top: Nat, +u: Nat) -> Nat:
  Nat.add(Spread(y, o, top), Nat.add(Nat.add(u, u), top))

def Half.exp(+y: Rt.Layout, +o: Nat, +x: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.half{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{x}, Nt.Wd.adr{o}), Some{Hd.any()})

def Spread.exp(+y: Rt.Layout, +o: Nat, +x: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}, Half.exp(y, o, x)), Half.exp(y, o, x), Some{Nt.Wd.num{Rt.Layout.slack(y)}})

def half.old.le(+y: Rt.Layout, +o: Nat, +x: Nat, +end: Nat, +ox: Sp.Le(o, x), +xe: Sp.Le(x, end)) -> Sp.Le(Half.old(y, o, x), end):
  +d = Nat.sub(x, o)
  K.le.trans(Nt.Nat.half(d), d, end, Mj.half.less(d), K.le.trans(d, x, end, Sl.sub.le(x, o, ox), xe))

def half.exp(+y: Rt.Layout, +o: Nat, +x: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ox: Sp.Le(o, x), +xe: Sp.Le(x, end)) -> {Half.exp(y, o, x) == Some{Nt.Wd.num{Half.old(y, o, x)}} : Maybe<&2, Nt.Wd>}:
  +o = o
  +d = Nat.sub(x, o)
  Mv.with(Nt.Op.half{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{x}, Nt.Wd.adr{o}), Nt.Wd.num{d}, Hd.any(), Some{Nt.Wd.num{Half.old(y, o, x)}},
    O.span(x, o, ox, Ft.below(d, end, c, K.le.trans(d, x, end, Sl.sub.le(x, o, ox), xe))), O.half(d, Hd.any(), Ft.below(Nt.Nat.half(d), end, c, half.old.le(y, o, x, end, ox, xe))))

def spread.exp(+y: Rt.Layout, +o: Nat, +x: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ox: Sp.Le(o, x), +xe: Sp.Le(x, end)) -> {Spread.exp(y, o, x) == Some{Nt.Wd.num{Spread(y, o, x)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Half.exp(y, o, x), Some{Nt.Wd.num{Half.old(y, o, x)}}, half.exp(y, o, x, end, c, ox, xe)) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}, _), _, Some{Nt.Wd.num{Rt.Layout.slack(y)}}) == Some{Nt.Wd.num{Spread(y, o, x)}} : Maybe<&2, Nt.Wd>}
  Mj.pick.num(Nat.is_lt(Rt.Layout.slack(y), Half.old(y, o, x)), Half.old(y, o, x), Rt.Layout.slack(y))

def spread.le(+y: Rt.Layout, +o: Nat, +x: Nat, +end: Nat, +ask: Nat, +slack: Sp.Le(Rt.Layout.slack(y), ask), +ox: Sp.Le(o, x), +xe: Sp.Le(x, end), +ea: Sp.Le(end, ask)) -> Sp.Le(Spread(y, o, x), ask):
  Mj.pick.most(Nat.is_lt(Rt.Layout.slack(y), Half.old(y, o, x)), Half.old(y, o, x), Rt.Layout.slack(y), ask, K.le.trans(Half.old(y, o, x), end, ask, half.old.le(y, o, x, end, ox, xe), ea), slack)

def wider.exp(+y: Rt.Layout, +o: Nat, +x: Nat, +u: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +ue: Sp.Le(u, Nat.add(end, end)), +xe: Sp.Le(x, end), +ox: Sp.Le(o, x)) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{x}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})), Spread.exp(y, o, x)) == Some{Nt.Wd.adr{Wider(y, o, x, u)}} : Maybe<&2, Nt.Wd>}:
  +s = Spread(y, o, x)
  +two = Nat.add(u, u)
  +p = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})
  +q = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{x}}, p)
  %Equal.sym(Maybe<&2, Nt.Wd>, Spread.exp(y, o, x), Some{Nt.Wd.num{s}}, spread.exp(y, o, x, end, c, ox, xe)) : {Nt.Exp.op.run(Nt.Op.plus{}, q, _) == Some{Nt.Wd.adr{Wider(y, o, x, u)}} : Maybe<&2, Nt.Wd>}
  Mv.with(Nt.Op.plus{}, q, Nt.Wd.adr{Nat.add(two, x)}, Nt.Wd.num{s}, Some{Nt.Wd.adr{Wider(y, o, x, u)}},
    Mv.with.at(Nt.Op.plus{}, p, Nt.Wd.adr{x}, Nt.Wd.num{two}, Some{Nt.Wd.adr{Nat.add(two, x)}}, O.add(u, u, Ft.far(Nat.add(u, u), end, c, Mj.wide.two(u, end, U32.to_nat(Sp.Ask.most()), ue))),
      O.plus(x, two, Ft.far(Nat.add(Nat.add(u, u), x), end, c, Mj.wide.three(u, x, end, U32.to_nat(Sp.Ask.most()), ue, xe)))),
    O.plus(Nat.add(two, x), s, Ft.far(Nat.add(Spread(y, o, x), Nat.add(Nat.add(u, u), x)), end, c, Mj.wide.le(Spread(y, o, x), u, x, end, U32.to_nat(Sp.Ask.most()), spread.le(y, o, x, end, U32.to_nat(Sp.Ask.most()), slack, ox, xe, Ft.cap.ask(end, c)), ue, xe))))

def Wide(+y: Rt.Layout, +o: Nat, +d: Nat, +u: Nat) -> Nat:
  Wider(y, o, Nat.add(u, d), u)

# Reg.full then: it is new when all cells of the old space moved
def Full.of(+y: Rt.Layout, +b: Nat, +o: Nat, +d: Nat, +u: Nat, +full: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(b, o), Mj.Far(y, d, u), full)

def pick.adr(b: Bool, +x: Nat, +z: Nat) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.adr{x}}, Some{Nt.Wd.adr{z}}) == Some{Nt.Wd.adr{Bool.pick(Nat, b, x, z)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def get.set(us: List<&2, Nt.Wd>, i: Nat, +w: Nt.Wd) -> {Nt.Wds.get(Nt.Wds.set(us, i, w), i) == Some{w} : Maybe<&2, Nt.Wd>}:
  match us i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      get.set(Nil{}, p, w)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      get.set(rest, p, w)

# The places after the slide
# --------------------------

def May() -> Data:
  Maybe<&2, Nt.Wd>

def Dest.exp(+us: List<&2, Nt.Wd>, +b: Nat) -> May():
  Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.adr{b}}, Nt.Wds.get(us, 5n)), Nt.Wds.get(us, 12n), Some{Nt.Wd.adr{b}})

def dest.exp(+us: List<&2, Nt.Wd>, +z: Nat, +b: Nat, +o: Nat, eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}, ez: Slides(us, z)) -> {Dest.exp(us, b) == Some{Nt.Wd.adr{Dest(z, b, o)}} : May()}:
  %Equal.sym(May(), Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{o}}, eo) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.adr{b}}, _), Nt.Wds.get(us, 12n), Some{Nt.Wd.adr{b}}) == Some{Nt.Wd.adr{Dest(z, b, o)}} : May()}
  %Equal.sym(May(), Nt.Wds.get(us, 12n), Some{Nt.Wd.adr{z}}, ez) : {Nt.Exp.if.run(Some{Nat.is_eq(b, o)}, _, Some{Nt.Wd.adr{b}}) == Some{Nt.Wd.adr{Dest(z, b, o)}} : May()}
  pick.adr(Nat.is_eq(b, o), z, b)

def top.exp(+us: List<&2, Nt.Wd>, +b: Nat, +d: Nat, +u: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ue: Sp.Le(Nat.add(u, d), end), e: {Dest.exp(us, b) == Some{Nt.Wd.adr{d}} : May()}) -> {Nt.Exp.op.run(Nt.Op.plus{}, Dest.exp(us, b), Some{Nt.Wd.num{u}}) == Some{Nt.Wd.adr{Nat.add(u, d)}} : May()}:
  %Equal.sym(May(), Dest.exp(us, b), Some{Nt.Wd.adr{d}}, e) : {Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{u}}) == Some{Nt.Wd.adr{Nat.add(u, d)}} : May()}
  O.plus(d, u, Ft.below(Nat.add(u, d), end, c, ue))

def full.exp(+y: Rt.Layout, +us: List<&2, Nt.Wd>, +b: Nat, +o: Nat, +d: Nat, +u: Nat, +full: Nat, eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}, e: {Mj.Far.exp(y, d, u) == Some{Nt.Wd.adr{Mj.Far(y, d, u)}} : May()}) ->
  {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.adr{b}}, Nt.Wds.get(us, 5n)), Mj.Far.exp(y, d, u), Some{Nt.Wd.adr{full}}) == Some{Nt.Wd.adr{Full.of(y, b, o, d, u, full)}} : May()}:
  %Equal.sym(May(), Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{o}}, eo) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.adr{b}}, _), Mj.Far.exp(y, d, u), Some{Nt.Wd.adr{full}}) == Some{Nt.Wd.adr{Full.of(y, b, o, d, u, full)}} : May()}
  %Equal.sym(May(), Mj.Far.exp(y, d, u), Some{Nt.Wd.adr{Mj.Far(y, d, u)}}, e) : {Nt.Exp.if.run(Some{Nat.is_eq(b, o)}, _, Some{Nt.Wd.adr{full}}) == Some{Nt.Wd.adr{Full.of(y, b, o, d, u, full)}} : May()}
  pick.adr(Nat.is_eq(b, o), Mj.Far(y, d, u), full)

def olds.exp(+us: List<&2, Nt.Wd>, +z: Nat, +b: Nat, +o: Nat, eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}) ->
  {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.adr{b}}, Nt.Wds.get(us, 5n)), Some{Nt.Wd.adr{Dest(z, b, o)}}, Nt.Wds.get(us, 5n)) == Some{Nt.Wd.adr{Olds(z, b, o)}} : May()}:
  %Equal.sym(May(), Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{o}}, eo) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.adr{b}}, _), Some{Nt.Wd.adr{Dest(z, b, o)}}, _) == Some{Nt.Wd.adr{Olds(z, b, o)}} : May()}
  pick.adr(Nat.is_eq(b, o), Dest(z, b, o), o)

def Half.of(+x: Nat, w: May()) -> May():
  Nt.Exp.op.run(Nt.Op.half{}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{x}}, w), Some{Hd.any()})

def wide.exp(+y: Rt.Layout, +us: List<&2, Nt.Wd>, +o: Nat, +d: Nat, +u: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +ue: Sp.Le(u, end), +te: Sp.Le(Nat.add(u, d), end), +ot: Sp.Le(o, Nat.add(u, d)),
  eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(u, d)}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}, Half.of(Nat.add(u, d), Nt.Wds.get(us, 5n))),
    Half.of(Nat.add(u, d), Nt.Wds.get(us, 5n)), Some{Nt.Wd.num{Rt.Layout.slack(y)}})) == Some{Nt.Wd.adr{Wide(y, o, d, u)}} : May()}:
  %Equal.sym(May(), Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{o}}, eo) : {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(u, d)}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}, Half.of(Nat.add(u, d), _)),
    Half.of(Nat.add(u, d), _), Some{Nt.Wd.num{Rt.Layout.slack(y)}})) == Some{Nt.Wd.adr{Wide(y, o, d, u)}} : May()}
  wider.exp(y, o, Nat.add(u, d), u, end, c, slack, K.le.trans(u, end, Nat.add(end, end), ue, K.le.add(end, end)), te, ot)

# the old space after the slide
def Low.rest(+y: Rt.Layout, +z: Nat, +b: Nat, +o: Nat, +u: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Rm.Rest:
  Rm.Rest{Nt.Wd.adr{Dest(z, b, o)}, Nt.Wd.adr{Wide(y, Olds(z, b, o), Dest(z, b, o), u)}, Nat.add(u, Dest(z, b, o)), Full.of(y, b, o, Dest(z, b, o), u, full), end, next}

# the registers while the cells from b to t move
def Regs.major(+start: Nat, +lim: Nat, +b: Nat, +t: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Sp.Regs:
  Sp.Regs{start, lim, Nt.Wd.adr{b}, Nt.Wd.adr{t}, top, full, end, next}

def major.low(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Lm.Was, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +t: Nat, +b: Nat, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +m: List<&2, Nt.Wd>, +top: Nat,
  +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +xs: Sp.Tree, +c: Ft.Cap(Sp.Pages.most(), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +tt: Sp.Le(t, top), +te: Sp.Le(top, end), +ue: Sp.Le(Nat.add(Nat.sub(top, t), Dest(z, b, o)), end),
  +od: Sp.Le(Olds(z, b, o), Dest(z, b, o)), eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}, +ez: Slides(us, z),
  rm: Lm.Roomed(y, R.Places{start, lim, Olds(z, b, o)}, lq, fl, dn, ks, was, k, Dest(z, b, o), a, m, Low.rest(y, z, b, o, Nat.sub(top, t), full, end, next), g, With.old(us, Olds(z, b, o)), xs, fs)) ->
  Ends(Lm.Short(y, R.Places{start, lim, Olds(z, b, o)}, a, Low.rest(y, z, b, o, Nat.sub(top, t), full, end, next)), y, R.Places{start, lim, Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, With.old(us, Olds(z, b, o)), Code.low(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6, w7, w8], Lm.St(m, Regs.major(start, lim, b, t, top, full, end, next), g, us), fs):
  (+e, (run, got)) = rm
  +u = Nat.sub(top, t)
  +d = Dest(z, b, o)
  +uu = K.le.trans(u, top, end, Sl.sub.le(top, t, tt), te)
  +eo1 = {eo : {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}}
  +ed = {dest.exp(us, z, b, o, eo1, ez) : {Dest.exp(us, b) == Some{Nt.Wd.adr{d}} : May()}}
  (e, ((Nt.Wd.num{u}, (O.span(top, t, tt, Ft.below(u, end, c, uu)), (Nt.Wd.adr{Nat.add(u, d)}, (top.exp(us, b, d, u, end, c, ue, ed), (Nt.Wd.adr{d}, (ed, (Nt.Wd.adr{Full.of(y, b, o, d, u, full)}, (full.exp(y, us, b, o, d, u, full, eo1, Mj.far.exp(y, d, u, end, c, slack, uu, ue)),
    (Nt.Wd.adr{Olds(z, b, o)}, (olds.exp(us, z, b, o, eo1), (Nt.Wd.adr{Wide(y, Olds(z, b, o), d, u)}, (wide.exp(y, With.old(us, Olds(z, b, o)), Olds(z, b, o), d, u, end, c, slack, uu, ue, K.le.trans(Olds(z, b, o), d, Nat.add(u, d), od, L.le.up(u, d)), get.set(us, 5n, Nt.Wd.adr{Olds(z, b, o)})),
      ([Nt.Wd.adr{d}, Nt.Wd.num{a}], ({==}, run)))))))))))))), got))

# What a lane sees after it
# -------------------------

def Spots() -> Data:
  List<&2, Sp.Spot>

def high.fit(ps: Spots(), +lo: Nat, +hi: Nat, +four: Sp.Le(4n, lo), h: Sp.Spots.fit(ps, lo, hi)) -> Sh.High(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, _}, +rest} Tuple{_, Tuple{_, +f}}:
      (K.le.trans(4n, lo, a, four, Wr.fit.le(rest, lo, a, f)), high.fit(rest, lo, a, four, f))

def high.shut(ps: Spots(), +lo: Nat, +b: Nat, +four: Sp.Le(4n, lo), h: Yo.Shut(ps, lo, b)) -> Sh.High(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, 0n}, +rest} Tuple{_, +f}:
      (K.le.trans(4n, lo, a, four, Wr.fit.le(rest, lo, a, f)), high.fit(rest, lo, a, four, f))
    case Con{Sp.Spot{_, 1n+_}, _} f:
      match f:

def high.app(ps: Spots(), +qs: Spots(), a: Sh.High(ps), b: Sh.High(qs)) -> Sh.High(Kp.app(ps, qs)):
  match ps a:
    case Nil{} _:
      b
    case Con{Sp.Spot{_, _}, rest} Tuple{h, t}:
      (h, high.app(rest, qs, t, b))

# what the collector says of js, shown cells that are closed, is what the lane sees with all shown cells
def sees.of(+ws: Sp.Tree, +m0: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +own: Spots(), +js: Spots(), +ks: Spots(), +r: Nat, +c: Sh.Cells(js), cl: Sh.Closed(js, js, m0), +s: Sh.Sub(js, ks), +hk: Sh.High(ks), ho: Sh.High(own), st: Sh.Stays(ks, m0, m),
  h: Sp.Holds.list(ws, m, Nil{}, Kp.app(own, js), r)) -> Sh.Sees.list(ws, m, Nil{}, own, ks, r):
  (+sa, bot) = st
  +sj = Sh.same.sub(js, ks, m0, m, sa, s)
  +hj = Sh.high.sub(js, ks, hk, s)
  Sh.widen(ws, m, Nil{}, own, js, ks, s, Sp.At.list{r}, Sh.gc.sees(ws, m, own, js, c, Sh.closed.stay(js, js, m0, m, (sj, bot), sj, cl), high.app(own, js, ho, hj), hj, Sp.At.list{r}, h))

# Memory of one lane
# ------------------

# what is known only when memory is counted: then nothing goes to another place, the places are those of the layout, and the cells ys, with the roots, have room below t
def Counted(lq: Sp.Lim, +y: Rt.Layout, +ys: Spots(), +n: Nat, +b: Nat, +o: Nat, +z: Nat, +t: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{+l, +m}:
      Sp.And({Dest(z, b, o) == b : Nat}, Sp.And({o == Rt.Layout.old(y) : Nat}, Sp.And(Sp.Le(Nat.add(Mk.Size(ys), Nat.add(n, b)), t), Lm.Within(Sp.Lim.most{l, m}, Mk.Size(ys)))))

# as gc_major.bend: bound.full, for n roots and z words of cells
def bound.full(+y: Rt.Layout, +l: Nat, +a0: Nat, +g: Hp.Eng, +full: Nat, +z: Nat, +n: Nat, +a: Nat, +t: Nat, +top: Nat, +b: Nat, +u: Nat, bd: Re.Bound(y, Sp.Lim.most{l, a0}, g, full), +hw: Sp.Le(z, l), +ha: Sp.Le(a, a0), eb: {b == Rt.Layout.old(y) : Nat}, +e: Sp.Le(Nat.add(t, u), top),
  +le: Sp.Le(top, Nat.add(z, Nat.add(n, t))), +few: Sp.Le(n, Nu.n40()), +end: Nat) -> Mj.Low.bound(y, Sp.Lim.most{l, a0}, g, a, b, u, Mj.Far(y, b, u), end):
  (o, (_, r)) = bd
  %Equal.sym(Nat, b, Rt.Layout.old(y), eb) : Mj.Low.bound(y, Sp.Lim.most{l, a0}, g, a, _, u, Mj.Far(y, _, u), end)
  ((o, (Nd.need.full(l, Rt.Layout.old(y), Rt.Layout.slack(y), u, Mj.kept.sum(u, t, top, z, n, l, e, le, hw, few)), r)),
    Inl{(ha, K.le.trans(Nat.add(u, Rt.Layout.old(y)), Nat.add(Nt.Nat.half(u), Nat.add(u, Rt.Layout.old(y))), Mj.Far(y, Rt.Layout.old(y), u), L.le.up(Nt.Nat.half(u), Nat.add(u, Rt.Layout.old(y))), L.le.up(Rt.Layout.slack(y), Nat.add(Nt.Nat.half(u), Nat.add(u, Rt.Layout.old(y))))))})

def bound.low(eq: Bool, +y: Rt.Layout, +l: Nat, +a0: Nat, +g: Hp.Eng, +full: Nat, +z: Nat, +n: Nat, +a: Nat, +t: Nat, +top: Nat, +b: Nat, +u: Nat, +end: Nat, bd: Re.Bound(y, Sp.Lim.most{l, a0}, g, full), +hw: Sp.Le(z, l), +ha: Sp.Le(a, a0), lt: Mj.Later(y, Sp.Lim.most{l, a0}, b, a, t, end),
  +same: {Nat.is_eq(b, Rt.Layout.old(y)) == eq : Bool}, +e: Sp.Le(Nat.add(t, u), top), +le: Sp.Le(top, Nat.add(z, Nat.add(n, t))), +few: Sp.Le(n, Nu.n40()), +ub: Sp.Le(Nat.add(u, b), t)) -> Mj.Low.bound(y, Sp.Lim.most{l, a0}, g, a, b, u, Bool.pick(Nat, eq, Mj.Far(y, b, u), full), end):
  match eq:
    case True{}:
      bound.full(y, l, a0, g, full, z, n, a, t, top, b, u, bd, hw, ha, K.eq.nat(b, Rt.Layout.old(y), same), e, le, few, end)
    case False{}:
      Mj.bound.later(y, Sp.Lim.most{l, a0}, g, full, a, t, b, u, end, bd, lt, same, ub)

# the bounds after the slide
def bound.of(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +full: Nat, +xs: Sp.Tree, +ys: Spots(), +a: Nat, +t: Nat, +top: Nat, +b: Nat, +o: Nat, +z: Nat, +end: Nat, co: Counted(lq, y, ys, Sp.Tree.count(xs), b, o, z, t), bd: Re.Bound(y, lq, g, full), k: Lm.Asked(lq, a), lt: Mj.Later(y, lq, b, a, t, end),
  fw: Lm.Few(lq, Sp.Tree.count(xs)), +tt: Sp.Le(t, top), +tens: Sp.Le(top, Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t)))) ->
  Mj.Low.bound(y, lq, g, a, Dest(z, b, o), Nat.sub(top, t), Full.of(y, b, o, Dest(z, b, o), Nat.sub(top, t), full), end):
  match lq co bd k lt fw:
    case Sp.Lim.none{} _ _ _ _ _:
      (Unit{}, Unit{})
    case Sp.Lim.most{+l, +a0} Tuple{+ed, Tuple{+eo, Tuple{+sz, +sl}}} +bd0 +k0 +lt0 +few:
      +u = Nat.sub(top, t)
      +q = {Sp.Lim.most{l, a0} : Sp.Lim}
      +tu = K.le.sub(t, top, tt)
      +ub = Mj.under.le(u, t, top, Mk.Size(ys), Sp.Tree.count(xs), b, L.le.eq(Nat.add(u, t), top, Equal.trans(Nat, Nat.add(u, t), Nat.add(t, u), top, K.add.comm(u, t), tu)), tens, sz)
      %Equal.sym(Nat, Dest(z, b, o), b, ed) : Mj.Low.bound(y, q, g, a, _, u, Full.of(y, b, o, _, u, full), end)
      %Equal.sym(Nat, o, Rt.Layout.old(y), eo) : Mj.Low.bound(y, q, g, a, b, u, Full.of(y, b, _, b, u, full), end)
      bound.low(Nat.is_eq(b, Rt.Layout.old(y)), y, l, a0, g, full, Mk.Size(ys), Sp.Tree.count(xs), a, t, top, b, u, end, bd0, sl, k0, lt0, {==}, L.le.eq(Nat.add(t, u), top, tu), tens, few, ub)

# The registers of the lane
# -------------------------

def get.other(us: List<&2, Nt.Wd>, i: Nat, j: Nat, +w: Nt.Wd, +v: Nt.Wd, ne: {Nat.is_eq(i, j) == False{} : Bool}, e: {Nt.Wds.get(us, j) == Some{v} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(Nt.Wds.set(us, i, w), j) == Some{v} : Maybe<&2, Nt.Wd>}:
  match us i j:
    case Nil{} +i0 +j0:
      K.none.some(Nt.Wd, {Nt.Wds.get(Nt.Wds.set(Nil{}, i0, w), j0) == Some{v} : Maybe<&2, Nt.Wd>}, v, e)
    case Con{+x, +rest} 0n 0n:
      K.ft({Nt.Wds.get(Con{w, rest}, 0n) == Some{v} : Maybe<&2, Nt.Wd>}, ne)
    case Con{_, _} 0n 1n+_:
      e
    case Con{_, _} 1n+_ 0n:
      e
    case Con{_, rest} 1n+p 1n+q:
      get.other(rest, p, q, w, v, ne, e)

def slides.gaps(+us: List<&2, Nt.Wd>, +z: Nat, h: Slides(us, z)) -> Slides(With.gaps(us), z):
  get.other(us, 6n, 12n, Nt.Wd.num{0n}, Nt.Wd.adr{z}, {==}, h)

def placed.gaps(+us: List<&2, Nt.Wd>, q: R.Places, h: R.Placed(us, q)) -> R.Placed(With.gaps(us), q):
  match q h:
    case R.Places{+start, +lim, +old} Tuple{a, Tuple{b, c}}:
      (get.other(us, 6n, 4n, Nt.Wd.num{0n}, Nt.Wd.adr{start}, {==}, a), (get.other(us, 6n, 9n, Nt.Wd.num{0n}, Nt.Wd.adr{lim}, {==}, b), get.other(us, 6n, 5n, Nt.Wd.num{0n}, Nt.Wd.adr{old}, {==}, c)))

def placed.old(+us: List<&2, Nt.Wd>, +start: Nat, +lim: Nat, +o: Nat, +o2: Nat, h: R.Placed(us, R.Places{start, lim, o})) -> R.Placed(With.old(us, o2), R.Places{start, lim, o2}):
  (a, (b, _)) = h
  (get.other(us, 5n, 4n, Nt.Wd.adr{o2}, Nt.Wd.adr{start}, {==}, a), (get.other(us, 5n, 9n, Nt.Wd.adr{o2}, Nt.Wd.adr{lim}, {==}, b), get.set(us, 5n, Nt.Wd.adr{o2})))

# The state after the slide
# -------------------------

def Own(+z: Nat, +o: Nat, +b: Nat, +t: Nat, +ns: Spots(), +rest: Spots()) -> Spots():
  Kp.app(Lw.Shift.spots(Nat.sub(t, Dest(z, b, o)), ns), rest)

# when dn is True, all cells of the old space move
def Fresh(dn: Bool, +o2: Nat, +d: Nat) -> Data:
  match dn:
    case True{}:
      {o2 == d : Nat}
    case False{}:
      Unit

def dense.low(dn: Bool, +start: Nat, +lim: Nat, +o2: Nat, +d: Nat, +m: List<&2, Nt.Wd>, +own: Spots(), +ks: Spots(), +zs: Sp.Tree, +u: Nat, fr: Fresh(dn, o2, d), hz: Sh.Sees.list(zs, m, Nil{}, own, ks, d), +eu: {u == Sp.Tree.count(zs) : Nat}, +n: Nat, +nz: Sp.Le(n, Sp.Tree.count(zs)), +xs: Sp.Tree, +pz: In.Parts(zs, xs)) ->
  Lm.Dense(dn, R.Places{start, lim, o2}, m, own, ks, Nat.add(u, d), n, d, xs):
  match dn:
    case False{}:
      Unit{}
    case True{}:
      +e = {fr : {o2 == d : Nat}}
      %Equal.sym(Nat, o2, d, e) : Lm.Dense(True{}, R.Places{start, lim, _}, m, own, ks, Nat.add(u, d), n, d, xs)
      (zs, (hz, (Equal.cong(Nat, Nat, k => Nat.add(k, d), Sp.Tree.count(zs), u, Equal.sym(Nat, u, Sp.Tree.count(zs), eu)), (K.le.refl(d), (L.le.right(n, u, d, (%Equal.sym(Nat, u, Sp.Tree.count(zs), eu) : Sp.Le(n, _); nz)), pz)))))

# what is known before the scan: the cells ys from b to t move; rest are the lane's own cells that do not, with their mark; js are shown cells, closed, and enough for the roots
def Moving(+y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +dn: Bool, +ks: Spots(), +was: Lm.Was, +m1: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +ys: Spots(), +rest: Spots(), +js: Spots()) -> Data:
  Sp.And(R.Placed(us, R.Places{start, lim, o}), Sp.And(Lm.Alone(lq, y, R.Places{start, lim, Olds(z, b, o)}), Sp.And(Lm.Places.fine(y, R.Places{start, lim, Olds(z, b, o)}, end), Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g),
    Sp.And(Sp.And(Sp.Le(4n, Olds(z, b, o)), Sp.Le(Dest(z, b, o), t)), Sp.And(Yo.Shut(rest, Olds(z, b, o), Dest(z, b, o)), Sp.And(Sp.And(Sh.Cells(js), Sp.And(Sh.Closed(js, js, m1), Sh.Sub(js, ks))), Sp.And(Sp.And(Sh.High(ks), Lm.Since(0n, ks, was, xs, m1, t)),
      Sp.And(Fresh(dn, Olds(z, b, o), Dest(z, b, o)), Sp.And(Sp.Le(Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t)), end), Sp.And(Counted(lq, y, ys, Sp.Tree.count(xs), b, o, z, t), Sp.And(Re.Bound(y, lq, g, full), Mj.Later(y, lq, b, a, t, end))))))))))))))

# the memory of arrays is below all cells
def flat.low(+m: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +a: Nat, +fl: Nt.Wd, two: Sp.Le(2n, a), e: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}) -> {Nt.Mem.get(Nt.Mem.put(vs, m, a), Nt.Flat.at()) == fl : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(vs, m, a), Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, Mm.get.low(vs, m, a, Nt.Flat.at(), two), e)

# the scan keeps the first two words
def Zone.of(+b: Nat, +t: Nat, +ys: Spots(), +old: Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +m1: List<&2, Nt.Wd>) -> In.Zone:
  +n = Sp.Tree.count(xs)
  In.Zone{b, t, t, Nat.add(n, t), Nat.add(Mk.Size(ys), Nat.add(n, t)), ys, old, xs, Lws.Low{m1, 2n}, m1}

# what the slide leaves in m3
def Slid.is(+z: Nat, +o: Nat, +b: Nat, +t: Nat, +ns: Spots(), +rest: Spots(), +js: Spots(), +ks: Spots(), +xs: Sp.Tree, +zs: Sp.Tree, +fl: Nt.Wd, +m2: List<&2, Nt.Wd>, +m3: List<&2, Nt.Wd>) -> Data:
  +cs = Kp.app(Lw.Shift.spots(Nat.sub(t, Dest(z, b, o)), ns), Kp.app(rest, js))
  Sp.And({Nt.Mem.get(m3, Nt.Flat.at()) == fl : Nt.Wd}, Sp.And(Sp.Holds.list(xs, m3, Nil{}, cs, Dest(z, b, o)), Sp.And(Sp.Holds.list(zs, m3, Nil{}, cs, Dest(z, b, o)), Sp.And(Sh.Stays(ks, m2, m3), Gw.Went(xs, m2, t, m3, Dest(z, b, o))))))

def after.slide(+y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +m1: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +asks: Lm.Asked(lq, a), +few: Lm.Few(lq, Sp.Tree.count(xs)), +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd,
  +ys: Spots(), +rest: Spots(), +js: Spots(), mv: Moving(y, start, lim, o, z, lq, dn, ks, was, m1, us, g, xs, a, b, t, full, end, ys, rest, js), +m2: List<&2, Nt.Wd>, +top: Nat, +ns: Spots(), +zs: Sp.Tree, new: Dn.Heap.new(Zone.of(b, t, ys, Kp.app(rest, js), xs, fl, m1), m2, top, ns, zs), +sm: Sh.Stays(ks, m1, m2),
  +m3: List<&2, Nt.Wd>, sl: Slid.is(z, o, b, t, ns, rest, js, ks, xs, zs, fl, m2, m3)) ->
  Lm.Before(y, R.Places{start, lim, Olds(z, b, o)}, lq, fl, dn, ks, was, Dest(z, b, o), a, m3, Low.rest(y, z, b, o, Nat.sub(top, t), full, end, next), g, With.old(us, Olds(z, b, o)), Own(z, o, b, t, ns, rest), xs):
  (placed, (al, (pf, (+pg, (+ok, ((+four, +dt), (+shut, ((+cj, (+cl, +sj)), ((+hk, st), (+fr, (+he, (co, (bd, lt))))))))))))) = mv
  (_, (_, (_, (+fit, (+sum, (+tens, (+pz, (_, +w1)))))))) = new
  (+f3, (hx, (hz, (s3, +w2)))) = sl
  +n = Sp.Tree.count(xs)
  +d = Dest(z, b, o)
  +o2 = Olds(z, b, o)
  +x = Nat.sub(t, d)
  +u = Nat.sub(top, t)
  +cz = Sp.Tree.count(zs)
  +qs = Lw.Shift.spots(x, ns)
  +own = Kp.app(qs, rest)
  +c = En.cap.of(g, end, ok, pg)
  +te = K.le.trans(top, Nat.add(Mk.Size(ys), Nat.add(n, t)), end, tens, he)
  +ntop = Wr.fit.le(ns, Nat.add(n, t), top, fit)
  +tt = K.le.trans(t, Nat.add(n, t), top, L.le.up(n, t), ntop)
  +tu = K.le.sub(t, top, tt)
  +eu = Equal.trans(Nat, Nat.add(u, t), Nat.add(t, u), top, K.add.comm(u, t), tu)
  +ex = Equal.trans(Nat, Nat.add(x, d), Nat.add(d, x), t, K.add.comm(x, d), K.le.sub(d, t, dt))
  +fq = Mj.cells.low(ns, x, n, d, t, top, u, ex, eu, fit)
  +ages = Yo.join(qs, rest, o2, d, Nat.add(n, d), Nat.add(u, d), fq, shut, L.le.up(n, d))
  +od = L.fst(Sp.Le(o2, d), Sp.Le(d, Nat.add(u, d)), Wr.aged.from(own, o2, Nat.add(u, d), d, ages))
  +ho = high.app(qs, rest, high.fit(qs, Nat.add(n, d), Nat.add(u, d), K.le.trans(4n, d, Nat.add(n, d), K.le.trans(4n, o2, d, four, od), L.le.up(n, d)), fq), high.shut(rest, o2, d, four, shut))
  +s3b = {s3 : Sh.Stays(ks, m2, m3)}
  +s1 = Lm.stays.trans(ks, m1, m2, m3, sm, s3b)
  +s0 = Lm.since.next(0n, o2, ks, was, xs, m1, t, m3, d, st, od, s1, Gw.trans(xs, m1, t, m2, t, m3, d, w1, w2))
  +eq = {K.app.assoc(Sp.Spot, qs, rest, js) : {Kp.app(Kp.app(qs, rest), js) == Kp.app(qs, Kp.app(rest, js)) : Spots()}}
  +seex = sees.of(xs, m1, m3, own, js, ks, d, cj, cl, sj, hk, ho, s1, (%Equal.sym(Spots(), Kp.app(own, js), Kp.app(qs, Kp.app(rest, js)), eq) : Sp.Holds.list(xs, m3, Nil{}, _, d); hx))
  +seez = sees.of(zs, m1, m3, own, js, ks, d, cj, cl, sj, hk, ho, s1, (%Equal.sym(Spots(), Kp.app(own, js), Kp.app(qs, Kp.app(rest, js)), eq) : Sp.Holds.list(zs, m3, Nil{}, _, d); hz))
  +euz = Lw.sub.of(t, cz, top, Equal.trans(Nat, Nat.add(t, cz), Nat.add(cz, t), top, K.add.comm(t, cz), sum))
  +nz = L.le.less(t, n, cz, L.lin([t, n, cz, top], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{3n}}, L.F{L.V{3n}, L.P{L.V{2n}, L.V{0n}}}], (ntop, (L.eq.le(top, Nat.add(cz, t), sum), Unit{})), {==}))
  +ud = K.le.trans(Nat.add(u, d), top, end, (%eu : Sp.Le(Nat.add(u, d), _); K.le.mono(u, d, t, dt)), te)
  (placed.old(us, start, lim, o, o2, placed), (al, (pf, (seex, (f3, (s0, (dense.low(dn, start, lim, o2, d, m3, own, ks, zs, u, fr, seez, euz, n, nz, xs, pz),
    (pg, (c, (ok, (({==}, ({==}, ages)), (ud, (Wr.fit.le(qs, Nat.add(n, d), Nat.add(u, d), fq), bound.of(y, lq, g, full, xs, ys, a, t, top, b, o, z, end, co, bd, asks, lt, few, tt, tens))))))))))))))
