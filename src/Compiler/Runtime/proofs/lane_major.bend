# collector of a lane: Major.code
# ===============================
#
# As gc_major.bend. b is where the cells that move start, and d where they go. Outside of a stop d is b: the young cells of the old
# space of this lane move. In a stop b is the start of the memory, and all cells of all lanes go to the place of the old space of
# one lane. The shown cells ks stay outside of a stop. In a stop there are none that stay.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./gc_move.bend as Mv
import ./gc_slide.bend as Sl
import ./gc_major.bend as Mj
import ./gc_room.bend as Rm
import ./lane_regs.bend as R
import ./lane_room.bend as Lm

# Places
# ------

# where the cells go that move from b on
def Dest(+y: Rt.Layout, +b: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(b, Rt.Layout.start(y)), Rt.Layout.old(y), b)

# where the old space starts then
def Olds(+y: Rt.Layout, +b: Nat, +o: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(b, o), Dest(y, b), o)

def Moved.places(+y: Rt.Layout, +b: Nat, q: R.Places) -> R.Places:
  match q:
    case R.Places{start, lim, +old}:
      R.Places{start, lim, Olds(y, b, old)}

# the registers from 8 on: the place old, and no gaps
def With.gaps(us: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Nt.Wds.set(us, 6n, Nt.Wd.num{0n})

def With.old(us: List<&2, Nt.Wd>, o: Nat) -> List<&2, Nt.Wd>:
  Nt.Wds.set(us, 5n, Nt.Wd.adr{o})

# Code
# ----

def Exp.old() -> Nt.Exp:
  Nt.Exp.reg{Rl.Reg.old()}

# where the cells go; b is the local 4
def Exp.dest(+y: Rt.Layout) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.eq{}, Rt.L(4n), Rt.A(Rt.Layout.start(y)), Rt.A(Rt.Layout.old(y)), Rt.L(4n)}

def Exp.half() -> Nt.Exp:
  Rt.Op1(Nt.Op.half{}, Rt.Span(Exp.old(), Rt.Reg(Nt.Reg.top())))

def Exp.wide(+y: Rt.Layout) -> Nt.Exp:
  Rt.Plus(Rt.Plus(Rt.Reg(Nt.Reg.top()), Rt.Add(Rt.L(9n), Rt.L(9n))), Nt.Exp.if{Nt.Test.lt{}, Rt.N(Rt.Layout.slack(y)), Exp.half(), Exp.half(), Rt.N(Rt.Layout.slack(y))})

def Code.low(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.let{Rt.Span(Rt.L(3n), Rt.Reg(Nt.Reg.top())), Nt.Ins.set{Nt.Reg.top(), Rt.Plus(Exp.dest(y), Rt.L(9n)),
    Nt.Ins.set{Nt.Reg.full(), Nt.Exp.if{Nt.Test.eq{}, Rt.L(4n), Exp.old(), Rt.Plus(Rt.Plus(Rt.Reg(Nt.Reg.top()), Rt.Op1(Nt.Op.half{}, Rt.L(9n))), Rt.N(Rt.Layout.slack(y))), Rt.Reg(Nt.Reg.full())},
      Nt.Ins.set{Rl.Reg.old(), Nt.Exp.if{Nt.Test.eq{}, Rt.L(4n), Exp.old(), Exp.dest(y), Exp.old()}, Nt.Ins.set{Nt.Reg.from(), Exp.dest(y),
        Nt.Ins.set{Nt.Reg.to(), Exp.wide(y), Rt.Go(Rt.Rt.room(), [Exp.dest(y), Rt.L(2n)])}}}}}}

def Code.scan(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.top(), Rt.Plus(Rt.L(3n), Rt.L(1n)), Nt.Ins.set{Nt.Reg.to(), Rt.L(3n), Nt.Ins.set{Rl.Reg.gaps(), Rt.N(0n),
    Nt.Ins.call{Rt.Rt.scan(), [Rt.L(3n)], Nt.Ins.call{Rt.Rt.slide(), [Rt.L(3n), Exp.dest(y)], Code.low(y)}}}}}

# Rl.Major.code, which sets Reg.from too: after a stop the old space starts at another place
def Code.major(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.top()), Nt.Ins.let{Rt.Reg(Nt.Reg.from()),
    Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.Plus(Rt.L(3n), Rt.L(1n)), Rl.Exp.held(Rt.L(4n)))], Rt.If1(Nt.Test.none{}, Rt.L(5n), Rt.Ret(Nt.Wd.none{}),
      Nt.Ins.call{Rt.Rt.copy(), [Rt.L(0n), Rt.L(3n), Rt.L(1n)], Code.scan(y)})}}}

def Major.fun(+y: Rt.Layout) -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.major()}, 3n, Code.major(y)}

# the code c ends a collection that started with the engine g; vs: the registers from 8 on at the end
def Ends(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +m0: List<&2, Nt.Wd>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +vs: List<&2, Nt.Wd>, +c: Nt.Ins, +k: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And(D.Does(c, k, ls, s, fs, R.Res.wide(Rm.Got.res(e), vs)), Lm.Got.is(y, q, lq, fl, dn, ks, m0, g, xs, a, e)))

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
