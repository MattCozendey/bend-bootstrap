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
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_young.bend as Yo
import ./gc_marks.bend as Mk
import ./gc_reach.bend as Re
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./gc_move.bend as Mv
import ./gc_slide.bend as Sl
import ./gc_major.bend as Mj
import ./gc_room.bend as Rm
import ./lane_regs.bend as R
import ./lane_room.bend as Lm
import ./lane_shown.bend as Sh
import ../../../Shared/proofs/nums.bend as Nu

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

# The places after the slide
# --------------------------

def May() -> Data:
  Maybe<&2, Nt.Wd>

def Dest.exp(+y: Rt.Layout, +b: Nat) -> May():
  Nt.Exp.if.run(Some{Nat.is_eq(b, Rt.Layout.start(y))}, Some{Nt.Wd.adr{Rt.Layout.old(y)}}, Some{Nt.Wd.adr{b}})

def dest.exp(+y: Rt.Layout, +b: Nat) -> {Dest.exp(y, b) == Some{Nt.Wd.adr{Dest(y, b)}} : May()}:
  pick.adr(Nat.is_eq(b, Rt.Layout.start(y)), Rt.Layout.old(y), b)

def top.exp(+y: Rt.Layout, +b: Nat, +u: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ue: Sp.Le(Nat.add(u, Dest(y, b)), end)) -> {Nt.Exp.op.run(Nt.Op.plus{}, Dest.exp(y, b), Some{Nt.Wd.num{u}}) == Some{Nt.Wd.adr{Nat.add(u, Dest(y, b))}} : May()}:
  %Equal.sym(May(), Dest.exp(y, b), Some{Nt.Wd.adr{Dest(y, b)}}, dest.exp(y, b)) : {Nt.Exp.op.run(Nt.Op.plus{}, _, Some{Nt.Wd.num{u}}) == Some{Nt.Wd.adr{Nat.add(u, Dest(y, b))}} : May()}
  O.plus(Dest(y, b), u, Ft.below(Nat.add(u, Dest(y, b)), end, c, ue))

def full.exp(+y: Rt.Layout, +us: List<&2, Nt.Wd>, +b: Nat, +o: Nat, +d: Nat, +u: Nat, +full: Nat, eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}, e: {Mj.Far.exp(y, d, u) == Some{Nt.Wd.adr{Mj.Far(y, d, u)}} : May()}) ->
  {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.adr{b}}, Nt.Wds.get(us, 5n)), Mj.Far.exp(y, d, u), Some{Nt.Wd.adr{full}}) == Some{Nt.Wd.adr{Full.of(y, b, o, d, u, full)}} : May()}:
  %Equal.sym(May(), Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{o}}, eo) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.adr{b}}, _), Mj.Far.exp(y, d, u), Some{Nt.Wd.adr{full}}) == Some{Nt.Wd.adr{Full.of(y, b, o, d, u, full)}} : May()}
  %Equal.sym(May(), Mj.Far.exp(y, d, u), Some{Nt.Wd.adr{Mj.Far(y, d, u)}}, e) : {Nt.Exp.if.run(Some{Nat.is_eq(b, o)}, _, Some{Nt.Wd.adr{full}}) == Some{Nt.Wd.adr{Full.of(y, b, o, d, u, full)}} : May()}
  pick.adr(Nat.is_eq(b, o), Mj.Far(y, d, u), full)

def olds.exp(+y: Rt.Layout, +us: List<&2, Nt.Wd>, +b: Nat, +o: Nat, eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}) ->
  {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.adr{b}}, Nt.Wds.get(us, 5n)), Dest.exp(y, b), Nt.Wds.get(us, 5n)) == Some{Nt.Wd.adr{Olds(y, b, o)}} : May()}:
  %Equal.sym(May(), Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{o}}, eo) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.eq{}, Some{Nt.Wd.adr{b}}, _), Dest.exp(y, b), _) == Some{Nt.Wd.adr{Olds(y, b, o)}} : May()}
  %Equal.sym(May(), Dest.exp(y, b), Some{Nt.Wd.adr{Dest(y, b)}}, dest.exp(y, b)) : {Nt.Exp.if.run(Some{Nat.is_eq(b, o)}, _, Some{Nt.Wd.adr{o}}) == Some{Nt.Wd.adr{Olds(y, b, o)}} : May()}
  pick.adr(Nat.is_eq(b, o), Dest(y, b), o)

def Half.of(+x: Nat, w: May()) -> May():
  Nt.Exp.op.run(Nt.Op.half{}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{x}}, w), Some{Hd.any()})

def wide.exp(+y: Rt.Layout, +us: List<&2, Nt.Wd>, +o: Nat, +d: Nat, +u: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +ue: Sp.Le(u, end), +te: Sp.Le(Nat.add(u, d), end), +ot: Sp.Le(o, Nat.add(u, d)),
  eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(u, d)}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}, Half.of(Nat.add(u, d), Nt.Wds.get(us, 5n))),
    Half.of(Nat.add(u, d), Nt.Wds.get(us, 5n)), Some{Nt.Wd.num{Rt.Layout.slack(y)}})) == Some{Nt.Wd.adr{Wide(y, o, d, u)}} : May()}:
  %Equal.sym(May(), Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{o}}, eo) : {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(u, d)}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}, Half.of(Nat.add(u, d), _)),
    Half.of(Nat.add(u, d), _), Some{Nt.Wd.num{Rt.Layout.slack(y)}})) == Some{Nt.Wd.adr{Wide(y, o, d, u)}} : May()}
  wider.exp(y, o, Nat.add(u, d), u, end, c, slack, K.le.trans(u, end, Nat.add(end, end), ue, K.le.add(end, end)), te, ot)

def args.exp(+y: Rt.Layout, +b: Nat, +a: Nat) -> {Nt.Wds.cons(Dest.exp(y, b), Some{[Nt.Wd.num{a}]}) == Some{[Nt.Wd.adr{Dest(y, b)}, Nt.Wd.num{a}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(May(), Dest.exp(y, b), Some{Nt.Wd.adr{Dest(y, b)}}, dest.exp(y, b)) : {Nt.Wds.cons(_, Some{[Nt.Wd.num{a}]}) == Some{[Nt.Wd.adr{Dest(y, b)}, Nt.Wd.num{a}]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

# the old space after the slide
def Low.rest(+y: Rt.Layout, +b: Nat, +o: Nat, +u: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Rm.Rest:
  Rm.Rest{Nt.Wd.adr{Dest(y, b)}, Nt.Wd.adr{Wide(y, Olds(y, b, o), Dest(y, b), u)}, Nat.add(u, Dest(y, b)), Full.of(y, b, o, Dest(y, b), u, full), end, next}

# the registers while the cells from b to t move
def Regs.major(+start: Nat, +lim: Nat, +b: Nat, +t: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Sp.Regs:
  Sp.Regs{start, lim, Nt.Wd.adr{b}, Nt.Wd.adr{t}, top, full, end, next}

def major.low(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +m0: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +t: Nat, +b: Nat, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +m: List<&2, Nt.Wd>, +top: Nat,
  +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +xs: Sp.Tree, +c: Ft.Cap(Sp.Pages.most(), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +tt: Sp.Le(t, top), +te: Sp.Le(top, end), +ue: Sp.Le(Nat.add(Nat.sub(top, t), Dest(y, b)), end),
  +od: Sp.Le(Olds(y, b, o), Dest(y, b)), eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()},
  rm: Lm.Roomed(y, R.Places{start, lim, Olds(y, b, o)}, lq, fl, dn, ks, m0, k, Dest(y, b), a, m, Low.rest(y, b, o, Nat.sub(top, t), full, end, next), g, With.old(us, Olds(y, b, o)), xs, fs)) ->
  Ends(y, R.Places{start, lim, Olds(y, b, o)}, lq, fl, dn, ks, m0, g, xs, a, With.old(us, Olds(y, b, o)), Code.low(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6, w7, w8], Lm.St(m, Regs.major(start, lim, b, t, top, full, end, next), g, us), fs):
  (+e, (run, got)) = rm
  +u = Nat.sub(top, t)
  +d = Dest(y, b)
  +uu = K.le.trans(u, top, end, Sl.sub.le(top, t, tt), te)
  +eo1 = {eo : {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}}
  (e, ((Nt.Wd.num{u}, (O.span(top, t, tt, Ft.below(u, end, c, uu)), (Nt.Wd.adr{Nat.add(u, d)}, (top.exp(y, b, u, end, c, ue), (Nt.Wd.adr{Full.of(y, b, o, d, u, full)}, (full.exp(y, us, b, o, d, u, full, eo1, Mj.far.exp(y, d, u, end, c, slack, uu, ue)),
    (Nt.Wd.adr{Olds(y, b, o)}, (olds.exp(y, us, b, o, eo1), (Nt.Wd.adr{d}, (dest.exp(y, b), (Nt.Wd.adr{Wide(y, Olds(y, b, o), d, u)}, (wide.exp(y, With.old(us, Olds(y, b, o)), Olds(y, b, o), d, u, end, c, slack, uu, ue, K.le.trans(Olds(y, b, o), d, Nat.add(u, d), od, L.le.up(u, d)), get.set(us, 5n, Nt.Wd.adr{Olds(y, b, o)})),
      ([Nt.Wd.adr{d}, Nt.Wd.num{a}], (args.exp(y, b, a), run)))))))))))))), got))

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

def stays.trans(+ks: Spots(), +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +o: List<&2, Nt.Wd>, a: Sh.Stays(ks, m, n), b: Sh.Stays(ks, n, o)) -> Sh.Stays(ks, m, o):
  (sa, ba) = a
  (sb, bb) = b
  (Kp.same.trans(ks, m, n, o, sa, sb), Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, o, Rt.Bottom.frame()), Hp.Mem.words(2n, n, Rt.Bottom.frame()), Hp.Mem.words(2n, m, Rt.Bottom.frame()), bb, ba))

# Memory of one lane
# ------------------

# what is known only when memory is counted: then nothing goes to another place, the places are those of the layout, and the cells ys, with the roots, have room below t
def Counted(lq: Sp.Lim, +y: Rt.Layout, +ys: Spots(), +n: Nat, +b: Nat, +o: Nat, +t: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, _}:
      Sp.And({Dest(y, b) == b : Nat}, Sp.And({o == Rt.Layout.old(y) : Nat}, Sp.Le(Nat.add(Mk.Size(ys), Nat.add(n, b)), t)))

# the bounds after the slide
def bound.of(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +full: Nat, +xs: Sp.Tree, +ys: Spots(), +a: Nat, +t: Nat, +top: Nat, +b: Nat, +o: Nat, +end: Nat, co: Counted(lq, y, ys, Sp.Tree.count(xs), b, o, t), bd: Re.Bound(y, lq, g, full), k: Sp.Lim.asks(lq, xs, a), lt: Mj.Later(y, lq, b, a, t, end),
  +tt: Sp.Le(t, top), +tens: Sp.Le(top, Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t))), +le: Sp.Le(top, Nat.add(Sp.Tree.words(xs), Nat.add(Sp.Tree.count(xs), t))), +few: Sp.Le(Sp.Tree.count(xs), Nu.n40())) ->
  Mj.Low.bound(y, lq, g, a, Dest(y, b), Nat.sub(top, t), Full.of(y, b, o, Dest(y, b), Nat.sub(top, t), full), end):
  match lq co bd k lt:
    case Sp.Lim.none{} _ _ _ _:
      (Unit{}, Unit{})
    case Sp.Lim.most{+l, +a0} Tuple{+ed, Tuple{+eo, +sz}} +bd0 +k0 +lt0:
      +u = Nat.sub(top, t)
      +q = {Sp.Lim.most{l, a0} : Sp.Lim}
      +tu = K.le.sub(t, top, tt)
      +ub = Mj.under.le(u, t, top, Mk.Size(ys), Sp.Tree.count(xs), b, L.le.eq(Nat.add(u, t), top, Equal.trans(Nat, Nat.add(u, t), Nat.add(t, u), top, K.add.comm(u, t), tu)), tens, sz)
      %Equal.sym(Nat, Dest(y, b), b, ed) : Mj.Low.bound(y, q, g, a, _, u, Full.of(y, b, o, _, u, full), end)
      %Equal.sym(Nat, o, Rt.Layout.old(y), eo) : Mj.Low.bound(y, q, g, a, b, u, Full.of(y, b, _, b, u, full), end)
      Mj.bound.low(Nat.is_eq(b, Rt.Layout.old(y)), y, q, g, full, xs, a, t, top, b, u, end, bd0, k0, lt0, {==}, L.le.eq(Nat.add(t, u), top, tu), le, few, ub)
