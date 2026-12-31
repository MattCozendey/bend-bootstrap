# collector of a lane: the code of Rt.alloc in parts
# ==================================================
#
# As gc_bytes.bend, with the start of the old space in a register of the lane.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ../../Select/impl.bend as Sel
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_move.bend as Mv
import ./gc_funs.bend as Fu
import ./gc_steps.bend as St
import ./gc_code.bend as Co
import ./gc_tidy.bend as Ti
import ./gc_free.bend as Fe
import ./gc_slide.bend as Sl
import ./gc_bytes.bend as By
import ./lane_regs.bend as R
import ./lane_low.bend as Low
import ./lane_tidy.bend as Lt
import ./lane_room.bend as Lm
import ./lane_major.bend as M
import ./lane_reserve.bend as Rv
import ./lane_whole.bend as W

def Words() -> Data:
  List<&2, Nt.Wd>

def May() -> Data:
  Maybe<&2, Nt.Wd>

def Funs() -> Data:
  List<&2, Nt.Fun>

# Code
# ----

# old: where the old space starts; c0: the address 0
def Exp.stale(+y: Rt.Layout, +c0: Nt.Exp, +old: Nt.Exp) -> Nt.Exp:
  +from = {Rt.Reg(Nt.Reg.from()) : Nt.Exp}
  +half = {Rt.Op1(Nt.Op.half{}, Nt.Exp.op{Nt.Op.add{}, Rt.Span(c0, from), Rt.N(Rt.Layout.old(y))}) : Nt.Exp}
  Nt.Exp.if{Nt.Test.lt{}, Nt.Exp.if{Nt.Test.eq{}, Rt.L(0n), Rt.N(0n), from, Rt.Plus(c0, half)}, Rt.Reg(Nt.Reg.full()), from, old}

def Exp.wide(+y: Rt.Layout, +old: Nt.Exp, +u: Nt.Exp) -> Nt.Exp:
  +h = {Rt.Op1(Nt.Op.half{}, Rt.Span(old, Rt.Reg(Nt.Reg.top()))) : Nt.Exp}
  Rt.Plus(Rt.Plus(Rt.Reg(Nt.Reg.top()), Nt.Exp.op{Nt.Op.add{}, u, u}), Nt.Exp.if{Nt.Test.lt{}, Rt.N(Rt.Layout.slack(y)), h, h, Rt.N(Rt.Layout.slack(y))})

# sl: the address up to which the old space is small
def Exp.settled(+old: Nt.Exp, +sl: Nt.Exp) -> Nt.Exp:
  +top = {Rt.Reg(Nt.Reg.top()) : Nt.Exp}
  Nt.Exp.if{Nt.Test.lt{}, top, sl, old, top}

def Make.last(+y: Rt.Layout, +old: Nt.Exp, +sl: Nt.Exp) -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.op{Nt.Op.add{}, Rt.Span(Rt.Reg(Nt.Reg.from()), Rt.Reg(Nt.Reg.top())), Nt.Exp.op{Nt.Op.add{}, Rt.L(0n), Rt.L(0n)}}, Nt.Ins.set{Nt.Reg.to(), Exp.wide(y, old, Rt.L(4n)),
    Nt.Ins.set{Nt.Reg.from(), Exp.settled(old, sl), Nt.Ins.set{Nt.Reg.next(), Nt.Exp.load{Rt.L(3n), 0n}, Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(5n), Rt.L(1n)), Nt.Ins.ret{Rt.L(5n)}}}}}}}

def Make.found(+y: Rt.Layout, +old: Nt.Exp, +sl: Nt.Exp) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(3n), Rt.Ret(Nt.Wd.none{}), Make.last(y, old, sl))

def Make.gather(+y: Rt.Layout, +c0: Nt.Exp, +old: Nt.Exp, +sl: Nt.Exp) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.tidy(), [Rt.L(2n), Rt.N(1n), Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.add{}, Rt.L(0n), Rt.L(0n)}, Rt.L(1n)}, c0], Make.found(y, old, sl)}

def Make.staled(+y: Rt.Layout, +c0: Nt.Exp, +old: Nt.Exp, +sl: Nt.Exp) -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.from(), Exp.stale(y, c0, old), Nt.Ins.set{Nt.Reg.to(), c0, Make.gather(y, c0, old, sl)}}

def Make.stored(+y: Rt.Layout, +c0: Nt.Exp, +old: Nt.Exp, +sl: Nt.Exp) -> Nt.Ins:
  Nt.Ins.store{Rt.L(2n), 0n, Rt.Reg(Nt.Reg.next()), Make.staled(y, c0, old, sl)}

def Make.saved(+y: Rt.Layout, +c0: Nt.Exp, +old: Nt.Exp, +sl: Nt.Exp) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(2n), Rt.Ret(Nt.Wd.none{}), Make.stored(y, c0, old, sl))

def Make.reserve(+y: Rt.Layout, +c0: Nt.Exp, +old: Nt.Exp, +sl: Nt.Exp) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.reserve(), [Rt.N(1n)], Make.saved(y, c0, old, sl)}

def Make.alloc(+y: Rt.Layout, +c0: Nt.Exp, +old: Nt.Exp, +sl: Nt.Exp) -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.alloc()}, 1n, Rt.Lt(Rt.N(Rt.Layout.input(y)), Rt.L(0n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.let{Rt.Op1(Nt.Op.words{}, Rt.L(0n)), Make.reserve(y, c0, old, sl)})}

# those of a lane
def Old() -> Nt.Exp:
  Nt.Exp.reg{Rl.Reg.old()}

def Slack.end(+y: Rt.Layout) -> Nat:
  Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y))

def Slack.at(+y: Rt.Layout) -> Nt.Exp:
  Rl.Place.of(y, Slack.end(y))

def Code.last(+y: Rt.Layout) -> Nt.Ins:
  Make.last(y, Old(), Slack.at(y))

def Code.found(+y: Rt.Layout) -> Nt.Ins:
  Make.found(y, Old(), Slack.at(y))

def Code.gather(+y: Rt.Layout) -> Nt.Ins:
  Make.gather(y, Rt.A(0n), Old(), Slack.at(y))

def Code.staled(+y: Rt.Layout) -> Nt.Ins:
  Make.staled(y, Rt.A(0n), Old(), Slack.at(y))

def Code.stored(+y: Rt.Layout) -> Nt.Ins:
  Make.stored(y, Rt.A(0n), Old(), Slack.at(y))

def Code.saved(+y: Rt.Layout) -> Nt.Ins:
  Make.saved(y, Rt.A(0n), Old(), Slack.at(y))

def Code.reserve(+y: Rt.Layout) -> Nt.Ins:
  Make.reserve(y, Rt.A(0n), Old(), Slack.at(y))

def Alloc.fun(+y: Rt.Layout) -> Nt.Fun:
  Make.alloc(y, Rt.A(0n), Old(), Slack.at(y))

def alloc.at(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> {Rl.Fun.of(Rt.Fun.alloc(y), y) == Alloc.fun(y) : Nt.Fun}:
  %Lt.place.old(y, fine) : {Rl.Fun.of(Rt.Fun.alloc(y), y) == Make.alloc(y, Rt.A(0n), _, Slack.at(y)) : Nt.Fun}
  %Low.place.low(0n, y, 9n, {==}, Low.fine.high(y, fine)) : {Rl.Fun.of(Rt.Fun.alloc(y), y) == Make.alloc(y, _, Rl.Place.of(y, Rt.Layout.old(y)), Slack.at(y)) : Nt.Fun}
  {==}

def found.alloc(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: Funs(), +new: Sp.Funs.in(W.Funs(y), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Alloc.fun(y)} : Maybe<&2, Nt.Fun>}:
  %alloc.at(y, fine) : {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{_} : Maybe<&2, Nt.Fun>}
  Fu.find(W.Funs(y), Nu.n23(), Rl.Fun.of(Rt.Fun.alloc(y), y), fs, new, {==})

def Alloc(+k: Nat, +b: Nat, +s: Nt.State, +fs: Funs()) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{b}], s, fs)

# Up to the first call
# --------------------

def alloc.start(+p: Nat, +y: Rt.Layout, +fs: Funs(), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Alloc.fun(y)} : Maybe<&2, Nt.Fun>}, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(),
  +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end)) -> {Alloc(1n+p, b, Lm.St(m, r, g, us), fs) == Nt.Ins.run(1n+p, Code.reserve(y), By.Ls(b, []), Lm.St(m, r, g, us), fs) : Nt.Res}:
  +s = Lm.St(m, r, g, us)
  +d = {Nt.Ins.let{Rt.Op1(Nt.Op.words{}, Rt.L(0n)), Code.reserve(y)} : Nt.Ins}
  +res = Nt.Ins.run(1n+p, Code.reserve(y), By.Ls(b, []), s, fs)
  Equal.trans(Nt.Res, Alloc(1n+p, b, s, fs), Nt.Ins.run(1n+p, D.Fun.body(Alloc.fun(y)), [Nt.Wd.num{b}], s, fs), res, St.fun.code(Alloc.fun(y), 1n+p, [Nt.Wd.num{b}], s, fs, found, {==}),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, D.Fun.body(Alloc.fun(y)), [Nt.Wd.num{b}], s, fs), Nt.Ins.run(1n+p, d, [Nt.Wd.num{b}], s, fs), res,
      St.if.no(p, Nt.Test.lt{}, Rt.N(Rt.Layout.input(y)), Rt.L(0n), Rt.Ret(Nt.Wd.none{}), d, [Nt.Wd.num{b}], s, fs, O.less.no(Rt.Layout.input(y), b, le)),
      By.let.step(p, Rt.Op1(Nt.Op.words{}, Rt.L(0n)), Code.reserve(y), [Nt.Wd.num{b}], s, fs, Nt.Wd.num{Nt.Byte.words(b)},
        O.fit.yes(Nt.Wd.num{Nt.Byte.words(b)}, Nt.Nat.fits(Nt.Byte.words(b)), Ft.asked(Nt.Byte.words(b), end, c, By.sum.one(b, U32.to_nat(Sp.Ask.most()), small))))))

# an input that is too large is refused
def large.run(+p: Nat, +y: Rt.Layout, +fs: Funs(), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Alloc.fun(y)} : Maybe<&2, Nt.Fun>}, +b: Nat, +lt: Sp.Le(1n+Rt.Layout.input(y), b), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words()) ->
  {Alloc(1n+p, b, Lm.St(m, r, g, us), fs) == Nt.Res.ret{Nt.Wd.none{}, Lm.St(m, r, g, us)} : Nt.Res}:
  +s = Lm.St(m, r, g, us)
  Equal.trans(Nt.Res, Alloc(1n+p, b, s, fs), Nt.Ins.run(1n+p, D.Fun.body(Alloc.fun(y)), [Nt.Wd.num{b}], s, fs), Nt.Res.ret{Nt.Wd.none{}, s}, St.fun.code(Alloc.fun(y), 1n+p, [Nt.Wd.num{b}], s, fs, found, {==}),
    St.if.yes(p, Nt.Test.lt{}, Rt.N(Rt.Layout.input(y)), Rt.L(0n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.let{Rt.Op1(Nt.Op.words{}, Rt.L(0n)), Code.reserve(y)}, [Nt.Wd.num{b}], s, fs, O.less.yes(Rt.Layout.input(y), b, lt)))

def alloc.none(+p: Nat, +y: Rt.Layout, +fs: Funs(), +b: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +t: Nt.State, h: {Rv.Reserve(p, 1n, m, r, g, us, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.reserve(y), By.Ls(b, []), Lm.St(m, r, g, us), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}:
  +ls = By.Ls(b, [Nt.Wd.none{}])
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.reserve(y), By.Ls(b, []), Lm.St(m, r, g, us), fs), Nt.Ins.run(1n+p, Code.saved(y), ls, t, fs), Nt.Res.ret{Nt.Wd.none{}, t},
    St.call.step(p, Rt.Rt.reserve(), [Rt.N(1n)], Code.saved(y), By.Ls(b, []), Lm.St(m, r, g, us), fs, [Nt.Wd.num{1n}], Nt.Wd.none{}, t, {==}, h),
    Co.none.ends(p, ls, 2n, Nt.Wd.none{}, Code.stored(y), t, fs, {==}))

def alloc.more(+p: Nat, +y: Rt.Layout, +fs: Funs(), +b: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), h: {Rv.Reserve(p, 1n, m, r, g, us, fs) == Nt.Res.more{} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.reserve(y), By.Ls(b, []), Lm.St(m, r, g, us), fs) == Nt.Res.more{} : Nt.Res}:
  St.call.more(p, Rt.Rt.reserve(), [Rt.N(1n)], Code.saved(y), By.Ls(b, []), Lm.St(m, r, g, us), fs, [Nt.Wd.num{1n}], {==}, h)

# The word in Reg.next, and Reg.from
# ----------------------------------

def store(+m: Words(), r: Sp.Regs, +g: Hp.Eng, +us: Words(), +end: Nat, +a: Nat, +w: Nt.Wd, e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, h: Sp.Le(1n+a, end), two: Sp.Le(2n, a)) ->
  {Nt.State.store(Lm.St(m, r, g, us), a, w) == Some{Lm.St(Nt.Wds.set(m, a, w), r, g, us)} : Maybe<&2, Nt.State>}:
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +en, +next}:
      +r0 = {Sp.Regs{hp, lim, from, to, top, full, en, next} : Sp.Regs}
      %Equal.sym(Bool, Nt.Mem.has(a, Hp.Eng.pages(g)), True{}, K.le.lt(a, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), (%e : Sp.Le(1n+a, _); h : Sp.Le(1n+a, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))))) :
        {Nt.State.store.if(_ && Bool.not(Nat.is_eq(a, Nt.Flat.at())), a, w, m, List.append(&2, Nt.Wd, Sp.Regs.words(r0), us), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) == Some{Lm.St(Nt.Wds.set(m, a, w), r0, g, us)} : Maybe<&2, Nt.State>}
      %Equal.sym(Bool, Nat.is_eq(a, Nt.Flat.at()), False{}, O.not.flat(a, two)) :
        {Nt.State.store.if(Bool.not(_), a, w, m, List.append(&2, Nt.Wd, Sp.Regs.words(r0), us), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) == Some{Lm.St(Nt.Wds.set(m, a, w), r0, g, us)} : Maybe<&2, Nt.State>}
      {==}

def alloc.store(+p: Nat, +y: Rt.Layout, +fs: Funs(), +b: Nat, +at: Nat, +m: Words(), r1: Sp.Regs, +h: Hp.Eng, +us: Words(), +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +le: Sp.Le(1n+at, end), +two: Sp.Le(2n, at)) ->
  {Nt.Ins.run(1n+p, Code.stored(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(m, r1, h, us), fs) ==
    Nt.Ins.run(1n+p, Code.staled(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(Nt.Mem.put([Sp.Regs.next(r1)], m, at), r1, h, us), fs) : Nt.Res}:
  match r1:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +en, +next}:
      +r0 = {Sp.Regs{hp, lim, from, to, top, full, en, next} : Sp.Regs}
      +ls = By.Ls(b, [Nt.Wd.adr{at}])
      +t = Lm.St(Nt.Wds.set(m, at, next), r0, h, us)
      D.adr.to(Some{at}, at, a => Nt.Res.word(Some{next}, w => Nt.Res.state(Nt.State.store(Lm.St(m, r0, h, us), a, w), s2 => Nt.Ins.run(1n+p, Code.staled(y), ls, s2, fs))), Nt.Ins.run(1n+p, Code.staled(y), ls, t, fs), {==},
        D.state.to(Nt.State.store(Lm.St(m, r0, h, us), at, next), t, s2 => Nt.Ins.run(1n+p, Code.staled(y), ls, s2, fs), Nt.Ins.run(1n+p, Code.staled(y), ls, t, fs), store(m, r0, h, us, end, at, next, pg, le, two), {==}))

# where the young cells start for this collection, when the old space starts at o
def Stale.from(+y: Rt.Layout, +o: Nat, +n: Nat, +f: Nat, +full: Nat) -> Nat:
  Bool.pick(Nat, By.Stale.keeps(y, n, f, full), f, o)

def stale.exp(+y: Rt.Layout, +o: Nat, +n: Nat, +xs: Words(), +m: Words(), +hp: Nat, +lim: Nat, +f: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +h: Hp.Eng, +us: Words(), +eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +fe: Sp.Le(f, end), +oe: Sp.Le(Rt.Layout.old(y), end)) ->
  {Nt.State.exp(Lm.St(m, Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next}, h, us), Exp.stale(y, Rt.A(0n), Old()), Con{Nt.Wd.num{n}, xs}) == Some{Nt.Wd.adr{Stale.from(y, o, n, f, full)}} : May()}:
  +e = Nat.is_eq(n, 0n)
  +hf = By.Stale.half(y, f)
  +res = {Some{Nt.Wd.adr{Stale.from(y, o, n, f, full)}} : May()}
  %Equal.sym(May(), Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{o}}, eo) :
    {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Nt.Exp.if.run(Some{e}, Some{Nt.Wd.adr{f}}, By.Half.exp(y, f)), Some{Nt.Wd.adr{full}}), Some{Nt.Wd.adr{f}}, _) == res : May()}
  %Equal.sym(May(), By.Half.exp(y, f), Some{Nt.Wd.adr{hf}}, By.half.exp(y, f, end, c, fe, oe)) :
    {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Nt.Exp.if.run(Some{e}, Some{Nt.Wd.adr{f}}, _), Some{Nt.Wd.adr{full}}), Some{Nt.Wd.adr{f}}, Some{Nt.Wd.adr{o}}) == res : May()}
  %Equal.sym(May(), Nt.Exp.if.run(Some{e}, Some{Nt.Wd.adr{f}}, Some{Nt.Wd.adr{hf}}), Some{Nt.Wd.adr{Bool.pick(Nat, e, f, hf)}}, Fe.pick.run(e, f, hf)) :
    {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.adr{full}}), Some{Nt.Wd.adr{f}}, Some{Nt.Wd.adr{o}}) == res : May()}
  Fe.pick.run(By.Stale.keeps(y, n, f, full), f, o)

def alloc.stale(+p: Nat, +y: Rt.Layout, +o: Nat, +fs: Funs(), +b: Nat, +at: Nat, +m: Words(), +hp: Nat, +lim: Nat, +f: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +h: Hp.Eng, +us: Words(), +eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +fe: Sp.Le(f, end), +oe: Sp.Le(Rt.Layout.old(y), end)) ->
  {Nt.Ins.run(1n+p, Code.staled(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(m, Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next}, h, us), fs) ==
    Nt.Ins.run(1n+p, Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(m, Sp.Regs{hp, lim, Nt.Wd.adr{Stale.from(y, o, b, f, full)}, Nt.Wd.adr{0n}, top, full, en, next}, h, us), fs) : Nt.Res}:
  +ls = By.Ls(b, [Nt.Wd.adr{at}])
  +b2 = Stale.from(y, o, b, f, full)
  +d = {Nt.Ins.set{Nt.Reg.to(), Rt.A(0n), Code.gather(y)} : Nt.Ins}
  +s1 = Lm.St(m, Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next}, h, us)
  +s2 = Lm.St(m, Sp.Regs{hp, lim, Nt.Wd.adr{b2}, to, top, full, en, next}, h, us)
  +s3 = Lm.St(m, Sp.Regs{hp, lim, Nt.Wd.adr{b2}, Nt.Wd.adr{0n}, top, full, en, next}, h, us)
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.staled(y), ls, s1, fs), Nt.Ins.run(1n+p, d, ls, s2, fs), Nt.Ins.run(1n+p, Code.gather(y), ls, s3, fs),
    By.set.step(p, Nt.Reg.from(), Exp.stale(y, Rt.A(0n), Old()), d, ls, s1, fs, Nt.Wd.adr{b2}, stale.exp(y, o, b, [Nt.Wd.num{Nt.Byte.words(b)}, Nt.Wd.adr{at}], m, hp, lim, f, to, top, full, en, next, h, us, eo, end, c, fe, oe)),
    By.set.step(p, Nt.Reg.to(), Rt.A(0n), Code.gather(y), ls, s2, fs, Nt.Wd.adr{0n}, {==}))

def alloc.goes(+p: Nat, +y: Rt.Layout, +o: Nat, +fs: Funs(), +b: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}, +at: Nat, +hp: Nat, +lim: Nat, +f: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +h: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +le: Sp.Le(1n+at, end), +two: Sp.Le(2n, at),
  +c: Ft.Cap(Sp.Pages.most(), end), +fe: Sp.Le(f, end), +oe: Sp.Le(Rt.Layout.old(y), end),
  run: {Rv.Reserve(p, 1n, m, r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{at}, Lm.St(m, Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next}, h, us)} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.reserve(y), By.Ls(b, []), Lm.St(m, r, g, us), fs) ==
    Nt.Ins.run(1n+p, Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(Nt.Mem.put([next], m, at), Sp.Regs{hp, lim, Nt.Wd.adr{Stale.from(y, o, b, f, full)}, Nt.Wd.adr{0n}, top, full, en, next}, h, us), fs) : Nt.Res}:
  +ls = By.Ls(b, [Nt.Wd.adr{at}])
  +r1 = {Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next} : Sp.Regs}
  +m1 = Nt.Mem.put([next], m, at)
  +res = Nt.Ins.run(1n+p, Code.gather(y), ls, Lm.St(m1, Sp.Regs{hp, lim, Nt.Wd.adr{Stale.from(y, o, b, f, full)}, Nt.Wd.adr{0n}, top, full, en, next}, h, us), fs)
  +t = Lm.St(m, r1, h, us)
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.reserve(y), By.Ls(b, []), Lm.St(m, r, g, us), fs), Nt.Ins.run(1n+p, Code.saved(y), ls, t, fs), res,
    St.call.step(p, Rt.Rt.reserve(), [Rt.N(1n)], Code.saved(y), By.Ls(b, []), Lm.St(m, r, g, us), fs, [Nt.Wd.num{1n}], Nt.Wd.adr{at}, t, {==}, run),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.saved(y), ls, t, fs), Nt.Ins.run(1n+p, Code.stored(y), ls, t, fs), res,
      St.if.no(p, Nt.Test.none{}, Rt.L(2n), Sel.Exp.any(), Rt.Ret(Nt.Wd.none{}), Code.stored(y), ls, t, fs, {==}),
      Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.stored(y), ls, t, fs), Nt.Ins.run(1n+p, Code.staled(y), ls, Lm.St(m1, r1, h, us), fs), res, alloc.store(p, y, fs, b, at, m, r1, h, us, end, pg, le, two),
        alloc.stale(p, y, o, fs, b, at, m1, hp, lim, f, to, top, full, en, next, h, us, eo, end, c, fe, oe))))

# The second call
# ---------------

def alloc.exps(+b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words()) ->
  {Nt.State.exps(Lm.St(m, r, g, us), By.Code.args(), By.Ls(b, [Nt.Wd.adr{at}])) == Some{Ti.Words(at, 1n, Sp.Alloc.words(b), 0n)} : Maybe<&2, Words()>}:
  +w = Nt.Byte.words(b)
  +p1 = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{b}, Nt.Wd.num{b})
  By.four(Some{Nt.Wd.adr{at}}, Some{Nt.Wd.num{1n}}, Nt.Exp.op.run(Nt.Op.add{}, p1, Some{Nt.Wd.num{w}}), Some{Nt.Wd.adr{0n}}, Nt.Wd.adr{at}, Nt.Wd.num{1n}, Nt.Wd.num{Sp.Alloc.words(b)}, Nt.Wd.adr{0n}, {==}, {==},
    Mv.with(Nt.Op.add{}, p1, Nt.Wd.num{Nat.add(b, b)}, Nt.Wd.num{w}, Some{Nt.Wd.num{Sp.Alloc.words(b)}}, O.add(b, b, Ft.asked(Nat.add(b, b), end, c, By.sum.two(b, U32.to_nat(Sp.Ask.most()), small))),
      O.add(Nat.add(b, b), w, Ft.asked(Nat.add(w, Nat.add(b, b)), end, c, By.sum.all(b, U32.to_nat(Sp.Ask.most()), small)))), {==})

def Tidy(+k: Nat, +at: Nat, +a: Nat, +s: Nt.State, +fs: Funs()) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(at, 1n, a, 0n), s, fs)

def found.more(+p: Nat, +y: Rt.Layout, +fs: Funs(), +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(),
  h: {Tidy(p, at, Sp.Alloc.words(b), Lm.St(m, r, g, us), fs) == Nt.Res.more{} : Nt.Res}) -> {Nt.Ins.run(1n+p, Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(m, r, g, us), fs) == Nt.Res.more{} : Nt.Res}:
  St.call.more(p, Rt.Rt.tidy(), By.Code.args(), Code.found(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(m, r, g, us), fs, Ti.Words(at, 1n, Sp.Alloc.words(b), 0n), alloc.exps(b, small, end, c, at, m, r, g, us), h)

def found.step(+p: Nat, +y: Rt.Layout, +fs: Funs(), +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +w: Nt.Wd, +t: Nt.State,
  h: {Tidy(p, at, Sp.Alloc.words(b), Lm.St(m, r, g, us), fs) == Nt.Res.ret{w, t} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(m, r, g, us), fs) == Nt.Ins.run(1n+p, Code.found(y), By.Ls(b, [Nt.Wd.adr{at}, w]), t, fs) : Nt.Res}:
  St.call.step(p, Rt.Rt.tidy(), By.Code.args(), Code.found(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(m, r, g, us), fs, Ti.Words(at, 1n, Sp.Alloc.words(b), 0n), w, t, alloc.exps(b, small, end, c, at, m, r, g, us), h)

def found.none(+p: Nat, +y: Rt.Layout, +fs: Funs(), +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +t: Nt.State,
  h: {Tidy(p, at, Sp.Alloc.words(b), Lm.St(m, r, g, us), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) -> {Nt.Ins.run(1n+p, Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(m, r, g, us), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}:
  +ls = By.Ls(b, [Nt.Wd.adr{at}, Nt.Wd.none{}])
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(m, r, g, us), fs), Nt.Ins.run(1n+p, Code.found(y), ls, t, fs), Nt.Res.ret{Nt.Wd.none{}, t},
    found.step(p, y, fs, b, small, end, c, at, m, r, g, us, Nt.Wd.none{}, t, h), Co.none.ends(p, ls, 3n, Nt.Wd.none{}, Code.last(y), t, fs, {==}))

# The registers after it
# ----------------------

# the number of Slack.at in a lane
def Slack.put(+y: Rt.Layout, +q: R.Places) -> Nat:
  R.Adr.put(Slack.end(y), y, q)

def place.value(i: Bool, j: Bool, k: Bool, +a: Nat, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Words(), q: R.Places, placed: R.Placed(us, q), +ls: Words()) ->
  {Nt.State.exp(Lm.St(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, us), Rl.Place.if(i, j, k, a), ls) == Some{Nt.Wd.adr{R.Adr.if(i, j, k, a, q)}} : May()}:
  match i j k q placed:
    case True{} True{} True{} R.Places{_, _, _} Tuple{e4, Tuple{e9, e5}}:
      e4
    case True{} True{} False{} R.Places{_, _, _} Tuple{e4, Tuple{e9, e5}}:
      e4
    case True{} False{} True{} R.Places{_, _, _} Tuple{e4, Tuple{e9, e5}}:
      e4
    case True{} False{} False{} R.Places{_, _, _} Tuple{e4, Tuple{e9, e5}}:
      e4
    case False{} True{} True{} R.Places{_, _, _} Tuple{e4, Tuple{e9, e5}}:
      e9
    case False{} True{} False{} R.Places{_, _, _} Tuple{e4, Tuple{e9, e5}}:
      e9
    case False{} False{} True{} R.Places{_, _, _} Tuple{e4, Tuple{e9, e5}}:
      e5
    case False{} False{} False{} R.Places{_, _, _} Tuple{e4, Tuple{e9, e5}}:
      {==}

def get.old(+us: Words(), q: R.Places, placed: R.Placed(us, q)) -> {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{Lm.Old(q)}} : May()}:
  match q placed:
    case R.Places{_, _, _} Tuple{_, Tuple{_, e}}:
      e

# where the young cells start after it
def Settled.from(+y: Rt.Layout, +q: R.Places, +top: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(top, Slack.put(y, q)), Lm.Old(q), top)

def Regs.settled(+y: Rt.Layout, +q: R.Places, +b: Nat, r: Sp.Regs) -> Sp.Regs:
  match r:
    case Sp.Regs{hp, lim, from, _, +top, full, end, next}:
      Sp.Regs{hp, lim, Nt.Wd.adr{Settled.from(y, q, top)}, Nt.Wd.adr{M.Wider(y, Lm.Old(q), top, By.Listed(b, Sp.Wd.place(from), top))}, top, full, end, next}

# the young part starts below the end of the old space, which is in the memory, as the list is
def Placed(+o: Nat, r: Sp.Regs, +b: Nat, +end: Nat) -> Data:
  match r:
    case Sp.Regs{_, _, +from, _, +top, _, _, _}:
      Sp.And(Sp.And({from == Nt.Wd.adr{Sp.Wd.place(from)} : Nt.Wd}, Sp.And(Sp.Le(o, Sp.Wd.place(from)), Sp.Le(Sp.Wd.place(from), top))), Sp.And(Sp.Le(top, end), Sp.Le(Nat.add(b, b), end)))

def Last.res(+y: Rt.Layout, +q: R.Places, +us: Words(), +b: Nat, +w: Nt.Wd, +m: Words(), +r: Sp.Regs, +g: Hp.Eng) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.adr{Sp.Regs.hp(r)}, Lm.St(m, Hp.Regs.at(Hp.Regs.keep(Regs.settled(y, q, b, r), w), Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), g, us)}

def wide.exp(+y: Rt.Layout, +o: Nat, +top: Nat, +u: Nat, +us: Words(), +eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : May()}, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +ue: Sp.Le(u, Nat.add(end, end)), +te: Sp.Le(top, end), +ot: Sp.Le(o, top)) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}, M.Half.of(top, Nt.Wds.get(us, 5n))),
    M.Half.of(top, Nt.Wds.get(us, 5n)), Some{Nt.Wd.num{Rt.Layout.slack(y)}})) == Some{Nt.Wd.adr{M.Wider(y, o, top, u)}} : May()}:
  %Equal.sym(May(), Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{o}}, eo) : {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})), Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}, M.Half.of(top, _)),
    M.Half.of(top, _), Some{Nt.Wd.num{Rt.Layout.slack(y)}})) == Some{Nt.Wd.adr{M.Wider(y, o, top, u)}} : May()}
  M.wider.exp(y, o, top, u, end, c, slack, ue, te, ot)

def settled.exp(+y: Rt.Layout, +q: R.Places, +m: Words(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Words(), +placed: R.Placed(us, q), +ls: Words()) ->
  {Nt.State.exp(Lm.St(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, us), Exp.settled(Old(), Slack.at(y)), ls) == Some{Nt.Wd.adr{Settled.from(y, q, top)}} : May()}:
  +s = Lm.St(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, us)
  +a = Slack.end(y)
  +v = Slack.put(y, q)
  +res = {Some{Nt.Wd.adr{Settled.from(y, q, top)}} : May()}
  %Equal.sym(May(), Nt.State.exp(s, Slack.at(y), ls), Some{Nt.Wd.adr{v}}, place.value(Nat.is_eq(a, Rt.Layout.start(y)), Nat.is_eq(a, Rt.Layout.lim(y)), Nat.is_eq(a, Rt.Layout.old(y)), a, m, hp, lim, from, to, top, full, en, next, g, us, q, placed, ls)) :
    {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{top}}, _), Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{top}}) == res : May()}
  %Equal.sym(May(), Nt.Wds.get(us, 5n), Some{Nt.Wd.adr{Lm.Old(q)}}, get.old(us, q, placed)) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{top}}, Some{Nt.Wd.adr{v}}), _, Some{Nt.Wd.adr{top}}) == res : May()}
  Fe.pick.run(Nat.is_lt(top, v), Lm.Old(q), top)

def last.run(+p: Nat, +y: Rt.Layout, +q: R.Places, +fs: Funs(), +b: Nat, +at: Nat, +to: Nat, +m: Words(), r: Sp.Regs, +g: Hp.Eng, +us: Words(), +pq: R.Placed(us, q), +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+to, end),
  +room: Sp.Le(Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r)), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +placed: Placed(Lm.Old(q), r, b, end)) ->
  {Nt.Ins.run(1n+p, Code.last(y), By.Ls(b, [Nt.Wd.adr{at}, Nt.Wd.adr{to}]), Lm.St(m, r, g, us), fs) == Last.res(y, q, us, b, Nt.Mem.get(m, to), m, r, g) : Nt.Res}:
  match r room placed:
    case Sp.Regs{+hp, +lim, +from, +too, +top, +full, +en, +next} +room0 Tuple{Tuple{+ef, Tuple{+ol, +ft}}, Tuple{+te, +be}}:
      +f = Sp.Wd.place(from)
      +u = By.Listed(b, f, top)
      +ue = By.listed.le(Nat.add(b, b), Nat.sub(top, f), end, be, K.le.trans(Nat.sub(top, f), top, end, Sl.sub.le(top, f, ft), te))
      +r0 = {Sp.Regs{hp, lim, from, too, top, full, en, next} : Sp.Regs}
      +w = Nt.Mem.get(m, to)
      +wb = Nt.Byte.words(b)
      +o = Lm.Old(q)
      +x = M.Wider(y, o, top, u)
      +ls = By.Ls(b, [Nt.Wd.adr{at}, Nt.Wd.adr{to}, Nt.Wd.num{u}])
      D.does.ok(Code.last(y), p, By.Ls(b, [Nt.Wd.adr{at}, Nt.Wd.adr{to}]), Lm.St(m, r0, g, us), fs, Last.res(y, q, us, b, w, m, r0, g),
        (Nt.Wd.num{u}, (By.listed.exp(b, from, top, end, c, ef, ft, te, be), (Nt.Wd.adr{x}, (wide.exp(y, o, top, u, us, get.old(us, q, pq), end, c, slack, ue, te, K.le.trans(o, f, top, ol, ft)), (Nt.Wd.adr{Settled.from(y, q, top)}, (settled.exp(y, q, m, hp, lim, from, Nt.Wd.adr{x}, top, full, en, next, g, us, pq, ls),
          (w, (O.load(m, Hp.Eng.pages(g), end, to, 0n, pg, le), (Nt.Wd.adr{hp}, ({==}, (Nt.Wd.adr{Nat.add(wb, hp)}, (O.plus(hp, wb, Ft.below(Nat.add(wb, hp), end, c, room0)), (Nt.Wd.adr{hp}, ({==}, {==})))))))))))))))

def found.goes(+p: Nat, +y: Rt.Layout, +q: R.Places, +fs: Funs(), +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Words(), +pq: R.Placed(us, q), +to: Nat, +m2: Words(), +r2: Sp.Regs, +h: Hp.Eng,
  +end2: Nat, +pg: {end2 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +c2: Ft.Cap(Sp.Pages.most(), end2), +le: Sp.Le(1n+to, end2), +room: Sp.Le(Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r2)), end2), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +placed: Placed(Lm.Old(q), r2, b, end2),
  run: {Tidy(p, at, Sp.Alloc.words(b), Lm.St(m, r, g, us), fs) == Nt.Res.ret{Nt.Wd.adr{to}, Lm.St(m2, r2, h, us)} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(m, r, g, us), fs) == Last.res(y, q, us, b, Nt.Mem.get(m2, to), m2, r2, h) : Nt.Res}:
  +ls = By.Ls(b, [Nt.Wd.adr{at}, Nt.Wd.adr{to}])
  +t = Lm.St(m2, r2, h, us)
  +res = Last.res(y, q, us, b, Nt.Mem.get(m2, to), m2, r2, h)
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.gather(y), By.Ls(b, [Nt.Wd.adr{at}]), Lm.St(m, r, g, us), fs), Nt.Ins.run(1n+p, Code.found(y), ls, t, fs), res, found.step(p, y, fs, b, small, end, c, at, m, r, g, us, Nt.Wd.adr{to}, t, run),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.found(y), ls, t, fs), Nt.Ins.run(1n+p, Code.last(y), ls, t, fs), res, St.if.no(p, Nt.Test.none{}, Rt.L(3n), Sel.Exp.any(), Rt.Ret(Nt.Wd.none{}), Code.last(y), ls, t, fs, {==}), last.run(p, y, q, fs, b, at, to, m2, r2, h, us, pq, end2, pg, c2, le, room, slack, placed)))
