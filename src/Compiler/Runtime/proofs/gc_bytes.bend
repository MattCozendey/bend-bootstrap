# collector: the code of Rt.alloc in parts
# ========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_num.bend as Nm
import ../../../Shared/proofs/lin.bend as L
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_move.bend as Mv
import ./gc_funs.bend as Fu
import ./gc_reserve.bend as Rs
import ./gc_steps.bend as St
import ./gc_code.bend as Co
import ./gc_tidy.bend as Ti
import ./gc_free.bend as Fe
import ./gc_held.bend as Hd
import ./gc_slide.bend as Sl
import ./gc_major.bend as Mj

def Code.last(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.op{Nt.Op.add{}, Rt.Span(Rt.Reg(Nt.Reg.from()), Rt.Reg(Nt.Reg.top())), Nt.Exp.op{Nt.Op.add{}, Rt.L(0n), Rt.L(0n)}}, Nt.Ins.set{Nt.Reg.to(), Rt.Exp.wide(y, Rt.L(4n)),
    Nt.Ins.set{Nt.Reg.from(), Rt.Exp.settled(y), Nt.Ins.set{Nt.Reg.next(), Nt.Exp.load{Rt.L(3n), 0n}, Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(5n), Rt.L(1n)), Nt.Ins.ret{Rt.L(5n)}}}}}}}

def Code.found(+y: Rt.Layout) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(3n), Rt.Ret(Nt.Wd.none{}), Code.last(y))

def Code.args() -> List<&2, Nt.Exp>:
  [Rt.L(2n), Rt.N(1n), Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.add{}, Rt.L(0n), Rt.L(0n)}, Rt.L(1n)}, Rt.A(0n)]

def Code.gather(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.tidy(), Code.args(), Code.found(y)}

def Code.staled(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.from(), Rt.Exp.stale(y, Rt.L(0n)), Nt.Ins.set{Nt.Reg.to(), Rt.A(0n), Code.gather(y)}}

def Code.stored(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.store{Rt.L(2n), 0n, Rt.Reg(Nt.Reg.next()), Code.staled(y)}

def Code.saved(+y: Rt.Layout) -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(2n), Rt.Ret(Nt.Wd.none{}), Code.stored(y))

def Code.reserve(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.reserve(), [Rt.N(1n)], Code.saved(y)}

def Alloc(+k: Nat, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{b}], s, fs)

# the locals after the first word
def Ls(+b: Nat, +xs: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{Nt.Wd.num{b}, Con{Nt.Wd.num{Nt.Byte.words(b)}, xs}}

# Numbers
# -------

def words.some(b: Nat, h: Sp.Le(1n, b)) -> Sp.Le(1n, Nt.Byte.words(b)):
  match b:
    case 0n:
      K.ff(Sp.Le(1n, 0n), h)
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+(+p):
      K.le.of_zero(Nt.Byte.words(p))

def words.mono(a: Nat, b: Nat, h: Sp.Le(a, b)) -> Sp.Le(Nt.Byte.words(a), Nt.Byte.words(b)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nt.Byte.words(b0))
    case 1n +b0:
      words.some(b0, K.le.trans(1n, 1n, b0, {==}, h))
    case 2n +b0:
      words.some(b0, K.le.trans(1n, 2n, b0, {==}, h))
    case 3n +b0:
      words.some(b0, K.le.trans(1n, 3n, b0, {==}, h))
    case 4n +b0:
      words.some(b0, K.le.trans(1n, 4n, b0, {==}, h))
    case 5n +b0:
      words.some(b0, K.le.trans(1n, 5n, b0, {==}, h))
    case 6n +b0:
      words.some(b0, K.le.trans(1n, 6n, b0, {==}, h))
    case 7n +b0:
      words.some(b0, K.le.trans(1n, 7n, b0, {==}, h))
    case 8n+(+p) 0n:
      K.ff(Sp.Le(1n+Nt.Byte.words(p), Nt.Byte.words(0n)), h)
    case 8n+(+p) 1n:
      K.ff(Sp.Le(1n+Nt.Byte.words(p), Nt.Byte.words(1n)), h)
    case 8n+(+p) 2n:
      K.ff(Sp.Le(1n+Nt.Byte.words(p), Nt.Byte.words(2n)), h)
    case 8n+(+p) 3n:
      K.ff(Sp.Le(1n+Nt.Byte.words(p), Nt.Byte.words(3n)), h)
    case 8n+(+p) 4n:
      K.ff(Sp.Le(1n+Nt.Byte.words(p), Nt.Byte.words(4n)), h)
    case 8n+(+p) 5n:
      K.ff(Sp.Le(1n+Nt.Byte.words(p), Nt.Byte.words(5n)), h)
    case 8n+(+p) 6n:
      K.ff(Sp.Le(1n+Nt.Byte.words(p), Nt.Byte.words(6n)), h)
    case 8n+(+p) 7n:
      K.ff(Sp.Le(1n+Nt.Byte.words(p), Nt.Byte.words(7n)), h)
    case 8n+(+p) 8n+(+q):
      words.mono(p, q, h)

# an input that the host may give asks for few words
def alloc.mono(+a: Nat, +b: Nat, +h: Sp.Le(a, b)) -> Sp.Le(Sp.Alloc.words(a), Sp.Alloc.words(b)):
  L.le.sum(Nt.Byte.words(a), Nt.Byte.words(b), Nat.add(a, a), Nat.add(b, b), words.mono(a, b, h), L.le.sum(a, b, a, b, h, h))

def alloc.ask(+y: Rt.Layout, fine: Sp.Layout.fine(y), +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y))) -> Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())):
  (_, (_, (_, (_, (_, (_, (h, _))))))) = fine
  Nm.le.trans(Sp.Alloc.words(b), Sp.Alloc.words(Rt.Layout.input(y)), U32.to_nat(Sp.Ask.most()), alloc.mono(b, Rt.Layout.input(y), le), h)

# the sums of the code: the words of the bytes, twice the bytes, and both. They are
# stated for any number ask: with the large one Bend would count
def sum.one(+b: Nat, +ask: Nat, h: Sp.Le(Sp.Alloc.words(b), ask)) -> Sp.Le(Nt.Byte.words(b), ask):
  K.le.trans(Nt.Byte.words(b), Sp.Alloc.words(b), ask, K.le.add(Nt.Byte.words(b), Nat.add(b, b)), h)

def sum.two(+b: Nat, +ask: Nat, h: Sp.Le(Sp.Alloc.words(b), ask)) -> Sp.Le(Nat.add(b, b), ask):
  K.le.trans(Nat.add(b, b), Sp.Alloc.words(b), ask, L.le.up(Nt.Byte.words(b), Nat.add(b, b)), h)

def sum.all(+b: Nat, +ask: Nat, h: Sp.Le(Sp.Alloc.words(b), ask)) -> Sp.Le(Nat.add(Nt.Byte.words(b), Nat.add(b, b)), ask):
  h

# Parts of the run
# ----------------

def let.step(+q: Nat, +x: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, e: {Nt.State.exp(s, x, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(1n+q, Nt.Ins.let{x, d}, ls, s, fs) == Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  D.word.to(Nt.State.exp(s, x, ls), w, v => Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, v), s, fs), Nt.Ins.run(1n+q, d, Nt.Wds.snoc(ls, w), s, fs), e, {==})

# up to the first call
def alloc.start(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Rt.Fun.alloc(y)} : Maybe<&2, Nt.Fun>}, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
  +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end)) -> {Alloc(1n+p, b, Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, Code.reserve(y), Ls(b, []), Hp.State.of(m, r, g), fs) : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  +d = {Nt.Ins.let{Rt.Op1(Nt.Op.words{}, Rt.L(0n)), Code.reserve(y)} : Nt.Ins}
  +res = Nt.Ins.run(1n+p, Code.reserve(y), Ls(b, []), s, fs)
  Equal.trans(Nt.Res, Alloc(1n+p, b, s, fs), Nt.Ins.run(1n+p, D.Fun.body(Rt.Fun.alloc(y)), [Nt.Wd.num{b}], s, fs), res, St.fun.code(Rt.Fun.alloc(y), 1n+p, [Nt.Wd.num{b}], s, fs, found, {==}),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, D.Fun.body(Rt.Fun.alloc(y)), [Nt.Wd.num{b}], s, fs), Nt.Ins.run(1n+p, d, [Nt.Wd.num{b}], s, fs), res,
      St.if.no(p, Nt.Test.lt{}, Rt.N(Rt.Layout.input(y)), Rt.L(0n), Rt.Ret(Nt.Wd.none{}), d, [Nt.Wd.num{b}], s, fs, O.less.no(Rt.Layout.input(y), b, le)),
      let.step(p, Rt.Op1(Nt.Op.words{}, Rt.L(0n)), Code.reserve(y), [Nt.Wd.num{b}], s, fs, Nt.Wd.num{Nt.Byte.words(b)},
        O.fit.yes(Nt.Wd.num{Nt.Byte.words(b)}, Nt.Nat.fits(Nt.Byte.words(b)), Ft.asked(Nt.Byte.words(b), end, c, sum.one(b, U32.to_nat(Sp.Ask.most()), small))))))

def alloc.none(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +t: Nt.State, h: {Rs.Reserve(p, 1n, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.reserve(y), Ls(b, []), Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}:
  +ls = Ls(b, [Nt.Wd.none{}])
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.reserve(y), Ls(b, []), Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Code.saved(y), ls, t, fs), Nt.Res.ret{Nt.Wd.none{}, t},
    St.call.step(p, Rt.Rt.reserve(), [Rt.N(1n)], Code.saved(y), Ls(b, []), Hp.State.of(m, r, g), fs, [Nt.Wd.num{1n}], Nt.Wd.none{}, t, {==}, h),
    Co.none.ends(p, ls, 2n, Nt.Wd.none{}, Code.stored(y), t, fs, {==}))

def alloc.more(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, h: {Rs.Reserve(p, 1n, m, r, g, fs) == Nt.Res.more{} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.reserve(y), Ls(b, []), Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}:
  St.call.more(p, Rt.Rt.reserve(), [Rt.N(1n)], Code.saved(y), Ls(b, []), Hp.State.of(m, r, g), fs, [Nt.Wd.num{1n}], {==}, h)

def set.step(+q: Nat, +i: Nat, +x: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, e: {Nt.State.exp(s, x, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(1n+q, Nt.Ins.set{i, x, d}, ls, s, fs) == Nt.Ins.run(1n+q, d, ls, Nt.State.set(s, i, w), fs) : Nt.Res}:
  D.word.to(Nt.State.exp(s, x, ls), w, v => Nt.Ins.run(1n+q, d, ls, Nt.State.set(s, i, v), fs), Nt.Ins.run(1n+q, d, ls, Nt.State.set(s, i, w), fs), e, {==})

# the word in Reg.next goes to the address at
def alloc.store(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +at: Nat, +m: List<&2, Nt.Wd>, r1: Sp.Regs, +h: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +le: Sp.Le(1n+at, end), +two: Sp.Le(2n, at)) ->
  {Nt.Ins.run(1n+p, Code.stored(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r1, h), fs) ==
    Nt.Ins.run(1n+p, Code.staled(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(Nt.Mem.put([Sp.Regs.next(r1)], m, at), r1, h), fs) : Nt.Res}:
  match r1:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +en, +next}:
      +r0 = {Sp.Regs{hp, lim, from, to, top, full, en, next} : Sp.Regs}
      +ls = Ls(b, [Nt.Wd.adr{at}])
      +t = Hp.State.of(Nt.Wds.set(m, at, next), r0, h)
      D.adr.to(Some{at}, at, a => Nt.Res.word(Some{next}, w => Nt.Res.state(Nt.State.store(Hp.State.of(m, r0, h), a, w), s2 => Nt.Ins.run(1n+p, Code.staled(y), ls, s2, fs))), Nt.Ins.run(1n+p, Code.staled(y), ls, t, fs), {==},
        D.state.to(Nt.State.store(Hp.State.of(m, r0, h), at, next), t, s2 => Nt.Ins.run(1n+p, Code.staled(y), ls, s2, fs), Nt.Ins.run(1n+p, Code.staled(y), ls, t, fs), O.store(m, r0, h, end, at, next, pg, le, two), {==}))

# where the young cells start for this collection: at f as before, or at the start of the
# old space. n: the size of the input
def Stale.half(+y: Rt.Layout, +f: Nat) -> Nat:
  Nat.add(Nt.Nat.half(Nat.add(Rt.Layout.old(y), Nat.sub(f, 0n))), 0n)

def Stale.keeps(+y: Rt.Layout, +n: Nat, +f: Nat, +full: Nat) -> Bool:
  Nat.is_lt(Bool.pick(Nat, Nat.is_eq(n, 0n), f, Stale.half(y, f)), full)

def Stale.from(+y: Rt.Layout, +n: Nat, +f: Nat, +full: Nat) -> Nat:
  Bool.pick(Nat, Stale.keeps(y, n, f, full), f, Rt.Layout.old(y))

def Half.exp(+y: Rt.Layout, +f: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, Nt.Exp.op.run(Nt.Op.half{}, Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{f}, Nt.Wd.adr{0n}), Some{Nt.Wd.num{Rt.Layout.old(y)}}), Some{Hd.any()}))

# the sums, for any number ask: with the large one Bend would count
def half.sum(+x: Nat, +w: Nat, h: Sp.Le(x, w)) -> Sp.Le(Nt.Nat.half(x), w):
  K.le.trans(Nt.Nat.half(x), x, w, Mj.half.less(x), h)

def half.zero(+x: Nat, +w: Nat, h: Sp.Le(x, w)) -> Sp.Le(Nat.add(Nt.Nat.half(x), 0n), w):
  %Equal.sym(Nat, Nat.add(Nt.Nat.half(x), 0n), Nt.Nat.half(x), K.add.zero(Nt.Nat.half(x))) : Sp.Le(_, w)
  half.sum(x, w, h)

def half.exp(+y: Rt.Layout, +f: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +fe: Sp.Le(f, end), +oe: Sp.Le(Rt.Layout.old(y), end)) -> {Half.exp(y, f) == Some{Nt.Wd.adr{Stale.half(y, f)}} : Maybe<&2, Nt.Wd>}:
  +o = Rt.Layout.old(y)
  +z = Nat.sub(f, 0n)
  +ze = K.le.trans(z, f, end, Sl.sub.le(f, 0n, K.le.of_zero(f)), fe)
  +x = Nat.add(o, z)
  +hx = Mj.low.two(o, z, end, U32.to_nat(Sp.Ask.most()), oe, ze)
  +w = {Nat.add(U32.to_nat(Sp.Ask.most()), Nat.add(end, end)) : Nat}
  +p1 = Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{f}, Nt.Wd.adr{0n})
  +p2 = Nt.Exp.op.run(Nt.Op.add{}, p1, Some{Nt.Wd.num{o}})
  +p3 = Nt.Exp.op.run(Nt.Op.half{}, p2, Some{Hd.any()})
  Mv.with.at(Nt.Op.plus{}, p3, Nt.Wd.adr{0n}, Nt.Wd.num{Nt.Nat.half(x)}, Some{Nt.Wd.adr{Stale.half(y, f)}},
    Mv.with(Nt.Op.half{}, p2, Nt.Wd.num{x}, Hd.any(), Some{Nt.Wd.num{Nt.Nat.half(x)}},
      Mv.with(Nt.Op.add{}, p1, Nt.Wd.num{z}, Nt.Wd.num{o}, Some{Nt.Wd.num{x}}, O.span(f, 0n, K.le.of_zero(f), Ft.below(z, end, c, ze)), O.add(z, o, Ft.near(x, end, c, hx))),
      O.half(x, Hd.any(), Ft.near(Nt.Nat.half(x), end, c, half.sum(x, w, hx)))),
    O.plus(0n, Nt.Nat.half(x), Ft.near(Nat.add(Nt.Nat.half(x), 0n), end, c, half.zero(x, w, hx))))

def stale.exp(+y: Rt.Layout, +n: Nat, +xs: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +f: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +h: Hp.Eng, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +fe: Sp.Le(f, end), +oe: Sp.Le(Rt.Layout.old(y), end)) ->
  {Nt.State.exp(Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next}, h), Rt.Exp.stale(y, Rt.L(0n)), Con{Nt.Wd.num{n}, xs}) == Some{Nt.Wd.adr{Stale.from(y, n, f, full)}} : Maybe<&2, Nt.Wd>}:
  +e = Nat.is_eq(n, 0n)
  +hf = Stale.half(y, f)
  +o = Rt.Layout.old(y)
  %Equal.sym(Maybe<&2, Nt.Wd>, Half.exp(y, f), Some{Nt.Wd.adr{hf}}, half.exp(y, f, end, c, fe, oe)) :
    {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Nt.Exp.if.run(Some{e}, Some{Nt.Wd.adr{f}}, _), Some{Nt.Wd.adr{full}}), Some{Nt.Wd.adr{f}}, Some{Nt.Wd.adr{o}}) == Some{Nt.Wd.adr{Stale.from(y, n, f, full)}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.if.run(Some{e}, Some{Nt.Wd.adr{f}}, Some{Nt.Wd.adr{hf}}), Some{Nt.Wd.adr{Bool.pick(Nat, e, f, hf)}}, Fe.pick.run(e, f, hf)) :
    {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.adr{full}}), Some{Nt.Wd.adr{f}}, Some{Nt.Wd.adr{o}}) == Some{Nt.Wd.adr{Stale.from(y, n, f, full)}} : Maybe<&2, Nt.Wd>}
  Fe.pick.run(Stale.keeps(y, n, f, full), f, o)

def alloc.stale(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +at: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +f: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +h: Hp.Eng, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +fe: Sp.Le(f, end), +oe: Sp.Le(Rt.Layout.old(y), end)) ->
  {Nt.Ins.run(1n+p, Code.staled(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next}, h), fs) ==
    Nt.Ins.run(1n+p, Code.gather(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{Stale.from(y, b, f, full)}, Nt.Wd.adr{0n}, top, full, en, next}, h), fs) : Nt.Res}:
  +ls = Ls(b, [Nt.Wd.adr{at}])
  +b2 = Stale.from(y, b, f, full)
  +d = {Nt.Ins.set{Nt.Reg.to(), Rt.A(0n), Code.gather(y)} : Nt.Ins}
  +s1 = Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next}, h)
  +s2 = Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{b2}, to, top, full, en, next}, h)
  +s3 = Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{b2}, Nt.Wd.adr{0n}, top, full, en, next}, h)
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.staled(y), ls, s1, fs), Nt.Ins.run(1n+p, d, ls, s2, fs), Nt.Ins.run(1n+p, Code.gather(y), ls, s3, fs),
    set.step(p, Nt.Reg.from(), Rt.Exp.stale(y, Rt.L(0n)), d, ls, s1, fs, Nt.Wd.adr{b2}, stale.exp(y, b, [Nt.Wd.num{Nt.Byte.words(b)}, Nt.Wd.adr{at}], m, hp, lim, f, to, top, full, en, next, h, end, c, fe, oe)),
    set.step(p, Nt.Reg.to(), Rt.A(0n), Code.gather(y), ls, s2, fs, Nt.Wd.adr{0n}, {==}))

def alloc.goes(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +at: Nat, +hp: Nat, +lim: Nat, +f: Nat, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +h: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +le: Sp.Le(1n+at, end), +two: Sp.Le(2n, at),
  +c: Ft.Cap(Sp.Pages.most(), end), +fe: Sp.Le(f, end), +oe: Sp.Le(Rt.Layout.old(y), end),
  run: {Rs.Reserve(p, 1n, m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next}, h)} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.reserve(y), Ls(b, []), Hp.State.of(m, r, g), fs) ==
    Nt.Ins.run(1n+p, Code.gather(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(Nt.Mem.put([next], m, at), Sp.Regs{hp, lim, Nt.Wd.adr{Stale.from(y, b, f, full)}, Nt.Wd.adr{0n}, top, full, en, next}, h), fs) : Nt.Res}:
  +ls = Ls(b, [Nt.Wd.adr{at}])
  +r1 = {Sp.Regs{hp, lim, Nt.Wd.adr{f}, to, top, full, en, next} : Sp.Regs}
  +m1 = Nt.Mem.put([next], m, at)
  +res = Nt.Ins.run(1n+p, Code.gather(y), ls, Hp.State.of(m1, Sp.Regs{hp, lim, Nt.Wd.adr{Stale.from(y, b, f, full)}, Nt.Wd.adr{0n}, top, full, en, next}, h), fs)
  +t = Hp.State.of(m, r1, h)
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.reserve(y), Ls(b, []), Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Code.saved(y), ls, t, fs), res,
    St.call.step(p, Rt.Rt.reserve(), [Rt.N(1n)], Code.saved(y), Ls(b, []), Hp.State.of(m, r, g), fs, [Nt.Wd.num{1n}], Nt.Wd.adr{at}, t, {==}, run),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.saved(y), ls, t, fs), Nt.Ins.run(1n+p, Code.stored(y), ls, t, fs), res, Co.adr.goes(p, ls, 2n, Nt.Wd.none{}, Code.stored(y), m, r1, h, fs, at, {==}),
      Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.stored(y), ls, t, fs), Nt.Ins.run(1n+p, Code.staled(y), ls, Hp.State.of(m1, r1, h), fs), res, alloc.store(p, y, fs, b, at, m, r1, h, end, pg, le, two),
        alloc.stale(p, y, fs, b, at, m1, hp, lim, f, to, top, full, en, next, h, end, c, fe, oe))))

# The second call
# ---------------

def four(-a: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -c: Maybe<&2, Nt.Wd>, -d: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -y: Nt.Wd, -z: Nt.Wd, -w: Nt.Wd, e: {a == Some{x} : Maybe<&2, Nt.Wd>}, f: {b == Some{y} : Maybe<&2, Nt.Wd>}, g: {c == Some{z} : Maybe<&2, Nt.Wd>}, h: {d == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.cons(a, Nt.Wds.cons(b, Nt.Wds.cons(c, Nt.Wds.cons(d, Some{Nil{}})))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : {Nt.Wds.cons(_, Nt.Wds.cons(b, Nt.Wds.cons(c, Nt.Wds.cons(d, Some{Nil{}})))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, b, Some{y}, f) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(_, Nt.Wds.cons(c, Nt.Wds.cons(d, Some{Nil{}})))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, c, Some{z}, g) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(Some{y}, Nt.Wds.cons(_, Nt.Wds.cons(d, Some{Nil{}})))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, d, Some{w}, h) : {Nt.Wds.cons(Some{x}, Nt.Wds.cons(Some{y}, Nt.Wds.cons(Some{z}, Nt.Wds.cons(_, Some{Nil{}})))) == Some{[x, y, z, w]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def alloc.exps(+b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng) ->
  {Nt.State.exps(Hp.State.of(m, r, g), Code.args(), Ls(b, [Nt.Wd.adr{at}])) == Some{Ti.Words(at, 1n, Sp.Alloc.words(b), 0n)} : Maybe<&2, List<&2, Nt.Wd>>}:
  +w = Nt.Byte.words(b)
  +p1 = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{b}, Nt.Wd.num{b})
  four(Some{Nt.Wd.adr{at}}, Some{Nt.Wd.num{1n}}, Nt.Exp.op.run(Nt.Op.add{}, p1, Some{Nt.Wd.num{w}}), Some{Nt.Wd.adr{0n}}, Nt.Wd.adr{at}, Nt.Wd.num{1n}, Nt.Wd.num{Sp.Alloc.words(b)}, Nt.Wd.adr{0n}, {==}, {==},
    Mv.with(Nt.Op.add{}, p1, Nt.Wd.num{Nat.add(b, b)}, Nt.Wd.num{w}, Some{Nt.Wd.num{Sp.Alloc.words(b)}}, O.add(b, b, Ft.asked(Nat.add(b, b), end, c, sum.two(b, U32.to_nat(Sp.Ask.most()), small))),
      O.add(Nat.add(b, b), w, Ft.asked(Nat.add(w, Nat.add(b, b)), end, c, sum.all(b, U32.to_nat(Sp.Ask.most()), small)))), {==})

def found.more(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
  h: {Ti.Tidy(p, at, 1n, Sp.Alloc.words(b), 0n, Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}) -> {Nt.Ins.run(1n+p, Code.gather(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}:
  St.call.more(p, Rt.Rt.tidy(), Code.args(), Code.found(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs, Ti.Words(at, 1n, Sp.Alloc.words(b), 0n), alloc.exps(b, small, end, c, at, m, r, g), h)

def found.step(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +w: Nt.Wd, +t: Nt.State,
  h: {Ti.Tidy(p, at, 1n, Sp.Alloc.words(b), 0n, Hp.State.of(m, r, g), fs) == Nt.Res.ret{w, t} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.gather(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, Code.found(y), Ls(b, [Nt.Wd.adr{at}, w]), t, fs) : Nt.Res}:
  St.call.step(p, Rt.Rt.tidy(), Code.args(), Code.found(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs, Ti.Words(at, 1n, Sp.Alloc.words(b), 0n), w, t, alloc.exps(b, small, end, c, at, m, r, g), h)

def found.none(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +t: Nt.State,
  h: {Ti.Tidy(p, at, 1n, Sp.Alloc.words(b), 0n, Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) -> {Nt.Ins.run(1n+p, Code.gather(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}:
  +ls = Ls(b, [Nt.Wd.adr{at}, Nt.Wd.none{}])
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.gather(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Code.found(y), ls, t, fs), Nt.Res.ret{Nt.Wd.none{}, t},
    found.step(p, y, fs, b, small, end, c, at, m, r, g, Nt.Wd.none{}, t, h), Co.none.ends(p, ls, 3n, Nt.Wd.none{}, Code.last(y), t, fs, {==}))

# where the young cells start after it
def Settled.from(+y: Rt.Layout, +top: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(top, Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y))), Rt.Layout.old(y), top)

# the words of the young part, with the list of b bytes
def Listed(+b: Nat, +f: Nat, +top: Nat) -> Nat:
  Nat.add(Nat.add(b, b), Nat.sub(top, f))

def Regs.settled(+y: Rt.Layout, +b: Nat, r: Sp.Regs) -> Sp.Regs:
  match r:
    case Sp.Regs{hp, lim, from, _, +top, full, end, next}:
      Sp.Regs{hp, lim, Nt.Wd.adr{Settled.from(y, top)}, Nt.Wd.adr{Mj.Wider(y, top, Listed(b, Sp.Wd.place(from), top))}, top, full, end, next}

# the young part starts below the end of the old space, which is in the memory, as the list is
def Placed(+y: Rt.Layout, r: Sp.Regs, +b: Nat, +end: Nat) -> Data:
  match r:
    case Sp.Regs{_, _, +from, _, +top, _, _, _}:
      Sp.And(Sp.And({from == Nt.Wd.adr{Sp.Wd.place(from)} : Nt.Wd}, Sp.And(Sp.Le(Rt.Layout.old(y), Sp.Wd.place(from)), Sp.Le(Sp.Wd.place(from), top))), Sp.And(Sp.Le(top, end), Sp.Le(Nat.add(b, b), end)))

def listed.exp(+b: Nat, +from: Nt.Wd, +top: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +e: {from == Nt.Wd.adr{Sp.Wd.place(from)} : Nt.Wd}, +ft: Sp.Le(Sp.Wd.place(from), top), +te: Sp.Le(top, end), +be: Sp.Le(Nat.add(b, b), end)) ->
  {Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, from), Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{b}, Nt.Wd.num{b})) == Some{Nt.Wd.num{Listed(b, Sp.Wd.place(from), top)}} : Maybe<&2, Nt.Wd>}:
  +f = Sp.Wd.place(from)
  +u = Nat.sub(top, f)
  +ue = K.le.trans(u, top, end, Sl.sub.le(top, f, ft), te)
  +p = Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, from)
  +q = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{b}, Nt.Wd.num{b})
  +ep = {(%Equal.sym(Nt.Wd, from, Nt.Wd.adr{f}, e) : {Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, _) == Some{Nt.Wd.num{u}} : Maybe<&2, Nt.Wd>}; O.span(top, f, ft, Ft.below(u, end, c, ue))) : {p == Some{Nt.Wd.num{u}} : Maybe<&2, Nt.Wd>}}
  +eq = {O.add(b, b, Ft.below(Nat.add(b, b), end, c, be)) : {q == Some{Nt.Wd.num{Nat.add(b, b)}} : Maybe<&2, Nt.Wd>}}
  %Equal.sym(Maybe<&2, Nt.Wd>, q, Some{Nt.Wd.num{Nat.add(b, b)}}, eq) : {Nt.Exp.op.run(Nt.Op.add{}, p, _) == Some{Nt.Wd.num{Listed(b, f, top)}} : Maybe<&2, Nt.Wd>}
  Mv.with(Nt.Op.add{}, p, Nt.Wd.num{u}, Nt.Wd.num{Nat.add(b, b)}, Some{Nt.Wd.num{Listed(b, f, top)}}, ep, O.add(u, Nat.add(b, b), Ft.near(Nat.add(Nat.add(b, b), u), end, c, Mj.low.two(Nat.add(b, b), u, end, U32.to_nat(Sp.Ask.most()), be, ue))))

def listed.le(+two: Nat, +u: Nat, +end: Nat, +h: Sp.Le(two, end), +g: Sp.Le(u, end)) -> Sp.Le(Nat.add(two, u), Nat.add(end, end)):
  L.le([two, u, end], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{2n}}, (h, (g, {==})))

# the state that Rt.alloc ends with: the word is in Reg.next again, and hp is past the
# words of the bytes
def Last.res(+y: Rt.Layout, +b: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.adr{Sp.Regs.hp(r)}, Hp.State.of(m, Hp.Regs.at(Hp.Regs.keep(Regs.settled(y, b, r), w), Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), g)}

def last.run(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +at: Nat, +to: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+to, end),
  +room: Sp.Le(Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r)), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +placed: Placed(y, r, b, end)) ->
  {Nt.Ins.run(1n+p, Code.last(y), Ls(b, [Nt.Wd.adr{at}, Nt.Wd.adr{to}]), Hp.State.of(m, r, g), fs) == Last.res(y, b, Nt.Mem.get(m, to), m, r, g) : Nt.Res}:
  match r placed:
    case Sp.Regs{+hp, +lim, +from, +too, +top, +full, +en, +next} Tuple{Tuple{+ef, Tuple{+ol, +ft}}, Tuple{+te, +be}}:
      +f = Sp.Wd.place(from)
      +u = Listed(b, f, top)
      +ue = listed.le(Nat.add(b, b), Nat.sub(top, f), end, be, K.le.trans(Nat.sub(top, f), top, end, Sl.sub.le(top, f, ft), te))
      +r0 = {Sp.Regs{hp, lim, from, too, top, full, en, next} : Sp.Regs}
      +w = Nt.Mem.get(m, to)
      +wb = Nt.Byte.words(b)
      +o = Rt.Layout.old(y)
      D.does.ok(Code.last(y), p, Ls(b, [Nt.Wd.adr{at}, Nt.Wd.adr{to}]), Hp.State.of(m, r0, g), fs, Last.res(y, b, w, m, r0, g),
        (Nt.Wd.num{u}, (listed.exp(b, from, top, end, c, ef, ft, te, be), (Nt.Wd.adr{Mj.Wider(y, top, u)}, (Mj.wider.exp(y, top, u, end, c, slack, ue, te, K.le.trans(Rt.Layout.old(y), f, top, ol, ft)), (Nt.Wd.adr{Settled.from(y, top)}, (Fe.pick.run(Nat.is_lt(top, Nat.add(Rt.Layout.slack(y), o)), o, top),
          (w, (O.load(m, Hp.Eng.pages(g), end, to, 0n, pg, le), (Nt.Wd.adr{hp}, ({==}, (Nt.Wd.adr{Nat.add(wb, hp)}, (O.plus(hp, wb, Ft.below(Nat.add(wb, hp), end, c, room)), (Nt.Wd.adr{hp}, ({==}, {==})))))))))))))))

def found.goes(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +to: Nat, +m2: List<&2, Nt.Wd>, +r2: Sp.Regs, +h: Hp.Eng,
  +end2: Nat, +pg: {end2 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +c2: Ft.Cap(Sp.Pages.most(), end2), +le: Sp.Le(1n+to, end2), +room: Sp.Le(Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r2)), end2), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +placed: Placed(y, r2, b, end2),
  run: {Ti.Tidy(p, at, 1n, Sp.Alloc.words(b), 0n, Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.adr{to}, Hp.State.of(m2, r2, h)} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.gather(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Last.res(y, b, Nt.Mem.get(m2, to), m2, r2, h) : Nt.Res}:
  +ls = Ls(b, [Nt.Wd.adr{at}, Nt.Wd.adr{to}])
  +t = Hp.State.of(m2, r2, h)
  +res = Last.res(y, b, Nt.Mem.get(m2, to), m2, r2, h)
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.gather(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Code.found(y), ls, t, fs), res, found.step(p, y, fs, b, small, end, c, at, m, r, g, Nt.Wd.adr{to}, t, run),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.found(y), ls, t, fs), Nt.Ins.run(1n+p, Code.last(y), ls, t, fs), res, Co.adr.goes(p, ls, 3n, Nt.Wd.none{}, Code.last(y), m2, r2, h, fs, to, {==}), last.run(p, y, fs, b, at, to, m2, r2, h, end2, pg, c2, le, room, slack, placed)))
