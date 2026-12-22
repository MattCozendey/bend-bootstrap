# collector: the code of Rt.alloc in parts
# ========================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_copy.bend as Cp
import ./gc_move.bend as Mv
import ./gc_funs.bend as Fu
import ./gc_reserve.bend as Rs
import ./gc_steps.bend as St
import ./gc_code.bend as Co

def Code.last() -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.next(), Nt.Exp.load{Rt.L(3n), 0n}, Nt.Ins.let{Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(4n), Rt.L(1n)), Nt.Ins.ret{Rt.L(4n)}}}}

def Code.found() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(3n), Rt.Ret(Nt.Wd.none{}), Code.last())

def Code.args() -> List<&2, Nt.Exp>:
  [Rt.L(2n), Rt.N(1n), Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.add{}, Rt.L(0n), Rt.L(0n)}, Rt.L(1n)}]

def Code.gather() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.gather(), Code.args(), Code.found()}

def Code.saved() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(2n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.store{Rt.L(2n), 0n, Rt.Reg(Nt.Reg.next()), Code.gather()})

def Code.reserve() -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.reserve(), [Rt.N(1n)], Code.saved()}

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
  L.le.both(Nt.Byte.words(a), Nt.Byte.words(b), Nat.add(a, a), Nat.add(b, b), words.mono(a, b, h), L.le.both(a, b, a, b, h, h))

def alloc.ask(+y: Rt.Layout, fine: Sp.Layout.fine(y), +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y))) -> Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())):
  (_, (_, (_, (_, (_, (_, (h, _))))))) = fine
  L.tr(Sp.Alloc.words(b), Sp.Alloc.words(Rt.Layout.input(y)), U32.to_nat(Sp.Ask.most()), alloc.mono(b, Rt.Layout.input(y), le), h)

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
  +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end)) -> {Alloc(1n+p, b, Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, Code.reserve(), Ls(b, []), Hp.State.of(m, r, g), fs) : Nt.Res}:
  +s = Hp.State.of(m, r, g)
  +d = {Nt.Ins.let{Rt.Op1(Nt.Op.words{}, Rt.L(0n)), Code.reserve()} : Nt.Ins}
  +res = Nt.Ins.run(1n+p, Code.reserve(), Ls(b, []), s, fs)
  Equal.trans(Nt.Res, Alloc(1n+p, b, s, fs), Nt.Ins.run(1n+p, D.Fun.body(Rt.Fun.alloc(y)), [Nt.Wd.num{b}], s, fs), res, St.fun.code(Rt.Fun.alloc(y), 1n+p, [Nt.Wd.num{b}], s, fs, found, {==}),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, D.Fun.body(Rt.Fun.alloc(y)), [Nt.Wd.num{b}], s, fs), Nt.Ins.run(1n+p, d, [Nt.Wd.num{b}], s, fs), res,
      St.if.no(p, Nt.Test.lt{}, Rt.N(Rt.Layout.input(y)), Rt.L(0n), Rt.Ret(Nt.Wd.none{}), d, [Nt.Wd.num{b}], s, fs, O.less.no(Rt.Layout.input(y), b, le)),
      let.step(p, Rt.Op1(Nt.Op.words{}, Rt.L(0n)), Code.reserve(), [Nt.Wd.num{b}], s, fs, Nt.Wd.num{Nt.Byte.words(b)},
        O.fit.yes(Nt.Wd.num{Nt.Byte.words(b)}, Nt.Nat.fits(Nt.Byte.words(b)), Ft.asked(Nt.Byte.words(b), end, c, sum.one(b, U32.to_nat(Sp.Ask.most()), small))))))

def alloc.none(+p: Nat, +fs: List<&2, Nt.Fun>, +b: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +t: Nt.State, h: {Rs.Reserve(p, 1n, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.reserve(), Ls(b, []), Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}:
  +ls = Ls(b, [Nt.Wd.none{}])
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.reserve(), Ls(b, []), Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Code.saved(), ls, t, fs), Nt.Res.ret{Nt.Wd.none{}, t},
    St.call.step(p, Rt.Rt.reserve(), [Rt.N(1n)], Code.saved(), Ls(b, []), Hp.State.of(m, r, g), fs, [Nt.Wd.num{1n}], Nt.Wd.none{}, t, {==}, h),
    Co.none.ends(p, ls, 2n, Nt.Wd.none{}, Nt.Ins.store{Rt.L(2n), 0n, Rt.Reg(Nt.Reg.next()), Code.gather()}, t, fs, {==}))

def alloc.more(+p: Nat, +fs: List<&2, Nt.Fun>, +b: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, h: {Rs.Reserve(p, 1n, m, r, g, fs) == Nt.Res.more{} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.reserve(), Ls(b, []), Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}:
  St.call.more(p, Rt.Rt.reserve(), [Rt.N(1n)], Code.saved(), Ls(b, []), Hp.State.of(m, r, g), fs, [Nt.Wd.num{1n}], {==}, h)

# the word in Reg.next goes to the address at
def alloc.store(+p: Nat, +fs: List<&2, Nt.Fun>, +b: Nat, +at: Nat, +m: List<&2, Nt.Wd>, r1: Sp.Regs, +h: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +le: Sp.Le(1n+at, end)) ->
  {Nt.Ins.run(1n+p, Nt.Ins.store{Rt.L(2n), 0n, Rt.Reg(Nt.Reg.next()), Code.gather()}, Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r1, h), fs) ==
    Nt.Ins.run(1n+p, Code.gather(), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(Nt.Mem.put([Sp.Regs.next(r1)], m, at), r1, h), fs) : Nt.Res}:
  match r1:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +en, +next}:
      +r0 = {Sp.Regs{hp, lim, from, to, top, full, en, next} : Sp.Regs}
      +ls = Ls(b, [Nt.Wd.adr{at}])
      +t = Hp.State.of(Nt.Wds.set(m, at, next), r0, h)
      D.adr.to(Some{at}, at, a => Nt.Res.word(Some{next}, w => Nt.Res.state(Nt.State.store(Hp.State.of(m, r0, h), a, w), s2 => Nt.Ins.run(1n+p, Code.gather(), ls, s2, fs))), Nt.Ins.run(1n+p, Code.gather(), ls, t, fs), {==},
        D.state.to(Nt.State.store(Hp.State.of(m, r0, h), at, next), t, s2 => Nt.Ins.run(1n+p, Code.gather(), ls, s2, fs), Nt.Ins.run(1n+p, Code.gather(), ls, t, fs), O.store(m, r0, h, end, at, next, pg, le), {==}))

def alloc.goes(+p: Nat, +fs: List<&2, Nt.Fun>, +b: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +at: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +le: Sp.Le(1n+at, end),
  run: {Rs.Reserve(p, 1n, m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, r1, h)} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.reserve(), Ls(b, []), Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, Code.gather(), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(Nt.Mem.put([Sp.Regs.next(r1)], m, at), r1, h), fs) : Nt.Res}:
  +ls = Ls(b, [Nt.Wd.adr{at}])
  +d = {Nt.Ins.store{Rt.L(2n), 0n, Rt.Reg(Nt.Reg.next()), Code.gather()} : Nt.Ins}
  +res = Nt.Ins.run(1n+p, Code.gather(), ls, Hp.State.of(Nt.Mem.put([Sp.Regs.next(r1)], m, at), r1, h), fs)
  +t = Hp.State.of(m, r1, h)
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.reserve(), Ls(b, []), Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Code.saved(), ls, t, fs), res,
    St.call.step(p, Rt.Rt.reserve(), [Rt.N(1n)], Code.saved(), Ls(b, []), Hp.State.of(m, r, g), fs, [Nt.Wd.num{1n}], Nt.Wd.adr{at}, t, {==}, run),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.saved(), ls, t, fs), Nt.Ins.run(1n+p, d, ls, t, fs), res, Co.adr.goes(p, ls, 2n, Nt.Wd.none{}, d, m, r1, h, fs, at, {==}), alloc.store(p, fs, b, at, m, r1, h, end, pg, le)))

# The second call
# ---------------

def alloc.exps(+b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng) ->
  {Nt.State.exps(Hp.State.of(m, r, g), Code.args(), Ls(b, [Nt.Wd.adr{at}])) == Some{[Nt.Wd.adr{at}, Nt.Wd.num{1n}, Nt.Wd.num{Sp.Alloc.words(b)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  +w = Nt.Byte.words(b)
  +p1 = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{b}, Nt.Wd.num{b})
  Cp.three(Some{Nt.Wd.adr{at}}, Some{Nt.Wd.num{1n}}, Nt.Exp.op.run(Nt.Op.add{}, p1, Some{Nt.Wd.num{w}}), Nt.Wd.adr{at}, Nt.Wd.num{1n}, Nt.Wd.num{Sp.Alloc.words(b)}, {==}, {==},
    Mv.with(Nt.Op.add{}, p1, Nt.Wd.num{Nat.add(b, b)}, Nt.Wd.num{w}, Some{Nt.Wd.num{Sp.Alloc.words(b)}}, O.add(b, b, Ft.asked(Nat.add(b, b), end, c, sum.two(b, U32.to_nat(Sp.Ask.most()), small))),
      O.add(Nat.add(b, b), w, Ft.asked(Nat.add(w, Nat.add(b, b)), end, c, sum.all(b, U32.to_nat(Sp.Ask.most()), small)))))

def found.more(+p: Nat, +fs: List<&2, Nt.Fun>, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
  h: {Co.Gather(p, at, 1n, Sp.Alloc.words(b), m, r, g, fs) == Nt.Res.more{} : Nt.Res}) -> {Nt.Ins.run(1n+p, Code.gather(), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}:
  St.call.more(p, Rt.Rt.gather(), Code.args(), Code.found(), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs, [Nt.Wd.adr{at}, Nt.Wd.num{1n}, Nt.Wd.num{Sp.Alloc.words(b)}], alloc.exps(b, small, end, c, at, m, r, g), h)

def found.step(+p: Nat, +fs: List<&2, Nt.Fun>, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +w: Nt.Wd, +t: Nt.State,
  h: {Co.Gather(p, at, 1n, Sp.Alloc.words(b), m, r, g, fs) == Nt.Res.ret{w, t} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.gather(), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, Code.found(), Ls(b, [Nt.Wd.adr{at}, w]), t, fs) : Nt.Res}:
  St.call.step(p, Rt.Rt.gather(), Code.args(), Code.found(), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs, [Nt.Wd.adr{at}, Nt.Wd.num{1n}, Nt.Wd.num{Sp.Alloc.words(b)}], w, t, alloc.exps(b, small, end, c, at, m, r, g), h)

def found.none(+p: Nat, +fs: List<&2, Nt.Fun>, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +t: Nt.State,
  h: {Co.Gather(p, at, 1n, Sp.Alloc.words(b), m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}) -> {Nt.Ins.run(1n+p, Code.gather(), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}:
  +ls = Ls(b, [Nt.Wd.adr{at}, Nt.Wd.none{}])
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.gather(), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Code.found(), ls, t, fs), Nt.Res.ret{Nt.Wd.none{}, t},
    found.step(p, fs, b, small, end, c, at, m, r, g, Nt.Wd.none{}, t, h), Co.none.ends(p, ls, 3n, Nt.Wd.none{}, Code.last(), t, fs, {==}))

# the state that Rt.alloc ends with: the word is in Reg.next again, and hp is past the
# words of the bytes
def Last.res(+b: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.adr{Sp.Regs.hp(r)}, Hp.State.of(m, Hp.Regs.at(Hp.Regs.keep(r, w), Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), g)}

def last.run(+p: Nat, +fs: List<&2, Nt.Fun>, +b: Nat, +at: Nat, +to: Nat, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+to, end),
  +room: Sp.Le(Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r)), end)) ->
  {Nt.Ins.run(1n+p, Code.last(), Ls(b, [Nt.Wd.adr{at}, Nt.Wd.adr{to}]), Hp.State.of(m, r, g), fs) == Last.res(b, Nt.Mem.get(m, to), m, r, g) : Nt.Res}:
  match r:
    case Sp.Regs{+hp, +lim, +from, +too, +top, +full, +en, +next}:
      +r0 = {Sp.Regs{hp, lim, from, too, top, full, en, next} : Sp.Regs}
      +w = Nt.Mem.get(m, to)
      +wb = Nt.Byte.words(b)
      D.does.ok(Code.last(), p, Ls(b, [Nt.Wd.adr{at}, Nt.Wd.adr{to}]), Hp.State.of(m, r0, g), fs, Last.res(b, w, m, r0, g),
        (w, (O.load(m, Hp.Eng.pages(g), end, to, 0n, pg, le), (Nt.Wd.adr{hp}, ({==}, (Nt.Wd.adr{Nat.add(wb, hp)}, (O.plus(hp, wb, Ft.below(Nat.add(wb, hp), end, c, room)), (Nt.Wd.adr{hp}, ({==}, {==})))))))))

def found.goes(+p: Nat, +fs: List<&2, Nt.Fun>, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +to: Nat, +m2: List<&2, Nt.Wd>, +r2: Sp.Regs, +h: Hp.Eng,
  +end2: Nat, +pg: {end2 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +c2: Ft.Cap(Sp.Pages.most(), end2), +le: Sp.Le(1n+to, end2), +room: Sp.Le(Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r2)), end2),
  run: {Co.Gather(p, at, 1n, Sp.Alloc.words(b), m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{to}, Hp.State.of(m2, r2, h)} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.gather(), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Last.res(b, Nt.Mem.get(m2, to), m2, r2, h) : Nt.Res}:
  +ls = Ls(b, [Nt.Wd.adr{at}, Nt.Wd.adr{to}])
  +t = Hp.State.of(m2, r2, h)
  +res = Last.res(b, Nt.Mem.get(m2, to), m2, r2, h)
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.gather(), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs), Nt.Ins.run(1n+p, Code.found(), ls, t, fs), res, found.step(p, fs, b, small, end, c, at, m, r, g, Nt.Wd.adr{to}, t, run),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Code.found(), ls, t, fs), Nt.Ins.run(1n+p, Code.last(), ls, t, fs), res, Co.adr.goes(p, ls, 3n, Nt.Wd.none{}, Code.last(), m2, r2, h, fs, to, {==}), last.run(p, fs, b, at, to, m2, r2, h, end2, pg, c2, le, room)))
