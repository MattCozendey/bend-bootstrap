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
import ./arr_marks.bend as Sarr_ma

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

def alloc.ask(+y: Rt.Layout, fine: Sp.Layout.fine(y), +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y))) -> Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())):
  (_, (_, (_, (_, (_, (_, (h, _))))))) = fine
  Nm.le.trans(Sp.Alloc.words(b), Sp.Alloc.words(Rt.Layout.input(y)), U32.to_nat(Sp.Ask.most()), L.le.sum(Nt.Byte.words(b), Nt.Byte.words(Rt.Layout.input(y)), Nat.add(b, b), Nat.add(Rt.Layout.input(y), Rt.Layout.input(y)), words.mono(b, Rt.Layout.input(y), le), L.le.sum(b, Rt.Layout.input(y), b, Rt.Layout.input(y), le, le)), h)

# up to the first call
def alloc.start(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}) == Some{Rt.Fun.alloc(y)} : Maybe<&2, Nt.Fun>}, +b: Nat, +le: Sp.Le(b, Rt.Layout.input(y)), +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
  +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end)) -> {Alloc(1n+p, b, Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, Code.reserve(y), Ls(b, []), Hp.State.of(m, r, g), fs) : Nt.Res}:
  +t2 = Code.reserve(y)
  +t1: Nt.Wd = Nt.Wd.num{Nt.Byte.words(b)}
  +s = Hp.State.of(m, r, g)
  +d = {Nt.Ins.let{Rt.Op1(Nt.Op.words{}, Rt.L(0n)), t2} : Nt.Ins}
  +res = Nt.Ins.run(1n+p, t2, Ls(b, []), s, fs)
  %D.word.to(Nt.State.exp(s, Rt.Op1(Nt.Op.words{}, Rt.L(0n)), [Nt.Wd.num{b}]), t1, v => Nt.Ins.run(1n+p, t2, Nt.Wds.snoc([Nt.Wd.num{b}], v), s, fs), Nt.Ins.run(1n+p, t2, Nt.Wds.snoc([Nt.Wd.num{b}], t1), s, fs), O.fit.yes(t1, Nt.Nat.fits(Nt.Byte.words(b)), Ft.asked(Nt.Byte.words(b), end, c, K.le.trans(Nt.Byte.words(b), Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most()), K.le.add(Nt.Byte.words(b), Nat.add(b, b)), small))), {==}) : {Alloc(1n+p, b, s, fs) == _ : Nt.Res}
  %St.if.no(p, Nt.Test.lt{}, Rt.N(Rt.Layout.input(y)), Rt.L(0n), Rt.Ret(Nt.Wd.none{}), d, [Nt.Wd.num{b}], s, fs, O.less.no(Rt.Layout.input(y), b, le)) : {Alloc(1n+p, b, s, fs) == _ : Nt.Res}
  St.fun.code(Rt.Fun.alloc(y), 1n+p, [Nt.Wd.num{b}], s, fs, found, {==})

def alloc.more(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, h: {Rs.Reserve(p, 1n, m, r, g, fs) == Nt.Res.more{} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.reserve(y), Ls(b, []), Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}:
  St.call.more(p, Rt.Rt.reserve(), [Rt.N(1n)], Code.saved(y), Ls(b, []), Hp.State.of(m, r, g), fs, [Nt.Wd.num{1n}], {==}, h)

def set.step(+q: Nat, +i: Nat, +x: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, e: {Nt.State.exp(s, x, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(1n+q, Nt.Ins.set{i, x, d}, ls, s, fs) == Nt.Ins.run(1n+q, d, ls, Nt.State.set(s, i, w), fs) : Nt.Res}:
  D.word.to(Nt.State.exp(s, x, ls), w, v => Nt.Ins.run(1n+q, d, ls, Nt.State.set(s, i, v), fs), Nt.Ins.run(1n+q, d, ls, Nt.State.set(s, i, w), fs), e, {==})

# where the young cells start for this collection: at f as before, or at the start of the
# old space. n: the size of the input
def Stale.half(+y: Rt.Layout, +f: Nat) -> Nat:
  Nat.add(Nt.Nat.half(Nat.add(Rt.Layout.old(y), Nat.sub(f, 0n))), 0n)

def Stale.keeps(+y: Rt.Layout, +n: Nat, +f: Nat, +full: Nat) -> Bool:
  Nat.is_lt(Bool.pick(Nat, Nat.is_eq(n, 0n), f, Stale.half(y, f)), full)

def Stale.from(+y: Rt.Layout, +n: Nat, +f: Nat, +full: Nat) -> Nat:
  Bool.pick(Nat, Stale.keeps(y, n, f, full), f, Rt.Layout.old(y))

# the sums, for any number ask: with the large one Bend would count
def half.sum(+x: Nat, +w: Nat, h: Sp.Le(x, w)) -> Sp.Le(Nt.Nat.half(x), w):
  K.le.trans(Nt.Nat.half(x), x, w, Sarr_ma.half.le(x), h)

def alloc.exps(+b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng) ->
  {Nt.State.exps(Hp.State.of(m, r, g), Code.args(), Ls(b, [Nt.Wd.adr{at}])) == Some{Ti.Words(at, 1n, Sp.Alloc.words(b), 0n)} : Maybe<&2, List<&2, Nt.Wd>>}:
  -t4 = Nt.Wds.cons(Some{Nt.Wd.adr{0n}}, Some{Nil{}})
  -t1: Nt.Wd = Nt.Wd.num{Sp.Alloc.words(b)}
  +w = Nt.Byte.words(b)
  +p1 = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{b}, Nt.Wd.num{b})
  -t3 = Nt.Exp.op.run(Nt.Op.add{}, p1, Some{Nt.Wd.num{w}})
  -t2 = Nt.Wds.cons(t3, t4)
  %Equal.sym(Maybe<&2, Nt.Wd>, Some{Nt.Wd.adr{at}}, Some{Nt.Wd.adr{at}}, {==}) : {Nt.Wds.cons(_, Nt.Wds.cons(Some{Nt.Wd.num{1n}}, t2)) == Some{[Nt.Wd.adr{at}, Nt.Wd.num{1n}, t1, Nt.Wd.adr{0n}]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Some{Nt.Wd.num{1n}}, Some{Nt.Wd.num{1n}}, {==}) : {Nt.Wds.cons(Some{Nt.Wd.adr{at}}, Nt.Wds.cons(_, t2)) == Some{[Nt.Wd.adr{at}, Nt.Wd.num{1n}, t1, Nt.Wd.adr{0n}]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, t3, Some{t1}, Mv.with(Nt.Op.add{}, p1, Nt.Wd.num{Nat.add(b, b)}, Nt.Wd.num{w}, Some{t1}, O.add(b, b, Ft.asked(Nat.add(b, b), end, c, K.le.trans(Nat.add(b, b), Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most()), L.le.up(Nt.Byte.words(b), Nat.add(b, b)), small))), O.add(Nat.add(b, b), w, Ft.asked(Nat.add(w, Nat.add(b, b)), end, c, small)))) : {Nt.Wds.cons(Some{Nt.Wd.adr{at}}, Nt.Wds.cons(Some{Nt.Wd.num{1n}}, Nt.Wds.cons(_, t4))) == Some{[Nt.Wd.adr{at}, Nt.Wd.num{1n}, t1, Nt.Wd.adr{0n}]} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Some{Nt.Wd.adr{0n}}, Some{Nt.Wd.adr{0n}}, {==}) : {Nt.Wds.cons(Some{Nt.Wd.adr{at}}, Nt.Wds.cons(Some{Nt.Wd.num{1n}}, Nt.Wds.cons(Some{t1}, Nt.Wds.cons(_, Some{Nil{}})))) == Some{[Nt.Wd.adr{at}, Nt.Wd.num{1n}, t1, Nt.Wd.adr{0n}]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def found.more(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
  h: {Ti.Tidy(p, at, 1n, Sp.Alloc.words(b), 0n, Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}) -> {Nt.Ins.run(1n+p, Code.gather(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res}:
  St.call.more(p, Rt.Rt.tidy(), Code.args(), Code.found(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs, Ti.Words(at, 1n, Sp.Alloc.words(b), 0n), alloc.exps(b, small, end, c, at, m, r, g), h)

def found.step(+p: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +b: Nat, +small: Sp.Le(Sp.Alloc.words(b), U32.to_nat(Sp.Ask.most())), +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +at: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +w: Nt.Wd, +t: Nt.State,
  h: {Ti.Tidy(p, at, 1n, Sp.Alloc.words(b), 0n, Hp.State.of(m, r, g), fs) == Nt.Res.ret{w, t} : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Code.gather(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+p, Code.found(y), Ls(b, [Nt.Wd.adr{at}, w]), t, fs) : Nt.Res}:
  St.call.step(p, Rt.Rt.tidy(), Code.args(), Code.found(y), Ls(b, [Nt.Wd.adr{at}]), Hp.State.of(m, r, g), fs, Ti.Words(at, 1n, Sp.Alloc.words(b), 0n), w, t, alloc.exps(b, small, end, c, at, m, r, g), h)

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

# the state that Rt.alloc ends with: the word is in Reg.next again, and hp is past the
# words of the bytes
def Last.res(+y: Rt.Layout, +b: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.adr{Sp.Regs.hp(r)}, Hp.State.of(m, Hp.Regs.at(Hp.Regs.keep(Regs.settled(y, b, r), w), Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))), g)}
