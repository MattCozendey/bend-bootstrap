# roles: main puts its mark back after a collection
# =================================================
#
# While the program of a main runs, Reg.next is the mark: the address at which it looks for an offer, or Reg.lim. Fun.collect of a main
# sets nil there first, since a collection reads this register as a value (Mark.off), and sets the mark after it, with the words
# that are left up to the next offer (Mark.set).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../main.bend as Ma
import ../collect.bend as Co
import ./row_free.bend as Rf
import ./collect_run.bend as Cr
import ./collect_mid.bend as Cm

def Ws() -> Data:
  List<&2, Nt.Wd>

# d words from hp on, or the limit
def Far(+d: Nat, +hp: Nat) -> Nat:
  Nat.add(d, hp)

def Mark(+d: Nat, +hp: Nat, +lim: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(Far(d, hp), lim), Far(d, hp), lim)

# the words that are left past the limit
def Left(+d: Nat, +hp: Nat, +lim: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(Far(d, hp), lim), 0n, Nat.sub(Far(d, hp), lim))

def mark.lim(b: Bool, +far: Nat, +lim: Nat, e: {Nat.is_lt(far, lim) == b : Bool}) -> Sp.Le(Bool.pick(Nat, b, far, lim), lim):
  match b:
    case True{}:
      K.lt.weak(far, lim, e)
    case False{}:
      K.le.refl(lim)

# FACT: the mark is not past the limit
def mark.le(+d: Nat, +hp: Nat, +lim: Nat) -> Sp.Le(Mark(d, hp, lim), lim):
  mark.lim(Nat.is_lt(Far(d, hp), lim), Far(d, hp), lim, {==})

def sub.none(a: Nat, b: Nat, h: Sp.Le(a, b)) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b h:
    case 0n 0n _:
      {==}
    case 0n 1n+_ _:
      {==}
    case 1n+(+p) 0n e:
      K.ff({Nat.sub(1n+p, 0n) == 0n : Nat}, e)
    case 1n+(+p) 1n+(+q) h:
      sub.none(p, q, h)

def sub.less(+d: Nat, +hp: Nat, +lim: Nat, +room: Sp.Le(hp, lim), h: Sp.Alt(Sp.Le(lim, Far(d, hp)), Sp.Le(1n+Far(d, hp), lim))) -> Sp.Le(Nat.sub(Far(d, hp), lim), d):
  match h:
    case Inl{le}:
      +x = Nat.sub(Far(d, hp), lim)
      L.lin([x, d, hp, lim], L.V{0n}, L.V{1n}, [L.F{L.V{2n}, L.V{3n}}, L.F{L.P{L.V{3n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}], (room, (L.le.eq(Nat.add(lim, x), Far(d, hp), K.le.sub(lim, Far(d, hp), le)), Unit{})), {==})
    case Inr{+lt}:
      %Equal.sym(Nat, Nat.sub(Far(d, hp), lim), 0n, sub.none(Far(d, hp), lim, K.le.trans(Far(d, hp), 1n+Far(d, hp), lim, L.le.up(1n, Far(d, hp)), lt))) : Sp.Le(_, d)
      K.le.of_zero(d)

def left.of(b: Bool, +d: Nat, +hp: Nat, +lim: Nat, +room: Sp.Le(hp, lim)) -> Sp.Le(Bool.pick(Nat, b, 0n, Nat.sub(Far(d, hp), lim)), d):
  match b:
    case True{}:
      K.le.of_zero(d)
    case False{}:
      sub.less(d, hp, lim, room, M.le.or(lim, Far(d, hp)))

# FACT: no more words are left than there were
def left.le(+d: Nat, +hp: Nat, +lim: Nat, +room: Sp.Le(hp, lim)) -> Sp.Le(Left(d, hp, lim), d):
  left.of(Nat.is_lt(Far(d, hp), lim), d, hp, lim, room)

# The code
# --------

def Regs.marked(+hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +d: Nat) -> Sp.Regs:
  Sp.Regs{hp, lim, from, to, top, full, end, Nt.Wd.adr{Mark(d, hp, lim)}}

def pick.adr(b: Bool, -x: Nat, -y: Nat) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.adr{x}}, Some{Nt.Wd.adr{y}}) == Some{Nt.Wd.adr{Bool.pick(Nat, b, x, y)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def far.run(+d: Nat, +hp: Nat, -w: Maybe<&2, Nt.Wd>, e: {w == Some{Nt.Wd.num{d}} : Maybe<&2, Nt.Wd>}, f: {Nt.Nat.fits(Far(d, hp)) == True{} : Bool}) -> {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{hp}}, w) == Some{Nt.Wd.adr{Far(d, hp)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, w, Some{Nt.Wd.num{d}}, e) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{hp}}, _) == Some{Nt.Wd.adr{Far(d, hp)}} : Maybe<&2, Nt.Wd>}
  O.plus(hp, d, f)

def mark.run(-x: Maybe<&2, Nt.Wd>, +far: Nat, +lim: Nat, e: {x == Some{Nt.Wd.adr{far}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, x, Some{Nt.Wd.adr{lim}}), x, Some{Nt.Wd.adr{lim}}) == Some{Nt.Wd.adr{Bool.pick(Nat, Nat.is_lt(far, lim), far, lim)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.adr{far}}, e) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.adr{lim}}), _, Some{Nt.Wd.adr{lim}}) == Some{Nt.Wd.adr{Bool.pick(Nat, Nat.is_lt(far, lim), far, lim)}} : Maybe<&2, Nt.Wd>}
  pick.adr(Nat.is_lt(far, lim), far, lim)

def left.if(b: Bool, +far: Nat, +lim: Nat, +e: {Nat.is_lt(far, lim) == b : Bool}, +f: {Nt.Nat.fits(far) == True{} : Bool}) ->
  {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.num{0n}}, Nt.Exp.op.run(Nt.Op.span{}, Some{Nt.Wd.adr{far}}, Some{Nt.Wd.adr{lim}})) == Some{Nt.Wd.num{Bool.pick(Nat, b, 0n, Nat.sub(far, lim))}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      {==}
    case False{}:
      O.span(far, lim, K.lt.not(far, lim, e), Rf.fits(Nat.sub(far, lim), far, K.sub.le(far, lim), f))

def left.run(-x: Maybe<&2, Nt.Wd>, +far: Nat, +lim: Nat, e: {x == Some{Nt.Wd.adr{far}} : Maybe<&2, Nt.Wd>}, f: {Nt.Nat.fits(far) == True{} : Bool}) ->
  {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, x, Some{Nt.Wd.adr{lim}}), Some{Nt.Wd.num{0n}}, Nt.Exp.op.run(Nt.Op.span{}, x, Some{Nt.Wd.adr{lim}})) == Some{Nt.Wd.num{Bool.pick(Nat, Nat.is_lt(far, lim), 0n, Nat.sub(far, lim))}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.adr{far}}, e) :
    {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.adr{lim}}), Some{Nt.Wd.num{0n}}, Nt.Exp.op.run(Nt.Op.span{}, _, Some{Nt.Wd.adr{lim}})) == Some{Nt.Wd.num{Bool.pick(Nat, Nat.is_lt(far, lim), 0n, Nat.sub(far, lim))}} : Maybe<&2, Nt.Wd>}
  left.if(Nat.is_lt(far, lim), far, lim, {==}, f)

def far.is(+d: Nat, +hp: Nat) -> {Nat.add(d, hp) == Far(d, hp) : Nat}:
  {==}

def far.fits(+d: Nat, +hp: Nat, +end: Nat, +cap: Ft.Cap(Sp.Pages.most(), end), +small: Sp.Le(d, U32.to_nat(Sp.Ask.most())), +he: Sp.Le(hp, end)) -> {Nt.Nat.fits(Far(d, hp)) == True{} : Bool}:
  Ft.near(Far(d, hp), end, cap, (%far.is(d, hp) : Sp.Le(_, Nat.add(U32.to_nat(Sp.Ask.most()), Nat.add(end, end))); Ft.near.sum(d, hp, U32.to_nat(Sp.Ask.most()), end, small, he)))

# FACT: the mark is set, and the word Carry.at has what is left
def mark.set(+q: Nat, +ls: Ws(), +m: Ws(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: Cr.Fs(), +res: Nt.Res, +c: Nt.Ins, +d: Nat, +ends: Cr.Ends(g, end), +l32: Sp.Le(32n, end),
  +has: {Nt.Mem.get(m, 28n) == Nt.Wd.num{d} : Nt.Wd}, +small: Sp.Le(d, U32.to_nat(Sp.Ask.most())), +he: Sp.Le(hp, end), rest: D.Does(c, q, ls, Cr.St(Nt.Wds.set(m, 28n, Nt.Wd.num{Left(d, hp, lim)}), Regs.marked(hp, lim, from, to, top, full, end, d), g), fs, res)) ->
  D.Does(Ma.Mark.set(Ma.Low.get(Ma.Carry.at()), c), q, ls, Cr.St(m, Sp.Regs{hp, lim, from, to, top, full, end, next}, g), fs, res):
  +pg = L.fst({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends)
  +cap = {L.snd({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends) : Ft.Cap(Sp.Pages.most(), end)}
  +ff = far.fits(d, hp, end, cap, small, he)
  +l29 = K.le.trans(29n, 32n, end, {==}, l32)
  +w = {Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.adr{28n}, 0n) : Maybe<&2, Nt.Wd>}
  +ew = {(%has : {w == Some{_} : Maybe<&2, Nt.Wd>}; O.load(m, Hp.Eng.pages(g), end, 28n, 0n, pg, l29)) : {w == Some{Nt.Wd.num{d}} : Maybe<&2, Nt.Wd>}}
  +x = {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{hp}}, w) : Maybe<&2, Nt.Wd>}
  +ex = {far.run(d, hp, w, ew, ff) : {x == Some{Nt.Wd.adr{Far(d, hp)}} : Maybe<&2, Nt.Wd>}}
  +r1 = Regs.marked(hp, lim, from, to, top, full, end, d)
  +v = {Nt.Wd.num{Left(d, hp, lim)} : Nt.Wd}
  (Nt.Wd.adr{Mark(d, hp, lim)}, (mark.run(x, Far(d, hp), lim, ex),
    (28n, (v, (Cr.St(Nt.Wds.set(m, 28n, v), r1, g), ({==}, (left.run(x, Far(d, hp), lim, ex, ff), (O.store(m, r1, g, end, 28n, v, pg, l29, {==}), rest))))))))

def local.is(+m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +ls: Ws(), +i: Nat, +w: Nt.Wd, h: Cm.Is(ls, i, w)) -> {Nt.State.exp(Cr.St(m, r, g), Rt.L(i), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  h

# FACT: the function of the header h goes on with the n words at b
def go.on(+q: Nat, +u: Nat, +n: Nat, +ls: Ws(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +fs: Cr.Fs(), +end: Nat, +ends: Cr.Ends(g, end), +b: Nat, +h: Nt.Wd, +le: Sp.Le(Nat.add(n, b), end), +at: Cm.Is(ls, 4n+n, Nt.Wd.adr{b}), +ah: Cm.Is(ls, 1n+n, h)) ->
  D.Does(Co.Go.on(u, n, Rt.L(4n+n)), q, ls, Cr.St(m, r, g), fs, Sp.Wd.run(q, h, Hp.Mem.words(n, m, b), Cr.St(m, r, g), fs)):
  +pg = L.fst({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Sp.Pages.most(), end), ends)
  (Hp.Mem.words(n, m, b), (h, (Lo.loads(n, 4n+n, 0n, ls, m, r, g, b, end, pg, at, le), (local.is(m, r, g, ls, 1n+n, h, ah), {==}))))
