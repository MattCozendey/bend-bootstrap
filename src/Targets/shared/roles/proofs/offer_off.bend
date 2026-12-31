# roles: main does not offer
# ==========================
#
# The code Dist.bad of Fun.offer: the next offer is further away and has fewer words, and main goes on with the call A. Only the
# words 25, 28 and 38 and the register of the mark change.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_free.bend as Fr
import ../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../main.bend as Ma
import ../pays.bend as Py
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./tail_run.bend as Tr
import ./said_put.bend as Sp

def Pick(b: Bool, x: Nat, y: Nat) -> Nat:
  match b:
    case True{}:
      x
    case False{}:
      y

# no distance is more than this
def Far() -> Nat:
  U32.to_nat(Gc.Ask.most())

def le.fits(+a: Nat, +b: Nat, +le: Gc.Le(a, b), +h: Gc.Le(b, U32.to_nat(Gc.Ask.most()))) -> {Nt.Nat.fits(a) == True{} : Bool}:
  Ft.fits.le(a, Gc.Ask.most(), K.le.trans(a, b, U32.to_nat(Gc.Ask.most()), le, h))

# The mark
# --------

def Past(+d: Nat, +r: Gc.Regs) -> Nat:
  Nat.add(d, Gc.Regs.hp(r))

# the address of the mark, and how many words of the distance are after the next collection
def Mark(+d: Nat, +r: Gc.Regs) -> Nat:
  Pick(Nat.is_lt(Past(d, r), Hp.Regs.lim(r)), Past(d, r), Hp.Regs.lim(r))

def Carry(+d: Nat, +r: Gc.Regs) -> Nat:
  Pick(Nat.is_lt(Past(d, r), Hp.Regs.lim(r)), 0n, Nat.sub(Past(d, r), Hp.Regs.lim(r)))

def mark.pick(b: Bool, +a: Nat, +l: Nat) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.adr{a}}, Some{Nt.Wd.adr{l}}) == Some{Nt.Wd.adr{Pick(b, a, l)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def carry.pick(b: Bool, +a: Nat, +l: Nat, +lt: {Nat.is_lt(a, l) == b : Bool}, +fa: {Nt.Nat.fits(Nat.sub(a, l)) == True{} : Bool}) ->
  {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.num{0n}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{a}, Nt.Wd.adr{l})) == Some{Nt.Wd.num{Pick(b, 0n, Nat.sub(a, l))}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      {==}
    case False{}:
      O.span(a, l, K.lt.not(a, l, lt), fa)

# LEMMA: the code of the mark
def mark.does(+d: Nat, +e: Nt.Exp, +c: Nt.Ins, +m: T.Mem(), r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(32n, end), +ls: T.Mem(), +q: Nat, +fs: R.Funs(), +z: Nt.Res,
  +he: R.Num(m, r, g, ls, e, d), +hk: R.Num(m, Hp.Regs.keep(r, Nt.Wd.adr{Mark(d, r)}), g, ls, e, d), +fd: {Nt.Nat.fits(Past(d, r)) == True{} : Bool},
  next: Do.Does(c, q, ls, R.St(Nt.Wds.set(m, 28n, Nt.Wd.num{Carry(d, r)}), Hp.Regs.keep(r, Nt.Wd.adr{Mark(d, r)}), g), fs, z)) -> Do.Does(Ma.Mark.set(e, c), q, ls, R.St(m, r, g), fs, z):
  match r he hk fd next:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end2, +nx} +he +hk +fd next:
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end2, nx} : Gc.Regs}
      +p = Nat.add(d, hp)
      +w = {Nt.Wd.adr{Mark(d, rs)} : Nt.Wd}
      +r2 = {Gc.Regs{hp, lim, from, to, top, full, end2, w} : Gc.Regs}
      +plus = {O.plus(hp, d, fd) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{hp}, Nt.Wd.num{d}) == Some{Nt.Wd.adr{p}} : Maybe<&2, Nt.Wd>}}
      (w, ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, rs, g), e, ls), Some{Nt.Wd.num{d}}, he) :
          {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{hp}}, _), Some{Nt.Wd.adr{lim}}), Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{hp}}, _), Some{Nt.Wd.adr{lim}}) == Some{w} : Maybe<&2, Nt.Wd>};
          %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{hp}, Nt.Wd.num{d}), Some{Nt.Wd.adr{p}}, plus) :
            {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.adr{lim}}), _, Some{Nt.Wd.adr{lim}}) == Some{w} : Maybe<&2, Nt.Wd>};
          mark.pick(Nat.is_lt(p, lim), p, lim)),
        (28n, (Nt.Wd.num{Carry(d, rs)}, (R.St(Nt.Wds.set(m, 28n, Nt.Wd.num{Carry(d, rs)}), r2, g), ({==},
          ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r2, g), e, ls), Some{Nt.Wd.num{d}}, hk) :
              {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{hp}}, _), Some{Nt.Wd.adr{lim}}), Some{Nt.Wd.num{0n}}, Nt.Exp.op.run(Nt.Op.span{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{hp}}, _), Some{Nt.Wd.adr{lim}})) ==
                Some{Nt.Wd.num{Carry(d, rs)}} : Maybe<&2, Nt.Wd>};
            %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{hp}, Nt.Wd.num{d}), Some{Nt.Wd.adr{p}}, plus) :
              {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.adr{lim}}), Some{Nt.Wd.num{0n}}, Nt.Exp.op.run(Nt.Op.span{}, _, Some{Nt.Wd.adr{lim}})) == Some{Nt.Wd.num{Carry(d, rs)}} : Maybe<&2, Nt.Wd>};
            carry.pick(Nat.is_lt(p, lim), p, lim, {==}, Sg.fits.less(Nat.sub(p, lim), p, K.sub.le(p, lim), fd))),
          (O.store(m, r2, g, end, 28n, Nt.Wd.num{Carry(d, rs)}, pg, K.le.trans(29n, 32n, end, {==}, le), {==}), next))))))))

# the way ends as that of the rest does
def mark.ends(+d: Nat, +e: Nt.Exp, +c: Nt.Ins, +m: T.Mem(), r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(32n, end), +ls: T.Mem(), +q: Nat, +fs: R.Funs(), +z: Nt.Res, +he: R.Num(m, r, g, ls, e, d), +hk: R.Num(m, Hp.Regs.keep(r, Nt.Wd.adr{Mark(d, r)}), g, ls, e, d), +fd: {Nt.Nat.fits(Past(d, r)) == True{} : Bool}, +next: Do.Does(c, q, ls, R.St(Nt.Wds.set(m, 28n, Nt.Wd.num{Carry(d, r)}), Hp.Regs.keep(r, Nt.Wd.adr{Mark(d, r)}), g), fs, z), +x9: Nt.Wd, +us9: T.Mem(), +t9: Nt.State, h9: Tr.Ends(c, q, ls, R.St(Nt.Wds.set(m, 28n, Nt.Wd.num{Carry(d, r)}), Hp.Regs.keep(r, Nt.Wd.adr{Mark(d, r)}), g), fs, z, next, x9, us9, t9)) ->
  Tr.Ends(Ma.Mark.set(e, c), q, ls, R.St(m, r, g), fs, z, mark.does(d, e, c, m, r, g, end, pg, le, ls, q, fs, z, he, hk, fd, next), x9, us9, t9):
  match r he hk fd next h9:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end2, +nx} +he +hk +fd next h9:
      h9

# The distance and the words of an offer
# --------------------------------------

def Halves(n: Nat, d: Nat) -> Nat:
  match n:
    case 0n:
      d
    case 1n+p:
      Nt.Nat.half(Halves(p, d))

def halves.le(n: Nat, +d: Nat) -> Gc.Le(Halves(n, d), d):
  match n:
    case 0n:
      K.le.refl(d)
    case 1n+(+p):
      +h = Halves(p, d)
      +k = Nt.Nat.half(h)
      K.le.trans(k, h, d, K.le.trans(k, Nat.add(k, k), h, K.le.add(k, k), Fr.half.le(h)), halves.le(p, d))

def halves.exp(n: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +d: Nat, +he: R.Num(m, r, g, ls, e, d), +fd: Gc.Le(d, U32.to_nat(Gc.Ask.most()))) -> R.Num(m, r, g, ls, Ma.Exp.halves(n, e), Halves(n, d)):
  match n:
    case 0n:
      he
    case 1n+(+p):
      +h = Halves(p, d)
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Ma.Exp.halves(p, e), ls), Some{Nt.Wd.num{h}}, halves.exp(p, m, r, g, ls, e, d, he, fd)) :
        {Nt.Exp.op.run(Nt.Op.half{}, _, Some{Nt.Wd.none{}}) == Some{Nt.Wd.num{Nt.Nat.half(h)}} : Maybe<&2, Nt.Wd>}
      O.half(h, Nt.Wd.none{}, le.fits(Halves(1n+p, d), d, halves.le(1n+p, d), fd))

# the next distance after d
def Next(+p: Py.Pays, +d: Nat) -> Nat:
  Pick(Nat.is_lt(d, Py.Pays.most(p)), Nat.add(d, d), d)

# the next number of words, for the distance d
def Few(+p: Py.Pays, +d: Nat) -> Nat:
  +h = Halves(Py.Pays.small(p), d)
  Pick(Nat.is_lt(h, Py.Pays.least(p)), Py.Pays.least(p), Pick(Nat.is_lt(h, Ma.Offer.words()), h, Ma.Offer.words()))

def num.pick(b: Bool, +x: Nat, +y: Nat) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{y}}) == Some{Nt.Wd.num{Pick(b, x, y)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def next.sum(+d: Nat, +most: Nat, +lt: Gc.Le(1n+d, most)) -> Gc.Le(Nat.add(d, d), Nat.add(most, most)):
  L.lin([d, most], L.P{L.V{0n}, L.V{0n}}, L.P{L.V{1n}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (lt, (lt, Unit{})), {==})

def next.pick(b: Bool, +d: Nat, +most: Nat, +lt: {Nat.is_lt(d, most) == b : Bool}, +le: Gc.Le(d, Far()), +two: Gc.Le(Nat.add(most, most), Far())) -> Gc.Le(Pick(b, Nat.add(d, d), d), Far()):
  match b:
    case True{}:
      K.le.trans(Nat.add(d, d), Nat.add(most, most), Far(), next.sum(d, most, K.lt.le(d, most, lt)), two)
    case False{}:
      le

# the distance stays below its bound
def next.le(+p: Py.Pays, +d: Nat, +le: Gc.Le(d, Far()), +two: Gc.Le(Nat.add(Py.Pays.most(p), Py.Pays.most(p)), Far())) -> Gc.Le(Next(p, d), Far()):
  next.pick(Nat.is_lt(d, Py.Pays.most(p)), d, Py.Pays.most(p), {==}, le, two)

def twice.pick(b: Bool, +d: Nat, +most: Nat, +lt: {Nat.is_lt(d, most) == b : Bool}, +f: Gc.Le(Nat.add(most, most), U32.to_nat(Gc.Ask.most()))) ->
  {Nt.Exp.if.run(Some{b}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{d}, Nt.Wd.num{d}), Some{Nt.Wd.num{d}}) == Some{Nt.Wd.num{Pick(b, Nat.add(d, d), d)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      O.add(d, d, le.fits(Nat.add(d, d), Nat.add(most, most), next.sum(d, most, K.lt.le(d, most, lt)), f))
    case False{}:
      {==}

def next.exp(+p: Py.Pays, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +d: Nat, +he: R.Num(m, r, g, ls, e, d), +f: Gc.Le(Nat.add(Py.Pays.most(p), Py.Pays.most(p)), U32.to_nat(Gc.Ask.most()))) ->
  R.Num(m, r, g, ls, Nt.Exp.if{Nt.Test.lt{}, e, Rt.N(Py.Pays.most(p)), Nt.Exp.op{Nt.Op.add{}, e, e}, e}, Next(p, d)):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), e, ls), Some{Nt.Wd.num{d}}, he) :
    {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.num{Py.Pays.most(p)}}), Nt.Exp.op.run(Nt.Op.add{}, _, _), _) == Some{Nt.Wd.num{Next(p, d)}} : Maybe<&2, Nt.Wd>}
  twice.pick(Nat.is_lt(d, Py.Pays.most(p)), d, Py.Pays.most(p), {==}, f)

def few.exp(+p: Py.Pays, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +e: Nt.Exp, +d: Nat, +he: R.Num(m, r, g, ls, e, d), +fd: Gc.Le(d, U32.to_nat(Gc.Ask.most()))) ->
  R.Num(m, r, g, ls, Nt.Exp.if{Nt.Test.lt{}, Ma.Exp.halves(Py.Pays.small(p), e), Rt.N(Py.Pays.least(p)), Rt.N(Py.Pays.least(p)), Ma.Exp.least(Ma.Exp.halves(Py.Pays.small(p), e), Ma.Offer.words())}, Few(p, d)):
  +h = Halves(Py.Pays.small(p), d)
  +l = Py.Pays.least(p)
  +n = Ma.Offer.words()
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(R.St(m, r, g), Ma.Exp.halves(Py.Pays.small(p), e), ls), Some{Nt.Wd.num{h}}, halves.exp(Py.Pays.small(p), m, r, g, ls, e, d, he, fd)) :
    {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.num{l}}), Some{Nt.Wd.num{l}}, Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.num{n}}), _, Some{Nt.Wd.num{n}})) == Some{Nt.Wd.num{Few(p, d)}} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.if.run(Some{Nat.is_lt(h, n)}, Some{Nt.Wd.num{h}}, Some{Nt.Wd.num{n}}), Some{Nt.Wd.num{Pick(Nat.is_lt(h, n), h, n)}}, num.pick(Nat.is_lt(h, n), h, n)) :
    {Nt.Exp.if.run(Some{Nat.is_lt(h, l)}, Some{Nt.Wd.num{l}}, _) == Some{Nt.Wd.num{Few(p, d)}} : Maybe<&2, Nt.Wd>}
  num.pick(Nat.is_lt(h, l), l, Pick(Nat.is_lt(h, n), h, n))

def few.most(b: Bool, +h: Nat, +n: Nat, +lt: {Nat.is_lt(h, n) == b : Bool}) -> Gc.Le(Pick(b, h, n), n):
  match b:
    case True{}:
      K.lt.weak(h, n, lt)
    case False{}:
      K.le.refl(n)

def few.pick(b: Bool, +l: Nat, +x: Nat, +n: Nat, +hl: Gc.Le(l, n), +hx: Gc.Le(x, n)) -> Gc.Le(Pick(b, l, x), n):
  match b:
    case True{}:
      hl
    case False{}:
      hx

# and an offer never has more words than there is room for
def few.le(+p: Py.Pays, +d: Nat, +least: Gc.Le(Py.Pays.least(p), Ma.Offer.words())) -> Gc.Le(Few(p, d), Ma.Offer.words()):
  +h = Halves(Py.Pays.small(p), d)
  +n = Ma.Offer.words()
  few.pick(Nat.is_lt(h, Py.Pays.least(p)), Py.Pays.least(p), Pick(Nat.is_lt(h, n), h, n), n, least, few.most(Nat.is_lt(h, n), h, n, {==}))

# The run
# -------

# the numbers of the offers are in their words
def Dist(+p: Py.Pays, +m: T.Mem(), +d: Nat) -> Data:
  Gc.And({Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, Gc.Le(d, Far()))

# the bound is itself, by its name and by its number
def far.is() -> {Far() == U32.to_nat(Gc.Ask.most()) : Nat}:
  {==}

def far.le() -> Gc.Le(Far(), U32.to_nat(Gc.Ask.most())):
  %far.is() : Gc.Le(Far(), _)
  K.le.refl(Far())

# the numbers of the target
def Fine(+p: Py.Pays) -> Data:
  Gc.And(Gc.Le(Nat.add(Py.Pays.most(p), Py.Pays.most(p)), Far()), Gc.Le(Py.Pays.least(p), Ma.Offer.words()))

# no distance is too far from hp, and the least offer has room
def Sums(+p: Py.Pays, +hp: Nat) -> Data:
  Gc.And({Nt.Nat.fits(Nat.add(Far(), hp)) == True{} : Bool}, Fine(p))

def sums.at(+p: Py.Pays, +x: Nat, +y: Nat, e: {x == y : Nat}, h: Sums(p, x)) -> Sums(p, y):
  %e : Sums(p, _)
  h

def Mem(+p: Py.Pays, +m: T.Mem(), +r: Gc.Regs, +d: Nat) -> T.Mem():
  +e = Next(p, d)
  Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(m, 25n, Nt.Wd.num{e}), 38n, Nt.Wd.num{Few(p, e)}), 28n, Nt.Wd.num{Carry(e, r)})

def Regs(+p: Py.Pays, +r: Gc.Regs, +d: Nat) -> Gc.Regs:
  Hp.Regs.keep(r, Nt.Wd.adr{Mark(Next(p, d), r)})

# FACT: the code c goes on after an offer that did not help
def bad.does(+p: Py.Pays, +c: Nt.Ins, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(39n, end), +ls: T.Mem(), +q: Nat, +fs: R.Funs(), +z: Nt.Res, +d: Nat, dist: Dist(p, m, d), sums: Sums(p, Gc.Regs.hp(r)),
  next: Do.Does(c, q, ls, R.St(Mem(p, m, r, d), Regs(p, r, d), g), fs, z)) -> Do.Does(Ma.Dist.bad(p, c), q, ls, R.St(m, r, g), fs, z):
  match dist sums:
    case Tuple{+hd, +dm} Tuple{+far, Tuple{+ma, _}}:
      +e = Next(p, d)
      +m1 = {Nt.Wds.set(m, 25n, Nt.Wd.num{e}) : T.Mem()}
      +m2 = {Nt.Wds.set(m1, 38n, Nt.Wd.num{Few(p, e)}) : T.Mem()}
      +e26 = {K.le.trans(26n, 39n, end, {==}, le) : Gc.Le(26n, end)}
      +g1 = {Me.get.same(m, 25n, Nt.Wd.num{e}) : {Nt.Mem.get(m1, 25n) == Nt.Wd.num{e} : Nt.Wd}}
      +g2 = {Equal.trans(Nt.Wd, Nt.Mem.get(m2, 25n), Nt.Mem.get(m1, 25n), Nt.Wd.num{e}, Me.get.other(m1, 38n, 25n, Nt.Wd.num{Few(p, e)}, {==}), g1) : {Nt.Mem.get(m2, 25n) == Nt.Wd.num{e} : Nt.Wd}}
      +em = {next.le(p, d, dm, ma) : Gc.Le(e, Far())}
      (25n, (Nt.Wd.num{e}, (R.St(m1, r, g), ({==}, (next.exp(p, m, r, g, ls, Ma.Low.get(25n), d, Sp.low.exp(m, r, g, end, pg, ls, 25n, d, e26, hd), ma), (O.store(m, r, g, end, 25n, Nt.Wd.num{e}, pg, e26, {==}),
        (38n, (Nt.Wd.num{Few(p, e)}, (R.St(m2, r, g), ({==}, (few.exp(p, m1, r, g, ls, Ma.Low.get(25n), e, Sp.low.exp(m1, r, g, end, pg, ls, 25n, e, e26, g1), em),
          (O.store(m1, r, g, end, 38n, Nt.Wd.num{Few(p, e)}, pg, le, {==}),
            mark.does(e, Ma.Low.get(25n), c, m2, r, g, end, pg, K.le.trans(32n, 39n, end, {==}, le), ls, q, fs, z, Sp.low.exp(m2, r, g, end, pg, ls, 25n, e, e26, g2), Sp.low.exp(m2, Regs(p, r, d), g, end, pg, ls, 25n, e, e26, g2),
              Sg.fits.less(Past(e, r), Nat.add(Far(), Gc.Regs.hp(r)), L.le.right(e, Far(), Gc.Regs.hp(r), em), far), next)))))))))))))

# the way ends as that of the rest does
def bad.ends(+p: Py.Pays, +c: Nt.Ins, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(39n, end), +ls: T.Mem(), +q: Nat, +fs: R.Funs(), +z: Nt.Res, +d: Nat, dist: Dist(p, m, d), sums: Sums(p, Gc.Regs.hp(r)), +next: Do.Does(c, q, ls, R.St(Mem(p, m, r, d), Regs(p, r, d), g), fs, z), +x9: Nt.Wd, +us9: T.Mem(), +t9: Nt.State, h9: Tr.Ends(c, q, ls, R.St(Mem(p, m, r, d), Regs(p, r, d), g), fs, z, next, x9, us9, t9)) ->
  Tr.Ends(Ma.Dist.bad(p, c), q, ls, R.St(m, r, g), fs, z, bad.does(p, c, m, r, g, end, pg, le, ls, q, fs, z, d, dist, sums, next), x9, us9, t9):
  match dist sums:
    case Tuple{+hd, +dm} Tuple{+far, Tuple{+ma, _}}:
      +e = Next(p, d)
      +m1 = {Nt.Wds.set(m, 25n, Nt.Wd.num{e}) : T.Mem()}
      +m2 = {Nt.Wds.set(m1, 38n, Nt.Wd.num{Few(p, e)}) : T.Mem()}
      +e26 = {K.le.trans(26n, 39n, end, {==}, le) : Gc.Le(26n, end)}
      +g1 = {Me.get.same(m, 25n, Nt.Wd.num{e}) : {Nt.Mem.get(m1, 25n) == Nt.Wd.num{e} : Nt.Wd}}
      +g2 = {Equal.trans(Nt.Wd, Nt.Mem.get(m2, 25n), Nt.Mem.get(m1, 25n), Nt.Wd.num{e}, Me.get.other(m1, 38n, 25n, Nt.Wd.num{Few(p, e)}, {==}), g1) : {Nt.Mem.get(m2, 25n) == Nt.Wd.num{e} : Nt.Wd}}
      +em = {next.le(p, d, dm, ma) : Gc.Le(e, Far())}
      mark.ends(e, Ma.Low.get(25n), c, m2, r, g, end, pg, K.le.trans(32n, 39n, end, {==}, le), ls, q, fs, z, Sp.low.exp(m2, r, g, end, pg, ls, 25n, e, e26, g2), Sp.low.exp(m2, Regs(p, r, d), g, end, pg, ls, 25n, e, e26, g2),
        Sg.fits.less(Past(e, r), Nat.add(Far(), Gc.Regs.hp(r)), L.le.right(e, Far(), Gc.Regs.hp(r), em), far), next, x9, us9, t9, h9)
