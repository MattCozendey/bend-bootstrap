# selection: Rt.split
# ===================
#
# A constructor as a pair: its label, and the chain of the pairs of its fields. The words
# that make a number have a pair or two that the code writes out; Rt.chain makes those of
# a cell, from the last field to the first.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Prims/proofs/kit.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_ops.bend as O
import ../../Runtime/proofs/gc_size.bend as Gz
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_ensure.bend as En
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/gc_layout.bend as Y
import ../../Runtime/proofs/arr_hold.bend as Ah
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_half.bend as Af
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_pt.bend as Sp
import ./sim_good.bend as Sg
import ./sim_arm.bend as Sm
import ./sim_open.bend as Op
import ./sim_seen.bend as Sk
import ./sim_node.bend as Nd
import ./sim_flat.bend as Sf
import ./sim_array.bend as Sy
import ./rt_kit.bend as Rk
import ./rt_links.bend as Rl

# Fields
# ------

# the fields vs from the index i on
def Drop(i: Nat, vs: Fl.Val) -> Fl.Val:
  match i vs:
    case 0n v0:
      v0
    case 1n+j Fl.Val.con{_, b}:
      Drop(j, b)
    case 1n+_ _:
      Fl.Val.nil{}

# the field i is u, and the others follow it
def Field.is(+vs: Fl.Val, +i: Nat) -> Data:
  Hp.Ex(Fl.Val, u => Gc.And({Fl.Val.at(vs, i) == Some{u} : Maybe<&2, Fl.Val>}, Gc.And({Drop(i, vs) == Fl.Val.con{u, Drop(1n+i, vs)} : Fl.Val}, Gc.And(Ss.T(Fl.Val.is_term(u)), Ss.T(Re.Val.is_good(u, Re.Place.value{}))))))

def field.is(vs: Fl.Val, i: Nat, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), lt: Ss.T(Nat.is_lt(i, Fl.Val.length(vs)))) -> Field.is(vs, i):
  match vs i:
    case Fl.Val.con{+a, +b} 0n:
      (a, ({==}, ({==}, (Rk.field.term(a, b, good), Rk.field.good(a, b, good)))))
    case Fl.Val.con{+a, +b} 1n+j:
      field.is(b, j, Rk.field.rest(a, b, good), lt)
    case Fl.Val.nil{} +i0:
      K.lt.zero(Field.is(Fl.Val.nil{}, i0), i0, lt)
    case Fl.Val.lab{+k0} +i0:
      K.ff(Field.is(Fl.Val.lab{k0}, i0), good)
    case Fl.Val.rfl{} +i0:
      K.ff(Field.is(Fl.Val.rfl{}, i0), good)
    case Fl.Val.opq{} +i0:
      K.ff(Field.is(Fl.Val.opq{}, i0), good)
    case Fl.Val.tup{+q0, +a0, +b0} +i0:
      K.ff(Field.is(Fl.Val.tup{q0, a0, b0}, i0), good)
    case Fl.Val.ctor{+k0, +vs0} +i0:
      K.ff(Field.is(Fl.Val.ctor{k0, vs0}, i0), good)
    case Fl.Val.nat{+n0} +i0:
      K.ff(Field.is(Fl.Val.nat{n0}, i0), good)
    case Fl.Val.u32{+u0} +i0:
      K.ff(Field.is(Fl.Val.u32{u0}, i0), good)
    case Fl.Val.word{+n0, +w0} +i0:
      K.ff(Field.is(Fl.Val.word{n0, w0}, i0), good)
    case Fl.Val.odd{+k0} +i0:
      K.ff(Field.is(Fl.Val.odd{k0}, i0), good)
    case Fl.Val.fun{+f0, +vs0} +i0:
      K.ff(Field.is(Fl.Val.fun{f0, vs0}, i0), good)
    case Fl.Val.exp{+f0, +vs0} +i0:
      K.ff(Field.is(Fl.Val.exp{f0, vs0}, i0), good)

def drop.all(vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}:
  match vs:
    case Fl.Val.con{+a, +b}:
      drop.all(b, Rk.field.rest(a, b, good))
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{+k0}:
      K.ff({Drop(Fl.Val.length(Fl.Val.lab{k0}), Fl.Val.lab{k0}) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.rfl{}:
      K.ff({Drop(Fl.Val.length(Fl.Val.rfl{}), Fl.Val.rfl{}) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.opq{}:
      K.ff({Drop(Fl.Val.length(Fl.Val.opq{}), Fl.Val.opq{}) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ff({Drop(Fl.Val.length(Fl.Val.tup{q0, a0, b0}), Fl.Val.tup{q0, a0, b0}) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.ctor{+k0, +vs0}:
      K.ff({Drop(Fl.Val.length(Fl.Val.ctor{k0, vs0}), Fl.Val.ctor{k0, vs0}) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.nat{+n0}:
      K.ff({Drop(Fl.Val.length(Fl.Val.nat{n0}), Fl.Val.nat{n0}) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.u32{+u0}:
      K.ff({Drop(Fl.Val.length(Fl.Val.u32{u0}), Fl.Val.u32{u0}) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.word{+n0, +w0}:
      K.ff({Drop(Fl.Val.length(Fl.Val.word{n0, w0}), Fl.Val.word{n0, w0}) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.odd{+k0}:
      K.ff({Drop(Fl.Val.length(Fl.Val.odd{k0}), Fl.Val.odd{k0}) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.fun{+f0, +vs0}:
      K.ff({Drop(Fl.Val.length(Fl.Val.fun{f0, vs0}), Fl.Val.fun{f0, vs0}) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.exp{+f0, +vs0}:
      K.ff({Drop(Fl.Val.length(Fl.Val.exp{f0, vs0}), Fl.Val.exp{f0, vs0}) == Fl.Val.nil{} : Fl.Val}, good)

def drop.good(i: Nat, vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> Ss.T(Re.Val.is_good(Drop(i, vs), Re.Place.fields{})):
  match i vs:
    case 0n _:
      good
    case 1n+j Fl.Val.con{+a, +b}:
      drop.good(j, b, Rk.field.rest(a, b, good))
    case 1n+_ Fl.Val.nil{}:
      {==}
    case 1n+_ Fl.Val.lab{_}:
      {==}
    case 1n+_ Fl.Val.rfl{}:
      {==}
    case 1n+_ Fl.Val.opq{}:
      {==}
    case 1n+_ Fl.Val.tup{_, _, _}:
      {==}
    case 1n+_ Fl.Val.ctor{_, _}:
      {==}
    case 1n+_ Fl.Val.nat{_}:
      {==}
    case 1n+_ Fl.Val.u32{_}:
      {==}
    case 1n+_ Fl.Val.word{_, _}:
      {==}
    case 1n+_ Fl.Val.odd{_}:
      {==}
    case 1n+_ Fl.Val.fun{_, _}:
      {==}
    case 1n+_ Fl.Val.exp{_, _}:
      {==}

# Sums
# ----

def sub.zero(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# a constructor has few fields: the numbers of Rt.chain fit
def few.fits(+n: Nat, +few: Gc.Le(n, 15n)) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Ft.fits.le(n, 15, few)

def sub.one(+i: Nat, +few: Gc.Le(1n+i, 15n)) -> {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+i}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>}:
  +e = sub.zero(i)
  %e : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+i}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  O.sub(1n+i, 1n, K.le.of_zero(i), (%Equal.sym(Nat, Nat.sub(i, 0n), i, e) : {Nt.Nat.fits(_) == True{} : Bool}; few.fits(i, K.le.trans(i, 1n+i, 15n, K.le.succ(i, i, K.le.refl(i)), few))))

# a word that is loaded lies in the memory
def load.if(ok: Bool, +m: List<&2, Nt.Wd>, +b: Nat, +v: Nt.Wd, e: {Nt.Mem.load.if(ok, m, b) == Some{v} : Maybe<&2, Nt.Wd>}) -> {ok == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, v, e)

def load.fits(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +b: Nat, +v: Nt.Wd,
  e: {Nt.Mem.load.if(Nt.Mem.has(b, Hp.Eng.pages(g)), m, b) == Some{v} : Maybe<&2, Nt.Wd>}) -> {Nt.Nat.fits(b) == True{} : Bool}:
  +end = Nat.mul(Hp.Eng.pages(g), Nt.Page.words())
  Ft.below(b, end, En.cap.of(g, end, Gr.live.engine(y, q, max, r, g, new, old, live), {==}), K.le.trans(b, 1n+b, end, K.le.succ(b, b, K.le.refl(b)), K.lt.le(b, end, load.if(Nt.Mem.has(b, Hp.Eng.pages(g)), m, b, v, e))))

# Rt.chain
# --------

def Unit.name() -> List<&2, Word(8n)>:
  Pg.Program.name.unit()

def Chain.last() -> Nt.Ins:
  Rt.Two(Rt.Op1(Nt.Op.label{}, Rt.L(2n)), Rt.L(3n), Nt.Ins.ret{Rt.L(4n)})

def Chain.next() -> Nt.Ins:
  Nt.Ins.let{Rt.Sub(Rt.L(1n), Rt.N(1n)), Rt.Two(Nt.Exp.load{Rt.Plus(Rt.L(0n), Rt.L(4n)), 0n}, Rt.L(3n), Rt.Go(Rt.Rt.chain(), [Rt.L(0n), Rt.L(4n), Rt.L(2n), Rt.L(5n)]))}

def Chain.code() -> Nt.Ins:
  Rt.Eq(Rt.L(1n), Rt.N(0n), Chain.last(), Chain.next())

# Rt.chain with i fields left of the constructor at the address j, whose word is w; t is the
# chain of the others
def Chain(+x: Ss.Fix, +n: Nat, +j: Nat, +i: Nat, +w: Nt.Wd, +t: Nt.Wd, +c: Ss.Here) -> Nt.Res:
  Ss.Helper.run(x, n, Rt.Rt.chain(), [Nt.Wd.adr{j}, Nt.Wd.num{i}, w, t], c)

def chain.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Rt.Rt.chain()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.chain()}, 4n, Chain.code()}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

# the code after the test whether i is 0
def chain.test(+x: Ss.Fix, +n: Nat, +j: Nat, +i: Nat, +b: Bool, +w: Nt.Wd, +t: Nt.Wd, +c: Ss.Here, e: {Nat.is_eq(i, 0n) == b : Bool}) ->
  {Chain(x, n, j, i, w, t, c) == Nt.Ins.run(n, Sr.Pick(b, Chain.last(), Chain.next()), [Nt.Wd.adr{j}, Nt.Wd.num{i}, w, t], Ss.Here.state(c), Ss.Fix.fs(x)) : Nt.Res}:
  +ls = {[Nt.Wd.adr{j}, Nt.Wd.num{i}, w, t] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Chain(x, n, j, i, w, t, c), Nt.Ins.run(n, Chain.code(), ls, Ss.Here.state(c), Ss.Fix.fs(x)), Nt.Ins.run(n, Sr.Pick(b, Chain.last(), Chain.next()), ls, Ss.Here.state(c), Ss.Fix.fs(x)),
    Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.chain()}, 4n, Chain.code(), ls, Ss.Here.state(c), Ss.Fix.fs(x), chain.found(x), {==}),
    Sr.run.if(n, b, Nt.Test.eq{}, Rt.L(1n), Rt.N(0n), Chain.last(), Chain.next(), ls, Ss.Here.state(c), Ss.Fix.fs(x),
      Rk.test.two(c, Nt.Test.eq{}, Rt.L(1n), Rt.N(0n), ls, Nt.Wd.num{i}, Nt.Wd.num{0n}, Some{b}, Rk.exp.loc(c, 1n, ls, Nt.Wd.num{i}, {==}), Rk.exp.imm(c, Nt.Wd.num{0n}, ls), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Nat.is_eq(i, 0n), b, e))))

# at the end it makes the pair of the label
def chain.last(+x: Ss.Fix, +n: Nat, +j: Nat, +uj: Bool, +k: List<&2, Word(8n)>, +m: Nat, +d: Bool, +t: Nt.Wd, +c: Ss.Here, +t2: Nt.Wd, +c2: Ss.Here, e: {Nt.State.cell(Ss.Here.state(c), Nt.Cell.pair{Bk.Quan.Q1{}}, [Nt.Wd.lab{k}, t]) == Nt.Made{t2, Ss.Here.state(c2)} : Nt.Made}) ->
  {Chain(x, n, j, 0n, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, j, uj}, t, c) == Nt.Res.ret{t2, Ss.Here.state(c2)} : Nt.Res}:
  +w = {Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, j, uj} : Nt.Wd}
  +ls = {[Nt.Wd.adr{j}, Nt.Wd.num{0n}, w, t] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Chain(x, n, j, 0n, w, t, c), Nt.Ins.run(n, Chain.last(), ls, Ss.Here.state(c), Ss.Fix.fs(x)), Nt.Res.ret{t2, Ss.Here.state(c2)}, chain.test(x, n, j, 0n, True{}, w, t, c, {==}),
    Equal.trans(Nt.Res, Nt.Ins.run(n, Chain.last(), ls, Ss.Here.state(c), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.ret{Rt.L(4n)}, Nt.Wds.snoc(ls, t2), Ss.Here.state(c2), Ss.Fix.fs(x)), Nt.Res.ret{t2, Ss.Here.state(c2)},
      Sr.run.cell(n, Nt.Cell.pair{Bk.Quan.Q1{}}, [Rt.Op1(Nt.Op.label{}, Rt.L(2n)), Rt.L(3n)], Nt.Ins.ret{Rt.L(4n)}, ls, Ss.Here.state(c), Ss.Fix.fs(x), [Nt.Wd.lab{k}, t], t2, Ss.Here.state(c2),
        Rk.exps.two(c, Rt.Op1(Nt.Op.label{}, Rt.L(2n)), Rt.L(3n), ls, Nt.Wd.lab{k}, t, Rk.exp.op(c, Nt.Op.label{}, Rt.L(2n), Sl.Exp.any(), ls, w, Nt.Wd.none{}, Some{Nt.Wd.lab{k}}, Rk.exp.loc(c, 2n, ls, w, {==}), Rk.exp.imm(c, Nt.Wd.none{}, ls), {==}), Rk.exp.loc(c, 3n, ls, t, {==})), e),
      Sr.run.ret(n, Rt.L(4n), Nt.Wds.snoc(ls, t2), Ss.Here.state(c2), Ss.Fix.fs(x), t2, Rk.exp.loc(c2, 4n, Nt.Wds.snoc(ls, t2), t2, {==}))))

def exp.sum(c: Ss.Here, +t: Nt.Cell, +d: Bool, +j: Nat, +uj: Bool, +i: Nat, +ls: List<&2, Nt.Wd>, +v: Nt.Wd, +a: Nt.Exp, g: {Nt.State.exp(Ss.Here.state(c), a, ls) == Some{Nt.Wd.adr{Nat.add(i, j)}} : Maybe<&2, Nt.Wd>},
  e: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{t, d, j, uj}}, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{a, 0n}, ls) == Some{v} : Maybe<&2, Nt.Wd>}:
  match c:
    case Ss.Here{+m, +r, +g0, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), a, ls), Some{Nt.Wd.adr{Nat.add(i, j)}}, g) : {Nt.Exp.load.run(m, Hp.Eng.pages(g0), _, 0n) == Some{v} : Maybe<&2, Nt.Wd>}
      e

# the word i of the cell at j, by its address
def exp.part(+c: Ss.Here, +t: Nt.Cell, +d: Bool, +j: Nat, +uj: Bool, +i: Nat, +ls: List<&2, Nt.Wd>, +v: Nt.Wd, g1: {Nt.State.exp(Ss.Here.state(c), Rt.L(0n), ls) == Some{Nt.Wd.adr{j}} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(c), Rt.L(4n), ls) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>},
  +fits: {Nt.Nat.fits(Nat.add(i, j)) == True{} : Bool}, e: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{t, d, j, uj}}, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.Plus(Rt.L(0n), Rt.L(4n)), 0n}, ls) == Some{v} : Maybe<&2, Nt.Wd>}:
  +sum = Rk.exp.op(c, Nt.Op.plus{}, Rt.L(0n), Rt.L(4n), ls, Nt.Wd.adr{j}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, j)}}, g1, g2, O.plus(j, i, fits))
  exp.sum(c, t, d, j, uj, i, ls, v, Rt.Plus(Rt.L(0n), Rt.L(4n)), sum, e)

# with fields left, the next pair, and one step for the jump
def chain.next(+x: Ss.Fix, +n: Nat, +j: Nat, +i: Nat, +w: Nt.Wd, +t: Nt.Wd, +c: Ss.Here, +v: Nt.Wd, +t2: Nt.Wd, +c2: Ss.Here, +few: Gc.Le(1n+i, 15n), +part: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.Plus(Rt.L(0n), Rt.L(4n)), 0n}, [Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, w, t, Nt.Wd.num{i}]) == Some{v} : Maybe<&2, Nt.Wd>},
  +e: {Nt.State.cell(Ss.Here.state(c), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]) == Nt.Made{t2, Ss.Here.state(c2)} : Nt.Made}) ->
  {Chain(x, n, j, 1n+i, w, t, c) == Nt.Ins.run(n, Rt.Go(Rt.Rt.chain(), [Rt.L(0n), Rt.L(4n), Rt.L(2n), Rt.L(5n)]), [Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, w, t, Nt.Wd.num{i}, t2], Ss.Here.state(c2), Ss.Fix.fs(x)) : Nt.Res}:
  +ls = {[Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, w, t] : List<&2, Nt.Wd>}
  +ls5 = {[Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, w, t, Nt.Wd.num{i}] : List<&2, Nt.Wd>}
  +jump = Rt.Go(Rt.Rt.chain(), [Rt.L(0n), Rt.L(4n), Rt.L(2n), Rt.L(5n)])
  +two = Rt.Two(Nt.Exp.load{Rt.Plus(Rt.L(0n), Rt.L(4n)), 0n}, Rt.L(3n), jump)
  +end = Nt.Ins.run(n, jump, Nt.Wds.snoc(ls5, t2), Ss.Here.state(c2), Ss.Fix.fs(x))
  Equal.trans(Nt.Res, Chain(x, n, j, 1n+i, w, t, c), Nt.Ins.run(n, Chain.next(), ls, Ss.Here.state(c), Ss.Fix.fs(x)), end, chain.test(x, n, j, 1n+i, False{}, w, t, c, {==}),
    Equal.trans(Nt.Res, Nt.Ins.run(n, Chain.next(), ls, Ss.Here.state(c), Ss.Fix.fs(x)), Nt.Ins.run(n, two, ls5, Ss.Here.state(c), Ss.Fix.fs(x)), end,
      Sr.run.let(n, Rt.Sub(Rt.L(1n), Rt.N(1n)), two, ls, Ss.Here.state(c), Ss.Fix.fs(x), Nt.Wd.num{i},
        Rk.exp.op(c, Nt.Op.sub{}, Rt.L(1n), Rt.N(1n), ls, Nt.Wd.num{1n+i}, Nt.Wd.num{1n}, Some{Nt.Wd.num{i}}, Rk.exp.loc(c, 1n, ls, Nt.Wd.num{1n+i}, {==}), Rk.exp.imm(c, Nt.Wd.num{1n}, ls), sub.one(i, few))),
      Sr.run.cell(n, Nt.Cell.pair{Bk.Quan.Q1{}}, [Nt.Exp.load{Rt.Plus(Rt.L(0n), Rt.L(4n)), 0n}, Rt.L(3n)], jump, ls5, Ss.Here.state(c), Ss.Fix.fs(x), [v, t], t2, Ss.Here.state(c2),
        Rk.exps.two(c, Nt.Exp.load{Rt.Plus(Rt.L(0n), Rt.L(4n)), 0n}, Rt.L(3n), ls5, v, t, part, Rk.exp.loc(c, 3n, ls5, t, {==})), e)))

# The loop
# --------

# the words that Rt.chain takes with i fields left
def Cells(i: Nat) -> Nat:
  match i:
    case 0n:
      2n
    case 1n+p:
      2n+Cells(p)

# r, a run of n steps, gives the pair of the label k and of the fields vs; or n is less than b
def Chained(+x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +vs: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(Nt.Wd, t => Hp.Ex(Ss.Here, c => Gc.And({r == Nt.Res.ret{t, Ss.Here.state(c)} : Nt.Res}, Rl.Linked(x, 0n, h, c, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, Fl.Val.chain(vs)}, t)))))

def chained.step(-x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -vs: Fl.Val, -b: Nat, -n: Nat, +r: Nt.Res, +q: Nt.Res, +e: {r == q : Nt.Res}, g: Chained(x, h, k, vs, b, n, q)) -> Chained(x, h, k, vs, 1n+b, 1n+n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(Equal.trans(Nt.Res, r, q, Nt.Res.more{}, e, m), lt)}
    case Inr{(t, (c, (m, l)))}:
      Inr{(t, (c, (Equal.trans(Nt.Res, r, q, Nt.Res.ret{t, Ss.Here.state(c)}, e, m), l)))}

# the old cells hold in the memory of c what they hold in that of h
def linked.old(-x: Ss.Fix, -need: Nat, h: Ss.Here, c: Ss.Here, -v: Fl.Val, -t: Nt.Wd, +z: Gc.Tree, +w: Nt.Wd, +hw: Ss.Here.holds(h, z, w), ln: Rl.Linked(x, need, h, c, v, t)) -> Rl.Old.holds(h, c, z, w):
  match h c ln:
    case Ss.Here{+m, _, _, +new, +old} Ss.Here{+mc, _, _, +nc, +oc} Tuple{_, Tuple{Tuple{+keeps, _}, _}}:
      Ah.keep(z, m, new, old, mc, new, old, Rl.keeps.narrow(m, new, old, mc, nc, oc, keeps), w, hw)

def lab.old(h: Ss.Here, c: Ss.Here, +k: List<&2, Word(8n)>) -> Rl.Old.holds(h, c, Re.Tree.of(Fl.Val.lab{k}), Nt.Wd.lab{k}):
  match h c:
    case Ss.Here{_, _, _, _, _} Ss.Here{_, _, _, _, _}:
      Inl{({==}, {==})}

# the word v of the field u, by the address of the cell
def Loaded(+h: Ss.Here, +c: Ss.Here, +t: Nt.Cell, +d: Bool, +j: Nat, +uj: Bool, +i: Nat, +u: Fl.Val) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{t, d, j, uj}}, i}, Nil{}) == Some{v} : Maybe<&2, Nt.Wd>}, Gc.And(Rl.Old.holds(h, c, Re.Tree.of(u), v), {Nt.Nat.fits(Nat.add(i, j)) == True{} : Bool})))

def up.room(+need: Nat, +hp: Nat, +hc: Nat, +s: Nat, +most: Nat, +nd: Gc.Le(Nat.add(need, hc), Nat.add(s, hp)), +room: Gc.Le(Nat.add(s, hp), most)) -> Gc.Le(hc, most):
  K.le.trans(hc, Nat.add(need, hc), most, L.le.up(need, hc), K.le.trans(Nat.add(need, hc), Nat.add(s, hp), most, nd, room))

def field.word(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +mc: List<&2, Nt.Wd>, +rc: Gc.Regs, +gc: Hp.Eng, +nc: List<&2, Gc.Spot>, +oc: List<&2, Gc.Spot>, +a: Nat,
  +live: Hp.Live(y, q, max, Hp.Regs.at(r, a), g, new, old), +eg: {gc == g : Hp.Eng}, +t: Nt.Cell, +d: Bool, +j: Nat, +uj: Bool, +i: Nat, +u: Fl.Val,
  o: Hp.Ex(Nt.Wd, v => Gc.And({Nt.Mem.load(mc, Hp.Eng.pages(g), Nt.Wd.ptr{t, d, j, uj}, i) == Some{v} : Maybe<&2, Nt.Wd>}, Gc.Alt(Ah.Holds(Re.Tree.of(u), mc, new, old, v), Gc.And({t == Nt.Cell.frame{} : Nt.Cell}, {Re.Tree.of(u) == Gc.Tree.leaf{v} : Gc.Tree}))))) ->
  Loaded(Ss.Here{m, r, g, new, old}, Ss.Here{mc, rc, gc, nc, oc}, t, d, j, uj, i, u):
  (+v, (+e, a1)) = o
  (v, ((%Equal.sym(Hp.Eng, gc, g, eg) : {Nt.Mem.load(mc, Hp.Eng.pages(_), Nt.Wd.ptr{t, d, j, uj}, i) == Some{v} : Maybe<&2, Nt.Wd>}; e : {Nt.State.exp(Ss.Here.state(Ss.Here{mc, rc, gc, nc, oc}), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{t, d, j, uj}}, i}, Nil{}) == Some{v} : Maybe<&2, Nt.Wd>}),
    (Sh.load.holds(Re.Tree.of(u), mc, new, old, v, t, Sp.tree.value(u), a1), load.fits(y, q, max, mc, Hp.Regs.at(r, a), g, new, old, live, Nat.add(i, j), v, e))))

# the field i of a cell of h, loaded in the memory of c: the old cells hold it
def field.load(x: Ss.Fix, +fine: Ss.Fix.fine(x), +need: Nat, h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), c: Ss.Here, -v: Fl.Val, -t0: Nt.Wd, +ln: Rl.Linked(x, need, h, c, v, t0), +t: Nt.Cell, +d: Bool, +j: Nat, +uj: Bool, +zs: Gc.Tree,
  +hw: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, Nt.Wd.ptr{t, d, j, uj}), +i: Nat, +u: Fl.Val, +at: {Hp.Tree.at(zs, i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}) -> Loaded(h, c, t, d, j, uj, i, u):
  match x fine h c ln:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{_, Tuple{Tuple{+keeps, Tuple{eg, _}}, Tuple{Tuple{low, nd}, _}}}:
      +a = Gc.Regs.hp(rc)
      +live = Hp.up(y, layout, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live0), a, low, up.room(need, Gc.Regs.hp(r), a, Fl.Split.room(), Hp.Regs.most(y, r), nd, room))
      field.word(y, layout, q, max, m, r, g, new, old, mc, rc, gc, nc, oc, a, live, eg, t, d, j, uj, i, u,
          Ah.load(y, layout, q, max, mc, Hp.Regs.at(r, a), g, new, old, live, t, d, zs, Nt.Wd.ptr{t, d, j, uj}, Rk.ptr.cell(t, d, zs, mc, new, old, j, uj, Ah.keep(Gc.Tree.cell{t, d, zs}, m, new, old, mc, new, old, Rl.keeps.narrow(m, new, old, mc, nc, oc, keeps), Nt.Wd.ptr{t, d, j, uj}, hw)), i, Re.Tree.of(u), at))

def jump.words(c: Ss.Here, +a: Nt.Wd, +n: Nt.Wd, +w: Nt.Wd, +t: Nt.Wd, +i: Nt.Wd, +t2: Nt.Wd) -> {Nt.State.exps(Ss.Here.state(c), [Rt.L(0n), Rt.L(4n), Rt.L(2n), Rt.L(5n)], [a, n, w, t, i, t2]) == Some{[a, i, w, t2]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match c:
    case Ss.Here{_, _, _, _, _}:
      {==}

# the next pair is made: with a step left the loop goes on
def chain.go(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})),
  +few: Gc.Le(Fl.Val.length(vs), 15n), +hw: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.ctor{k, m0}, d, Re.Val.tree(vs, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}), +i: Nat, +some: Gc.Le(1n+i, 15n), +t: Nt.Wd, +c: Ss.Here, +v: Nt.Wd, +t2: Nt.Wd, +c2: Ss.Here,
  +part: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.Plus(Rt.L(0n), Rt.L(4n)), 0n}, [Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}]) == Some{v} : Maybe<&2, Nt.Wd>},
  +e: {Nt.State.cell(Ss.Here.state(c), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]) == Nt.Made{t2, Ss.Here.state(c2)} : Nt.Made}, ln: Rl.Linked(x, Cells(i), h, c2, Fl.Val.chain(Drop(i, vs)), t2), ih: @+p: Nat -> @+c2: Ss.Here -> @+t2: Nt.Wd -> Rl.Linked(x, Cells(i), h, c2, Fl.Val.chain(Drop(i, vs)), t2) -> Chained(x, h, k, vs, i, p, Chain(x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2))) ->
  Chained(x, h, k, vs, 1n+i, n, Chain(x, n, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  match n:
    case 0n:
      Inl{(chain.next(x, 0n, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c, v, t2, c2, some, part, e), {==})}
    case 1n+(+p):
      +ls6 = {[Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}, t2] : List<&2, Nt.Wd>}
      chained.step(x, h, k, vs, i, p, Chain(x, 1n+p, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c), Chain(x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2),
        Equal.trans(Nt.Res, Chain(x, 1n+p, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c), Nt.Ins.run(1n+p, Rt.Go(Rt.Rt.chain(), [Rt.L(0n), Rt.L(4n), Rt.L(2n), Rt.L(5n)]), ls6, Ss.Here.state(c2), Ss.Fix.fs(x)), Chain(x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2),
          chain.next(x, 1n+p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c, v, t2, c2, some, part, e),
          Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.chain()}, [Rt.L(0n), Rt.L(4n), Rt.L(2n), Rt.L(5n)], ls6, Ss.Here.state(c2), Ss.Fix.fs(x), [Nt.Wd.adr{j}, Nt.Wd.num{i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2], jump.words(c2, Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}, t2))),
        ih(p, c2, t2, ln))

def part.exp(c: Ss.Here, +t: Nt.Cell, +d: Bool, +j: Nat, +uj: Bool, +i: Nat, +ls: List<&2, Nt.Wd>, +v: Nt.Wd, e: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{t, d, j, uj}}, i}, Nil{}) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{t, d, j, uj}}, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}:
  match c:
    case Ss.Here{_, _, _, _, _}:
      e

def chain.made(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})),
  +few: Gc.Le(Fl.Val.length(vs), 15n), +hw: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.ctor{k, m0}, d, Re.Val.tree(vs, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}), +i: Nat, +some: Gc.Le(1n+i, 15n), +t: Nt.Wd, +c: Ss.Here, +v: Nt.Wd, +u: Fl.Val, +dr: {Drop(i, vs) == Fl.Val.con{u, Drop(1n+i, vs)} : Fl.Val},
  +part: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.Plus(Rt.L(0n), Rt.L(4n)), 0n}, [Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}]) == Some{v} : Maybe<&2, Nt.Wd>},
  made: Rl.Link.made(x, Cells(i), h, c, u, Fl.Val.chain(Drop(1n+i, vs)), v, t), ih: @+p: Nat -> @+c2: Ss.Here -> @+t2: Nt.Wd -> Rl.Linked(x, Cells(i), h, c2, Fl.Val.chain(Drop(i, vs)), t2) -> Chained(x, h, k, vs, i, p, Chain(x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2))) -> Chained(x, h, k, vs, 1n+i, n, Chain(x, n, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  (+t2, (+c2, (e, ln))) = made
  chain.go(n, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, few, hw, i, some, t, c, v, t2, c2, part, e, (%Equal.sym(Fl.Val, Drop(i, vs), Fl.Val.con{u, Drop(1n+i, vs)}, dr) : Rl.Linked(x, Cells(i), h, c2, Fl.Val.chain(_), t2); ln : Rl.Linked(x, Cells(i), h, c2, Fl.Val.chain(Drop(i, vs)), t2)), ih)

def chain.loaded(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})),
  +few: Gc.Le(Fl.Val.length(vs), 15n), +hw: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.ctor{k, m0}, d, Re.Val.tree(vs, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}), +i: Nat, +some: Gc.Le(1n+i, 15n), +t: Nt.Wd, +c: Ss.Here, +ln: Rl.Linked(x, 2n+Cells(i), h, c, Fl.Val.chain(Drop(1n+i, vs)), t), +u: Fl.Val, +dr: {Drop(i, vs) == Fl.Val.con{u, Drop(1n+i, vs)} : Fl.Val},
  +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), l: Loaded(h, c, Nt.Cell.ctor{k, m0}, d, j, uj, i, u), ih: @+p: Nat -> @+c2: Ss.Here -> @+t2: Nt.Wd -> Rl.Linked(x, Cells(i), h, c2, Fl.Val.chain(Drop(i, vs)), t2) -> Chained(x, h, k, vs, i, p, Chain(x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2))) -> Chained(x, h, k, vs, 1n+i, n, Chain(x, n, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  (+v, (e, (hv, fits))) = l
  +ls5 = {[Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}] : List<&2, Nt.Wd>}
  chain.made(n, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, few, hw, i, some, t, c, v, u, dr,
    exp.part(c, Nt.Cell.ctor{k, m0}, d, j, uj, i, ls5, v, Rk.exp.loc(c, 0n, ls5, Nt.Wd.adr{j}, {==}), Rk.exp.loc(c, 4n, ls5, Nt.Wd.num{i}, {==}), fits, part.exp(c, Nt.Cell.ctor{k, m0}, d, j, uj, i, ls5, v, e)),
    Rl.link.step(x, fine, Cells(i), h, live0, room, c, u, Fl.Val.chain(Drop(1n+i, vs)), v, t, ln, hv, tu, gu, Sg.chain.term(Drop(1n+i, vs)), Sg.chain.good(Drop(1n+i, vs), drop.good(1n+i, vs, good))), ih)

def chain.field(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})),
  +few: Gc.Le(Fl.Val.length(vs), 15n), +hw: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.ctor{k, m0}, d, Re.Val.tree(vs, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}), +i: Nat, +some: Gc.Le(1n+i, 15n), +t: Nt.Wd, +c: Ss.Here, +ln: Rl.Linked(x, 2n+Cells(i), h, c, Fl.Val.chain(Drop(1n+i, vs)), t), f: Field.is(vs, i), ih: @+p: Nat -> @+c2: Ss.Here -> @+t2: Nt.Wd -> Rl.Linked(x, Cells(i), h, c2, Fl.Val.chain(Drop(i, vs)), t2) -> Chained(x, h, k, vs, i, p, Chain(x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2))) ->
  Chained(x, h, k, vs, 1n+i, n, Chain(x, n, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  (+u, (at, (dr, (tu, gu)))) = f
  chain.loaded(n, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, few, hw, i, some, t, c, ln, u, dr, tu, gu,
    field.load(x, fine, 2n+Cells(i), h, live0, room, c, Fl.Val.chain(Drop(1n+i, vs)), t, ln, Nt.Cell.ctor{k, m0}, d, j, uj, Re.Val.tree(vs, True{}), hw, i, u, Sm.tree.at(vs, i, u, at)), ih)

def chain.end(+n: Nat, +x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +t: Nt.Wd, +c: Ss.Here, made: Rl.Link.made(x, 0n, h, c, Fl.Val.lab{k}, Fl.Val.chain(vs), Nt.Wd.lab{k}, t)) ->
  Chained(x, h, k, vs, 0n, n, Chain(x, n, j, 0n, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  (+t2, (+c2, (e, ln))) = made
  Inr{(t2, (c2, (chain.last(x, n, j, uj, k, m0, d, t, c, t2, c2, e), ln)))}

# LAW: with i fields left, Rt.chain makes the pairs of the label and of all fields, in i steps
def chain.run(i: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})),
  +few: Gc.Le(Fl.Val.length(vs), 15n), +hw: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.ctor{k, m0}, d, Re.Val.tree(vs, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}), +le: Gc.Le(i, Fl.Val.length(vs)), +t: Nt.Wd, +c: Ss.Here, +ln: Rl.Linked(x, Cells(i), h, c, Fl.Val.chain(Drop(i, vs)), t)) ->
  Chained(x, h, k, vs, i, n, Chain(x, n, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  match i:
    case 0n:
      chain.end(n, x, h, k, m0, d, j, uj, vs, t, c, Rl.link.step(x, fine, 0n, h, live0, room, c, Fl.Val.lab{k}, Fl.Val.chain(vs), Nt.Wd.lab{k}, t, ln, lab.old(h, c, k), {==}, {==}, Sg.chain.term(vs), Sg.chain.good(vs, good)))
    case 1n+(+p):
      chain.field(n, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, few, hw, p, K.le.trans(1n+p, Fl.Val.length(vs), 15n, le, few), t, c, ln, field.is(vs, p, good, K.le.lt(p, Fl.Val.length(vs), le)),
        +p2 => +c2 => +t2 => +ln2 => chain.run(p, p2, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, few, hw, K.le.trans(p, 1n+p, Fl.Val.length(vs), K.le.succ(p, p, K.le.refl(p)), le), t2, c2, ln2))

# Pairs that the code writes out
# ------------------------------

# Rt.split makes at most this many calls
def Split.steps(+x: Ss.Fix) -> Nat:
  Nat.add(16n, Ss.Far(x))

# there may be more words than are asked for
def linked.less(+a: Nat, +b: Nat, +le: Gc.Le(b, a), x: Ss.Fix, h: Ss.Here, c: Ss.Here, +v: Fl.Val, +t: Nt.Wd, ln: Rl.Linked(x, a, h, c, v, t)) -> Rl.Linked(x, b, h, c, v, t):
  match h c ln:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, +rc, _, _, _} Tuple{live, Tuple{after, Tuple{Tuple{low, nd}, rest}}}:
      (live, (after, ((low, K.le.trans(Nat.add(b, Gc.Regs.hp(rc)), Nat.add(a, Gc.Regs.hp(rc)), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Y.le.right(b, a, Gc.Regs.hp(rc), le), nd)), rest)))

def chained.more(-x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -vs: Fl.Val, +a: Nat, +b: Nat, +le: Gc.Le(a, b), +n: Nat, -r: Nt.Res, g: Chained(x, h, k, vs, a, n, r)) -> Chained(x, h, k, vs, b, n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, a, b, lt, le))}
    case Inr{o}:
      Inr{o}

def chained.eq(-x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -vs: Fl.Val, -b: Nat, -n: Nat, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Chained(x, h, k, vs, b, n, q)) -> Chained(x, h, k, vs, b, n, r):
  %Equal.sym(Nt.Res, r, q, e) : Chained(x, h, k, vs, b, n, _)
  g

def two.run(+x: Ss.Fix, +n: Nat, +ea: Nt.Exp, +eb: Nt.Exp, +i: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here, +v: Nt.Wd, +t: Nt.Wd, +t2: Nt.Wd, +c2: Ss.Here, g1: {Nt.State.exp(Ss.Here.state(c), ea, ls) == Some{v} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(c), eb, ls) == Some{t} : Maybe<&2, Nt.Wd>},
  e: {Nt.State.cell(Ss.Here.state(c), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]) == Nt.Made{t2, Ss.Here.state(c2)} : Nt.Made}) ->
  {Nt.Ins.run(n, Rt.Two(ea, eb, i), ls, Ss.Here.state(c), Ss.Fix.fs(x)) == Nt.Ins.run(n, i, Nt.Wds.snoc(ls, t2), Ss.Here.state(c2), Ss.Fix.fs(x)) : Nt.Res}:
  Sr.run.cell(n, Nt.Cell.pair{Bk.Quan.Q1{}}, [ea, eb], i, ls, Ss.Here.state(c), Ss.Fix.fs(x), [v, t], t2, Ss.Here.state(c2), Rk.exps.two(c, ea, eb, ls, v, t, g1, g2), e)

def old.self(h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, hw: Ss.Here.holds(h, z, w)) -> Rl.Old.holds(h, h, z, w):
  match h:
    case Ss.Here{_, _, _, _, _}:
      hw

# the last pair: that of the label
def label.made(+x: Ss.Fix, +n: Nat, +b: Nat, +need: Nat, +h: Ss.Here, +c: Ss.Here, +k: List<&2, Word(8n)>, +vs: Fl.Val, +e: Nt.Exp, +f: Nt.Exp, +i: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.Wd, g1: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>},
  g2: {Nt.State.exp(Ss.Here.state(c), f, ls) == Some{t} : Maybe<&2, Nt.Wd>}, get: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>}, made: Rl.Link.made(x, need, h, c, Fl.Val.lab{k}, Fl.Val.chain(vs), Nt.Wd.lab{k}, t)) ->
  Chained(x, h, k, vs, b, n, Nt.Ins.run(n, Rt.Two(e, f, Nt.Ins.ret{Nt.Exp.loc{i}}), ls, Ss.Here.state(c), Ss.Fix.fs(x))):
  (+t2, (+c2, (m, ln))) = made
  Inr{(t2, (c2, (Equal.trans(Nt.Res, Nt.Ins.run(n, Rt.Two(e, f, Nt.Ins.ret{Nt.Exp.loc{i}}), ls, Ss.Here.state(c), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.ret{Nt.Exp.loc{i}}, Nt.Wds.snoc(ls, t2), Ss.Here.state(c2), Ss.Fix.fs(x)), Nt.Res.ret{t2, Ss.Here.state(c2)},
      two.run(x, n, e, f, Nt.Ins.ret{Nt.Exp.loc{i}}, ls, c, Nt.Wd.lab{k}, t, t2, c2, g1, g2, m),
      Sr.run.ret(n, Nt.Exp.loc{i}, Nt.Wds.snoc(ls, t2), Ss.Here.state(c2), Ss.Fix.fs(x), t2, Rk.exp.loc(c2, i, Nt.Wds.snoc(ls, t2), t2, get(t2)))),
    linked.less(need, 0n, K.le.of_zero(need), x, h, c2, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, Fl.Val.chain(vs)}, t2, ln))))}

def label.pair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Nat, +need: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +c: Ss.Here, +k: List<&2, Word(8n)>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +e: Nt.Exp, +f: Nt.Exp, +i: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.Wd,
  g1: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(c), f, ls) == Some{t} : Maybe<&2, Nt.Wd>}, get: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>},
  +ln: Rl.Linked(x, 2n+need, h, c, Fl.Val.chain(vs), t)) -> Chained(x, h, k, vs, b, n, Nt.Ins.run(n, Rt.Two(e, f, Nt.Ins.ret{Nt.Exp.loc{i}}), ls, Ss.Here.state(c), Ss.Fix.fs(x))):
  label.made(x, n, b, need, h, c, k, vs, e, f, i, ls, t, g1, g2, get, Rl.link.step(x, fine, need, h, live0, room, c, Fl.Val.lab{k}, Fl.Val.chain(vs), Nt.Wd.lab{k}, t, ln, lab.old(h, c, k), {==}, {==}, Sg.chain.term(vs), Sg.chain.good(vs, good)))

# The code of Rt.split
# --------------------

def Unit.exp() -> Nt.Exp:
  Rt.Lab(Unit.name())

# the pairs of a constructor k with one field, or with two, whose words are e, or e and f
def One.code(+k: List<&2, Word(8n)>, +e: Nt.Exp) -> Nt.Ins:
  Rt.Two(e, Unit.exp(), Rt.Two(Rt.Lab(k), Rt.L(1n), Nt.Ins.ret{Rt.L(2n)}))

def Two.code(+k: List<&2, Word(8n)>, +e: Nt.Exp, +f: Nt.Exp) -> Nt.Ins:
  Rt.Two(f, Unit.exp(), Rt.Two(e, Rt.L(1n), Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)})))

def Split.other() -> Nt.Ins:
  Rt.Two(Rt.Op1(Nt.Op.label{}, Rt.L(0n)), Unit.exp(), Nt.Ins.ret{Rt.L(1n)})

def Split.wnil() -> Nt.Ins:
  Rt.If1(Nt.Test.ctor{Pg.Program.name.wnil()}, Rt.L(0n), Rt.Two.label(Pg.Program.name.wnil()), Split.other())

def Split.zero() -> Nt.Ins:
  Rt.If1(Nt.Test.ctor{Nt.Name.zero()}, Rt.L(0n), Rt.Two.label(Nt.Name.zero()), Split.wnil())

def Split.u32() -> Nt.Ins:
  Rt.If1(Nt.Test.exact{Nt.Name.u32(), 1n}, Rt.L(0n), One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero())

def Split.wcon() -> Nt.Ins:
  Rt.If1(Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Rt.L(0n), Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32())

def Split.succ() -> Nt.Ins:
  Rt.If1(Nt.Test.exact{Nt.Name.succ(), 1n}, Rt.L(0n), One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon())

def Split.cell() -> Nt.Ins:
  Rt.Go(Rt.Rt.chain(), [Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(0n)}, Rt.L(0n), Unit.exp()])

def Split.ctor() -> Nt.Ins:
  Rt.If1(Nt.Test.ptr{}, Rt.L(0n), Split.cell(), Split.succ())

def Split.whole() -> Nt.Ins:
  Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Split.ctor(), Rt.Ret(Nt.Wd.none{}))

# the code for a flat array: a node of two arrays, or a leaf
def Split.node() -> Nt.Ins:
  Two.code(Sl.Name.node(), Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n)))

def Leaf.last() -> Nt.Ins:
  Rt.Two(Rt.Lab(Sl.Name.leaf()), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)})

def Leaf.rest() -> Nt.Ins:
  Rt.Two(Rt.L(1n), Unit.exp(), Leaf.last())

def Split.leaf() -> Nt.Ins:
  Nt.Ins.call{Sl.Rt.leaf(), [Rt.L(0n)], Leaf.rest()}

def Split.arr() -> Nt.Ins:
  Rt.If1(Nt.Test.exact{Sl.Name.node(), 2n}, Sl.Exp.tree(Rt.L(0n)), Split.node(), Split.leaf())

def Split.code() -> Nt.Ins:
  Rt.If1(Nt.Test.arr{}, Rt.L(0n), Split.arr(), Split.whole())

def split.found(x: Ss.Fix) -> {Nt.Fun.find(Ss.Fix.fs(x), Nt.Fn.rt{Sl.Rt.split()}) == Some{Nt.Fun{Nt.Fn.rt{Sl.Rt.split()}, 1n, Split.code()}} : Maybe<&2, Nt.Fun>}:
  match x:
    case Ss.Fix{_, _, _, _, _}:
      {==}

def Split(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here) -> Nt.Res:
  Ss.Helper.run(x, n, Sl.Rt.split(), [w], h)

def split.start(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here) -> {Split(x, n, w, h) == Nt.Ins.run(n, Split.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.split()}, 1n, Split.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x), split.found(x), {==})

# a test of the word w
def if.run(+x: Ss.Fix, +n: Nat, +b: Bool, +o: Nt.Test, +i: Nt.Ins, +j: Nt.Ins, +w: Nt.Wd, +h: Ss.Here, t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(n, Rt.If1(o, Rt.L(0n), i, j), [w], Ss.Here.state(h), Ss.Fix.fs(x)) == Nt.Ins.run(n, Sr.Pick(b, i, j), [w], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}:
  Sr.run.if(n, b, o, Rt.L(0n), Sl.Exp.any(), i, j, [w], Ss.Here.state(h), Ss.Fix.fs(x), Rk.test.one(h, o, Rt.L(0n), [w], w, b, Rk.exp.loc(h, 0n, [w], w, {==}), t))

# a word that is no array
def split.solid(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here, no: {Nt.Test.run(Nt.Test.arr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Split(x, n, w, h) == Nt.Ins.run(n, Split.whole(), [w], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}:
  Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.whole(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.start(x, n, w, h), if.run(x, n, False{}, Nt.Test.arr{}, Split.arr(), Split.whole(), w, h, no))

# a constructor whose word is no cell
def split.word(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here, t0: {Nt.Test.run(Nt.Test.arr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t1: {Nt.Test.run(Nt.Test.is_ctor{}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, t2: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Split(x, n, w, h) == Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}:
  Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.whole(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.solid(x, n, w, h, t0), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.whole(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.ctor(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, True{}, Nt.Test.is_ctor{}, Split.ctor(), Rt.Ret(Nt.Wd.none{}), w, h, t1), if.run(x, n, False{}, Nt.Test.ptr{}, Split.cell(), Split.succ(), w, h, t2)))

# With no fields, one and two
# ---------------------------

def none.pairs(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, g: {Nt.State.exp(Ss.Here.state(h), e, [w]) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}) ->
  Chained(x, h, k, Fl.Val.nil{}, b, n, Nt.Ins.run(n, Rt.Two(e, Unit.exp(), Nt.Ins.ret{Rt.L(1n)}), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  label.pair(x, fine, n, b, 30n, h, live0, room, h, k, Fl.Val.nil{}, {==}, e, Unit.exp(), 1n, [w], Nt.Wd.lab{Unit.name()}, g, Rk.exp.imm(h, Nt.Wd.lab{Unit.name()}, [w]), +t => {==}, Rl.link.none(x, h, live0))

def one.made(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, +u: Fl.Val, +v: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), g: {Nt.State.exp(Ss.Here.state(h), e, [w]) == Some{v} : Maybe<&2, Nt.Wd>},
  made: Rl.Link.made(x, 30n, h, h, u, Fl.Val.lab{Unit.name()}, v, Nt.Wd.lab{Unit.name()})) -> Chained(x, h, k, Fl.Val.con{u, Fl.Val.nil{}}, b, n, Nt.Ins.run(n, One.code(k, e), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  (+t1, (+c1, (e1, ln1))) = made
  +i = Rt.Two(Rt.Lab(k), Rt.L(1n), Nt.Ins.ret{Rt.L(2n)})
  chained.eq(x, h, k, Fl.Val.con{u, Fl.Val.nil{}}, b, n, Nt.Ins.run(n, One.code(k, e), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, i, [w, t1], Ss.Here.state(c1), Ss.Fix.fs(x)),
    two.run(x, n, e, Unit.exp(), i, [w], h, v, Nt.Wd.lab{Unit.name()}, t1, c1, g, Rk.exp.imm(h, Nt.Wd.lab{Unit.name()}, [w]), e1),
    label.pair(x, fine, n, b, 28n, h, live0, room, c1, k, Fl.Val.con{u, Fl.Val.nil{}}, good, Rt.Lab(k), Rt.L(1n), 2n, [w, t1], t1, Rk.exp.imm(c1, Nt.Wd.lab{k}, [w, t1]), Rk.exp.loc(c1, 1n, [w, t1], t1, {==}), +t => {==}, ln1))

def one.pairs(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, +u: Fl.Val, +v: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), g: {Nt.State.exp(Ss.Here.state(h), e, [w]) == Some{v} : Maybe<&2, Nt.Wd>},
  +hv: Ss.Here.holds(h, Re.Tree.of(u), v)) -> Chained(x, h, k, Fl.Val.con{u, Fl.Val.nil{}}, b, n, Nt.Ins.run(n, One.code(k, e), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  one.made(x, fine, n, b, h, live0, room, k, w, e, u, v, good, g,
    Rl.link.step(x, fine, 30n, h, live0, room, h, u, Fl.Val.lab{Unit.name()}, v, Nt.Wd.lab{Unit.name()}, Rl.link.none(x, h, live0), old.self(h, Re.Tree.of(u), v, hv), Rk.field.term(u, Fl.Val.nil{}, good), Rk.field.good(u, Fl.Val.nil{}, good), {==}, {==}))

def two.last(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, +f: Nt.Exp, +u: Fl.Val, +u2: Fl.Val, +v: Nt.Wd, +v2: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Re.Place.fields{})), +t1: Nt.Wd, +c1: Ss.Here, +q: {Nt.Ins.run(n, Two.code(k, e, f), [w], Ss.Here.state(h), Ss.Fix.fs(x)) == Nt.Ins.run(n, Rt.Two(e, Rt.L(1n), Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)})), [w, t1], Ss.Here.state(c1), Ss.Fix.fs(x)) : Nt.Res}, g: {Nt.State.exp(Ss.Here.state(c1), e, [w, t1]) == Some{v} : Maybe<&2, Nt.Wd>},
  made: Rl.Link.made(x, 28n, h, c1, u, Fl.Val.chain(Fl.Val.con{u2, Fl.Val.nil{}}), v, t1)) -> Chained(x, h, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, b, n, Nt.Ins.run(n, Two.code(k, e, f), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  (+t2, (+c2, (e2, ln2))) = made
  chained.eq(x, h, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, b, n, Nt.Ins.run(n, Two.code(k, e, f), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}), [w, t1, t2], Ss.Here.state(c2), Ss.Fix.fs(x)),
    Equal.trans(Nt.Res, Nt.Ins.run(n, Two.code(k, e, f), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two(e, Rt.L(1n), Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)})), [w, t1], Ss.Here.state(c1), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}), [w, t1, t2], Ss.Here.state(c2), Ss.Fix.fs(x)), q,
      two.run(x, n, e, Rt.L(1n), Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}), [w, t1], c1, v, t1, t2, c2, g, Rk.exp.loc(c1, 1n, [w, t1], t1, {==}), e2)),
    label.pair(x, fine, n, b, 26n, h, live0, room, c2, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, good, Rt.Lab(k), Rt.L(2n), 3n, [w, t1, t2], t2, Rk.exp.imm(c2, Nt.Wd.lab{k}, [w, t1, t2]), Rk.exp.loc(c2, 2n, [w, t1, t2], t2, {==}), +t => {==}, ln2))

def two.made(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, +f: Nt.Exp, +u: Fl.Val, +u2: Fl.Val, +v: Nt.Wd, +v2: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Re.Place.fields{})), g1: @+c: Ss.Here -> @+t: Nt.Wd -> {Nt.State.exp(Ss.Here.state(c), e, [w, t]) == Some{v} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(h), f, [w]) == Some{v2} : Maybe<&2, Nt.Wd>}, +hv: Ss.Here.holds(h, Re.Tree.of(u), v),
  made: Rl.Link.made(x, 30n, h, h, u2, Fl.Val.lab{Unit.name()}, v2, Nt.Wd.lab{Unit.name()})) -> Chained(x, h, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, b, n, Nt.Ins.run(n, Two.code(k, e, f), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  (+t1, (+c1, (e1, +ln1))) = made
  two.last(x, fine, n, b, h, live0, room, k, w, e, f, u, u2, v, v2, good, t1, c1, two.run(x, n, f, Unit.exp(), Rt.Two(e, Rt.L(1n), Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)})), [w], h, v2, Nt.Wd.lab{Unit.name()}, t1, c1, g2, Rk.exp.imm(h, Nt.Wd.lab{Unit.name()}, [w]), e1), g1(c1, t1),
    Rl.link.step(x, fine, 28n, h, live0, room, c1, u, Fl.Val.chain(Fl.Val.con{u2, Fl.Val.nil{}}), v, t1, ln1, linked.old(x, 30n, h, c1, Fl.Val.chain(Fl.Val.con{u2, Fl.Val.nil{}}), t1, Re.Tree.of(u), v, hv, ln1),
      Rk.field.term(u, Fl.Val.con{u2, Fl.Val.nil{}}, good), Rk.field.good(u, Fl.Val.con{u2, Fl.Val.nil{}}, good), Sg.chain.term(Fl.Val.con{u2, Fl.Val.nil{}}), Sg.chain.good(Fl.Val.con{u2, Fl.Val.nil{}}, Rk.field.rest(u, Fl.Val.con{u2, Fl.Val.nil{}}, good))))

def two.pairs(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, +f: Nt.Exp, +u: Fl.Val, +u2: Fl.Val, +v: Nt.Wd, +v2: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Re.Place.fields{})), g1: @+c: Ss.Here -> @+t: Nt.Wd -> {Nt.State.exp(Ss.Here.state(c), e, [w, t]) == Some{v} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(h), f, [w]) == Some{v2} : Maybe<&2, Nt.Wd>}, +hv: Ss.Here.holds(h, Re.Tree.of(u), v),
  +hv2: Ss.Here.holds(h, Re.Tree.of(u2), v2)) -> Chained(x, h, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, b, n, Nt.Ins.run(n, Two.code(k, e, f), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  +more = Rk.field.rest(u, Fl.Val.con{u2, Fl.Val.nil{}}, good)
  two.made(x, fine, n, b, h, live0, room, k, w, e, f, u, u2, v, v2, good, g1, g2, hv,
    Rl.link.step(x, fine, 30n, h, live0, room, h, u2, Fl.Val.lab{Unit.name()}, v2, Nt.Wd.lab{Unit.name()}, Rl.link.none(x, h, live0), old.self(h, Re.Tree.of(u2), v2, hv2), Rk.field.term(u2, Fl.Val.nil{}, more), Rk.field.good(u2, Fl.Val.nil{}, more), {==}, {==}))

# A constructor with a cell
# -------------------------

def cells.le(i: Nat, j: Nat, le: Gc.Le(i, j)) -> Gc.Le(Cells(i), Cells(j)):
  match i j le:
    case 0n 0n _:
      {==}
    case 0n 1n+(+q) _:
      K.le.of_zero(Cells(q))
    case 1n+(+p) 0n h:
      K.ff(Gc.Le(2n+Cells(p), 2n), h)
    case 1n+(+p) 1n+(+q) h:
      cells.le(p, q, h)

# the words that Rt.chain gets for the constructor at j, which has m0 fields. v: the first word
def exps.four(h: Ss.Here, +a: Nt.Exp, +b: Nt.Exp, +c: Nt.Exp, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +wa: Nt.Wd, +wb: Nt.Wd, +wc: Nt.Wd, +we: Nt.Wd, ea: {Nt.State.exp(Ss.Here.state(h), a, ls) == Some{wa} : Maybe<&2, Nt.Wd>}, eb: {Nt.State.exp(Ss.Here.state(h), b, ls) == Some{wb} : Maybe<&2, Nt.Wd>},
  ec: {Nt.State.exp(Ss.Here.state(h), c, ls) == Some{wc} : Maybe<&2, Nt.Wd>}, ee: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{we} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(Ss.Here.state(h), [a, b, c, e], ls) == Some{[wa, wb, wc, we]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match h:
    case Ss.Here{+m, +r, +g, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), a, ls), Some{wa}, ea) : {Nt.Wds.cons(_, Nt.State.exps(Hp.State.of(m, r, g), [b, c, e], ls)) == Some{[wa, wb, wc, we]} : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), b, ls), Some{wb}, eb) : {Nt.Wds.cons(Some{wa}, Nt.Wds.cons(_, Nt.State.exps(Hp.State.of(m, r, g), [c, e], ls))) == Some{[wa, wb, wc, we]} : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), c, ls), Some{wc}, ec) : {Nt.Wds.cons(Some{wa}, Nt.Wds.cons(Some{wb}, Nt.Wds.cons(_, Nt.State.exps(Hp.State.of(m, r, g), [e], ls)))) == Some{[wa, wb, wc, we]} : Maybe<&2, List<&2, Nt.Wd>>}
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g), e, ls), Some{we}, ee) : {Nt.Wds.cons(Some{wa}, Nt.Wds.cons(Some{wb}, Nt.Wds.cons(Some{wc}, Nt.Wds.cons(_, Some{Nil{}})))) == Some{[wa, wb, wc, we]} : Maybe<&2, List<&2, Nt.Wd>>}
      {==}

def first.exp(h: Ss.Here, +t: Nt.Cell, +d: Bool, +j: Nat, +uj: Bool, +v: Nt.Wd, e: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{t, d, j, uj}}, 0n}, Nil{}) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Rt.L(0n), 0n}, [Nt.Wd.ptr{t, d, j, uj}]) == Some{v} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      e

def cell.words(+h: Ss.Here, +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +v: Nt.Wd, +few: Gc.Le(m0, 15n), +fits: {Nt.Nat.fits(j) == True{} : Bool}, +e: {Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}}, 0n}, Nil{}) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(Ss.Here.state(h), [Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(0n)}, Rt.L(0n), Unit.exp()], [Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}]) == Some{[Nt.Wd.adr{j}, Nt.Wd.num{m0}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, Nt.Wd.lab{Unit.name()}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  +w = {Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj} : Nt.Wd}
  +l0 = Rk.exp.loc(h, 0n, [w], w, {==})
  exps.four(h, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(0n)}, Rt.L(0n), Unit.exp(), [w], Nt.Wd.adr{j}, Nt.Wd.num{m0}, w, Nt.Wd.lab{Unit.name()},
    Rk.exp.op(h, Nt.Op.adr{}, Rt.L(0n), Sl.Exp.any(), [w], w, Nt.Wd.none{}, Some{Nt.Wd.adr{j}}, l0, Rk.exp.imm(h, Nt.Wd.none{}, [w]), O.adr.ptr(Nt.Cell.ctor{k, m0}, d, j, uj, Nt.Wd.none{}, fits)),
    Rk.exp.op(h, Nt.Op.size{}, Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(0n), [w], v, w, Some{Nt.Wd.num{m0}}, first.exp(h, Nt.Cell.ctor{k, m0}, d, j, uj, v, e), l0, O.size(Nt.Cell.ctor{k, m0}, d, j, uj, v, m0, Gz.size.ctor(k, m0, v), few.fits(m0, few))),
    l0, Rk.exp.imm(h, Nt.Wd.lab{Unit.name()}, [w]))

# the start of the loop: no pair yet, and words for all
def chain.start(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n)) -> Rl.Linked(x, Cells(Fl.Val.length(vs)), h, h, Fl.Val.chain(Drop(Fl.Val.length(vs), vs)), Nt.Wd.lab{Unit.name()}):
  %Equal.sym(Fl.Val, Drop(Fl.Val.length(vs), vs), Fl.Val.nil{}, drop.all(vs, good)) : Rl.Linked(x, Cells(Fl.Val.length(vs)), h, h, Fl.Val.chain(_), Nt.Wd.lab{Unit.name()})
  linked.less(Fl.Split.room(), Cells(Fl.Val.length(vs)), cells.le(Fl.Val.length(vs), 15n, few), x, h, h, Fl.Val.lab{Unit.name()}, Nt.Wd.lab{Unit.name()}, Rl.link.none(x, h, live0))

def cell.run(+x: Ss.Fix, +n: Nat, +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +h: Ss.Here) -> {Split(x, n, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, h) == Nt.Ins.run(n, Split.cell(), [Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}:
  +w = {Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj} : Nt.Wd}
  Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.whole(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.cell(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.solid(x, n, w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.whole(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.ctor(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.cell(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, True{}, Nt.Test.is_ctor{}, Split.ctor(), Rt.Ret(Nt.Wd.none{}), w, h, {==}), if.run(x, n, True{}, Nt.Test.ptr{}, Split.cell(), Split.succ(), w, h, {==})))

def cell.go(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +hw: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.ctor{k, Fl.Val.length(vs)}, d, Re.Val.tree(vs, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, Fl.Val.length(vs)}, d, j, uj}),
  +u: Fl.Val, l: Loaded(h, h, Nt.Cell.ctor{k, Fl.Val.length(vs)}, d, j, uj, 0n, u)) -> Chained(x, h, k, vs, Split.steps(x), n, Split(x, n, Nt.Wd.ptr{Nt.Cell.ctor{k, Fl.Val.length(vs)}, d, j, uj}, h)):
  match n l:
    case 0n _:
      Inl{(cell.run(x, 0n, k, Fl.Val.length(vs), d, j, uj, h), {==})}
    case 1n+(+p) Tuple{+v, Tuple{e, Tuple{_, fits}}}:
      +m0 = Fl.Val.length(vs)
      +w = {Nt.Wd.ptr{Nt.Cell.ctor{k, Fl.Val.length(vs)}, d, j, uj} : Nt.Wd}
      chained.more(x, h, k, vs, 1n+m0, Split.steps(x), K.le.trans(1n+m0, 16n, Split.steps(x), few, K.le.add(16n, Ss.Far(x))), 1n+p, Split(x, 1n+p, w, h),
        chained.step(x, h, k, vs, m0, p, Split(x, 1n+p, w, h), Chain(x, p, j, m0, w, Nt.Wd.lab{Unit.name()}, h),
          Equal.trans(Nt.Res, Split(x, 1n+p, w, h), Nt.Ins.run(1n+p, Split.cell(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Chain(x, p, j, m0, w, Nt.Wd.lab{Unit.name()}, h), cell.run(x, 1n+p, k, m0, d, j, uj, h),
            Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.chain()}, [Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(0n)}, Rt.L(0n), Unit.exp()], [w], Ss.Here.state(h), Ss.Fix.fs(x), [Nt.Wd.adr{j}, Nt.Wd.num{m0}, w, Nt.Wd.lab{Unit.name()}], cell.words(h, k, m0, d, j, uj, v, few, fits, e))),
          chain.run(m0, p, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, few, hw, K.le.refl(m0), Nt.Wd.lab{Unit.name()}, h, chain.start(x, fine, h, live0, room, vs, good, few))))

# Each value
# ----------

# the field i of a word that is no cell
def field.exp(+h: Ss.Here, +j: List<&2, Word(8n)>, +i: Nat, +w: Nt.Wd, +v: Nt.Wd, l: Ss.T(Nt.Label.is(Nt.Wd.label(w), j)), c: Ss.T(Nat.is_lt(i, Nt.Wd.count(w))), e: {Nt.Wd.part(w, i) == Some{v} : Maybe<&2, Nt.Wd>}, s: {Sm.Is.cell(w) == False{} : Bool}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, Rt.L(0n), i}, [w]) == Some{v} : Maybe<&2, Nt.Wd>}:
  Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, Rt.L(0n), i}, [w]), Sm.Field.of(h, w, i), Some{v}, Sm.field.run(h, [w], Rt.L(0n), j, i, w, Rk.exp.loc(h, 0n, [w], w, {==}), l, c), Sm.part.eq(h, w, i, v, e, s))

# the same with one local more
def field.exp2(+h: Ss.Here, +j: List<&2, Word(8n)>, +i: Nat, +w: Nt.Wd, +t: Nt.Wd, +v: Nt.Wd, l: Ss.T(Nt.Label.is(Nt.Wd.label(w), j)), c: Ss.T(Nat.is_lt(i, Nt.Wd.count(w))), e: {Nt.Wd.part(w, i) == Some{v} : Maybe<&2, Nt.Wd>}, s: {Sm.Is.cell(w) == False{} : Bool}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, Rt.L(0n), i}, [w, t]) == Some{v} : Maybe<&2, Nt.Wd>}:
  Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, Rt.L(0n), i}, [w, t]), Sm.Field.of(h, w, i), Some{v}, Sm.field.run(h, [w, t], Rt.L(0n), j, i, w, Rk.exp.loc(h, 0n, [w, t], w, {==}), l, c), Sm.part.eq(h, w, i, v, e, s))

def fields.one(+u: Fl.Val, term: Ss.T(Fl.Val.is_term(u)), good: Ss.T(Re.Val.is_good(u, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})):
  K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), term, good), {==})

def bool.good(b: Bool) -> Ss.T(Re.Val.is_good(Fl.Val.bool(b), Re.Place.value{})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bool.holds(b: Bool, +h: Ss.Here) -> Ss.Here.holds(h, Re.Tree.of(Fl.Val.bool(b)), Nt.Wd.ctor{Nt.Name.bool(b)}):
  match b:
    case True{}:
      Sp.flat.holds(Fl.Val.bool(True{}), h, {==})
    case False{}:
      Sp.flat.holds(Fl.Val.bool(False{}), h, {==})

def split.zero(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h)) -> Chained(x, h, Nt.Name.zero(), Fl.Val.nil{}, Split.steps(x), n, Split(x, n, Nt.Wd.nat{0n}, h)):
  +w = {Nt.Wd.nat{0n} : Nt.Wd}
  chained.eq(x, h, Nt.Name.zero(), Fl.Val.nil{}, Split.steps(x), n, Split(x, n, w, h), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.zero(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero(), w, h, {==}), if.run(x, n, True{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Split.wnil(), w, h, {==}))))),
    none.pairs(x, fine, n, Split.steps(x), h, live0, room, Nt.Name.zero(), w, Rt.Lab(Nt.Name.zero()), Rk.exp.imm(h, Nt.Wd.lab{Nt.Name.zero()}, [w])))

def split.wnil(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h)) -> Chained(x, h, Pg.Program.name.wnil(), Fl.Val.nil{}, Split.steps(x), n, Split(x, n, Nt.Wd.word{0n, WNil{}}, h)):
  +w = {Nt.Wd.word{0n, WNil{}} : Nt.Wd}
  chained.eq(x, h, Pg.Program.name.wnil(), Fl.Val.nil{}, Split.steps(x), n, Split(x, n, w, h), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.zero(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.zero(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wnil(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Split.wnil(), w, h, {==}), if.run(x, n, True{}, Nt.Test.ctor{Pg.Program.name.wnil()}, Rt.Two.label(Pg.Program.name.wnil()), Split.other(), w, h, {==})))))),
    none.pairs(x, fine, n, Split.steps(x), h, live0, room, Pg.Program.name.wnil(), w, Rt.Lab(Pg.Program.name.wnil()), Rk.exp.imm(h, Nt.Wd.lab{Pg.Program.name.wnil()}, [w])))

def split.succ(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +m: Nat, +fits: Ss.T(Nt.Nat.fits(m))) -> Chained(x, h, Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{m}, Fl.Val.nil{}}, Split.steps(x), n, Split(x, n, Nt.Wd.nat{1n+m}, h)):
  +w = {Nt.Wd.nat{1n+m} : Nt.Wd}
  chained.eq(x, h, Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{m}, Fl.Val.nil{}}, Split.steps(x), n, Split(x, n, w, h), Nt.Ins.run(n, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w, h, {==}, {==}, {==}), if.run(x, n, True{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w, h, {==})),
    one.pairs(x, fine, n, Split.steps(x), h, live0, room, Nt.Name.succ(), w, Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}, Fl.Val.nat{m}, Nt.Wd.nat{m}, fields.one(Fl.Val.nat{m}, {==}, fits), field.exp(h, Nt.Name.succ(), 0n, w, Nt.Wd.nat{m}, {==}, {==}, {==}, {==}), Sp.flat.holds(Fl.Val.nat{m}, h, fits)))

def split.u32(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +u: Word(32n)) -> Chained(x, h, Nt.Name.u32(), Fl.Val.con{Fl.Val.word{32n, u}, Fl.Val.nil{}}, Split.steps(x), n, Split(x, n, Nt.Wd.u32{u}, h)):
  +w = {Nt.Wd.u32{u} : Nt.Wd}
  chained.eq(x, h, Nt.Name.u32(), Fl.Val.con{Fl.Val.word{32n, u}, Fl.Val.nil{}}, Split.steps(x), n, Split(x, n, w, h), Nt.Ins.run(n, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w, h, {==}), if.run(x, n, True{}, Nt.Test.exact{Nt.Name.u32(), 1n}, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero(), w, h, {==})))),
    one.pairs(x, fine, n, Split.steps(x), h, live0, room, Nt.Name.u32(), w, Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}, Fl.Val.word{32n, u}, Nt.Wd.word{32n, u}, fields.one(Fl.Val.word{32n, u}, {==}, {==}), field.exp(h, Nt.Name.u32(), 0n, w, Nt.Wd.word{32n, u}, {==}, {==}, {==}, {==}), Sp.flat.holds(Fl.Val.word{32n, u}, h, {==})))

def fields.two(+b: Bool, +m: Nat, +u: Word(m), fits: Ss.T(Nat.is_le(m, 32n))) -> Ss.T(Re.Val.is_good(Fl.Val.con{Fl.Val.bool(b), Fl.Val.con{Fl.Val.word{m, u}, Fl.Val.nil{}}}, Re.Place.fields{})):
  K.and.i(Fl.Val.is_term(Fl.Val.bool(b)) && Re.Val.is_good(Fl.Val.bool(b), Re.Place.value{}), Re.Val.is_good(Fl.Val.con{Fl.Val.word{m, u}, Fl.Val.nil{}}, Re.Place.fields{}), bool.good(b), fields.one(Fl.Val.word{m, u}, {==}, fits))

def split.wcon(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +m: Nat, +b: Bool, +u: Word(m), +fits: Ss.T(Nat.is_le(m, 32n))) -> Chained(x, h, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(b), Fl.Val.con{Fl.Val.word{m, u}, Fl.Val.nil{}}}, Split.steps(x), n, Split(x, n, Nt.Wd.word{1n+m, WCon{b, u}}, h)):
  +w = {Nt.Wd.word{1n+m, WCon{b, u}} : Nt.Wd}
  chained.eq(x, h, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(b), Fl.Val.con{Fl.Val.word{m, u}, Fl.Val.nil{}}}, Split.steps(x), n, Split(x, n, w, h), Nt.Ins.run(n, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w, h, {==}), if.run(x, n, True{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w, h, {==}))),
    two.pairs(x, fine, n, Split.steps(x), h, live0, room, Pg.Program.name.wcon(), w, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}, Fl.Val.bool(b), Fl.Val.word{m, u}, Nt.Wd.ctor{Nt.Name.bool(b)}, Nt.Wd.word{m, u},
      fields.two(b, m, u, fits), +c => +t => field.exp2(c, Pg.Program.name.wcon(), 0n, w, t, Nt.Wd.ctor{Nt.Name.bool(b)}, {==}, {==}, {==}, {==}), field.exp(h, Pg.Program.name.wcon(), 1n, w, Nt.Wd.word{m, u}, {==}, {==}, {==}, {==}),
      bool.holds(b, h), Sp.flat.holds(Fl.Val.word{m, u}, h, fits)))

# a constructor k without fields
def label.no.of(b: Bool) -> {Some{Bool.and(b, False{})} == Some{False{}} : Maybe<&2, Bool>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def label.no(+k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +m: Nat) -> {Nt.Test.run(Nt.Test.exact{j, 1n+m}, Nt.Wd.ctor{k}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  label.no.of(Sd.Name.is_eq(k, j))

def label.exp(+h: Ss.Here, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +w: Nt.Wd, e: {k == j : List<&2, Word(8n)>}) -> {Nt.State.exp(Ss.Here.state(h), Rt.Lab(j), [w]) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(List<&2, Word(8n)>, k, j, e) : {Nt.State.exp(Ss.Here.state(h), Rt.Lab(j), [w]) == Some{Nt.Wd.lab{_}} : Maybe<&2, Nt.Wd>}
  Rk.exp.imm(h, Nt.Wd.lab{j}, [w])

def name.zero(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +e1: {Sd.Name.is_eq(k, Nt.Name.zero()) == True{} : Bool}) -> Chained(x, h, k, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, Nt.Wd.ctor{k}, h)):
  +w = {Nt.Wd.ctor{k} : Nt.Wd}
  chained.eq(x, h, k, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, w, h), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w, h, label.no(k, Nt.Name.succ(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w, h, label.no(k, Pg.Program.name.wcon(), 1n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.zero(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero(), w, h, label.no(k, Nt.Name.u32(), 0n)), if.run(x, n, True{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Split.wnil(), w, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k, Nt.Name.zero()), True{}, e1)))))),
        none.pairs(x, fine, n, Split.steps(x), h, live0, room, k, w, Rt.Lab(Nt.Name.zero()), label.exp(h, Nt.Name.zero(), k, w, Nm.name.eq(k, Nt.Name.zero(), e1))))

def name.wnil(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +e1: {Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool}, +e2: {Sd.Name.is_eq(k, Pg.Program.name.wnil()) == True{} : Bool}) -> Chained(x, h, k, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, Nt.Wd.ctor{k}, h)):
  +w = {Nt.Wd.ctor{k} : Nt.Wd}
  chained.eq(x, h, k, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, w, h), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w, h, label.no(k, Nt.Name.succ(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w, h, label.no(k, Pg.Program.name.wcon(), 1n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.zero(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero(), w, h, label.no(k, Nt.Name.u32(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.zero(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wnil(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Split.wnil(), w, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k, Nt.Name.zero()), False{}, e1)), if.run(x, n, True{}, Nt.Test.ctor{Pg.Program.name.wnil()}, Rt.Two.label(Pg.Program.name.wnil()), Split.other(), w, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k, Pg.Program.name.wnil()), True{}, e2))))))),
        none.pairs(x, fine, n, Split.steps(x), h, live0, room, k, w, Rt.Lab(Pg.Program.name.wnil()), label.exp(h, Pg.Program.name.wnil(), k, w, Nm.name.eq(k, Pg.Program.name.wnil(), e2))))

def name.other(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +e1: {Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool}, +e2: {Sd.Name.is_eq(k, Pg.Program.name.wnil()) == False{} : Bool}) -> Chained(x, h, k, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, Nt.Wd.ctor{k}, h)):
  +w = {Nt.Wd.ctor{k} : Nt.Wd}
  chained.eq(x, h, k, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, w, h), Nt.Ins.run(n, Split.other(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.other(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.other(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w, h, label.no(k, Nt.Name.succ(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.other(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w, h, label.no(k, Pg.Program.name.wcon(), 1n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.zero(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.other(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero(), w, h, label.no(k, Nt.Name.u32(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.zero(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wnil(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.other(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Split.wnil(), w, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k, Nt.Name.zero()), False{}, e1)), if.run(x, n, False{}, Nt.Test.ctor{Pg.Program.name.wnil()}, Rt.Two.label(Pg.Program.name.wnil()), Split.other(), w, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k, Pg.Program.name.wnil()), False{}, e2))))))),
    none.pairs(x, fine, n, Split.steps(x), h, live0, room, k, w, Rt.Op1(Nt.Op.label{}, Rt.L(0n)), Rk.exp.op(h, Nt.Op.label{}, Rt.L(0n), Sl.Exp.any(), [w], w, Nt.Wd.none{}, Some{Nt.Wd.lab{k}}, Rk.exp.loc(h, 0n, [w], w, {==}), Rk.exp.imm(h, Nt.Wd.none{}, [w]), {==})))

def name.if(b1: Bool, b2: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +e1: {Sd.Name.is_eq(k, Nt.Name.zero()) == b1 : Bool}, +e2: {Sd.Name.is_eq(k, Pg.Program.name.wnil()) == b2 : Bool}) ->
  Chained(x, h, k, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, Nt.Wd.ctor{k}, h)):
  match b1 b2:
    case True{} _:
      name.zero(x, fine, n, h, live0, room, k, e1)
    case False{} True{}:
      name.wnil(x, fine, n, h, live0, room, k, e1, e2)
    case False{} False{}:
      name.other(x, fine, n, h, live0, room, k, e1, e2)

# w is a flat array of one element
def Is.one(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.arr{_, _, k, uw1757}:
      Nat.is_eq(k, 0n)
    case _:
      False{}

def Paired(+k: List<&2, Word(8n)>, +vs: Fl.Val) -> Fl.Val:
  Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, Fl.Val.chain(vs)}

# r gives the pair of the label k and of the fields vs, which can lie past the cell of a row
def Ended(+x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +vs: Fl.Val, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Split.steps(x), n, r), Ss.Gives(x, Fl.Split.room(), h, Re.Tree.of(Paired(k, vs)), r))

# the same for the word w: when it is a flat array of one element, its value can be a row
def Halved(+x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +vs: Fl.Val, +w: Nt.Wd, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Chained(x, h, k, vs, Split.steps(x), n, r), Gc.And({Is.one(w) == True{} : Bool}, Ended(x, h, k, vs, n, r)))

# the room that the word w needs past that of the pairs
def Roomy(+h: Ss.Here, +w: Nt.Wd) -> Data:
  Gc.Alt({Is.one(w) == False{} : Bool}, Ss.Here.room(h, Fl.Split.room()))

# r, a run of n steps, gives the pair that the word w of a value of the view c is; or none when it
# is no constructor
def Says(+x: Ss.Fix, +h: Ss.Here, c: Maybe<&2, Fl.View>, +w: Nt.Wd, +n: Nat, +r: Nt.Res) -> Data:
  match c:
    case Some{Fl.View{+k, +vs}}:
      Halved(x, h, k, vs, w, n, r)
    case None{}:
      Ss.Fails(r)

# a word that is no constructor is no array
def no.arr(w: Nt.Wd, known: Sk.Is.known(w), t: {Nt.Test.run(Nt.Test.is_ctor{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> {Nt.Test.run(Nt.Test.arr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  match w:
    case Nt.Wd.arr{+a, +s, +k, +uw1758}:
      K.ft({Nt.Test.run(Nt.Test.arr{}, Nt.Wd.arr{a, s, k, uw1758}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, K.some.inj(Bool, True{}, False{}, t))
    case Nt.Wd.ptr{_, _, _, _}:
      known
    case Nt.Wd.ctor{_}:
      known
    case Nt.Wd.odd{_}:
      known
    case Nt.Wd.lab{_}:
      known
    case Nt.Wd.rfl{}:
      known
    case Nt.Wd.opq{}:
      known
    case Nt.Wd.nil{}:
      known
    case Nt.Wd.nat{_}:
      known
    case Nt.Wd.word{_, _}:
      known
    case Nt.Wd.u32{_}:
      known
    case Nt.Wd.fun{_}:
      known
    case Nt.Wd.exp{_}:
      known
    case Nt.Wd.none{}:
      known
    case Nt.Wd.hdr{_, _}:
      known
    case Nt.Wd.fwd{_}:
      known
    case Nt.Wd.adr{_}:
      known
    case Nt.Wd.num{_}:
      known
    case Nt.Wd.slot{_, _}:
      known
    case Nt.Wd.raw{_}:
      known
    case Nt.Wd.flat{_, _}:
      known

def split.none(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here, +known: Sk.Is.known(w), +t: {Nt.Test.run(Nt.Test.is_ctor{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Ss.Fails(Split(x, n, w, h)):
  (Ss.Here.state(h), Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.whole(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(h)}, split.solid(x, n, w, h, no.arr(w, known, t)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.whole(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Ret(Nt.Wd.none{}), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(h)}, if.run(x, n, False{}, Nt.Test.is_ctor{}, Split.ctor(), Rt.Ret(Nt.Wd.none{}), w, h, t), Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.none{}}, [w], Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.none{}, Rk.exp.imm(h, Nt.Wd.none{}, [w])))))

def cell.load(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +d: Bool, +j: Nat, +uj: Bool, +c: Fl.Val, +e: Fl.Val, +hw: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.ctor{k, 1n+Fl.Val.length(e)}, d, Re.Val.tree(Fl.Val.con{c, e}, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+Fl.Val.length(e)}, d, j, uj})) ->
  Loaded(h, h, Nt.Cell.ctor{k, 1n+Fl.Val.length(e)}, d, j, uj, 0n, c):
  field.load(x, fine, Fl.Split.room(), h, live0, room, h, Fl.Val.lab{Unit.name()}, Nt.Wd.lab{Unit.name()}, Rl.link.none(x, h, live0), Nt.Cell.ctor{k, 1n+Fl.Val.length(e)}, d, j, uj, Re.Val.tree(Fl.Val.con{c, e}, True{}), hw, 0n, c, {==})

# A flat array
# ------------

def Arr(+a: Nat, +s: Nat, +k: Nat, +uw: Bool) -> Nt.Wd:
  Nt.Wd.arr{a, s, k, uw}

def Is.node(k: Nat) -> Bool:
  match k:
    case 0n:
      False{}
    case 1n+_:
      True{}

def seen.node(k: Nat, +a: Nat, +s: Nat, +uw: Bool) -> {Nt.Test.run(Nt.Test.exact{Sl.Name.node(), 2n}, Sk.Seen(Sl.Tree.leaf{}, Arr(a, s, k, uw)), Nt.Wd.none{}) == Some{Is.node(k)} : Maybe<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def arr.run(+x: Ss.Fix, +n: Nat, +a: Nat, +s: Nat, +uw: Bool, +k: Nat, +h: Ss.Here) -> {Split(x, n, Arr(a, s, k, uw), h) == Nt.Ins.run(n, Sr.Pick(Is.node(k), Split.node(), Split.leaf()), [Arr(a, s, k, uw)], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}:
  +w = {Nt.Wd.arr{a, s, k, uw} : Nt.Wd}
  +ls = {[w] : List<&2, Nt.Wd>}
  +l0 = Rk.exp.loc(h, 0n, ls, w, {==})
  +i0 = Nt.Ins.run(n, Split.code(), ls, Ss.Here.state(h), Ss.Fix.fs(x))
  +i1 = Nt.Ins.run(n, Split.arr(), ls, Ss.Here.state(h), Ss.Fix.fs(x))
  +i2 = Nt.Ins.run(n, Sr.Pick(Is.node(k), Split.node(), Split.leaf()), ls, Ss.Here.state(h), Ss.Fix.fs(x))
  Equal.trans(Nt.Res, Split(x, n, w, h), i0, i2, split.start(x, n, w, h), Equal.trans(Nt.Res, i0, i1, i2, if.run(x, n, True{}, Nt.Test.arr{}, Split.arr(), Split.whole(), w, h, {==}),
    Sr.run.if(n, Is.node(k), Nt.Test.exact{Sl.Name.node(), 2n}, Sl.Exp.tree(Rt.L(0n)), Sl.Exp.any(), Split.node(), Split.leaf(), ls, Ss.Here.state(h), Ss.Fix.fs(x),
      Rk.test.one(h, Nt.Test.exact{Sl.Name.node(), 2n}, Sl.Exp.tree(Rt.L(0n)), ls, Sk.Seen(Sl.Tree.leaf{}, w), Is.node(k), Sk.seen.exp(Sl.Tree.leaf{}, h, Rt.L(0n), ls, w, l0, {==}), seen.node(k, a, s, uw)))))

def node.says(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +u: Fl.Val, +u2: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Re.Place.fields{})), +a: Nat, +s: Nat, +uw: Bool, +p: Nat,
  one: Hp.Ex(Nt.Wd, v => Gc.And({Nt.Op.run(Nt.Op.left{}, Arr(a, s, 1n+p, uw), Nt.Wd.none{}) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u), v))), two: Hp.Ex(Nt.Wd, v => Gc.And({Nt.Op.run(Nt.Op.right{}, Arr(a, s, 1n+p, uw), Nt.Wd.none{}) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u2), v)))) ->
  Chained(x, h, Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Split.steps(x), n, Split(x, n, Arr(a, s, 1n+p, uw), h)):
  (+v, (+e1, +h1)) = one
  (+v2, (+e2, +h2)) = two
  +w = {Nt.Wd.arr{a, s, 1n+p, uw} : Nt.Wd}
  +none = {Nt.Wd.none{} : Nt.Wd}
  chained.eq(x, h, Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Split.steps(x), n, Split(x, n, w, h), Nt.Ins.run(n, Split.node(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), arr.run(x, n, a, s, uw, 1n+p, h),
    two.pairs(x, fine, n, Split.steps(x), h, live0, room, Sl.Name.node(), w, Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n)), u, u2, v, v2, good,
      +c => +t => Rk.exp.op(c, Nt.Op.left{}, Rt.L(0n), Sl.Exp.any(), [w, t], w, none, Some{v}, Rk.exp.loc(c, 0n, [w, t], w, {==}), Rk.exp.imm(c, none, [w, t]), e1),
      Rk.exp.op(h, Nt.Op.right{}, Rt.L(0n), Sl.Exp.any(), [w], w, none, Some{v2}, Rk.exp.loc(h, 0n, [w], w, {==}), Rk.exp.imm(h, none, [w]), e2), h1, h2))

# the pair [v, t] in the heap h
def Pair.here(+x: Ss.Fix, +h: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, k => Gc.And({Nt.State.cell(Ss.Here.state(h), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]) == Nt.Made{w, Ss.Here.state(k)} : Nt.Made},
    Gc.And(Ss.Here.live(x, k), Gc.And(Ss.Here.after(2n, h, k), Ss.Here.holds(k, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}), w))))))

def pair.tree(+x: Ss.Fix, +h: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +e: {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}) : Gc.Tree},
  m: Sh.Made.here(x, h, Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)))) -> Pair.here(x, h, u, rest, v, t):
  (+w, (+k, (st, (live, (after, holds))))) = m
  (w, (k, (st, (live, (after, (%e : Ss.Here.holds(k, _, w); holds))))))

def pair.here(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +hu: Ss.Here.holds(h, Re.Tree.of(u), v), +hr: Ss.Here.holds(h, Re.Tree.of(rest), t),
  +t1: Ss.T(Fl.Val.is_term(u)), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t2: Ss.T(Fl.Val.is_term(rest)), +g2: Ss.T(Re.Val.is_good(rest, Re.Place.value{}))) -> Pair.here(x, h, u, rest, v, t):
  pair.tree(x, h, u, rest, v, t, Rl.pair.tree(u, rest, v, t, Rl.data.of(h, u, v, hu, t1, g1), Rl.data.of(h, rest, t, hr, t2, g2)),
    Sh.cell(x, fine, h, live, Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)), Rk.all.two(h, Re.Tree.of(u), Re.Tree.of(rest), v, t, hu, hr), {==}, room))

def One.of(+u: Fl.Val) -> Fl.Val:
  Fl.Val.con{u, Fl.Val.nil{}}

def lab.holds(+h: Ss.Here, +k: List<&2, Word(8n)>) -> Ss.Here.holds(h, Re.Tree.of(Fl.Val.lab{k}), Nt.Wd.lab{k}):
  Sp.flat.holds(Fl.Val.lab{k}, h, {==})

def leaf.done(+x: Ss.Fix, +n: Nat, +h: Ss.Here, +k: Ss.Here, +after: Ss.Here.after(8n, h, k), +w: Nt.Wd, +u: Fl.Val, +v: Nt.Wd, +t1: Nt.Wd, +k1: Ss.Here, +e1: {Nt.State.cell(Ss.Here.state(k), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, Nt.Wd.lab{Unit.name()}]) == Nt.Made{t1, Ss.Here.state(k1)} : Nt.Made}, +a1: Ss.Here.after(2n, k, k1),
  two: Pair.here(x, k1, Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.chain(One.of(u)), Nt.Wd.lab{Sl.Name.leaf()}, t1)) -> Ss.Gives(x, Fl.Split.room(), h, Re.Tree.of(Paired(Sl.Name.leaf(), One.of(u))), Nt.Ins.run(n, Leaf.rest(), [w, v], Ss.Here.state(k), Ss.Fix.fs(x))):
  (+t2, (+k2, (+e2, (live2, (+a2, holds2))))) = two
  (t2, (k2, (Equal.trans(Nt.Res, Nt.Ins.run(n, Leaf.rest(), [w, v], Ss.Here.state(k), Ss.Fix.fs(x)), Nt.Ins.run(n, Leaf.last(), [w, v, t1], Ss.Here.state(k1), Ss.Fix.fs(x)), Nt.Res.ret{t2, Ss.Here.state(k2)},
      two.run(x, n, Rt.L(1n), Unit.exp(), Leaf.last(), [w, v], k, v, Nt.Wd.lab{Unit.name()}, t1, k1, Rk.exp.loc(k, 1n, [w, v], v, {==}), Rk.exp.imm(k, Nt.Wd.lab{Unit.name()}, [w, v]), e1),
      Equal.trans(Nt.Res, Nt.Ins.run(n, Leaf.last(), [w, v, t1], Ss.Here.state(k1), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.ret{Rt.L(3n)}, [w, v, t1, t2], Ss.Here.state(k2), Ss.Fix.fs(x)), Nt.Res.ret{t2, Ss.Here.state(k2)},
        two.run(x, n, Rt.Lab(Sl.Name.leaf()), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}, [w, v, t1], k1, Nt.Wd.lab{Sl.Name.leaf()}, t1, t2, k2, Rk.exp.imm(k1, Nt.Wd.lab{Sl.Name.leaf()}, [w, v, t1]), Rk.exp.loc(k1, 2n, [w, v, t1], t1, {==}), e2),
        Sr.run.ret(n, Rt.L(3n), [w, v, t1, t2], Ss.Here.state(k2), Ss.Fix.fs(x), t2, Rk.exp.loc(k2, 3n, [w, v, t1, t2], t2, {==})))),
    (live2, (Rk.after.join(12n, 20n, h, k2, k2, Rk.after.join(10n, 2n, h, k1, k2, Rk.after.join(8n, 2n, h, k, k1, after, a1), a2), Rk.after.up(20n, k2, k2, Sh.after.refl(k2))), holds2)))))

def leaf.next(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +room: Ss.Here.room(h, Fl.Split.room()), +k: Ss.Here, +after: Ss.Here.after(8n, h, k), +w: Nt.Wd, +u: Fl.Val, +v: Nt.Wd, +good: Ss.T(Re.Val.is_good(One.of(u), Re.Place.fields{})),
  one: Pair.here(x, k, u, Fl.Val.lab{Unit.name()}, v, Nt.Wd.lab{Unit.name()})) -> Ss.Gives(x, Fl.Split.room(), h, Re.Tree.of(Paired(Sl.Name.leaf(), One.of(u))), Nt.Ins.run(n, Leaf.rest(), [w, v], Ss.Here.state(k), Ss.Fix.fs(x))):
  (+t1, (+k1, (+e1, (+live1, (+a1, holds1))))) = one
  leaf.done(x, n, h, k, after, w, u, v, t1, k1, e1, a1, pair.here(x, fine, k1, live1, Sh.room.less(k1, 2n, 20n, Sh.room.after(2n, k, k1, a1, 22n, Sh.room.after(8n, h, k, after, 24n, room))), Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.chain(One.of(u)), Nt.Wd.lab{Sl.Name.leaf()}, t1,
    lab.holds(k1, Sl.Name.leaf()), holds1, {==}, {==}, Sg.chain.term(One.of(u)), Sg.chain.good(One.of(u), good)))

# what comes after the call of Rt.leaf, which gives r
def Leaf.then(+x: Ss.Fix, +p: Nat, +w: Nt.Wd, r: Nt.Res) -> Nt.Res:
  Nt.Res.then(r, v => s2 => Nt.Ins.run(1n+p, Leaf.rest(), Nt.Wds.snoc([w], v), s2, Ss.Fix.fs(x)))

def leaf.then(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +p: Nat, +h: Ss.Here, +room: Ss.Here.room(h, Fl.Split.room()), +w: Nt.Wd, +u: Fl.Val, +good: Ss.T(Re.Val.is_good(One.of(u), Re.Place.fields{})), +r: Nt.Res, s: Nd.Taken(x, h, Re.Tree.of(u), p, r)) ->
  Ended(x, h, Sl.Name.leaf(), One.of(u), 1n+p, Leaf.then(x, p, w, r)):
  match s:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r, Nt.Res.more{}, e) : Ended(x, h, Sl.Name.leaf(), One.of(u), 1n+p, Leaf.then(x, p, w, _))
      Inl{({==}, K.lt.le.lt(1n+p, 1n+Nd.Leaf.steps(x), Split.steps(x), lt, Y.le.right(12n, 16n, Ss.Far(x), {==})))}
    case Inr{Tuple{+v, Tuple{+k, Tuple{e, Tuple{+live, Tuple{+after, hv}}}}}}:
      %Equal.sym(Nt.Res, r, Nt.Res.ret{v, Ss.Here.state(k)}, e) : Ended(x, h, Sl.Name.leaf(), One.of(u), 1n+p, Leaf.then(x, p, w, _))
      Inr{leaf.next(x, fine, 1n+p, h, room, k, after, w, u, v, good, pair.here(x, fine, k, live, Sh.room.less(k, 2n, 22n, Sh.room.after(8n, h, k, after, 24n, room)), u, Fl.Val.lab{Unit.name()}, v, Nt.Wd.lab{Unit.name()}, hv, lab.holds(k, Unit.name()), Rk.field.term(u, Fl.Val.nil{}, good), Rk.field.good(u, Fl.Val.nil{}, good), {==}, {==}))}

def leaf.says(n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +room: Ss.Here.room(h, Fl.Split.room()), +u: Fl.Val, +good: Ss.T(Re.Val.is_good(One.of(u), Re.Place.fields{})), +a: Nat, +s: Nat, +uw: Bool,
  same: @+p: Nat -> Nd.Taken(x, h, Re.Tree.of(u), p, Ss.Helper.run(x, p, Sl.Rt.leaf(), [Arr(a, s, 0n, uw)], h))) -> Ended(x, h, Sl.Name.leaf(), One.of(u), n, Split(x, n, Arr(a, s, 0n, uw), h)):
  match n:
    case 0n:
      Inl{(arr.run(x, 0n, a, s, uw, 0n, h), {==})}
    case 1n+(+p):
      +w = {Nt.Wd.arr{a, s, 0n, uw} : Nt.Wd}
      +r = Ss.Helper.run(x, p, Sl.Rt.leaf(), [w], h)
      %Equal.sym(Nt.Res, Split(x, 1n+p, w, h), Leaf.then(x, p, w, r),
        Equal.trans(Nt.Res, Split(x, 1n+p, w, h), Nt.Ins.run(1n+p, Split.leaf(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Leaf.then(x, p, w, r), arr.run(x, 1n+p, a, s, uw, 0n, h),
          Sr.run.call(p, Sl.Rt.leaf(), [Rt.L(0n)], Leaf.rest(), [w], Ss.Here.state(h), Ss.Fix.fs(x), [w], r, Rk.exps.con(h, Rt.L(0n), Nil{}, [w], w, Nil{}, Rk.exp.loc(h, 0n, [w], w, {==}), Rk.exps.nil(h, [w])), {==}))) : Ended(x, h, Sl.Name.leaf(), One.of(u), 1n+p, _)
      leaf.then(x, fine, p, h, room, w, u, good, r, same(p))

def Cell.label(t: Nt.Cell) -> List<&2, Word(8n)>:
  match t:
    case Nt.Cell.ctor{k, _}:
      k
    case _:
      Nil{}

def Cell.count(t: Nt.Cell) -> Nat:
  match t:
    case Nt.Cell.ctor{_, n}:
      n
    case _:
      0n

# the array of the constructor k0 with the fields us
def Fields.arr(+ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +k0: List<&2, Word(8n)>, +us: Fl.Val, +d: Bool) -> Data:
  A.Arr(ds, a, s, k, Gc.Tree.cell{Nt.Cell.ctor{k0, Fl.Val.length(us)}, d, Re.Val.tree(us, True{})})

def mem.same(h: Ss.Here) -> {Sy.Here.mem(h) == Sf.Here.mem(h) : List<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def leaf.open(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, Fl.Split.room()), +k0: List<&2, Word(8n)>, +us: Fl.Val, +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +d: Bool, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +uw: Bool, +dir: Ah.Dir.of(Sy.Here.mem(h), ds),
  +ek: {k0 == Sl.Name.leaf() : List<&2, Word(8n)>}, +r: Fields.arr(ds, a, s, 0n, k0, us, d), f: Hp.Ex(Fl.Val, u => {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val})) -> Ended(x, h, k0, us, n, Split(x, n, Arr(a, s, 0n, uw), h)):
  (+u, e0) = f
  +e = {e0 : {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}}
  +one = {Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}
  +g2 = {(%e : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good) : Ss.T(Re.Val.is_good(one, Re.Place.fields{}))}
  +r1 = {(%e : Fields.arr(ds, a, s, 0n, k0, _, d); r) : Fields.arr(ds, a, s, 0n, k0, one, d)}
  +r2 = {(%ek : Fields.arr(ds, a, s, 0n, _, one, d); r1) : Fields.arr(ds, a, s, 0n, Sl.Name.leaf(), one, d)}
  %Equal.sym(Fl.Val, us, one, e) : Ended(x, h, k0, _, n, Split(x, n, Arr(a, s, 0n, uw), h))
  %Equal.sym(List<&2, Word(8n)>, k0, Sl.Name.leaf(), ek) : Ended(x, h, _, one, n, Split(x, n, Arr(a, s, 0n, uw), h))
  +dir2 = {(%mem.same(h) : Ah.Dir.of(_, ds); dir) : Ah.Dir.of(Sf.Here.mem(h), ds)}
  leaf.says(n, x, fine, h, room, u, g2, a, s, uw, +p => Nd.leaf(x, fine, h, live0, Sh.room.less(h, 8n, 24n, room), d, Re.Tree.of(u), Nt.Wd.arr{a, s, 0n, uw}, (ds, (a, (s, (0n, (uw, ({==}, (dir2, r2))))))), p))

def node.open(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k0: List<&2, Word(8n)>, +us: Fl.Val, +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +d: Bool, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +uw: Bool, +p: Nat, +dir: Ah.Dir.of(Sy.Here.mem(h), ds),
  +ek: {k0 == Sl.Name.node() : List<&2, Word(8n)>}, +r: Fields.arr(ds, a, s, 1n+p, k0, us, d), f: Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, v => {us == Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}} : Fl.Val}))) -> Chained(x, h, k0, us, Split.steps(x), n, Split(x, n, Arr(a, s, 1n+p, uw), h)):
  (+u, (+u2, e0)) = f
  +e = {e0 : {us == Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}} : Fl.Val}}
  +two = {Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}} : Fl.Val}
  +zs = Re.Val.tree(two, True{})
  +w = {Nt.Wd.arr{a, s, 1n+p, uw} : Nt.Wd}
  +g2 = {(%e : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good) : Ss.T(Re.Val.is_good(two, Re.Place.fields{}))}
  +r1 = {(%e : Fields.arr(ds, a, s, 1n+p, k0, _, d); r) : Fields.arr(ds, a, s, 1n+p, k0, two, d)}
  +r2 = {(%ek : Fields.arr(ds, a, s, 1n+p, _, two, d); r1) : Fields.arr(ds, a, s, 1n+p, Sl.Name.node(), two, d)}
  +fl = {(ds, (a, (s, (1n+p, (uw, ({==}, (dir, r2))))))) : Ah.Flat(Gc.Tree.cell{Sy.Node(), d, zs}, Sy.Here.mem(h), w)}
  %Equal.sym(Fl.Val, us, two, e) : Chained(x, h, k0, _, Split.steps(x), n, Split(x, n, Arr(a, s, 1n+p, uw), h))
  %Equal.sym(List<&2, Word(8n)>, k0, Sl.Name.node(), ek) : Chained(x, h, _, two, Split.steps(x), n, Split(x, n, Arr(a, s, 1n+p, uw), h))
  node.says(x, fine, n, h, live0, room, u, u2, g2, a, s, uw, p, Sy.half.here(x, h, live0, True{}, w, d, zs, Re.Tree.of(u), fl, {==}), Sy.half.here(x, h, live0, False{}, w, d, zs, Re.Tree.of(u2), fl, {==}))

def flat.says(k: Nat, +a: Nat, +s: Nat, +uw: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k0: List<&2, Word(8n)>, +us: Fl.Val, +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +d: Bool, +ds: List<&2, A.Blk>, +dir: Ah.Dir.of(Sy.Here.mem(h), ds), +r: Fields.arr(ds, a, s, k, k0, us, d), rr: Roomy(h, Arr(a, s, k, uw))) ->
  Halved(x, h, k0, us, Arr(a, s, k, uw), n, Split(x, n, Arr(a, s, k, uw), h)):
  match k rr:
    case 0n Inl{no}:
      K.ft(Halved(x, h, k0, us, Arr(a, s, 0n, uw), n, Split(x, n, Arr(a, s, 0n, uw), h)), no)
    case 0n Inr{+full}:
      +t = {Nt.Cell.ctor{k0, Fl.Val.length(us)} : Nt.Cell}
      +e = Ah.arr.kind(ds, a, s, 0n, t, d, Re.Val.tree(us, True{}), r)
      Inr{({==}, leaf.open(x, fine, n, h, live0, full, k0, us, good, d, ds, a, s, uw, dir, Equal.cong(Nt.Cell, List<&2, Word(8n)>, y => Cell.label(y), t, Ah.Cell.flat(0n), e), r, Op.one.field(us, good, Equal.cong(Nt.Cell, Nat, y => Cell.count(y), t, Ah.Cell.flat(0n), e))))}
    case 1n+(+p) _:
      +t = {Nt.Cell.ctor{k0, Fl.Val.length(us)} : Nt.Cell}
      +e = Ah.arr.kind(ds, a, s, 1n+p, t, d, Re.Val.tree(us, True{}), r)
      Inl{node.open(x, fine, n, h, live0, room, k0, us, good, d, ds, a, s, uw, p, dir, Equal.cong(Nt.Cell, List<&2, Word(8n)>, y => Cell.label(y), t, Ah.Cell.flat(1n+p), e), r, Op.two.fields(us, good, Equal.cong(Nt.Cell, Nat, y => Cell.count(y), t, Ah.Cell.flat(1n+p), e)))}

# A constructor with fields
# -------------------------

def Con.open(+h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd) -> Data:
  Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, Sy.Here.mem(h), w), Hp.Ex(Nat, j => Hp.Ex(Bool, uj => {w == Nt.Wd.ptr{t, d, j, uj} : Nt.Wd})))

def con.alt(+h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, o: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, Sy.Here.mem(h), w), Sh.Here.cell(h, t, d, zs, w))) -> Con.open(h, t, d, zs, w):
  match o:
    case Inl{f}:
      Inl{f}
    case Inr{c}:
      Inr{Sh.pointer.cell(h, t, d, zs, w, c)}

def con.open(h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w)) -> Con.open(h, t, d, zs, w):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      con.alt(Ss.Here{m, r, g, new, old}, t, d, zs, w, Ah.open(t, d, zs, m, new, old, w, holds))

def Con.tree(+k0: List<&2, Word(8n)>, +c0: Fl.Val, +d0: Fl.Val) -> Gc.Tree:
  Gc.Tree.cell{Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)}, Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}), Re.Val.tree(Fl.Val.con{c0, d0}, True{})}

def con.says(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k0: List<&2, Word(8n)>, +c0: Fl.Val, +d0: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}, Re.Place.value{})), +w: Nt.Wd, +hw: Ss.Here.holds(h, Con.tree(k0, c0, d0), w),
  +rr: Roomy(h, w), o: Con.open(h, Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)}, Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}), Re.Val.tree(Fl.Val.con{c0, d0}, True{}), w)) -> Halved(x, h, k0, Fl.Val.con{c0, d0}, w, n, Split(x, n, w, h)):
  match o:
    case Inl{Tuple{+ds, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+e, Tuple{dir, r}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, uw}, e) : Halved(x, h, k0, Fl.Val.con{c0, d0}, _, n, Split(x, n, _, h))
      flat.says(k, a, s, uw, x, fine, n, h, live0, room, k0, Fl.Val.con{c0, d0}, K.and.r(Nat.is_lt(1n+Fl.Val.length(d0), 16n), Re.Val.is_good(Fl.Val.con{c0, d0}, Re.Place.fields{}), good), Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}), ds, dir, r, (%e : Roomy(h, _); rr))
    case Inr{Tuple{+j, Tuple{+uj, e0}}}:
      +t = {Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)} : Nt.Cell}
      +d = Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}})
      +e = {e0 : {w == Nt.Wd.ptr{t, d, j, uj} : Nt.Wd}}
      +hj = {(%e : Ss.Here.holds(h, Con.tree(k0, c0, d0), _); hw) : Ss.Here.holds(h, Con.tree(k0, c0, d0), Nt.Wd.ptr{t, d, j, uj})}
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, j, uj}, e) : Halved(x, h, k0, Fl.Val.con{c0, d0}, _, n, Split(x, n, _, h))
      Inl{cell.go(n, x, fine, h, live0, room, k0, d, j, uj, Fl.Val.con{c0, d0}, K.and.r(Nat.is_lt(1n+Fl.Val.length(d0), 16n), Re.Val.is_good(Fl.Val.con{c0, d0}, Re.Place.fields{}), good), K.lt.le(Fl.Val.length(d0), 15n, K.and.l(Nat.is_lt(1n+Fl.Val.length(d0), 16n), Re.Val.is_good(Fl.Val.con{c0, d0}, Re.Place.fields{}), good)), hj, c0,
        cell.load(x, fine, h, live0, room, k0, d, j, uj, c0, d0, hj))}

# every value of a term but a pair
def split.value(v: Fl.Val, +a: Sv.Ad, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)), +rr: Roomy(h, Sv.Val.word(v, a))) -> Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)):
  match v:
    case Fl.Val.lab{+k0}:
      split.none(x, n, Sv.Val.word(Fl.Val.lab{k0}, a), h, Sk.known(Fl.Val.lab{k0}, a, term), Sv.test.is_ctor(Fl.Val.lab{k0}, a, Nt.Wd.none{}, {==}))
    case Fl.Val.rfl{}:
      split.none(x, n, Sv.Val.word(Fl.Val.rfl{}, a), h, Sk.known(Fl.Val.rfl{}, a, term), Sv.test.is_ctor(Fl.Val.rfl{}, a, Nt.Wd.none{}, {==}))
    case Fl.Val.opq{}:
      split.none(x, n, Sv.Val.word(Fl.Val.opq{}, a), h, Sk.known(Fl.Val.opq{}, a, term), Sv.test.is_ctor(Fl.Val.opq{}, a, Nt.Wd.none{}, {==}))
    case Fl.Val.fun{+f0, +vs0}:
      split.none(x, n, Sv.Val.word(Fl.Val.fun{f0, vs0}, a), h, Sk.known(Fl.Val.fun{f0, vs0}, a, term), Sv.test.is_ctor(Fl.Val.fun{f0, vs0}, a, Nt.Wd.none{}, {==}))
    case Fl.Val.exp{+f0, +vs0}:
      split.none(x, n, Sv.Val.word(Fl.Val.exp{f0, vs0}, a), h, Sk.known(Fl.Val.exp{f0, vs0}, a, term), Sv.test.is_ctor(Fl.Val.exp{f0, vs0}, a, Nt.Wd.none{}, {==}))
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ft(Says(x, h, Fl.Val.view(Fl.Val.tup{q0, a0, b0}), Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), n, Split(x, n, Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), h)), other)
    case Fl.Val.odd{+k0}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.odd{k0}), Sv.Val.word(Fl.Val.odd{k0}, a), n, Split(x, n, Sv.Val.word(Fl.Val.odd{k0}, a), h)), term)
    case Fl.Val.nil{}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.nil{}), Sv.Val.word(Fl.Val.nil{}, a), n, Split(x, n, Sv.Val.word(Fl.Val.nil{}, a), h)), term)
    case Fl.Val.con{+a0, +b0}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.con{a0, b0}), Sv.Val.word(Fl.Val.con{a0, b0}, a), n, Split(x, n, Sv.Val.word(Fl.Val.con{a0, b0}, a), h)), term)
    case Fl.Val.nat{0n}:
      Inl{split.zero(x, fine, n, h, live0, room)}
    case Fl.Val.nat{1n+(+m)}:
      Inl{split.succ(x, fine, n, h, live0, room, m, Sg.fits.less(m, 1n+m, Sg.le.one(m), good))}
    case Fl.Val.u32{U32{+u}}:
      Inl{split.u32(x, fine, n, h, live0, room, u)}
    case Fl.Val.word{0n, WNil{}}:
      Inl{split.wnil(x, fine, n, h, live0, room)}
    case Fl.Val.word{1n+(+m), WCon{+b, +u}}:
      Inl{split.wcon(x, fine, n, h, live0, room, m, b, u, K.le.trans(m, 1n+m, 32n, K.le.succ(m, m, K.le.refl(m)), good))}
    case Fl.Val.ctor{+k0, Fl.Val.nil{}}:
      Inl{name.if(Sd.Name.is_eq(k0, Nt.Name.zero()), Sd.Name.is_eq(k0, Pg.Program.name.wnil()), x, fine, n, h, live0, room, k0, {==}, {==})}
    case Fl.Val.ctor{+k0, Fl.Val.con{+c0, +d0}}:
      con.says(x, fine, n, h, live0, room, k0, c0, d0, good, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}, a), hw, rr, con.open(h, Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)}, Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}), Re.Val.tree(Fl.Val.con{c0, d0}, True{}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}, a), hw))
    case Fl.Val.ctor{+k0, Fl.Val.lab{+k1}}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.ctor{k0, Fl.Val.lab{k1}}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.lab{k1}}, a), n, Split(x, n, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.lab{k1}}, a), h)), good)
    case Fl.Val.ctor{+k0, Fl.Val.rfl{}}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.ctor{k0, Fl.Val.rfl{}}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.rfl{}}, a), n, Split(x, n, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.rfl{}}, a), h)), good)
    case Fl.Val.ctor{+k0, Fl.Val.opq{}}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.ctor{k0, Fl.Val.opq{}}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.opq{}}, a), n, Split(x, n, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.opq{}}, a), h)), good)
    case Fl.Val.ctor{+k0, Fl.Val.tup{+q1, +a1, +b1}}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.ctor{k0, Fl.Val.tup{q1, a1, b1}}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.tup{q1, a1, b1}}, a), n, Split(x, n, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.tup{q1, a1, b1}}, a), h)), good)
    case Fl.Val.ctor{+k0, Fl.Val.ctor{+k1, +vs1}}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.ctor{k0, Fl.Val.ctor{k1, vs1}}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.ctor{k1, vs1}}, a), n, Split(x, n, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.ctor{k1, vs1}}, a), h)), good)
    case Fl.Val.ctor{+k0, Fl.Val.nat{+n1}}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.ctor{k0, Fl.Val.nat{n1}}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.nat{n1}}, a), n, Split(x, n, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.nat{n1}}, a), h)), good)
    case Fl.Val.ctor{+k0, Fl.Val.u32{+u1}}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.ctor{k0, Fl.Val.u32{u1}}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.u32{u1}}, a), n, Split(x, n, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.u32{u1}}, a), h)), good)
    case Fl.Val.ctor{+k0, Fl.Val.word{+n1, +w1}}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.ctor{k0, Fl.Val.word{n1, w1}}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.word{n1, w1}}, a), n, Split(x, n, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.word{n1, w1}}, a), h)), good)
    case Fl.Val.ctor{+k0, Fl.Val.odd{+k1}}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.ctor{k0, Fl.Val.odd{k1}}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.odd{k1}}, a), n, Split(x, n, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.odd{k1}}, a), h)), good)
    case Fl.Val.ctor{+k0, Fl.Val.fun{+f1, +vs1}}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.ctor{k0, Fl.Val.fun{f1, vs1}}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.fun{f1, vs1}}, a), n, Split(x, n, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.fun{f1, vs1}}, a), h)), good)
    case Fl.Val.ctor{+k0, Fl.Val.exp{+f1, +vs1}}:
      K.ff(Says(x, h, Fl.Val.view(Fl.Val.ctor{k0, Fl.Val.exp{f1, vs1}}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.exp{f1, vs1}}, a), n, Split(x, n, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.exp{f1, vs1}}, a), h)), good)

# The law
# -------

def two.view(v: Fl.Val, other: {Ss.Is.pair(v) == False{} : Bool}) -> {Fl.Val.two(v) == Fl.View.two(Fl.Val.view(v)) : Maybe<&2, Fl.Two>}:
  match v:
    case Fl.Val.tup{+q0, +a0, +b0}:
      K.ft({Fl.Val.two(Fl.Val.tup{q0, a0, b0}) == Fl.View.two(Fl.Val.view(Fl.Val.tup{q0, a0, b0})) : Maybe<&2, Fl.Two>}, other)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def linked.parts(h: Ss.Here, c: Ss.Here, -x: Ss.Fix, -need: Nat, +v: Fl.Val, +t: Nt.Wd, -r: Nt.Res, e: {r == Nt.Res.ret{t, Ss.Here.state(c)} : Nt.Res}, ln: Rl.Linked(x, need, h, c, v, t)) -> Ss.Gives(x, Fl.Split.room(), h, Re.Tree.of(v), r):
  match h c ln:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{live, Tuple{after, Tuple{_, Tuple{Tuple{_, ht}, _}}}}:
      (t, (Ss.Here{mc, rc, gc, nc, oc}, (e, (live, (Rl.cells.after(Fl.Split.room(), Ss.Here{m, r, g, new, old}, Ss.Here{mc, rc, gc, nc, oc}, after), ht)))))

def linked.gives(-x: Ss.Fix, -need: Nat, +h: Ss.Here, +c: Ss.Here, +v: Fl.Val, +t: Nt.Wd, -r: Nt.Res, e: {r == Nt.Res.ret{t, Ss.Here.state(c)} : Nt.Res}, ln: Rl.Linked(x, need, h, c, v, t)) -> Ss.Gives(x, Fl.Split.room(), h, Re.Tree.of(v), r):
  linked.parts(h, c, x, need, v, t, r, e, ln)

def says.gives(c: Maybe<&2, Fl.View>, +x: Ss.Fix, +h: Ss.Here, +w: Nt.Wd, +n: Nat, +r: Nt.Res, s: Says(x, h, c, w, n, r)) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), Ss.Gives.maybe(x, Fl.Split.room(), h, Ss.Two.val(Fl.View.two(c)), r)):
  match c s:
    case Some{Fl.View{+k, +vs}} Inl{Inl{Tuple{m, lt}}}:
      Inl{(m, K.lt.le.lt(n, Split.steps(x), Ss.Helper.steps(x), lt, Y.le.right(16n, 64n, Ss.Far(x), {==})))}
    case Some{Fl.View{+k, +vs}} Inl{Inr{Tuple{+t, Tuple{+c2, Tuple{e, ln}}}}}:
      Inr{linked.gives(x, 0n, h, c2, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, Fl.Val.chain(vs)}, t, r, e, ln)}
    case Some{Fl.View{+k, +vs}} Inr{Tuple{_, Inl{Tuple{m, lt}}}}:
      Inl{(m, K.lt.le.lt(n, Split.steps(x), Ss.Helper.steps(x), lt, Y.le.right(16n, 64n, Ss.Far(x), {==})))}
    case Some{Fl.View{+k, +vs}} Inr{Tuple{_, Inr{g}}}:
      Inr{g}
    case None{} f:
      Inr{f}

def room.fits(x: Ss.Fix, h: Ss.Here, room: Ss.Here.room(h, Fl.Split.room())) -> Rl.Split.fits(x, h):
  match x h:
    case Ss.Fix{+y, _, _, _, _} Ss.Here{_, +r, _, _, _}:
      Sh.cell.most(y, r, Fl.Split.room(), room)

def split.law(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Ss.Here.room(h, Fl.Split.room()), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Ss.Is.pair(v) == False{} : Bool}, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +e: Hp.Ex(Sv.Ad, a => {w == Sv.Tree.word(Re.Tree.of(v), a) : Nt.Wd})) ->
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Split(x, n, w, h)), Ss.Gives.maybe(x, Fl.Split.room(), h, Ss.Two.val(Fl.Val.two(v)), Split(x, n, w, h))):
  (a, ew) = e
  %Equal.sym(Maybe<&2, Fl.Two>, Fl.Val.two(v), Fl.View.two(Fl.Val.view(v)), two.view(v, other)) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Split(x, n, w, h)), Ss.Gives.maybe(x, Fl.Split.room(), h, Ss.Two.val(_), Split(x, n, w, h)))
  says.gives(Fl.Val.view(v), x, h, w, n, Split(x, n, w, h), (%Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(v), a), ew) : Says(x, h, Fl.Val.view(v), _, n, Split(x, n, _, h));
    split.value(v, a, x, fine, n, h, live0, room.fits(x, h, room), term, good, other, (%ew : Ss.Here.holds(h, Re.Tree.of(v), _); holds), Inr{room}) : Says(x, h, Fl.Val.view(v), w, n, Split(x, n, w, h))))

def Ss.split(x, fine, h, live, room, v, term, good, other, w, holds, n):
  split.law(x, fine, n, h, live, room, v, term, good, other, w, holds, Sv.tree.word(Re.Tree.of(v), h, w, Sp.tree.value(v), holds))
