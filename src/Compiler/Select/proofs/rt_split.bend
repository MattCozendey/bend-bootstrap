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
import ../../../Shared/proofs/lin.bend as L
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
import ../../../Shared/proofs/split.bend as By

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
      K.lt.zero(Field.is(vs, i0), i0, lt)
    case Fl.Val.lab{_} +i0:
      K.ff(Field.is(vs, i0), good)
    case Fl.Val.rfl{} +i0:
      K.ff(Field.is(vs, i0), good)
    case Fl.Val.opq{} +i0:
      K.ff(Field.is(vs, i0), good)
    case Fl.Val.tup{_, _, _} +i0:
      K.ff(Field.is(vs, i0), good)
    case Fl.Val.ctor{_, _} +i0:
      K.ff(Field.is(vs, i0), good)
    case Fl.Val.nat{_} +i0:
      K.ff(Field.is(vs, i0), good)
    case Fl.Val.u32{_} +i0:
      K.ff(Field.is(vs, i0), good)
    case Fl.Val.word{_, _} +i0:
      K.ff(Field.is(vs, i0), good)
    case Fl.Val.odd{_} +i0:
      K.ff(Field.is(vs, i0), good)
    case Fl.Val.fun{_, _} +i0:
      K.ff(Field.is(vs, i0), good)
    case Fl.Val.exp{_, _} +i0:
      K.ff(Field.is(vs, i0), good)

def drop.all(vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{}))) -> {Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}:
  match vs:
    case Fl.Val.con{+a, +b}:
      drop.all(b, Rk.field.rest(a, b, good))
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{_}:
      K.ff({Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.rfl{}:
      K.ff({Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.opq{}:
      K.ff({Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.tup{_, _, _}:
      K.ff({Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.ctor{_, _}:
      K.ff({Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.nat{_}:
      K.ff({Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.u32{_}:
      K.ff({Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.word{_, _}:
      K.ff({Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.odd{_}:
      K.ff({Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.fun{_, _}:
      K.ff({Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}, good)
    case Fl.Val.exp{_, _}:
      K.ff({Drop(Fl.Val.length(vs), vs) == Fl.Val.nil{} : Fl.Val}, good)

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

# a constructor has few fields: the numbers of Rt.chain fit
def few.fits(+n: Nat, +few: Gc.Le(n, 15n)) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Ft.fits.le(n, 15, few)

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

# the code after the test whether i is 0
def chain.test(+x: Ss.Fix, +n: Nat, +j: Nat, +i: Nat, +b: Bool, +w: Nt.Wd, +t: Nt.Wd, +c: Ss.Here, e: {Nat.is_eq(i, 0n) == b : Bool}) ->
  {Chain(x, n, j, i, w, t, c) == Nt.Ins.run(n, Sr.Pick(b, Chain.last(), Chain.next()), [Nt.Wd.adr{j}, Nt.Wd.num{i}, w, t], Ss.Here.state(c), Ss.Fix.fs(x)) : Nt.Res}:
  +ls = {[Nt.Wd.adr{j}, Nt.Wd.num{i}, w, t] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Chain(x, n, j, i, w, t, c), Nt.Ins.run(n, Chain.code(), ls, Ss.Here.state(c), Ss.Fix.fs(x)), Nt.Ins.run(n, Sr.Pick(b, Chain.last(), Chain.next()), ls, Ss.Here.state(c), Ss.Fix.fs(x)),
    Rk.fn.run(n, Nt.Fn.rt{Rt.Rt.chain()}, 4n, Chain.code(), ls, Ss.Here.state(c), Ss.Fix.fs(x), {\{Ss.Fix: _ => _ => _ => _ => _ => {==}; \{}} : @x2: Ss.Fix -> {Nt.Fun.find(Ss.Fix.fs(x2), Nt.Fn.rt{Rt.Rt.chain()}) == Some{Nt.Fun{Nt.Fn.rt{Rt.Rt.chain()}, 4n, Chain.code()}} : Maybe<&2, Nt.Fun>}}(x), {==}),
    Sr.run.if(n, b, Nt.Test.eq{}, Rt.L(1n), Rt.N(0n), Chain.last(), Chain.next(), ls, Ss.Here.state(c), Ss.Fix.fs(x),
      Rk.test.two(c, Nt.Test.eq{}, Rt.L(1n), Rt.N(0n), ls, Nt.Wd.num{i}, Nt.Wd.num{0n}, Some{b}, Rk.exp.loc(c, 1n, ls, Nt.Wd.num{i}, {==}), Rk.exp.imm(c, Nt.Wd.num{0n}, ls), Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Nat.is_eq(i, 0n), b, e))))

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
        Rk.exp.op(c, Nt.Op.sub{}, Rt.L(1n), Rt.N(1n), ls, Nt.Wd.num{1n+i}, Nt.Wd.num{1n}, Some{Nt.Wd.num{i}}, Rk.exp.loc(c, 1n, ls, Nt.Wd.num{1n+i}, {==}), Rk.exp.imm(c, Nt.Wd.num{1n}, ls), (+e2 = By.nat(i, n2 => {Nat.sub(n2, 0n) == n2 : Nat}, {==}, _ => {==}); %e2 : {Nt.Op.run(Nt.Op.sub{}, Nt.Wd.num{1n+i}, Nt.Wd.num{1n}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; O.sub(1n+i, 1n, K.le.of_zero(i), (%Equal.sym(Nat, Nat.sub(i, 0n), i, e2) : {Nt.Nat.fits(_) == True{} : Bool}; few.fits(i, K.le.trans(i, 1n+i, 15n, K.le.succ(i, i, K.le.refl(i)), few))))))),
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

def lab.old(h: Ss.Here, c: Ss.Here, +k: List<&2, Word(8n)>) -> Rl.Old.holds(h, c, Re.Tree.of(Fl.Val.lab{k}), Nt.Wd.lab{k}):
  match h c:
    case Ss.Here{_, _, _, _, _} Ss.Here{_, _, _, _, _}:
      Inl{({==}, {==})}

# the word v of the field u, by the address of the cell
def Loaded(+h: Ss.Here, +c: Ss.Here, +t: Nt.Cell, +d: Bool, +j: Nat, +uj: Bool, +i: Nat, +u: Fl.Val) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{t, d, j, uj}}, i}, Nil{}) == Some{v} : Maybe<&2, Nt.Wd>}, Gc.And(Rl.Old.holds(h, c, Re.Tree.of(u), v), {Nt.Nat.fits(Nat.add(i, j)) == True{} : Bool})))

# the field i of a cell of h, loaded in the memory of c: the old cells hold it
def field.load(x: Ss.Fix, +fine: Ss.Fix.fine(x), +need: Nat, h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), c: Ss.Here, -v: Fl.Val, -t0: Nt.Wd, +ln: Rl.Linked(x, need, h, c, v, t0), +t: Nt.Cell, +d: Bool, +j: Nat, +uj: Bool, +zs: Gc.Tree,
  +hw: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, Nt.Wd.ptr{t, d, j, uj}), +i: Nat, +u: Fl.Val, +at: {Hp.Tree.at(zs, i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}) -> Loaded(h, c, t, d, j, uj, i, u):
  match x fine h c ln:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{_, Tuple{Tuple{+keeps, Tuple{eg, _}}, Tuple{Tuple{low, nd}, _}}}:
      +a = Gc.Regs.hp(rc)
      +live = Hp.up(y, layout, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live0), a, low, K.le.trans(a, Nat.add(need, a), Hp.Regs.most(y, r), L.le.up(need, a), K.le.trans(Nat.add(need, a), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), nd, room)))
      {\{Tuple: +v2 => \{Tuple: +e => a1 => (v2, ((%Equal.sym(Hp.Eng, gc, g, eg) : {Nt.Mem.load(mc, Hp.Eng.pages(_), Nt.Wd.ptr{t, d, j, uj}, i) == Some{v2} : Maybe<&2, Nt.Wd>}; e : {Nt.State.exp(Ss.Here.state(Ss.Here{mc, rc, gc, nc, oc}), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{t, d, j, uj}}, i}, Nil{}) == Some{v2} : Maybe<&2, Nt.Wd>}), (Sh.load.holds(Re.Tree.of(u), mc, new, old, v2, t, Sp.tree.value(u), a1), (+end = Nat.mul(Hp.Eng.pages(g), Nt.Page.words()); Ft.below(Nat.add(i, j), end, En.cap.of(g, end, Gr.live.engine(y, q, max, Hp.Regs.at(r, a), g, new, old, live), {==}), K.le.trans(Nat.add(i, j), 1n+Nat.add(i, j), end, K.le.succ(Nat.add(i, j), Nat.add(i, j), K.le.refl(Nat.add(i, j))), K.lt.le(Nat.add(i, j), end, By.bool(Nt.Mem.has(Nat.add(i, j), Hp.Eng.pages(g)), ok => @e2: {Nt.Mem.load.if(ok, mc, Nat.add(i, j)) == Some{v2} : Maybe<&2, Nt.Wd>} -> {ok == True{} : Bool}, e2 => {==}, e2 => K.none.some(Nt.Wd, {False{} == True{} : Bool}, v2, e2))(e)))))))); \{}}; \{}} : @o2: Hp.Ex(Nt.Wd, v3 => Gc.And({Nt.Mem.load(mc, Hp.Eng.pages(g), Nt.Wd.ptr{t, d, j, uj}, i) == Some{v3} : Maybe<&2, Nt.Wd>}, Gc.Alt(Ah.Holds(Re.Tree.of(u), mc, new, old, v3), Gc.And({t == Nt.Cell.frame{} : Nt.Cell}, {Re.Tree.of(u) == Gc.Tree.leaf{v3} : Gc.Tree})))) -> Loaded(Ss.Here{m, r, g, new, old}, Ss.Here{mc, rc, gc, nc, oc}, t, d, j, uj, i, u)}(Ah.load(y, layout, q, max, mc, Hp.Regs.at(r, a), g, new, old, live, t, d, zs, Nt.Wd.ptr{t, d, j, uj}, Rk.ptr.cell(t, d, zs, mc, new, old, j, uj, Ah.keep(Gc.Tree.cell{t, d, zs}, m, new, old, mc, new, old, Rl.keeps.narrow(m, new, old, mc, nc, oc, keeps), Nt.Wd.ptr{t, d, j, uj}, hw)), i, Re.Tree.of(u), at))

def chain.made(+n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})),
  +few: Gc.Le(Fl.Val.length(vs), 15n), +hw: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.ctor{k, m0}, d, Re.Val.tree(vs, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}), +i: Nat, +some: Gc.Le(1n+i, 15n), +t: Nt.Wd, +c: Ss.Here, +v: Nt.Wd, +u: Fl.Val, +dr: {Drop(i, vs) == Fl.Val.con{u, Drop(1n+i, vs)} : Fl.Val},
  +part: {Nt.State.exp(Ss.Here.state(c), Nt.Exp.load{Rt.Plus(Rt.L(0n), Rt.L(4n)), 0n}, [Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}]) == Some{v} : Maybe<&2, Nt.Wd>},
  made: Rl.Link.made(x, Cells(i), h, c, u, Fl.Val.chain(Drop(1n+i, vs)), v, t), ih: @+p: Nat -> @+c2: Ss.Here -> @+t2: Nt.Wd -> Rl.Linked(x, Cells(i), h, c2, Fl.Val.chain(Drop(i, vs)), t2) -> Chained(x, h, k, vs, i, p, Chain(x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2))) -> Chained(x, h, k, vs, 1n+i, n, Chain(x, n, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  (+t2, (+c2, (+e, ln))) = made
  By.nat(n, n2 => Chained(x, h, k, vs, 1n+i, n2, Chain(x, n2, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)), Inl{(chain.next(x, 0n, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c, v, t2, c2, some, part, e), {==})}, +p2 => (+ls6 = {[Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}, t2] : List<&2, Nt.Wd>}; chained.step(x, h, k, vs, i, p2, Chain(x, 1n+p2, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c), Chain(x, p2, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2), Equal.trans(Nt.Res, Chain(x, 1n+p2, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c), Nt.Ins.run(1n+p2, Rt.Go(Rt.Rt.chain(), [Rt.L(0n), Rt.L(4n), Rt.L(2n), Rt.L(5n)]), ls6, Ss.Here.state(c2), Ss.Fix.fs(x)), Chain(x, p2, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2), chain.next(x, 1n+p2, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c, v, t2, c2, some, part, e), Sr.run.jump(p2, Nt.Fn.rt{Rt.Rt.chain()}, [Rt.L(0n), Rt.L(4n), Rt.L(2n), Rt.L(5n)], ls6, Ss.Here.state(c2), Ss.Fix.fs(x), [Nt.Wd.adr{j}, Nt.Wd.num{i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2], {\{Ss.Here: _ => _ => _ => _ => _ => {==}; \{}} : @c3: Ss.Here -> {Nt.State.exps(Ss.Here.state(c3), [Rt.L(0n), Rt.L(4n), Rt.L(2n), Rt.L(5n)], [Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}, t2]) == Some{[Nt.Wd.adr{j}, Nt.Wd.num{i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2]} : Maybe<&2, List<&2, Nt.Wd>>}}(c2))), ih(p2, c2, t2, (%Equal.sym(Fl.Val, Drop(i, vs), Fl.Val.con{u, Drop(1n+i, vs)}, dr) : Rl.Linked(x, Cells(i), h, c2, Fl.Val.chain(_), t2); ln : Rl.Linked(x, Cells(i), h, c2, Fl.Val.chain(Drop(i, vs)), t2))))))

# LAW: with i fields left, Rt.chain makes the pairs of the label and of all fields, in i steps
def chain.run(i: Nat, +n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})),
  +few: Gc.Le(Fl.Val.length(vs), 15n), +hw: Ss.Here.holds(h, Gc.Tree.cell{Nt.Cell.ctor{k, m0}, d, Re.Val.tree(vs, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}), +le: Gc.Le(i, Fl.Val.length(vs)), +t: Nt.Wd, +c: Ss.Here, +ln: Rl.Linked(x, Cells(i), h, c, Fl.Val.chain(Drop(i, vs)), t)) ->
  Chained(x, h, k, vs, i, n, Chain(x, n, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  match i:
    case 0n:
      {\{Tuple: +t22 => \{Tuple: +c23 => \{Tuple: e4 => ln3 => Inr{(t22, (c23, ((+w = {Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj} : Nt.Wd}; +ls = {[Nt.Wd.adr{j}, Nt.Wd.num{0n}, w, t] : List<&2, Nt.Wd>}; Equal.trans(Nt.Res, Chain(x, n, j, 0n, w, t, c), Nt.Ins.run(n, Chain.last(), ls, Ss.Here.state(c), Ss.Fix.fs(x)), Nt.Res.ret{t22, Ss.Here.state(c23)}, chain.test(x, n, j, 0n, True{}, w, t, c, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Chain.last(), ls, Ss.Here.state(c), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.ret{Rt.L(4n)}, Nt.Wds.snoc(ls, t22), Ss.Here.state(c23), Ss.Fix.fs(x)), Nt.Res.ret{t22, Ss.Here.state(c23)}, Sr.run.cell(n, Nt.Cell.pair{Bk.Quan.Q1{}}, [Rt.Op1(Nt.Op.label{}, Rt.L(2n)), Rt.L(3n)], Nt.Ins.ret{Rt.L(4n)}, ls, Ss.Here.state(c), Ss.Fix.fs(x), [Nt.Wd.lab{k}, t], t22, Ss.Here.state(c23), Rk.exps.two(c, Rt.Op1(Nt.Op.label{}, Rt.L(2n)), Rt.L(3n), ls, Nt.Wd.lab{k}, t, Rk.exp.op(c, Nt.Op.label{}, Rt.L(2n), Sl.Exp.any(), ls, w, Nt.Wd.none{}, Some{Nt.Wd.lab{k}}, Rk.exp.loc(c, 2n, ls, w, {==}), Rk.exp.imm(c, Nt.Wd.none{}, ls), {==}), Rk.exp.loc(c, 3n, ls, t, {==})), e4), Sr.run.ret(n, Rt.L(4n), Nt.Wds.snoc(ls, t22), Ss.Here.state(c23), Ss.Fix.fs(x), t22, Rk.exp.loc(c23, 4n, Nt.Wds.snoc(ls, t22), t22, {==}))))), ln3)))}; \{}}; \{}}; \{}} : @made2: Rl.Link.made(x, 0n, h, c, Fl.Val.lab{k}, Fl.Val.chain(vs), Nt.Wd.lab{k}, t) -> Chained(x, h, k, vs, 0n, n, Chain(x, n, j, 0n, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c))}(Rl.link.step(x, fine, 0n, h, live0, room, c, Fl.Val.lab{k}, Fl.Val.chain(vs), Nt.Wd.lab{k}, t, ln, lab.old(h, c, k), {==}, {==}, Sg.chain.term(vs), Sg.chain.good(vs, good)))
    case 1n+(+p):
      {\{Tuple: +u => \{Tuple: at => \{Tuple: dr => \{Tuple: tu => gu => {\{Tuple: +v => \{Tuple: e => \{Tuple: hv => fits => (+ls5 = {[Nt.Wd.adr{j}, Nt.Wd.num{1n+p}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{p}] : List<&2, Nt.Wd>}; chain.made(n, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, few, hw, p, K.le.trans(1n+p, Fl.Val.length(vs), 15n, le, few), t, c, v, u, dr, (+sum = Rk.exp.op(c, Nt.Op.plus{}, Rt.L(0n), Rt.L(4n), ls5, Nt.Wd.adr{j}, Nt.Wd.num{p}, Some{Nt.Wd.adr{Nat.add(p, j)}}, Rk.exp.loc(c, 0n, ls5, Nt.Wd.adr{j}, {==}), Rk.exp.loc(c, 4n, ls5, Nt.Wd.num{p}, {==}), O.plus(j, p, fits)); {\{Ss.Here: +m => +r => +g0 => _ => _ => g3 => e2 => (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(Hp.State.of(m, r, g0), Rt.Plus(Rt.L(0n), Rt.L(4n)), ls5), Some{Nt.Wd.adr{Nat.add(p, j)}}, g3) : {Nt.Exp.load.run(m, Hp.Eng.pages(g0), _, 0n) == Some{v} : Maybe<&2, Nt.Wd>}; e2); \{}} : @c22: Ss.Here -> @g3: {Nt.State.exp(Ss.Here.state(c22), Rt.Plus(Rt.L(0n), Rt.L(4n)), ls5) == Some{Nt.Wd.adr{Nat.add(p, j)}} : Maybe<&2, Nt.Wd>} -> @e2: {Nt.State.exp(Ss.Here.state(c22), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}}, p}, ls5) == Some{v} : Maybe<&2, Nt.Wd>} -> {Nt.State.exp(Ss.Here.state(c22), Nt.Exp.load{Rt.Plus(Rt.L(0n), Rt.L(4n)), 0n}, ls5) == Some{v} : Maybe<&2, Nt.Wd>}}(c, sum, {\{Ss.Here: _ => _ => _ => _ => _ => e3 => e3; \{}} : @c3: Ss.Here -> @e3: {Nt.State.exp(Ss.Here.state(c3), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}}, p}, Nil{}) == Some{v} : Maybe<&2, Nt.Wd>} -> {Nt.State.exp(Ss.Here.state(c3), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}}, p}, ls5) == Some{v} : Maybe<&2, Nt.Wd>}}(c, e))), Rl.link.step(x, fine, Cells(p), h, live0, room, c, u, Fl.Val.chain(Drop(1n+p, vs)), v, t, ln, hv, tu, gu, Sg.chain.term(Drop(1n+p, vs)), Sg.chain.good(Drop(1n+p, vs), drop.good(1n+p, vs, good))), +p2 => +c2 => +t2 => +ln2 => chain.run(p, p2, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, few, hw, K.le.trans(p, 1n+p, Fl.Val.length(vs), K.le.succ(p, p, K.le.refl(p)), le), t2, c2, ln2))); \{}}; \{}}; \{}} : @l2: Loaded(h, c, Nt.Cell.ctor{k, m0}, d, j, uj, p, u) -> Chained(x, h, k, vs, 1n+p, n, Chain(x, n, j, 1n+p, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c))}(field.load(x, fine, 2n+Cells(p), h, live0, room, c, Fl.Val.chain(Drop(1n+p, vs)), t, ln, Nt.Cell.ctor{k, m0}, d, j, uj, Re.Val.tree(vs, True{}), hw, p, u, Sm.tree.at(vs, p, u, at))); \{}}; \{}}; \{}}; \{}} : @f2: Field.is(vs, p) -> Chained(x, h, k, vs, 1n+p, n, Chain(x, n, j, 1n+p, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c))}(field.is(vs, p, good, K.le.lt(p, Fl.Val.length(vs), le)))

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

def label.pair(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Nat, +need: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +c: Ss.Here, +k: List<&2, Word(8n)>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +e: Nt.Exp, +f: Nt.Exp, +i: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.Wd,
  g1: {Nt.State.exp(Ss.Here.state(c), e, ls) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(c), f, ls) == Some{t} : Maybe<&2, Nt.Wd>}, get: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>},
  +ln: Rl.Linked(x, 2n+need, h, c, Fl.Val.chain(vs), t)) -> Chained(x, h, k, vs, b, n, Nt.Ins.run(n, Rt.Two(e, f, Nt.Ins.ret{Nt.Exp.loc{i}}), ls, Ss.Here.state(c), Ss.Fix.fs(x))):
  {\{Tuple: +t2 => \{Tuple: +c2 => \{Tuple: m => ln2 => Inr{(t2, (c2, (Equal.trans(Nt.Res, Nt.Ins.run(n, Rt.Two(e, f, Nt.Ins.ret{Nt.Exp.loc{i}}), ls, Ss.Here.state(c), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.ret{Nt.Exp.loc{i}}, Nt.Wds.snoc(ls, t2), Ss.Here.state(c2), Ss.Fix.fs(x)), Nt.Res.ret{t2, Ss.Here.state(c2)}, two.run(x, n, e, f, Nt.Ins.ret{Nt.Exp.loc{i}}, ls, c, Nt.Wd.lab{k}, t, t2, c2, g1, g2, m), Sr.run.ret(n, Nt.Exp.loc{i}, Nt.Wds.snoc(ls, t2), Ss.Here.state(c2), Ss.Fix.fs(x), t2, Rk.exp.loc(c2, i, Nt.Wds.snoc(ls, t2), t2, get(t2)))), linked.less(need, 0n, K.le.of_zero(need), x, h, c2, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, Fl.Val.chain(vs)}, t2, ln2))))}; \{}}; \{}}; \{}} : @made2: Rl.Link.made(x, need, h, c, Fl.Val.lab{k}, Fl.Val.chain(vs), Nt.Wd.lab{k}, t) -> Chained(x, h, k, vs, b, n, Nt.Ins.run(n, Rt.Two(e, f, Nt.Ins.ret{Nt.Exp.loc{i}}), ls, Ss.Here.state(c), Ss.Fix.fs(x)))}(Rl.link.step(x, fine, need, h, live0, room, c, Fl.Val.lab{k}, Fl.Val.chain(vs), Nt.Wd.lab{k}, t, ln, lab.old(h, c, k), {==}, {==}, Sg.chain.term(vs), Sg.chain.good(vs, good)))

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

def Split(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here) -> Nt.Res:
  Ss.Helper.run(x, n, Sl.Rt.split(), [w], h)

def split.start(+x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here) -> {Split(x, n, w, h) == Nt.Ins.run(n, Split.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}:
  Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.split()}, 1n, Split.code(), [w], Ss.Here.state(h), Ss.Fix.fs(x), {\{Ss.Fix: _ => _ => _ => _ => _ => {==}; \{}} : @x2: Ss.Fix -> {Nt.Fun.find(Ss.Fix.fs(x2), Nt.Fn.rt{Sl.Rt.split()}) == Some{Nt.Fun{Nt.Fn.rt{Sl.Rt.split()}, 1n, Split.code()}} : Maybe<&2, Nt.Fun>}}(x), {==})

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

def one.pairs(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, +u: Fl.Val, +v: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), g: {Nt.State.exp(Ss.Here.state(h), e, [w]) == Some{v} : Maybe<&2, Nt.Wd>},
  +hv: Ss.Here.holds(h, Re.Tree.of(u), v)) -> Chained(x, h, k, Fl.Val.con{u, Fl.Val.nil{}}, b, n, Nt.Ins.run(n, One.code(k, e), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  {\{Tuple: +t1 => \{Tuple: +c1 => \{Tuple: e1 => ln1 => (+i = Rt.Two(Rt.Lab(k), Rt.L(1n), Nt.Ins.ret{Rt.L(2n)}); chained.eq(x, h, k, Fl.Val.con{u, Fl.Val.nil{}}, b, n, Nt.Ins.run(n, One.code(k, e), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, i, [w, t1], Ss.Here.state(c1), Ss.Fix.fs(x)), two.run(x, n, e, Unit.exp(), i, [w], h, v, Nt.Wd.lab{Unit.name()}, t1, c1, g, Rk.exp.imm(h, Nt.Wd.lab{Unit.name()}, [w]), e1), label.pair(x, fine, n, b, 28n, h, live0, room, c1, k, Fl.Val.con{u, Fl.Val.nil{}}, good, Rt.Lab(k), Rt.L(1n), 2n, [w, t1], t1, Rk.exp.imm(c1, Nt.Wd.lab{k}, [w, t1]), Rk.exp.loc(c1, 1n, [w, t1], t1, {==}), +t => {==}, ln1))); \{}}; \{}}; \{}} : @made2: Rl.Link.made(x, 30n, h, h, u, Fl.Val.lab{Unit.name()}, v, Nt.Wd.lab{Unit.name()}) -> Chained(x, h, k, Fl.Val.con{u, Fl.Val.nil{}}, b, n, Nt.Ins.run(n, One.code(k, e), [w], Ss.Here.state(h), Ss.Fix.fs(x)))}(Rl.link.step(x, fine, 30n, h, live0, room, h, u, Fl.Val.lab{Unit.name()}, v, Nt.Wd.lab{Unit.name()}, Rl.link.none(x, h, live0), old.self(h, Re.Tree.of(u), v, hv), Rk.field.term(u, Fl.Val.nil{}, good), Rk.field.good(u, Fl.Val.nil{}, good), {==}, {==}))

def two.pairs(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, +f: Nt.Exp, +u: Fl.Val, +u2: Fl.Val, +v: Nt.Wd, +v2: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Re.Place.fields{})), g1: @+c: Ss.Here -> @+t: Nt.Wd -> {Nt.State.exp(Ss.Here.state(c), e, [w, t]) == Some{v} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(Ss.Here.state(h), f, [w]) == Some{v2} : Maybe<&2, Nt.Wd>}, +hv: Ss.Here.holds(h, Re.Tree.of(u), v),
  +hv2: Ss.Here.holds(h, Re.Tree.of(u2), v2)) -> Chained(x, h, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, b, n, Nt.Ins.run(n, Two.code(k, e, f), [w], Ss.Here.state(h), Ss.Fix.fs(x))):
  +more = Rk.field.rest(u, Fl.Val.con{u2, Fl.Val.nil{}}, good)
  {\{Tuple: +t1 => \{Tuple: +c1 => \{Tuple: e1 => +ln1 => {\{Tuple: +t2 => \{Tuple: +c22 => \{Tuple: e2 => ln22 => chained.eq(x, h, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, b, n, Nt.Ins.run(n, Two.code(k, e, f), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}), [w, t1, t2], Ss.Here.state(c22), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Nt.Ins.run(n, Two.code(k, e, f), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two(e, Rt.L(1n), Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)})), [w, t1], Ss.Here.state(c1), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}), [w, t1, t2], Ss.Here.state(c22), Ss.Fix.fs(x)), two.run(x, n, f, Unit.exp(), Rt.Two(e, Rt.L(1n), Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)})), [w], h, v2, Nt.Wd.lab{Unit.name()}, t1, c1, g2, Rk.exp.imm(h, Nt.Wd.lab{Unit.name()}, [w]), e1), two.run(x, n, e, Rt.L(1n), Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}), [w, t1], c1, v, t1, t2, c22, g1(c1, t1), Rk.exp.loc(c1, 1n, [w, t1], t1, {==}), e2)), label.pair(x, fine, n, b, 26n, h, live0, room, c22, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, good, Rt.Lab(k), Rt.L(2n), 3n, [w, t1, t2], t2, Rk.exp.imm(c22, Nt.Wd.lab{k}, [w, t1, t2]), Rk.exp.loc(c22, 2n, [w, t1, t2], t2, {==}), +t3 => {==}, ln22)); \{}}; \{}}; \{}} : @made2: Rl.Link.made(x, 28n, h, c1, u, Fl.Val.chain(Fl.Val.con{u2, Fl.Val.nil{}}), v, t1) -> Chained(x, h, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, b, n, Nt.Ins.run(n, Two.code(k, e, f), [w], Ss.Here.state(h), Ss.Fix.fs(x)))}(Rl.link.step(x, fine, 28n, h, live0, room, c1, u, Fl.Val.chain(Fl.Val.con{u2, Fl.Val.nil{}}), v, t1, ln1, {\{Ss.Here: +m => _ => _ => +new => +old => \{Ss.Here: +mc => _ => _ => +nc => +oc => +hw2 => \{Tuple: _ => \{Tuple: \{Tuple: +keeps => _ => _ => Ah.keep(Re.Tree.of(u), m, new, old, mc, new, old, Rl.keeps.narrow(m, new, old, mc, nc, oc, keeps), v, hw2); \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Ss.Here -> @c2: Ss.Here -> @+hw2: Ss.Here.holds(h2, Re.Tree.of(u), v) -> @ln2: Rl.Linked(x, 30n, h2, c2, Fl.Val.chain(Fl.Val.con{u2, Fl.Val.nil{}}), t1) -> Rl.Old.holds(h2, c2, Re.Tree.of(u), v)}(h, c1, hv, ln1), Rk.field.term(u, Fl.Val.con{u2, Fl.Val.nil{}}, good), Rk.field.good(u, Fl.Val.con{u2, Fl.Val.nil{}}, good), Sg.chain.term(Fl.Val.con{u2, Fl.Val.nil{}}), Sg.chain.good(Fl.Val.con{u2, Fl.Val.nil{}}, Rk.field.rest(u, Fl.Val.con{u2, Fl.Val.nil{}}, good)))); \{}}; \{}}; \{}} : @made3: Rl.Link.made(x, 30n, h, h, u2, Fl.Val.lab{Unit.name()}, v2, Nt.Wd.lab{Unit.name()}) -> Chained(x, h, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, b, n, Nt.Ins.run(n, Two.code(k, e, f), [w], Ss.Here.state(h), Ss.Fix.fs(x)))}(Rl.link.step(x, fine, 30n, h, live0, room, h, u2, Fl.Val.lab{Unit.name()}, v2, Nt.Wd.lab{Unit.name()}, Rl.link.none(x, h, live0), old.self(h, Re.Tree.of(u2), v2, hv2), Rk.field.term(u2, Fl.Val.nil{}, more), Rk.field.good(u2, Fl.Val.nil{}, more), {==}, {==}))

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
      {\{Inl: \{Tuple: m => lt => Inl{(m, K.lt.le.lt(1n+p, 1n+m0, Split.steps(x), lt, K.le.trans(1n+m0, 16n, Split.steps(x), few, K.le.add(16n, Ss.Far(x)))))}; \{}}; \{Inr: +w1513 => Inr{w1513}; \{}}} : @g2: Chained(x, h, k, vs, 1n+m0, 1n+p, Split(x, 1n+p, w, h)) -> Chained(x, h, k, vs, Split.steps(x), 1n+p, Split(x, 1n+p, w, h))}(chained.step(x, h, k, vs, m0, p, Split(x, 1n+p, w, h), Chain(x, p, j, m0, w, Nt.Wd.lab{Unit.name()}, h), Equal.trans(Nt.Res, Split(x, 1n+p, w, h), Nt.Ins.run(1n+p, Split.cell(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Chain(x, p, j, m0, w, Nt.Wd.lab{Unit.name()}, h), cell.run(x, 1n+p, k, m0, d, j, uj, h), Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.chain()}, [Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(0n)}, Rt.L(0n), Unit.exp()], [w], Ss.Here.state(h), Ss.Fix.fs(x), [Nt.Wd.adr{j}, Nt.Wd.num{m0}, w, Nt.Wd.lab{Unit.name()}], (+w2 = {Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj} : Nt.Wd}; +l0 = Rk.exp.loc(h, 0n, [w2], w2, {==}); exps.four(h, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(0n)}, Rt.L(0n), Unit.exp(), [w2], Nt.Wd.adr{j}, Nt.Wd.num{m0}, w2, Nt.Wd.lab{Unit.name()}, Rk.exp.op(h, Nt.Op.adr{}, Rt.L(0n), Sl.Exp.any(), [w2], w2, Nt.Wd.none{}, Some{Nt.Wd.adr{j}}, l0, Rk.exp.imm(h, Nt.Wd.none{}, [w2]), O.adr.ptr(Nt.Cell.ctor{k, m0}, d, j, uj, Nt.Wd.none{}, fits)), Rk.exp.op(h, Nt.Op.size{}, Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(0n), [w2], v, w2, Some{Nt.Wd.num{m0}}, {\{Ss.Here: _ => _ => _ => _ => _ => e2 => e2; \{}} : @h2: Ss.Here -> @e2: {Nt.State.exp(Ss.Here.state(h2), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}}, 0n}, Nil{}) == Some{v} : Maybe<&2, Nt.Wd>} -> {Nt.State.exp(Ss.Here.state(h2), Nt.Exp.load{Rt.L(0n), 0n}, [Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}]) == Some{v} : Maybe<&2, Nt.Wd>}}(h, e), l0, O.size(Nt.Cell.ctor{k, m0}, d, j, uj, v, m0, Gz.size.ctor(k, m0, v), few.fits(m0, few))), l0, Rk.exp.imm(h, Nt.Wd.lab{Unit.name()}, [w2]))))), chain.run(m0, p, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, few, hw, K.le.refl(m0), Nt.Wd.lab{Unit.name()}, h, (%Equal.sym(Fl.Val, Drop(Fl.Val.length(vs), vs), Fl.Val.nil{}, drop.all(vs, good)) : Rl.Linked(x, Cells(Fl.Val.length(vs)), h, h, Fl.Val.chain(_), Nt.Wd.lab{Unit.name()}); linked.less(Fl.Split.room(), Cells(Fl.Val.length(vs)), cells.le(Fl.Val.length(vs), 15n, few), x, h, h, Fl.Val.lab{Unit.name()}, Nt.Wd.lab{Unit.name()}, Rl.link.none(x, h, live0))))))

# Each value
# ----------

# the field i of a word that is no cell
def field.exp(+h: Ss.Here, +j: List<&2, Word(8n)>, +i: Nat, +w: Nt.Wd, +v: Nt.Wd, l: Ss.T(Nt.Label.is(Nt.Wd.label(w), j)), c: Ss.T(Nat.is_lt(i, Nt.Wd.count(w))), e: {Nt.Wd.part(w, i) == Some{v} : Maybe<&2, Nt.Wd>}, s: {Sm.Is.cell(w) == False{} : Bool}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, Rt.L(0n), i}, [w]) == Some{v} : Maybe<&2, Nt.Wd>}:
  Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), Nt.Exp.field{j, Rt.L(0n), i}, [w]), Sm.Field.of(h, w, i), Some{v}, Sm.field.run(h, [w], Rt.L(0n), j, i, w, Rk.exp.loc(h, 0n, [w], w, {==}), l, c), Sm.part.eq(h, w, i, v, e, s))

def fields.one(+u: Fl.Val, term: Ss.T(Fl.Val.is_term(u)), good: Ss.T(Re.Val.is_good(u, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})):
  K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), term, good), {==})

def label.no(+k: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +m: Nat) -> {Nt.Test.run(Nt.Test.exact{j, 1n+m}, Nt.Wd.ctor{k}, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}:
  By.bool(Sd.Name.is_eq(k, j), b => {Some{Bool.and(b, False{})} == Some{False{}} : Maybe<&2, Bool>}, {==}, {==})

def label.exp(+h: Ss.Here, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +w: Nt.Wd, e: {k == j : List<&2, Word(8n)>}) -> {Nt.State.exp(Ss.Here.state(h), Rt.Lab(j), [w]) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(List<&2, Word(8n)>, k, j, e) : {Nt.State.exp(Ss.Here.state(h), Rt.Lab(j), [w]) == Some{Nt.Wd.lab{_}} : Maybe<&2, Nt.Wd>}
  Rk.exp.imm(h, Nt.Wd.lab{j}, [w])

def name.zero(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +e1: {Sd.Name.is_eq(k, Nt.Name.zero()) == True{} : Bool}) -> Chained(x, h, k, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, Nt.Wd.ctor{k}, h)):
  +w = {Nt.Wd.ctor{k} : Nt.Wd}
  chained.eq(x, h, k, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, w, h), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w, h, label.no(k, Nt.Name.succ(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w, h, label.no(k, Pg.Program.name.wcon(), 1n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.zero(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero(), w, h, label.no(k, Nt.Name.u32(), 0n)), if.run(x, n, True{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Split.wnil(), w, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k, Nt.Name.zero()), True{}, e1)))))),
        none.pairs(x, fine, n, Split.steps(x), h, live0, room, k, w, Rt.Lab(Nt.Name.zero()), label.exp(h, Nt.Name.zero(), k, w, Nm.name.eq(k, Nt.Name.zero(), e1))))

# w is a flat array of one element
def Is.one(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.arr{_, _, k, _}:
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
    case Nt.Wd.arr{_, _, _, _}:
      K.ft({Nt.Test.run(Nt.Test.arr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, K.some.inj(Bool, True{}, False{}, t))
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

def arr.run(+x: Ss.Fix, +n: Nat, +a: Nat, +s: Nat, +uw: Bool, +k: Nat, +h: Ss.Here) -> {Split(x, n, Arr(a, s, k, uw), h) == Nt.Ins.run(n, Sr.Pick(Is.node(k), Split.node(), Split.leaf()), [Arr(a, s, k, uw)], Ss.Here.state(h), Ss.Fix.fs(x)) : Nt.Res}:
  +w = {Nt.Wd.arr{a, s, k, uw} : Nt.Wd}
  +ls = {[w] : List<&2, Nt.Wd>}
  +l0 = Rk.exp.loc(h, 0n, ls, w, {==})
  +i0 = Nt.Ins.run(n, Split.code(), ls, Ss.Here.state(h), Ss.Fix.fs(x))
  +i1 = Nt.Ins.run(n, Split.arr(), ls, Ss.Here.state(h), Ss.Fix.fs(x))
  +i2 = Nt.Ins.run(n, Sr.Pick(Is.node(k), Split.node(), Split.leaf()), ls, Ss.Here.state(h), Ss.Fix.fs(x))
  Equal.trans(Nt.Res, Split(x, n, w, h), i0, i2, split.start(x, n, w, h), Equal.trans(Nt.Res, i0, i1, i2, if.run(x, n, True{}, Nt.Test.arr{}, Split.arr(), Split.whole(), w, h, {==}),
    Sr.run.if(n, Is.node(k), Nt.Test.exact{Sl.Name.node(), 2n}, Sl.Exp.tree(Rt.L(0n)), Sl.Exp.any(), Split.node(), Split.leaf(), ls, Ss.Here.state(h), Ss.Fix.fs(x),
      Rk.test.one(h, Nt.Test.exact{Sl.Name.node(), 2n}, Sl.Exp.tree(Rt.L(0n)), ls, Sk.Seen(Sl.Tree.leaf{}, w), Is.node(k), Sk.seen.exp(Sl.Tree.leaf{}, h, Rt.L(0n), ls, w, l0, {==}), By.nat(k, k2 => {Nt.Test.run(Nt.Test.exact{Sl.Name.node(), 2n}, Sk.Seen(Sl.Tree.leaf{}, Arr(a, s, k2, uw)), Nt.Wd.none{}) == Some{Is.node(k2)} : Maybe<&2, Bool>}, {==}, _ => {==})))))

# the pair [v, t] in the heap h
def Pair.here(+x: Ss.Fix, +h: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, k => Gc.And({Nt.State.cell(Ss.Here.state(h), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]) == Nt.Made{w, Ss.Here.state(k)} : Nt.Made},
    Gc.And(Ss.Here.live(x, k), Gc.And(Ss.Here.after(2n, h, k), Ss.Here.holds(k, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}), w))))))

def pair.here(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +hu: Ss.Here.holds(h, Re.Tree.of(u), v), +hr: Ss.Here.holds(h, Re.Tree.of(rest), t),
  +t1: Ss.T(Fl.Val.is_term(u)), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t2: Ss.T(Fl.Val.is_term(rest)), +g2: Ss.T(Re.Val.is_good(rest, Re.Place.value{}))) -> Pair.here(x, h, u, rest, v, t):
  {\{Tuple: +w => \{Tuple: +k => \{Tuple: st => \{Tuple: live2 => \{Tuple: after => holds => (w, (k, (st, (live2, (after, (%Rl.pair.tree(u, rest, v, t, Rl.data.of(h, u, v, hu, t1, g1), Rl.data.of(h, rest, t, hr, t2, g2)) : Ss.Here.holds(k, _, w); holds)))))); \{}}; \{}}; \{}}; \{}}; \{}} : @m2: Sh.Made.here(x, h, Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest))) -> Pair.here(x, h, u, rest, v, t)}(Sh.cell(x, fine, h, live, Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)), Rk.all.two(h, Re.Tree.of(u), Re.Tree.of(rest), v, t, hu, hr), {==}, room))

def One.of(+u: Fl.Val) -> Fl.Val:
  Fl.Val.con{u, Fl.Val.nil{}}

def lab.holds(+h: Ss.Here, +k: List<&2, Word(8n)>) -> Ss.Here.holds(h, Re.Tree.of(Fl.Val.lab{k}), Nt.Wd.lab{k}):
  Sp.flat.holds(Fl.Val.lab{k}, h, {==})

# what comes after the call of Rt.leaf, which gives r
def Leaf.then(+x: Ss.Fix, +p: Nat, +w: Nt.Wd, r: Nt.Res) -> Nt.Res:
  Nt.Res.then(r, v => s2 => Nt.Ins.run(1n+p, Leaf.rest(), Nt.Wds.snoc([w], v), s2, Ss.Fix.fs(x)))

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

def flat.says(k: Nat, +a: Nat, +s: Nat, +uw: Bool, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +k0: List<&2, Word(8n)>, +us: Fl.Val, +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +d: Bool, +ds: List<&2, A.Blk>, +dir: Ah.Dir.of(Sy.Here.mem(h), ds), +r: Fields.arr(ds, a, s, k, k0, us, d), rr: Roomy(h, Arr(a, s, k, uw))) ->
  Halved(x, h, k0, us, Arr(a, s, k, uw), n, Split(x, n, Arr(a, s, k, uw), h)):
  match k rr:
    case 0n Inl{no}:
      K.ft(Halved(x, h, k0, us, Arr(a, s, 0n, uw), n, Split(x, n, Arr(a, s, 0n, uw), h)), no)
    case 0n Inr{+full}:
      +t = {Nt.Cell.ctor{k0, Fl.Val.length(us)} : Nt.Cell}
      +e = Ah.arr.kind(ds, a, s, 0n, t, d, Re.Val.tree(us, True{}), r)
      Inr{({==}, {\{Tuple: +u => e0 => (+e4 = {e0 : {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}}; +one = {Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}; +g2 = {(%e4 : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good) : Ss.T(Re.Val.is_good(one, Re.Place.fields{}))}; +r1 = {(%e4 : Fields.arr(ds, a, s, 0n, k0, _, d); r) : Fields.arr(ds, a, s, 0n, k0, one, d)}; +r2 = {(%Equal.cong(Nt.Cell, List<&2, Word(8n)>, y => Cell.label(y), t, Ah.Cell.flat(0n), e) : Fields.arr(ds, a, s, 0n, _, one, d); r1) : Fields.arr(ds, a, s, 0n, Sl.Name.leaf(), one, d)}; %Equal.sym(Fl.Val, us, one, e4) : Ended(x, h, k0, _, n, Split(x, n, Arr(a, s, 0n, uw), h)); %Equal.sym(List<&2, Word(8n)>, k0, Sl.Name.leaf(), Equal.cong(Nt.Cell, List<&2, Word(8n)>, y => Cell.label(y), t, Ah.Cell.flat(0n), e)) : Ended(x, h, _, one, n, Split(x, n, Arr(a, s, 0n, uw), h)); +dir2 = {(%mem.same(h) : Ah.Dir.of(_, ds); dir) : Ah.Dir.of(Sf.Here.mem(h), ds)}; By.nat(n, n2 => Ended(x, h, Sl.Name.leaf(), One.of(u), n2, Split(x, n2, Arr(a, s, 0n, uw), h)), Inl{(arr.run(x, 0n, a, s, uw, 0n, h), {==})}, +p2 => (+w = {Nt.Wd.arr{a, s, 0n, uw} : Nt.Wd}; +r3 = Ss.Helper.run(x, p2, Sl.Rt.leaf(), [w], h); %Equal.sym(Nt.Res, Split(x, 1n+p2, w, h), Leaf.then(x, p2, w, r3), Equal.trans(Nt.Res, Split(x, 1n+p2, w, h), Nt.Ins.run(1n+p2, Split.leaf(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Leaf.then(x, p2, w, r3), arr.run(x, 1n+p2, a, s, uw, 0n, h), Sr.run.call(p2, Sl.Rt.leaf(), [Rt.L(0n)], Leaf.rest(), [w], Ss.Here.state(h), Ss.Fix.fs(x), [w], r3, Rk.exps.con(h, Rt.L(0n), Nil{}, [w], w, Nil{}, Rk.exp.loc(h, 0n, [w], w, {==}), Rk.exps.nil(h, [w])), {==}))) : Ended(x, h, Sl.Name.leaf(), One.of(u), 1n+p2, _); {\{Inl: \{Tuple: e3 => lt => (%Equal.sym(Nt.Res, r3, Nt.Res.more{}, e3) : Ended(x, h, Sl.Name.leaf(), One.of(u), 1n+p2, Leaf.then(x, p2, w, _)); Inl{({==}, K.lt.le.lt(1n+p2, 1n+Nd.Leaf.steps(x), Split.steps(x), lt, Y.le.right(12n, 16n, Ss.Far(x), {==})))}); \{}}; \{Inr: \{Tuple: +v => \{Tuple: +k3 => \{Tuple: e3 => \{Tuple: +live => \{Tuple: +after => hv => (%Equal.sym(Nt.Res, r3, Nt.Res.ret{v, Ss.Here.state(k3)}, e3) : Ended(x, h, Sl.Name.leaf(), One.of(u), 1n+p2, Leaf.then(x, p2, w, _)); Inr{{\{Tuple: +t1 => \{Tuple: +k1 => \{Tuple: +e1 => \{Tuple: +live1 => \{Tuple: +a1 => holds1 => {\{Tuple: +t2 => \{Tuple: +k2 => \{Tuple: +e2 => \{Tuple: live2 => \{Tuple: +a2 => holds2 => (t2, (k2, (Equal.trans(Nt.Res, Nt.Ins.run(1n+p2, Leaf.rest(), [w, v], Ss.Here.state(k3), Ss.Fix.fs(x)), Nt.Ins.run(1n+p2, Leaf.last(), [w, v, t1], Ss.Here.state(k1), Ss.Fix.fs(x)), Nt.Res.ret{t2, Ss.Here.state(k2)}, two.run(x, 1n+p2, Rt.L(1n), Unit.exp(), Leaf.last(), [w, v], k3, v, Nt.Wd.lab{Unit.name()}, t1, k1, Rk.exp.loc(k3, 1n, [w, v], v, {==}), Rk.exp.imm(k3, Nt.Wd.lab{Unit.name()}, [w, v]), e1), Equal.trans(Nt.Res, Nt.Ins.run(1n+p2, Leaf.last(), [w, v, t1], Ss.Here.state(k1), Ss.Fix.fs(x)), Nt.Ins.run(1n+p2, Nt.Ins.ret{Rt.L(3n)}, [w, v, t1, t2], Ss.Here.state(k2), Ss.Fix.fs(x)), Nt.Res.ret{t2, Ss.Here.state(k2)}, two.run(x, 1n+p2, Rt.Lab(Sl.Name.leaf()), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}, [w, v, t1], k1, Nt.Wd.lab{Sl.Name.leaf()}, t1, t2, k2, Rk.exp.imm(k1, Nt.Wd.lab{Sl.Name.leaf()}, [w, v, t1]), Rk.exp.loc(k1, 2n, [w, v, t1], t1, {==}), e2), Sr.run.ret(1n+p2, Rt.L(3n), [w, v, t1, t2], Ss.Here.state(k2), Ss.Fix.fs(x), t2, Rk.exp.loc(k2, 3n, [w, v, t1, t2], t2, {==})))), (live2, (Rk.after.join(12n, 20n, h, k2, k2, Rk.after.join(10n, 2n, h, k1, k2, Rk.after.join(8n, 2n, h, k3, k1, after, a1), a2), Rk.after.up(20n, k2, k2, Sh.after.refl(k2))), holds2))))); \{}}; \{}}; \{}}; \{}}; \{}} : @two2: Pair.here(x, k1, Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.chain(One.of(u)), Nt.Wd.lab{Sl.Name.leaf()}, t1) -> Ss.Gives(x, Fl.Split.room(), h, Re.Tree.of(Paired(Sl.Name.leaf(), One.of(u))), Nt.Ins.run(1n+p2, Leaf.rest(), [w, v], Ss.Here.state(k3), Ss.Fix.fs(x)))}(pair.here(x, fine, k1, live1, Sh.room.less(k1, 2n, 20n, Sh.room.after(2n, k3, k1, a1, 22n, Sh.room.after(8n, h, k3, after, 24n, full))), Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.chain(One.of(u)), Nt.Wd.lab{Sl.Name.leaf()}, t1, lab.holds(k1, Sl.Name.leaf()), holds1, {==}, {==}, Sg.chain.term(One.of(u)), Sg.chain.good(One.of(u), g2))); \{}}; \{}}; \{}}; \{}}; \{}} : @one2: Pair.here(x, k3, u, Fl.Val.lab{Unit.name()}, v, Nt.Wd.lab{Unit.name()}) -> Ss.Gives(x, Fl.Split.room(), h, Re.Tree.of(Paired(Sl.Name.leaf(), One.of(u))), Nt.Ins.run(1n+p2, Leaf.rest(), [w, v], Ss.Here.state(k3), Ss.Fix.fs(x)))}(pair.here(x, fine, k3, live, Sh.room.less(k3, 2n, 22n, Sh.room.after(8n, h, k3, after, 24n, full)), u, Fl.Val.lab{Unit.name()}, v, Nt.Wd.lab{Unit.name()}, hv, lab.holds(k3, Unit.name()), Rk.field.term(u, Fl.Val.nil{}, g2), Rk.field.good(u, Fl.Val.nil{}, g2), {==}, {==}))}); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @s2: Nd.Taken(x, h, Re.Tree.of(u), p2, r3) -> Ended(x, h, Sl.Name.leaf(), One.of(u), 1n+p2, Leaf.then(x, p2, w, r3))}(Nd.leaf(x, fine, h, live0, Sh.room.less(h, 8n, 24n, full), d, Re.Tree.of(u), Nt.Wd.arr{a, s, 0n, uw}, (ds, (a, (s, (0n, (uw, ({==}, (dir2, r2))))))), p2))))); \{}} : @f2: Hp.Ex(Fl.Val, u2 => {us == Fl.Val.con{u2, Fl.Val.nil{}} : Fl.Val}) -> Ended(x, h, k0, us, n, Split(x, n, Arr(a, s, 0n, uw), h))}(Op.one.field(us, good, Equal.cong(Nt.Cell, Nat, y => Cell.count(y), t, Ah.Cell.flat(0n), e))))}
    case 1n+(+p) _:
      +t = {Nt.Cell.ctor{k0, Fl.Val.length(us)} : Nt.Cell}
      +e = Ah.arr.kind(ds, a, s, 1n+p, t, d, Re.Val.tree(us, True{}), r)
      Inl{{\{Tuple: +u3 => \{Tuple: +u22 => e02 => (+e5 = {e02 : {us == Fl.Val.con{u3, Fl.Val.con{u22, Fl.Val.nil{}}} : Fl.Val}}; +two = {Fl.Val.con{u3, Fl.Val.con{u22, Fl.Val.nil{}}} : Fl.Val}; +zs = Re.Val.tree(two, True{}); +w3 = {Nt.Wd.arr{a, s, 1n+p, uw} : Nt.Wd}; +g22 = {(%e5 : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good) : Ss.T(Re.Val.is_good(two, Re.Place.fields{}))}; +r12 = {(%e5 : Fields.arr(ds, a, s, 1n+p, k0, _, d); r) : Fields.arr(ds, a, s, 1n+p, k0, two, d)}; +r22 = {(%Equal.cong(Nt.Cell, List<&2, Word(8n)>, y => Cell.label(y), t, Ah.Cell.flat(1n+p), e) : Fields.arr(ds, a, s, 1n+p, _, two, d); r12) : Fields.arr(ds, a, s, 1n+p, Sl.Name.node(), two, d)}; +fl = {(ds, (a, (s, (1n+p, (uw, ({==}, (dir, r22))))))) : Ah.Flat(Gc.Tree.cell{Sy.Node(), d, zs}, Sy.Here.mem(h), w3)}; %Equal.sym(Fl.Val, us, two, e5) : Chained(x, h, k0, _, Split.steps(x), n, Split(x, n, Arr(a, s, 1n+p, uw), h)); %Equal.sym(List<&2, Word(8n)>, k0, Sl.Name.node(), Equal.cong(Nt.Cell, List<&2, Word(8n)>, y => Cell.label(y), t, Ah.Cell.flat(1n+p), e)) : Chained(x, h, _, two, Split.steps(x), n, Split(x, n, Arr(a, s, 1n+p, uw), h)); {\{Tuple: +v3 => \{Tuple: +e12 => +h1 => \{Tuple: +v2 => \{Tuple: +e22 => +h2 => (+w2 = {Nt.Wd.arr{a, s, 1n+p, uw} : Nt.Wd}; +none = {Nt.Wd.none{} : Nt.Wd}; chained.eq(x, h, Sl.Name.node(), Fl.Val.con{u3, Fl.Val.con{u22, Fl.Val.nil{}}}, Split.steps(x), n, Split(x, n, w2, h), Nt.Ins.run(n, Split.node(), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), arr.run(x, n, a, s, uw, 1n+p, h), two.pairs(x, fine, n, Split.steps(x), h, live0, room, Sl.Name.node(), w2, Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n)), u3, u22, v3, v2, g22, +c => +t3 => Rk.exp.op(c, Nt.Op.left{}, Rt.L(0n), Sl.Exp.any(), [w2, t3], w2, none, Some{v3}, Rk.exp.loc(c, 0n, [w2, t3], w2, {==}), Rk.exp.imm(c, none, [w2, t3]), e12), Rk.exp.op(h, Nt.Op.right{}, Rt.L(0n), Sl.Exp.any(), [w2], w2, none, Some{v2}, Rk.exp.loc(h, 0n, [w2], w2, {==}), Rk.exp.imm(h, none, [w2]), e22), h1, h2))); \{}}; \{}}; \{}}; \{}} : @one22: Hp.Ex(Nt.Wd, v4 => Gc.And({Nt.Op.run(Nt.Op.left{}, Arr(a, s, 1n+p, uw), Nt.Wd.none{}) == Some{v4} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u3), v4))) -> @two22: Hp.Ex(Nt.Wd, v4 => Gc.And({Nt.Op.run(Nt.Op.right{}, Arr(a, s, 1n+p, uw), Nt.Wd.none{}) == Some{v4} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, Re.Tree.of(u22), v4))) -> Chained(x, h, Sl.Name.node(), Fl.Val.con{u3, Fl.Val.con{u22, Fl.Val.nil{}}}, Split.steps(x), n, Split(x, n, Arr(a, s, 1n+p, uw), h))}(Sy.half.here(x, h, live0, True{}, w3, d, zs, Re.Tree.of(u3), fl, {==}), Sy.half.here(x, h, live0, False{}, w3, d, zs, Re.Tree.of(u22), fl, {==}))); \{}}; \{}} : @f3: Hp.Ex(Fl.Val, u4 => Hp.Ex(Fl.Val, v5 => {us == Fl.Val.con{u4, Fl.Val.con{v5, Fl.Val.nil{}}} : Fl.Val})) -> Chained(x, h, k0, us, Split.steps(x), n, Split(x, n, Arr(a, s, 1n+p, uw), h))}(Op.two.fields(us, good, Equal.cong(Nt.Cell, Nat, y => Cell.count(y), t, Ah.Cell.flat(1n+p), e)))}

# A constructor with fields
# -------------------------

def Con.open(+h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd) -> Data:
  Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, Sy.Here.mem(h), w), Hp.Ex(Nat, j => Hp.Ex(Bool, uj => {w == Nt.Wd.ptr{t, d, j, uj} : Nt.Wd})))

def con.open(h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w)) -> Con.open(h, t, d, zs, w):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      {\{Inl: +w1518 => Inl{w1518}; \{Inr: c => Inr{Sh.pointer.cell(h, t, d, zs, w, c)}; \{}}} : @o2: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, Sy.Here.mem(h), w), Sh.Here.cell(h, t, d, zs, w)) -> Con.open(h, t, d, zs, w)}(Ah.open(t, d, zs, m, new, old, w, holds))

def Con.tree(+k0: List<&2, Word(8n)>, +c0: Fl.Val, +d0: Fl.Val) -> Gc.Tree:
  Gc.Tree.cell{Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)}, Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}), Re.Val.tree(Fl.Val.con{c0, d0}, True{})}

# every value of a term but a pair
def split.value(+v: Fl.Val, +a: Sv.Ad, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +h: Ss.Here, +live0: Ss.Here.live(x, h), +room: Rl.Split.fits(x, h), +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), other: {Ss.Is.pair(v) == False{} : Bool}, +hw: Ss.Here.holds(h, Re.Tree.of(v), Sv.Val.word(v, a)), +rr: Roomy(h, Sv.Val.word(v, a))) -> Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)):
  match v:
    case Fl.Val.lab{+k0}:
      split.none(x, n, Sv.Val.word(v, a), h, Sk.known(v, a, term), Sv.test.is_ctor(v, a, Nt.Wd.none{}, {==}))
    case Fl.Val.rfl{}:
      split.none(x, n, Sv.Val.word(v, a), h, Sk.known(v, a, term), Sv.test.is_ctor(v, a, Nt.Wd.none{}, {==}))
    case Fl.Val.opq{}:
      split.none(x, n, Sv.Val.word(v, a), h, Sk.known(v, a, term), Sv.test.is_ctor(v, a, Nt.Wd.none{}, {==}))
    case Fl.Val.fun{+f0, +vs0}:
      split.none(x, n, Sv.Val.word(v, a), h, Sk.known(v, a, term), Sv.test.is_ctor(v, a, Nt.Wd.none{}, {==}))
    case Fl.Val.exp{+f0, +vs0}:
      split.none(x, n, Sv.Val.word(v, a), h, Sk.known(v, a, term), Sv.test.is_ctor(v, a, Nt.Wd.none{}, {==}))
    case Fl.Val.tup{_, _, _}:
      K.ft(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), other)
    case Fl.Val.odd{_}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), term)
    case Fl.Val.nil{}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), term)
    case Fl.Val.con{_, _}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), term)
    case Fl.Val.nat{0n}:
      Inl{(+w = {Nt.Wd.nat{0n} : Nt.Wd}; chained.eq(x, h, Nt.Name.zero(), Fl.Val.nil{}, Split.steps(x), n, Split(x, n, w, h), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w, h), Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.wcon(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.u32(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.zero(), [w], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero(), w, h, {==}), if.run(x, n, True{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Split.wnil(), w, h, {==}))))), none.pairs(x, fine, n, Split.steps(x), h, live0, room, Nt.Name.zero(), w, Rt.Lab(Nt.Name.zero()), Rk.exp.imm(h, Nt.Wd.lab{Nt.Name.zero()}, [w]))))}
    case Fl.Val.nat{1n+(+m)}:
      Inl{(+w3 = {Nt.Wd.nat{1n+m} : Nt.Wd}; chained.eq(x, h, Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{m}, Fl.Val.nil{}}, Split.steps(x), n, Split(x, n, w3, h), Nt.Ins.run(n, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), [w3], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w3, h), Nt.Ins.run(n, Split.succ(), [w3], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), [w3], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w3, h, {==}, {==}, {==}), if.run(x, n, True{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w3, h, {==})), one.pairs(x, fine, n, Split.steps(x), h, live0, room, Nt.Name.succ(), w3, Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}, Fl.Val.nat{m}, Nt.Wd.nat{m}, fields.one(Fl.Val.nat{m}, {==}, Sg.fits.less(m, 1n+m, Sg.le.one(m), good)), field.exp(h, Nt.Name.succ(), 0n, w3, Nt.Wd.nat{m}, {==}, {==}, {==}, {==}), Sp.flat.holds(Fl.Val.nat{m}, h, Sg.fits.less(m, 1n+m, Sg.le.one(m), good)))))}
    case Fl.Val.u32{U32{+u}}:
      Inl{(+w4 = {Nt.Wd.u32{u} : Nt.Wd}; chained.eq(x, h, Nt.Name.u32(), Fl.Val.con{Fl.Val.word{32n, u}, Fl.Val.nil{}}, Split.steps(x), n, Split(x, n, w4, h), Nt.Ins.run(n, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), [w4], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w4, h), Nt.Ins.run(n, Split.succ(), [w4], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), [w4], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w4, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w4], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w4], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), [w4], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w4, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.wcon(), [w4], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.u32(), [w4], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), [w4], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w4, h, {==}), if.run(x, n, True{}, Nt.Test.exact{Nt.Name.u32(), 1n}, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero(), w4, h, {==})))), one.pairs(x, fine, n, Split.steps(x), h, live0, room, Nt.Name.u32(), w4, Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}, Fl.Val.word{32n, u}, Nt.Wd.word{32n, u}, fields.one(Fl.Val.word{32n, u}, {==}, {==}), field.exp(h, Nt.Name.u32(), 0n, w4, Nt.Wd.word{32n, u}, {==}, {==}, {==}, {==}), Sp.flat.holds(Fl.Val.word{32n, u}, h, {==}))))}
    case Fl.Val.word{0n, WNil{}}:
      Inl{(+w2 = {Nt.Wd.word{0n, WNil{}} : Nt.Wd}; chained.eq(x, h, Pg.Program.name.wnil(), Fl.Val.nil{}, Split.steps(x), n, Split(x, n, w2, h), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w2, h), Nt.Ins.run(n, Split.succ(), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w2, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w2, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.wcon(), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.u32(), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w2, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.u32(), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.zero(), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero(), w2, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.zero(), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wnil(), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w2], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Split.wnil(), w2, h, {==}), if.run(x, n, True{}, Nt.Test.ctor{Pg.Program.name.wnil()}, Rt.Two.label(Pg.Program.name.wnil()), Split.other(), w2, h, {==})))))), none.pairs(x, fine, n, Split.steps(x), h, live0, room, Pg.Program.name.wnil(), w2, Rt.Lab(Pg.Program.name.wnil()), Rk.exp.imm(h, Nt.Wd.lab{Pg.Program.name.wnil()}, [w2]))))}
    case Fl.Val.word{1n+(+m), WCon{+b, +u}}:
      Inl{(+w5 = {Nt.Wd.word{1n+m, WCon{b, u}} : Nt.Wd}; chained.eq(x, h, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(b), Fl.Val.con{Fl.Val.word{m, u}, Fl.Val.nil{}}}, Split.steps(x), n, Split(x, n, w5, h), Nt.Ins.run(n, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), [w5], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w5, h), Nt.Ins.run(n, Split.succ(), [w5], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), [w5], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w5, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w5], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w5], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), [w5], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w5, h, {==}), if.run(x, n, True{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w5, h, {==}))), two.pairs(x, fine, n, Split.steps(x), h, live0, room, Pg.Program.name.wcon(), w5, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}, Fl.Val.bool(b), Fl.Val.word{m, u}, Nt.Wd.ctor{Nt.Name.bool(b)}, Nt.Wd.word{m, u}, K.and.i(Fl.Val.is_term(Fl.Val.bool(b)) && Re.Val.is_good(Fl.Val.bool(b), Re.Place.value{}), Re.Val.is_good(Fl.Val.con{Fl.Val.word{m, u}, Fl.Val.nil{}}, Re.Place.fields{}), By.bool(b, b22 => Ss.T(Re.Val.is_good(Fl.Val.bool(b22), Re.Place.value{})), {==}, {==}), fields.one(Fl.Val.word{m, u}, {==}, K.le.trans(m, 1n+m, 32n, K.le.succ(m, m, K.le.refl(m)), good))), +c => +t => Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(c), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, [w5, t]), Sm.Field.of(c, w5, 0n), Some{Nt.Wd.ctor{Nt.Name.bool(b)}}, Sm.field.run(c, [w5, t], Rt.L(0n), Pg.Program.name.wcon(), 0n, w5, Rk.exp.loc(c, 0n, [w5, t], w5, {==}), {==}, {==}), Sm.part.eq(c, w5, 0n, Nt.Wd.ctor{Nt.Name.bool(b)}, {==}, {==})), field.exp(h, Pg.Program.name.wcon(), 1n, w5, Nt.Wd.word{m, u}, {==}, {==}, {==}, {==}), By.bool(b, b23 => Ss.Here.holds(h, Re.Tree.of(Fl.Val.bool(b23)), Nt.Wd.ctor{Nt.Name.bool(b23)}), Sp.flat.holds(Fl.Val.bool(True{}), h, {==}), Sp.flat.holds(Fl.Val.bool(False{}), h, {==})), Sp.flat.holds(Fl.Val.word{m, u}, h, K.le.trans(m, 1n+m, 32n, K.le.succ(m, m, K.le.refl(m)), good)))))}
    case Fl.Val.ctor{+k0, Fl.Val.nil{}}:
      Inl{By.bool.of(Sd.Name.is_eq(k0, Nt.Name.zero()), b1 => Chained(x, h, k0, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, Nt.Wd.ctor{k0}, h)), +e1 => By.bool.of(Sd.Name.is_eq(k0, Pg.Program.name.wnil()), b2 => Chained(x, h, k0, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, Nt.Wd.ctor{k0}, h)), +e2 => name.zero(x, fine, n, h, live0, room, k0, e1), +e2 => name.zero(x, fine, n, h, live0, room, k0, e1)), +e1 => By.bool.of(Sd.Name.is_eq(k0, Pg.Program.name.wnil()), b2 => Chained(x, h, k0, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, Nt.Wd.ctor{k0}, h)), +e2 => (+w6 = {Nt.Wd.ctor{k0} : Nt.Wd}; chained.eq(x, h, k0, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, w6, h), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w6, h), Nt.Ins.run(n, Split.succ(), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w6, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w6, h, label.no(k0, Nt.Name.succ(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.wcon(), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.u32(), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w6, h, label.no(k0, Pg.Program.name.wcon(), 1n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.u32(), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.zero(), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero(), w6, h, label.no(k0, Nt.Name.u32(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.zero(), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wnil(), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w6], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Split.wnil(), w6, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Nt.Name.zero()), False{}, e1)), if.run(x, n, True{}, Nt.Test.ctor{Pg.Program.name.wnil()}, Rt.Two.label(Pg.Program.name.wnil()), Split.other(), w6, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k0, Pg.Program.name.wnil()), True{}, e2))))))), none.pairs(x, fine, n, Split.steps(x), h, live0, room, k0, w6, Rt.Lab(Pg.Program.name.wnil()), label.exp(h, Pg.Program.name.wnil(), k0, w6, Nm.name.eq(k0, Pg.Program.name.wnil(), e2))))), +e2 => (+w7 = {Nt.Wd.ctor{k0} : Nt.Wd}; chained.eq(x, h, k0, Fl.Val.nil{}, Split.steps(x), n, Split(x, n, w7, h), Nt.Ins.run(n, Split.other(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, Split(x, n, w7, h), Nt.Ins.run(n, Split.succ(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.other(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), split.word(x, n, w7, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.succ(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wcon(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.other(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Split.wcon(), w7, h, label.no(k0, Nt.Name.succ(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.wcon(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.u32(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.other(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Split.u32(), w7, h, label.no(k0, Pg.Program.name.wcon(), 1n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.u32(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.zero(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.other(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Split.zero(), w7, h, label.no(k0, Nt.Name.u32(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Split.zero(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.wnil(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), Nt.Ins.run(n, Split.other(), [w7], Ss.Here.state(h), Ss.Fix.fs(x)), if.run(x, n, False{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Split.wnil(), w7, h, Equal.cong(Bool, Maybe<&2, Bool>, o2 => Some{o2}, Sd.Name.is_eq(k0, Nt.Name.zero()), False{}, e1)), if.run(x, n, False{}, Nt.Test.ctor{Pg.Program.name.wnil()}, Rt.Two.label(Pg.Program.name.wnil()), Split.other(), w7, h, Equal.cong(Bool, Maybe<&2, Bool>, o2 => Some{o2}, Sd.Name.is_eq(k0, Pg.Program.name.wnil()), False{}, e2))))))), none.pairs(x, fine, n, Split.steps(x), h, live0, room, k0, w7, Rt.Op1(Nt.Op.label{}, Rt.L(0n)), Rk.exp.op(h, Nt.Op.label{}, Rt.L(0n), Sl.Exp.any(), [w7], w7, Nt.Wd.none{}, Some{Nt.Wd.lab{k0}}, Rk.exp.loc(h, 0n, [w7], w7, {==}), Rk.exp.imm(h, Nt.Wd.none{}, [w7]), {==}))))))}
    case Fl.Val.ctor{+k0, Fl.Val.con{+c0, +d0}}:
      {\{Inl: \{Tuple: +ds => \{Tuple: +a2 => \{Tuple: +s => \{Tuple: +k => \{Tuple: +uw => \{Tuple: +e => \{Tuple: dir => r => (%Equal.sym(Nt.Wd, Sv.Val.word(v, a), Nt.Wd.arr{a2, s, k, uw}, e) : Halved(x, h, k0, Fl.Val.con{c0, d0}, _, n, Split(x, n, _, h)); flat.says(k, a2, s, uw, x, fine, n, h, live0, room, k0, Fl.Val.con{c0, d0}, K.and.r(Nat.is_lt(1n+Fl.Val.length(d0), 16n), Re.Val.is_good(Fl.Val.con{c0, d0}, Re.Place.fields{}), good), Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}), ds, dir, r, (%e : Roomy(h, _); rr))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Inr: \{Tuple: +j => \{Tuple: +uj => e0 => (+t2 = {Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)} : Nt.Cell}; +d = Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}); +e = {e0 : {Sv.Val.word(v, a) == Nt.Wd.ptr{t2, d, j, uj} : Nt.Wd}}; +hj = {(%e : Ss.Here.holds(h, Con.tree(k0, c0, d0), _); hw) : Ss.Here.holds(h, Con.tree(k0, c0, d0), Nt.Wd.ptr{t2, d, j, uj})}; %Equal.sym(Nt.Wd, Sv.Val.word(v, a), Nt.Wd.ptr{t2, d, j, uj}, e) : Halved(x, h, k0, Fl.Val.con{c0, d0}, _, n, Split(x, n, _, h)); Inl{cell.go(n, x, fine, h, live0, room, k0, d, j, uj, Fl.Val.con{c0, d0}, K.and.r(Nat.is_lt(1n+Fl.Val.length(d0), 16n), Re.Val.is_good(Fl.Val.con{c0, d0}, Re.Place.fields{}), good), K.lt.le(Fl.Val.length(d0), 15n, K.and.l(Nat.is_lt(1n+Fl.Val.length(d0), 16n), Re.Val.is_good(Fl.Val.con{c0, d0}, Re.Place.fields{}), good)), hj, c0, field.load(x, fine, Fl.Split.room(), h, live0, room, h, Fl.Val.lab{Unit.name()}, Nt.Wd.lab{Unit.name()}, Rl.link.none(x, h, live0), Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)}, d, j, uj, Re.Val.tree(Fl.Val.con{c0, d0}, True{}), hj, 0n, c0, {==}))}); \{}}; \{}}; \{}}} : @o3: Con.open(h, Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)}, Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}), Re.Val.tree(Fl.Val.con{c0, d0}, True{}), Sv.Val.word(v, a)) -> Halved(x, h, k0, Fl.Val.con{c0, d0}, Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h))}(con.open(h, Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)}, Fl.Val.is_data(v), Re.Val.tree(Fl.Val.con{c0, d0}, True{}), Sv.Val.word(v, a), hw))
    case Fl.Val.ctor{_, Fl.Val.lab{_}}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), good)
    case Fl.Val.ctor{_, Fl.Val.rfl{}}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), good)
    case Fl.Val.ctor{_, Fl.Val.opq{}}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), good)
    case Fl.Val.ctor{_, Fl.Val.tup{_, _, _}}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), good)
    case Fl.Val.ctor{_, Fl.Val.ctor{_, _}}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), good)
    case Fl.Val.ctor{_, Fl.Val.nat{_}}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), good)
    case Fl.Val.ctor{_, Fl.Val.u32{_}}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), good)
    case Fl.Val.ctor{_, Fl.Val.word{_, _}}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), good)
    case Fl.Val.ctor{_, Fl.Val.odd{_}}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), good)
    case Fl.Val.ctor{_, Fl.Val.fun{_, _}}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), good)
    case Fl.Val.ctor{_, Fl.Val.exp{_, _}}:
      K.ff(Says(x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, Split(x, n, Sv.Val.word(v, a), h)), good)

# The law
# -------

def two.view(v: Fl.Val, other: {Ss.Is.pair(v) == False{} : Bool}) -> {Fl.Val.two(v) == Fl.View.two(Fl.Val.view(v)) : Maybe<&2, Fl.Two>}:
  match v:
    case Fl.Val.tup{_, _, _}:
      K.ft({Fl.Val.two(v) == Fl.View.two(Fl.Val.view(v)) : Maybe<&2, Fl.Two>}, other)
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

def linked.gives(-x: Ss.Fix, -need: Nat, +h: Ss.Here, +c: Ss.Here, +v: Fl.Val, +t: Nt.Wd, -r: Nt.Res, e: {r == Nt.Res.ret{t, Ss.Here.state(c)} : Nt.Res}, ln: Rl.Linked(x, need, h, c, v, t)) -> Ss.Gives(x, Fl.Split.room(), h, Re.Tree.of(v), r):
  match h c ln:
    case Ss.Here{+m, +r2, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{live, Tuple{after, Tuple{_, Tuple{Tuple{_, ht}, _}}}}:
      (t, (c, (e, (live, (Rl.cells.after(Fl.Split.room(), h, c, after), ht)))))

def says.gives(c: Maybe<&2, Fl.View>, +x: Ss.Fix, +h: Ss.Here, +w: Nt.Wd, +n: Nat, +r: Nt.Res, s: Says(x, h, c, w, n, r)) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), Ss.Gives.maybe(x, Fl.Split.room(), h, Ss.Two.val(Fl.View.two(c)), r)):
  match c s:
    case Some{Fl.View{_, _}} Inl{Inl{Tuple{m, lt}}}:
      Inl{(m, K.lt.le.lt(n, Split.steps(x), Ss.Helper.steps(x), lt, Y.le.right(16n, 64n, Ss.Far(x), {==})))}
    case Some{Fl.View{+k, +vs}} Inl{Inr{Tuple{+t, Tuple{+c2, Tuple{e, ln}}}}}:
      Inr{linked.gives(x, 0n, h, c2, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, Fl.Val.chain(vs)}, t, r, e, ln)}
    case Some{Fl.View{_, _}} Inr{Tuple{_, Inl{Tuple{m, lt}}}}:
      Inl{(m, K.lt.le.lt(n, Split.steps(x), Ss.Helper.steps(x), lt, Y.le.right(16n, 64n, Ss.Far(x), {==})))}
    case Some{Fl.View{_, _}} Inr{Tuple{_, Inr{g}}}:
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
