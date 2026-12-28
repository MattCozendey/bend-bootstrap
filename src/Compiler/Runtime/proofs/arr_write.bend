# arrays: a new version of a flat array, without a call
# =====================================================
#
# Rt.tree.put writes an element of an array of scalars by itself when the array is the newest version
# of a whole block and the log has room. In all other cases it goes on with Rt.tree.down.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_num.bend as Gn
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_get.bend as Ag
import ./arr_push.bend as Au
import ./arr_dir.bend as Ad
import ./arr_state.bend as As
import ./arr_fill.bend as Af
import ./arr_tree.bend as At
import ./arr_num.bend as An
import ./arr_row.bend as Aw
import ./arr_ver.bend as Av
import ./arr_cell.bend as Ace
import ./arr_log.bend as Alo
import ./arr_set.bend as Ast
import ./arr_fast.bend as Aq

# Writes
# ------

def Mark(+s: Nt.State, +x: Nat, +w: Nt.Wd) -> Nt.State:
  Ao.With(s, Ao.Wrote(Nt.State.flat(s), x, w))

# the state after the writes ps
def Wr(ps: List<&2, Am.Put>, +s: Nt.State) -> Nt.State:
  match ps:
    case Nil{}:
      s
    case Con{Am.Put{+x, +w}, rest}:
      Wr(rest, Mark(s, x, w))

def mark.has(+u: Nt.State, +x: Nat, +w: Nt.Wd) -> Aw.Has(Nt.State.flat(u), [Am.Put{x, w}], Nt.State.flat(Mark(u, x, w))):
  +g = Ao.Wrote(Nt.State.flat(u), x, w)
  (Equal.cong(Nt.Wd, List<&2, Nt.Wd>, f => Nt.Flat.ws(f), Nt.State.flat(Mark(u, x, w)), g, Ao.flat.with(u, g)), Equal.cong(Nt.Wd, Nat, f => Nt.Flat.pages(f), Nt.State.flat(Mark(u, x, w)), g, Ao.flat.with(u, g)))

def wr.has(ps: List<&2, Am.Put>, +s: Nt.State) -> Aw.Has(Nt.State.flat(s), ps, Nt.State.flat(Wr(ps, s))):
  match ps:
    case Nil{}:
      ({==}, {==})
    case Con{Am.Put{+x, +w}, +rest}:
      Af.has.then(Nt.State.flat(s), Nt.State.flat(Mark(s, x, w)), Nt.State.flat(Wr(rest, Mark(s, x, w))), [Am.Put{x, w}], rest, mark.has(s, x, w), wr.has(rest, Mark(s, x, w)))

def wr.end(+ps: List<&2, Am.Put>, +s: Nt.State) -> {A.Flat.end(Nt.State.flat(s)) == A.Flat.end(Nt.State.flat(Wr(ps, s))) : Nat}:
  Equal.sym(Nat, A.Flat.end(Nt.State.flat(Wr(ps, s))), A.Flat.end(Nt.State.flat(s)), Aw.has.end(Nt.State.flat(s), Nt.State.flat(Wr(ps, s)), ps, wr.has(ps, s)))

def wr.en(+ps: List<&2, Am.Put>, +s: Nt.State, +end: Nat, en: {end == A.Flat.end(Nt.State.flat(s)) : Nat}) -> {end == A.Flat.end(Nt.State.flat(Wr(ps, s))) : Nat}:
  Equal.trans(Nat, end, A.Flat.end(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(Wr(ps, s))), en, wr.end(ps, s))

def wr.moves(ps: List<&2, Am.Put>, +s: Nt.State) -> As.Moves(s, Wr(ps, s)):
  match ps:
    case Nil{}:
      As.moves.refl(s)
    case Con{Am.Put{+x, +w}, +rest}:
      As.moves.trans(s, Mark(s, x, w), Wr(rest, Mark(s, x, w)), As.moves.with(s, Ao.Wrote(Nt.State.flat(s), x, w)), wr.moves(rest, Mark(s, x, w)))

# where the heap goes on after the write
def Next.exp() -> Nt.Exp:
  Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.N(8n))

def Next.is(+s: Nt.State, +ls: List<&2, Nt.Wd>, +hw: Nt.Wd) -> Data:
  {Nt.State.exp(s, Next.exp(), ls) == Some{hw} : Maybe<&2, Nt.Wd>}

def next.with(s: Nt.State, +f: Nt.Wd, +l1: List<&2, Nt.Wd>, +l2: List<&2, Nt.Wd>, +hw: Nt.Wd, h: Next.is(s, l1, hw)) -> Next.is(Ao.With(s, f), l2, hw):
  match s:
    case Nt.State{_, _, _, _, _}:
      h

def next.wr(ps: List<&2, Am.Put>, +s: Nt.State, +ls: List<&2, Nt.Wd>, +hw: Nt.Wd, h: Next.is(s, ls, hw)) -> Next.is(Wr(ps, s), ls, hw):
  match ps:
    case Nil{}:
      h
    case Con{Am.Put{+x, +w}, +rest}:
      next.wr(rest, Mark(s, x, w), ls, hw, next.with(s, Ao.Wrote(Nt.State.flat(s), x, w), ls, ls, hw, h))

def next.ls(s: Nt.State, +l1: List<&2, Nt.Wd>, +l2: List<&2, Nt.Wd>, +hw: Nt.Wd, h: Next.is(s, l1, hw)) -> Next.is(s, l2, hw):
  match s:
    case Nt.State{_, _, _, _, _}:
      h

# The code
# --------

def Old.code() -> Nt.Ins:
  Rt.Go(Rt.Rt.tree.down(), [Rt.L(0n), Sl.Exp.count(Rt.L(0n)), Rt.L(3n), Rt.L(2n), Rt.W(Nt.Wd.nil{})])

def Write.code() -> Nt.Ins:
  Rt.Tree.write(Rt.L(0n), Rt.L(3n), Rt.L(2n), 4n, Old.code())

def B() -> Nt.Exp:
  Rt.Shape.block(Rt.L(5n))

def C(+n: Nat) -> Nt.Exp:
  Rt.Plus(Rt.Adr(0n, Rt.L(8n)), Rt.N(n))

def Q(+n: Nat) -> Nt.Exp:
  Rt.Plus(Rt.L(13n), Rt.N(n))

def More() -> Nt.Exp:
  Rt.Add(Rt.L(10n), Rt.N(4n))

def I() -> Nt.Exp:
  Sl.Exp.num(Rt.L(3n))

def End.code() -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Next.exp(), Nt.Ins.ret{Nt.Exp.op{Nt.Op.arr{}, Rt.L(13n), Rt.L(7n)}}}

def Puts.code() -> Nt.Ins:
  Rt.Put(Rt.L(13n), Rt.L(5n), Rt.Put(Q(1n), Rt.Num(Rt.L(4n)), Rt.Put(Q(2n), I(), Rt.Put(Q(3n), Rt.L(12n), Rt.Put(C(2n), More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code())))))))

# the address of the new entry of the log, once
def Lets.code() -> Nt.Ins:
  Nt.Ins.let{Rt.Adr(0n, Rt.L(10n)), Puts.code()}

def El.code() -> Nt.Ins:
  Nt.Ins.let{Rt.Plus(Rt.Plus(B(), Rt.N(3n)), I()), Rt.Get(Rt.L(11n), Lets.code())}

def Log.code() -> Nt.Ins:
  Rt.Get(C(1n), Rt.Get(C(2n), Rt.Lt(Rt.Add(Rt.L(8n), Rt.L(9n)), More(), Old.code(), El.code())))

def Chunk.code() -> Nt.Ins:
  Rt.Get(Rt.A(5n), Rt.Eq(Rt.L(8n), Rt.N(0n), Old.code(), Log.code()))

def Whole.code() -> Nt.Ins:
  Rt.Get(Rt.Plus(B(), Rt.N(1n)), Rt.Eq(Rt.Block.count(Rt.L(0n)), Rt.L(7n), Chunk.code(), Old.code()))

def Row.code() -> Nt.Ins:
  Rt.If1(Nt.Test.data{}, Rt.L(5n), Old.code(), Whole.code())

def Top.code() -> Nt.Ins:
  Rt.Eq(Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Row.code(), Old.code())

# What the code gives
# -------------------

# the word of the size of the flat array w
def Cnt(w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.arr{_, _, k, uw1728}:
      Nt.Number.wd(Nt.Number.u32{U32.from_nat(Nt.Flat.size(k))})
    case _:
      Nt.Wd.none{}

def Counts(+w: Nt.Wd) -> Data:
  {Nt.Op.run(Nt.Op.count{}, w, Nt.Wd.none{}) == Some{Cnt(w)} : Maybe<&2, Nt.Wd>}

def cnt.fit(u: U32) -> {Maybe.bind(&2, Nt.Wd, Nt.Wd, Some{Nt.Number.wd(Nt.Number.u32{u})}, w => Nt.Wd.fit(w)) == Some{Nt.Number.wd(Nt.Number.u32{u})} : Maybe<&2, Nt.Wd>}:
  match u:
    case U32{_}:
      {==}

def cnt.arr(+a: Nat, +s0: Nat, +k: Nat, +ou: Bool) -> Counts(Nt.Wd.arr{a, s0, k, ou}):
  cnt.fit(U32.from_nat(Nt.Flat.size(k)))

# the function that goes on
def Down.run(+q: Nat, +w: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.tree.down()}, [w, Cnt(w), ii, v, Nt.Wd.nil{}], s, fs)

type Case is Data:
  Case{q: Nat, w: Nt.Wd, nn: Nt.Wd, ii: Nt.Wd, v: Nt.Wd, s: Nt.State, fs: List<&2, Nt.Fun>, ds: List<&2, A.Blk>, max: Nat, k: Nat, z: Sp.Tree, hw: Nt.Wd}

# a new version, which stands for the tree z
def New(x: Case, +u: Nt.Res) -> Data:
  match x:
    case Case{q, w, nn, ii, v, +s, fs, +ds, +max, +k, +z, +hw}:
      Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Hp.Ex(Nat, a => Sp.And({u == Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, Nt.State.set(t, Nt.Reg.hp(), hw)} : Nt.Res},
        Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), xs, max), Sp.And(A.Dir.after(ds, xs), Sp.And(Next.is(t, Nil{}, hw), A.Arr(xs, a, 0n, k, z)))))))))

def Out(x: Case, +u: Nt.Res) -> Data:
  match x:
    case Case{+q, +w, +nn, +ii, +v, +s, +fs, +ds, +max, +k, +z, +hw}:
      Sp.Alt({u == Down.run(q, w, ii, v, s, fs) : Nt.Res}, New(Case{q, w, nn, ii, v, s, fs, ds, max, k, z, hw}, u))

def Loc(x: Case, more: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match x:
    case Case{_, w, nn, ii, v, _, _, _, _, _, _, _}:
      Con{w, Con{nn, Con{v, Con{ii, more}}}}

def St(x: Case) -> Nt.State:
  match x:
    case Case{_, _, _, _, _, s, _, _, _, _, _, _}:
      s

def Fuel(x: Case) -> Nat:
  match x:
    case Case{q, _, _, _, _, _, _, _, _, _, _, _}:
      q

def Fs(x: Case) -> List<&2, Nt.Fun>:
  match x:
    case Case{_, _, _, _, _, _, fs, _, _, _, _, _}:
      fs

# the code c with the locals that come after the arguments
def Goal(+x: Case, +c: Nt.Ins, +more: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(Nt.Res, u => Sp.And(D.Does(c, Fuel(x), Loc(x, more), St(x), Fs(x), u), Out(x, u)))

def old.args(s: Nt.State, +w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +more: List<&2, Nt.Wd>, c: Counts(w)) -> {Nt.State.exps(s, [Rt.L(0n), Sl.Exp.count(Rt.L(0n)), Rt.L(3n), Rt.L(2n), Rt.W(Nt.Wd.nil{})], Con{w, Con{nn, Con{v, Con{ii, more}}}}) == Some{[w, Cnt(w), ii, v, Nt.Wd.nil{}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Some{w}, w, Nt.Wds.cons(Nt.Op.run(Nt.Op.count{}, w, Nt.Wd.none{}), Some{[ii, v, Nt.Wd.nil{}]}), [Cnt(w), ii, v, Nt.Wd.nil{}], {==}, Ao.cons(Nt.Op.run(Nt.Op.count{}, w, Nt.Wd.none{}), Cnt(w), Some{[ii, v, Nt.Wd.nil{}]}, [ii, v, Nt.Wd.nil{}], c, {==}))

def Case.w(x: Case) -> Nt.Wd:
  match x:
    case Case{_, w, _, _, _, _, _, _, _, _, _, _}:
      w

def go.old(x: Case, +more: List<&2, Nt.Wd>, c: Counts(Case.w(x))) -> Goal(x, Old.code(), more):
  match x:
    case Case{+q, +w, +nn, +ii, +v, +s, +fs, +ds, +max, +k, +z, +hw}:
      (Down.run(q, w, ii, v, s, fs), (([w, Cnt(w), ii, v, Nt.Wd.nil{}], (old.args(s, w, nn, ii, v, more, c), {==})), Inl{{==}}))

def Pick(b: Bool, c: Nt.Ins, d: Nt.Ins) -> Nt.Ins:
  match b:
    case True{}:
      c
    case False{}:
      d

def go.if(b: Bool, +x: Case, +o: Nt.Test, +e: Nt.Exp, +f: Nt.Exp, +c: Nt.Ins, +d: Nt.Ins, +more: List<&2, Nt.Wd>, t: {Nt.State.test(St(x), o, e, f, Loc(x, more)) == Some{b} : Maybe<&2, Bool>}, g: Goal(x, Pick(b, c, d), more)) -> Goal(x, Nt.Ins.if{o, e, f, c, d}, more):
  match b g:
    case True{} Tuple{+u, Tuple{a, out}}:
      (u, (Inl{(t, a)}, out))
    case False{} Tuple{+u, Tuple{a, out}}:
      (u, (Inr{(t, a)}, out))

# the code goes on with one local more
def go.let(+x: Case, +e: Nt.Exp, +d: Nt.Ins, +more: List<&2, Nt.Wd>, +w: Nt.Wd, t: {Nt.State.exp(St(x), e, Loc(x, more)) == Some{w} : Maybe<&2, Nt.Wd>}, g: Hp.Ex(Nt.Res, u => Sp.And(D.Does(d, Fuel(x), Nt.Wds.snoc(Loc(x, more), w), St(x), Fs(x), u), Out(x, u)))) -> Goal(x, Nt.Ins.let{e, d}, more):
  (+u, (a, out)) = g
  (u, ((w, (t, a)), out))

def go.get(+x: Case, +e: Nt.Exp, +d: Nt.Ins, +more: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, t: {Nt.State.exp(St(x), e, Loc(x, more)) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, in: Ao.In(Nt.State.flat(St(x)), a), has: A.Is(Nt.Flat.ws(Nt.State.flat(St(x))), a, w),
  g: Hp.Ex(Nt.Res, u => Sp.And(D.Does(d, Fuel(x), Nt.Wds.snoc(Loc(x, more), w), St(x), Fs(x), u), Out(x, u)))) -> Goal(x, Rt.Get(e, d), more):
  (+u, (d0, out)) = g
  (u, ((w, (Ao.fetch(St(x), Nt.State.flat(St(x)), Nt.State.exp(St(x), e, Loc(x, more)), a, w, {==}, t, in, has), d0)), out))

# a write
def put.does(+u: Nt.State, +q: Nat, +a: Nt.Exp, +e: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +r: Nt.Res, +x: Nat, +w: Nt.Wd, +end: Nat, +en: {end == A.Flat.end(Nt.State.flat(u)) : Nat}, ha: {Nt.State.exp(u, a, ls) == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}, he: {Nt.State.exp(u, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, in: Sp.Le(1n+x, end),
  d: D.Does(c, q, ls, Mark(u, x, w), fs, r)) -> D.Does(Rt.Put(a, e, c), q, ls, u, fs, r):
  (w, (Mark(u, x, w), (he, (Ao.store(u, Nt.State.flat(u), Nt.State.exp(u, a, ls), x, w, {==}, ha, (%en : Sp.Le(1n+x, _); in)), d))))

# Expressions
# -----------

def b.at(u: Nt.State, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +fb: {Nt.Nat.fits(b) == True{} : Bool}, +h: {Nt.Wds.get(ls, 5n) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(u, B(), ls) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(ls, 5n), Some{Nt.Wd.none{}}, A.Sh.wd(t, b), Nt.Wd.none{}, Some{Nt.Wd.adr{b}}, h, {==}, Ag.sh.adr(t, b, fb))

def b.more(u: Nt.State, +ls: List<&2, Nt.Wd>, +n: Nat, +b: Nat, +h: {Nt.State.exp(u, B(), ls) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}, +f: {Nt.Nat.fits(Nat.add(n, b)) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Plus(B(), Rt.N(n)), ls) == Some{Nt.Wd.adr{Nat.add(n, b)}} : Maybe<&2, Nt.Wd>}:
  match u h:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} +e:
      Ao.op.at(Nt.Op.plus{}, Nt.State.exp(Nt.State{m1, g1, p1, x1, o1}, B(), ls), Some{Nt.Wd.num{n}}, Nt.Wd.adr{b}, Nt.Wd.num{n}, Some{Nt.Wd.adr{Nat.add(n, b)}}, e, {==}, Ao.plus(b, n, Nat.add(n, b), {==}, f))

def i.at(u: Nt.State, +ls: List<&2, Nt.Wd>, +ii: Nt.Wd, +i: Nat, +ni: Aq.Num.is(ii, i), +h: {Nt.Wds.get(ls, 3n) == Some{ii} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(u, I(), ls) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.num{}, Nt.Wds.get(ls, 3n), Some{Nt.Wd.none{}}, ii, Nt.Wd.none{}, Some{Nt.Wd.num{i}}, h, {==}, ni)

def e.at(u: Nt.State, +ls: List<&2, Nt.Wd>, +i: Nat, +b: Nat, +h: {Nt.State.exp(u, Rt.Plus(B(), Rt.N(3n)), ls) == Some{Nt.Wd.adr{3n+b}} : Maybe<&2, Nt.Wd>}, +g: {Nt.State.exp(u, I(), ls) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>}, +f: {Nt.Nat.fits(Nat.add(i, 3n+b)) == True{} : Bool}) ->
  {Nt.State.exp(u, Rt.Plus(Rt.Plus(B(), Rt.N(3n)), I()), ls) == Some{Nt.Wd.adr{Nat.add(i, 3n+b)}} : Maybe<&2, Nt.Wd>}:
  match u h g:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} +e1 +e2:
      +u1 = {Nt.State{m1, g1, p1, x1, o1} : Nt.State}
      Ao.op.at(Nt.Op.plus{}, Nt.State.exp(u1, Rt.Plus(B(), Rt.N(3n)), ls), Nt.State.exp(u1, I(), ls), Nt.Wd.adr{3n+b}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, 3n+b)}}, e1, e2, Ao.plus(3n+b, i, Nat.add(i, 3n+b), {==}, f))

def Num2(+ls: List<&2, Nt.Wd>, +j: Nat, +n: Nat) -> Data:
  {Nt.Wds.get(ls, j) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}

def sum.at(u: Nt.State, +ls: List<&2, Nt.Wd>, +c: Nat, +m: Nat, +h: Num2(ls, 8n, c), +g: Num2(ls, 9n, m), +f: {Nt.Nat.fits(Nat.add(m, c)) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Add(Rt.L(8n), Rt.L(9n)), ls) == Some{Nt.Wd.num{Nat.add(m, c)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.add{}, Nt.Wds.get(ls, 8n), Nt.Wds.get(ls, 9n), Nt.Wd.num{c}, Nt.Wd.num{m}, Some{Nt.Wd.num{Nat.add(m, c)}}, h, g, Ao.add(c, m, Nat.add(m, c), {==}, f))

def test.of(u: Nt.State, +o: Nt.Test, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Nt.Wd, +y: Nt.Wd, +b: Bool, +h: {Nt.State.exp(u, e, ls) == Some{x} : Maybe<&2, Nt.Wd>}, +g: {Nt.State.exp(u, f, ls) == Some{y} : Maybe<&2, Nt.Wd>}, +t: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Nt.State.test(u, o, e, f, ls) == Some{b} : Maybe<&2, Bool>}:
  match u h g:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} +e1 +e2:
      +u1 = {Nt.State{m1, g1, p1, x1, o1} : Nt.State}
      Ao.test.at(o, Nt.State.exp(u1, e, ls), Nt.State.exp(u1, f, ls), x, y, Some{b}, e1, e2, t)

def imm.at(u: Nt.State, +w: Nt.Wd, -ls: List<&2, Nt.Wd>) -> {Nt.State.exp(u, Rt.W(w), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      {==}

def c.at(u: Nt.State, -ls: List<&2, Nt.Wd>) -> {Nt.State.exp(u, Rt.A(5n), ls) == Some{Nt.Wd.adr{5n}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      {==}

# The writes
# ----------

def Ents.puts(+t: A.Sh, +b: Nat, +a: Nat, +i: Nat, +w0: Nt.Wd, +c: Nat, +q: Nat) -> List<&2, Am.Put>:
  Au.Logged(c, A.Ent{t, b, a, i, [w0]}, q)

def Last.puts(+b: Nat, +v: Nt.Wd, +x: Nat, +q: Nat) -> List<&2, Am.Put>:
  [Am.Put{x, v}, Am.Put{b, Nt.Wd.num{q}}]

# all the locals
def Lw(+w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +t: A.Sh, +b: Nat, +a: Nat, +n: Nat, more: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{w, Con{nn, Con{v, Con{ii, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{a}, Con{Nt.Wd.num{n}, more}}}}}}}}

def Fit(+n: Nat) -> Data:
  {Nt.Nat.fits(n) == True{} : Bool}

# the new version: the address of the entry, and the count that the block has
def ret.at(u: Nt.State, +ls: List<&2, Nt.Wd>, +q: Nat, +k: Nat, +deep: Sp.Le(k, Nt.Flat.depth()), +f8: {Nt.Nat.fits8(q) == True{} : Bool}, +hq: {Nt.Wds.get(ls, 13n) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, +hn: Num2(ls, 7n, Nt.Flat.size(k))) ->
  {Nt.State.exp(u, Nt.Exp.op{Nt.Op.arr{}, Rt.L(13n), Rt.L(7n)}, ls) == Some{Nt.Wd.arr{q, 0n, k, True{}}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.arr{}, Nt.Wds.get(ls, 13n), Nt.Wds.get(ls, 7n), Nt.Wd.adr{q}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nt.Wd.arr{q, 0n, k, True{}}}, hq, hn, An.whole(q, k, deep, f8))

# the local j is the address q: then j + k is the address k + q
def adr.plus(u: Nt.State, +j: Nat, +q: Nat, +k: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, +fk: {Nt.Nat.fits(Nat.add(k, q)) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Plus(Rt.L(j), Rt.N(k)), ls) == Some{Nt.Wd.adr{Nat.add(k, q)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.plus{}, Nt.Wds.get(ls, j), Some{Nt.Wd.num{k}}, Nt.Wd.adr{q}, Nt.Wd.num{k}, Some{Nt.Wd.adr{Nat.add(k, q)}}, h, {==}, Ao.plus(q, k, Nat.add(k, q), {==}, fk))

def end.does(+u: Nt.State, +q1: Nat, +w: Nt.Wd, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +k: Nat, +q: Nat, +hw: Nt.Wd, next: Next.is(u, Con{w, ls}, hw), +deep: Sp.Le(k, Nt.Flat.depth()), +f8: {Nt.Nat.fits8(q) == True{} : Bool},
  +hq: {Nt.Wds.get(Con{w, ls}, 13n) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, +hn: Num2(Con{w, ls}, 7n, Nt.Flat.size(k))) ->
  D.Does(End.code(), q1, Con{w, ls}, u, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, Nt.State.set(u, Nt.Reg.hp(), hw)}):
  +t = Nt.State.set(u, Nt.Reg.hp(), hw)
  (hw, (next, (Nt.Wd.arr{q, 0n, k, True{}}, (ret.at(t, Con{w, ls}, q, k, deep, f8, hq, hn), {==}))))

# the facts of the numbers
def Low(+b: Nat, +a: Nat, +i: Nat, +c: Nat, +q: Nat, +x: Nat, +end: Nat) -> Data:
  Sp.And(Sp.Le(4n+q, end), Sp.And(Sp.Le(3n+c, end), Sp.And(Sp.Le(3n+b, end), Sp.And(Sp.Le(1n+x, end), Sp.And(Fit(a), Ft.Cap(Sp.Pages.most(), end))))))

def puts.does(+s: Nt.State, +q1: Nat, +a0: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +t: A.Sh, +b: Nat, +a: Nat, +i: Nat, +c: Nat, +m: Nat, +q: Nat, +x: Nat, +w0: Nt.Wd, +fs: List<&2, Nt.Fun>, +hw: Nt.Wd, +next: Next.is(s, Nil{}, hw), +ni: Aq.Num.is(ii, i), +deep: Sp.Le(k, Nt.Flat.depth()), +end: Nat, +en: {end == A.Flat.end(Nt.State.flat(s)) : Nat}, low: Low(b, a, i, c, q, x, end)) ->
  D.Does(Lets.code(), q1, Lw(Nt.Wd.arr{a0, s0, k, ou}, nn, ii, v, t, b, a, Nt.Flat.size(k), [Nt.Wd.num{c}, Nt.Wd.num{m}, Nt.Wd.num{q}, Nt.Wd.adr{x}, w0]), s, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, Nt.State.set(Wr(Au.Then(Ents.puts(t, b, a, i, w0, c, q), Last.puts(b, v, x, q)), s), Nt.Reg.hp(), hw)}):
  (+l1, (+l2, (+l3, (+l4, (+fa, cap0))))) = low
  +cap = {cap0 : Ft.Cap(Sp.Pages.most(), end)}
  +w = {Nt.Wd.arr{a0, s0, k, ou} : Nt.Wd}
  +l0 = Lw(w, nn, ii, v, t, b, a, Nt.Flat.size(k), [Nt.Wd.num{c}, Nt.Wd.num{m}, Nt.Wd.num{q}, Nt.Wd.adr{x}, w0])
  +l = Lw(w, nn, ii, v, t, b, a, Nt.Flat.size(k), [Nt.Wd.num{c}, Nt.Wd.num{m}, Nt.Wd.num{q}, Nt.Wd.adr{x}, w0, Nt.Wd.adr{q}])
  +r = {Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, Nt.State.set(Wr(Au.Then(Ents.puts(t, b, a, i, w0, c, q), Last.puts(b, v, x, q)), s), Nt.Reg.hp(), hw)} : Nt.Res}
  +p1 = {[Am.Put{q, A.Sh.wd(t, b)}] : List<&2, Am.Put>}
  +p2 = {Con{Am.Put{q, A.Sh.wd(t, b)}, [Am.Put{1n+q, Nt.Wd.num{a}}]} : List<&2, Am.Put>}
  +p3 = {Con{Am.Put{q, A.Sh.wd(t, b)}, Con{Am.Put{1n+q, Nt.Wd.num{a}}, [Am.Put{2n+q, Nt.Wd.num{i}}]}} : List<&2, Am.Put>}
  +p4 = Au.Entry(A.Ent{t, b, a, i, [w0]}, q)
  +p5 = Ents.puts(t, b, a, i, w0, c, q)
  +p6 = Au.Then(p5, [Am.Put{x, v}])
  +p7 = Au.Then(p5, Last.puts(b, v, x, q))
  +fq4 = {Ft.below(4n+q, end, cap, l1) : Fit(4n+q)}
  +fq = {Ft.below(q, end, cap, L.lin([q, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}], (l1, Unit{}), {==})) : Fit(q)}
  +i1 = {L.lin([q, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}], (l1, Unit{}), {==}) : Sp.Le(2n+q, end)}
  +i0 = {L.lin([q, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}], (l1, Unit{}), {==}) : Sp.Le(1n+q, end)}
  +i2 = {L.lin([q, end], L.P{L.C{3n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}], (l1, Unit{}), {==}) : Sp.Le(3n+q, end)}
  +fb = {Ft.below(b, end, cap, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l3, Unit{}), {==})) : Fit(b)}
  +ib = {L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l3, Unit{}), {==}) : Sp.Le(1n+b, end)}
  +fc = {Ft.below(c, end, cap, L.lin([c, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l2, Unit{}), {==})) : Fit(c)}
  +fc2 = {Ft.below(2n+c, end, cap, L.lin([c, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l2, Unit{}), {==})) : Fit(2n+c)}
  (Nt.Wd.adr{q}, (Ast.adr.loc(s, 10n, q, l0, {==}, fq), put.does(s, q1, Rt.L(13n), Rt.L(5n), Rt.Put(Q(1n), Rt.Num(Rt.L(4n)), Rt.Put(Q(2n), I(), Rt.Put(Q(3n), Rt.L(12n), Rt.Put(C(2n), More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code())))))), l, fs, r, q, A.Sh.wd(t, b), end, en, Ast.loc.exp(s, 13n, l, Nt.Wd.adr{q}, {==}), Ast.loc.exp(s, 5n, l, A.Sh.wd(t, b), {==}), i0,
    put.does(Wr(p1, s), q1, Q(1n), Rt.Num(Rt.L(4n)), Rt.Put(Q(2n), I(), Rt.Put(Q(3n), Rt.L(12n), Rt.Put(C(2n), More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code()))))), l, fs, r, 1n+q, Nt.Wd.num{a}, end, wr.en(p1, s, end, en), adr.plus(Wr(p1, s), 13n, q, 1n, l, {==}, Ft.below(1n+q, end, cap, i0)), Ast.num.loc(Wr(p1, s), 4n, a, l, {==}, fa), i1,
      put.does(Wr(p2, s), q1, Q(2n), I(), Rt.Put(Q(3n), Rt.L(12n), Rt.Put(C(2n), More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code())))), l, fs, r, 2n+q, Nt.Wd.num{i}, end, wr.en(p2, s, end, en), adr.plus(Wr(p2, s), 13n, q, 2n, l, {==}, Ft.below(2n+q, end, cap, i1)), i.at(Wr(p2, s), l, ii, i, ni, {==}), i2,
        put.does(Wr(p3, s), q1, Q(3n), Rt.L(12n), Rt.Put(C(2n), More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code()))), l, fs, r, 3n+q, w0, end, wr.en(p3, s, end, en), adr.plus(Wr(p3, s), 13n, q, 3n, l, {==}, Ft.below(3n+q, end, cap, i2)), Ast.loc.exp(Wr(p3, s), 12n, l, w0, {==}), l1,
          put.does(Wr(p4, s), q1, C(2n), More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code())), l, fs, r, 2n+c, Nt.Wd.num{4n+q}, end, wr.en(p4, s, end, en), Ast.adr.more(Wr(p4, s), 8n, c, 2n, l, Ast.adr.loc(Wr(p4, s), 8n, c, l, {==}, fc), fc2), Ast.add.loc(Wr(p4, s), 10n, q, 4n, l, {==}, fq4), l2,
            put.does(Wr(p5, s), q1, Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code()), l, fs, r, x, v, end, wr.en(p5, s, end, en), Ast.loc.exp(Wr(p5, s), 11n, l, Nt.Wd.adr{x}, {==}), Ast.loc.exp(Wr(p5, s), 2n, l, v, {==}), l4,
              put.does(Wr(p6, s), q1, B(), Rt.L(10n), End.code(), l, fs, r, b, Nt.Wd.num{q}, end, wr.en(p6, s, end, en), b.at(Wr(p6, s), l, t, b, fb, {==}), Ast.loc.exp(Wr(p6, s), 10n, l, Nt.Wd.num{q}, {==}), ib,
                end.does(Wr(p7, s), q1, w, Con{nn, Con{v, Con{ii, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{a}, Con{Nt.Wd.num{Nt.Flat.size(k)}, [Nt.Wd.num{c}, Nt.Wd.num{m}, Nt.Wd.num{q}, Nt.Wd.adr{x}, w0, Nt.Wd.adr{q}]}}}}}}}, fs, k, q, hw, next.wr(p7, s, l, hw, next.ls(s, Nil{}, l, hw, next)), deep, Ft.eight(q, end, cap, i0), {==}, {==}))))))))))

# The new version
# ---------------

def Put.tree(+k: Nat, +i: Nat, +v: Nt.Wd, +t: A.Sh, +s0: Nat, +ea: List<&2, A.Row()>) -> Sp.Tree:
  At.Tree.put(k, i, A.Row.tree(A.Sh.one(), [v]), A.Els.tree(t, k, s0, ea))

def At(+q1: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +i: Nat, +hw: Nt.Wd) -> Case:
  Case{q1, Nt.Wd.arr{a, s0, k, ou}, nn, ii, v, s, fs, ds, max, k, Put.tree(k, i, v, t, s0, ea), hw}

# what is known of the arguments
def Args(+s: Nt.State, +ds: List<&2, A.Blk>, +max: Nat, +ii: Nt.Wd, +i: Nat, +v: Nt.Wd, +hw: Nt.Wd) -> Data:
  Sp.And(Next.is(s, Nil{}, hw), Sp.And(Aq.Num.is(ii, i), Sp.And(A.Row.is(1n, [v]), Sp.And(Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), A.Flat.is(Nt.State.flat(s), ds, max)))))

# the block
def Blk(+ds: List<&2, A.Blk>, +f: Nt.Wd, +b: Nat, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat) -> Data:
  Sp.And(A.Dir.has(ds, b, A.Blk{A.Sh.one(), k, es, us}), Sp.And(Sp.Le(1n+i, Nt.Flat.size(k)), Sp.And({A.Els.len(es) == Nt.Flat.size(k) : Nat}, Sp.And(Sp.Le(k, Nt.Flat.depth()), Fit(A.Olds.top(us, 2n+b))))))

def new.of(+s: Nt.State, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, +hw: Nt.Wd, +q1: Nat, +w: Nt.Wd, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +fs: List<&2, Nt.Fun>, +ps: List<&2, Am.Put>, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +q: Nat, +i: Nat, +w0: Nt.Wd, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat},
  +next: Next.is(s, Nil{}, hw), +ez: {At.Tree.put(k, i, A.Row.tree(A.Sh.one(), [v]), A.Els.tree(A.Sh.one(), k, 0n, es)) == z : Sp.Tree}, h: Av.Newest(ds, Nt.State.flat(Wr(ps, s)), max, b, Au.Pushed(A.Sh.one(), k, es, us, q, i, [w0], [v]))) -> New(Case{q1, w, nn, ii, v, s, fs, ds, max, k, z, hw}, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, Nt.State.set(Wr(ps, s), Nt.Reg.hp(), hw)}):
  (+ys, (flat, (af, has))) = h
  (Wr(ps, s), (ys, (q, ({==}, (wr.moves(ps, s), (flat, (af, (next.wr(ps, s, Nil{}, hw, next), (%ez : A.Arr(ys, q, 0n, k, _); Ast.arr.push(ys, b, A.Sh.one(), k, es, us, q, [w0], i, [v], lt, len, has))))))))))

def row.one(r: A.Row(), h: {List.length(&2, Nt.Wd, r) == 1n : Nat}) -> {r == [A.Row.head(r)] : A.Row()}:
  match r:
    case Nil{}:
      K.ff({Nil{} == [A.Row.head(Nil{})] : A.Row()}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 1n), 0n, 1n, h))
    case Con{_, Nil{}}:
      {==}
    case Con{+x, Con{+y, +rest}}:
      K.ff({Con{x, Con{y, rest}} == [A.Row.head(Con{x, Con{y, rest}})] : A.Row()}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 1n), 2n+List.length(&2, Nt.Wd, rest), 1n, h))

# the locals before the element is known
def Lm(+t: A.Sh, +b: Nat, +a: Nat, more: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{a}, more}}}

def The(+q1: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd) -> Case:
  At(q1, A.Olds.top(us, 2n+b), 0n, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw)

# the element x is w0
def el.word(+q1: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +blk: Blk(ds, Nt.State.flat(s), b, k, es, us, i), +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +cx: Ast.Chunked(Nt.State.flat(s), ds, max, c, m, vs, 1n),
  +w0: Nt.Wd, +get: {A.Els.get(es, i) == Some{[w0]} : Maybe<&2, A.Row()>}, +isw: A.Is(Nt.Flat.ws(Nt.State.flat(s)), Nat.add(i, 3n+b), w0), +low: Low(b, A.Olds.top(us, 2n+b), i, c, A.Ents.end(vs, c), Nat.add(i, 3n+b), A.Flat.end(Nt.State.flat(s)))) ->
  Goal(The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw), El.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{A.Ents.end(vs, c)}])):
  (+next, (+ni, (+rv, (cap0, flat)))) = args
  (+has, (+lt, (+len, (+deep, fa0)))) = blk
  (_, (_, (+l3, (+l4, _)))) = low
  +f = Nt.State.flat(s)
  +end = A.Flat.end(f)
  +cap = {cap0 : Ft.Cap(Sp.Pages.most(), end)}
  +fa = {fa0 : Fit(A.Olds.top(us, 2n+b))}
  +a = A.Olds.top(us, 2n+b)
  +q = A.Ents.end(vs, c)
  +x = Nat.add(i, 3n+b)
  +n = Nt.Flat.size(k)
  +t = A.Sh.one()
  +o = The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw)
  +m6 = Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q}])
  +m7 = Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q}, Nt.Wd.adr{x}])
  +l6 = Loc(o, m6)
  +fb = {Ft.below(b, end, cap, L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l3, Unit{}), {==})) : Fit(b)}
  +fx = {Ft.below(x, end, cap, L.lin([x, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (l4, Unit{}), {==})) : Fit(x)}
  +p5 = Ents.puts(t, b, a, i, w0, c, q)
  +ps = Au.Then(p5, Last.puts(b, v, x, q))
  +u = {Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, Nt.State.set(Wr(ps, s), Nt.Reg.hp(), hw)} : Nt.Res}
  +h2 = {(%Equal.sym(Nat, Nat.mul(i, 1n), i, Gn.mul.one(i)) : Aw.Has(Nt.State.flat(Wr(p5, s)), Last.puts(b, v, Nat.add(_, 3n+b), q), Nt.State.flat(Wr(Last.puts(b, v, Nat.add(i, 3n+b), q), Wr(p5, s)))); wr.has(Last.puts(b, v, x, q), Wr(p5, s))) : Aw.Has(Nt.State.flat(Wr(p5, s)), Au.Newer(1n, b, i, [v], q), Nt.State.flat(Wr(ps, s)))}
  go.let(o, Rt.Plus(Rt.Plus(B(), Rt.N(3n)), I()), Rt.Get(Rt.L(11n), Lets.code()), m6, Nt.Wd.adr{x}, e.at(s, l6, i, b, b.more(s, l6, 3n, b, b.at(s, l6, t, b, fb, {==}), Ft.below(3n+b, end, cap, l3)), i.at(s, l6, ii, i, ni, {==}), fx),
    go.get(o, Rt.L(11n), Lets.code(), m7, x, w0, Ast.loc.exp(s, 11n, Loc(o, m7), Nt.Wd.adr{x}, {==}), l4, isw,
      (u, (puts.does(s, q1, a, 0n, k, ou, nn, ii, v, t, b, a, i, c, 3n+m, q, x, w0, fs, hw, next, ni, deep, end, {==}, low),
        Inr{new.of(s, ds, max, k, Put.tree(k, i, v, t, 0n, es), hw, q1, Nt.Wd.arr{a, 0n, k, ou}, nn, ii, v, fs, ps, b, es, us, q, i, w0, lt, len, next, {==},
          Ast.mem.push(f, Nt.State.flat(Wr(p5, s)), Nt.State.flat(Wr(ps, s)), ds, max, c, m, vs, b, t, k, es, us, i, [w0], [v], wr.has(p5, s), h2, rv, {==}, cx, (has, (get, lt))))}))))

# the old element, and that the block ends in the memory
def El(+f: Nt.Wd, +b: Nat, +es: List<&2, A.Row()>, +i: Nat) -> Data:
  Hp.Ex(Nt.Wd, w0 => Sp.And({A.Els.get(es, i) == Some{[w0]} : Maybe<&2, A.Row()>}, Sp.And(A.Is(Nt.Flat.ws(f), Nat.add(i, 3n+b), w0), Sp.And(Sp.Le(1n+Nat.add(i, 3n+b), A.Flat.end(f)), Sp.Le(3n+b, A.Flat.end(f))))))

# a few words after the log
def few.four() -> Sp.Le(4n, 4093n):
  {==}

def more.fit(+n: Nat, +q: Nat, +m: Nat, +c: Nat, +end: Nat, +cap: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, 4093n), +fine: Sp.Le(q, 3n+Nat.add(m, c)), +hi: Sp.Le(Nat.add(3n+m, c), end)) -> Fit(Nat.add(n, q)):
  Ft.near(Nat.add(n, q), end, cap, Alo.near.sum(n, q, m, c, end, U32.to_nat(Sp.Ask.most()), Alo.few.ask(n, few), fine, hi))

def low.of(+b: Nat, +a: Nat, +i: Nat, +c: Nat, +q: Nat, +x: Nat, +z: Nat, +end: Nat, room: Sp.Le(4n+q, z), hi: Sp.Le(z, end), l2: Sp.Le(3n+c, end), l3: Sp.Le(3n+b, end), l4: Sp.Le(1n+x, end), fa: Fit(a), cap: Ft.Cap(Sp.Pages.most(), end)) -> Low(b, a, i, c, q, x, end):
  (K.le.trans(4n+q, z, end, room, hi), (l2, (l3, (l4, (fa, cap)))))

def log.cmp(+q1: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +blk: Blk(ds, Nt.State.flat(s), b, k, es, us, i), +el: El(Nt.State.flat(s), b, es, i), +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +hc: A.Dir.has(ds, c, A.Log{m, vs}), +w0: Nt.Wd, +get: {A.Els.get(es, i) == Some{[w0]} : Maybe<&2, A.Row()>}, +isw: A.Is(Nt.Flat.ws(Nt.State.flat(s)), Nat.add(i, 3n+b), w0), +l4: Sp.Le(1n+Nat.add(i, 3n+b), A.Flat.end(Nt.State.flat(s))), +l3: Sp.Le(3n+b, A.Flat.end(Nt.State.flat(s))),
  +flat: A.Flat.is(Nt.State.flat(s), ds, max), +fa: Fit(A.Olds.top(us, 2n+b)), +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))), +l2: Sp.Le(3n+c, A.Flat.end(Nt.State.flat(s))), +fe: Fit(4n+A.Ents.end(vs, c)), +hi: Sp.Le(Nat.add(3n+m, c), A.Flat.end(Nt.State.flat(s))),
  cmp: Sp.Alt(Sp.Le(4n+A.Ents.end(vs, c), Nat.add(3n+m, c)), Sp.Le(1n+Nat.add(3n+m, c), 4n+A.Ents.end(vs, c)))) -> Goal(The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw), Rt.Lt(Rt.Add(Rt.L(8n), Rt.L(9n)), More(), Old.code(), El.code()), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{A.Ents.end(vs, c)}])):
  match cmp:
    case Inl{+room}:
      +q = A.Ents.end(vs, c)
      +end = A.Flat.end(Nt.State.flat(s))
      +z = Nat.add(3n+m, c)
      +o = The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw)
      +m3 = Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q}])
      +l = Loc(o, m3)
      go.if(False{}, o, Nt.Test.lt{}, Rt.Add(Rt.L(8n), Rt.L(9n)), More(), Old.code(), El.code(), m3, test.of(s, Nt.Test.lt{}, Rt.Add(Rt.L(8n), Rt.L(9n)), More(), l, Nt.Wd.num{z}, Nt.Wd.num{4n+q}, False{}, sum.at(s, l, c, 3n+m, {==}, {==}, Ft.below(z, end, cap, hi)), Ast.add.loc(s, 10n, q, 4n, l, {==}, fe), O.less.no(z, 4n+q, room)),
        el.word(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw, args, blk, c, m, vs, (flat, (hc, room)), w0, get, isw, low.of(b, A.Olds.top(us, 2n+b), i, c, q, Nat.add(i, 3n+b), z, end, room, hi, l2, l3, l4, fa, cap)))
    case Inr{+none}:
      +q = A.Ents.end(vs, c)
      +end = A.Flat.end(Nt.State.flat(s))
      +z = Nat.add(3n+m, c)
      +o = The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw)
      +m3 = Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q}])
      +l = Loc(o, m3)
      go.if(True{}, o, Nt.Test.lt{}, Rt.Add(Rt.L(8n), Rt.L(9n)), More(), Old.code(), El.code(), m3, test.of(s, Nt.Test.lt{}, Rt.Add(Rt.L(8n), Rt.L(9n)), More(), l, Nt.Wd.num{z}, Nt.Wd.num{4n+q}, True{}, sum.at(s, l, c, 3n+m, {==}, {==}, Ft.below(z, end, cap, hi)), Ast.add.loc(s, 10n, q, 4n, l, {==}, fe), O.less.yes(z, 4n+q, none)), go.old(o, m3, cnt.arr(A.Olds.top(us, 2n+b), 0n, k, ou)))

def log.does(+q1: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +blk: Blk(ds, Nt.State.flat(s), b, k, es, us, i), +el: El(Nt.State.flat(s), b, es, i), +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +hc: A.Dir.has(ds, c, A.Log{m, vs}), at: Al.Block.is(A.Log{m, vs}, c, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s))),
  cmp: Sp.Alt(Sp.Le(4n+A.Ents.end(vs, c), Nat.add(3n+m, c)), Sp.Le(1n+Nat.add(3n+m, c), 4n+A.Ents.end(vs, c)))) -> Goal(The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw), Log.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}])):
  (_, (_, (_, (cap0, +flat)))) = args
  (_, (_, (_, (_, fa0)))) = blk
  (+w0, (+get, (+isw, (+l4, +l3)))) = el
  (((fine0, _), (_, (+i1, (+i2, _)))), (_, hi0)) = at
  +f = Nt.State.flat(s)
  +end = A.Flat.end(f)
  +cap = {cap0 : Ft.Cap(Sp.Pages.most(), end)}
  +fa = {fa0 : Fit(A.Olds.top(us, 2n+b))}
  +q = A.Ents.end(vs, c)
  +fine = {fine0 : Sp.Le(q, 3n+Nat.add(m, c))}
  +hi = {hi0 : Sp.Le(Nat.add(3n+m, c), end)}
  +t = A.Sh.one()
  +a = A.Olds.top(us, 2n+b)
  +n = Nt.Flat.size(k)
  +o = The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw)
  +m1 = Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}])
  +m2 = Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}])
  +m3 = Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q}])
  +l2 = {L.lin([m, c, end], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (hi, Unit{}), {==}) : Sp.Le(3n+c, end)}
  +c1 = {L.lin([c, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l2, Unit{}), {==}) : Sp.Le(2n+c, end)}
  +c0 = {L.lin([c, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l2, Unit{}), {==}) : Sp.Le(1n+c, end)}
  +fc = {Ft.below(c, end, cap, L.lin([c, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l2, Unit{}), {==})) : Fit(c)}
  +fe = {more.fit(4n, q, m, c, end, cap, few.four(), fine, hi) : Fit(4n+q)}
  go.get(o, C(1n), Rt.Get(C(2n), Rt.Lt(Rt.Add(Rt.L(8n), Rt.L(9n)), More(), Old.code(), El.code())), m1, 1n+c, Nt.Wd.num{3n+m}, Ast.adr.more(s, 8n, c, 1n, Loc(o, m1), Ast.adr.loc(s, 8n, c, Loc(o, m1), {==}, fc), Ft.below(1n+c, end, cap, c0)), c1, i1,
    go.get(o, C(2n), Rt.Lt(Rt.Add(Rt.L(8n), Rt.L(9n)), More(), Old.code(), El.code()), m2, 2n+c, Nt.Wd.num{q}, Ast.adr.more(s, 8n, c, 2n, Loc(o, m2), Ast.adr.loc(s, 8n, c, Loc(o, m2), {==}, fc), Ft.below(2n+c, end, cap, c1)), l2, i2,
      log.cmp(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw, args, blk, el, c, m, vs, hc, w0, get, isw, l4, l3, flat, fa, cap, l2, fe, hi, cmp)))

# the test whether there is a chunk
def block.low(+x: A.Blk, +b: Nat, +ws: List<&2, Nt.Wd>, +end: Nat, h: Al.Block.is(x, b, ws, end)) -> Sp.Le(8n, b):
  (_, (low, _)) = h
  low

def zero.no(c: Nat, low: Sp.Le(8n, c)) -> {Nat.is_eq(c, 0n) == False{} : Bool}:
  match c low:
    case 0n l:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, l)
    case 1n+_ _:
      {==}

def chunk.at(+q1: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +blk: Blk(ds, Nt.State.flat(s), b, k, es, us, i), +el: El(Nt.State.flat(s), b, es, i), h: A.Chunk.at(ds, Nt.Flat.ws(Nt.State.flat(s)))) -> Goal(The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw), Chunk.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}])):
  match args h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, +flat}}}} Inl{+z}:
      +o = The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw)
      +m0 = Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}])
      +m1 = Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{0n}])
      go.get(o, Rt.A(5n), Rt.Eq(Rt.L(8n), Rt.N(0n), Old.code(), Log.code()), m0, 5n, Nt.Wd.num{0n}, c.at(s, Loc(o, m0)), Alo.flat.five(Nt.State.flat(s), ds, max, flat), z,
        go.if(True{}, o, Nt.Test.eq{}, Rt.L(8n), Rt.N(0n), Old.code(), Log.code(), m1, test.of(s, Nt.Test.eq{}, Rt.L(8n), Rt.N(0n), Loc(o, m1), Nt.Wd.num{0n}, Nt.Wd.num{0n}, True{}, Ast.loc.exp(s, 8n, Loc(o, m1), Nt.Wd.num{0n}, {==}), imm.at(s, Nt.Wd.num{0n}, Loc(o, m1)), {==}), go.old(o, m1, cnt.arr(A.Olds.top(us, 2n+b), 0n, k, ou))))
    case Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, +flat}}}} Inr{Tuple{+c, Tuple{+m, Tuple{+vs, Tuple{+hc, +i5}}}}}:
      +o = The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw)
      +m0 = Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}])
      +m1 = Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}])
      +at = {Ag.dir.is(ds, Nt.State.flat(s), max, c, A.Log{m, vs}, flat, hc) : Al.Block.is(A.Log{m, vs}, c, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s)))}
      go.get(o, Rt.A(5n), Rt.Eq(Rt.L(8n), Rt.N(0n), Old.code(), Log.code()), m0, 5n, Nt.Wd.num{c}, c.at(s, Loc(o, m0)), Alo.flat.five(Nt.State.flat(s), ds, max, flat), i5,
        go.if(False{}, o, Nt.Test.eq{}, Rt.L(8n), Rt.N(0n), Old.code(), Log.code(), m1, test.of(s, Nt.Test.eq{}, Rt.L(8n), Rt.N(0n), Loc(o, m1), Nt.Wd.num{c}, Nt.Wd.num{0n}, False{}, Ast.loc.exp(s, 8n, Loc(o, m1), Nt.Wd.num{c}, {==}), imm.at(s, Nt.Wd.num{0n}, Loc(o, m1)),
          O.some(Bool, Nat.is_eq(c, 0n), False{}, zero.no(c, block.low(A.Log{m, vs}, c, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s)), at)))),
          log.does(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw, (a1, (a2, (a3, (a4, flat)))), blk, el, c, m, vs, hc, at, M.le.or(4n+A.Ents.end(vs, c), Nat.add(3n+m, c)))))

# the test whether the array is the whole block
def args.flat(+s: Nt.State, +ds: List<&2, A.Blk>, +max: Nat, +ii: Nt.Wd, +i: Nat, +v: Nt.Wd, +hw: Nt.Wd, args: Args(s, ds, max, ii, i, v, hw)) -> A.Flat.is(Nt.State.flat(s), ds, max):
  (_, (_, (_, (_, x)))) = args
  x

def args.cap(+s: Nt.State, +ds: List<&2, A.Blk>, +max: Nat, +ii: Nt.Wd, +i: Nat, +v: Nt.Wd, +hw: Nt.Wd, args: Args(s, ds, max, ii, i, v, hw)) -> Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))):
  (_, (_, (_, (x, _)))) = args
  x

def el.of(r: A.Row(), +f: Nt.Wd, +es: List<&2, A.Row()>, +b: Nat, +i: Nat, +len: {List.length(&2, Nt.Wd, r) == 1n : Nat}, +get: {A.Els.get(es, i) == Some{r} : Maybe<&2, A.Row()>}, +isw: A.Is(Nt.Flat.ws(f), Nat.add(i, 3n+b), A.Row.head(r)), +l4: Sp.Le(1n+Nat.add(i, 3n+b), A.Flat.end(f)), +l3: Sp.Le(3n+b, A.Flat.end(f))) -> El(f, b, es, i):
  match r:
    case +x:
      (A.Row.head(x), ((%row.one(x, len) : {A.Els.get(es, i) == Some{_} : Maybe<&2, A.Row()>}; get), (isw, (l4, l3))))

def el.at(+f: Nt.Wd, +es: List<&2, A.Row()>, +b: Nat, +j: Nat, +i: Nat, +len: {A.Els.len(es) == Nt.Flat.size(j) : Nat}, +lt: Sp.Le(1n+i, A.Els.len(es)), +hi: Sp.Le(Nat.add(A.Block.size(1n, Nt.Flat.size(j)), b), A.Flat.end(f)), +in: A.Els.in(1n, es, Nt.Flat.ws(f), 3n+b), +fe: A.Els.fine(1n, es), +l3: Sp.Le(3n+b, A.Flat.end(f)), g: Hp.Ex(A.Row(), x => {A.Els.get(es, i) == Some{x} : Maybe<&2, A.Row()>})) -> El(f, b, es, i):
  (+r, get0) = g
  +get = {get0 : {A.Els.get(es, i) == Some{r} : Maybe<&2, A.Row()>}}
  el.of(r, f, es, b, i, Ast.set.len(1n, r, Ae.fine.get(1n, es, i, r, fe, get)), get, Aq.el.in(f, es, b, i, r, in, fe, get), Aq.el.end(es, j, b, i, A.Flat.end(f), len, lt, hi), l3)

def same.at(+q1: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +ej: {k == j : Nat}, +e0: {0n == s0 : Nat}, +blk: Blk(ds, Nt.State.flat(s), b, k, es, us, i), +el: El(Nt.State.flat(s), b, es, i)) ->
  Goal(At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Chunk.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(j)}])):
  %ej : Goal(At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Chunk.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(_)}]))
  %e0 : Goal(At(q1, A.Olds.top(us, 2n+b), _, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Chunk.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}]))
  chunk.at(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw, args, blk, el, Alo.flat.chunk(Nt.State.flat(s), ds, max, args.flat(s, ds, max, ii, i, v, hw, args)))

def Size(+s0: Nat, +k: Nat, +j: Nat, +es: List<&2, A.Row()>, +i: Nat) -> Data:
  Sp.And(Sp.Le(1n+i, Nt.Flat.size(k)), Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(es)), Sp.And({A.Els.len(es) == Nt.Flat.size(j) : Nat}, Sp.And(Sp.Le(k, Nt.Flat.depth()), Sp.Le(j, Nt.Flat.depth())))))

def whole.known(+q1: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +size: Size(s0, k, j, es, i), +has: A.Dir.has(ds, b, A.Blk{A.Sh.one(), j, es, us}), +fa: Fit(A.Olds.top(us, 2n+b)), +el: El(Nt.State.flat(s), b, es, i), h: Ae.Known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)))) ->
  Goal(At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Rt.Eq(Rt.Block.count(Rt.L(0n)), Rt.L(7n), Chunk.code(), Old.code()), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(j)}])):
  match size h:
    case Tuple{+lt, Tuple{+fit, Tuple{+len, Tuple{+dk, +dj}}}} Inl{+e}:
      +a = A.Olds.top(us, 2n+b)
      +o = At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw)
      +m1 = Lm(A.Sh.one(), b, a, [Nt.Wd.num{Nt.Flat.size(j)}])
      +w = {Nt.Wd.arr{a, s0, k, ou} : Nt.Wd}
      +es1 = {K.eq.nat(Nt.Flat.size(k), Nt.Flat.size(j), e) : {Nt.Flat.size(k) == Nt.Flat.size(j) : Nat}}
      +ej = {Ast.size.inj(k, j, dk, dj, es1) : {k == j : Nat}}
      +lk = {Equal.trans(Nat, A.Els.len(es), Nt.Flat.size(j), Nt.Flat.size(k), len, Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), es1)) : {A.Els.len(es) == Nt.Flat.size(k) : Nat}}
      +e0 = {Ast.zero.of(Nt.Flat.size(k), s0, (%lk : Sp.Le(Nat.add(Nt.Flat.size(k), s0), _); fit)) : {0n == s0 : Nat}}
      go.if(True{}, o, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(7n), Chunk.code(), Old.code(), m1, test.of(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(7n), Loc(o, m1), Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{Nt.Flat.size(j)}, True{}, Ast.cw.of(s, s, w, Nt.Flat.size(k), [nn, v, ii, Nt.Wd.adr{a}, A.Sh.wd(A.Sh.one(), b), Nt.Wd.num{a}, Nt.Wd.num{Nt.Flat.size(j)}], Ast.count.w(s, a, s0, k, ou, dk)), Ast.loc.exp(s, 7n, Loc(o, m1), Nt.Wd.num{Nt.Flat.size(j)}, {==}), O.some(Bool, Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), True{}, e)),
        same.at(q1, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, i, hw, args, ej, e0, ((%Equal.sym(Nat, k, j, ej) : A.Dir.has(ds, b, A.Blk{A.Sh.one(), _, es, us}); has), (lt, (lk, (dk, fa)))), el))
    case Tuple{+lt, Tuple{+fit, Tuple{+len, Tuple{+dk, +dj}}}} Inr{+e}:
      +a = A.Olds.top(us, 2n+b)
      +o = At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw)
      +m1 = Lm(A.Sh.one(), b, a, [Nt.Wd.num{Nt.Flat.size(j)}])
      +w = {Nt.Wd.arr{a, s0, k, ou} : Nt.Wd}
      go.if(False{}, o, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(7n), Chunk.code(), Old.code(), m1, test.of(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(7n), Loc(o, m1), Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{Nt.Flat.size(j)}, False{}, Ast.cw.of(s, s, w, Nt.Flat.size(k), [nn, v, ii, Nt.Wd.adr{a}, A.Sh.wd(A.Sh.one(), b), Nt.Wd.num{a}, Nt.Wd.num{Nt.Flat.size(j)}], Ast.count.w(s, a, s0, k, ou, dk)), Ast.loc.exp(s, 7n, Loc(o, m1), Nt.Wd.num{Nt.Flat.size(j)}, {==}), O.some(Bool, Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), False{}, e)),
        go.old(o, m1, cnt.arr(a, s0, k, ou)))

def whole.at(+q1: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +size: Size(s0, k, j, es, i), +has: A.Dir.has(ds, b, A.Blk{A.Sh.one(), j, es, us}), +fa: Fit(A.Olds.top(us, 2n+b)), +l3: Sp.Le(3n+b, A.Flat.end(Nt.State.flat(s))), +sw: A.Is(Nt.Flat.ws(Nt.State.flat(s)), 1n+b, Nt.Wd.num{Nt.Flat.size(j)}), +el: El(Nt.State.flat(s), b, es, i)) ->
  Goal(At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Whole.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), Nil{})):
  +a = A.Olds.top(us, 2n+b)
  +o = At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw)
  +m0 = Lm(A.Sh.one(), b, a, Nil{})
  +end = A.Flat.end(Nt.State.flat(s))
  +cap = {args.cap(s, ds, max, ii, i, v, hw, args) : Ft.Cap(Sp.Pages.most(), end)}
  +l2 = {L.lin([b, end], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l3, Unit{}), {==}) : Sp.Le(2n+b, end)}
  +l1 = {L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l3, Unit{}), {==}) : Sp.Le(1n+b, end)}
  +l0 = {L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l3, Unit{}), {==}) : Sp.Le(b, end)}
  go.get(o, Rt.Plus(B(), Rt.N(1n)), Rt.Eq(Rt.Block.count(Rt.L(0n)), Rt.L(7n), Chunk.code(), Old.code()), m0, 1n+b, Nt.Wd.num{Nt.Flat.size(j)}, b.more(s, Loc(o, m0), 1n, b, b.at(s, Loc(o, m0), A.Sh.one(), b, Ft.below(b, end, cap, l0), {==}), Ft.below(1n+b, end, cap, l1)), l2, sw,
    whole.known(q1, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, i, hw, args, size, has, fa, el, Ae.known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)))))

# the test whether the elements are scalars
def Kn(+f: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>) -> Data:
  Sp.And(A.Dir.has(ds, b, A.Blk{t, j, es, us}), Sp.And(Fit(A.Olds.top(us, 2n+b)), Sp.And(Sp.Le(3n+b, A.Flat.end(f)), Sp.And(A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{Nt.Flat.size(j)}), Sp.And(Sp.Le(Nat.add(A.Block.size(A.Sh.r(t), Nt.Flat.size(j)), b), A.Flat.end(f)), Sp.And(A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 3n+b), Sp.And(A.Els.fine(A.Sh.r(t), es), A.Sh.fine(t))))))))

def one.at(+q1: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +size: Size(s0, k, j, es, i), kn: Kn(Nt.State.flat(s), ds, A.Sh.one(), b, j, es, us)) ->
  Goal(At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Whole.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), Nil{})):
  (+lt, (+fit, (+len, _))) = size
  (+has, (+fa, (+l3, (+sw, (+hi, (+in, (+fe, _))))))) = kn
  +le = {L.lin([i, Nt.Flat.size(k), s0, A.Els.len(es)], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], (lt, (fit, Unit{})), {==}) : Sp.Le(1n+i, A.Els.len(es))}
  whole.at(q1, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, i, hw, args, size, has, fa, l3, sw, el.at(Nt.State.flat(s), es, b, j, i, len, le, hi, in, fe, l3, Ae.get.some(es, i, le)))

def kn.fine(+f: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, kn: Kn(f, ds, t, b, j, es, us)) -> A.Sh.fine(t):
  (_, (_, (_, (_, (_, (_, (_, x))))))) = kn
  x

def data.test(+u: Nt.State, +ls: List<&2, Nt.Wd>, +k: List<&2, Word(8n)>, +r: Nat, +b: Bool, +n: Nat, +h: {Nt.Wds.get(ls, 5n) == Some{A.Sh.wd(A.Sh{k, r, b}, n)} : Maybe<&2, Nt.Wd>}, +g: {Nt.Test.run(Nt.Test.data{}, A.Sh.wd(A.Sh{k, r, b}, n), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) -> {Nt.State.test(u, Nt.Test.data{}, Rt.L(5n), Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}:
  test.of(u, Nt.Test.data{}, Rt.L(5n), Sl.Exp.any(), ls, A.Sh.wd(A.Sh{k, r, b}, n), Nt.Wd.none{}, b, Ast.loc.exp(u, 5n, ls, A.Sh.wd(A.Sh{k, r, b}, n), h), imm.at(u, Nt.Wd.none{}, ls), g)

def row.at(+q1: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), t: A.Sh, +size: Size(s0, k, j, es, i), +kn: Kn(Nt.State.flat(s), ds, t, b, j, es, us)) ->
  Goal(At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, t, es, i, hw), Row.code(), Lm(t, b, A.Olds.top(us, 2n+b), Nil{})):
  match t:
    case A.Sh{+x, +r, True{}}:
      +t1 = {A.Sh{x, r, True{}} : A.Sh}
      +a = A.Olds.top(us, 2n+b)
      +o = At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t1, es, i, hw)
      +m0 = Lm(t1, b, a, Nil{})
      go.if(True{}, o, Nt.Test.data{}, Rt.L(5n), Sl.Exp.any(), Old.code(), Whole.code(), m0, data.test(s, Loc(o, m0), x, r, True{}, b, {==}, {==}), go.old(o, m0, cnt.arr(a, s0, k, ou)))
    case A.Sh{+x, +r, False{}}:
      +t1 = {A.Sh{x, r, False{}} : A.Sh}
      +a = A.Olds.top(us, 2n+b)
      +o = At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t1, es, i, hw)
      +m0 = Lm(t1, b, a, Nil{})
      +e = {Ace.sh.one(x, r, kn.fine(Nt.State.flat(s), ds, t1, b, j, es, us, kn)) : {t1 == A.Sh.one() : A.Sh}}
      go.if(False{}, o, Nt.Test.data{}, Rt.L(5n), Sl.Exp.any(), Old.code(), Whole.code(), m0, data.test(s, Loc(o, m0), x, r, False{}, b, {==}, {==}),
        (%Equal.sym(A.Sh, t1, A.Sh.one(), e) : Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, _, es, i, hw), Whole.code(), Lm(_, b, a, Nil{}));
          one.at(q1, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, i, hw, args, size, (%e : Kn(Nt.State.flat(s), ds, _, b, j, es, us); kn))))

# the test whether the array is the newest version of its block
def Lt3(+a: Nat, +t: A.Sh, +b: Nat, +u: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{u}]

def new.at(+q1: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +t: A.Sh, +ea: List<&2, A.Row()>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +size: Size(s0, k, j, ea, i), +kn: Kn(Nt.State.flat(s), ds, t, b, j, es, us), +e: {A.Olds.top(us, 2n+b) == a : Nat}, +ee: {es == ea : List<&2, A.Row()>}) ->
  Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Row.code(), Lt3(a, t, b, A.Olds.top(us, 2n+b))):
  %e : Goal(At(q1, _, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Row.code(), Lt3(_, t, b, A.Olds.top(us, 2n+b)))
  %ee : Goal(At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, t, _, i, hw), Row.code(), Lt3(A.Olds.top(us, 2n+b), t, b, A.Olds.top(us, 2n+b)))
  row.at(q1, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, i, hw, args, t, (%Equal.sym(List<&2, A.Row()>, es, ea, ee) : Size(s0, k, j, _, i); size), kn)

def top.at(+q1: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +t: A.Sh, +ea: List<&2, A.Row()>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +fit: Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), +dk: Sp.Le(k, Nt.Flat.depth()), +dj: Sp.Le(j, Nt.Flat.depth()), +len: {A.Els.len(es) == Nt.Flat.size(j) : Nat}, +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>},
  +kn: Kn(Nt.State.flat(s), ds, t, b, j, es, us), +fu: Fit(A.Olds.top(us, 2n+b)), h: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a))) -> Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Top.code(), Lt3(a, t, b, A.Olds.top(us, 2n+b))):
  match h:
    case Inl{+e}:
      +u = A.Olds.top(us, 2n+b)
      +o = At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw)
      +m0 = Lt3(a, t, b, u)
      +ea1 = {K.eq.nat(u, a, e) : {u == a : Nat}}
      +ee = {Ag.vers.top(us, es, 2n+b, a, ea, e, at) : {es == ea : List<&2, A.Row()>}}
      go.if(True{}, o, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Row.code(), Old.code(), m0, test.of(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Loc(o, m0), Nt.Wd.adr{u}, Nt.Wd.adr{a}, True{}, Ast.adr.loc(s, 6n, u, Loc(o, m0), {==}, fu), Ast.loc.exp(s, 4n, Loc(o, m0), Nt.Wd.adr{a}, {==}), O.some(Bool, Nat.is_eq(u, a), True{}, e)),
        new.at(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, t, ea, i, hw, args, (lt, (fit, ((%ee : {A.Els.len(_) == Nt.Flat.size(j) : Nat}; len), (dk, dj)))), kn, ea1, ee))
    case Inr{+e}:
      +u = A.Olds.top(us, 2n+b)
      +o = At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw)
      +m0 = Lt3(a, t, b, u)
      go.if(False{}, o, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Row.code(), Old.code(), m0, test.of(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Loc(o, m0), Nt.Wd.adr{u}, Nt.Wd.adr{a}, False{}, Ast.adr.loc(s, 6n, u, Loc(o, m0), {==}, fu), Ast.loc.exp(s, 4n, Loc(o, m0), Nt.Wd.adr{a}, {==}), O.some(Bool, Nat.is_eq(u, a), False{}, e)),
        go.old(o, m0, cnt.arr(a, s0, k, ou)))

# the block of the array
def adr.at(u: Nt.State, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +ls: List<&2, Nt.Wd>, +f: Fit(a)) -> {Nt.State.exp(u, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Con{Nt.Wd.arr{a, s0, k, ou}, ls}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), f)

def Head(+a: Nat, +s0: Nat, +k: Nat, +ea: List<&2, A.Row()>, +i: Nat) -> Data:
  Sp.And(Sp.Le(1n+i, Nt.Flat.size(k)), Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), Sp.Le(k, Nt.Flat.depth())))

def head.at(+q1: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +t: A.Sh, +ea: List<&2, A.Row()>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +head: Head(a, s0, k, ea, i), +mm: Al.Memory(ds, Nt.State.flat(s)), +bl: Ast.Block.of(Nt.State.flat(s), ds, t, b, j, es, us, a, ea),
  +is0: Al.Block.is(A.Blk{t, j, es, us}, b, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s))), +word: Ag.Word.at(ds, Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b))) -> Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Write.code(), Nil{}):
  (+lt, (+fit, dk0)) = head
  (+has, (+at, (+dj, (+len, (+top, (+sw, (+l3, fu0))))))) = bl
  ((((fsh, _), (fe, _)), (_, (_, (_, ein)))), (_, hi)) = is0
  (+ha, held0) = word
  +dk = {dk0 : Sp.Le(k, Nt.Flat.depth())}
  +u = A.Olds.top(us, 2n+b)
  +fu = {fu0 : Fit(u)}
  +held = {held0 : Al.Held(ds, a, 1n)}
  +f = Nt.State.flat(s)
  +end = A.Flat.end(f)
  +cap = {args.cap(s, ds, max, ii, i, v, hw, args) : Ft.Cap(Sp.Pages.most(), end)}
  +ina = {Al.held.in(ds, f, a, 1n, 1n+a, mm, held, K.le.refl(1n+a)) : Sp.Le(1n+a, end)}
  +l1 = {L.lin([b, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l3, Unit{}), {==}) : Sp.Le(1n+b, end)}
  +l0 = {L.lin([b, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], (l3, Unit{}), {==}) : Sp.Le(b, end)}
  +o = At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw)
  +m1 = {[Nt.Wd.adr{a}] : List<&2, Nt.Wd>}
  +m2 = {[Nt.Wd.adr{a}, A.Sh.wd(t, b)] : List<&2, Nt.Wd>}
  go.let(o, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Rt.Get(Rt.L(4n), Rt.Get(B(), Top.code())), Nil{}, Nt.Wd.adr{a}, adr.at(s, a, s0, k, ou, [nn, v, ii], Ft.below(a, end, cap, K.le.trans(a, 1n+a, end, L.le.up(1n, a), ina))),
    go.get(o, Rt.L(4n), Rt.Get(B(), Top.code()), m1, a, A.Sh.wd(t, b), Ast.loc.exp(s, 4n, Loc(o, m1), Nt.Wd.adr{a}, {==}), ina, ha,
      go.get(o, B(), Top.code(), m2, b, Nt.Wd.num{u}, b.at(s, Loc(o, m2), t, b, Ft.below(b, end, cap, l0), {==}), l1, top,
        top.at(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, t, ea, i, hw, args, lt, fit, dk, dj, len, at, (has, (fu, (l3, (sw, (hi, (ein, (fe, fsh))))))), fu, Ae.known(Nat.is_eq(u, a))))))

def blk.at(+q1: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, x: A.Blk, +t: A.Sh, +ea: List<&2, A.Row()>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +head: Head(a, s0, k, ea, i), +has: A.Dir.has(ds, b, x), +sh: {A.Blk.sh(x) == t : A.Sh}, +at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +word: Ag.Word.at(ds, Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(t, b))) -> Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Write.code(), Nil{}):
  match x:
    case A.Blk{+u, +j, +es, +us}:
      +f = Nt.State.flat(s)
      +end = A.Flat.end(f)
      +cap = {args.cap(s, ds, max, ii, i, v, hw, args) : Ft.Cap(Sp.Pages.most(), end)}
      +flat = {args.flat(s, ds, max, ii, i, v, hw, args) : A.Flat.is(f, ds, max)}
      +rd = {Ag.flat.reads(ds, f, max, cap, flat) : Ag.Reads(ds, f)}
      +is0 = {Ag.dir.is(ds, f, max, b, A.Blk{u, j, es, us}, flat, has) : Al.Block.is(A.Blk{u, j, es, us}, b, Nt.Flat.ws(f), end)}
      %sh : Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, _, ea, i, hw), Write.code(), Nil{})
      head.at(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, u, ea, i, hw, args, head, Ag.reads.memory(ds, f, rd), Ast.block.of(f, ds, u, b, j, es, us, a, ea, has, at, rd, is0), is0, (%Equal.sym(A.Sh, u, t, sh) : Ag.Word.at(ds, Nt.Flat.ws(f), a, A.Sh.wd(_, b)); word))
    case A.Gap{_}:
      K.none.some(List<&2, A.Row()>, Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Write.code(), Nil{}), ea, at)
    case A.Log{_, _}:
      K.none.some(List<&2, A.Row()>, Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Write.code(), Nil{}), ea, at)

# LAW: the code gives a new version of the array, or goes on with Rt.tree.down
def write.run(+q1: Nat, +a: Nat, +s0: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +t: A.Sh, +ea: List<&2, A.Row()>, +i: Nat, +hw: Nt.Wd, +args: Args(s, ds, max, ii, i, v, hw), +head: Head(a, s0, k, ea, i), sees: A.Dir.sees(ds, a, t, ea)) ->
  Hp.Ex(Nt.Res, u => Sp.And(D.Does(Write.code(), q1, [Nt.Wd.arr{a, s0, k, ou}, nn, v, ii], s, fs, u), Out(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), u))):
  (+b, (+x, (+has, (+sh, at0)))) = sees
  +at = {at0 : {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}}
  +f = Nt.State.flat(s)
  +ws = Nt.Flat.ws(f)
  +cap = {args.cap(s, ds, max, ii, i, v, hw, args) : Ft.Cap(Sp.Pages.most(), A.Flat.end(f))}
  +flat = {args.flat(s, ds, max, ii, i, v, hw, args) : A.Flat.is(f, ds, max)}
  +rd = {Ag.flat.reads(ds, f, max, cap, flat) : Ag.Reads(ds, f)}
  +in = {Al.memory.in(ds, f, Ag.reads.memory(ds, f, rd)) : A.Dir.in(ds, ws)}
  blk.at(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, b, x, t, ea, i, hw, args, head, has, sh, at, Ag.blk.word(x, ds, ws, in, a, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, ws, b, x, in, has), sh, at))
