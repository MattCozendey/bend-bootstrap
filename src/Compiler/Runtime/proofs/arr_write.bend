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
import ../../../Shared/proofs/lin.bend as L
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

def wr.has(ps: List<&2, Am.Put>, +s: Nt.State) -> Aw.Has(Nt.State.flat(s), ps, Nt.State.flat(Wr(ps, s))):
  match ps:
    case Nil{}:
      ({==}, {==})
    case Con{Am.Put{+x, +w}, +rest}:
      Af.has.then(Nt.State.flat(s), Nt.State.flat(Mark(s, x, w)), Nt.State.flat(Wr(rest, Mark(s, x, w))), [Am.Put{x, w}], rest, (+g = Ao.Wrote(Nt.State.flat(s), x, w); (Equal.cong(Nt.Wd, List<&2, Nt.Wd>, f => Nt.Flat.ws(f), Nt.State.flat(Mark(s, x, w)), g, Ao.flat.with(s, g)), Equal.cong(Nt.Wd, Nat, f => Nt.Flat.pages(f), Nt.State.flat(Mark(s, x, w)), g, Ao.flat.with(s, g)))), wr.has(rest, Mark(s, x, w)))

def wr.en(+ps: List<&2, Am.Put>, +s: Nt.State, +end: Nat, en: {end == A.Flat.end(Nt.State.flat(s)) : Nat}) -> {end == A.Flat.end(Nt.State.flat(Wr(ps, s))) : Nat}:
  Equal.trans(Nat, end, A.Flat.end(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(Wr(ps, s))), en, Equal.sym(Nat, A.Flat.end(Nt.State.flat(Wr(ps, s))), A.Flat.end(Nt.State.flat(s)), Aw.has.end(Nt.State.flat(s), Nt.State.flat(Wr(ps, s)), ps, wr.has(ps, s))))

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

def next.wr(ps: List<&2, Am.Put>, +s: Nt.State, +ls: List<&2, Nt.Wd>, +hw: Nt.Wd, h: Next.is(s, ls, hw)) -> Next.is(Wr(ps, s), ls, hw):
  match ps:
    case Nil{}:
      h
    case Con{Am.Put{+x, +w}, +rest}:
      next.wr(rest, Mark(s, x, w), ls, hw, {\{Nt.State: _ => _ => _ => _ => _ => h2 => h2; \{}} : @s2: Nt.State -> @h2: Next.is(s2, ls, hw) -> Next.is(Ao.With(s2, Ao.Wrote(Nt.State.flat(s), x, w)), ls, hw)}(s, h))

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

# the address of the new entry of the log, once
def Lets.code() -> Nt.Ins:
  Nt.Ins.let{Rt.Adr(0n, Rt.L(10n)), Rt.Put(Rt.L(13n), Rt.L(5n), Rt.Put(Q(1n), Rt.Num(Rt.L(4n)), Rt.Put(Q(2n), I(), Rt.Put(Q(3n), Rt.L(12n), Rt.Put(C(2n), More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code())))))))}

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
    case Nt.Wd.arr{_, _, k, _}:
      Nt.Number.wd(Nt.Number.u32{U32.from_nat(Nt.Flat.size(k))})
    case _:
      Nt.Wd.none{}

def Counts(+w: Nt.Wd) -> Data:
  {Nt.Op.run(Nt.Op.count{}, w, Nt.Wd.none{}) == Some{Cnt(w)} : Maybe<&2, Nt.Wd>}

def cnt.arr(+a: Nat, +s0: Nat, +k: Nat, +ou: Bool) -> Counts(Nt.Wd.arr{a, s0, k, ou}):
  {\{U32: _ => {==}; \{}} : @u2: U32 -> {Maybe.bind(&2, Nt.Wd, Nt.Wd, Some{Nt.Number.wd(Nt.Number.u32{u2})}, w => Nt.Wd.fit(w)) == Some{Nt.Number.wd(Nt.Number.u32{u2})} : Maybe<&2, Nt.Wd>}}(U32.from_nat(Nt.Flat.size(k)))

# the function that goes on
def Down.run(+q: Nat, +w: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.tree.down()}, [w, Cnt(w), ii, v, Nt.Wd.nil{}], s, fs)

type Case is Data:
  Case{q: Nat, w: Nt.Wd, nn: Nt.Wd, ii: Nt.Wd, v: Nt.Wd, s: Nt.State, fs: List<&2, Nt.Fun>, ds: List<&2, A.Blk>, max: Nat, k: Nat, z: Sp.Tree, hw: Nt.Wd}

# a new version, which stands for the tree z
def New(x: Case, +u: Nt.Res) -> Data:
  match x:
    case Case{_, _, _, _, _, +s, _, +ds, +max, +k, +z, +hw}:
      Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Hp.Ex(Nat, a => Sp.And({u == Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, Nt.State.set(t, Nt.Reg.hp(), hw)} : Nt.Res},
        Sp.And(As.Moves(s, t), Sp.And(A.Flat.is(Nt.State.flat(t), xs, max), Sp.And(A.Dir.after(ds, xs), Sp.And(Next.is(t, Nil{}, hw), A.Arr(xs, a, 0n, k, z)))))))))

def Out(x: Case, +u: Nt.Res) -> Data:
  match x:
    case Case{+q, +w, +nn, +ii, +v, +s, +fs, +ds, +max, +k, +z, +hw}:
      Sp.Alt({u == Down.run(q, w, ii, v, s, fs) : Nt.Res}, New(x, u))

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
    case Case{+q, +w, +nn, +ii, +v, +s, +fs, _, _, _, _, _}:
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
      Ao.op.at(Nt.Op.plus{}, Nt.State.exp(u, B(), ls), Some{Nt.Wd.num{n}}, Nt.Wd.adr{b}, Nt.Wd.num{n}, Some{Nt.Wd.adr{Nat.add(n, b)}}, e, {==}, Ao.plus(b, n, Nat.add(n, b), {==}, f))

def i.at(u: Nt.State, +ls: List<&2, Nt.Wd>, +ii: Nt.Wd, +i: Nat, +ni: Aq.Num.is(ii, i), +h: {Nt.Wds.get(ls, 3n) == Some{ii} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(u, I(), ls) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.num{}, Nt.Wds.get(ls, 3n), Some{Nt.Wd.none{}}, ii, Nt.Wd.none{}, Some{Nt.Wd.num{i}}, h, {==}, ni)

def Num2(+ls: List<&2, Nt.Wd>, +j: Nat, +n: Nat) -> Data:
  {Nt.Wds.get(ls, j) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}

def sum.at(u: Nt.State, +ls: List<&2, Nt.Wd>, +c: Nat, +m: Nat, +h: Num2(ls, 8n, c), +g: Num2(ls, 9n, m), +f: {Nt.Nat.fits(Nat.add(m, c)) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Add(Rt.L(8n), Rt.L(9n)), ls) == Some{Nt.Wd.num{Nat.add(m, c)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.add{}, Nt.Wds.get(ls, 8n), Nt.Wds.get(ls, 9n), Nt.Wd.num{c}, Nt.Wd.num{m}, Some{Nt.Wd.num{Nat.add(m, c)}}, h, g, Ao.add(c, m, Nat.add(m, c), {==}, f))

def test.of(u: Nt.State, +o: Nt.Test, +e: Nt.Exp, +f: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Nt.Wd, +y: Nt.Wd, +b: Bool, +h: {Nt.State.exp(u, e, ls) == Some{x} : Maybe<&2, Nt.Wd>}, +g: {Nt.State.exp(u, f, ls) == Some{y} : Maybe<&2, Nt.Wd>}, +t: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Nt.State.test(u, o, e, f, ls) == Some{b} : Maybe<&2, Bool>}:
  match u h g:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} +e1 +e2:
      +u1 = {u : Nt.State}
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

# the local j is the address q: then j + k is the address k + q
def adr.plus(u: Nt.State, +j: Nat, +q: Nat, +k: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, +fk: {Nt.Nat.fits(Nat.add(k, q)) == True{} : Bool}) -> {Nt.State.exp(u, Rt.Plus(Rt.L(j), Rt.N(k)), ls) == Some{Nt.Wd.adr{Nat.add(k, q)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.plus{}, Nt.Wds.get(ls, j), Some{Nt.Wd.num{k}}, Nt.Wd.adr{q}, Nt.Wd.num{k}, Some{Nt.Wd.adr{Nat.add(k, q)}}, h, {==}, Ao.plus(q, k, Nat.add(k, q), {==}, fk))

# the facts of the numbers
def Low(+b: Nat, +a: Nat, +i: Nat, +c: Nat, +q: Nat, +x: Nat, +end: Nat) -> Data:
  Sp.And(Sp.Le(4n+q, end), Sp.And(Sp.Le(3n+c, end), Sp.And(Sp.Le(3n+b, end), Sp.And(Sp.Le(1n+x, end), Sp.And(Fit(a), Ft.Cap(Sp.Pages.most(), end))))))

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
      K.ff({r == [A.Row.head(r)] : A.Row()}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 1n), 0n, 1n, h))
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, +rest}}:
      K.ff({r == [A.Row.head(r)] : A.Row()}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 1n), 2n+List.length(&2, Nt.Wd, rest), 1n, h))

# the locals before the element is known
def Lm(+t: A.Sh, +b: Nat, +a: Nat, more: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{a}, more}}}

def The(+q1: Nat, +k: Nat, +ou: Bool, +nn: Nt.Wd, +ii: Nt.Wd, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +b: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +hw: Nt.Wd) -> Case:
  At(q1, A.Olds.top(us, 2n+b), 0n, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw)

# the old element, and that the block ends in the memory
def El(+f: Nt.Wd, +b: Nat, +es: List<&2, A.Row()>, +i: Nat) -> Data:
  Hp.Ex(Nt.Wd, w0 => Sp.And({A.Els.get(es, i) == Some{[w0]} : Maybe<&2, A.Row()>}, Sp.And(A.Is(Nt.Flat.ws(f), Nat.add(i, 3n+b), w0), Sp.And(Sp.Le(1n+Nat.add(i, 3n+b), A.Flat.end(f)), Sp.Le(3n+b, A.Flat.end(f))))))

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
          O.some(Bool, Nat.is_eq(c, 0n), False{}, {\{Zero: l7 => K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, l7); \{Succ: _ => _ => {==}; \{}}} : @c2: Nat -> @low4: Sp.Le(8n, c2) -> {Nat.is_eq(c2, 0n) == False{} : Bool}}(c, {\{Tuple: _ => \{Tuple: low => _ => low; \{}}; \{}} : @h4: Al.Block.is(A.Log{m, vs}, c, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s))) -> Sp.Le(8n, c)}(at)))),
          {\{Tuple: +w1704 => \{Tuple: +w1705 => \{Tuple: +w1706 => \{Tuple: +cap0 => +flat3 => \{Tuple: +w1707 => \{Tuple: +w1708 => \{Tuple: +w1709 => \{Tuple: +w1710 => +fa0 => \{Tuple: +w0 => \{Tuple: +get => \{Tuple: +isw => \{Tuple: +l4 => +l3 => \{Tuple: \{Tuple: \{Tuple: fine0 => _ => \{Tuple: _ => \{Tuple: +i1 => \{Tuple: +i2 => _ => \{Tuple: _ => hi0 => (+f = Nt.State.flat(s); +end = A.Flat.end(f); +cap = {cap0 : Ft.Cap(Sp.Pages.most(), end)}; +fa = {fa0 : Fit(A.Olds.top(us, 2n+b))}; +q = A.Ents.end(vs, c); +fine = {fine0 : Sp.Le(q, 3n+Nat.add(m, c))}; +hi = {hi0 : Sp.Le(Nat.add(3n+m, c), end)}; +t = A.Sh.one(); +a = A.Olds.top(us, 2n+b); +n = Nt.Flat.size(k); +o4 = The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw); +m13 = Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}]); +m2 = Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}]); +m3 = Lm(t, b, a, [Nt.Wd.num{n}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q}]); +l2 = {L.le([m, c, end], [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, (hi, {==})) : Sp.Le(3n+c, end)}; +c1 = {L.le([c, end], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, (l2, {==})) : Sp.Le(2n+c, end)}; +c0 = {L.le([c, end], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (l2, {==})) : Sp.Le(1n+c, end)}; +fc = {Ft.below(c, end, cap, L.le([c, end], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (l2, {==}))) : Fit(c)}; +fe = {Ft.near(Nat.add(4n, q), end, cap, Alo.near.sum(4n, q, m, c, end, U32.to_nat(Sp.Ask.most()), Alo.few.ask(4n, {==}), fine, hi)) : Fit(4n+q)}; go.get(o4, C(1n), Rt.Get(C(2n), Rt.Lt(Rt.Add(Rt.L(8n), Rt.L(9n)), More(), Old.code(), El.code())), m13, 1n+c, Nt.Wd.num{3n+m}, Ast.adr.more(s, 8n, c, 1n, Loc(o4, m13), Ast.adr.loc(s, 8n, c, Loc(o4, m13), {==}, fc), Ft.below(1n+c, end, cap, c0)), c1, i1, go.get(o4, C(2n), Rt.Lt(Rt.Add(Rt.L(8n), Rt.L(9n)), More(), Old.code(), El.code()), m2, 2n+c, Nt.Wd.num{q}, Ast.adr.more(s, 8n, c, 2n, Loc(o4, m2), Ast.adr.loc(s, 8n, c, Loc(o4, m2), {==}, fc), Ft.below(2n+c, end, cap, c1)), l2, i2, {\{Inl: +room => (+q3 = A.Ents.end(vs, c); +end3 = A.Flat.end(Nt.State.flat(s)); +z2 = Nat.add(3n+m, c); +o3 = The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw); +m32 = Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q3}]); +l = Loc(o3, m32); go.if(False{}, o3, Nt.Test.lt{}, Rt.Add(Rt.L(8n), Rt.L(9n)), More(), Old.code(), El.code(), m32, test.of(s, Nt.Test.lt{}, Rt.Add(Rt.L(8n), Rt.L(9n)), More(), l, Nt.Wd.num{z2}, Nt.Wd.num{4n+q3}, False{}, sum.at(s, l, c, 3n+m, {==}, {==}, Ft.below(z2, end3, cap, hi)), Ast.add.loc(s, 10n, q3, 4n, l, {==}, fe), O.less.no(z2, 4n+q3, room)), {\{Tuple: +next => \{Tuple: +ni => \{Tuple: +rv => \{Tuple: cap03 => flat2 => \{Tuple: +has => \{Tuple: +lt => \{Tuple: +len => \{Tuple: +deep => fa02 => \{Tuple: +w1701 => \{Tuple: +w1702 => \{Tuple: +l33 => \{Tuple: +l43 => +w1703 => (+f2 = Nt.State.flat(s); +end2 = A.Flat.end(f2); +cap3 = {cap03 : Ft.Cap(Sp.Pages.most(), end2)}; +fa3 = {fa02 : Fit(A.Olds.top(us, 2n+b))}; +a22 = A.Olds.top(us, 2n+b); +q2 = A.Ents.end(vs, c); +x = Nat.add(i, 3n+b); +n2 = Nt.Flat.size(k); +t3 = A.Sh.one(); +o2 = The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw); +m6 = Lm(t3, b, a22, [Nt.Wd.num{n2}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q2}]); +m7 = Lm(t3, b, a22, [Nt.Wd.num{n2}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q2}, Nt.Wd.adr{x}]); +l6 = Loc(o2, m6); +fb = {Ft.below(b, end2, cap3, L.le([b, end2], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (l33, {==}))) : Fit(b)}; +fx = {Ft.below(x, end2, cap3, L.le([x, end2], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (l43, {==}))) : Fit(x)}; +p5 = Ents.puts(t3, b, a22, i, w0, c, q2); +ps = Au.Then(p5, Last.puts(b, v, x, q2)); +u = {Nt.Res.ret{Nt.Wd.arr{q2, 0n, k, True{}}, Nt.State.set(Wr(ps, s), Nt.Reg.hp(), hw)} : Nt.Res}; +h2 = {(%Equal.sym(Nat, Nat.mul(i, 1n), i, Gn.mul.one(i)) : Aw.Has(Nt.State.flat(Wr(p5, s)), Last.puts(b, v, Nat.add(_, 3n+b), q2), Nt.State.flat(Wr(Last.puts(b, v, Nat.add(i, 3n+b), q2), Wr(p5, s)))); wr.has(Last.puts(b, v, x, q2), Wr(p5, s))) : Aw.Has(Nt.State.flat(Wr(p5, s)), Au.Newer(1n, b, i, [v], q2), Nt.State.flat(Wr(ps, s)))}; go.let(o2, Rt.Plus(Rt.Plus(B(), Rt.N(3n)), I()), Rt.Get(Rt.L(11n), Lets.code()), m6, Nt.Wd.adr{x}, {\{Nt.State: +m12 => +g1 => +p1 => +x1 => +o1 => +e1 => +e2 => (+u1 = {Nt.State{m12, g1, p1, x1, o1} : Nt.State}; Ao.op.at(Nt.Op.plus{}, Nt.State.exp(u1, Rt.Plus(B(), Rt.N(3n)), l6), Nt.State.exp(u1, I(), l6), Nt.Wd.adr{3n+b}, Nt.Wd.num{i}, Some{Nt.Wd.adr{Nat.add(i, 3n+b)}}, e1, e2, Ao.plus(3n+b, i, Nat.add(i, 3n+b), {==}, fx))); \{}} : @u2: Nt.State -> @+h3: {Nt.State.exp(u2, Rt.Plus(B(), Rt.N(3n)), l6) == Some{Nt.Wd.adr{3n+b}} : Maybe<&2, Nt.Wd>} -> @+g2: {Nt.State.exp(u2, I(), l6) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>} -> {Nt.State.exp(u2, Rt.Plus(Rt.Plus(B(), Rt.N(3n)), I()), l6) == Some{Nt.Wd.adr{Nat.add(i, 3n+b)}} : Maybe<&2, Nt.Wd>}}(s, b.more(s, l6, 3n, b, b.at(s, l6, t3, b, fb, {==}), Ft.below(3n+b, end2, cap3, l33)), i.at(s, l6, ii, i, ni, {==})), go.get(o2, Rt.L(11n), Lets.code(), m7, x, w0, Ast.loc.exp(s, 11n, Loc(o2, m7), Nt.Wd.adr{x}, {==}), l43, isw, (u, ({\{Tuple: +l1 => \{Tuple: +l22 => \{Tuple: +l32 => \{Tuple: +l42 => \{Tuple: +fa2 => cap02 => (+cap2 = {cap02 : Ft.Cap(Sp.Pages.most(), end2)}; +w = {Nt.Wd.arr{a22, 0n, k, ou} : Nt.Wd}; +l0 = Lw(w, nn, ii, v, t3, b, a22, Nt.Flat.size(k), [Nt.Wd.num{c}, Nt.Wd.num{(3n+m)}, Nt.Wd.num{q2}, Nt.Wd.adr{x}, w0]); +l5 = Lw(w, nn, ii, v, t3, b, a22, Nt.Flat.size(k), [Nt.Wd.num{c}, Nt.Wd.num{(3n+m)}, Nt.Wd.num{q2}, Nt.Wd.adr{x}, w0, Nt.Wd.adr{q2}]); +r = {Nt.Res.ret{Nt.Wd.arr{q2, 0n, k, True{}}, Nt.State.set(Wr(Au.Then(Ents.puts(t3, b, a22, i, w0, c, q2), Last.puts(b, v, x, q2)), s), Nt.Reg.hp(), hw)} : Nt.Res}; +p12 = {[Am.Put{q2, A.Sh.wd(t3, b)}] : List<&2, Am.Put>}; +p2 = {Con{Am.Put{q2, A.Sh.wd(t3, b)}, [Am.Put{1n+q2, Nt.Wd.num{a22}}]} : List<&2, Am.Put>}; +p3 = {Con{Am.Put{q2, A.Sh.wd(t3, b)}, Con{Am.Put{1n+q2, Nt.Wd.num{a22}}, [Am.Put{2n+q2, Nt.Wd.num{i}}]}} : List<&2, Am.Put>}; +p4 = Au.Entry(A.Ent{t3, b, a22, i, [w0]}, q2); +p52 = Ents.puts(t3, b, a22, i, w0, c, q2); +p6 = Au.Then(p52, [Am.Put{x, v}]); +p7 = Au.Then(p52, Last.puts(b, v, x, q2)); +fq4 = {Ft.below(4n+q2, end2, cap2, l1) : Fit(4n+q2)}; +fq = {Ft.below(q2, end2, cap2, L.le([q2, end2], [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (l1, {==}))) : Fit(q2)}; +i12 = {L.le([q2, end2], [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, (l1, {==})) : Sp.Le(2n+q2, end2)}; +i0 = {L.le([q2, end2], [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (l1, {==})) : Sp.Le(1n+q2, end2)}; +i22 = {L.le([q2, end2], [L.F{L.P{L.C{4n}, L.V{0n}}, L.V{1n}}], L.P{L.C{3n}, L.V{0n}}, L.V{1n}, (l1, {==})) : Sp.Le(3n+q2, end2)}; +fb2 = {Ft.below(b, end2, cap2, L.le([b, end2], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (l32, {==}))) : Fit(b)}; +ib = {L.le([b, end2], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (l32, {==})) : Sp.Le(1n+b, end2)}; +fc3 = {Ft.below(c, end2, cap2, L.le([c, end2], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (l22, {==}))) : Fit(c)}; +fc2 = {Ft.below(2n+c, end2, cap2, L.le([c, end2], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, (l22, {==}))) : Fit(2n+c)}; (Nt.Wd.adr{q2}, (Ast.adr.loc(s, 10n, q2, l0, {==}, fq), put.does(s, q1, Rt.L(13n), Rt.L(5n), Rt.Put(Q(1n), Rt.Num(Rt.L(4n)), Rt.Put(Q(2n), I(), Rt.Put(Q(3n), Rt.L(12n), Rt.Put(C(2n), More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code())))))), l5, fs, r, q2, A.Sh.wd(t3, b), end2, {==}, Ast.loc.exp(s, 13n, l5, Nt.Wd.adr{q2}, {==}), Ast.loc.exp(s, 5n, l5, A.Sh.wd(t3, b), {==}), i0, put.does(Wr(p12, s), q1, Q(1n), Rt.Num(Rt.L(4n)), Rt.Put(Q(2n), I(), Rt.Put(Q(3n), Rt.L(12n), Rt.Put(C(2n), More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code()))))), l5, fs, r, 1n+q2, Nt.Wd.num{a22}, end2, wr.en(p12, s, end2, {==}), adr.plus(Wr(p12, s), 13n, q2, 1n, l5, {==}, Ft.below(1n+q2, end2, cap2, i0)), Ast.num.loc(Wr(p12, s), 4n, a22, l5, {==}, fa2), i12, put.does(Wr(p2, s), q1, Q(2n), I(), Rt.Put(Q(3n), Rt.L(12n), Rt.Put(C(2n), More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code())))), l5, fs, r, 2n+q2, Nt.Wd.num{i}, end2, wr.en(p2, s, end2, {==}), adr.plus(Wr(p2, s), 13n, q2, 2n, l5, {==}, Ft.below(2n+q2, end2, cap2, i12)), i.at(Wr(p2, s), l5, ii, i, ni, {==}), i22, put.does(Wr(p3, s), q1, Q(3n), Rt.L(12n), Rt.Put(C(2n), More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code()))), l5, fs, r, 3n+q2, w0, end2, wr.en(p3, s, end2, {==}), adr.plus(Wr(p3, s), 13n, q2, 3n, l5, {==}, Ft.below(3n+q2, end2, cap2, i22)), Ast.loc.exp(Wr(p3, s), 12n, l5, w0, {==}), l1, put.does(Wr(p4, s), q1, C(2n), More(), Rt.Put(Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code())), l5, fs, r, 2n+c, Nt.Wd.num{4n+q2}, end2, wr.en(p4, s, end2, {==}), Ast.adr.more(Wr(p4, s), 8n, c, 2n, l5, Ast.adr.loc(Wr(p4, s), 8n, c, l5, {==}, fc3), fc2), Ast.add.loc(Wr(p4, s), 10n, q2, 4n, l5, {==}, fq4), l22, put.does(Wr(p52, s), q1, Rt.L(11n), Rt.L(2n), Rt.Put(B(), Rt.L(10n), End.code()), l5, fs, r, x, v, end2, wr.en(p52, s, end2, {==}), Ast.loc.exp(Wr(p52, s), 11n, l5, Nt.Wd.adr{x}, {==}), Ast.loc.exp(Wr(p52, s), 2n, l5, v, {==}), l42, put.does(Wr(p6, s), q1, B(), Rt.L(10n), End.code(), l5, fs, r, b, Nt.Wd.num{q2}, end2, wr.en(p6, s, end2, {==}), b.at(Wr(p6, s), l5, t3, b, fb2, {==}), Ast.loc.exp(Wr(p6, s), 10n, l5, Nt.Wd.num{q2}, {==}), ib, (+t2 = Nt.State.set(Wr(p7, s), Nt.Reg.hp(), hw); (hw, (next.wr(p7, s, l5, hw, {\{Nt.State: _ => _ => _ => _ => _ => h22 => h22; \{}} : @s2: Nt.State -> @h22: Next.is(s2, Nil{}, hw) -> Next.is(s2, l5, hw)}(s, next)), (Nt.Wd.arr{q2, 0n, k, True{}}, ({\{Nt.State: _ => _ => _ => _ => _ => Ao.op.at(Nt.Op.arr{}, Nt.Wds.get(Con{w, Con{nn, Con{v, Con{ii, Con{Nt.Wd.adr{a22}, Con{A.Sh.wd(t3, b), Con{Nt.Wd.num{a22}, Con{Nt.Wd.num{Nt.Flat.size(k)}, [Nt.Wd.num{c}, Nt.Wd.num{(3n+m)}, Nt.Wd.num{q2}, Nt.Wd.adr{x}, w0, Nt.Wd.adr{q2}]}}}}}}}}, 13n), Nt.Wds.get(Con{w, Con{nn, Con{v, Con{ii, Con{Nt.Wd.adr{a22}, Con{A.Sh.wd(t3, b), Con{Nt.Wd.num{a22}, Con{Nt.Wd.num{Nt.Flat.size(k)}, [Nt.Wd.num{c}, Nt.Wd.num{(3n+m)}, Nt.Wd.num{q2}, Nt.Wd.adr{x}, w0, Nt.Wd.adr{q2}]}}}}}}}}, 7n), Nt.Wd.adr{q2}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nt.Wd.arr{q2, 0n, k, True{}}}, {==}, {==}, An.whole(q2, k, deep, Ft.eight(q2, end2, cap2, i0))); \{}} : @u22: Nt.State -> {Nt.State.exp(u22, Nt.Exp.op{Nt.Op.arr{}, Rt.L(13n), Rt.L(7n)}, Con{w, Con{nn, Con{v, Con{ii, Con{Nt.Wd.adr{a22}, Con{A.Sh.wd(t3, b), Con{Nt.Wd.num{a22}, Con{Nt.Wd.num{Nt.Flat.size(k)}, [Nt.Wd.num{c}, Nt.Wd.num{(3n+m)}, Nt.Wd.num{q2}, Nt.Wd.adr{x}, w0, Nt.Wd.adr{q2}]}}}}}}}}) == Some{Nt.Wd.arr{q2, 0n, k, True{}}} : Maybe<&2, Nt.Wd>}}(t2), {==}))))))))))))))); \{}}; \{}}; \{}}; \{}}; \{}} : @low2: Low(b, a22, i, c, q2, x, end2) -> D.Does(Lets.code(), q1, Lw(Nt.Wd.arr{a22, 0n, k, ou}, nn, ii, v, t3, b, a22, Nt.Flat.size(k), [Nt.Wd.num{c}, Nt.Wd.num{(3n+m)}, Nt.Wd.num{q2}, Nt.Wd.adr{x}, w0]), s, fs, Nt.Res.ret{Nt.Wd.arr{q2, 0n, k, True{}}, Nt.State.set(Wr(Au.Then(Ents.puts(t3, b, a22, i, w0, c, q2), Last.puts(b, v, x, q2)), s), Nt.Reg.hp(), hw)})}((w1701, (w1702, (l33, (l43, w1703))))), Inr{new.of(s, ds, max, k, Put.tree(k, i, v, t3, 0n, es), hw, q1, Nt.Wd.arr{a22, 0n, k, ou}, nn, ii, v, fs, ps, b, es, us, q2, i, w0, lt, len, next, {==}, Ast.mem.push(f2, Nt.State.flat(Wr(p5, s)), Nt.State.flat(Wr(ps, s)), ds, max, c, m, vs, b, t3, k, es, us, i, [w0], [v], wr.has(p5, s), h2, rv, {==}, (flat3, (hc, room)), (has, (get, lt))))}))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+args2: Args(s, ds, max, ii, i, v, hw) -> @+blk2: Blk(ds, Nt.State.flat(s), b, k, es, us, i) -> @+low3: Low(b, A.Olds.top(us, 2n+b), i, c, A.Ents.end(vs, c), Nat.add(i, 3n+b), A.Flat.end(Nt.State.flat(s))) -> Goal(The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw), El.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{A.Ents.end(vs, c)}]))}((w1704, (w1705, (w1706, (cap0, flat3)))), (w1707, (w1708, (w1709, (w1710, fa0)))), (K.le.trans(4n+q3, z2, end3, room, hi), (l2, (l3, (l4, (fa, cap)))))))); \{Inr: +none => (+q3 = A.Ents.end(vs, c); +end3 = A.Flat.end(Nt.State.flat(s)); +z2 = Nat.add(3n+m, c); +o3 = The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw); +m32 = Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{q3}]); +l = Loc(o3, m32); go.if(True{}, o3, Nt.Test.lt{}, Rt.Add(Rt.L(8n), Rt.L(9n)), More(), Old.code(), El.code(), m32, test.of(s, Nt.Test.lt{}, Rt.Add(Rt.L(8n), Rt.L(9n)), More(), l, Nt.Wd.num{z2}, Nt.Wd.num{4n+q3}, True{}, sum.at(s, l, c, 3n+m, {==}, {==}, Ft.below(z2, end3, cap, hi)), Ast.add.loc(s, 10n, q3, 4n, l, {==}, fe), O.less.yes(z2, 4n+q3, none)), go.old(o3, m32, cnt.arr(A.Olds.top(us, 2n+b), 0n, k, ou)))); \{}}} : @cmp2: Sp.Alt(Sp.Le(4n+A.Ents.end(vs, c), Nat.add(3n+m, c)), Sp.Le(1n+Nat.add(3n+m, c), 4n+A.Ents.end(vs, c))) -> Goal(The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw), Rt.Lt(Rt.Add(Rt.L(8n), Rt.L(9n)), More(), Old.code(), El.code()), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}, Nt.Wd.num{3n+m}, Nt.Wd.num{A.Ents.end(vs, c)}]))}(M.le.or(4n+A.Ents.end(vs, c), Nat.add(3n+m, c)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+args3: Args(s, ds, max, ii, i, v, hw) -> @+blk3: Blk(ds, Nt.State.flat(s), b, k, es, us, i) -> @+el2: El(Nt.State.flat(s), b, es, i) -> @at2: Al.Block.is(A.Log{m, vs}, c, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s))) -> Goal(The(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw), Log.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{c}]))}((a1, (a2, (a3, (a4, flat)))), blk, el, at)))

# the test whether the array is the whole block
def args.flat(+s: Nt.State, +ds: List<&2, A.Blk>, +max: Nat, +ii: Nt.Wd, +i: Nat, +v: Nt.Wd, +hw: Nt.Wd, args: Args(s, ds, max, ii, i, v, hw)) -> A.Flat.is(Nt.State.flat(s), ds, max):
  (_, (_, (_, (_, x)))) = args
  x

def args.cap(+s: Nt.State, +ds: List<&2, A.Blk>, +max: Nat, +ii: Nt.Wd, +i: Nat, +v: Nt.Wd, +hw: Nt.Wd, args: Args(s, ds, max, ii, i, v, hw)) -> Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(s))):
  (_, (_, (_, (x, _)))) = args
  x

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
        (%ej : Goal(At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Chunk.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(_)}])); %e0 : Goal(At(q1, A.Olds.top(us, 2n+b), _, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Chunk.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), [Nt.Wd.num{Nt.Flat.size(k)}])); chunk.at(q1, k, ou, nn, ii, v, s, fs, ds, max, b, es, us, i, hw, args, ((%Equal.sym(Nat, k, j, ej) : A.Dir.has(ds, b, A.Blk{A.Sh.one(), _, es, us}); has), (lt, (lk, (dk, fa)))), el, Alo.flat.chunk(Nt.State.flat(s), ds, max, args.flat(s, ds, max, ii, i, v, hw, args)))))
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+dk, _}}}} Inr{+e}:
      +a = A.Olds.top(us, 2n+b)
      +o = At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw)
      +m1 = Lm(A.Sh.one(), b, a, [Nt.Wd.num{Nt.Flat.size(j)}])
      +w = {Nt.Wd.arr{a, s0, k, ou} : Nt.Wd}
      go.if(False{}, o, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(7n), Chunk.code(), Old.code(), m1, test.of(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(7n), Loc(o, m1), Nt.Wd.num{Nt.Flat.size(k)}, Nt.Wd.num{Nt.Flat.size(j)}, False{}, Ast.cw.of(s, s, w, Nt.Flat.size(k), [nn, v, ii, Nt.Wd.adr{a}, A.Sh.wd(A.Sh.one(), b), Nt.Wd.num{a}, Nt.Wd.num{Nt.Flat.size(j)}], Ast.count.w(s, a, s0, k, ou, dk)), Ast.loc.exp(s, 7n, Loc(o, m1), Nt.Wd.num{Nt.Flat.size(j)}, {==}), O.some(Bool, Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), False{}, e)),
        go.old(o, m1, cnt.arr(a, s0, k, ou)))

# the test whether the elements are scalars
def Kn(+f: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>) -> Data:
  Sp.And(A.Dir.has(ds, b, A.Blk{t, j, es, us}), Sp.And(Fit(A.Olds.top(us, 2n+b)), Sp.And(Sp.Le(3n+b, A.Flat.end(f)), Sp.And(A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{Nt.Flat.size(j)}), Sp.And(Sp.Le(Nat.add(A.Block.size(A.Sh.r(t), Nt.Flat.size(j)), b), A.Flat.end(f)), Sp.And(A.Els.in(A.Sh.r(t), es, Nt.Flat.ws(f), 3n+b), Sp.And(A.Els.fine(A.Sh.r(t), es), A.Sh.fine(t))))))))

def data.test(+u: Nt.State, +ls: List<&2, Nt.Wd>, +k: List<&2, Word(8n)>, +r: Nat, +b: Bool, +n: Nat, +h: {Nt.Wds.get(ls, 5n) == Some{A.Sh.wd(A.Sh{k, r, b}, n)} : Maybe<&2, Nt.Wd>}, +g: {Nt.Test.run(Nt.Test.data{}, A.Sh.wd(A.Sh{k, r, b}, n), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) -> {Nt.State.test(u, Nt.Test.data{}, Rt.L(5n), Sl.Exp.any(), ls) == Some{b} : Maybe<&2, Bool>}:
  test.of(u, Nt.Test.data{}, Rt.L(5n), Sl.Exp.any(), ls, A.Sh.wd(A.Sh{k, r, b}, n), Nt.Wd.none{}, b, Ast.loc.exp(u, 5n, ls, A.Sh.wd(A.Sh{k, r, b}, n), h), imm.at(u, Nt.Wd.none{}, ls), g)

# the test whether the array is the newest version of its block
def Lt3(+a: Nat, +t: A.Sh, +b: Nat, +u: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{u}]

def Head(+a: Nat, +s0: Nat, +k: Nat, +ea: List<&2, A.Row()>, +i: Nat) -> Data:
  Sp.And(Sp.Le(1n+i, Nt.Flat.size(k)), Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), s0), A.Els.len(ea)), Sp.Le(k, Nt.Flat.depth())))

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
  {\{A.Blk: +u5 => +j => +es => +us => +has4 => +sh2 => +at3 => (+f3 = Nt.State.flat(s); +end = A.Flat.end(f3); +cap4 = {args.cap(s, ds, max, ii, i, v, hw, args) : Ft.Cap(Sp.Pages.most(), end)}; +flat2 = {args.flat(s, ds, max, ii, i, v, hw, args) : A.Flat.is(f3, ds, max)}; +rd2 = {Ag.flat.reads(ds, f3, max, cap4, flat2) : Ag.Reads(ds, f3)}; +is0 = {Ag.dir.is(ds, f3, max, b, A.Blk{u5, j, es, us}, flat2, has4) : Al.Block.is(A.Blk{u5, j, es, us}, b, Nt.Flat.ws(f3), end)}; %sh2 : Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, _, ea, i, hw), Write.code(), Nil{}); {\{Tuple: +lt => \{Tuple: +fit => dk0 => \{Tuple: +has3 => \{Tuple: +at2 => \{Tuple: +dj => \{Tuple: +len => \{Tuple: +top => \{Tuple: +sw => \{Tuple: +l3 => fu0 => \{Tuple: \{Tuple: \{Tuple: \{Tuple: fsh => _ => \{Tuple: fe => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => ein => \{Tuple: _ => hi => \{Tuple: +ha => held0 => (+dk = {dk0 : Sp.Le(k, Nt.Flat.depth())}; +u4 = A.Olds.top(us, 2n+b); +fu = {fu0 : Fit(u4)}; +held = {held0 : Al.Held(ds, a, 1n)}; +f2 = Nt.State.flat(s); +end3 = A.Flat.end(f2); +cap3 = {args.cap(s, ds, max, ii, i, v, hw, args) : Ft.Cap(Sp.Pages.most(), end3)}; +ina = {Al.held.in(ds, f2, a, 1n, 1n+a, Ag.reads.memory(ds, f3, rd2), held, K.le.refl(1n+a)) : Sp.Le(1n+a, end3)}; +l1 = {L.le([b, end3], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (l3, {==})) : Sp.Le(1n+b, end3)}; +l0 = {L.le([b, end3], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (l3, {==})) : Sp.Le(b, end3)}; +o = At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, u5, ea, i, hw); +m1 = {[Nt.Wd.adr{a}] : List<&2, Nt.Wd>}; +m2 = {[Nt.Wd.adr{a}, A.Sh.wd(u5, b)] : List<&2, Nt.Wd>}; go.let(o, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Rt.Get(Rt.L(4n), Rt.Get(B(), Top.code())), Nil{}, Nt.Wd.adr{a}, {\{Nt.State: _ => _ => _ => _ => _ => O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), Ft.below(a, end3, cap3, K.le.trans(a, 1n+a, end3, L.le.up(1n, a), ina))); \{}} : @u3: Nt.State -> {Nt.State.exp(u3, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Con{Nt.Wd.arr{a, s0, k, ou}, [nn, v, ii]}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}}(s), go.get(o, Rt.L(4n), Rt.Get(B(), Top.code()), m1, a, A.Sh.wd(u5, b), Ast.loc.exp(s, 4n, Loc(o, m1), Nt.Wd.adr{a}, {==}), ina, ha, go.get(o, B(), Top.code(), m2, b, Nt.Wd.num{u4}, b.at(s, Loc(o, m2), u5, b, Ft.below(b, end3, cap3, l0), {==}), l1, top, {\{Inl: +e => (+u2 = A.Olds.top(us, 2n+b); +o4 = At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, u5, ea, i, hw); +m0 = Lt3(a, u5, b, u2); +ea1 = {K.eq.nat(u2, a, e) : {u2 == a : Nat}}; +ee = {Ag.vers.top(us, es, 2n+b, a, ea, e, at2) : {es == ea : List<&2, A.Row()>}}; go.if(True{}, o4, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Row.code(), Old.code(), m0, test.of(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Loc(o4, m0), Nt.Wd.adr{u2}, Nt.Wd.adr{a}, True{}, Ast.adr.loc(s, 6n, u2, Loc(o4, m0), {==}, fu), Ast.loc.exp(s, 4n, Loc(o4, m0), Nt.Wd.adr{a}, {==}), O.some(Bool, Nat.is_eq(u2, a), True{}, e)), (%ea1 : Goal(At(q1, _, s0, k, ou, nn, ii, v, s, fs, ds, max, u5, ea, i, hw), Row.code(), Lt3(_, u5, b, A.Olds.top(us, 2n+b))); %ee : Goal(At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, u5, _, i, hw), Row.code(), Lt3(A.Olds.top(us, 2n+b), u5, b, A.Olds.top(us, 2n+b))); {\{A.Sh: +x5 => +r => \{True: +kn4 => (+t1 = {A.Sh{x5, r, True{}} : A.Sh}; +a3 = A.Olds.top(us, 2n+b); +o3 = At(q1, a3, s0, k, ou, nn, ii, v, s, fs, ds, max, t1, es, i, hw); +m03 = Lm(t1, b, a3, Nil{}); go.if(True{}, o3, Nt.Test.data{}, Rt.L(5n), Sl.Exp.any(), Old.code(), Whole.code(), m03, data.test(s, Loc(o3, m03), x5, r, True{}, b, {==}, {==}), go.old(o3, m03, cnt.arr(a3, s0, k, ou)))); \{False: +kn4 => (+t1 = {A.Sh{x5, r, False{}} : A.Sh}; +a3 = A.Olds.top(us, 2n+b); +o3 = At(q1, a3, s0, k, ou, nn, ii, v, s, fs, ds, max, t1, es, i, hw); +m03 = Lm(t1, b, a3, Nil{}); +e2 = {Ace.sh.one(x5, r, {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => x4 => x4; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @kn3: Kn(Nt.State.flat(s), ds, t1, b, j, es, us) -> A.Sh.fine(t1)}(kn4)) : {t1 == A.Sh.one() : A.Sh}}; go.if(False{}, o3, Nt.Test.data{}, Rt.L(5n), Sl.Exp.any(), Old.code(), Whole.code(), m03, data.test(s, Loc(o3, m03), x5, r, False{}, b, {==}, {==}), (%Equal.sym(A.Sh, t1, A.Sh.one(), e2) : Goal(At(q1, a3, s0, k, ou, nn, ii, v, s, fs, ds, max, _, es, i, hw), Whole.code(), Lm(_, b, a3, Nil{})); {\{Tuple: +lt2 => \{Tuple: +fit2 => \{Tuple: +len3 => +w1711 => \{Tuple: +has2 => \{Tuple: +fa => \{Tuple: +l32 => \{Tuple: +sw2 => \{Tuple: +hi2 => \{Tuple: +in2 => \{Tuple: +fe2 => _ => (+le = {L.le([i, Nt.Flat.size(k), s0, A.Els.len(es)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}], L.P{L.C{1n}, L.V{0n}}, L.V{3n}, (lt2, (fit2, {==}))) : Sp.Le(1n+i, A.Els.len(es))}; +a2 = A.Olds.top(us, 2n+b); +o2 = At(q1, a2, s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw); +m02 = Lm(A.Sh.one(), b, a2, Nil{}); +end2 = A.Flat.end(Nt.State.flat(s)); +cap2 = {args.cap(s, ds, max, ii, i, v, hw, args) : Ft.Cap(Sp.Pages.most(), end2)}; +l2 = {L.le([b, end2], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, (l32, {==})) : Sp.Le(2n+b, end2)}; +l12 = {L.le([b, end2], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (l32, {==})) : Sp.Le(1n+b, end2)}; +l02 = {L.le([b, end2], [L.F{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (l32, {==})) : Sp.Le(b, end2)}; go.get(o2, Rt.Plus(B(), Rt.N(1n)), Rt.Eq(Rt.Block.count(Rt.L(0n)), Rt.L(7n), Chunk.code(), Old.code()), m02, 1n+b, Nt.Wd.num{Nt.Flat.size(j)}, b.more(s, Loc(o2, m02), 1n, b, b.at(s, Loc(o2, m02), A.Sh.one(), b, Ft.below(b, end2, cap2, l02), {==}), Ft.below(1n+b, end2, cap2, l12)), l2, sw2, whole.known(q1, s0, k, ou, nn, ii, v, s, fs, ds, max, b, j, es, us, i, hw, args, (lt2, (fit2, (len3, w1711))), has2, fa, {\{Tuple: +r3 => get0 => (+get = {get0 : {A.Els.get(es, i) == Some{r3} : Maybe<&2, A.Row()>}}; {+x2 => +len2 => +get2 => +isw2 => (A.Row.head(x2), ((%row.one(x2, len2) : {A.Els.get(es, i) == Some{_} : Maybe<&2, A.Row()>}; get2), (isw2, (Aq.el.end(es, j, b, i, A.Flat.end(Nt.State.flat(s)), len3, le, hi2), l32)))) : @r2: A.Row() -> @+len2: {List.length(&2, Nt.Wd, r2) == 1n : Nat} -> @+get2: {A.Els.get(es, i) == Some{r2} : Maybe<&2, A.Row()>} -> @+isw2: A.Is(Nt.Flat.ws(Nt.State.flat(s)), Nat.add(i, 3n+b), A.Row.head(r2)) -> El(Nt.State.flat(s), b, es, i)}(r3, Ast.set.len(1n, r3, Ae.fine.get(1n, es, i, r3, fe2, get)), get, Aq.el.in(Nt.State.flat(s), es, b, i, r3, in2, fe2, get))); \{}} : @g2: Hp.Ex(A.Row(), x3 => {A.Els.get(es, i) == Some{x3} : Maybe<&2, A.Row()>}) -> El(Nt.State.flat(s), b, es, i)}(Ae.get.some(es, i, le)), Ae.known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+size2: Size(s0, k, j, es, i) -> @kn2: Kn(Nt.State.flat(s), ds, A.Sh.one(), b, j, es, us) -> Goal(At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, A.Sh.one(), es, i, hw), Whole.code(), Lm(A.Sh.one(), b, A.Olds.top(us, 2n+b), Nil{}))}((%Equal.sym(List<&2, A.Row()>, es, ea, ee) : Size(s0, k, j, _, i); (lt, (fit, ((%ee : {A.Els.len(_) == Nt.Flat.size(j) : Nat}; len), (dk, dj))))), (%e2 : Kn(Nt.State.flat(s), ds, _, b, j, es, us); kn4))))); \{}}}; \{}} : @t2: A.Sh -> @+kn4: Kn(Nt.State.flat(s), ds, t2, b, j, es, us) -> Goal(At(q1, A.Olds.top(us, 2n+b), s0, k, ou, nn, ii, v, s, fs, ds, max, t2, es, i, hw), Row.code(), Lm(t2, b, A.Olds.top(us, 2n+b), Nil{}))}(u5, (has3, (fu, (l3, (sw, (hi, (ein, (fe, fsh))))))))))); \{Inr: +e => (+u2 = A.Olds.top(us, 2n+b); +o4 = At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, u5, ea, i, hw); +m0 = Lt3(a, u5, b, u2); go.if(False{}, o4, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Row.code(), Old.code(), m0, test.of(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(6n)), Rt.L(4n), Loc(o4, m0), Nt.Wd.adr{u2}, Nt.Wd.adr{a}, False{}, Ast.adr.loc(s, 6n, u2, Loc(o4, m0), {==}, fu), Ast.loc.exp(s, 4n, Loc(o4, m0), Nt.Wd.adr{a}, {==}), O.some(Bool, Nat.is_eq(u2, a), False{}, e)), go.old(o4, m0, cnt.arr(a, s0, k, ou)))); \{}}} : @h2: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a)) -> Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, u5, ea, i, hw), Top.code(), Lt3(a, u5, b, A.Olds.top(us, 2n+b)))}(Ae.known(Nat.is_eq(u4, a))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+head2: Head(a, s0, k, ea, i) -> @+bl2: Ast.Block.of(Nt.State.flat(s), ds, u5, b, j, es, us, a, ea) -> @+is02: Al.Block.is(A.Blk{u5, j, es, us}, b, Nt.Flat.ws(Nt.State.flat(s)), A.Flat.end(Nt.State.flat(s))) -> @+word2: Ag.Word.at(ds, Nt.Flat.ws(Nt.State.flat(s)), a, A.Sh.wd(u5, b)) -> Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, u5, ea, i, hw), Write.code(), Nil{})}(head, Ast.block.of(f3, ds, u5, b, j, es, us, a, ea, has4, at3, rd2, is0), is0, (%Equal.sym(A.Sh, u5, t, sh2) : Ag.Word.at(ds, Nt.Flat.ws(f3), a, A.Sh.wd(_, b)); Ag.blk.word(x, ds, ws, in, a, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, ws, b, x, in, has), sh, at)))); \{A.Gap: _ => +has4 => +sh2 => +at3 => K.none.some(List<&2, A.Row()>, Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Write.code(), Nil{}), ea, at3); \{A.Log: _ => _ => +has4 => +sh2 => +at3 => K.none.some(List<&2, A.Row()>, Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Write.code(), Nil{}), ea, at3); \{}}}} : @x6: A.Blk -> @+has4: A.Dir.has(ds, b, x6) -> @+sh2: {A.Blk.sh(x6) == t : A.Sh} -> @+at3: {A.Blk.at(x6, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>} -> Goal(At(q1, a, s0, k, ou, nn, ii, v, s, fs, ds, max, t, ea, i, hw), Write.code(), Nil{})}(x, has, sh, at)
