# arrays: Rt.array.set
# =====================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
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
import ./arr_num.bend as An
import ./arr_state.bend as As
import ./arr_fill.bend as Af

import ./gc_num.bend as Gn
import ../../../Shared/proofs/half.bend as H
import ./arr_tree.bend as At
import ./arr_room.bend as Ar
import ./arr_seal.bend as Ase

import ./arr_made.bend as Ad2

import ./arr_take.bend as Ak
import ./arr_log.bend as Alo
import ./arr_ver.bend as Av
import ./arr_copy.bend as Ac
import ./arr_new.bend as An2
import ./arr_row.bend as Aw
import ./arr_cell.bend as Ace
import ./arr_shape.bend as Ash
import ./arr_alike.bend as Ali
import ../../../Shared/proofs/split.bend as By
import ./arr_gap.bend as Arr
import ../../Spirv/Link/proofs/terms.bend as Te
import ./terms.bend as Te2
import ../../Select/proofs/terms.bend as Te3

# Results of a code
# -----------------

# Ad2.Tries for a code c with the locals ls
def test.nil(s: Nt.State, j: Nat, l1: List<&2, Nt.Wd>) -> Maybe<&2, Bool>:
  Nt.State.test(s, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(7n+j), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), l1)

def T(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree) -> Data:
  Sp.Alt(Hp.Ex(Nt.State, t => Sp.And(D.Does(c, q, ls, s, fs, Nt.Res.ret{Nt.Wd.none{}, t}), Sp.And(As.Moves(s, t), A.is.flat(t, ds, max)))),
    Hp.Ex(Nat, a => Hp.Ex(Nt.State, t => Hp.Ex(List<&2, A.Blk>, xs => Sp.And(D.Does(c, q, ls, s, fs, Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, t}),
      Sp.And(As.Moves(s, t), Sp.And(A.is.flat(t, xs, max), Sp.And(A.Dir.after(ds, xs), A.Arr(xs, a, 0n, k, z)))))))))

def t.map(+c: Nt.Ins, +d: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +l2: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, h: T(c, q, ls, s, fs, ds, max, k, z),
  g: @+r: Nt.Res -> D.Does(c, q, ls, s, fs, r) -> D.Does(d, q, l2, s, fs, r)) -> T(d, q, l2, s, fs, ds, max, k, z):
  match h:
    case Inl{Tuple{+t, Tuple{e, rest}}}:
      Inl{(t, (g(Nt.Res.ret{Nt.Wd.none{}, t}, e), rest))}
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, rest}}}}}:
      Inr{(a, (t, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, t}, e), rest))))}

def t.to(+c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +k: Nat, +z: Sp.Tree, +r: Nt.Res, h: T(c, q, ls, s, fs, ds, max, k, z), g: @+x: Nt.Res -> D.Does(c, q, ls, s, fs, x) -> {r == x : Nt.Res}) -> Ad2.Tries(ds, max, s, r, k, z):
  match h:
    case Inl{Tuple{+t, Tuple{e, rest}}}:
      Inl{(t, (g(Nt.Res.ret{Nt.Wd.none{}, t}, e), rest))}
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, rest}}}}}:
      Inr{(a, (t, (xs, (g(Nt.Res.ret{Nt.Wd.arr{a, 0n, k, True{}}, t}, e), rest))))}

# The parts of the code
# ---------------------

# the block of the array, and the address i words past its start
def Set.b() -> Nt.Exp:
  Rt.Shape.block(Rt.L(4n))

def Set.copy() -> Nt.Ins:
  Rt.Go(Rt.Rt.array.copy(), [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(4n)])

def Set.some() -> Nt.Ins:
  Rt.Lt(Rt.N(64n), Rt.Block.count(Rt.L(0n)), Rt.Ret(Nt.Wd.none{}), Set.copy())

def Set.push() -> Nt.Ins:
  Rt.Set.push(Set.b(), Rt.L(5n), Rt.Ret(Nt.Wd.none{}))

def Set.whole() -> Nt.Ins:
  Rt.Eq(Rt.Block.count(Rt.L(0n)), Rt.L(8n), Set.push(), Set.some())

def Set.newest() -> Nt.Ins:
  Rt.Eq(Rt.Adr(0n, Rt.L(7n)), Rt.L(3n), Rt.Get(Rt.Plus(Set.b(), Rt.N(1n)), Set.whole()), Set.some())

def Set.test() -> Nt.Ins:
  Rt.Get(Set.b(), Set.newest())

def Set.alike() -> Nt.Ins:
  Rt.If.alike(Rt.L(4n), Rt.L(6n), Set.test(), Rt.Ret(Nt.Wd.none{}))

def Set.shaped() -> Nt.Ins:
  Rt.If1(Nt.Test.none{}, Rt.L(6n), Rt.Ret(Nt.Wd.none{}), Set.alike())

def Set.run(+k: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Sl.Rt.array.set()}, [w, Nt.Wd.num{i}, v], s, fs)

def Set.code(+fs: List<&2, Nt.Fun>) -> Data:
  {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.array.set()}) == Some{Rt.Fun.array.set()} : Maybe<&2, Nt.Fun>}

def Set.found(+fs: List<&2, Nt.Fun>) -> Data:
  Sp.And(Set.code(fs), Sp.And(Ash.Shape.found(fs), Sp.And(Ac.Copy.found(fs), Alo.Log.found(fs))))

def set.copies(+fs: List<&2, Nt.Fun>, h: Set.found(fs)) -> Ac.Copy.found(fs):
  (_, (_, (a, _))) = h
  a

def all.move(+fs: List<&2, Nt.Fun>, h: Af.All.found(fs)) -> Aw.Move.found(fs):
  (_, (_, a)) = h
  a

# the locals: the array w, whose version is a, of the shape t in the block at b
def Ls(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, rest: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Con{w, Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{A.Sh.r(t)}, Con{tw, rest}}}}}}}

# Numbers
# -------

def b.exp(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +ls: List<&2, Nt.Wd>, +fb: K.Yes(Nt.Nat.fits(b))) -> {Nt.State.exp(u, Set.b(), Ls(w, i, v, a, t, b, tw, ls)) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ag.sh.adr(t, b, fb)

def Cw(+s: Nt.State, +w: Nt.Wd, +n: Nat) -> Data:
  {Nt.State.exp(s, Rt.Block.count(Rt.L(0n)), [w]) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}

def cw.of(s: Nt.State, u: Nt.State, +w: Nt.Wd, +n: Nat, +ls: List<&2, Nt.Wd>, h: Cw(s, w, n)) -> {Nt.State.exp(u, Rt.Block.count(Rt.L(0n)), Con{w, ls}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  match s u:
    case Nt.State{_, _, _, _, _} Nt.State{_, _, _, _, _}:
      h

# Expressions on the locals
# -------------------------

def exps.cons(u: Nt.State, +e: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +x: Nt.Wd, +xs: List<&2, Nt.Wd>, h: {Nt.State.exp(u, e, ls) == Some{x} : Maybe<&2, Nt.Wd>}, g: {Nt.State.exps(u, es, ls) == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}) -> {Nt.State.exps(u, Con{e, es}, ls) == Some{Con{x, xs}} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{+m1, +g1, +p1, +x1, +o1}:
      +u1 = {u : Nt.State}
      Ao.cons(Nt.State.exp(u1, e, ls), x, Nt.State.exps(u1, es, ls), xs, h, g)

def nil.exp(u: Nt.State, -ls: List<&2, Nt.Wd>) -> {Nt.State.exps(u, Nil{}, ls) == Some{Nil{}} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      {==}

def nums.exp(u: Nt.State, +j: Nat, +r: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.Wds.get(ls, j) == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(u, [Rt.N(0n), Rt.L(j)], ls) == Some{[Nt.Wd.num{0n}, Nt.Wd.num{r}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.cons(Some{Nt.Wd.num{0n}}, Nt.Wd.num{0n}, Nt.Wds.cons(Nt.Wds.get(ls, j), Some{Nil{}}), [Nt.Wd.num{r}], {==}, Ao.cons(Nt.Wds.get(ls, j), Nt.Wd.num{r}, Some{Nil{}}, Nil{}, h, {==}))

# the local j is the address c
def plus.loc(u: Nt.State, +j: Nat, +c: Nat, +k: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{c}} : Maybe<&2, Nt.Wd>}, +fk: K.Yes(Nt.Nat.fits(Nat.add(k, c)))) -> {Nt.State.exp(u, Rt.Plus(Rt.L(j), Rt.N(k)), ls) == Some{Nt.Wd.adr{Nat.add(k, c)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.plus{}, Nt.Wds.get(ls, j), Some{Nt.Wd.num{k}}, Nt.Wd.adr{c}, Nt.Wd.num{k}, Some{Nt.Wd.adr{Nat.add(k, c)}}, h, {==}, Ao.plus(c, k, Nat.add(k, c), {==}, fk))

def num.loc(u: Nt.State, +j: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +fa: K.Yes(Nt.Nat.fits(a))) -> {Nt.State.exp(u, Rt.Num(Rt.L(j)), ls) == Some{Nt.Wd.num{a}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.span{}, Nt.Wds.get(ls, j), Some{Nt.Wd.adr{0n}}, Nt.Wd.adr{a}, Nt.Wd.adr{0n}, Some{Nt.Wd.num{a}}, h, {==}, Ao.num.adr(a, fa))

# the local j is the number q
def adr.loc(u: Nt.State, +j: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.Wds.get(ls, j) == Some{Nt.Wd.num{q}} : Maybe<&2, Nt.Wd>}, +fq: K.Yes(Nt.Nat.fits(q))) -> {Nt.State.exp(u, Rt.Adr(0n, Rt.L(j)), ls) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, Nt.Wds.get(ls, j), Nt.Wd.adr{0n}, Nt.Wd.num{q}, Some{Nt.Wd.adr{q}}, {==}, h, Alo.adr.exp(q, fq))

def adr.more(u: Nt.State, +j: Nat, +q: Nat, +k: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.State.exp(u, Rt.Adr(0n, Rt.L(j)), ls) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, +fk: K.Yes(Nt.Nat.fits(Nat.add(k, q)))) -> {Nt.State.exp(u, Rt.Plus(Rt.Adr(0n, Rt.L(j)), Rt.N(k)), ls) == Some{Nt.Wd.adr{Nat.add(k, q)}} : Maybe<&2, Nt.Wd>}:
  match u h:
    case Nt.State{_, _, _, _, _} +e:
      Ao.op.at(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{0n}}, Nt.Wds.get(ls, j)), Some{Nt.Wd.num{k}}, Nt.Wd.adr{q}, Nt.Wd.num{k}, Some{Nt.Wd.adr{Nat.add(k, q)}}, e, {==}, Ao.plus(q, k, Nat.add(k, q), {==}, fk))

def add.loc(u: Nt.State, +j: Nat, +r: Nat, +k: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.Wds.get(ls, j) == Some{Nt.Wd.num{r}} : Maybe<&2, Nt.Wd>}, +fk: K.Yes(Nt.Nat.fits(Nat.add(k, r)))) -> {Nt.State.exp(u, Rt.Add(Rt.L(j), Rt.N(k)), ls) == Some{Nt.Wd.num{Nat.add(k, r)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.add{}, Nt.Wds.get(ls, j), Some{Nt.Wd.num{k}}, Nt.Wd.num{r}, Nt.Wd.num{k}, Some{Nt.Wd.num{Nat.add(k, r)}}, h, {==}, Ao.add(r, k, Nat.add(k, r), {==}, fk))

# where the free room of the chunk starts after the entry
def free.exp(u: Nt.State, +r: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +h: {Nt.State.exp(u, Rt.Add(Rt.L(5n), Rt.N(3n)), ls) == Some{Nt.Wd.num{3n+r}} : Maybe<&2, Nt.Wd>}, +g: {Nt.Wds.get(ls, 10n) == Some{Nt.Wd.num{q}} : Maybe<&2, Nt.Wd>}, +fe: K.Yes(Nt.Nat.fits(Nat.add(3n+r, q)))) ->
  {Nt.State.exp(u, Rt.Add(Rt.L(10n), Rt.Add(Rt.L(5n), Rt.N(3n))), ls) == Some{Nt.Wd.num{Nat.add(3n+r, q)}} : Maybe<&2, Nt.Wd>}:
  match u h:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} +e:
      Ao.op.at(Nt.Op.add{}, Nt.Wds.get(ls, 10n), Nt.State.exp(u, Rt.Add(Rt.L(5n), Rt.N(3n)), ls), Nt.Wd.num{q}, Nt.Wd.num{3n+r}, Some{Nt.Wd.num{Nat.add(3n+r, q)}}, g, e, Ao.add(q, 3n+r, Nat.add(3n+r, q), {==}, fe))

def ret.exp(u: Nt.State, +w: Nt.Wd, +q: Nat, +ls: List<&2, Nt.Wd>, +k: Nat, +deep: Sp.Le(k, Nt.Flat.depth()), +f8: K.Yes(Nt.Nat.fits8(q)), +h: {Nt.State.exp(u, Rt.Adr(0n, Rt.L(10n)), Con{w, ls}) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, +cw: {Nt.State.exp(u, Rt.Block.count(Rt.L(0n)), Con{w, ls}) == Some{Nt.Wd.num{Nt.Flat.size(k)}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(u, Nt.Exp.op{Nt.Op.arr{}, Rt.Adr(0n, Rt.L(10n)), Rt.Block.count(Rt.L(0n))}, Con{w, ls}) == Some{Nt.Wd.arr{q, 0n, k, True{}}} : Maybe<&2, Nt.Wd>}:
  match u h cw:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} +e1 +e2:
      +u1 = {u : Nt.State}
      Ao.op.at(Nt.Op.arr{}, Nt.State.exp(u1, Rt.Adr(0n, Rt.L(10n)), Con{w, ls}), Nt.State.exp(u1, Rt.Block.count(Rt.L(0n)), Con{w, ls}), Nt.Wd.adr{q}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nt.Wd.arr{q, 0n, k, True{}}}, e1, e2, An.whole(q, k, deep, f8))

# The code of a new version
# -------------------------

def G1(+f: Nt.Wd, +q: Nat, +t: A.Sh, +b: Nat) -> Nt.Wd:
  Ao.Wrote(f, q, A.Sh.wd(t, b))

def G2(+f: Nt.Wd, +q: Nat, +t: A.Sh, +b: Nat, +a: Nat) -> Nt.Wd:
  Ao.Wrote(G1(f, q, t, b), 1n+q, Nt.Wd.num{a})

def G3(+f: Nt.Wd, +q: Nat, +t: A.Sh, +b: Nat, +a: Nat, +i: Nat) -> Nt.Wd:
  Ao.Wrote(G2(f, q, t, b, a), 2n+q, Nt.Wd.num{i})

# the state with the first three words of the entry
def S3(+u: Nt.State, +f: Nt.Wd, +q: Nat, +t: A.Sh, +b: Nat, +a: Nat, +i: Nat) -> Nt.State:
  Ao.With(Ao.With(Ao.With(u, G1(f, q, t, b)), G2(f, q, t, b, a)), G3(f, q, t, b, a, i))

# the number q at x
def Mark(+u: Nt.State, +x: Nat, +q: Nat) -> Nt.State:
  Ao.With(u, Ao.Wrote(Nt.State.flat(u), x, Nt.Wd.num{q}))

def L8(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat) -> List<&2, Nt.Wd>:
  Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{a}, Nt.Wd.num{n}])

def Lc(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +n: Nat, +c: Nat, rest: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Ls(w, i, v, a, t, b, tw, Con{Nt.Wd.num{a}, Con{Nt.Wd.num{n}, Con{Nt.Wd.adr{c}, rest}}})

# A new version in its block
# --------------------------

def mark.has(+u: Nt.State, +x: Nat, +q: Nat) -> Aw.Has(Nt.State.flat(u), [Am.Put{x, Nt.Wd.num{q}}], Nt.State.flat(Mark(u, x, q))):
  +g = Ao.Wrote(Nt.State.flat(u), x, Nt.Wd.num{q})
  (Equal.cong(Nt.Wd, List<&2, Nt.Wd>, f => Nt.Flat.ws(f), Nt.State.flat(Mark(u, x, q)), g, Ao.flat.with(u, g)), Equal.cong(Nt.Wd, Nat, f => Nt.Flat.pages(f), Nt.State.flat(Mark(u, x, q)), g, Ao.flat.with(u, g)))

# what is known of the chunk at c and of the block at b
def Chunked(+f: Nt.Wd, +xs: List<&2, A.Blk>, +max: Nat, +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +r: Nat) -> Data:
  Sp.And(A.Flat.is(f, xs, max), Sp.And(A.Dir.has(xs, c, A.Log{m, vs}), Sp.Le(Nat.add(3n+r, A.Ents.end(vs, c)), 3n+Nat.add(m, c))))

def Block.at(+xs: List<&2, A.Blk>, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +w0: A.Row()) -> Data:
  Sp.And(A.Dir.has(xs, b, A.Blk{t, k, es, us}), Sp.And({A.Els.get(es, i) == Some{w0} : Maybe<&2, A.Row()>}, Sp.Le(1n+i, Nt.Flat.size(k))))

def flat.links(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Dir.linked(ds, ds):
  (_, ((_, (_, (_, ((_, (l, _)), _)))), _)) = h
  l

# LAW: the words of the entry, and then the words of the block, give the array its new version
def mem.push(+f: Nt.Wd, +g1: Nt.Wd, +g: Nt.Wd, +xs: List<&2, A.Blk>, +max: Nat, +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +i: Nat, +w0: A.Row(), +row: A.Row(), +h1: Aw.Has(f, Au.Logged(c, A.Ent{t, b, A.Olds.top(us, 2n+b), i, w0}, A.Ents.end(vs, c)), g1), +h2: Aw.Has(g1, Au.Newer(A.Sh.r(t), b, i, row, A.Ents.end(vs, c)), g),
  +rv: A.Row.is(A.Sh.r(t), row), +l0: {List.length(&2, Nt.Wd, w0) == A.Sh.r(t) : Nat}, cx: Chunked(f, xs, max, c, m, vs, A.Sh.r(t)), bl: Block.at(xs, b, t, k, es, us, i, w0)) -> Av.Newest(xs, g, max, b, Au.Pushed(t, k, es, us, A.Ents.end(vs, c), i, w0, row)):
  (+flat, (+hc, room0)) = cx
  (+hb, (+get, lt0)) = bl
  +room = {room0 : Sp.Le(Nat.add(3n+A.Sh.r(t), A.Ents.end(vs, c)), 3n+Nat.add(m, c))}
  +lt = {lt0 : Sp.Le(1n+i, Nt.Flat.size(k))}
  +q = A.Ents.end(vs, c)
  +r = A.Sh.r(t)
  +e = {A.Ent{t, b, A.Olds.top(us, 2n+b), i, w0} : A.Ent}
  +in = {Ace.flat.in(f, xs, max, flat) : A.Dir.in(xs, Nt.Flat.ws(f))}
  +new = {Ad.fresh.is(xs, Nt.Flat.ws(f), in, m, vs, c, L.le([r, q, m, c], [L.F{L.P{L.P{L.C{3n}, L.V{0n}}, L.V{1n}}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}}], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{3n}, L.P{L.V{2n}, L.V{3n}}}, (room, {==})), hc, t, k, es, us, b, hb, Ag.linked.has(xs, xs, b, A.Blk{t, k, es, us}, flat.links(f, xs, max, flat), hb)) : A.Olds.fresh(q, us, 2n+b)}
  {\{Tuple: +xs2 => \{Tuple: +flat2 => \{Tuple: +af => \{Tuple: +hb2 => \{Tuple: +logs => more => {\{Tuple: +ys => \{Tuple: is1 => \{Tuple: af2 => has2 => (ys, (is1, (Ad.after.trans(xs, xs2, ys, af, af2), has2))); \{}}; \{}}; \{}} : @h22: Av.Newest(xs2, g, max, b, Au.Pushed(t, k, es, us, q, i, w0, row)) -> Av.Newest(xs, g, max, b, Au.Pushed(t, k, es, us, q, i, w0, row))}(Av.newer.flat(g1, g, xs2, max, b, t, k, es, us, q, i, w0, row, h2, hb2, rv, get, lt, new, logs, more, flat2)); \{}}; \{}}; \{}}; \{}}; \{}} : @h3: Av.Entered(xs, g1, max, b, A.Blk{t, k, es, us}, q, A.Ent{t, b, A.Olds.top(us, 2n+b), i, w0}) -> Av.Newest(xs, g, max, b, Au.Pushed(t, k, es, us, q, i, w0, row))}(Av.enter.flat(f, g1, xs, max, c, m, vs, b, t, k, es, us, e, h1, hc, hb, (%Equal.sym(Nat, List.length(&2, Nt.Wd, w0), r, l0) : Sp.Le(Nat.add(3n+_, q), 3n+Nat.add(m, c)); room), (l0, Unit{}), flat))

def set.len(+r: Nat, +w: List<&2, Nt.Wd>, h: A.Row.is(r, w)) -> {List.length(&2, Nt.Wd, w) == r : Nat}:
  (a, _) = h
  a

def arr.push(+xs: List<&2, A.Blk>, +b: Nat, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +q: Nat, +w0: List<&2, Nt.Wd>, +i: Nat, +row: List<&2, Nt.Wd>, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat},
  has: A.Dir.has(xs, b, Au.Pushed(t, k, es, us, q, i, w0, row))) -> A.Arr(xs, q, 0n, k, At.Tree.put(k, i, A.Row.tree(t, row), A.Els.tree(t, k, 0n, es))):
  +n = Nt.Flat.size(k)
  +y = {A.Els.set(es, i, row) : List<&2, A.Row()>}
  +ly = {Equal.trans(Nat, A.Els.len(y), A.Els.len(es), n, Ae.len.set(es, i, row), len) : {A.Els.len(y) == n : Nat}}
  (t, (y, ((b, (Au.Pushed(t, k, es, us, q, i, w0, row), (has, ({==}, (%Equal.sym(Bool, Nat.is_eq(q, q), True{}, K.eq.refl(q)) : {A.Pick(_, y, A.Vers.at(us, A.Els.undo(y, A.Old{q, i, w0}), 2n+b, q)) == Some{y} : Maybe<&2, List<&2, A.Row()>>}; {==}))))),
    ((%Equal.sym(Nat, A.Els.len(y), n, ly) : Sp.Le(Nat.add(n, 0n), _); L.le.zero(n)), (An.at.zero(k), (+z = A.Row.tree(t, row); -t1 = At.Tree.put(k, i, z, A.Els.tree(t, k, 0n, es)); %K.add.zero(i) : {t1 == A.Els.tree(t, k, 0n, A.Els.set(es, _, row)) : Sp.Tree}; Equal.sym(Sp.Tree, A.Els.tree(t, k, 0n, A.Els.set(es, Nat.add(i, 0n), row)), t1, At.tree.set(t, k, 0n, i, es, row, lt, (%Equal.sym(Nat, A.Els.len(es), Nt.Flat.size(k), len) : Sp.Le(1n+Nat.add(i, 0n), _); (%Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : Sp.Le(1n+_, Nt.Flat.size(k)); lt))))))))))

# The push from the code
# ----------------------

# the array is the newest version of the block at b, and it is the whole block
def Tree.push(+t: A.Sh, +k: Nat, +i: Nat, +es: List<&2, A.Row()>, +row: A.Row()) -> Sp.Tree:
  At.Tree.put(k, i, A.Row.tree(t, row), A.Els.tree(t, k, 0n, es))

def Counts(+w: Nt.Wd, +n: Nat) -> Type:
  @+u: Nt.State -> @+ls: List<&2, Nt.Wd> -> {Nt.State.exp(u, Rt.Block.count(Rt.L(0n)), Con{w, ls}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}

def pushed.of(+q1: Nat, +ls: List<&2, Nt.Wd>, +i: Nat, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +max: Nat, +q: Nat, +u: Nt.State, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat},
  d: D.Does(Set.push(), q1, ls, s, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, u}), mv: As.Moves(s, u), +stay: Ad.Stay(ds, xs), h: Av.Newest(xs, Nt.State.flat(u), max, b, Au.Pushed(t, k, es, us, q, i, w0, row))) -> T(Set.push(), q1, ls, s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  (+ys, (flat, (af, has))) = h
  Inr{(q, (u, (ys, (d, (mv, (flat, (Ad.after.trans(ds, xs, ys, Ad.stay.after(ds, xs, stay), af), arr.push(ys, b, t, k, es, us, q, w0, i, row, lt, len, has))))))))}

# where the words are, and that they fit
def Ends(+c: Nat, +q: Nat, +r: Nat, +b: Nat, +x: Nat, +end: Nat) -> Data:
  Sp.And(Sp.Le(3n+c, end), Sp.And(Sp.Le(Nat.add(3n+r, q), end), Sp.And(Sp.Le(3n+b, end), Sp.Le(Nat.add(r, x), end))))

def push.close(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u0: Nt.State, +xs: List<&2, A.Blk>, +m: Nat, +vs: List<&2, A.Ent>, +c: Nat, +u4: Nt.State,
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +ends: Ends(c, A.Ents.end(vs, c), A.Sh.r(t), b, Ag.Place(A.Sh.r(t), i, b), A.Flat.end(Nt.State.flat(u0))), +i2: A.Is(Nt.Flat.ws(Nt.State.flat(u0)), 2n+c, Nt.Wd.num{A.Ents.end(vs, c)}), +cx: Chunked(Nt.State.flat(u0), xs, max, c, m, vs, A.Sh.r(t)), +bl: Block.at(xs, b, t, k, es, us, i, w0), +stay: Ad.Stay(ds, xs),
  +rv: A.Row.is(A.Sh.r(t), row), +l0: {List.length(&2, Nt.Wd, w0) == A.Sh.r(t) : Nat}, +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: A.Yes.fits(us, b), +mv0: As.Moves(s, u0),
  +rl: {Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res}, +rm: {Aw.Move.run(q1, Ag.Place(A.Sh.r(t), i, b), 3n+A.Ents.end(vs, c), 0n, A.Sh.r(t), S3(u0, Nt.State.flat(u0), A.Ents.end(vs, c), t, b, A.Olds.top(us, 2n+b), i), fs) == Nt.Res.ret{Nt.Wd.num{0n}, u4} : Nt.Res},
  +m4: As.Moves(u0, u4), +h4: Aw.Has(Nt.State.flat(u0), Au.Entry(A.Ent{t, b, A.Olds.top(us, 2n+b), i, w0}, A.Ents.end(vs, c)), Nt.State.flat(u4)),
  h: Aw.Did(Mark(u4, 2n+c, Nat.add(3n+A.Sh.r(t), A.Ents.end(vs, c))), Nt.State.flat(Mark(u4, 2n+c, Nat.add(3n+A.Sh.r(t), A.Ents.end(vs, c)))), Au.Row.puts(row, Ag.Place(A.Sh.r(t), i, b)), Aw.Set.run(q1, v, Ag.Place(A.Sh.r(t), i, b), 0n, A.Sh.r(t), Mark(u4, 2n+c, Nat.add(3n+A.Sh.r(t), A.Ents.end(vs, c))), fs))) ->
  T(Set.push(), q1, L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  (+e1, (+e2, (+e3, e40))) = ends
  (_, (_, lt0)) = bl
  (+u6, (+rp, (+m6, h60))) = h
  +t4 = Rt.Adr(0n, Rt.L(10n))
  +t2: L.Hy = L.F{L.p.P5(), L.V{2n}}
  +lt = {lt0 : Sp.Le(1n+i, Nt.Flat.size(k))}
  +r = A.Sh.r(t)
  +x = Ag.Place(r, i, b)
  +q = A.Ents.end(vs, c)
  +z = Nat.add(3n+r, q)
  +a = A.Olds.top(us, 2n+b)
  +n = Nt.Flat.size(k)
  +f0 = Nt.State.flat(u0)
  +end = A.Flat.end(f0)
  +t3 = Ft.below(b, end, cap, L.le([b, end], [L.f.P3()], L.V{0n}, L.V{1n}, (e3, {==})))
  +t1 = Ft.below(2n+c, end, cap, L.le([c, end], [L.f.P3()], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, (e1, {==})))
  +e = {A.Ent{t, b, a, i, w0} : A.Ent}
  +u5 = Mark(u4, 2n+c, z)
  +u7 = Mark(u6, b, q)
  +e4 = {e40 : Sp.Le(Nat.add(r, x), end)}
  +h6 = {h60 : Aw.Has(Nt.State.flat(u5), Au.Row.puts(row, x), Nt.State.flat(u6))}
  +g4 = Nt.State.flat(u4)
  +g5 = Nt.State.flat(u5)
  +g6 = Nt.State.flat(u6)
  +g7 = Nt.State.flat(u7)
  +hm = {(%Equal.sym(Nat, List.length(&2, Nt.Wd, w0), r, l0) : Aw.Has(g4, [Am.Put{2n+c, Nt.Wd.num{Nat.add(3n+_, q)}}], g5); mark.has(u4, 2n+c, z)) : Aw.Has(g4, [Am.Put{2n+c, Nt.Wd.num{Nat.add(A.Ent.size(e), q)}}], g5)}
  +h5 = {Af.has.then(f0, g4, g5, Au.Entry(e, q), [Am.Put{2n+c, Nt.Wd.num{Nat.add(A.Ent.size(e), q)}}], h4, hm) : Aw.Has(f0, Au.Logged(c, e, q), g5)}
  +h7 = {Af.has.then(g5, g6, g7, Au.Row.puts(row, x), [Am.Put{b, Nt.Wd.num{q}}], h6, mark.has(u6, b, q)) : Aw.Has(g5, Au.Newer(r, b, i, row, q), g7)}
  +n4 = {Equal.sym(Nat, A.Flat.end(g4), end, Aw.has.end(f0, g4, Au.Entry(e, q), h4)) : {end == A.Flat.end(g4) : Nat}}
  +n6 = {Equal.sym(Nat, A.Flat.end(g6), end, (%Aw.has.end(f0, g5, Au.Logged(c, e, q), h5) : {A.Flat.end(g6) == _ : Nat}; Aw.has.end(g5, g6, Au.Row.puts(row, x), h6))) : {end == A.Flat.end(g6) : Nat}}
  pushed.of(q1, L8(w, i, v, a, t, b, tw, n), i, row, t, b, k, es, us, w0, s, fs, ds, xs, max, q, u7, lt, len,
    (+r2 = A.Sh.r(t); +x2 = Ag.Place(r2, i, b); +g1 = G1(f0, q, t, b); +g2 = G2(f0, q, t, b, a); +g3 = G3(f0, q, t, b, a, i); +s1 = Ao.With(u0, g1); +s2 = Ao.With(s1, g2); +s3 = S3(u0, f0, q, t, b, a, i); +e12 = {Equal.trans(Nat, end, A.Flat.end(f0), A.Flat.end(g1), {==}, Aw.wrote.end(f0, q, A.Sh.wd(t, b))) : {end == A.Flat.end(g1) : Nat}}; +e22 = {Equal.trans(Nat, end, A.Flat.end(g1), A.Flat.end(g2), e12, Aw.wrote.end(g1, 1n+q, Nt.Wd.num{a})) : {end == A.Flat.end(g2) : Nat}}; +l0 = L8(w, i, v, a, t, b, tw, n); +lc = Lc(w, i, v, a, t, b, tw, n, c, Nil{}); +lq = Lc(w, i, v, a, t, b, tw, n, c, [Nt.Wd.num{q}]); +lx = Lc(w, i, v, a, t, b, tw, n, c, [Nt.Wd.num{q}, Nt.Wd.adr{x2}]); +f32 = {Ft.below(3n+r2, end, cap, L.le([r2, q, end], [t2], L.P{L.C{3n}, L.V{0n}}, L.V{2n}, (e2, {==}))) : K.Yes(Nt.Nat.fits(3n+r2))}; +fq2 = {Ft.below(q, end, cap, L.le([r2, q, end], [t2], L.V{1n}, L.V{2n}, (e2, {==}))) : K.Yes(Nt.Nat.fits(q))}; +fb2 = {t3 : K.Yes(Nt.Nat.fits(b))}; +q3 = {L.le([r2, q, end], [t2], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, (e2, {==})) : Sp.Le(3n+q, end)}; +t6 = L.le([q, end], [L.f.P3()], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, (q3, {==})); +t5 = L.le([q, end], [L.f.P3()], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (q3, {==})); ([Nt.Wd.num{3n+r2}], (Nt.Wd.adr{c}, (u0, (exps.cons(s, Rt.Add(Rt.L(5n), Rt.N(3n)), Nil{}, l0, Nt.Wd.num{3n+r2}, Nil{}, add.loc(s, 5n, r2, 3n, l0, {==}, f32), nil.exp(s, l0)), (rl, Inr{(Ar.none.test(u0, 9n, Nt.Wd.adr{c}, False{}, lc, {==}, {==}), (Nt.Wd.num{q}, (Ao.fetch(u0, f0, Nt.State.exp(u0, Rt.Plus(Rt.L(9n), Rt.N(2n)), lc), 2n+c, Nt.Wd.num{q}, {==}, plus.loc(u0, 9n, c, 2n, lc, {==}, t1), (%{{==} : {end == A.Flat.end(f0) : Nat}} : Sp.Le(3n+c, _); e1), i2), (Nt.Wd.adr{x2}, ({\{Nt.State: _ => _ => _ => _ => _ => Ag.place.exp(Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Nt.Wd.none{}), Some{Nt.Wd.num{A.Sh.r(t)}}, Some{Nt.Wd.num{i}}, A.Sh.r(t), b, i, Ag.sh.adr(t, b, fb2), {==}, {==}, end, cap, L.le([r, x, end], [L.f.P2()], L.V{1n}, L.V{2n}, (e4, {==}))); \{}} : @u2: Nt.State -> {Nt.State.exp(u2, Rt.Block.at(Set.b(), Rt.L(5n), Rt.L(1n)), Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{a}, Nt.Wd.num{n}, Nt.Wd.adr{c}, Nt.Wd.num{q}])) == Some{Nt.Wd.adr{Ag.Place(A.Sh.r(t), i, b)}} : Maybe<&2, Nt.Wd>}}(u0), (A.Sh.wd(t, b), (s1, (Ar.loc(u0, 4n, lx, A.Sh.wd(t, b), {==}), (Ao.store(u0, f0, Nt.State.exp(u0, t4, lx), q, A.Sh.wd(t, b), {==}, adr.loc(u0, 10n, q, lx, {==}, fq2), (%{{==} : {end == A.Flat.end(f0) : Nat}} : Sp.Le(1n+q, _); t5)), (Nt.Wd.num{a}, (s2, (num.loc(s1, 3n, a, lx, {==}, fa), (Ao.store(s1, g1, Nt.State.exp(s1, Rt.Plus(t4, Rt.N(1n)), lx), 1n+q, Nt.Wd.num{a}, Ao.flat.with(u0, g1), adr.more(s1, 10n, q, 1n, lx, adr.loc(s1, 10n, q, lx, {==}, fq2), Ft.below(1n+q, end, cap, t5)), (%e12 : Sp.Le(2n+q, _); t6)), (Nt.Wd.num{i}, (s3, (Ar.loc(s2, 1n, lx, Nt.Wd.num{i}, {==}), (Ao.store(s2, g2, Nt.State.exp(s2, Rt.Plus(t4, Rt.N(2n)), lx), 2n+q, Nt.Wd.num{i}, Ao.flat.with(s1, g2), adr.more(s2, 10n, q, 2n, lx, adr.loc(s2, 10n, q, lx, {==}, fq2), Ft.below(2n+q, end, cap, t6)), (%e22 : Sp.Le(3n+q, _); q3)), ([Nt.Wd.adr{x2}, Nt.Wd.adr{3n+q}, Nt.Wd.num{0n}, Nt.Wd.num{r2}], (Nt.Wd.num{0n}, (u4, (exps.cons(s3, Rt.L(11n), [Rt.Plus(t4, Rt.N(3n)), Rt.N(0n), Rt.L(5n)], lx, Nt.Wd.adr{x2}, [Nt.Wd.adr{3n+q}, Nt.Wd.num{0n}, Nt.Wd.num{r2}], Ar.loc(s3, 11n, lx, Nt.Wd.adr{x2}, {==}), exps.cons(s3, Rt.Plus(t4, Rt.N(3n)), [Rt.N(0n), Rt.L(5n)], lx, Nt.Wd.adr{3n+q}, [Nt.Wd.num{0n}, Nt.Wd.num{r2}], adr.more(s3, 10n, q, 3n, lx, adr.loc(s3, 10n, q, lx, {==}, fq2), Ft.below(3n+q, end, cap, q3)), nums.exp(s3, 5n, r2, lx, {==}))), (rm, (+r = A.Sh.r(t); +x = Ag.Place(r, i, b); +l1 = Lc(w, i, v, a, t, b, tw, n, c, [Nt.Wd.num{q}, Nt.Wd.adr{x}, Nt.Wd.num{0n}]); +l2 = Lc(w, i, v, a, t, b, tw, n, c, [Nt.Wd.num{q}, Nt.Wd.adr{x}, Nt.Wd.num{0n}, Nt.Wd.num{0n}]); +z = Nat.add(3n+r, q); +u5 = Mark(u4, 2n+c, z); +u7 = Mark(u6, b, q); +f3 = {Ft.below(3n+r, end, cap, L.le([r, q, end], [t2], L.P{L.C{3n}, L.V{0n}}, L.V{2n}, (e2, {==}))) : K.Yes(Nt.Nat.fits(3n+r))}; +fq = {Ft.below(q, end, cap, L.le([r, q, end], [t2], L.V{1n}, L.V{2n}, (e2, {==}))) : K.Yes(Nt.Nat.fits(q))}; +fb = {t3 : K.Yes(Nt.Nat.fits(b))}; +lr = {[Nt.Wd.num{a}, Nt.Wd.num{n}, Nt.Wd.adr{c}, Nt.Wd.num{q}, Nt.Wd.adr{x}, Nt.Wd.num{0n}, Nt.Wd.num{0n}] : List<&2, Nt.Wd>}; (Nt.Wd.num{z}, (u5, (free.exp(u4, r, q, l1, add.loc(u4, 5n, r, 3n, l1, {==}, f3), {==}, Ft.below(z, end, cap, e2)), (Ao.store(u4, Nt.State.flat(u4), Nt.State.exp(u4, Rt.Plus(Rt.L(9n), Rt.N(2n)), l1), 2n+c, Nt.Wd.num{z}, {==}, plus.loc(u4, 9n, c, 2n, l1, {==}, t1), (%n4 : Sp.Le(3n+c, _); e1)), ([v, Nt.Wd.adr{x}, Nt.Wd.num{0n}, Nt.Wd.num{r}], (Nt.Wd.num{0n}, (u6, (exps.cons(u5, Rt.L(2n), [Rt.L(11n), Rt.N(0n), Rt.L(5n)], l1, v, [Nt.Wd.adr{x}, Nt.Wd.num{0n}, Nt.Wd.num{r}], Ar.loc(u5, 2n, l1, v, {==}), exps.cons(u5, Rt.L(11n), [Rt.N(0n), Rt.L(5n)], l1, Nt.Wd.adr{x}, [Nt.Wd.num{0n}, Nt.Wd.num{r}], Ar.loc(u5, 11n, l1, Nt.Wd.adr{x}, {==}), nums.exp(u5, 5n, r, l1, {==}))), (rp, (Nt.Wd.num{q}, (u7, (Ar.loc(u6, 10n, l2, Nt.Wd.num{q}, {==}), (Ao.store(u6, Nt.State.flat(u6), Nt.State.exp(u6, Set.b(), l2), b, Nt.Wd.num{q}, {==}, b.exp(u6, w, i, v, a, t, b, tw, lr, fb), (%n6 : Sp.Le(1n+b, _); L.le([b, end], [L.f.P3()], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (e3, {==})))), (Nt.Wd.arr{q, 0n, k, True{}}, (ret.exp(u7, w, q, Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{r}, Con{tw, lr}}}}}}, k, deep, Ft.eight(q, end, cap, L.le([r, q, end], [t2], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, (e2, {==}))), adr.loc(u7, 10n, q, l2, {==}, fq), cw(u7, Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{r}, Con{tw, lr}}}}}})), {==}))))))))))))))))))))))))))))))))))))))})))))),
    As.moves.trans(s, u0, u7, mv0, As.moves.trans(u0, u4, u7, m4, As.moves.trans(u4, u5, u7, As.moves.with(u4, Ao.Wrote(g4, 2n+c, Nt.Wd.num{z})), As.moves.trans(u5, u6, u7, m6, As.moves.with(u6, Ao.Wrote(g6, b, Nt.Wd.num{q})))))), stay,
    mem.push(f0, g5, g7, xs, max, c, m, vs, b, t, k, es, us, i, w0, row, h5, h7, rv, l0, cx, bl))

# the element and the entry are in two blocks
def Far(+r: Nat, +x: Nat, +q: Nat) -> Data:
  Sp.Alt(Sp.Le(Nat.add(r, x), q), Sp.Le(Nat.add(3n+r, q), x))

def three(+q: Nat, +t: A.Sh, +b: Nat, +a: Nat, +i: Nat) -> List<&2, Am.Put>:
  [Am.Put{q, A.Sh.wd(t, b)}, Am.Put{1n+q, Nt.Wd.num{a}}, Am.Put{2n+q, Nt.Wd.num{i}}]

def three.in(+q: Nat, +t: A.Sh, +b: Nat, +a: Nat, +i: Nat) -> Au.Inside(three(q, t, b, a, i), q, 3n+q):
  ((K.le.refl(q), L.le([q], [], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, {==})), ((L.le([q], [], L.V{0n}, L.P{L.C{1n}, L.V{0n}}, {==}), L.le([q], [], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{3n}, L.V{0n}}, {==})), ((L.le([q], [], L.V{0n}, L.P{L.C{2n}, L.V{0n}}, {==}), K.le.refl(3n+q)), Unit{})))

def far.out(+r: Nat, +x: Nat, +q: Nat, +t: A.Sh, +b: Nat, +a: Nat, +i: Nat, h: Far(r, x, q)) -> Am.Out(three(q, t, b, a, i), x, Nat.add(r, x)):
  match h:
    case Inl{l}:
      Au.out.below(three(q, t, b, a, i), q, 3n+q, x, Nat.add(r, x), l, three.in(q, t, b, a, i))
    case Inr{l}:
      Au.out.above(three(q, t, b, a, i), q, 3n+q, x, Nat.add(r, x), L.le([r, q, x], [L.F{L.p.P5(), L.V{2n}}], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, (l, {==})), three.in(q, t, b, a, i))

def far.move(+r: Nat, +x: Nat, +q: Nat, h: Far(r, x, q)) -> Sp.Alt(Sp.Le(Nat.add(r, x), 3n+q), Sp.Le(Nat.add(r, 3n+q), x)):
  match h:
    case Inl{l}:
      Inl{L.le([Nat.add(r, x), q], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.C{3n}, L.V{1n}}, (l, {==}))}
    case Inr{l}:
      Inr{L.le([r, q, x], [L.F{L.p.P5(), L.V{2n}}], L.p.V4(), L.V{2n}, (l, {==}))}

# the words of the chunk and of the block
def Words(+f: Nt.Wd, +c: Nat, +vs: List<&2, A.Ent>, +t: A.Sh, +b: Nat, +i: Nat, +w0: A.Row()) -> Data:
  Sp.And(Ends(c, A.Ents.end(vs, c), A.Sh.r(t), b, Ag.Place(A.Sh.r(t), i, b), A.Flat.end(f)), Sp.And(A.Is(Nt.Flat.ws(f), 2n+c, Nt.Wd.num{A.Ents.end(vs, c)}), Sp.And(A.Row.in(w0, Nt.Flat.ws(f), Ag.Place(A.Sh.r(t), i, b)), {List.length(&2, Nt.Wd, w0) == A.Sh.r(t) : Nat})))

def words.of(+f: Nt.Wd, +xs: List<&2, A.Blk>, +max: Nat, +c: Nat, +m: Nat, +vs: List<&2, A.Ent>, +t: A.Sh, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +b: Nat, +i: Nat, +w0: A.Row(), cx: Chunked(f, xs, max, c, m, vs, A.Sh.r(t)), bl: Block.at(xs, b, t, k, es, us, i, w0)) -> Sp.And(Words(f, c, vs, t, b, i, w0), Far(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b), A.Ents.end(vs, c))):
  (+flat, (+hc, room0)) = cx
  (+hb, (+get, lt0)) = bl
  +t3: L.Hy = L.F{L.P{L.P{L.C{3n}, L.V{2n}}, L.V{3n}}, L.V{4n}}
  +t2: A.Blk = A.Blk{t, k, es, us}
  -t1 = Far(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b), A.Ents.end(vs, c))
  +room = {room0 : Sp.Le(Nat.add(3n+A.Sh.r(t), A.Ents.end(vs, c)), 3n+Nat.add(m, c))}
  +lt = {lt0 : Sp.Le(1n+i, Nt.Flat.size(k))}
  ({\{Tuple: \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: i2 => _ => \{Tuple: _ => ec0 => \{Tuple: \{Tuple: \{Tuple: _ => \{Tuple: fe => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => els => \{Tuple: _ => eb0 => (+r = A.Sh.r(t); +end = A.Flat.end(f); +ec = {ec0 : Sp.Le(Nat.add(3n+m, c), end)}; +eb = {eb0 : Sp.Le(Nat.add(A.Block.size(r, Nt.Flat.size(k)), b), end)}; ((L.le([m, c, end], [L.F{L.p.P5(), L.V{2n}}], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, (ec, {==})), (L.le([r, A.Ents.end(vs, c), m, c, end], [L.F{L.p.P5(), L.p.C17()}, t3], L.p.P5(), L.V{4n}, (room, (ec, {==}))), (L.le([Nat.mul(Nt.Flat.size(k), r), b, end], [L.F{L.p.P5(), L.V{2n}}], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, (eb, {==})), K.le.trans(Nat.add(r, Ag.Place(r, i, b)), Nat.add(A.Block.size(r, Nt.Flat.size(k)), b), end, Au.place.end(r, i, Nt.Flat.size(k), b, lt), eb)))), (i2, (Ae.els.at(r, es, Nt.Flat.ws(f), 3n+b, i, w0, els, get), set.len(r, w0, Ae.fine.get(r, es, i, w0, fe, get)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hc2: Al.Block.is(A.Log{m, vs}, c, Nt.Flat.ws(f), A.Flat.end(f)) -> @hb2: Al.Block.is(t2, b, Nt.Flat.ws(f), A.Flat.end(f)) -> Words(f, c, vs, t, b, i, w0)}(Ag.dir.is(xs, f, max, c, A.Log{m, vs}, flat, hc), Ag.dir.is(xs, f, max, b, t2, flat, hb)), {\{Inl: \{Tuple: _ => e => Empty.absurd(t1, Av.not.blk(m, vs, t, k, es, us, e)); \{}}; \{Inr: \{Inl: l => Inr{L.le([A.Sh.r(t), A.Ents.end(vs, c), m, c, b, Nat.mul(i, A.Sh.r(t))], [L.F{L.p.P5(), L.p.C17()}, t3], L.p.P5(), L.P{L.V{5n}, L.P{L.C{3n}, L.V{4n}}}, (room, (l, {==})))}; \{Inr: l => Inl{L.le([Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b)), Nat.add(A.size.r(t, k), b), c, A.Ents.end(vs, c)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.C{3n}, L.V{2n}}, L.V{3n}}], L.V{0n}, L.V{3n}, (Au.place.end(A.Sh.r(t), i, Nt.Flat.size(k), b, lt), (l, (Am.ents.low(vs, c), {==}))))}; \{}}}; \{}}} : @h2: Sp.Alt(Sp.And({c == b : Nat}, {A.Log{m, vs} == t2 : A.Blk}), Sp.Alt(Sp.Le(Nat.add(3n+m, c), b), Sp.Le(Nat.add(A.size.r(t, k), b), c))) -> t1}(Ad.apart(xs, c, A.Log{m, vs}, b, t2, hc, hb)))

def ends.last(+c: Nat, +q: Nat, +r: Nat, +b: Nat, +x: Nat, +end: Nat, h: Ends(c, q, r, b, x, end)) -> Sp.Le(Nat.add(r, x), end):
  (_, (_, (_, a))) = h
  a

def ends.entry(+c: Nat, +q: Nat, +r: Nat, +b: Nat, +x: Nat, +end: Nat, h: Ends(c, q, r, b, x, end)) -> Sp.Le(Nat.add(3n+r, q), end):
  (_, (a, _)) = h
  a

def push.mid(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u0: Nt.State, +xs: List<&2, A.Blk>, +m: Nat, +vs: List<&2, A.Ent>, +c: Nat, +found: Set.found(fs),
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +ends: Ends(c, A.Ents.end(vs, c), A.Sh.r(t), b, Ag.Place(A.Sh.r(t), i, b), A.Flat.end(Nt.State.flat(u0))), +i2: A.Is(Nt.Flat.ws(Nt.State.flat(u0)), 2n+c, Nt.Wd.num{A.Ents.end(vs, c)}), +cx: Chunked(Nt.State.flat(u0), xs, max, c, m, vs, A.Sh.r(t)), +bl: Block.at(xs, b, t, k, es, us, i, w0), +stay: Ad.Stay(ds, xs),
  +rv: A.Row.is(A.Sh.r(t), row), +l0: {List.length(&2, Nt.Wd, w0) == A.Sh.r(t) : Nat}, +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: A.Yes.fits(us, b), +mv0: As.Moves(s, u0), +val: Aw.Val(s, v, row), +steps: Sp.Le(1n+A.Sh.r(t), q1),
  +rl: {Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res},
  h: Aw.Did(S3(u0, Nt.State.flat(u0), A.Ents.end(vs, c), t, b, A.Olds.top(us, 2n+b), i), G3(Nt.State.flat(u0), A.Ents.end(vs, c), t, b, A.Olds.top(us, 2n+b), i), Au.Row.puts(w0, 3n+A.Ents.end(vs, c)), Aw.Move.run(q1, Ag.Place(A.Sh.r(t), i, b), 3n+A.Ents.end(vs, c), 0n, A.Sh.r(t), S3(u0, Nt.State.flat(u0), A.Ents.end(vs, c), t, b, A.Olds.top(us, 2n+b), i), fs))) ->
  T(Set.push(), q1, L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  (+u4, (+rm, (+m4, h40))) = h
  +r = A.Sh.r(t)
  +x = Ag.Place(r, i, b)
  +q = A.Ents.end(vs, c)
  +z = Nat.add(3n+r, q)
  +a = A.Olds.top(us, 2n+b)
  +f0 = Nt.State.flat(u0)
  +end = A.Flat.end(f0)
  +e = {A.Ent{t, b, a, i, w0} : A.Ent}
  +g1 = G1(f0, q, t, b)
  +g2 = G2(f0, q, t, b, a)
  +g3 = G3(f0, q, t, b, a, i)
  +s1 = Ao.With(u0, g1)
  +s2 = Ao.With(s1, g2)
  +s3 = S3(u0, f0, q, t, b, a, i)
  +u5 = Mark(u4, 2n+c, z)
  +t1 = Nt.State.flat(u5)
  +g4 = Nt.State.flat(u4)
  +h4 = {h40 : Aw.Has(f0, Au.Entry(e, q), g4)}
  +n4 = {Aw.has.end(f0, g4, Au.Entry(e, q), h4) : {A.Flat.end(g4) == end : Nat}}
  +n5 = {Equal.sym(Nat, A.Flat.end(t1), end, (%n4 : {A.Flat.end(t1) == _ : Nat}; Aw.has.end(g4, t1, [Am.Put{2n+c, Nt.Wd.num{z}}], mark.has(u4, 2n+c, z)))) : {end == A.Flat.end(t1) : Nat}}
  +mv4 = {As.moves.trans(u0, s1, u4, As.moves.with(u0, g1), As.moves.trans(s1, s2, u4, As.moves.with(s1, g2), As.moves.trans(s2, s3, u4, As.moves.with(s2, g3), m4))) : As.Moves(u0, u4)}
  +mv5 = {As.moves.trans(s, u0, u5, mv0, As.moves.trans(u0, u4, u5, mv4, As.moves.with(u4, Ao.Wrote(g4, 2n+c, Nt.Wd.num{z})))) : As.Moves(s, u5)}
  push.close(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, u0, xs, m, vs, c, u4, cap, ends, i2, cx, bl, stay, rv, l0, len, deep, cw, fa, mv0, rl, rm, mv4, h4,
    Aw.set.run(q1, v, row, x, r, u5, t1, fs, Ac.copy.set(fs, set.copies(fs, found)), {==}, (%n5 : Ft.Cap(Sp.Pages.most(), _); cap), set.len(r, row, rv), (%n5 : Sp.Le(Nat.add(r, x), _); ends.last(c, q, r, b, x, end, ends)), steps, Aw.val.moves(s, u5, v, row, mv5, val)))

def push.some(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u0: Nt.State, +xs: List<&2, A.Blk>, +m: Nat, +vs: List<&2, A.Ent>, +c: Nat, +found: Set.found(fs),
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +cx: Chunked(Nt.State.flat(u0), xs, max, c, m, vs, A.Sh.r(t)), +bl: Block.at(xs, b, t, k, es, us, i, w0), +stay: Ad.Stay(ds, xs),
  +rv: A.Row.is(A.Sh.r(t), row), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: A.Yes.fits(us, b), +mv0: As.Moves(s, u0), +val: Aw.Val(s, v, row), +steps: Sp.Le(1n+A.Sh.r(t), q1),
  +rl: {Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res}, h: Sp.And(Words(Nt.State.flat(u0), c, vs, t, b, i, w0), Far(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b), A.Ents.end(vs, c)))) ->
  T(Set.push(), q1, L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  ((+ends, (+i2, (+in, l00))), far0) = h
  +r = A.Sh.r(t)
  +x = Ag.Place(r, i, b)
  +q = A.Ents.end(vs, c)
  +l0 = {l00 : {List.length(&2, Nt.Wd, w0) == r : Nat}}
  +far = {far0 : Far(r, x, q)}
  +a = A.Olds.top(us, 2n+b)
  +f0 = Nt.State.flat(u0)
  +end = A.Flat.end(f0)
  +g1 = G1(f0, q, t, b)
  +g2 = G2(f0, q, t, b, a)
  +g3 = G3(f0, q, t, b, a, i)
  +n3 = {Equal.trans(Nat, end, A.Flat.end(g1), A.Flat.end(g3), Aw.wrote.end(f0, q, A.Sh.wd(t, b)), (%Aw.wrote.end(g2, 2n+q, Nt.Wd.num{i}) : {A.Flat.end(g1) == _ : Nat}; Aw.wrote.end(g1, 1n+q, Nt.Wd.num{a}))) : {end == A.Flat.end(g3) : Nat}}
  push.mid(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, u0, xs, m, vs, c, found, cap, ends, i2, cx, bl, stay, rv, l0, len, deep, cw, fa, mv0, val, steps, rl,
    Aw.move.run(q1, w0, x, 3n+q, 0n, r, S3(u0, f0, q, t, b, a, i), g3, fs, all.move(fs, Ac.copy.all(fs, set.copies(fs, found))), Ao.flat.with(Ao.With(Ao.With(u0, g1), g2), g3), (%n3 : Ft.Cap(Sp.Pages.most(), _); cap), (%l0 : {Te.add.of5(w0) == _ : Nat}; K.add.zero(List.length(&2, Nt.Wd, w0))),
      far.move(r, x, q, far), (%n3 : Sp.Le(Nat.add(r, x), _); ends.last(c, q, r, b, x, end, ends)), (%n3 : Sp.Le(Nat.add(r, 3n+q), _); L.le([r, q, end], [L.F{L.p.P5(), L.V{2n}}], L.p.V4(), L.V{2n}, (ends.entry(c, q, r, b, x, end, ends), {==}))),
      Am.row.stay(r, w0, three(q, t, b, a, i), Nt.Flat.ws(f0), x, Nat.add(r, x), x, K.le.refl(x), K.le.refl(Nat.add(r, x)), far.out(r, x, q, t, b, a, i, far), l0, in), (%Equal.sym(Nat, List.length(&2, Nt.Wd, w0), r, l0) : Sp.Le(1n+_, q1); steps)))

def push.open(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u0: Nt.State, +xs: List<&2, A.Blk>, +m: Nat, +vs: List<&2, A.Ent>, +c: Nat, +found: Set.found(fs),
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +cx: Chunked(Nt.State.flat(u0), xs, max, c, m, vs, A.Sh.r(t)), bl: Block.at(ds, b, t, k, es, us, i, w0), +stay: Ad.Stay(ds, xs),
  +rv: A.Row.is(A.Sh.r(t), row), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: A.Yes.fits(us, b), +mv0: As.Moves(s, u0), +val: Aw.Val(s, v, row), +steps: Sp.Le(1n+A.Sh.r(t), q1),
  +rl: {Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res}) -> T(Set.push(), q1, L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  (hb, more) = bl
  +bx = {(Ad.stay.has(ds, xs, b, A.Blk{t, k, es, us}, {==}, stay, hb), more) : Block.at(xs, b, t, k, es, us, i, w0)}
  push.some(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, u0, xs, m, vs, c, found, cap, cx, bx, stay, rv, len, deep, cw, fa, mv0, val, steps, rl, words.of(Nt.State.flat(u0), xs, max, c, m, vs, t, k, es, us, b, i, w0, cx, bx))

# The copy from the code
# ----------------------

def Facts(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +q: Nat) -> Data:
  Sp.And(Set.found(fs), Sp.And(Sp.le.most(max), Sp.And({Nt.State.flat(s) == f : Nt.Wd}, Sp.And({Sp.State.max(s) == max : Nat}, Sp.And(A.Flat.is(f, ds, max), Sp.And(Ac.Copy.good(t, k, i, s0, ea, Some{row}), Sp.And(Af.Source(ds, t, b, y, a, ea), Sp.And(Sp.Le(Ac.Steps(max), q), Ac.Copy.val(s, v, Some{row})))))))))

def copy.args(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +ls: List<&2, Nt.Wd>) -> {Nt.State.exps(u, [Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.L(4n)], Ls(w, i, v, a, t, b, tw, ls)) == Some{[w, Nt.Wd.num{i}, v, A.Sh.wd(t, b)]} : Maybe<&2, List<&2, Nt.Wd>>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      {==}

def yes(-e: Maybe<&2, Bool>, +b: Bool, +c: Bool, h: {e == Some{b} : Maybe<&2, Bool>}, +t: {b == c : Bool}) -> {e == Some{c} : Maybe<&2, Bool>}:
  %t : {e == Some{_} : Maybe<&2, Bool>}
  h

# the test of a small array
def small.test(s: Nt.State, u: Nt.State, +w: Nt.Wd, +n: Nat, +ls: List<&2, Nt.Wd>, h: Cw(s, w, n)) -> {Nt.State.test(u, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), Con{w, ls}) == Some{Nat.is_lt(64n, n)} : Maybe<&2, Bool>}:
  match s u:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, Rt.Block.count(Rt.L(0n)), [w]), Some{Nt.Wd.num{n}}, h) : {Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{64n}}, _) == Some{Nat.is_lt(64n, n)} : Maybe<&2, Bool>}
      {==}

def t.some(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ls: List<&2, Nt.Wd>, +cw: Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)), +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> T(Set.some(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, ls), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  +t6: Nt.Wd = Nt.Wd.arr{a, s0, k, uw}
  -t5 = Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)
  +t4 = Ls(t6, i, v, a, t, b, tw, ls)
  +t3 = small.test(s, s, t6, Nt.Flat.size(k), Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{A.Sh.r(t)}, Con{tw, ls}}}}}}, cw)
  +t1 = Ac.Copy.tree(t, k, i, s0, ea, Some{row})
  {\{Inl: c => (+l = t4; Inl{(s, (Inl{(yes(Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), l), Nat.is_lt(64n, Nt.Flat.size(k)), True{}, t3, c), Ar.ret.does(s, q1, Nt.Wd.none{}, l, fs))}, (As.moves.refl(s), {\{Tuple: _ => \{Tuple: _ => \{Tuple: hf2 => \{Tuple: _ => \{Tuple: flat2 => _ => (%Equal.sym(Nt.Wd, Nt.State.flat(s), f, hf2) : A.Flat.is(_, ds, max); flat2); \{}}; \{}}; \{}}; \{}}; \{}} : @h4: t5 -> A.is.flat(s, ds, max)}(h))))}); \{Inr: c => (+l = t4; t.map(Set.copy(), Set.some(), q1, l, l, s, fs, ds, max, k, t1, {\{Tuple: found => \{Tuple: hm => \{Tuple: hf => \{Tuple: hx => \{Tuple: flat => \{Tuple: good => \{Tuple: from => \{Tuple: steps => val => (+w = {t6 : Nt.Wd}; {\{Inl: \{Tuple: t2 => \{Tuple: e2 => rest => Inl{(t2, (([w, Nt.Wd.num{i}, v, A.Sh.wd(t, b)], (copy.args(s, w, i, v, a, t, b, tw, ls), e2)), rest))}; \{}}; \{}}; \{Inr: \{Tuple: a2 => \{Tuple: t2 => \{Tuple: xs => \{Tuple: e2 => rest => Inr{(a2, (t2, (xs, (([w, Nt.Wd.num{i}, v, A.Sh.wd(t, b)], (copy.args(s, w, i, v, a, t, b, tw, ls), e2)), rest))))}; \{}}; \{}}; \{}}; \{}}; \{}}} : @h2: Ad2.Tries(ds, max, s, Ac.Copy.run(q1, w, i, v, A.Sh.wd(t, b), s, fs), k, t1) -> T(Set.copy(), q1, Ls(w, i, v, a, t, b, tw, ls), s, fs, ds, max, k, t1)}(Ad2.bears.tries(ds, max, s, Ac.Copy.run(q1, t6, i, v, A.Sh.wd(t, b), s, fs), k, t1, Ac.copy.born(q1, a, s0, k, uw, i, v, Some{row}, t, b, y, ds, ea, max, s, f, fs, set.copies(fs, found), hm, hf, hx, flat, good, from, steps, val)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h3: t5 -> T(Set.copy(), q1, t4, s, fs, ds, max, k, t1)}(h), o => g => Inr{(yes(Nt.State.test(s, Nt.Test.lt{}, Rt.N(64n), Rt.Block.count(Rt.L(0n)), l), Nat.is_lt(64n, Nt.Flat.size(k)), False{}, t3, c), g)})); \{}}} : @d2: Ae.Known(Nat.is_lt(64n, Nt.Flat.size(k))) -> T(Set.some(), q1, t4, s, fs, ds, max, k, t1)}(Ae.known(Nat.is_lt(64n, Nt.Flat.size(k))))

# The tests before the push
# -------------------------

def size.exp(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +ls: List<&2, Nt.Wd>, +fb: K.Yes(Nt.Nat.fits(1n+b)), +f0: K.Yes(Nt.Nat.fits(b))) -> {Nt.State.exp(u, Rt.Plus(Set.b(), Rt.N(1n)), Ls(w, i, v, a, t, b, tw, ls)) == Some{Nt.Wd.adr{1n+b}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.adr{}, A.Sh.wd(t, b), Nt.Wd.none{}), Some{Nt.Wd.num{1n}}, Nt.Wd.adr{b}, Nt.Wd.num{1n}, Some{Nt.Wd.adr{1n+b}}, Ag.sh.adr(t, b, f0), {==}, Ao.plus(b, 1n, 1n+b, {==}, fb))

def size.inj(+k: Nat, +j: Nat, +lk: Sp.Le(k, Nt.Flat.depth()), +lj: Sp.Le(j, Nt.Flat.depth()), e: {Nt.Flat.size(k) == Nt.Flat.size(j) : Nat}) -> {k == j : Nat}:
  K.some.inj(Nat, k, j, (%An.log.size(24n, k, lk) : {_ == Some{j} : Maybe<&2, Nat>}; (%Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), e) : {Nt.Flat.log(24n, _) == Some{j} : Maybe<&2, Nat>}; An.log.size(24n, j, lj))))

def whole.test(s: Nt.State, u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +m: Nat, +n: Nat, +z: Nat, h: Cw(s, w, z)) -> {Nt.State.test(u, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n), Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{m}, Nt.Wd.num{n}])) == Some{Nat.is_eq(z, n)} : Maybe<&2, Bool>}:
  match s u:
    case Nt.State{+m1, +g1, +p1, +x1, +o1} Nt.State{_, _, _, _, _}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, Rt.Block.count(Rt.L(0n)), [w]), Some{Nt.Wd.num{z}}, h) : {Nt.Exp.test.run(Nt.Test.eq{}, _, Some{Nt.Wd.num{n}}) == Some{Nat.is_eq(z, n)} : Maybe<&2, Bool>}
      {==}

def newest.test(u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +m: Nat, +fits: K.Yes(Nt.Nat.fits(m))) -> {Nt.State.test(u, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n)), Rt.L(3n), Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{m}])) == Some{Nat.is_eq(m, a)} : Maybe<&2, Bool>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.test.at(Nt.Test.eq{}, Te2.run.plus(m), Some{Nt.Wd.adr{a}}, Nt.Wd.adr{m}, Nt.Wd.adr{a}, Some{Nat.is_eq(m, a)}, Ao.plus(0n, m, m, K.add.zero(m), fits), {==}, {==})

def facts.eq(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> {Nt.State.flat(s) == f : Nt.Wd}:
  (_, (_, (a1, _))) = h
  a1

def vers.top(us: List<&2, A.Old>, +es: List<&2, A.Row()>, +p: Nat, +a: Nat, +ea: List<&2, A.Row()>, +e: {A.Olds.top(us, p) == a : Nat}, +h: {A.Vers.at(us, es, p, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> {es == ea : List<&2, A.Row()>}:
  match us e:
    case Nil{} +e1:
      Ae.pick.yes(Nat.is_eq(p, a), es, None{}, ea, (%e1 : K.Yes(Nat.is_eq(p, _)); K.eq.refl(p)), h)
    case Con{+u, +rest} +e1:
      +z = {A.Old.adr(u) : Nat}
      Ae.pick.yes(Nat.is_eq(z, a), es, A.Vers.at(rest, A.Els.undo(es, u), p, a), ea, (%e1 : K.Yes(Nat.is_eq(z, _)); K.eq.refl(z)), h)

def zero.of(+n: Nat, s: Nat, h: Sp.Le(Nat.add(n, s), n)) -> {0n == s : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      K.ff({0n == 1n+p : Nat}, L.le([n, p], [L.F{L.p.P(), L.V{0n}}], L.C{1n}, L.C{0n}, (h, {==})))

def log.at(q1: Nat, +r: Nat, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.le.most(max), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +le: Sp.Le(3n+r, 11n), +steps: Sp.Le(Ac.Steps(max), q1)) ->
  Alo.Got(ds, max, 3n+r, s, Alo.Log.run(q1, 3n+r, s, fs)):
  match q1:
    case 0n:
      K.ff(Alo.Got(ds, max, 3n+r, s, Alo.Log.run(0n, 3n+r, s, fs)), L.le([Ad2.Most(max)], [L.F{L.p.V10(), L.C{0n}}], L.C{1n}, L.C{0n}, (steps, {==})))
    case 1n:
      K.ff(Alo.Got(ds, max, 3n+r, s, Alo.Log.run(1n, 3n+r, s, fs)), L.le([Ad2.Most(max)], [L.F{L.p.V10(), L.C{1n}}], L.C{1n}, L.C{0n}, (steps, {==})))
    case 2n:
      K.ff(Alo.Got(ds, max, 3n+r, s, Alo.Log.run(2n, 3n+r, s, fs)), L.le([Ad2.Most(max)], [L.F{L.p.V10(), L.C{2n}}], L.C{1n}, L.C{0n}, (steps, {==})))
    case 3n+(+q):
      Alo.log.run(q, 3n+r, ds, max, s, f, fs, {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => a => a; \{}}; \{}}; \{}} : @h2: Set.found(fs) -> Alo.Log.found(fs)}(found), hm, hf, hx, flat, K.le.trans(3n+r, 11n, 4093n, le, Gn.lit.le(11, 4093, {==})),
        L.le([max, q, A.Dir.end(ds), Ad2.Most(max), A.Flat.end(f)], [L.F{L.P{L.V{3n}, L.P{L.V{3n}, L.C{8n}}}, L.P{L.C{3n}, L.V{1n}}}, L.F{L.V{0n}, L.V{3n}}, L.F{L.V{2n}, L.V{4n}}, L.F{L.V{4n}, L.V{3n}}], L.P{L.V{0n}, L.V{2n}}, L.P{L.C{1n}, L.V{1n}}, (steps, (Ac.max.most(max), (Ar.flat.end(f, ds, max, flat), (Ad2.end.most(f, ds, max, flat), {==}))))))

def facts.row(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +w: List<&2, Nt.Wd>, h: Ac.Copy.good(t, k, i, s0, ea, Some{w})) -> Sp.And(Sp.Le(1n+i, Nt.Flat.size(k)), A.Row.is(A.Sh.r(t), w)):
  (_, (a, _)) = h
  a

# what is known of the block of a version
def Block.of(+f: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +a: Nat, +ea: List<&2, A.Row()>) -> Data:
  Sp.And(A.Dir.has(ds, b, A.Blk{t, j, es, us}), Sp.And({A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, Sp.And(Sp.Le(j, Nt.Flat.depth()), Sp.And({A.Els.len(es) == Nt.Flat.size(j) : Nat}, Sp.And(A.Is(Nt.Flat.ws(f), b, Nt.Wd.num{A.Olds.top(us, 2n+b)}), Sp.And(A.Is(Nt.Flat.ws(f), 1n+b, Nt.Wd.num{Nt.Flat.size(j)}), Sp.And(Sp.Le(3n+b, A.Flat.end(f)), A.Yes.fits(us, b))))))))

def l8(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +j: Nat, +us: List<&2, A.Old>) -> List<&2, Nt.Wd>:
  Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{A.Olds.top(us, 2n+b)}, Nt.Wd.num{Nt.Flat.size(j)}])

def t.newest(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +dk: Sp.Le(k, Nt.Flat.depth()), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), d: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a))) -> T(Set.newest(), q1, Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, [Nt.Wd.num{A.Olds.top(us, 2n+b)}]), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match bl d:
    case Tuple{+has, Tuple{+at, Tuple{+dj, Tuple{+len, Tuple{+top, Tuple{+size, Tuple{+hi, +ft}}}}}}} Inl{+c1}:
      -t9 = A.Row.is(A.Sh.r(t), row)
      -t7 = Sp.Le(1n+i, Nt.Flat.size(k))
      +t6: Nt.Wd = Nt.Wd.arr{a, s0, k, uw}
      +t3 = whole.test(s, s, t6, i, v, a, t, b, tw, A.Olds.top(us, 2n+b), Nt.Flat.size(j), Nt.Flat.size(k), cw)
      +t2 = Ac.Copy.tree(t, k, i, s0, ea, Some{row})
      +t1 = l8(t6, i, v, a, t, b, tw, j, us)
      +u = A.Olds.top(us, 2n+b)
      +n = Nt.Flat.size(j)
      +end = A.Flat.end(f)
      +w = {t6 : Nt.Wd}
      +l = Ls(w, i, v, a, t, b, tw, [Nt.Wd.num{u}])
      +hf = {facts.eq(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, h) : {Nt.State.flat(s) == f : Nt.Wd}}
      t.map(Set.whole(), Set.newest(), q1, l8(w, i, v, a, t, b, tw, j, us), l, s, fs, ds, max, k, t2, {\{Inl: +c12 => (+t8 = K.eq.nat(Nt.Flat.size(k), Nt.Flat.size(j), c12); (+l2 = t1; t.map(Set.push(), Set.whole(), q1, l2, l2, s, fs, ds, max, k, t2, {\{Tuple: +found => \{Tuple: +hm => \{Tuple: hf2 => \{Tuple: hx => \{Tuple: +flat => \{Tuple: +good => \{Tuple: _ => \{Tuple: +steps => \{Tuple: _ => val0 => \{Tuple: has2 => \{Tuple: at2 => \{Tuple: dj2 => \{Tuple: +len2 => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => ft02 => (+val = {val0 : Aw.Val(s, v, row)}; +ft2 = {ft02 : A.Yes.fits(us, b)}; +w2 = {t6 : Nt.Wd}; +t5 = L8(w2, i, v, A.Olds.top(us, 2n+b), t, b, tw, Nt.Flat.size(j)); -t4 = l8(w2, i, v, a, t, b, tw, j, us); +n2 = Nt.Flat.size(j); +p = {2n+b : Nat}; +ro = {facts.row(t, k, i, s0, ea, row, good) : Sp.And(t7, t9)}; +ee = {vers.top(us, es, p, a, ea, K.eq.nat(u, a, c1), at2) : {es == ea : List<&2, A.Row()>}}; +kj = {Equal.sym(Nat, j, k, size.inj(j, k, dj, dk, Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), t8))) : {k == j : Nat}}; +lt = {(%kj : Sp.Le(1n+i, Nt.Flat.size(_)); K.p2.fst(t7, t9, ro)) : Sp.Le(1n+i, n2)}; +le = {(%kj : Sp.Le(Nat.add(Nt.Flat.size(_), s0), A.Els.len(ea)); Ac.good.le(t, k, i, s0, ea, Some{row}, good)) : Sp.Le(Nat.add(n2, s0), A.Els.len(ea))}; +e0 = {zero.of(n2, s0, (%len2 : Sp.Le(Nat.add(n2, s0), _); %Equal.sym(List<&2, A.Row()>, es, ea, ee) : Sp.Le(Nat.add(n2, s0), A.Els.len(_)); le)) : {0n == s0 : Nat}}; +cj = {(%kj : Cw(s, w2, Nt.Flat.size(_)); cw) : Cw(s, w2, n2)}; +rs = {K.p2.snd(Sp.Le(1n, A.Sh.r(t)), Sp.Le(A.Sh.r(t), 8n), Ad2.sh.most(t, Ac.good.sh(t, k, i, s0, ea, Some{row}, good))) : Sp.Le(A.Sh.r(t), 8n)}; %size.inj(j, k, dj, dk, Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), t8)) : T(Set.push(), q1, t4, s, fs, ds, max, _, Ac.Copy.tree(t, _, i, s0, ea, Some{row})); %e0 : T(Set.push(), q1, t4, s, fs, ds, max, j, Ac.Copy.tree(t, j, i, _, ea, Some{row})); %ee : T(Set.push(), q1, t4, s, fs, ds, max, j, Ac.Copy.tree(t, j, i, 0n, _, Some{row})); %K.eq.nat(u, a, c1) : T(Set.push(), q1, l8(w2, i, v, _, t, b, tw, j, us), s, fs, ds, max, j, Ac.Copy.tree(t, j, i, 0n, es, Some{row})); {\{Tuple: +w0 => get0 => (+get = {get0 : {A.Els.get(es, i) == Some{w0} : Maybe<&2, A.Row()>}}; +r = A.Sh.r(t); {\{Tuple: +u2 => \{Tuple: mv => \{Inl: \{Tuple: e => is0 => (+r2 = A.Sh.r(t); +l0 = t5; +ln = Ls(w2, i, v, A.Olds.top(us, 2n+b), t, b, tw, [Nt.Wd.num{A.Olds.top(us, 2n+b)}, Nt.Wd.num{Nt.Flat.size(j)}, Nt.Wd.none{}]); Inl{(u2, (([Nt.Wd.num{3n+r2}], (Nt.Wd.none{}, (u2, (exps.cons(s, Rt.Add(Rt.L(5n), Rt.N(3n)), Nil{}, l0, Nt.Wd.num{3n+r2}, Nil{}, add.loc(s, 5n, r2, 3n, l0, {==}, Ft.fits.le(3n+r, 11, rs)), nil.exp(s, l0)), (e, Inl{(Ar.none.test(u2, 9n, Nt.Wd.none{}, True{}, ln, {==}, {==}), Ar.ret.does(u2, q1, Nt.Wd.none{}, ln, fs))}))))), (mv, is0)))}); \{}}; \{Inr: \{Tuple: c2 => \{Tuple: e => \{Tuple: +xs => \{Tuple: m => \{Tuple: vs => \{Tuple: +flat2 => \{Tuple: hc => \{Tuple: room => stay0 => push.open(q1, w2, i, v, row, t, b, tw, j, es, us, w0, s, fs, ds, max, u2, xs, m, vs, c2, found, As.flat.cap(Nt.State.flat(u2), xs, max, hm, flat2), (flat2, (hc, room)), (has2, (get, lt)), stay0, K.p2.snd(t7, t9, ro), len2, dj2, u3 => ls => cw.of(s, u3, w2, Nt.Flat.size(j), ls, cj), ft2, mv, val, L.le([r, q1], [L.F{L.V{0n}, L.C{8n}}, L.F{L.C{12n}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (rs, (An2.some.steps(max, q1, f, ds, flat, steps), {==}))), e); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}; \{}} : @h2: Alo.Got(ds, max, 3n+A.Sh.r(t), s, Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs)) -> T(Set.push(), q1, t5, s, fs, ds, max, j, Tree.push(t, j, i, es, row))}(log.at(q1, r, ds, max, s, f, fs, found, hm, hf2, hx, flat, rs, steps))); \{}} : @g2: Hp.Ex(A.Row(), x => {A.Els.get(es, i) == Some{x} : Maybe<&2, A.Row()>}) -> T(Set.push(), q1, l8(w2, i, v, A.Olds.top(us, 2n+b), t, b, tw, j, us), s, fs, ds, max, j, Ac.Copy.tree(t, j, i, 0n, es, Some{row}))}(Ae.get.some(es, i, (%Equal.sym(Nat, A.Els.len(es), n2, len2) : Sp.Le(1n+i, _); lt)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+h3: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1) -> @+bl2: Block.of(f, ds, t, b, j, es, us, a, ea) -> T(Set.push(), q1, t1, s, fs, ds, max, k, t2)}(h, (has, (at, (dj, (len, (top, (size, (hi, ft)))))))), o2 => g3 => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n), l2), Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), True{}, t3, c12), g3)}))); \{Inr: c12 => (+l2 = t1; t.map(Set.some(), Set.whole(), q1, l2, l2, s, fs, ds, max, k, t2, t.some(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, [Nt.Wd.num{A.Olds.top(us, 2n+b)}, Nt.Wd.num{Nt.Flat.size(j)}], cw, h), o2 => g3 => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n), l2), Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), False{}, t3, c12), g3)})); \{}}} : @d2: Ae.Known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j))) -> T(Set.whole(), q1, t1, s, fs, ds, max, k, t2)}(Ae.known(Nat.is_eq(Nt.Flat.size(k), n))),
        o => g => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n)), Rt.L(3n), l), Nat.is_eq(u, a), True{}, newest.test(s, w, i, v, a, t, b, tw, u, ft), c1), (Nt.Wd.num{n}, (Ao.fetch(s, f, Nt.State.exp(s, Rt.Plus(Set.b(), Rt.N(1n)), l), 1n+b, Nt.Wd.num{n}, hf, size.exp(s, w, i, v, a, t, b, tw, [Nt.Wd.num{u}], Ft.below(1n+b, end, c, L.le([b, end], [L.f.P3()], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (hi, {==}))), Ft.below(b, end, c, L.le([b, end], [L.f.P3()], L.V{0n}, L.V{1n}, (hi, {==})))), L.le([b, end], [L.f.P3()], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, (hi, {==})), size), g)))})
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, ft0}}}}}}} Inr{+c1}:
      +ft = {ft0 : A.Yes.fits(us, b)}
      +l = Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, [Nt.Wd.num{A.Olds.top(us, 2n+b)}])
      t.map(Set.some(), Set.newest(), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.some(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, [Nt.Wd.num{A.Olds.top(us, 2n+b)}], cw, h),
        o => g => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n)), Rt.L(3n), l), Nat.is_eq(A.Olds.top(us, 2n+b), a), False{}, newest.test(s, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, A.Olds.top(us, 2n+b), ft), c1), g)})

# The code for an element of k fields
# -----------------------------------

# the locals xs, then ys
def Fw.App(xs: List<&2, Nt.Wd>, +ys: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match xs:
    case Nil{}:
      ys
    case Con{+x, rest}:
      Con{x, Fw.App(rest, ys)}

def fw.app.snoc(xs: List<&2, Nt.Wd>, +y: Nt.Wd, +zs: List<&2, Nt.Wd>) -> {Fw.App(Nt.Wds.snoc(xs, y), zs) == Fw.App(xs, Con{y, zs}) : List<&2, Nt.Wd>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %fw.app.snoc(rest, y, zs) : {Con{x, Fw.App(Nt.Wds.snoc(rest, y), zs)} == Con{x, _} : List<&2, Nt.Wd>}
      {==}

def fw.app.nil(xs: List<&2, Nt.Wd>) -> {Fw.App(xs, Nil{}) == xs : List<&2, Nt.Wd>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %fw.app.nil(rest) : {Con{x, Fw.App(rest, Nil{})} == Con{x, _} : List<&2, Nt.Wd>}
      {==}

def fw.get.app(xs: List<&2, Nt.Wd>, +ys: List<&2, Nt.Wd>, n: Nat, +y: Nt.Wd, h: {Nt.Wds.get(xs, n) == Some{y} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(Fw.App(xs, ys), n) == Some{y} : Maybe<&2, Nt.Wd>}:
  match xs n:
    case Nil{} _:
      K.none.some(Nt.Wd, {Nt.Wds.get(Fw.App(xs, ys), n) == Some{y} : Maybe<&2, Nt.Wd>}, y, h)
    case Con{_, _} 0n:
      h
    case Con{_, +rest} 1n+(+p):
      fw.get.app(rest, ys, p, y, h)

def fw.get.snoc(xs: List<&2, Nt.Wd>, +z: Nt.Wd, n: Nat, +y: Nt.Wd, h: {Nt.Wds.get(xs, n) == Some{y} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.get(Nt.Wds.snoc(xs, z), n) == Some{y} : Maybe<&2, Nt.Wd>}:
  match xs n:
    case Nil{} _:
      K.none.some(Nt.Wd, {Nt.Wds.get(Nt.Wds.snoc(xs, z), n) == Some{y} : Maybe<&2, Nt.Wd>}, y, h)
    case Con{_, _} 0n:
      h
    case Con{_, +rest} 1n+(+p):
      fw.get.snoc(rest, z, p, y, h)

def fw.get.end(xs: List<&2, Nt.Wd>, +z: Nt.Wd) -> {Nt.Wds.get(Nt.Wds.snoc(xs, z), List.length(&2, Nt.Wd, xs)) == Some{z} : Maybe<&2, Nt.Wd>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      fw.get.end(rest, z)

def fw.len.snoc(xs: List<&2, Nt.Wd>, +z: Nt.Wd) -> {Te.length.of3(xs, z) == 1n+List.length(&2, Nt.Wd, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %fw.len.snoc(rest, z) : {1n+Te.length.of3(rest, z) == 1n+_ : Nat}
      {==}

# the local i of the locals ls, i of them, after one more
def fw.get.new(+ls: List<&2, Nt.Wd>, +z: Nt.Wd, +i: Nat, hl: {List.length(&2, Nt.Wd, ls) == i : Nat}) -> {Nt.Wds.get(Nt.Wds.snoc(ls, z), i) == Some{z} : Maybe<&2, Nt.Wd>}:
  %hl : {Nt.Wds.get(Nt.Wds.snoc(ls, z), _) == Some{z} : Maybe<&2, Nt.Wd>}
  fw.get.end(ls, z)

def fw.len.new(+ls: List<&2, Nt.Wd>, +z: Nt.Wd, +i: Nat, hl: {List.length(&2, Nt.Wd, ls) == i : Nat}) -> {Te.length.of3(ls, z) == 1n+i : Nat}:
  %hl : {Te.length.of3(ls, z) == 1n+_ : Nat}
  fw.len.snoc(ls, z)

# the state s, whose memory of arrays is f, after the words w are written from x on
def Fw.Mv(w: List<&2, Nt.Wd>, +s: Nt.State, +f: Nt.Wd, +x: Nat) -> Nt.State:
  match w:
    case Nil{}:
      s
    case Con{+y, rest}:
      Fw.Mv(rest, Ao.With(s, Ao.Wrote(f, x, y)), Ao.Wrote(f, x, y), 1n+x)

def fw.mv.moves(w: List<&2, Nt.Wd>, +s: Nt.State, +f: Nt.Wd, +x: Nat) -> As.Moves(s, Fw.Mv(w, s, f, x)):
  match w:
    case Nil{}:
      As.moves.refl(s)
    case Con{+y, +rest}:
      +g = Ao.Wrote(f, x, y)
      As.moves.trans(s, Ao.With(s, g), Fw.Mv(rest, Ao.With(s, g), g, 1n+x), As.moves.with(s, g), fw.mv.moves(rest, Ao.With(s, g), g, 1n+x))

def fw.mv.has(w: List<&2, Nt.Wd>, +s: Nt.State, +f: Nt.Wd, +x: Nat, +hf: {Nt.State.flat(s) == f : Nt.Wd}) -> Aw.Has(f, Au.Row.puts(w, x), Nt.State.flat(Fw.Mv(w, s, f, x))):
  match w:
    case Nil{}:
      %hf : Aw.Has(_, w, Nt.State.flat(s))
      ({==}, {==})
    case Con{+y, +rest}:
      +g = Ao.Wrote(f, x, y)
      fw.mv.has(rest, Ao.With(s, g), g, 1n+x, Ao.flat.with(s, g))

# the words w, at ea from the word j on, move to 3+qa: the locals el and ql have these addresses, and the local i is the next one
def fw.move.does(k: Nat, w: List<&2, Nt.Wd>, +j: Nat, +i: Nat, +el: Nat, +ql: Nat, +ea: Nat, +qa: Nat, +r: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, c: Nt.Ins, +q1: Nat, +o: Nt.Res,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +len: {List.length(&2, Nt.Wd, w) == k : Nat}, +sum: {Te.add.of2(w, j) == r : Nat},
  +far: Sp.Alt(Sp.Le(Nat.add(r, ea), 3n+qa), Sp.Le(Nat.add(r, 3n+qa), ea)), +top: Sp.Le(Nat.add(r, ea), A.Flat.end(f)), +hi: Sp.Le(Nat.add(r, 3n+qa), A.Flat.end(f)), +in: A.Row.in(w, Nt.Flat.ws(f), Nat.add(j, ea)),
  +he: {Nt.Wds.get(ls, el) == Some{Nt.Wd.adr{ea}} : Maybe<&2, Nt.Wd>}, +hq: {Nt.Wds.get(ls, ql) == Some{Nt.Wd.adr{qa}} : Maybe<&2, Nt.Wd>}, +hl: {List.length(&2, Nt.Wd, ls) == i : Nat},
  g: D.Does(c, q1, Fw.App(ls, w), Fw.Mv(w, s, f, Nat.add(j, 3n+qa)), fs, o)) -> D.Does(Rt.Set.move(k, j, i, Rt.L(el), Rt.L(ql), c), q1, ls, s, fs, o):
  match k w in:
    case 0n Nil{} _:
      %fw.app.nil(ls) : D.Does(c, q1, _, s, fs, o)
      g
    case 0n Con{_, +rest} _:
      K.zero.succ(D.Does(c, q1, ls, s, fs, o), List.length(&2, Nt.Wd, rest), Equal.sym(Nat, 1n+List.length(&2, Nt.Wd, rest), 0n, len))
    case 1n+(+p) Nil{} _:
      K.zero.succ(D.Does(Rt.Set.move(1n+p, j, i, Rt.L(el), Rt.L(ql), c), q1, ls, s, fs, o), p, len)
    case 1n+(+p) Con{+y, +rest} Tuple{+has, +more}:
      +n = List.length(&2, Nt.Wd, rest)
      +end = A.Flat.end(f)
      +x = Nat.add(j, 3n+qa)
      +t3 = Aw.wrote.end(f, x, y)
      +g1 = Ao.Wrote(f, x, y)
      +t1 = Ao.With(s, g1)
      +l1 = Nt.Wds.snoc(ls, y)
      -t2 = Nt.State.exp(s, Rt.Plus(Rt.L(ql), Rt.N(3n+j)), l1)
      +le = {L.eq.le(1n+Nat.add(n, j), r, sum) : Sp.Le(1n+Nat.add(n, j), r)}
      +ir = {L.le([j, r, n], [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (le, {==})) : Sp.Le(1n+j, r)}
      +ia = {L.le([j, ea, r, end], [L.f.P8(), L.f.P10()], L.p.C(), L.V{3n}, (ir, (top, {==}))) : Ao.In(f, Nat.add(j, ea))}
      +ix = {L.le([j, 3n+qa, r, end], [L.f.P8(), L.f.P10()], L.p.C(), L.V{3n}, (ir, (hi, {==}))) : Ao.In(f, x)}
      +fa = {Ft.below(Nat.add(j, ea), end, cap, K.le.trans(Nat.add(j, ea), 1n+Nat.add(j, ea), end, L.le.up(1n, Nat.add(j, ea)), ia)) : K.Yes(Nt.Nat.fits(Nat.add(j, ea)))}
      +fx = {Ft.below(x, end, cap, L.trans.up(x, end, ix)) : K.Yes(Nt.Nat.fits(x))}
      +ex = {(%Equal.sym(Nat, Nat.add(j, 3n+qa), 3n+Nat.add(j, qa), K.add.swap(3n, j, qa)) : {t2 == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>};
        plus.loc(s, ql, qa, 3n+j, l1, fw.get.snoc(ls, y, ql, Nt.Wd.adr{qa}, hq), (%Equal.sym(Nat, Nat.add(3n+j, qa), x, Equal.sym(Nat, Nat.add(j, 3n+qa), 3n+Nat.add(j, qa), K.add.swap(3n, j, qa))) : K.Yes(Nt.Nat.fits(_)); fx))) :
        {t2 == Some{Nt.Wd.adr{x}} : Maybe<&2, Nt.Wd>}}
      +e1 = {(%t3 : Ft.Cap(Sp.Pages.most(), _); cap) : Ft.Cap(Sp.Pages.most(), A.Flat.end(g1))}
      (y, (Ao.fetch(s, f, Nt.State.exp(s, Rt.Plus(Rt.L(el), Rt.N(j)), ls), Nat.add(j, ea), y, hf, plus.loc(s, el, ea, j, ls, he, fa), ia, has),
        (y, (t1, (Ar.loc(s, i, l1, y, fw.get.new(ls, y, i, hl)), (Ao.store(s, f, t2, x, y, hf, ex, ix),
          fw.move.does(p, rest, 1n+j, 1n+i, el, ql, ea, qa, r, l1, t1, g1, fs, c, q1, o, Ao.flat.with(s, g1), e1, K.succ.inj(n, p, len), (%sum : {Nat.add(n, 1n+j) == _ : Nat}; K.add.succ(n, j)), far,
            (%t3 : Sp.Le(Nat.add(r, ea), _); top), (%t3 : Sp.Le(Nat.add(r, 3n+qa), _); hi),
            Am.row.out(rest, [Am.Put{x, y}], Nt.Flat.ws(f), 1n+Nat.add(j, ea), Nat.add(n, 1n+Nat.add(j, ea)), 1n+Nat.add(j, ea), K.le.refl(1n+Nat.add(j, ea)), K.le.refl(Nat.add(n, 1n+Nat.add(j, ea))),
              (Aw.move.apart(j, 3n+qa, n, ea, r, le, ir, far), Unit{}), more),
            fw.get.snoc(ls, y, el, Nt.Wd.adr{ea}, he), fw.get.snoc(ls, y, ql, Nt.Wd.adr{qa}, hq), fw.len.new(ls, y, i, hl),
            (%Equal.sym(List<&2, Nt.Wd>, Fw.App(Nt.Wds.snoc(ls, y), rest), Fw.App(ls, w), fw.app.snoc(ls, y, rest)) : D.Does(c, q1, _, Fw.Mv(rest, t1, g1, 1n+x), fs, o); g))))))))

# the words w are the locals from n on
def Fw.Locs(+ls: List<&2, Nt.Wd>, +n: Nat, w: List<&2, Nt.Wd>) -> Data:
  match w:
    case Nil{}:
      Unit
    case Con{+y, rest}:
      Sp.And({Nt.Wds.get(ls, n) == Some{y} : Maybe<&2, Nt.Wd>}, Fw.Locs(ls, 1n+n, rest))

# the words w, the locals from 7+j on, go to ea from the word j on: the local el has ea
def fw.put.does(k: Nat, w: List<&2, Nt.Wd>, +j: Nat, +el: Nat, +ea: Nat, +r: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, c: Nt.Ins, +q1: Nat, +o: Nt.Res,
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +len: {List.length(&2, Nt.Wd, w) == k : Nat}, +sum: {Te.add.of2(w, j) == r : Nat},
  +top: Sp.Le(Nat.add(r, ea), A.Flat.end(f)), +he: {Nt.Wds.get(ls, el) == Some{Nt.Wd.adr{ea}} : Maybe<&2, Nt.Wd>}, +hw: Fw.Locs(ls, 7n+j, w),
  g: D.Does(c, q1, ls, Fw.Mv(w, s, f, Nat.add(j, ea)), fs, o)) -> D.Does(Rt.Set.put(k, j, Rt.L(el), c), q1, ls, s, fs, o):
  match k w hw:
    case 0n Nil{} _:
      g
    case 0n Con{_, +rest} _:
      K.zero.succ(D.Does(c, q1, ls, s, fs, o), List.length(&2, Nt.Wd, rest), Equal.sym(Nat, 1n+List.length(&2, Nt.Wd, rest), 0n, len))
    case 1n+(+p) Nil{} _:
      K.zero.succ(D.Does(Rt.Set.put(1n+p, j, Rt.L(el), c), q1, ls, s, fs, o), p, len)
    case 1n+(+p) Con{+y, +rest} Tuple{+hy, +more}:
      +n = List.length(&2, Nt.Wd, rest)
      +end = A.Flat.end(f)
      +x = Nat.add(j, ea)
      +g1 = Ao.Wrote(f, x, y)
      +t1 = Ao.With(s, g1)
      +le = {L.eq.le(1n+Nat.add(n, j), r, sum) : Sp.Le(1n+Nat.add(n, j), r)}
      +ir = {L.le([j, r, n], [L.F{L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (le, {==})) : Sp.Le(1n+j, r)}
      +ix = {L.le([j, ea, r, end], [L.f.P8(), L.f.P10()], L.p.C(), L.V{3n}, (ir, (top, {==}))) : Ao.In(f, x)}
      +fx = {Ft.below(x, end, cap, L.trans.up(x, end, ix)) : K.Yes(Nt.Nat.fits(x))}
      +e1 = {(%Aw.wrote.end(f, x, y) : Ft.Cap(Sp.Pages.most(), _); cap) : Ft.Cap(Sp.Pages.most(), A.Flat.end(g1))}
      (y, (t1, (Ar.loc(s, 7n+j, ls, y, hy), (Ao.store(s, f, Nt.State.exp(s, Rt.Plus(Rt.L(el), Rt.N(j)), ls), x, y, hf, plus.loc(s, el, ea, j, ls, he, fx), ix),
        fw.put.does(p, rest, 1n+j, el, ea, r, ls, t1, g1, fs, c, q1, o, Ao.flat.with(s, g1), e1, K.succ.inj(n, p, len), (%sum : {Nat.add(n, 1n+j) == _ : Nat}; K.add.succ(n, j)),
          (%Aw.wrote.end(f, x, y) : Sp.Le(Nat.add(r, ea), _); top), he, more, g)))))

# the test of Rt.array.fine on the local i
def fw.scalar.loc(s: Nt.State, ls: List<&2, Nt.Wd>, i: Nat, +y: Nt.Wd, h: {Nt.Wds.get(ls, i) == Some{y} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.test(s, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(i), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), ls) == Ash.Scalar.test(y) : Maybe<&2, Bool>}:
  match s ls i:
    case Nt.State{+m, +gs, +pages, +max, +oks} Nil{} _:
      K.none.some(Nt.Wd, {Nt.State.test(s, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(i), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), ls) == Ash.Scalar.test(y) : Maybe<&2, Bool>}, y, h)
    case Nt.State{_, _, _, _, _} Con{+x, _} 0n:
      %K.some.inj(Nt.Wd, x, y, h) : {Nt.State.test(s, Nt.Test.nil{}, Sl.Exp.scalar(Rt.L(0n), Rt.W(Nt.Wd.rfl{})), Sl.Exp.any(), ls) == Ash.Scalar.test(_) : Maybe<&2, Bool>}
      {==}
    case Nt.State{+m, +gs, +pages, +max, +oks} Con{_, +rest} 1n+(+p):
      fw.scalar.loc(s, rest, p, y, h)

# the field j of the cell whose address a is in the local 6
def fw.load.loc(s: Nt.State, +ls: List<&2, Nt.Wd>, +a: Nat, +j: Nat, +y: Nt.Wd, +h6: {Nt.Wds.get(ls, 6n) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +fx: K.Yes(Nt.Nat.fits(Nat.add(j, a))),
  h: {Aw.State.at(s, Nat.add(j, a)) == Some{y} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(s, Nt.Exp.load{Rt.Plus(Rt.L(6n), Rt.N(j)), 0n}, ls) == Some{y} : Maybe<&2, Nt.Wd>}:
  match s:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(s, Rt.Plus(Rt.L(6n), Rt.N(j)), ls), Some{Nt.Wd.adr{Nat.add(j, a)}}, plus.loc(s, 6n, a, j, ls, h6, fx)) :
        {Nt.Exp.load.run(m, pages, _, 0n) == Some{y} : Maybe<&2, Nt.Wd>}
      h

# whether each word of w is a scalar
def Fw.Knowns(w: List<&2, Nt.Wd>) -> Data:
  match w:
    case Nil{}:
      Unit
    case Con{+y, rest}:
      Sp.And(Ae.Known(A.Wd.is_scalar(y)), Fw.Knowns(rest))

def fw.knowns(w: List<&2, Nt.Wd>) -> Fw.Knowns(w):
  match w:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (Ae.known(A.Wd.is_scalar(y)), fw.knowns(rest))

# what the tests of the fields w give: all are scalars, and the code c runs on with them in the locals
def Fw.Fine.yes(-G: Type, w: List<&2, Nt.Wd>, +k: Nat, +j: Nat, c: Nt.Ins, +q1: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Type:
  A.Row.fine(w) -> (@+o: Nt.Res -> D.Does(c, q1, Fw.App(ls, w), s, fs, o) -> D.Does(Rt.Set.fine(k, j, c), q1, ls, s, fs, o)) -> G

# the tests of the fields w of the cell at a, from the field j on
def fw.fine.run(-G: Type, k: Nat, w: List<&2, Nt.Wd>, +j: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, c: Nt.Ins, +q1: Nat,
  +hl: {List.length(&2, Nt.Wd, ls) == 7n+j : Nat}, +h6: {Nt.Wds.get(ls, 6n) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, +len: {List.length(&2, Nt.Wd, w) == k : Nat},
  +cells: Aw.Cells(s, w, Nat.add(j, a)), +vals: Ash.Values(w), +kn: Fw.Knowns(w), yes: Fw.Fine.yes(G, w, k, j, c, q1, ls, s, fs), no: D.Does(Rt.Set.fine(k, j, c), q1, ls, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}) -> G) -> G:
  match k w cells vals kn:
    case 0n Nil{} _ _ _:
      yes(Unit{}, o => d => (%fw.app.nil(ls) : D.Does(c, q1, _, s, fs, o); d))
    case 0n Con{_, +rest} _ _ _:
      K.zero.succ(G, List.length(&2, Nt.Wd, rest), Equal.sym(Nat, 1n+List.length(&2, Nt.Wd, rest), 0n, len))
    case 1n+(+p) Nil{} _ _ _:
      K.zero.succ(G, p, len)
    case 1n+(_) Con{+y, _} Tuple{Tuple{+fy, +at}, _} Tuple{+val, _} Tuple{Inr{+e}, _}:
      +l1 = Nt.Wds.snoc(ls, y)
      +ts = {Equal.trans(Maybe<&2, Bool>, test.nil(s, j, l1), Ash.Scalar.test(y), Some{Bool.not(A.Wd.is_scalar(y))},
        fw.scalar.loc(s, l1, 7n+j, y, fw.get.new(ls, y, 7n+j, hl)), Ash.scalar.test(y, val)) : {test.nil(s, j, l1) == Some{Bool.not(A.Wd.is_scalar(y))} : Maybe<&2, Bool>}}
      no((y, (fw.load.loc(s, ls, a, j, y, h6, fy, at), Inl{((%e : {test.nil(s, j, l1) == Some{Bool.not(_)} : Maybe<&2, Bool>}; ts), Ar.ret.does(s, q1, Nt.Wd.none{}, l1, fs))})))
    case 1n+(+p) Con{+y, +rest} Tuple{Tuple{+fy, +at}, +more} Tuple{+val, +vs} Tuple{Inl{+e}, +ks}:
      +l1 = Nt.Wds.snoc(ls, y)
      -t1 = test.nil(s, j, l1)
      +ly = fw.load.loc(s, ls, a, j, y, h6, fy, at)
      +ts = {Equal.trans(Maybe<&2, Bool>, t1, Ash.Scalar.test(y), Some{Bool.not(A.Wd.is_scalar(y))},
        fw.scalar.loc(s, l1, 7n+j, y, fw.get.new(ls, y, 7n+j, hl)), Ash.scalar.test(y, val)) : {t1 == Some{Bool.not(A.Wd.is_scalar(y))} : Maybe<&2, Bool>}}
      +tf = {(%e : {t1 == Some{Bool.not(_)} : Maybe<&2, Bool>}; ts) : {t1 == Some{False{}} : Maybe<&2, Bool>}}
      fw.fine.run(G, p, rest, 1n+j, a, l1, s, fs, c, q1, fw.len.new(ls, y, 7n+j, hl), fw.get.snoc(ls, y, 6n, Nt.Wd.adr{a}, h6), K.succ.inj(List.length(&2, Nt.Wd, rest), p, len), more, vs, ks,
        rf => go => yes((e, rf), +o => d => (y, (ly, Inr{(tf, go(o, (%Equal.sym(List<&2, Nt.Wd>, Fw.App(Nt.Wds.snoc(ls, y), rest), Fw.App(ls, w), fw.app.snoc(ls, y, rest)) : D.Does(c, q1, _, s, fs, o); d)))}))),
        d => no((y, (ly, Inr{(tf, d)}))))

# the words row are the locals from n on in more locals too
def fw.locs.snoc(row: List<&2, Nt.Wd>, +ls: List<&2, Nt.Wd>, +z: Nt.Wd, +n: Nat, h: Fw.Locs(ls, n, row)) -> Fw.Locs(Nt.Wds.snoc(ls, z), n, row):
  match row h:
    case Nil{} _:
      Unit{}
    case Con{+y, +rest} Tuple{+e, +more}:
      (fw.get.snoc(ls, z, n, y, e), fw.locs.snoc(rest, ls, z, 1n+n, more))

def fw.locs.app(row: List<&2, Nt.Wd>, +ls: List<&2, Nt.Wd>, +zs: List<&2, Nt.Wd>, +n: Nat, h: Fw.Locs(ls, n, row)) -> Fw.Locs(Fw.App(ls, zs), n, row):
  match row h:
    case Nil{} _:
      Unit{}
    case Con{+y, +rest} Tuple{+e, +more}:
      (fw.get.app(ls, zs, n, y, e), fw.locs.app(rest, ls, zs, 1n+n, more))

# a local of ls after four more
def fw.get.four(+ls: List<&2, Nt.Wd>, +a1: Nt.Wd, +a2: Nt.Wd, +a3: Nt.Wd, +a4: Nt.Wd, +n: Nat, +y: Nt.Wd, h: {Nt.Wds.get(ls, n) == Some{y} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Wds.get(Nt.Wds.snoc(Nt.Wds.snoc(Te.snoc.snoc(ls, a1, a2), a3), a4), n) == Some{y} : Maybe<&2, Nt.Wd>}:
  fw.get.snoc(Nt.Wds.snoc(Te.snoc.snoc(ls, a1, a2), a3), a4, n, y, fw.get.snoc(Te.snoc.snoc(ls, a1, a2), a3, n, y, fw.get.snoc(Nt.Wds.snoc(ls, a1), a2, n, y, fw.get.snoc(ls, a1, n, y, h))))

# the block of the shape in the local 4
def fw.b.exp(u: Nt.State, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +h4: {Nt.Wds.get(ls, 4n) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}, +fb: K.Yes(Nt.Nat.fits(b))) ->
  {Nt.State.exp(u, Set.b(), ls) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{_, _, _, _, _}:
      Ao.op.at(Nt.Op.adr{}, Nt.Wds.get(ls, 4n), Some{Nt.Wd.none{}}, A.Sh.wd(t, b), Nt.Wd.none{}, Some{Nt.Wd.adr{b}}, h4, {==}, Ag.sh.adr(t, b, fb))

# the element i of r fields of the block at b
def fw.el.exp(u: Nt.State, +ls: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +r: Nat, +i: Nat, +h4: {Nt.Wds.get(ls, 4n) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}, +h1: {Nt.Wds.get(ls, 1n) == Some{Nt.Wd.num{i}} : Maybe<&2, Nt.Wd>},
  +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +in: Sp.Le(Ag.Place(r, i, b), end), +fb: K.Yes(Nt.Nat.fits(b))) ->
  {Nt.State.exp(u, Rt.Block.at(Set.b(), Rt.N(r), Rt.L(1n)), ls) == Some{Nt.Wd.adr{Ag.Place(r, i, b)}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      Ag.place.exp(Nt.State.exp(u, Set.b(), ls), Some{Nt.Wd.num{r}}, Nt.Wds.get(ls, 1n), r, b, i, fw.b.exp(u, ls, t, b, h4, fb), {==}, h1, end, c, in)

# the new version of the array
def fw.ret.exp(u: Nt.State, +w: Nt.Wd, +l0: List<&2, Nt.Wd>, +j: Nat, +q: Nat, +k: Nat, +deep: Sp.Le(k, Nt.Flat.depth()), +f8: K.Yes(Nt.Nat.fits8(q)),
  +h: {Nt.Wds.get(l0, j) == Some{Nt.Wd.adr{q}} : Maybe<&2, Nt.Wd>}, cw: Counts(w, Nt.Flat.size(k))) ->
  {Nt.State.exp(u, Nt.Exp.op{Nt.Op.arr{}, Rt.L(1n+j), Rt.Block.count(Rt.L(0n))}, Con{w, l0}) == Some{Nt.Wd.arr{q, 0n, k, True{}}} : Maybe<&2, Nt.Wd>}:
  match u:
    case Nt.State{+m1, +g1, +p1, +x1, +o1}:
      +u1 = {u : Nt.State}
      +e2 = cw(u1, l0)
      Ao.op.at(Nt.Op.arr{}, Nt.Wds.get(l0, j), Nt.State.exp(u1, Rt.Block.count(Rt.L(0n)), Con{w, l0}), Nt.Wd.adr{q}, Nt.Wd.num{Nt.Flat.size(k)}, Some{Nt.Wd.arr{q, 0n, k, True{}}}, h, e2, An.whole(q, k, deep, f8))

# the word y after the locals p
def fw.get.mid(p: List<&2, Nt.Wd>, +y: Nt.Wd, +zs: List<&2, Nt.Wd>) -> {Nt.Wds.get(Fw.App(p, Con{y, zs}), List.length(&2, Nt.Wd, p)) == Some{y} : Maybe<&2, Nt.Wd>}:
  match p:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      fw.get.mid(rest, y, zs)

# the words row are the locals after p
def fw.locs.self(row: List<&2, Nt.Wd>, +p: List<&2, Nt.Wd>) -> Fw.Locs(Fw.App(p, row), List.length(&2, Nt.Wd, p), row):
  match row:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      +n = {fw.len.snoc(p, y) : {Te.length.of3(p, y) == 1n+List.length(&2, Nt.Wd, p) : Nat}}
      (fw.get.mid(p, y, rest), (%fw.app.snoc(p, y, rest) : Fw.Locs(_, 1n+List.length(&2, Nt.Wd, p), rest); %n : Fw.Locs(Fw.App(Nt.Wds.snoc(p, y), rest), _, rest); fw.locs.self(rest, Nt.Wds.snoc(p, y))))

# the code of the log for an element of r fields
def Fw.Log(+r: Nat) -> Nt.Ins:
  Rt.Set.log(r, Set.b(), 9n+r, Rt.Ret(Nt.Wd.none{}))

# the locals before it: the fields, then the newest version and the size of the block
def Fw.L8(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +row: List<&2, Nt.Wd>, +n: Nat) -> List<&2, Nt.Wd>:
  Ls(w, i, v, a, t, b, tw, Nt.Wds.snoc(Te.snoc.num(row, a), Nt.Wd.num{n}))

def fw.l8.len(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +row: List<&2, Nt.Wd>, +n: Nat, +r: Nat, +lr: {List.length(&2, Nt.Wd, row) == r : Nat}) -> {List.length(&2, Nt.Wd, Fw.L8(w, i, v, a, t, b, tw, row, n)) == 9n+r : Nat}:
  +x = Te.snoc.num(row, a)
  -t1 = List.length(&2, Nt.Wd, Nt.Wds.snoc(x, Nt.Wd.num{n}))
  +e = {Equal.trans(Nat, t1, 1n+List.length(&2, Nt.Wd, x), 2n+r, fw.len.snoc(x, Nt.Wd.num{n}), (%fw.len.new(row, Nt.Wd.num{a}, r, lr) : {1n+List.length(&2, Nt.Wd, x) == 1n+_ : Nat}; {==})) :
    {t1 == 2n+r : Nat}}
  %e : {7n+t1 == 7n+_ : Nat}
  {==}

def fw.pushed.of(+c: Nt.Ins, +q1: Nat, +ls: List<&2, Nt.Wd>, +i: Nat, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +xs: List<&2, A.Blk>, +max: Nat, +q: Nat, +u: Nt.State, +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat},
  d: D.Does(c, q1, ls, s, fs, Nt.Res.ret{Nt.Wd.arr{q, 0n, k, True{}}, u}), mv: As.Moves(s, u), +stay: Ad.Stay(ds, xs), h: Av.Newest(xs, Nt.State.flat(u), max, b, Au.Pushed(t, k, es, us, q, i, w0, row))) -> T(c, q1, ls, s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  (+ys, (flat, (af, has))) = h
  Inr{(q, (u, (ys, (d, (mv, (flat, (Ad.after.trans(ds, xs, ys, Ad.stay.after(ds, xs, stay), af), arr.push(ys, b, t, k, es, us, q, w0, i, row, lt, len, has))))))))}

# the push from the code for an element of r fields
def fw.push.close(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u0: Nt.State, +xs: List<&2, A.Blk>, +m: Nat, +vs: List<&2, A.Ent>, +c: Nat,
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +ends: Ends(c, A.Ents.end(vs, c), A.Sh.r(t), b, Ag.Place(A.Sh.r(t), i, b), A.Flat.end(Nt.State.flat(u0))), +i2: A.Is(Nt.Flat.ws(Nt.State.flat(u0)), 2n+c, Nt.Wd.num{A.Ents.end(vs, c)}), +cx: Chunked(Nt.State.flat(u0), xs, max, c, m, vs, A.Sh.r(t)), +bl: Block.at(xs, b, t, k, es, us, i, w0), +stay: Ad.Stay(ds, xs),
  +rv: A.Row.is(A.Sh.r(t), row), +l0: {List.length(&2, Nt.Wd, w0) == A.Sh.r(t) : Nat}, +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: A.Yes.fits(us, b), +mv0: As.Moves(s, u0),
  +rl: {Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res},
  +far: Sp.Alt(Sp.Le(Nat.add(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b)), 3n+A.Ents.end(vs, c)), Sp.Le(Nat.add(A.Sh.r(t), 3n+A.Ents.end(vs, c)), Ag.Place(A.Sh.r(t), i, b))),
  +in: A.Row.in(w0, Nt.Flat.ws(G3(Nt.State.flat(u0), A.Ents.end(vs, c), t, b, A.Olds.top(us, 2n+b), i)), Ag.Place(A.Sh.r(t), i, b))) ->
  T(Fw.Log(A.Sh.r(t)), q1, Fw.L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, row, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  (+e1, (+e2, (+e3, e40))) = ends
  (_, (_, lt0)) = bl
  +lt = {lt0 : Sp.Le(1n+i, Nt.Flat.size(k))}
  +r = A.Sh.r(t)
  +t5 = Rt.Plus(Rt.L(9n+r), Rt.N(2n))
  +t3: Nt.Ins = Nt.Ins.ret{Nt.Exp.op{Nt.Op.arr{}, Rt.L(12n+r), Rt.Block.count(Rt.L(0n))}}
  +x = Ag.Place(r, i, b)
  +q = A.Ents.end(vs, c)
  +t10: Nt.Wd = Nt.Wd.arr{q, 0n, k, True{}}
  +z = Nat.add(3n+r, q)
  +a = A.Olds.top(us, 2n+b)
  +t7 = Fw.Mv(w0, S3(u0, Nt.State.flat(u0), q, t, b, a, i), G3(Nt.State.flat(u0), q, t, b, a, i), 3n+q)
  +n = Nt.Flat.size(k)
  +t8 = Nt.Wds.snoc(Te.snoc.num(row, a), Nt.Wd.num{n})
  +f0 = Nt.State.flat(u0)
  +end = A.Flat.end(f0)
  +e = {A.Ent{t, b, a, i, w0} : A.Ent}
  +g1 = G1(f0, q, t, b)
  +g2 = G2(f0, q, t, b, a)
  +g3 = G3(f0, q, t, b, a, i)
  +s1 = Ao.With(u0, g1)
  +s2 = Ao.With(s1, g2)
  +s3 = S3(u0, f0, q, t, b, a, i)
  +u4 = t7
  +u5 = Mark(u4, 2n+c, z)
  +u6 = Fw.Mv(row, u5, Nt.State.flat(u5), x)
  +u7 = Mark(u6, b, q)
  +e4 = {e40 : Sp.Le(Nat.add(r, x), end)}
  +lr = set.len(r, row, rv)
  +t9 = fw.l8.len(w, i, v, a, t, b, tw, row, n, r, lr)
  +g4 = Nt.State.flat(u4)
  +g5 = Nt.State.flat(u5)
  +g6 = Nt.State.flat(u6)
  +g7 = Nt.State.flat(u7)
  +h4 = {fw.mv.has(w0, s3, g3, 3n+q, Ao.flat.with(s2, g3)) : Aw.Has(f0, Au.Entry(e, q), g4)}
  +h6 = {fw.mv.has(row, u5, g5, x, {==}) : Aw.Has(g5, Au.Row.puts(row, x), g6)}
  +m4 = {As.moves.trans(u0, s1, u4, As.moves.with(u0, g1), As.moves.trans(s1, s2, u4, As.moves.with(s1, g2), As.moves.trans(s2, s3, u4, As.moves.with(s2, g3), fw.mv.moves(w0, s3, g3, 3n+q)))) : As.Moves(u0, u4)}
  +m6 = {fw.mv.moves(row, u5, g5, x) : As.Moves(u5, u6)}
  +hm = {(%Equal.sym(Nat, List.length(&2, Nt.Wd, w0), r, l0) : Aw.Has(g4, [Am.Put{2n+c, Nt.Wd.num{Nat.add(3n+_, q)}}], g5); mark.has(u4, 2n+c, z)) : Aw.Has(g4, [Am.Put{2n+c, Nt.Wd.num{Nat.add(A.Ent.size(e), q)}}], g5)}
  +h5 = {Af.has.then(f0, g4, g5, Au.Entry(e, q), [Am.Put{2n+c, Nt.Wd.num{Nat.add(A.Ent.size(e), q)}}], h4, hm) : Aw.Has(f0, Au.Logged(c, e, q), g5)}
  +h7 = {Af.has.then(g5, g6, g7, Au.Row.puts(row, x), [Am.Put{b, Nt.Wd.num{q}}], h6, mark.has(u6, b, q)) : Aw.Has(g5, Au.Newer(r, b, i, row, q), g7)}
  +ls = Fw.L8(w, i, v, a, t, b, tw, row, n)
  fw.pushed.of(Fw.Log(r), q1, ls, i, row, t, b, k, es, us, w0, s, fs, ds, xs, max, q, u7, lt, len,
    (+ls = {Con{w, Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{r}, Con{tw, t8}}}}}}} : List<&2, Nt.Wd>}; +f0 = Nt.State.flat(u0); +end = A.Flat.end(f0); +x = Ag.Place(r, i, b); +z = Nat.add(3n+r, q); +wd = A.Sh.wd(t, b); +ac = {Nt.Wd.adr{c} : Nt.Wd}; +nq = {Nt.Wd.num{q} : Nt.Wd}; +ax = {Nt.Wd.adr{x} : Nt.Wd}; +aq = {Nt.Wd.adr{q} : Nt.Wd}; +l1 = Nt.Wds.snoc(ls, ac); +l2 = Nt.Wds.snoc(l1, nq); +l3 = Nt.Wds.snoc(l2, ax); +l4 = Nt.Wds.snoc(l3, aq); +l5 = Fw.App(l4, w0); +g1v = G1(f0, q, t, b); +g2v = G2(f0, q, t, b, a); +g3v = G3(f0, q, t, b, a, i); +s1 = Ao.With(u0, g1v); +s2 = Ao.With(s1, g2v); +s3 = S3(u0, f0, q, t, b, a, i); +u4 = t7; +f4 = Nt.State.flat(u4); +t2 = Ao.Wrote(f4, 2n+c, Nt.Wd.num{z}); +u5 = Mark(u4, 2n+c, z); +f5 = Nt.State.flat(u5); +u6 = Fw.Mv(row, u5, f5, x); +f6 = Nt.State.flat(u6); +u7 = {(+u5 = Mark(t7, 2n+c, Nat.add(3n+r, q)); Mark(Fw.Mv(row, u5, Nt.State.flat(u5), Ag.Place(r, i, b)), b, q)) : Nt.State}; +hl1 = fw.len.new(ls, ac, 9n+r, t9); +hl2 = fw.len.new(l1, nq, 10n+r, hl1); +hl3 = fw.len.new(l2, ax, 11n+r, hl2); +hl4 = fw.len.new(l3, aq, 12n+r, hl3); +gc1 = fw.get.new(ls, ac, 9n+r, t9); +gc2 = fw.get.snoc(l1, nq, 9n+r, ac, gc1); +gc4 = fw.get.snoc(l3, aq, 9n+r, ac, fw.get.snoc(l2, ax, 9n+r, ac, gc2)); +gq2 = fw.get.new(l1, nq, 10n+r, hl1); +gq3 = fw.get.snoc(l2, ax, 10n+r, nq, gq2); +gq4 = fw.get.snoc(l3, aq, 10n+r, nq, gq3); +gx3 = fw.get.new(l2, ax, 11n+r, hl2); +gx4 = fw.get.snoc(l3, aq, 11n+r, ax, gx3); +ga4 = fw.get.new(l3, aq, 12n+r, hl3); +h1b = fw.get.snoc(l1, nq, 1n, Nt.Wd.num{i}, fw.get.snoc(ls, ac, 1n, Nt.Wd.num{i}, {==})); +h4b = fw.get.snoc(l1, nq, 4n, wd, fw.get.snoc(ls, ac, 4n, wd, {==})); +h14 = fw.get.four(ls, ac, nq, ax, aq, 1n, Nt.Wd.num{i}, {==}); +h34 = fw.get.four(ls, ac, nq, ax, aq, 3n, Nt.Wd.adr{a}, {==}); +h44 = fw.get.four(ls, ac, nq, ax, aq, 4n, wd, {==}); +gc5 = fw.get.app(l4, w0, 9n+r, ac, gc4); +gq5 = fw.get.app(l4, w0, 10n+r, nq, gq4); +gx5 = fw.get.app(l4, w0, 11n+r, ax, gx4); +ga5 = fw.get.app(l4, w0, 12n+r, aq, ga4); +h45 = fw.get.app(l4, w0, 4n, wd, h44); +hw5 = fw.locs.app(row, l4, w0, 7n, fw.locs.snoc(row, l3, aq, 7n, fw.locs.snoc(row, l2, ax, 7n, fw.locs.snoc(row, l1, nq, 7n, fw.locs.snoc(row, ls, ac, 7n, (+p = Ls(w, i, v, a, t, b, tw, Nil{}); fw.locs.snoc(row, Ls(w, i, v, a, t, b, tw, Te.snoc.num(row, a)), Nt.Wd.num{n}, 7n, fw.locs.snoc(row, Ls(w, i, v, a, t, b, tw, row), Nt.Wd.num{a}, 7n, fw.locs.self(row, p))))))))); +eg1 = {Aw.wrote.end(f0, q, wd) : {end == A.Flat.end(g1v) : Nat}}; +eg2 = {Equal.trans(Nat, end, A.Flat.end(g1v), A.Flat.end(g2v), eg1, Aw.wrote.end(g1v, 1n+q, Nt.Wd.num{a})) : {end == A.Flat.end(g2v) : Nat}}; +eg3 = {Equal.trans(Nat, end, A.Flat.end(g2v), A.Flat.end(g3v), eg2, Aw.wrote.end(g2v, 2n+q, Nt.Wd.num{i})) : {end == A.Flat.end(g3v) : Nat}}; +h4 = {fw.mv.has(w0, s3, g3v, 3n+q, Ao.flat.with(s2, g3v)) : Aw.Has(g3v, Au.Row.puts(w0, 3n+q), f4)}; +eg4 = {Equal.trans(Nat, end, A.Flat.end(g3v), A.Flat.end(f4), eg3, Equal.sym(Nat, A.Flat.end(f4), A.Flat.end(g3v), Aw.has.end(g3v, f4, Au.Row.puts(w0, 3n+q), h4))) : {end == A.Flat.end(f4) : Nat}}; +eg5 = {Equal.trans(Nat, end, A.Flat.end(f4), A.Flat.end(f5), eg4, (%Equal.sym(Nat, A.Flat.end(f5), A.Flat.end(t2), Equal.cong(Nt.Wd, Nat, f => A.Flat.end(f), Nt.State.flat(Ao.With(u4, t2)), t2, Ao.flat.with(u4, t2))) : {A.Flat.end(f4) == _ : Nat}; Aw.wrote.end(f4, 2n+c, Nt.Wd.num{z}))) : {end == A.Flat.end(f5) : Nat}}; +h6 = {fw.mv.has(row, u5, f5, x, {==}) : Aw.Has(f5, Au.Row.puts(row, x), f6)}; +eg6 = {Equal.trans(Nat, end, A.Flat.end(f5), A.Flat.end(f6), eg5, Equal.sym(Nat, A.Flat.end(f6), A.Flat.end(f5), Aw.has.end(f5, f6, Au.Row.puts(row, x), h6))) : {end == A.Flat.end(f6) : Nat}}; +q3 = {L.le([r, q, end], [L.F{L.p.P5(), L.V{2n}}], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, (e2, {==})) : Sp.Le(3n+q, end)}; +q1e = {L.le([q, end], [L.f.P3()], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (q3, {==})) : Sp.Le(1n+q, end)}; +q2e = {L.le([q, end], [L.f.P3()], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, (q3, {==})) : Sp.Le(2n+q, end)}; +f2c = {Ft.below(2n+c, end, cap, L.le([c, end], [L.f.P3()], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, (e1, {==}))) : K.Yes(Nt.Nat.fits(2n+c))}; +fb = {Ft.below(b, end, cap, L.le([b, end], [L.f.P3()], L.V{0n}, L.V{1n}, (e3, {==}))) : K.Yes(Nt.Nat.fits(b))}; +fq = {Ft.below(q, end, cap, L.trans.up(q, end, q1e)) : K.Yes(Nt.Nat.fits(q))}; +f1q = {Ft.below(1n+q, end, cap, L.trans.up2(q, end, q2e)) : K.Yes(Nt.Nat.fits(1n+q))}; +f2q = {Ft.below(2n+q, end, cap, K.le.trans(2n+q, 3n+q, end, L.le.up(1n, 2n+q), q3)) : K.Yes(Nt.Nat.fits(2n+q))}; +fz = {Ft.below(z, end, cap, e2) : K.Yes(Nt.Nat.fits(z))}; +inx = {L.le([r, x, end], [L.f.P2()], L.V{1n}, L.V{2n}, (e4, {==})) : Sp.Le(x, end)}; +hi3 = {(%Equal.sym(Nat, Nat.add(r, 3n+q), 3n+Nat.add(r, q), K.add.swap(3n, r, q)) : Sp.Le(_, end); e2) : Sp.Le(Nat.add(r, 3n+q), end)}; +sum0 = {Equal.trans(Nat, Te.add.of5(w0), List.length(&2, Nt.Wd, w0), r, K.add.zero(List.length(&2, Nt.Wd, w0)), l0) : {Te.add.of5(w0) == r : Nat}}; +sumr = {Equal.trans(Nat, Te.add.of5(row), List.length(&2, Nt.Wd, row), r, K.add.zero(List.length(&2, Nt.Wd, row)), lr) : {Te.add.of5(row) == r : Nat}}; +b1e = {L.le([b, end], [L.f.P3()], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (e3, {==})) : Sp.Le(1n+b, end)}; +dret = {(t10, (fw.ret.exp(u7, w, Fw.App(Nt.Wds.snoc(Nt.Wds.snoc(Nt.Wds.snoc(Nt.Wds.snoc(Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{r}, Con{tw, t8}}}}}}, ac), nq), ax), aq), w0), 11n+r, q, k, deep, Ft.eight(q, end, cap, q1e), ga5, cw), {==})) : D.Does(t3, q1, l5, u7, fs, Nt.Res.ret{t10, u7})}; +o = {Nt.Res.ret{t10, u7} : Nt.Res}; +c3 = {Rt.Put(Set.b(), Rt.L(10n+r), t3) : Nt.Ins}; +dc3 = {(nq, (u7, (Ar.loc(u6, 10n+r, l5, nq, gq5), (Ao.store(u6, f6, Nt.State.exp(u6, Set.b(), l5), b, nq, {==}, fw.b.exp(u6, l5, t, b, h45, fb), (%eg6 : Sp.Le(1n+b, _); b1e)), dret)))) : D.Does(c3, q1, l5, u6, fs, o)}; +c2 = {Rt.Set.put(r, 0n, Rt.L(11n+r), c3) : Nt.Ins}; +dput = {fw.put.does(r, row, 0n, 11n+r, x, r, l5, u5, f5, fs, c3, q1, o, {==}, (%eg5 : Ft.Cap(Sp.Pages.most(), _); cap), lr, sumr, (%eg5 : Sp.Le(Nat.add(r, x), _); e4), gx5, hw5, dc3) : D.Does(c2, q1, l5, u5, fs, o)}; +c1 = {Rt.Put(t5, Rt.Add(Rt.L(10n+r), Rt.N(3n+r)), c2) : Nt.Ins}; -t6 = Rt.Set.move(r, 0n, 13n+r, Rt.L(11n+r), Rt.L(12n+r), c1); -t1 = Rt.Put(Rt.Plus(Rt.L(12n+r), Rt.N(2n)), Rt.L(1n), t6); -t4 = Rt.Put(Rt.Plus(Rt.L(12n+r), Rt.N(1n)), Rt.Num(Rt.L(3n)), t1); +dc1 = {(Nt.Wd.num{z}, (u5, (add.loc(u4, 10n+r, q, 3n+r, l5, gq5, fz), (Ao.store(u4, f4, Nt.State.exp(u4, t5, l5), 2n+c, Nt.Wd.num{z}, {==}, plus.loc(u4, 9n+r, c, 2n, l5, gc5, f2c), (%eg4 : Sp.Le(3n+c, _); e1)), dput)))) : D.Does(c1, q1, l5, u4, fs, o)}; +dmove = {fw.move.does(r, w0, 0n, 13n+r, 11n+r, 12n+r, x, q, r, l4, s3, g3v, fs, c1, q1, o, Ao.flat.with(s2, g3v), (%eg3 : Ft.Cap(Sp.Pages.most(), _); cap), l0, sum0, far, (%eg3 : Sp.Le(Nat.add(r, x), _); e4), (%eg3 : Sp.Le(Nat.add(r, 3n+q), _); hi3), in, gx4, ga4, hl4, dc1) : D.Does(t6, q1, l4, s3, fs, o)}; +dput3 = {(Nt.Wd.num{i}, (s3, (Ar.loc(s2, 1n, l4, Nt.Wd.num{i}, h14), (Ao.store(s2, g2v, Nt.State.exp(s2, Rt.Plus(Rt.L(12n+r), Rt.N(2n)), l4), 2n+q, Nt.Wd.num{i}, Ao.flat.with(s1, g2v), plus.loc(s2, 12n+r, q, 2n, l4, ga4, f2q), (%eg2 : Sp.Le(3n+q, _); q3)), dmove)))) : D.Does(t1, q1, l4, s2, fs, o)}; +dput2 = {(Nt.Wd.num{a}, (s2, (num.loc(s1, 3n, a, l4, h34, fa), (Ao.store(s1, g1v, Nt.State.exp(s1, Rt.Plus(Rt.L(12n+r), Rt.N(1n)), l4), 1n+q, Nt.Wd.num{a}, Ao.flat.with(u0, g1v), plus.loc(s1, 12n+r, q, 1n, l4, ga4, f1q), (%eg1 : Sp.Le(2n+q, _); q2e)), dput3)))) : D.Does(t4, q1, l4, s1, fs, o)}; +dput1 = {(wd, (s1, (Ar.loc(u0, 4n, l4, wd, h44), (Ao.store(u0, f0, Nt.State.exp(u0, Rt.L(12n+r), l4), q, wd, {==}, Ar.loc(u0, 12n+r, l4, aq, ga4), q1e), dput2)))) : D.Does(Rt.Put(Rt.L(12n+r), Rt.L(4n), t4), q1, l4, u0, fs, o)}; +dentry = {(ax, (fw.el.exp(u0, l2, t, b, r, i, h4b, h1b, end, cap, inx, fb), (aq, (adr.loc(u0, 10n+r, q, l3, gq3, fq), dput1)))) : D.Does(Rt.Set.entry(r, Set.b(), Rt.L(9n+r), 10n+r), q1, l2, u0, fs, o)}; ([Nt.Wd.num{3n+r}], (ac, (u0, (exps.cons(s, Rt.N(3n+r), Nil{}, ls, Nt.Wd.num{3n+r}, Nil{}, Ar.imm(s, Nt.Wd.num{3n+r}, ls), nil.exp(s, ls)), (rl, Inr{(Ar.none.test(u0, 9n+r, ac, False{}, l1, gc1, {==}), (nq, (Ao.fetch(u0, f0, Nt.State.exp(u0, t5, l1), 2n+c, nq, {==}, plus.loc(u0, 9n+r, c, 2n, l1, gc1, f2c), e1, i2), dentry)))})))))),
    As.moves.trans(s, u0, u7, mv0, As.moves.trans(u0, u4, u7, m4, As.moves.trans(u4, u5, u7, As.moves.with(u4, Ao.Wrote(g4, 2n+c, Nt.Wd.num{z})), As.moves.trans(u5, u6, u7, m6, As.moves.with(u6, Ao.Wrote(g6, b, Nt.Wd.num{q})))))), stay,
    mem.push(f0, g5, g7, xs, max, c, m, vs, b, t, k, es, us, i, w0, row, h5, h7, rv, l0, cx, bl))

def fw.push.some(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u0: Nt.State, +xs: List<&2, A.Blk>, +m: Nat, +vs: List<&2, A.Ent>, +c: Nat,
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +cx: Chunked(Nt.State.flat(u0), xs, max, c, m, vs, A.Sh.r(t)), +bl: Block.at(xs, b, t, k, es, us, i, w0), +stay: Ad.Stay(ds, xs),
  +rv: A.Row.is(A.Sh.r(t), row), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: A.Yes.fits(us, b), +mv0: As.Moves(s, u0),
  +rl: {Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res}, h: Sp.And(Words(Nt.State.flat(u0), c, vs, t, b, i, w0), Far(A.Sh.r(t), Ag.Place(A.Sh.r(t), i, b), A.Ents.end(vs, c)))) ->
  T(Fw.Log(A.Sh.r(t)), q1, Fw.L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, row, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  ((+ends, (+i2, (+in, l00))), far0) = h
  +r = A.Sh.r(t)
  +x = Ag.Place(r, i, b)
  +q = A.Ents.end(vs, c)
  +l0 = {l00 : {List.length(&2, Nt.Wd, w0) == r : Nat}}
  +far = {far0 : Far(r, x, q)}
  +a = A.Olds.top(us, 2n+b)
  +f0 = Nt.State.flat(u0)
  fw.push.close(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, u0, xs, m, vs, c, cap, ends, i2, cx, bl, stay, rv, l0, len, deep, cw, fa, mv0, rl, far.move(r, x, q, far),
    Am.row.stay(r, w0, three(q, t, b, a, i), Nt.Flat.ws(f0), x, Nat.add(r, x), x, K.le.refl(x), K.le.refl(Nat.add(r, x)), far.out(r, x, q, t, b, a, i, far), l0, in))

def fw.push.open(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +u0: Nt.State, +xs: List<&2, A.Blk>, +m: Nat, +vs: List<&2, A.Ent>, +c: Nat,
  +cap: Ft.Cap(Sp.Pages.most(), A.Flat.end(Nt.State.flat(u0))), +cx: Chunked(Nt.State.flat(u0), xs, max, c, m, vs, A.Sh.r(t)), bl: Block.at(ds, b, t, k, es, us, i, w0), +stay: Ad.Stay(ds, xs),
  +rv: A.Row.is(A.Sh.r(t), row), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: A.Yes.fits(us, b), +mv0: As.Moves(s, u0),
  +rl: {Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs) == Nt.Res.ret{Nt.Wd.adr{c}, u0} : Nt.Res}) -> T(Fw.Log(A.Sh.r(t)), q1, Fw.L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, row, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  (hb, more) = bl
  +bx = {(Ad.stay.has(ds, xs, b, A.Blk{t, k, es, us}, {==}, stay, hb), more) : Block.at(xs, b, t, k, es, us, i, w0)}
  fw.push.some(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, u0, xs, m, vs, c, cap, cx, bx, stay, rv, len, deep, cw, fa, mv0, rl, words.of(Nt.State.flat(u0), xs, max, c, m, vs, t, k, es, us, b, i, w0, cx, bx))

def fw.push.got(+q1: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +w0: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ds: List<&2, A.Blk>, +max: Nat, +hm: Sp.le.most(max), +bl: Block.at(ds, b, t, k, es, us, i, w0),
  +rv: A.Row.is(A.Sh.r(t), row), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +deep: Sp.Le(k, Nt.Flat.depth()), cw: Counts(w, Nt.Flat.size(k)), +fa: A.Yes.fits(us, b), +f3: K.Yes(Nt.Nat.fits(3n+A.Sh.r(t))),
  h: Alo.Got(ds, max, 3n+A.Sh.r(t), s, Alo.Log.run(q1, 3n+A.Sh.r(t), s, fs))) -> T(Fw.Log(A.Sh.r(t)), q1, Fw.L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, row, Nt.Flat.size(k)), s, fs, ds, max, k, Tree.push(t, k, i, es, row)):
  match h:
    case Tuple{+u, Tuple{mv, Inl{Tuple{e, is0}}}}:
      +r = A.Sh.r(t)
      +a = A.Olds.top(us, 2n+b)
      +n = Nt.Flat.size(k)
      +l0 = Fw.L8(w, i, v, a, t, b, tw, row, n)
      +lr = set.len(r, row, rv)
      Inl{(u, (([Nt.Wd.num{3n+r}], (Nt.Wd.none{}, (u, (exps.cons(s, Rt.N(3n+r), Nil{}, l0, Nt.Wd.num{3n+r}, Nil{}, Ar.imm(s, Nt.Wd.num{3n+r}, l0), nil.exp(s, l0)), (e,
        Inl{(Ar.none.test(u, 9n+r, Nt.Wd.none{}, True{}, Nt.Wds.snoc(l0, Nt.Wd.none{}), fw.get.new(l0, Nt.Wd.none{}, 9n+r, fw.l8.len(w, i, v, a, t, b, tw, row, n, r, lr)), {==}), Ar.ret.does(u, q1, Nt.Wd.none{}, Nt.Wds.snoc(l0, Nt.Wd.none{}), fs))}))))), (mv, is0)))}
    case Tuple{+u, Tuple{mv, Inr{Tuple{+c, Tuple{e, Tuple{+xs, Tuple{+m, Tuple{+vs, Tuple{+flat, Tuple{+hc, Tuple{room, stay0}}}}}}}}}}}:
      fw.push.open(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, u, xs, m, vs, c, As.flat.cap(Nt.State.flat(u), xs, max, hm, flat), (flat, (hc, room)), bl, stay0, rv, len, deep, cw, fa, mv, e)

# The whole code
# --------------

def count.w(s: Nt.State, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +deep: Sp.Le(k, Nt.Flat.depth())) -> Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)):
  match s:
    case Nt.State{_, _, _, _, _}:
      An.count(a, s0, k, False{}, Nt.Wd.none{}, Nt.Wd.none{}, deep)

def block.of(+f: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +a: Nat, +ea: List<&2, A.Row()>, +has: A.Dir.has(ds, b, A.Blk{t, j, es, us}), +at: {A.Vers.at(us, es, 2n+b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, +rd: Ag.Reads(ds, f), h: Al.Block.is(A.Blk{t, j, es, us}, b, Nt.Flat.ws(f), A.Flat.end(f))) -> Block.of(f, ds, t, b, j, es, us, a, ea):
  ((((_, (dj, len)), _), (top, (size, _))), (_, hi0)) = h
  +hi = {hi0 : Sp.Le(Nat.add(A.size.r(t, j), b), A.Flat.end(f))}
  +x = {A.Blk{t, j, es, us} : A.Blk}
  +mm = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
  +in = {Al.memory.in(ds, f, mm) : A.Dir.in(ds, Nt.Flat.ws(f))}
  (has, (at, (dj, (len, (top, (size, (L.le([A.mul.r(j, t), b, A.Flat.end(f)], [L.F{L.p.P5(), L.V{2n}}], L.P{L.C{3n}, L.V{1n}}, L.V{2n}, (hi, {==})),
    Ag.top.fits(ds, f, A.Olds.top(us, 2n+b), A.Sh.wd(t, b), mm, Ag.blk.word(x, ds, Nt.Flat.ws(f), in, A.Olds.top(us, 2n+b), t, b, es, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, Nt.Flat.ws(f), b, x, in, has), {==}, Ag.at.top(us, es, 2n+b))))))))))

def facts.mem(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> A.Flat.is(f, ds, max):
  (_, (_, (_, (_, (a1, _))))) = h
  a1

def facts.cap(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +s: Nt.State, +fs: List<&2, Nt.Fun>, h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1)) -> Ft.Cap(Sp.Pages.most(), A.Flat.end(f)):
  (_, (hm, (_, (_, (flat, _))))) = h
  As.flat.cap(f, ds, max, hm, flat)

# The tests for an element of k fields
# ------------------------------------

# the code of the tests, after the fields
def Fw.Whole(+r: Nat) -> Nt.Ins:
  Rt.Eq(Rt.Block.count(Rt.L(0n)), Rt.L(8n+r), Fw.Log(r), Set.some())

def Fw.Newest(+r: Nat) -> Nt.Ins:
  Rt.Eq(Rt.Adr(0n, Rt.L(7n+r)), Rt.L(3n), Rt.Get(Rt.Plus(Set.b(), Rt.N(1n)), Fw.Whole(r)), Set.some())

def Fw.Test(+r: Nat) -> Nt.Ins:
  Rt.Get(Set.b(), Fw.Newest(r))

# the locals with the fields row, then the words m and n
def Fw.Ls1(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +row: List<&2, Nt.Wd>, +m: Nat) -> List<&2, Nt.Wd>:
  Ls(w, i, v, a, t, b, tw, Te.snoc.num(row, m))

def Fw.Ls2(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +row: List<&2, Nt.Wd>, +m: Nat, +n: Nat) -> List<&2, Nt.Wd>:
  Ls(w, i, v, a, t, b, tw, Nt.Wds.snoc(Te.snoc.num(row, m), Nt.Wd.num{n}))

def fw.newest.test(+u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +row: List<&2, Nt.Wd>, +m: Nat, +r: Nat, +lr: {List.length(&2, Nt.Wd, row) == r : Nat}, +fits: K.Yes(Nt.Nat.fits(m))) ->
  {Nt.State.test(u, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n+r)), Rt.L(3n), Fw.Ls1(w, i, v, a, t, b, tw, row, m)) == Some{Nat.is_eq(m, a)} : Maybe<&2, Bool>}:
  +l = Fw.Ls1(w, i, v, a, t, b, tw, row, m)
  Ao.test.at(Nt.Test.eq{}, Nt.State.exp(u, Rt.Adr(0n, Rt.L(7n+r)), l), Nt.State.exp(u, Rt.L(3n), l), Nt.Wd.adr{m}, Nt.Wd.adr{a}, Some{Nat.is_eq(m, a)},
    adr.loc(u, 7n+r, m, l, fw.get.new(row, Nt.Wd.num{m}, r, lr), fits), Ar.loc(u, 3n, l, Nt.Wd.adr{a}, {==}), {==})

def fw.whole.test(s: Nt.State, +u: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +row: List<&2, Nt.Wd>, +m: Nat, +n: Nat, +z: Nat, +r: Nat, +lr: {List.length(&2, Nt.Wd, row) == r : Nat}, h: Cw(s, w, z)) ->
  {Nt.State.test(u, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n+r), Fw.Ls2(w, i, v, a, t, b, tw, row, m, n)) == Some{Nat.is_eq(z, n)} : Maybe<&2, Bool>}:
  +l = Fw.Ls2(w, i, v, a, t, b, tw, row, m, n)
  +x = Te.snoc.num(row, m)
  +l0 = {Con{Nt.Wd.num{i}, Con{v, Con{Nt.Wd.adr{a}, Con{A.Sh.wd(t, b), Con{Nt.Wd.num{A.Sh.r(t)}, Con{tw, Nt.Wds.snoc(x, Nt.Wd.num{n})}}}}}} : List<&2, Nt.Wd>}
  Ao.test.at(Nt.Test.eq{}, Nt.State.exp(u, Rt.Block.count(Rt.L(0n)), l), Nt.State.exp(u, Rt.L(8n+r), l), Nt.Wd.num{z}, Nt.Wd.num{n}, Some{Nat.is_eq(z, n)},
    cw.of(s, u, w, z, l0, h), Ar.loc(u, 8n+r, l, Nt.Wd.num{n}, fw.get.new(x, Nt.Wd.num{n}, 1n+r, fw.len.new(row, Nt.Wd.num{m}, r, lr))), {==})

# the push when the array is the whole block
def fw.t.top(+q1: Nat, +w: Nt.Wd, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +k: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>, +found: Set.found(fs), +hm: Sp.le.most(max), +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max),
  +steps: Sp.Le(Ac.Steps(max), q1), +cw: Cw(s, w, Nt.Flat.size(k)), +rv: A.Row.is(A.Sh.r(t), row), +rs: Sp.Le(A.Sh.r(t), 8n), +has: A.Dir.has(ds, b, A.Blk{t, k, es, us}), +deep: Sp.Le(k, Nt.Flat.depth()), +len: {A.Els.len(es) == Nt.Flat.size(k) : Nat}, +ft: A.Yes.fits(us, b), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), g: Hp.Ex(A.Row(), x => {A.Els.get(es, i) == Some{x} : Maybe<&2, A.Row()>})) ->
  T(Fw.Log(A.Sh.r(t)), q1, Fw.L8(w, i, v, A.Olds.top(us, 2n+b), t, b, tw, row, Nt.Flat.size(k)), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, 0n, es, Some{row})):
  (+w0, get0) = g
  +get = {get0 : {A.Els.get(es, i) == Some{w0} : Maybe<&2, A.Row()>}}
  +r = A.Sh.r(t)
  fw.push.got(q1, w, i, v, row, t, b, tw, k, es, us, w0, s, fs, ds, max, hm, (has, (get, lt)), rv, len, deep, u => ls => cw.of(s, u, w, Nt.Flat.size(k), ls, cw), ft, Ft.fits.le(3n+r, 11, rs),
    log.at(q1, r, ds, max, s, f, fs, found, hm, hf, hx, flat, rs, steps))

# the push when the version is the newest one of its block and the array is the whole block
def fw.t.push(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +ev: {A.Olds.top(us, 2n+b) == a : Nat}, +ek: {j == k : Nat}) ->
  T(Fw.Log(A.Sh.r(t)), q1, Fw.Ls2(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j)), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  (+found, (+hm, (+hf, (+hx, (+flat, (+good, (_, (+steps, _)))))))) = h
  (+has, (+at, (+dj, (+len, (_, (_, (_, ft0))))))) = bl
  -t4 = A.Row.is(A.Sh.r(t), row)
  -t3 = Fw.Log(A.Sh.r(t))
  -t2 = Sp.Le(1n+i, Nt.Flat.size(k))
  +ft = {ft0 : A.Yes.fits(us, b)}
  +w = {Nt.Wd.arr{a, s0, k, uw} : Nt.Wd}
  -t1 = Fw.Ls2(w, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j))
  +n = Nt.Flat.size(j)
  +p = {2n+b : Nat}
  +ro = {facts.row(t, k, i, s0, ea, row, good) : Sp.And(t2, t4)}
  +ee = {vers.top(us, es, p, a, ea, ev, at) : {es == ea : List<&2, A.Row()>}}
  +kj = {Equal.sym(Nat, j, k, ek) : {k == j : Nat}}
  +lt = {(%kj : Sp.Le(1n+i, Nt.Flat.size(_)); K.p2.fst(t2, t4, ro)) : Sp.Le(1n+i, n)}
  +le = {(%kj : Sp.Le(Nat.add(Nt.Flat.size(_), s0), A.Els.len(ea)); Ac.good.le(t, k, i, s0, ea, Some{row}, good)) : Sp.Le(Nat.add(n, s0), A.Els.len(ea))}
  +e0 = {zero.of(n, s0, (%len : Sp.Le(Nat.add(n, s0), _); %Equal.sym(List<&2, A.Row()>, es, ea, ee) : Sp.Le(Nat.add(n, s0), A.Els.len(_)); le)) : {0n == s0 : Nat}}
  +cj = {(%kj : Cw(s, w, Nt.Flat.size(_)); cw) : Cw(s, w, n)}
  +rs = {K.p2.snd(Sp.Le(1n, A.Sh.r(t)), Sp.Le(A.Sh.r(t), 8n), Ad2.sh.most(t, Ac.good.sh(t, k, i, s0, ea, Some{row}, good))) : Sp.Le(A.Sh.r(t), 8n)}
  %ek : T(t3, q1, t1, s, fs, ds, max, _, Ac.Copy.tree(t, _, i, s0, ea, Some{row}))
  %e0 : T(t3, q1, t1, s, fs, ds, max, j, Ac.Copy.tree(t, j, i, _, ea, Some{row}))
  %ee : T(t3, q1, t1, s, fs, ds, max, j, Ac.Copy.tree(t, j, i, 0n, _, Some{row}))
  %ev : T(t3, q1, Fw.Ls2(w, i, v, _, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j)), s, fs, ds, max, j, Ac.Copy.tree(t, j, i, 0n, es, Some{row}))
  fw.t.top(q1, w, f, ds, max, i, v, row, t, b, tw, s, fs, j, es, us, found, hm, hf, hx, flat, steps, cj, K.p2.snd(t2, t4, ro), rs, has, dj, len, ft, lt, Ae.get.some(es, i, (%Equal.sym(Nat, A.Els.len(es), n, len) : Sp.Le(1n+i, _); lt)))

def fw.t.newest(+q1: Nat, +f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +row: List<&2, Nt.Wd>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +j: Nat, +es: List<&2, A.Row()>, +us: List<&2, A.Old>,
  +h: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, q1), +cw: Cw(s, Nt.Wd.arr{a, s0, k, uw}, Nt.Flat.size(k)), +bl: Block.of(f, ds, t, b, j, es, us, a, ea), +dk: Sp.Le(k, Nt.Flat.depth()), +c: Ft.Cap(Sp.Pages.most(), A.Flat.end(f)), +lr: {List.length(&2, Nt.Wd, row) == A.Sh.r(t) : Nat},
  d: Ae.Known(Nat.is_eq(A.Olds.top(us, 2n+b), a))) -> T(Fw.Newest(A.Sh.r(t)), q1, Fw.Ls1(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b)), s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row})):
  match bl d:
    case Tuple{+has, Tuple{+at, Tuple{+dj, Tuple{+len, Tuple{+top, Tuple{+size, Tuple{+hi, +ft}}}}}}} Inl{+c1}:
      +t4: Nt.Wd = Nt.Wd.arr{a, s0, k, uw}
      +t1 = Ac.Copy.tree(t, k, i, s0, ea, Some{row})
      +r = A.Sh.r(t)
      +u = A.Olds.top(us, 2n+b)
      +n = Nt.Flat.size(j)
      +end = A.Flat.end(f)
      +w = {t4 : Nt.Wd}
      +l = Fw.Ls1(w, i, v, a, t, b, tw, row, u)
      +hf = {facts.eq(q1, f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, h) : {Nt.State.flat(s) == f : Nt.Wd}}
      t.map(Fw.Whole(r), Fw.Newest(r), q1, Fw.Ls2(w, i, v, a, t, b, tw, row, u, n), l, s, fs, ds, max, k, t1, {\{Inl: +c12 => (+r2 = A.Sh.r(t); +w2 = {t4 : Nt.Wd}; +l2 = Fw.Ls2(w2, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j)); -t2 = Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n+r2), l2); +wt = {fw.whole.test(s, s, w2, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j), Nt.Flat.size(k), r2, lr, cw) : {t2 == Some{Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j))} : Maybe<&2, Bool>}}; t.map(Fw.Log(r2), Fw.Whole(r2), q1, l2, l2, s, fs, ds, max, k, t1, fw.t.push(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, j, es, us, h, cw, (has, (at, (dj, (len, (top, (size, (hi, ft))))))), K.eq.nat(u, a, c1), size.inj(j, k, dj, dk, Equal.sym(Nat, Nt.Flat.size(k), Nt.Flat.size(j), K.eq.nat(Nt.Flat.size(k), Nt.Flat.size(j), c12)))), o2 => g2 => Inl{(yes(t2, Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), True{}, wt, c12), g2)})); \{Inr: c12 => (+r2 = A.Sh.r(t); +w2 = {t4 : Nt.Wd}; +l2 = Fw.Ls2(w2, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j)); -t3 = Nt.State.test(s, Nt.Test.eq{}, Rt.Block.count(Rt.L(0n)), Rt.L(8n+r2), l2); +wt = {fw.whole.test(s, s, w2, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j), Nt.Flat.size(k), r2, lr, cw) : {t3 == Some{Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j))} : Maybe<&2, Bool>}}; t.map(Set.some(), Fw.Whole(r2), q1, l2, l2, s, fs, ds, max, k, t1, t.some(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, Nt.Wds.snoc(Nt.Wds.snoc(row, Nt.Wd.num{A.Olds.top(us, 2n+b)}), Nt.Wd.num{Nt.Flat.size(j)}), cw, h), o2 => g2 => Inr{(yes(t3, Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j)), False{}, wt, c12), g2)})); \{}}} : @d2: Ae.Known(Nat.is_eq(Nt.Flat.size(k), Nt.Flat.size(j))) -> T(Fw.Whole(A.Sh.r(t)), q1, Fw.Ls2(t4, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), Nt.Flat.size(j)), s, fs, ds, max, k, t1)}(Ae.known(Nat.is_eq(Nt.Flat.size(k), n))),
        o => g => Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n+r)), Rt.L(3n), l), Nat.is_eq(u, a), True{}, fw.newest.test(s, w, i, v, a, t, b, tw, row, u, r, lr, ft), c1), (Nt.Wd.num{n}, (Ao.fetch(s, f, Nt.State.exp(s, Rt.Plus(Set.b(), Rt.N(1n)), l), 1n+b, Nt.Wd.num{n}, hf, size.exp(s, w, i, v, a, t, b, tw, Te.snoc.num(row, u), Ft.below(1n+b, end, c, L.le([b, end], [L.f.P3()], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (hi, {==}))), Ft.below(b, end, c, L.le([b, end], [L.f.P3()], L.V{0n}, L.V{1n}, (hi, {==})))), L.le([b, end], [L.f.P3()], L.P{L.C{2n}, L.V{0n}}, L.V{1n}, (hi, {==})), size), g)))})
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, ft0}}}}}}} Inr{+c1}:
      +ft = {ft0 : A.Yes.fits(us, b)}
      +r = A.Sh.r(t)
      +l = Fw.Ls1(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b))
      t.map(Set.some(), Fw.Newest(r), q1, l, l, s, fs, ds, max, k, Ac.Copy.tree(t, k, i, s0, ea, Some{row}), t.some(q1, f, ds, max, a, s0, k, uw, i, v, row, t, b, y, ea, tw, s, fs, Nt.Wds.snoc(row, Nt.Wd.num{A.Olds.top(us, 2n+b)}), cw, h),
        o => g => Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.Adr(0n, Rt.L(7n+r)), Rt.L(3n), l), Nat.is_eq(A.Olds.top(us, 2n+b), a), False{}, fw.newest.test(s, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, tw, row, A.Olds.top(us, 2n+b), r, lr, ft), c1), g)})

# what is known of an array before its elements change
def Set.good(+t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>) -> Data:
  Sp.And(Sp.Le(k, Nt.Flat.depth()), Sp.And(Sp.Le(1n+i, Nt.Flat.size(k)), A.le.size(k, s0, ea)))

def Known(+ds: List<&2, A.Blk>, +t: A.Sh, +k: Nat, +i: Nat, +s0: Nat, +ea: List<&2, A.Row()>, +b: Nat, +y: A.Blk, +a: Nat) -> Data:
  Sp.And(Set.good(t, k, i, s0, ea), Sp.And(A.Sh.fine(t), Sp.And(A.Els.fine(A.Sh.r(t), ea), Af.Source(ds, t, b, y, a, ea))))

def some.does(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +u: A.Sh, +c: Nat, +ou: Bool, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, g: D.Does(Set.alike(), q, Ls(w, i, v, a, t, b, A.Sh.word(u, c, ou), Nil{}), s, fs, o)) -> D.Does(Set.shaped(), q, Ls(w, i, v, a, t, b, A.Sh.word(u, c, ou), Nil{}), s, fs, o):
  Inr{(Ar.none.test(s, 6n, A.Sh.word(u, c, ou), False{}, Ls(w, i, v, a, t, b, A.Sh.word(u, c, ou), Nil{}), {==}, An2.sh.some(u, c, ou)), g)}

def row.sh(+t: A.Sh, +u: A.Sh, +row: List<&2, Nt.Wd>, e: {t == u : A.Sh}, h: A.Row.is(A.Sh.r(u), row)) -> A.Row.is(A.Sh.r(t), row):
  %Equal.sym(A.Sh, t, u, e) : A.Row.is(A.Sh.r(_), row)
  h

def tries.sh(+t: A.Sh, +u: A.Sh, +row: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +s: Nt.State, +o: Nt.Res, +k: Nat, +i: Nat, +z: Sp.Tree, e: {t == u : A.Sh}, h: Ad2.Tries(ds, max, s, o, k, At.Tree.put(k, i, A.Row.tree(t, row), z))) -> Ad2.Tries(ds, max, s, o, k, At.Tree.put(k, i, A.Row.tree(u, row), z)):
  %e : Ad2.Tries(ds, max, s, o, k, At.Tree.put(k, i, A.Row.tree(_, row), z))
  h

# The tests on the element
# ------------------------

# the code of Fun.array.set after its first three locals
def Fw.Body() -> Nt.Ins:
  Rt.If1(Nt.Test.ptr{}, Rt.L(2n), Rt.If1(Nt.Test.is_ctor{}, Rt.L(2n), Rt.Set.widths(Rt.Set.ks(), Rt.Set.slow()), Rt.Set.slow()), Rt.Set.slow())

# those locals
def Fw.L6(+w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat) -> List<&2, Nt.Wd>:
  [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{A.Sh.r(t)}]

def fw.test.v(s: Nt.State, +o: Nt.Test, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +x: Bool, h: {Nt.Test.run(o, v, Nt.Wd.none{}) == Some{x} : Maybe<&2, Bool>}) ->
  {Nt.State.test(s, o, Rt.L(2n), Sl.Exp.any(), Fw.L6(w, i, v, a, t, b)) == Some{x} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      h

def fw.test.r(s: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +k: Nat) -> {Nt.State.test(s, Nt.Test.eq{}, Rt.L(5n), Rt.N(k), Fw.L6(w, i, v, a, t, b)) == Some{Nat.is_eq(A.Sh.r(t), k)} : Maybe<&2, Bool>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def Fw.or(a: Bool, +b: Bool) -> Bool:
  match a:
    case True{}:
      a
    case False{}:
      b

def Fw.is_in(+r: Nat, ks: List<&2, Nat>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{+k, rest}:
      Fw.or(Nat.is_eq(r, k), Fw.is_in(r, rest))

# whether r is each of ks
def Fw.Eqs(+r: Nat, ks: List<&2, Nat>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      Sp.And(Ae.Known(Nat.is_eq(r, k)), Fw.Eqs(r, rest))

def fw.eqs(+r: Nat, ks: List<&2, Nat>) -> Fw.Eqs(r, ks):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      (Ae.known(Nat.is_eq(r, k)), fw.eqs(r, rest))

# the width of the shape is none of ks
def fw.widths.miss(ks: List<&2, Nat>, +m: Nt.Ins, +q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +x: Nt.Res,
  +hn: K.No(Fw.is_in(A.Sh.r(t), ks)), d: D.Does(m, q, Fw.L6(w, i, v, a, t, b), s, fs, x)) -> D.Does(Rt.Set.widths(ks, m), q, Fw.L6(w, i, v, a, t, b), s, fs, x):
  match ks:
    case Nil{}:
      d
    case Con{+k, +rest}:
      +r = A.Sh.r(t)
      -t1 = Fw.is_in(r, rest)
      Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.L(5n), Rt.N(k), Fw.L6(w, i, v, a, t, b)), Nat.is_eq(r, k), False{}, fw.test.r(s, w, i, v, a, t, b, k), By.bool(Nat.is_eq(r, k), a2 => @h: K.No(Fw.or(a2, t1)) -> K.No(a2), h => K.ft(K.No(True{}), h), h => {==})(hn)),
        fw.widths.miss(rest, m, q, w, i, v, a, t, b, s, fs, x, By.bool(Nat.is_eq(r, k), a3 => @h2: K.No(Fw.or(a3, t1)) -> K.No(t1), h2 => K.ft(K.No(t1), h2), h2 => h2)(hn), d))}

# the width of the shape is one of ks
def fw.widths.hit(ks: List<&2, Nat>, +m: Nt.Ins, +q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +x: Nt.Res,
  +eqs: Fw.Eqs(A.Sh.r(t), ks), +hy: K.Yes(Fw.is_in(A.Sh.r(t), ks)), d: D.Does(Rt.Set.width(A.Sh.r(t)), q, Fw.L6(w, i, v, a, t, b), s, fs, x)) -> D.Does(Rt.Set.widths(ks, m), q, Fw.L6(w, i, v, a, t, b), s, fs, x):
  match ks eqs:
    case Nil{} _:
      K.ft(D.Does(Rt.Set.widths(ks, m), q, Fw.L6(w, i, v, a, t, b), s, fs, x), Equal.sym(Bool, False{}, True{}, hy))
    case Con{+k, _} Tuple{Inl{+e}, _}:
      +r = A.Sh.r(t)
      Inl{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.L(5n), Rt.N(k), Fw.L6(w, i, v, a, t, b)), Nat.is_eq(r, k), True{}, fw.test.r(s, w, i, v, a, t, b, k), e),
        (%K.eq.nat(r, k, e) : D.Does(Rt.Set.width(_), q, Fw.L6(w, i, v, a, t, b), s, fs, x); d))}
    case Con{+k, +rest} Tuple{Inr{+e}, +more}:
      +r = A.Sh.r(t)
      Inr{(yes(Nt.State.test(s, Nt.Test.eq{}, Rt.L(5n), Rt.N(k), Fw.L6(w, i, v, a, t, b)), Nat.is_eq(r, k), False{}, fw.test.r(s, w, i, v, a, t, b, k), e),
        fw.widths.hit(rest, m, q, w, i, v, a, t, b, s, fs, x, more, By.bool(Nat.is_eq(r, k), a2 => @e2: K.No(a2) -> @h: K.Yes(Fw.or(a2, Fw.is_in(r, rest))) -> K.Yes(Fw.is_in(r, rest)), e2 => h => K.ft(K.Yes(Fw.is_in(r, rest)), e2), e2 => h => h)(e)(hy), d))}

# why the code goes the old way
def Fw.Slow(+v: Nt.Wd, +r: Nat) -> Data:
  Sp.Alt(Ash.Ptr.no(v), Sp.And({Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>},
    Sp.Alt({Te3.run.is_ctor(v) == Some{False{}} : Maybe<&2, Bool>},
      Sp.And({Te3.run.is_ctor(v) == Some{True{}} : Maybe<&2, Bool>}, K.No(Fw.is_in(r, Rt.Set.ks()))))))

def set.head(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, found: Set.found(fs), e: {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [w, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
  g: {Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.L(3n), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}])) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}, r: {Nt.State.exp(s, Rt.Shape.width(Rt.L(4n)), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b)]) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>},
  d: D.Does(Fw.Body(), q, Fw.L6(w, i, v, a, t, b), s, fs, o)) -> {Set.run(1n+q, w, i, v, s, fs) == o : Nt.Res}:
  D.fun.run(Rt.Fun.array.set(), q, [w, Nt.Wd.num{i}, v], s, fs, o, {\{Tuple: a2 => _ => a2; \{}} : @h2: Set.found(fs) -> Set.code(fs)}(found), {==}, (Nt.Wd.adr{a}, (e, (A.Sh.wd(t, b), (g, (Nt.Wd.num{A.Sh.r(t)}, (r, d)))))))

# the first steps, which give the address of w, its shape and the words of an element
def Heads(+s: Nt.State, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat) -> Data:
  Sp.And({Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [w, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
    Sp.And({Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.L(3n), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}])) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}, Sp.And({Nt.State.exp(s, Rt.Shape.width(Rt.L(4n)), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b)]) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>},
      {Nt.State.exps(s, [Rt.L(2n)], [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{A.Sh.r(t)}]) == Some{[v]} : Maybe<&2, List<&2, Nt.Wd>>})))

def head.of(+q: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +tw: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +o: Nt.Res, found: Set.found(fs), hd: Heads(s, w, i, v, a, t, b), e: {Ash.Shape.run(q, v, s, fs) == Nt.Res.ret{tw, s} : Nt.Res},
  d: D.Does(Set.shaped(), q, Ls(w, i, v, a, t, b, tw, Nil{}), s, fs, o), +sl: Fw.Slow(v, A.Sh.r(t))) -> {Set.run(1n+q, w, i, v, s, fs) == o : Nt.Res}:
  (e1, (e2, (e3, e4))) = hd
  set.head(q, w, i, v, a, t, b, s, fs, o, found, e1, e2, e3, {\{Inl: np => Inr{(fw.test.v(s, Nt.Test.ptr{}, w, i, v, a, t, b, False{}, np), ([v], (tw, (s, (e4, (e, d))))))}; \{Inr: \{Tuple: +yp => (+t1 = fw.test.v(s, Nt.Test.ptr{}, w, i, v, a, t, b, True{}, yp); \{Inl: nc => Inl{(t1, Inr{(fw.test.v(s, Nt.Test.is_ctor{}, w, i, v, a, t, b, False{}, nc), ([v], (tw, (s, (e4, (e, d))))))})}; \{Inr: \{Tuple: yc => nin => Inl{(t1, Inl{(fw.test.v(s, Nt.Test.is_ctor{}, w, i, v, a, t, b, True{}, yc), fw.widths.miss(Rt.Set.ks(), Rt.Set.slow(), q, w, i, v, a, t, b, s, fs, o, nin, ([v], (tw, (s, (e4, (e, d)))))))})}; \{}}; \{}}}); \{}}; \{}}} : @+sl2: Fw.Slow(v, A.Sh.r(t)) -> D.Does(Fw.Body(), q, Fw.L6(w, i, v, a, t, b), s, fs, o)}(sl))

def Is.none(v: Nt.Wd) -> Bool:
  match v:
    case Nt.Wd.none{}:
      True{}
    case Nt.Wd.hdr{_, _}:
      True{}
    case Nt.Wd.fwd{_}:
      True{}
    case Nt.Wd.adr{_}:
      True{}
    case Nt.Wd.num{_}:
      True{}
    case Nt.Wd.raw{_}:
      True{}
    case Nt.Wd.slot{_, _}:
      True{}
    case Nt.Wd.flat{_, _}:
      True{}
    case _:
      False{}

# a value that is known is there
def known.some(+s: Nt.State, v: Nt.Wd, h: Ash.Known(s, v)) -> {Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}:
  match v h:
    case Nt.Wd.none{} Inl{e}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{v}) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.none{} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Nt.Exp.test.run(Nt.Test.none{}, Some{v}, Some{v}) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.ptr{_, _, _, _} _:
      {==}
    case Nt.Wd.ctor{_} _:
      {==}
    case Nt.Wd.odd{_} _:
      {==}
    case Nt.Wd.lab{_} _:
      {==}
    case Nt.Wd.rfl{} _:
      {==}
    case Nt.Wd.opq{} _:
      {==}
    case Nt.Wd.nil{} _:
      {==}
    case Nt.Wd.nat{_} _:
      {==}
    case Nt.Wd.word{_, _} _:
      {==}
    case Nt.Wd.u32{_} _:
      {==}
    case Nt.Wd.fun{_} _:
      {==}
    case Nt.Wd.exp{_} _:
      {==}
    case Nt.Wd.hdr{_, _} Inl{e}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.hdr{+n, +f} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.fwd{_} Inl{e}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.fwd{+n} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.adr{_} Inl{e}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.adr{+n} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.num{_} Inl{e}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.num{+n} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.arr{_, _, _, _} _:
      {==}
    case Nt.Wd.flat{_, _} Inl{e}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.flat{+n, +m} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.slot{_, _} Inl{e}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.slot{+n, +m} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))
    case Nt.Wd.raw{_} Inl{e}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, e)
    case Nt.Wd.raw{+n} Inr{Tuple{+t, Tuple{+a, Tuple{+o, Tuple{e, _}}}}}:
      K.ff({Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, (%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, True{}, a, o}, e) : {False{} == Is.none(_) : Bool}; {==}))

def set.cases(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +b: Nat, +y: A.Blk, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.le.most(max),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +deep: Sp.Le(k, Nt.Flat.depth()), +lt: Sp.Le(1n+i, Nt.Flat.size(k)), +le: A.le.size(k, s0, ea), +sh: A.Sh.fine(t), +fe: A.Els.fine(A.Sh.r(t), ea), +from: Af.Source(ds, t, b, y, a, ea),
  +steps: Sp.Le(Ac.Steps(max), p), +ft: K.Yes(Nt.Nat.fits(A.Sh.r(t))),
  +hd: Heads(s, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b),
  +some: {Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, +h: Ash.Shaped(s, v, Ash.Shape.run(p, v, s, fs)), +sl: Fw.Slow(v, A.Sh.r(t))) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  match h:
    case Inl{e}:
      Inl{head.of(p, Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, Nt.Wd.none{}, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, hd, e, (+l2 = Ls(Nt.Wd.arr{a, s0, k, uw}, i, v, a, t, b, Nt.Wd.none{}, Nil{}); Inl{(Ar.none.test(s, 6n, Nt.Wd.none{}, True{}, l2, {==}, {==}), Ar.ret.does(s, p, Nt.Wd.none{}, l2, fs))}), sl)}
    case Inr{Tuple{+u, Tuple{+c, Tuple{+row, Tuple{+e, Tuple{+el, Tuple{+val, Tuple{+su, +sc}}}}}}}}:
      +t4 = Ac.Copy.tree(t, k, i, s0, ea, Some{row})
      +t3: Nt.Wd = Nt.Wd.arr{a, s0, k, uw}
      +t2 = A.Sh.word(u, c, Nt.Wd.u(v))
      -t1 = T(Set.test(), p, Ls(t3, i, v, a, t, b, t2, Nil{}), s, fs, ds, max, k, t4)
      +w = {t3 : Nt.Wd}
      +l = Ls(w, i, v, a, t, b, t2, Nil{})
      +o = Set.run(1n+p, w, i, v, s, fs)
      +z = A.Els.tree(t, k, s0, ea)
      Ali.alike.run(An2.Made(v, ds, max, s, o, k, An2.Act.put{i, z}), 4n, 6n, t, b, False{}, u, c, Nt.Wd.u(v), Set.test(), Rt.Ret(Nt.Wd.none{}), p, l, s, fs, {==}, {==}, ft, Ac.sh.fits(u, su),
        +eq => goes => Inr{(u, (row, ((el, sc), tries.sh(t, u, row, ds, max, s, o, k, i, z, eq, (+w3 = {t3 : Nt.Wd}; +l3 = Ls(w3, i, v, a, t, b, t2, Nil{}); t.to(Set.shaped(), p, l3, s, fs, ds, max, k, t4, o, t.map(Set.test(), Set.shaped(), p, l3, l3, s, fs, ds, max, k, t4, {\{A.Blk: +u3 => +j => +es => +us => +h3 => (+t6 = Ac.Copy.tree(u3, k, i, s0, ea, Some{row}); \{Tuple: +has => \{Tuple: e0 => at => (+e2 = {e0 : {u3 == t : A.Sh}}; +x2 = {A.Blk{u3, j, es, us} : A.Blk}; -t5 = Facts(f, ds, max, a, s0, k, i, v, row, u3, b, x2, ea, s, fs, p); +g2 = {(%Equal.sym(A.Sh, u3, t, e2) : Facts(f, ds, max, a, s0, k, i, v, row, _, b, x2, ea, s, fs, p); h3) : t5}; +flat3 = {facts.mem(p, f, ds, max, a, s0, k, i, v, row, t, b, x2, ea, s, fs, h3) : A.Flat.is(f, ds, max)}; %e2 : T(Set.test(), p, Ls(t3, i, v, a, _, b, t2, Nil{}), s, fs, ds, max, k, Ac.Copy.tree(_, k, i, s0, ea, Some{row})); {\{Tuple: w1643 => \{Tuple: +hm2 => \{Tuple: +hf2 => \{Tuple: w1644 => \{Tuple: +flat2 => \{Tuple: +good => w1645 => \{Tuple: w1646 => \{Tuple: w1647 => \{Tuple: w1648 => \{Tuple: w1649 => \{Tuple: +top => \{Tuple: w1650 => \{Tuple: +hi => w1651 => (+u2 = A.Olds.top(us, 2n+b); +end = A.Flat.end(f); +c2 = As.flat.cap(f, ds, max, hm2, flat2); +dk = Ac.good.deep(u3, k, i, s0, ea, Some{row}, good); +w2 = {t3 : Nt.Wd}; +l6 = Ls(w2, i, v, a, u3, b, t2, Nil{}); t.map(Set.newest(), Set.test(), p, Ls(w2, i, v, a, u3, b, t2, [Nt.Wd.num{u2}]), l6, s, fs, ds, max, k, t6, t.newest(p, f, ds, max, a, s0, k, uw, i, v, row, u3, b, x2, ea, t2, s, fs, j, es, us, (w1643, (hm2, (hf2, (w1644, (flat2, (good, w1645)))))), count.w(s, a, s0, k, uw, dk), (w1646, (w1647, (w1648, (w1649, (top, (w1650, (hi, w1651))))))), dk, c2, Ae.known(Nat.is_eq(u2, a))), o2 => d2 => (Nt.Wd.num{u2}, (Ao.fetch(s, f, Nt.State.exp(s, Set.b(), l6), b, Nt.Wd.num{u2}, hf2, b.exp(s, w2, i, v, a, u3, b, t2, Nil{}, Ft.below(b, end, c2, L.le([b, end], [L.f.P3()], L.V{0n}, L.V{1n}, (hi, {==})))), L.le([b, end], [L.f.P3()], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (hi, {==})), top), d2)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+h22: t5 -> @+bl2: Block.of(f, ds, u3, b, j, es, us, a, ea) -> T(Set.test(), p, Ls(t3, i, v, a, u3, b, t2, Nil{}), s, fs, ds, max, k, t6)}(g2, block.of(f, ds, u3, b, j, es, us, a, ea, has, at, Ag.flat.reads(ds, f, max, facts.cap(p, f, ds, max, a, s0, k, i, v, row, t, b, x2, ea, s, fs, h3), flat3), Ag.dir.is(ds, f, max, b, x2, flat3, has)))); \{}}; \{}}); \{A.Gap: _ => h3 => \{Tuple: _ => \{Tuple: _ => at => K.none.some(List<&2, A.Row()>, t1, ea, at); \{}}; \{}}; \{A.Log: _ => _ => h3 => \{Tuple: _ => \{Tuple: _ => at => K.none.some(List<&2, A.Row()>, t1, ea, at); \{}}; \{}}; \{}}}} : @+y2: A.Blk -> @+h3: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y2, ea, s, fs, p) -> @+from2: Af.Source(ds, t, b, y2, a, ea) -> t1}(y, (found, (hm, (hf, (hx, (flat, ((deep, ((lt, row.sh(t, u, row, eq, sc)), (le, (sh, fe)))), (from, (steps, (some, val))))))))), {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: a1 => _ => a1; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Facts(f, ds, max, a, s0, k, i, v, row, t, b, y, ea, s, fs, p) -> Af.Source(ds, t, b, y, a, ea)}((found, (hm, (hf, (hx, (flat, ((deep, ((lt, row.sh(t, u, row, eq, sc)), (le, (sh, fe)))), (from, (steps, (some, val))))))))))), +x3 => d3 => some.does(p, w3, i, v, a, t, b, u, c, Nt.Wd.u(v), s, fs, x3, goes(x3)(d3))), x => d => head.of(p, w, i, v, a, t, b, t2, s, fs, x, found, hd, e, d, sl)))))))},
        goes => Inl{head.of(p, w, i, v, a, t, b, t2, s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, found, hd, e, some.does(p, w, i, v, a, t, b, u, c, Nt.Wd.u(v), s, fs, Nt.Res.ret{Nt.Wd.none{}, s}, goes(Nt.Res.ret{Nt.Wd.none{}, s})(Ar.ret.does(s, p, Nt.Wd.none{}, l, fs))), sl)})

# the run of the code for an element of the width of the shape
def fw.top(+p: Nat, +w: Nt.Wd, +i: Nat, +v: Nt.Wd, +a: Nat, +t: A.Sh, +b: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +x: Nt.Res, +found: Set.found(fs), +hd: Heads(s, w, i, v, a, t, b),
  +yp: {Nt.Test.run(Nt.Test.ptr{}, v, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}, +yc: {Te3.run.is_ctor(v) == Some{True{}} : Maybe<&2, Bool>}, +hy: K.Yes(Fw.is_in(A.Sh.r(t), Rt.Set.ks())),
  d: D.Does(Rt.Set.width(A.Sh.r(t)), p, Fw.L6(w, i, v, a, t, b), s, fs, x)) -> {Set.run(1n+p, w, i, v, s, fs) == x : Nt.Res}:
  (e1, (e2, (e3, _))) = hd
  set.head(p, w, i, v, a, t, b, s, fs, x, found, e1, e2, e3, Inl{(fw.test.v(s, Nt.Test.ptr{}, w, i, v, a, t, b, True{}, yp), Inl{(fw.test.v(s, Nt.Test.is_ctor{}, w, i, v, a, t, b, True{}, yc), fw.widths.hit(Rt.Set.ks(), Rt.Set.slow(), p, w, i, v, a, t, b, s, fs, x, fw.eqs(A.Sh.r(t), Rt.Set.ks()), hy, d))})})

# how the tests of the fields end
def Fw.Fin(+o: Nt.Res, +r: Nat, +p: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Type:
  @+x: Nt.Res -> D.Does(Rt.Set.fine(r, 0n, Fw.Test(r)), p, ls, s, fs, x) -> {o == x : Nt.Res}

def set.sees(+p: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.le.most(max),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Set.good(t, k, i, s0, ea), +sees: A.Dir.sees(ds, a, t, ea), +steps: Sp.Le(Ac.Steps(max), p), +some: {Te2.run.none(v) == Some{False{}} : Maybe<&2, Bool>}, +h: Ash.Shaped(s, v, Ash.Shape.run(p, v, s, fs)), +known: Ash.Known(s, v)) ->
  An2.Made(v, ds, max, s, Set.run(1n+p, Nt.Wd.arr{a, s0, k, uw}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  (+b, (+y, (+has, (+sh, +at)))) = sees
  +t14: Nt.Res = Nt.Res.ret{Nt.Wd.none{}, s}
  -t9: Nt.Test = Nt.Test.is_ctor{}
  +t8 = A.Els.tree(t, k, s0, ea)
  -t7 = A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b))
  +t1: Nt.Wd = Nt.Wd.arr{a, s0, k, uw}
  -t4 = An2.Made(v, ds, max, s, Set.run(1n+p, t1, i, v, s, fs), k, An2.Act.put{i, t8})
  +fi = {Ace.dir.fine(ds, Nt.Flat.ws(f), a, t, ea, Ace.flat.in(f, ds, max, flat), (b, (y, (has, (sh, at))))) : A.And.fine(t, ea)}
  +rd = {Ag.flat.reads(ds, f, max, As.flat.cap(f, ds, max, hm, flat), flat) : Ag.Reads(ds, f)}
  +mm = {Ag.reads.memory(ds, f, rd) : Al.Memory(ds, f)}
  +in = {Al.memory.in(ds, f, mm) : A.Dir.in(ds, Nt.Flat.ws(f))}
  +wd = {Ag.blk.word(y, ds, Nt.Flat.ws(f), in, a, t, b, ea, Ag.reads.linked(ds, f, b, y, rd, has), has, Al.dir.block(ds, Nt.Flat.ws(f), b, y, in, has), sh, at) : Ag.Word.at(ds, Nt.Flat.ws(f), a, A.Sh.wd(t, b))}
  {\{Tuple: \{Tuple: +deep => \{Tuple: +lt => +le => \{Tuple: +sh2 => \{Tuple: +fe => +from => \{Tuple: iw => \{Tuple: ia => fa0 => (+end = A.Flat.end(f); +w = {t1 : Nt.Wd}; +c = As.flat.cap(f, ds, max, hm, flat); +r = A.Sh.r(t); +fa = {fa0 : K.Yes(Nt.Nat.fits(a))}; +ft = {Ac.sh.fits(t, sh2) : K.Yes(Nt.Nat.fits(r))}; +e1 = {{\{Nt.State: _ => _ => _ => _ => _ => O.fit.yes(Nt.Wd.adr{a}, Nt.Nat.fits(a), fa); \{}} : @s2: Nt.State -> {Nt.State.exp(s2, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [t1, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}}(s) : {Nt.State.exp(s, Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), [w, Nt.Wd.num{i}, v]) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}}; +l3 = {[w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}] : List<&2, Nt.Wd>}; +e2 = {Ao.fetch(s, f, Nt.State.exp(s, Rt.L(3n), l3), a, A.Sh.wd(t, b), hf, Ar.loc(s, 3n, l3, Nt.Wd.adr{a}, {==}), ia, iw) : {Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, Rt.L(3n), l3)) == Some{A.Sh.wd(t, b)} : Maybe<&2, Nt.Wd>}}; +e3 = {\{Nt.State: _ => _ => _ => _ => _ => Ag.sh.size(t, b, ft); \{}} : @s3: Nt.State -> {Nt.State.exp(s3, Rt.Shape.width(Rt.L(4n)), [w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b)]) == Some{Nt.Wd.num{A.Sh.r(t)}} : Maybe<&2, Nt.Wd>}}(s); +l5 = {[w, Nt.Wd.num{i}, v, Nt.Wd.adr{a}, A.Sh.wd(t, b), Nt.Wd.num{r}] : List<&2, Nt.Wd>}; +e4 = {\{Nt.State: _ => _ => _ => _ => _ => Ao.cons(Nt.Wds.get(l5, 2n), v, Some{Nil{}}, Nil{}, {==}, {==}); \{}} : @s4: Nt.State -> {Nt.State.exps(s4, [Rt.L(2n)], l5) == Some{[v]} : Maybe<&2, List<&2, Nt.Wd>>}}(s); +o = Set.run(1n+p, w, i, v, s, fs); {\{Inl: sc => set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh2, fe, from, steps, ft, (e1, (e2, (e3, e4))), some, h, Inl{Ash.scalar.ptr(v, sc)}); \{Inr: \{Tuple: tc => \{Tuple: +av => \{Tuple: +uv => \{Tuple: ev => ins => {\{Nt.Cell.ctor: +kk => +rv => +ev2 => ins4 => (+t2 = Te2.ptr.ctor(kk, rv, av, uv); +t12 = Ls(t1, i, t2, a, t, b, Nt.Wd.adr{av}, Nil{}); -t6 = Fw.Fin(Set.run(1n+p, t1, i, t2, s, fs), A.Sh.r(t), p, t12, s, fs); -t3 = An2.Made(t2, ds, max, s, Set.run(1n+p, t1, i, t2, s, fs), k, An2.Act.put{i, t8}); {\{Inl: +e => (%Equal.sym(Nt.Wd, v, t2, ev2) : An2.Made(_, ds, max, s, Set.run(1n+p, t1, i, _, s, fs), k, An2.Act.put{i, t8}); {\{Tuple: w1671 => \{Tuple: \{Tuple: w1672 => +fr => w1673 => (+u = {A.Sh{kk, rv, True{}} : A.Sh}; +w5 = {t1 : Nt.Wd}; +v4 = {t2 : Nt.Wd}; +l6 = Fw.L6(w5, i, v4, a, t, b); +r3 = A.Sh.r(t); +h4 = {Nt.Ins.let{Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.Set.fine(r3, 0n, Fw.Test(r3))} : Nt.Ins}; Ali.alike.run(t3, 4n, 2n, t, b, False{}, u, av, uv, h4, Rt.Ret(Nt.Wd.none{}), p, l6, s, fs, {==}, (%Ash.word.ptr(kk, rv, av, uv) : {Some{v4} == Some{_} : Maybe<&2, Nt.Wd>}; {==}), ft, fr, +eq => goes => {\{Tuple: +row => (+t15 = Ac.Copy.tree(t, k, i, s0, ea, Some{row}); (-t11 = List.length(&2, Nt.Wd, row); \{Tuple: \{Tuple: one => fr2 => \{Tuple: +len => \{Tuple: \{Tuple: lo => +fa2 => \{Tuple: +cells => vals => (+u5 = {A.Sh{kk, rv, True{}} : A.Sh}; +w4 = {t1 : Nt.Wd}; +v3 = {t2 : Nt.Wd}; +o4 = Set.run(1n+p, w4, i, v3, s, fs); +r2 = A.Sh.r(t); +l7 = t12; +ex = {\{Nt.State: _ => _ => _ => _ => _ => O.fit.yes(Nt.Wd.adr{av}, Nt.Nat.fits(av), fa2); \{}} : @s22: Nt.State -> {Nt.State.exp(s22, Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Fw.L6(w4, i, t2, a, t, b)) == Some{Nt.Wd.adr{av}} : Maybe<&2, Nt.Wd>}}(s); +lenr = {Equal.trans(Nat, t11, rv, r2, len, Equal.sym(Nat, r2, rv, (%eq : {A.Sh.r(t) == A.Sh.r(_) : Nat}; {==}))) : {t11 == r2 : Nat}}; fw.fine.run(t6 -> t3, r2, row, 0n, av, l7, s, fs, Fw.Test(r2), p, {==}, {==}, lenr, cells, vals, fw.knowns(row), +rf => go => fn => (+u4 = {A.Sh{kk, rv, True{}} : A.Sh}; +w3 = {t1 : Nt.Wd}; +v2 = {t2 : Nt.Wd}; -t5 = T(Fw.Test(A.Sh.r(t)), p, Ls(t1, i, v2, a, t, b, Nt.Wd.adr{av}, row), s, fs, ds, max, k, t15); +o3 = Set.run(1n+p, w3, i, v2, s, fs); +z = t8; +facts = {(found, (hm, (hf, (hx, (flat, ((deep, ((lt, (lenr, rf)), (le, (sh2, fe)))), (from, (steps, ((%ev2 : {Nt.Exp.test.run(Nt.Test.none{}, Some{_}, Some{Nt.Wd.none{}}) == Some{False{}} : Maybe<&2, Bool>}; some), Inr{(Nt.Cell.ctor{kk, rv}, (True{}, (av, (uv, ({==}, ((lo, fa2), cells))))))}))))))))) : Facts(f, ds, max, a, s0, k, i, v2, row, t, b, y, ea, s, fs, p)}; Inr{(u4, (row, ((Inr{(kk, (rv, (av, (uv, ({==}, ({==}, cells))))))}, (len, rf)), tries.sh(t, u4, row, ds, max, s, o3, k, i, z, eq, t.to(Fw.Test(A.Sh.r(t)), p, Ls(w3, i, v2, a, t, b, Nt.Wd.adr{av}, row), s, fs, ds, max, k, t15, o3, {\{A.Blk: +u3 => +j => +es => +us => +h3 => (+t13 = Ac.Copy.tree(u3, k, i, s0, ea, Some{row}); \{Tuple: +has2 => \{Tuple: e0 => at2 => (+e22 = {e0 : {u3 == t : A.Sh}}; +x2 = {A.Blk{u3, j, es, us} : A.Blk}; -t10 = Facts(f, ds, max, a, s0, k, i, v2, row, u3, b, x2, ea, s, fs, p); +g = {(%Equal.sym(A.Sh, u3, t, e22) : Facts(f, ds, max, a, s0, k, i, v2, row, _, b, x2, ea, s, fs, p); h3) : t10}; +flat3 = {facts.mem(p, f, ds, max, a, s0, k, i, v2, row, t, b, x2, ea, s, fs, h3) : A.Flat.is(f, ds, max)}; %e22 : T(Fw.Test(A.Sh.r(_)), p, Ls(t1, i, v2, a, _, b, Nt.Wd.adr{av}, row), s, fs, ds, max, k, Ac.Copy.tree(_, k, i, s0, ea, Some{row})); {\{Tuple: w1652 => \{Tuple: +hm2 => \{Tuple: +hf2 => \{Tuple: w1653 => \{Tuple: +flat2 => \{Tuple: +good2 => w1654 => \{Tuple: w1655 => \{Tuple: w1656 => \{Tuple: w1657 => \{Tuple: w1658 => \{Tuple: +top => \{Tuple: w1659 => \{Tuple: +hi => w1660 => (+u2 = A.Olds.top(us, 2n+b); +end2 = A.Flat.end(f); +c2 = As.flat.cap(f, ds, max, hm2, flat2); +dk = Ac.good.deep(u3, k, i, s0, ea, Some{row}, good2); +w2 = {t1 : Nt.Wd}; +l62 = Ls(w2, i, v2, a, u3, b, Nt.Wd.adr{av}, row); t.map(Fw.Newest(A.Sh.r(u3)), Fw.Test(A.Sh.r(u3)), p, Fw.Ls1(w2, i, v2, a, u3, b, Nt.Wd.adr{av}, row, u2), l62, s, fs, ds, max, k, t13, fw.t.newest(p, f, ds, max, a, s0, k, uw, i, v2, row, u3, b, x2, ea, Nt.Wd.adr{av}, s, fs, j, es, us, (w1652, (hm2, (hf2, (w1653, (flat2, (good2, w1654)))))), count.w(s, a, s0, k, uw, dk), (w1655, (w1656, (w1657, (w1658, (top, (w1659, (hi, w1660))))))), dk, c2, (%Equal.sym(A.Sh, u3, t, e22) : {t11 == A.Sh.r(_) : Nat}; lenr), Ae.known(Nat.is_eq(u2, a))), o2 => d2 => (Nt.Wd.num{u2}, (Ao.fetch(s, f, Nt.State.exp(s, Set.b(), l62), b, Nt.Wd.num{u2}, hf2, b.exp(s, w2, i, v2, a, u3, b, Nt.Wd.adr{av}, row, Ft.below(b, end2, c2, L.le([b, end2], [L.f.P3()], L.V{0n}, L.V{1n}, (hi, {==})))), L.le([b, end2], [L.f.P3()], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (hi, {==})), top), d2)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+h2: t10 -> @+bl2: Block.of(f, ds, u3, b, j, es, us, a, ea) -> T(Fw.Test(A.Sh.r(u3)), p, Ls(t1, i, v2, a, u3, b, Nt.Wd.adr{av}, row), s, fs, ds, max, k, t13)}(g, block.of(f, ds, u3, b, j, es, us, a, ea, has2, at2, Ag.flat.reads(ds, f, max, facts.cap(p, f, ds, max, a, s0, k, i, v2, row, t, b, x2, ea, s, fs, h3), flat3), Ag.dir.is(ds, f, max, b, x2, flat3, has2)))); \{}}; \{}}); \{A.Gap: _ => h3 => \{Tuple: _ => \{Tuple: _ => at2 => K.none.some(List<&2, A.Row()>, t5, ea, at2); \{}}; \{}}; \{A.Log: _ => _ => h3 => \{Tuple: _ => \{Tuple: _ => at2 => K.none.some(List<&2, A.Row()>, t5, ea, at2); \{}}; \{}}; \{}}}} : @+y2: A.Blk -> @+h3: Facts(f, ds, max, a, s0, k, i, v2, row, t, b, y2, ea, s, fs, p) -> @+from2: Af.Source(ds, t, b, y2, a, ea) -> t5}(y, facts, from), +x3 => d3 => fn(x3, go(x3, d3)))))))}), d => fn => Inl{fn(t14, d)})({(+x4 => d => fw.top(p, w4, i, v3, a, t, b, s, fs, x4, found, (%ev2 : Heads(s, t1, i, _, a, t, b); (e1, (e2, (e3, e4)))), {==}, {==}, e, goes(x4)((Nt.Wd.adr{av}, (ex, d))))) : t6})); \{}}; \{}}; \{}}; \{}}; \{}}; \{}})); \{}} : @+ins2: Ash.Inside(s, Nt.Cell.ctor{kk, rv}, av) -> t3}((w1671, ((w1672, fr), w1673))), goes => Inl{fw.top(p, w5, i, v4, a, t, b, s, fs, t14, found, (%ev2 : Heads(s, t1, i, _, a, t, b); (e1, (e2, (e3, e4)))), {==}, {==}, e, goes(t14)(Ar.ret.does(s, p, Nt.Wd.none{}, l6, fs)))})); \{}}; \{}}; \{}} : @+ins3: Ash.Inside(s, Nt.Cell.ctor{kk, rv}, av) -> t3}(ins4)); \{Inr: e => set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh2, fe, from, steps, ft, (e1, (e2, (e3, e4))), some, h, Inr{((%Equal.sym(Nt.Wd, v, t2, ev2) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), Inr{((%Equal.sym(Nt.Wd, v, t2, ev2) : {Nt.Test.run(t9, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), e)})}); \{}}} : @kn2: Ae.Known(Fw.is_in(A.Sh.r(t), Rt.Set.ks())) -> t4}(Ae.known(Fw.is_in(A.Sh.r(t), Rt.Set.ks())))); \{Nt.Cell.pair: +zz => +ev2 => ins4 => set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh2, fe, from, steps, ft, (e1, (e2, (e3, e4))), some, h, Inr{((%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.pair{zz}, True{}, av, uv}, ev2) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), Inl{(%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.pair{zz}, True{}, av, uv}, ev2) : {Nt.Test.run(t9, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})})}); \{Nt.Cell.con: +ev2 => ins4 => set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh2, fe, from, steps, ft, (e1, (e2, (e3, e4))), some, h, Inr{((%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.con{}, True{}, av, uv}, ev2) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), Inl{(%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.con{}, True{}, av, uv}, ev2) : {Nt.Test.run(t9, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})})}); \{Nt.Cell.fun: +ev2 => ins4 => set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh2, fe, from, steps, ft, (e1, (e2, (e3, e4))), some, h, Inr{((%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.fun{}, True{}, av, uv}, ev2) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), Inl{(%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.fun{}, True{}, av, uv}, ev2) : {Nt.Test.run(t9, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})})}); \{Nt.Cell.exp: +ev2 => ins4 => set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh2, fe, from, steps, ft, (e1, (e2, (e3, e4))), some, h, Inr{((%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.exp{}, True{}, av, uv}, ev2) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), Inl{(%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.exp{}, True{}, av, uv}, ev2) : {Nt.Test.run(t9, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})})}); \{Nt.Cell.frame: +ev2 => ins4 => set.cases(p, a, s0, k, uw, i, v, ds, t, b, y, ea, max, s, f, fs, found, hm, hf, hx, flat, deep, lt, le, sh2, fe, from, steps, ft, (e1, (e2, (e3, e4))), some, h, Inr{((%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.frame{}, True{}, av, uv}, ev2) : {Nt.Test.run(Nt.Test.ptr{}, _, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}; {==}), Inl{(%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{Nt.Cell.frame{}, True{}, av, uv}, ev2) : {Nt.Test.run(t9, _, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}; {==})})}); \{}}}}}}} : @tc2: Nt.Cell -> @+ev2: {v == Nt.Wd.ptr{tc2, True{}, av, uv} : Nt.Wd} -> @+ins4: Ash.Inside(s, tc2, av) -> t4}(tc, ev, ins); \{}}; \{}}; \{}}; \{}}; \{}}} : @+known2: Ash.Known(s, v) -> t4}(known)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+good3: Known(ds, t, k, i, s0, ea, b, y, a) -> @+word2: Sp.And(t7, Sp.And(Sp.Le(1n+a, A.Flat.end(f)), K.Yes(Nt.Nat.fits(a)))) -> t4}((good, (K.p2.fst(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea), fi), (K.p2.snd(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), ea), fi), (has, (sh, at))))), (K.p2.fst(t7, Al.Held(ds, a, 1n), wd), (Al.held.in(ds, f, a, 1n, 1n+a, mm, K.p2.snd(t7, Al.Held(ds, a, 1n), wd), K.le.refl(1n+a)), Ag.top.fits(ds, f, a, A.Sh.wd(t, b), mm, wd))))

# LAW: an array with v in place of the element i. Or none: there is no memory for it, or v is no
# element of its shape. Arrays that were there stay
def set.run(q: Nat, +a: Nat, +s0: Nat, +k: Nat, +uw: Bool, +i: Nat, +v: Nt.Wd, +ds: List<&2, A.Blk>, +t: A.Sh, +ea: List<&2, A.Row()>, +max: Nat, +s: Nt.State, +f: Nt.Wd, +fs: List<&2, Nt.Fun>, +found: Set.found(fs), +hm: Sp.le.most(max),
  +hf: {Nt.State.flat(s) == f : Nt.Wd}, +hx: {Sp.State.max(s) == max : Nat}, +flat: A.Flat.is(f, ds, max), +good: Set.good(t, k, i, s0, ea), +sees: A.Dir.sees(ds, a, t, ea), +known: Ash.Known(s, v), +steps: Sp.Le(1n+Ac.Steps(max), q)) ->
  An2.Made(v, ds, max, s, Set.run(q, Nt.Wd.arr{a, s0, k, uw}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}):
  match q:
    case 0n:
      K.ff(An2.Made(v, ds, max, s, Set.run(0n, Nt.Wd.arr{a, s0, k, uw}, i, v, s, fs), k, An2.Act.put{i, A.Els.tree(t, k, s0, ea)}), steps)
    case 1n+(+p):
      set.sees(p, a, s0, k, uw, i, v, ds, t, ea, max, s, f, fs, found, hm, hf, hx, flat, good, sees, steps, known.some(s, v, known), Ash.shape.run(p, v, s, fs, {\{Tuple: _ => \{Tuple: a2 => _ => a2; \{}}; \{}} : @h2: Set.found(fs) -> Ash.Shape.found(fs)}(found), L.le([p], [L.F{L.C{12n}, L.V{0n}}], L.C{10n}, L.V{0n}, (An2.some.steps(max, p, f, ds, flat, steps), {==})), known), known)
